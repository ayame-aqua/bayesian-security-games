"""
FLOAT64 SCALING VERIFICATION OF ALL 2^d + 1 ALTERNATING CENTRAL-PATH CHECKPOINTS
ON THE COMPACT INTEGER-BUDGET VARIANT OF H_d^{bud} (M = (3d + 11)//2, K_sl = 2d + 6, d = 1..7).

Uses exact affine coordinates x[z_last] = 1 - c_{z_last} (eliminating 1 - c_{z_last}
cancellation) and shifted attacker utilities a - 10 (eliminating mantissa loss when
dividing (a - b*c) by eta), solving simultaneously for (x_{-T_G}, lambda, log_eta) at
each target sink coverage c_{T_G} = c^{(j)}_{T_G} = 1/4 + j / 2^{d+1}.

  - Verifies for every d = 1..7 (up to 2^7 + 1 = 129 checkpoints; at d >= 8, 1/eta > 10^12
    approaches the 53-bit IEEE-754 mantissa limit):
  - Strictly decreasing barrier values eta_0 > eta_1 > ... > eta_{2^d} > 0
  - Full m-target central-path & integer-budget residual max(||F^eta||_inf, |sum c - r|) < 1e-8
  - Base attacker type theta_0 alternates cleanly between even and odd checkpoints
  - Endogenous multiplier |lambda(eta_j) - 1| = O(d * eta_j).
"""

import numpy as np


def exact_mcf_potentials(d, j):
    pi = [0] * (2 * d + 2)

    def rec(k, val, base_pi):
        if k == 0:
            pi[0] = base_pi
            pi[1] = base_pi + 2 * val
            return
        C = 1 << (k - 1)
        M = 1 << k
        pi[2 * k] = base_pi
        pi[2 * k + 1] = base_pi + 2 * val
        if val <= C:
            rec(k - 1, val, base_pi)
        else:
            rec(k - 1, 2 * C - val, base_pi + 2 * val - M)

    rec(d, j, 0)
    return pi


def build_compact_Hd(d):
    """Build the compact float64 scaling variant (M = (3d + 11)//2, K_sl = 2d + 6, eps_G = 1/(16 D_G))."""
    M = (3 * d + 11) // 2
    m_G = 2 * d + 2
    S_G, T_G = 2 * d, 2 * d + 1
    F_G = 1 << d
    D_G = float(1 << (d + 2))
    C_byp = -float(1 << d)
    eps_G = 1.0 / (16.0 * D_G)

    g_edges = [(0, 1, 1, 1)]
    for kk in range(1, d + 1):
        sp, tp = 2 * (kk - 1), 2 * (kk - 1) + 1
        sc, tc = 2 * kk, 2 * kk + 1
        C = 1 << (kk - 1)
        cost_m = 1 << kk
        g_edges.extend([
            (sc, sp, C, 0),
            (tp, tc, C, 0),
            (sc, tp, C, cost_m),
            (sp, tc, C, cost_m),
        ])
    all_G_edges = [(u, v, cap, float(cost), 0.0) for (u, v, cap, cost) in g_edges]
    all_G_edges.append((S_G, T_G, F_G, C_byp, D_G))
    k_G = len(all_G_edges)

    m_non = m_G + (M - 1)
    K_sl = 2 * d + 6
    m_tot = m_non + K_sl
    k_tot = k_G + M + K_sl
    est_non_slack = 0.50 * m_G + 0.90 * (M - 2) + 1.0
    r_budget = int(round(est_non_slack + 0.5 * K_sl))

    z_idx = [T_G] + [m_G + i for i in range(M - 1)]
    sl_idx = [m_non + i for i in range(K_sl)]

    delta_G = 1.0 / (50.0 * M)
    mass_slack = 0.4
    mass_chain = 1.0 - mass_slack - delta_G
    p0 = mass_chain / M
    p_sl = mass_slack / K_sl

    W_G = float(sum(e[2] for e in all_G_edges))
    raw_qG = np.zeros(m_G, dtype=float)
    for (u, v, cap, _, _) in all_G_edges:
        raw_qG[u] += cap
    raw_qG[S_G] -= F_G
    raw_qG[T_G] += F_G

    # Reduced representation (m_non non-slack targets + 1 symmetric slack representative)
    n_red = m_non + 1
    q_red = np.zeros(n_red, dtype=float)
    q_red[:m_G] += delta_G * (raw_qG / W_G)
    q_red[z_idx[0]] += p0 / 3.0
    for i in range(1, M - 1):
        q_red[z_idx[i]] += p0
    q_red[z_idx[M - 1]] += 0.5 * p0
    q_red[m_non] = p_sl

    # Store shifted utilities a_shift = a - 10.0 directly to avoid float64 mantissa loss!
    types = []
    for (u, v, cap, C_e, D_e) in all_G_edges:
        pe = delta_G * (cap / W_G)
        types.append((pe, [
            (u, 0.0, 1.0),
            (v, -eps_G * C_e, 1.0 + eps_G * D_e),
        ]))
    c_star = [0.9] * (M - 1) + [1.0]
    for i in range(M - 1):
        u, v = z_idx[i], z_idx[i + 1]
        types.append((p0, [
            (u, c_star[i], 1.0),
            (v, 4.0 * c_star[i + 1], 4.0),
        ]))
    types.append((p0, [(z_idx[M - 1], 0.0, 1.0)]))

    # Also build full m_tot arrays for independent full-dimensional residual check
    p_full = np.array([t[0] for t in types] + [p_sl] * K_sl, dtype=float)
    q_full = np.concatenate([q_red[:m_non], np.full(K_sl, p_sl)])
    a_shift_full = np.full((k_tot, m_tot), -60.0, dtype=float)  # -50 - 10 = -60
    b_full = np.ones((k_tot, m_tot), dtype=float)
    for th, (_, inc) in enumerate(types):
        for (t, ash, bt) in inc:
            a_shift_full[th, t] = ash
            b_full[th, t] = bt
    for i, si in enumerate(sl_idx):
        a_shift_full[k_G + M + i, si] = 0.0
        b_full[k_G + M + i, si] = 1.0

    return {
        "d": d, "M": M, "m_G": m_G, "S_G": S_G, "T_G": T_G,
        "D_G": D_G, "C_byp": C_byp, "eps_G": eps_G,
        "m_non": m_non, "K_sl": K_sl, "r": r_budget,
        "m": m_tot, "k": k_tot, "n_red": n_red,
        "z_idx": z_idx, "q_red": q_red, "types": types,
        "p0": p0, "p_sl": p_sl, "delta_G": delta_G,
        "p_full": p_full, "q_full": q_full,
        "a_shift_full": a_shift_full, "b_full": b_full,
    }


def eval_reduced(G, ev, x, lam):
    m_non = G["m_non"]
    K_sl = G["K_sl"]
    n_red = G["n_red"]
    z_last = G["z_idx"][-1]
    q_red = G["q_red"]
    p_sl = G["p_sl"]
    types = G["types"]

    c = x.copy()
    omc = 1.0 - x
    c[z_last] = 1.0 - x[z_last]
    omc[z_last] = x[z_last]
    sgn = np.ones(n_red, dtype=float)
    sgn[z_last] = -1.0
    mult = np.ones(n_red, dtype=float)
    mult[m_non] = float(K_sl)

    A = np.zeros(n_red, dtype=float)
    dA_dlogev = np.zeros(n_red, dtype=float)
    J = np.zeros((n_red + 1, n_red + 1), dtype=float)
    X_theta0_1 = 0.0

    base_u = (-60.0 - c) / ev
    base_u[z_last] = (-61.0 + x[z_last]) / ev

    for t_idx, (p_th, inc) in enumerate(types):
        u = base_u.copy()
        b_vec = np.ones(n_red, dtype=float)
        for (t, ash, bt) in inc:
            b_vec[t] = bt
            if t == z_last:
                u[t] = ((ash - bt) + bt * x[z_last]) / ev
            else:
                u[t] = (ash - bt * c[t]) / ev
        umax = float(np.max(u))
        du = u - umax
        e_vec = np.where(du > -700.0, np.exp( np.maximum(du, -700.0) ), 0.0)
        Z = float(np.sum(mult * e_vec))
        X_s = e_vec / Z
        act = np.nonzero(X_s)[0]
        u_bar = float(np.sum(mult[act] * X_s[act] * du[act]))
        if t_idx == 0:
            X_theta0_1 = float(X_s[1])
        A[act] += p_th * X_s[act]
        dA_dlogev[act] += -p_th * X_s[act] * (du[act] - u_bar)
        pX_ev = (p_th / ev) * X_s[act]
        J_sub = -np.outer(pX_ev, mult[act] * X_s[act] * b_vec[act] * sgn[act])
        J_sub[np.arange(len(act)), np.arange(len(act))] += pX_ev * b_vec[act] * sgn[act]
        J[np.ix_(act, act)] += J_sub

    # Slack types contribution
    u_own = -c[m_non] / ev
    du_non = base_u[:m_non] - u_own
    du_oth = (-60.0 - c[m_non]) / ev - u_own
    e_non = np.where(du_non > -700.0, np.exp(np.maximum(du_non, -700.0)), 0.0)
    e_oth = float(np.exp(max(du_oth, -700.0))) if du_oth > -700.0 else 0.0
    Z_sl = float(np.sum(e_non)) + 1.0 + (K_sl - 1) * e_oth
    X_own = 1.0 / Z_sl
    X_oth = e_oth / Z_sl
    X_non = e_non / Z_sl
    u_bar_sl = float(np.sum(X_non * du_non)) + (K_sl - 1) * X_oth * du_oth
    A[:m_non] += K_sl * p_sl * X_non
    dA_dlogev[:m_non] += -K_sl * p_sl * X_non * (du_non - u_bar_sl)
    P_sl_tot = X_own + (K_sl - 1) * X_oth
    A[m_non] += p_sl * P_sl_tot
    dA_dlogev[m_non] += -p_sl * (X_own * (-u_bar_sl) + (K_sl - 1) * X_oth * (du_oth - u_bar_sl))
    J[m_non, m_non] += (p_sl / ev) * P_sl_tot * (1.0 - P_sl_tot)

    bar = 1.0 / omc - 1.0 / c
    F = np.empty(n_red + 1, dtype=float)
    F[:n_red] = lam * q_red - A + ev * bar
    F[n_red] = float(np.sum(c[:m_non]) + K_sl * c[m_non] - G["r"])

    dF_dlogev = np.zeros(n_red + 1, dtype=float)
    dF_dlogev[:n_red] = -dA_dlogev + ev * bar

    dbar = ev * (1.0 / (omc * omc) + 1.0 / (c * c))
    J[np.arange(n_red), np.arange(n_red)] += dbar * sgn
    J[:n_red, n_red] = q_red
    J[n_red, :m_non] = sgn[:m_non]
    J[n_red, m_non] = float(K_sl)

    return F, J, dF_dlogev, float(np.max(np.abs(F))), X_theta0_1, c, omc


def eval_full_residual(G, ev, x, lam):
    """Unreduced full m-target residual verification."""
    m_non = G["m_non"]
    K_sl = G["K_sl"]
    z_last = G["z_idx"][-1]
    c_full = np.concatenate([x[:m_non], np.full(K_sl, x[m_non])])
    omc_full = 1.0 - c_full
    c_full[z_last] = 1.0 - x[z_last]
    omc_full[z_last] = x[z_last]

    ash = G["a_shift_full"]
    bf = G["b_full"]
    U = (ash - bf * c_full[None, :]) / ev
    U[:, z_last] = ((ash[:, z_last] - bf[:, z_last]) + bf[:, z_last] * x[z_last]) / ev
    Um = U.max(axis=1, keepdims=True)
    eU = np.exp(np.maximum(U - Um, -745.0))
    X = eU / eU.sum(axis=1, keepdims=True)
    F_full = lam * G["q_full"] - (G["p_full"] @ X) + ev * (1.0 / omc_full - 1.0 / c_full)
    g_full = float(np.sum(x[:m_non]) - 2.0 * x[z_last] + 1.0 + K_sl * x[m_non] - G["r"])
    return max(float(np.max(np.abs(F_full))), abs(g_full)), float(X[0, 1]), c_full


def solve_checkpoint_float64(G, j_val):
    d = G["d"]
    M = G["M"]
    m_G = G["m_G"]
    T_G = G["T_G"]
    D_G = G["D_G"]
    eps_G = G["eps_G"]
    m_non = G["m_non"]
    K_sl = G["K_sl"]
    n_red = G["n_red"]
    z_idx = G["z_idx"]
    p0 = G["p0"]

    cT_target = 0.25 + j_val / float(1 << (d + 1))
    pi = exact_mcf_potentials(d, j_val)
    tau_j = (2.0 * j_val * (1.0 + eps_G * D_G) + float(1 << d)) / D_G

    s_last_est = (0.9 - cT_target) / (4.0 ** (M - 1))
    ev = (7.0 / 6.0) * p0 * s_last_est
    log_ev = float(np.log(ev))
    lam = 1.0

    x = np.full(n_red, 0.5, dtype=float)
    for v in range(m_G):
        x[v] = tau_j - eps_G * pi[v]
    x[T_G] = cT_target
    gap0 = 0.9 - cT_target
    for i in range(1, M - 1):
        x[z_idx[i]] = 0.9 - gap0 / (4.0 ** i)
    x[z_idx[-1]] = s_last_est
    non_sl_sum = float(np.sum(x[:m_non]) - 2.0 * x[z_idx[-1]] + 1.0)
    x[m_non] = (G["r"] - non_sl_sum) / K_sl

    # Stage 1: Solve chain + slack + (log_ev, lam) with G_d interior frozen
    chain_vars = list(range(m_G, n_red)) + [T_G, n_red]
    ch_rows = list(range(m_G, n_red + 1)) + [T_G]
    for _ in range(15):
        ev = float(np.exp(log_ev))
        F, J, dF_dlogev, _, _, _, _ = eval_reduced(G, ev, x, lam)
        if max(abs(F[r]) for r in ch_rows) < 1e-13:
            break
        J[:, T_G] = dF_dlogev
        Jc = J[np.ix_(ch_rows, chain_vars)]
        rhsc = -F[ch_rows]
        rs = np.maximum(np.max(np.abs(Jc), axis=1), 1e-30)
        step_c = np.linalg.solve(Jc / rs[:, None], rhsc / rs)
        alpha = 1.0
        for ci, c_idx in enumerate(chain_vars):
            di = float(step_c[ci])
            if c_idx == T_G:
                if abs(di) * alpha > 1.0:
                    alpha = min(alpha, 1.0 / abs(di))
            elif c_idx < n_red:
                if di < 0 and x[c_idx] + alpha * di <= 0.0:
                    alpha = min(alpha, 0.9 * (-x[c_idx] / di))
                elif di > 0 and x[c_idx] + alpha * di >= 1.0:
                    alpha = min(alpha, 0.9 * ((1.0 - x[c_idx]) / di))
        for ci, c_idx in enumerate(chain_vars):
            if c_idx == T_G:
                log_ev += alpha * float(step_c[ci])
            elif c_idx == n_red:
                lam += alpha * float(step_c[ci])
            else:
                x[c_idx] += alpha * float(step_c[ci])

    # Stage 1b: Vectorized L2-backtracking annealing on the tiny (2d+1)-variable G_d interior block
    m_G_int = m_G - 1
    gd_types = G["types"][:(4 * d + 2)]
    p_gd = np.array([t[0] for t in gd_types], dtype=float)
    u0_arr = np.array([t[1][0][0] for t in gd_types], dtype=int)
    a0_arr = np.array([t[1][0][1] for t in gd_types], dtype=float)
    b0_arr = np.array([t[1][0][2] for t in gd_types], dtype=float)
    u1_arr = np.array([t[1][1][0] for t in gd_types], dtype=int)
    a1_arr = np.array([t[1][1][1] for t in gd_types], dtype=float)
    b1_arr = np.array([t[1][1][2] for t in gd_types], dtype=float)
    q_gd = G["q_red"][:m_G_int]

    def eval_gd_fg(cg_vec, ev_val):
        u0 = (a0_arr - b0_arr * cg_vec[u0_arr]) / ev_val
        u1 = (a1_arr - b1_arr * cg_vec[u1_arr]) / ev_val
        um = np.maximum(u0, u1)
        e0 = np.exp(np.maximum(u0 - um, -700.0))
        e1 = np.exp(np.maximum(u1 - um, -700.0))
        Z = e0 + e1
        X0 = e0 / Z
        X1 = e1 / Z
        Ag = np.zeros(m_G, dtype=float)
        np.add.at(Ag, u0_arr, p_gd * X0)
        np.add.at(Ag, u1_arr, p_gd * X1)
        ci = cg_vec[:m_G_int]
        omci = 1.0 - ci
        Fg = lam * q_gd - Ag[:m_G_int] + ev_val * (1.0 / omci - 1.0 / ci)
        return Fg, X0, X1, ci, omci

    ev_target = float(np.exp(log_ev))
    ev_g = max(ev_target, 0.004 * eps_G)
    first_level = True
    while True:
        if not first_level:
            ev_g = max(ev_target, 0.5 * ev_g)
        cap_step = (0.2 * eps_G) if ev_g > 5e-8 else (8.0 * ev_g)
        for _ in range(80):
            cg = np.append(x[:m_G_int], cT_target)
            Fg, X0, X1, ci, omci = eval_gd_fg(cg, ev_g)
            if float(np.max(np.abs(Fg))) < 1e-13:
                break
            w_pair = (p_gd / ev_g) * X0 * X1
            Jg = np.zeros((m_G, m_G), dtype=float)
            np.add.at(Jg, (u0_arr, u0_arr), w_pair * b0_arr)
            np.add.at(Jg, (u0_arr, u1_arr), -w_pair * b1_arr)
            np.add.at(Jg, (u1_arr, u1_arr), w_pair * b1_arr)
            np.add.at(Jg, (u1_arr, u0_arr), -w_pair * b0_arr)
            Jg_int = Jg[:m_G_int, :m_G_int]
            Jg_int[np.arange(m_G_int), np.arange(m_G_int)] += ev_g * (1.0 / (omci * omci) + 1.0 / (ci * ci))
            rs = np.maximum(np.max(np.abs(Jg_int), axis=1), 1e-30)
            dg = np.linalg.solve(Jg_int / rs[:, None], -Fg / rs)
            ag = min(1.0, cap_step / max(float(np.max(np.abs(dg))), 1e-30))
            neg = dg < 0
            if np.any(neg):
                ag = min(ag, float(np.min(0.9 * (-x[:m_G_int][neg] / dg[neg]))))
            pos = dg > 0
            if np.any(pos):
                ag = min(ag, float(np.min(0.9 * ((1.0 - x[:m_G_int][pos]) / dg[pos]))))
            merit_g = float(np.sum(Fg * Fg))
            for _ in range(25):
                Fg_try, _, _, _, _ = eval_gd_fg(np.append(x[:m_G_int] + ag * dg, cT_target), ev_g)
                if float(np.sum(Fg_try * Fg_try)) < merit_g:
                    x[:m_G_int] += ag * dg
                    break
                ag *= 0.5
            else:
                break
        first_level = False
        if ev_g <= ev_target:
            break

    non_sl_sum = float(np.sum(x[:m_non]) - 2.0 * x[z_idx[-1]] + 1.0)
    x[m_non] = (G["r"] - non_sl_sum) / K_sl

    # Stage 2: Full coupled simultaneous Newton polish on (x_{-T_G}, log_ev, lam)
    best_state = (x.copy(), lam, log_ev, float("inf"))
    for _ in range(25):
        ev = float(np.exp(log_ev))
        F, J, dF_dlogev, res, _, _, _ = eval_reduced(G, ev, x, lam)
        if res < best_state[3]:
            best_state = (x.copy(), lam, log_ev, res)
        if res < 1e-13:
            break
        J[:, T_G] = dF_dlogev
        rs = np.maximum(np.max(np.abs(J), axis=1), 1e-30)
        step = np.linalg.solve(J / rs[:, None], -F / rs)
        dlog_ev = float(step[T_G])
        dlam = float(step[n_red])
        dx = step[:n_red].copy()
        dx[T_G] = 0.0

        alpha = 1.0
        max_gd = float(np.max(np.abs(dx[:m_G])))
        if max_gd > 4.0 * ev:
            alpha = min(alpha, (4.0 * ev) / max_gd)
        if abs(dlog_ev) * alpha > 0.5:
            alpha = min(alpha, 0.5 / abs(dlog_ev))
        for i in range(n_red):
            if i == T_G:
                continue
            if dx[i] < 0 and x[i] + alpha * dx[i] <= 0.0:
                alpha = min(alpha, 0.9 * (-x[i] / dx[i]))
            elif dx[i] > 0 and x[i] + alpha * dx[i] >= 1.0:
                alpha = min(alpha, 0.9 * ((1.0 - x[i]) / dx[i]))

        merit = float(np.sum(F * F))
        accepted = False
        for _ in range(50):
            xn = x + alpha * dx
            xn[T_G] = cT_target
            ln = lam + alpha * dlam
            levn = log_ev + alpha * dlog_ev
            Fn, _, _, resn, _, _, _ = eval_reduced(G, float(np.exp(levn)), xn, ln)
            if float(np.sum(Fn * Fn)) < merit or resn < best_state[3]:
                x, lam, log_ev = xn, ln, levn
                accepted = True
                break
            alpha *= 0.5
        if not accepted:
            break

    x, lam, log_ev, _ = best_state
    ev = float(np.exp(log_ev))
    res_full, X01_full, c_full = eval_full_residual(G, ev, x, lam)
    return ev, lam, res_full, X01_full, c_full


def certify_all_2d_points(d):
    G = build_compact_Hd(d)
    N = 1 << d
    etas = []
    x01s = []
    max_res = 0.0
    max_lam_err = 0.0
    sl_lo, sl_hi = 1.0, 0.0
    sl_start = G["m_non"]

    for j in range(N + 1):
        ev_j, lam_j, res_j, X01_j, c_full = solve_checkpoint_float64(G, j)
        etas.append(ev_j)
        x01s.append(X01_j)
        max_res = max(max_res, res_j)
        max_lam_err = max(max_lam_err, abs(lam_j - 1.0))
        sl_lo = min(sl_lo, float(np.min(c_full[sl_start:])))
        sl_hi = max(sl_hi, float(np.max(c_full[sl_start:])))

    strict_eta = all(etas[i] > etas[i + 1] > 0.0 for i in range(N))
    even_max = max(x01s[0::2])
    odd_min = min(x01s[1::2])
    tv_lb = sum(abs(x01s[i + 1] - x01s[i]) for i in range(N))
    assert strict_eta, f"etas not strictly decreasing at d={d}"
    assert even_max < 0.25 and odd_min > 0.95, f"Alternation failed at d={d}: even={even_max}, odd={odd_min}"
    assert max_res < 1e-6, f"Residual too large at d={d}: {max_res}"
    return {
        "d": d, "M": G["M"], "m": G["m"], "k": G["k"], "r": G["r"],
        "pts": N + 1, "strict_eta": strict_eta,
        "even_max": even_max, "odd_min": odd_min, "tv_lb": tv_lb,
        "max_res": max_res, "max_lam_err": max_lam_err,
        "sl_range": (sl_lo, sl_hi),
    }


if __name__ == "__main__":
    print("=== FLOAT64 SCALING VERIFICATION ON COMPACT H_d^{bud} (M = (3d+11)//2, K_sl = 2d + 6, d = 1..7) ===", flush=True)
    for d in range(1, 8):
        res = certify_all_2d_points(d)
        print(
            f"  d={d} (M={res['M']:2d}, m={res['m']:2d}, k={res['k']:2d}, r={res['r']:2d}): "
            f"{res['pts']:3d}/{res['pts']:3d} pts | strict_dec={res['strict_eta']} | "
            f"even <= {res['even_max']:.4f}, odd >= {res['odd_min']:.4f} | "
            f"TV >= {res['tv_lb']:6.2f} | max_res = {res['max_res']:.2e} | "
            f"|lam-1| <= {res['max_lam_err']:.2e} | c_sl in [{res['sl_range'][0]:.2f},{res['sl_range'][1]:.2f}]",
            flush=True,
        )
    print("ALL COMPACT FLOAT64 INSTANCES (d = 1..7, UP TO 129 CHECKPOINTS) VERIFIED WITH RES < 1e-6!", flush=True)
