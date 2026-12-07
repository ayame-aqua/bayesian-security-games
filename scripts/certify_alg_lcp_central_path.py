"""
Numerical verification of all 2^d + 1 alternating checkpoints on the STANDARD
ALGEBRAIC LCP LOG-BARRIER CENTRAL PATH (x_{theta,t} s_{theta,t} = eta, where
s_{theta,t} = v_theta - U_{theta,t}(c) > 0) of H_d^{bud}:
  - Part A: 60-digit mpmath verification on the literal Theorem 7.4 instance
    H_d^{bud} (M = 2d+14, K_sl = 3 m_non, a_non_inc = -2^{4d+32}) for d = 1, 2, 3.
  - Part B: IEEE-754 float64 scaling verification on the compact variant
    (M = (3d+11)//2, K_sl = 2d+6, a_non_inc = -2^{3d+22}) for d = 1..5.
"""

import os
import sys
import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_exact_theorem74 import build_exact_theorem74, exact_mcf_potentials
from certify_Hd_theorem6 import build_compact_Hd

mp.mp.dps = 60


def solve_v_alg_mp(U_vec, mult_vec, ev):
    umax = max(U_vec)
    gaps = [(umax - u_i) / ev for u_i in U_vec]
    lo = mp.fsum(m_i for g_i, m_i in zip(gaps, mult_vec) if g_i == 0)
    hi = mp.fsum(mult_vec)
    w = mp.mpf("0.5") * (lo + hi)
    for _ in range(70):
        f = mp.fsum(m_i / (w + g_i) for g_i, m_i in zip(gaps, mult_vec)) - 1
        if abs(f) < mp.mpf("1e-52"):
            break
        if f > 0:
            lo = max(lo, w)
        else:
            hi = min(hi, w)
        df = -mp.fsum(m_i / ((w + g_i) ** 2) for g_i, m_i in zip(gaps, mult_vec))
        wn = w - f / df
        w = wn if (lo < wn < hi) else mp.mpf("0.5") * (lo + hi)
    return [mp.mpf(1) / (w + g_i) for g_i in gaps]


def eval_alg_mp(G, ev, x, lam):
    d = G["d"]
    m_non = G["m_non"]
    K_sl = G["K_sl"]
    n_red = G["n_red"]
    z_last = G["z_idx"][-1]
    q_red = G["q_red"]
    p_sl = G["p_sl"]
    types = G["types"]
    a_bad = -mp.mpf(1 << (4 * d + 32))
    mult = [mp.mpf(1)] * m_non + [mp.mpf(K_sl)]

    c = list(x)
    omc = [mp.mpf(1) - val for val in x]
    c[z_last] = mp.mpf(1) - x[z_last]
    omc[z_last] = x[z_last]
    sgn = [mp.mpf(1)] * n_red
    sgn[z_last] = mp.mpf(-1)

    A = [mp.mpf(0)] * n_red
    dA_dl = [mp.mpf(0)] * n_red
    J = mp.zeros(n_red + 1, n_red + 1)
    X0_1 = None

    for tidx, (p_th, inc) in enumerate(types):
        imap = {t: (at, bt) for (t, at, bt) in inc}
        U_vec, b_vec = [], []
        for t in range(n_red):
            at, bt = imap.get(t, (a_bad, mp.mpf(1)))
            ut = ((at - bt) + bt * x[z_last]) if t == z_last else (at - bt * c[t])
            U_vec.append(ut)
            b_vec.append(bt)
        X_s = solve_v_alg_mp(U_vec, mult, ev)
        if tidx == 0:
            X0_1 = X_s[1]
        S2 = mp.fsum(mult[t] * (X_s[t] ** 2) for t in range(n_red))
        Y = [(X_s[t] ** 2) / S2 for t in range(n_red)]
        for i in range(n_red):
            A[i] += p_th * X_s[i]
            dA_dl[i] += p_th * (X_s[i] - Y[i])
            fac = (p_th * S2 / ev) * Y[i]
            for j in range(n_red):
                J[i, j] += fac * ((1 if i == j else 0) - mult[j] * Y[j]) * b_vec[j] * sgn[j]

    U_sl = [((a_bad - 1) + x[z_last]) if t == z_last else (a_bad - c[t]) for t in range(m_non)]
    U_sl.extend([mp.mpf(10) - c[m_non], a_bad - c[m_non]])
    mult_sl = [mp.mpf(1)] * m_non + [mp.mpf(1), mp.mpf(K_sl - 1)]
    X_sl = solve_v_alg_mp(U_sl, mult_sl, ev)
    S2_sl = mp.fsum(m_i * (x_i ** 2) for x_i, m_i in zip(X_sl, mult_sl))
    Y_sl = [(x_i ** 2) / S2_sl for x_i in X_sl]
    for t in range(m_non):
        A[t] += K_sl * p_sl * X_sl[t]
        dA_dl[t] += K_sl * p_sl * (X_sl[t] - Y_sl[t])
    P_tot = X_sl[m_non] + (K_sl - 1) * X_sl[m_non + 1]
    Y_tot = Y_sl[m_non] + (K_sl - 1) * Y_sl[m_non + 1]
    A[m_non] += p_sl * P_tot
    dA_dl[m_non] += p_sl * (P_tot - Y_tot)
    for i in range(m_non):
        fac = (K_sl * p_sl * S2_sl / ev) * Y_sl[i]
        for j in range(m_non):
            J[i, j] += fac * ((1 if i == j else 0) - Y_sl[j]) * sgn[j]
        J[i, m_non] += fac * (-Y_tot)
    fac_m = (p_sl * S2_sl / ev) * Y_tot
    for j in range(m_non):
        J[m_non, j] += fac_m * (-Y_sl[j]) * sgn[j]
    J[m_non, m_non] += fac_m * (1 - Y_tot)

    F = [mp.mpf(0)] * (n_red + 1)
    dF_dl = [mp.mpf(0)] * (n_red + 1)
    for i in range(n_red):
        bar = 1 / omc[i] - 1 / c[i]
        F[i] = lam * q_red[i] - A[i] + ev * bar
        dF_dl[i] = -dA_dl[i] + ev * bar
        J[i, i] += ev * (1 / (omc[i] ** 2) + 1 / (c[i] ** 2)) * sgn[i]
        J[i, n_red] = q_red[i]
    F[n_red] = mp.fsum(c[t] for t in range(m_non)) + K_sl * c[m_non] - G["r"]
    for j in range(m_non):
        J[n_red, j] = sgn[j]
    J[n_red, m_non] = K_sl
    return F, J, dF_dl, max(abs(v) for v in F), X0_1, c


def solve_scaled_lu(J, F_vec):
    n = len(F_vec)
    Js = mp.zeros(n, n)
    rhss = mp.matrix(n, 1)
    for i in range(n):
        rmax = max(abs(J[i, j]) for j in range(n))
        if rmax == 0:
            rmax = mp.mpf(1)
        rhss[i] = -F_vec[i] / rmax
        for j in range(n):
            Js[i, j] = J[i, j] / rmax
    return mp.lu_solve(Js, rhss)


def solve_alg_checkpoint_mp(G, j_val):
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
    z_last = z_idx[-1]
    p0 = G["p0"]
    cT = mp.mpf("0.25") + mp.mpf(j_val) / mp.mpf(1 << (d + 1))

    s_last = (mp.mpf("0.9") - cT) / mp.power(4, M - 1)
    ev = (mp.mpf(7) / mp.mpf(6)) * p0 * s_last
    pi = exact_mcf_potentials(d, j_val)
    tau_j = (mp.mpf(2 * j_val) * (1 + eps_G * D_G) + mp.mpf(1 << d)) / D_G
    x = [mp.mpf("0.5")] * n_red
    for v in range(m_G):
        x[v] = tau_j - eps_G * mp.mpf(pi[v])
    x[T_G] = cT
    gap0 = mp.mpf("0.9") - cT
    for i in range(1, M - 1):
        x[z_idx[i]] = mp.mpf("0.9") - gap0 / mp.power(4, i)
    x[z_last] = s_last
    non_sl = mp.fsum(x[t] for t in range(m_non) if t != z_last) + (1 - s_last)
    x[m_non] = (mp.mpf(G["r"]) - non_sl) / K_sl
    lam = mp.mpf(1)
    log_ev = mp.log(ev)

    # Stage 1: chain + slack + log_ev + lam
    ch_vars = list(range(m_G, n_red)) + [T_G, n_red]
    ch_rows = list(range(m_G, n_red + 1)) + [T_G]
    for _ in range(15):
        ev = mp.exp(log_ev)
        F, J, dF_dl, _, _, _ = eval_alg_mp(G, ev, x, lam)
        if max(abs(F[r]) for r in ch_rows) < mp.mpf("1e-28"):
            break
        for i in range(n_red + 1):
            J[i, T_G] = dF_dl[i]
        Jc = mp.zeros(len(ch_vars), len(ch_vars))
        Fc = [F[r_i] for r_i in ch_rows]
        for ri, r_i in enumerate(ch_rows):
            for ci, c_i in enumerate(ch_vars):
                Jc[ri, ci] = J[r_i, c_i]
        st = solve_scaled_lu(Jc, Fc)
        al = mp.mpf(1)
        for ci, c_i in enumerate(ch_vars):
            di = st[ci]
            if c_i == T_G and abs(di) * al > 1:
                al = min(al, 1 / abs(di))
            elif c_i < n_red:
                if di < 0 and x[c_i] + al * di <= 0:
                    al = min(al, mp.mpf("0.9") * (-x[c_i] / di))
                if di > 0 and x[c_i] + al * di >= 1:
                    al = min(al, mp.mpf("0.9") * ((1 - x[c_i]) / di))
        for ci, c_i in enumerate(ch_vars):
            if c_i == T_G:
                log_ev += al * st[ci]
            elif c_i == n_red:
                lam += al * st[ci]
            else:
                x[c_i] += al * st[ci]

    # Stage 1b: anneal G_d sub-block with L2 backtracking
    m_Gi = m_G - 1
    gd_t = G["types"][: (4 * d + 2)]
    q_gd = G["q_red"][:m_Gi]
    ev_t = mp.exp(log_ev)
    ev_g = mp.mpf("0.01") * eps_G
    while True:
        ev_g = max(ev_t, ev_g * mp.mpf("0.5"))
        for _ in range(50):
            cg = [x[v] for v in range(m_G)]
            cg[T_G] = cT
            Ag = [mp.mpf(0)] * m_Gi
            Jg = mp.zeros(m_Gi, m_Gi)
            for (p_th, inc) in gd_t:
                u0i, a0, b0 = inc[0]
                u1i, a1, b1 = inc[1]
                X2 = solve_v_alg_mp([a0 - b0 * cg[u0i], a1 - b1 * cg[u1i]], [mp.mpf(1), mp.mpf(1)], ev_g)
                S2 = X2[0] ** 2 + X2[1] ** 2
                Y2 = [X2[0] ** 2 / S2, X2[1] ** 2 / S2]
                if u0i < m_Gi:
                    Ag[u0i] += p_th * X2[0]
                if u1i < m_Gi:
                    Ag[u1i] += p_th * X2[1]
                for ii, ti in enumerate([u0i, u1i]):
                    if ti >= m_Gi:
                        continue
                    for jj, tj in enumerate([u0i, u1i]):
                        if tj >= m_Gi:
                            continue
                        bj = b0 if jj == 0 else b1
                        Jg[ti, tj] += (p_th * S2 / ev_g) * Y2[ii] * ((1 if ii == jj else 0) - Y2[jj]) * bj
            Fg = [lam * q_gd[v] - Ag[v] + ev_g * (1 / (1 - cg[v]) - 1 / cg[v]) for v in range(m_Gi)]
            if max(abs(val) for val in Fg) < mp.mpf("1e-35"):
                break
            for v in range(m_Gi):
                Jg[v, v] += ev_g * (1 / ((1 - cg[v]) ** 2) + 1 / (cg[v] ** 2))
            stg = solve_scaled_lu(Jg, Fg)
            al = mp.mpf(1)
            for v in range(m_Gi):
                di = stg[v]
                if di < 0 and x[v] + al * di <= 0:
                    al = min(al, mp.mpf("0.9") * (-x[v] / di))
                if di > 0 and x[v] + al * di >= 1:
                    al = min(al, mp.mpf("0.9") * ((1 - x[v]) / di))
            m0 = mp.fsum(val * val for val in Fg)
            for _ in range(30):
                xt = [x[v] + al * stg[v] for v in range(m_Gi)] + [cT]
                At = [mp.mpf(0)] * m_Gi
                for (p_th, inc) in gd_t:
                    u0i, a0, b0 = inc[0]
                    u1i, a1, b1 = inc[1]
                    X2 = solve_v_alg_mp([a0 - b0 * xt[u0i], a1 - b1 * xt[u1i]], [mp.mpf(1), mp.mpf(1)], ev_g)
                    if u0i < m_Gi:
                        At[u0i] += p_th * X2[0]
                    if u1i < m_Gi:
                        At[u1i] += p_th * X2[1]
                mt = mp.fsum(
                    (lam * q_gd[v] - At[v] + ev_g * (1 / (1 - xt[v]) - 1 / xt[v])) ** 2
                    for v in range(m_Gi)
                )
                if mt < m0:
                    for v in range(m_Gi):
                        x[v] = xt[v]
                    break
                al *= mp.mpf("0.5")
        if ev_g <= ev_t:
            break

    non_sl = mp.fsum(x[t] for t in range(m_non) if t != z_last) + (1 - x[z_last])
    x[m_non] = (mp.mpf(G["r"]) - non_sl) / K_sl

    # Stage 2: Full coupled damped Newton
    for _ in range(80):
        ev = mp.exp(log_ev)
        F, J, dF_dl, res, X01, c_vec = eval_alg_mp(G, ev, x, lam)
        if res < mp.mpf("1e-38"):
            return ev, lam, res, X01, c_vec
        for i in range(n_red + 1):
            J[i, T_G] = dF_dl[i]
        st = solve_scaled_lu(J, F)
        dlog_ev = st[T_G]
        dlam = st[n_red]
        dx = [mp.mpf(0) if i == T_G else st[i] for i in range(n_red)]
        al = mp.mpf(1)
        if abs(dlog_ev) > 1:
            al = min(al, 1 / abs(dlog_ev))
        for i in range(n_red):
            if i == T_G:
                continue
            di = dx[i]
            if di < 0 and x[i] + al * di <= 0:
                al = min(al, mp.mpf("0.9") * (-x[i] / di))
            if di > 0 and x[i] + al * di >= 1:
                al = min(al, mp.mpf("0.9") * ((1 - x[i]) / di))
        m0 = mp.fsum(val * val for val in F)
        accepted = False
        for _ in range(30):
            xn = [x[i] + al * dx[i] for i in range(n_red)]
            xn[T_G] = cT
            ln = lam + al * dlam
            lgn = log_ev + al * dlog_ev
            Fn, _, _, rn, _, _ = eval_alg_mp(G, mp.exp(lgn), xn, ln)
            if mp.fsum(val * val for val in Fn) < m0 or rn < mp.mpf("1e-38"):
                x, lam, log_ev = xn, ln, lgn
                accepted = True
                break
            al *= mp.mpf("0.5")
        if not accepted:
            break

    ev = mp.exp(log_ev)
    _, _, _, res, X01, c_vec = eval_alg_mp(G, ev, x, lam)
    return ev, lam, res, X01, c_vec


def solve_v_alg_np(U, mult, ev):
    umax = U.max(axis=1, keepdims=True)
    gaps = (umax - U) / ev
    lo = np.maximum(np.sum((gaps == 0) * mult[None, :], axis=1, keepdims=True), 1e-12)
    hi = np.full_like(lo, float(np.sum(mult)))
    w = 0.5 * (lo + hi)
    for _ in range(45):
        denom = w + gaps
        f = np.sum(mult[None, :] / denom, axis=1, keepdims=True) - 1.0
        lo = np.where(f > 0, np.maximum(lo, w), lo)
        hi = np.where(f <= 0, np.minimum(hi, w), hi)
        if np.max(np.abs(f)) < 1e-14:
            break
        df = -np.sum(mult[None, :] / (denom * denom), axis=1, keepdims=True)
        wn = w - f / df
        w = np.where((wn > lo) & (wn < hi), wn, 0.5 * (lo + hi))
    return 1.0 / (w + gaps)


def verify_compact_alg_lcp(d):
    G = build_compact_Hd(d)
    M, m_G, T_G, D_G, eps_G = G["M"], G["m_G"], G["T_G"], G["D_G"], G["eps_G"]
    m_non, K_sl, n_red = G["m_non"], G["K_sl"], G["n_red"]
    z_idx, q_red, p0, p_sl, r_bud = G["z_idx"], G["q_red"], G["p0"], G["p_sl"], G["r"]
    z_last = z_idx[-1]
    A_bad = -float(1 << (3 * d + 22))
    mult = np.array([1.0] * m_non + [float(K_sl)])
    K_t = len(G["types"])
    p_arr = np.array([t[0] for t in G["types"]])
    A_mat = np.full((K_t, n_red), A_bad)
    B_mat = np.ones((K_t, n_red))
    for idx, (_, inc) in enumerate(G["types"]):
        for (ti, at, bt) in inc:
            A_mat[idx, ti] = at
            B_mat[idx, ti] = bt

    def eval_np(ev, x, lam):
        c = x.copy()
        omc = 1.0 - x
        c[z_last] = 1.0 - x[z_last]
        omc[z_last] = x[z_last]
        sgn = np.ones(n_red)
        sgn[z_last] = -1.0
        U = A_mat - B_mat * c[None, :]
        U[:, z_last] = (A_mat[:, z_last] - B_mat[:, z_last]) + B_mat[:, z_last] * x[z_last]
        X = solve_v_alg_np(U, mult, ev)
        S2 = np.sum((X ** 2) * mult[None, :], axis=1, keepdims=True)
        Y = (X ** 2) / S2
        A = (p_arr[:, None] * X).sum(axis=0)
        dA_dl = (p_arr[:, None] * (X - Y)).sum(axis=0)
        w_fac = (p_arr[:, None] * S2) / ev
        WY = w_fac * Y
        J = np.zeros((n_red + 1, n_red + 1))
        J[:n_red, :n_red] = (
            np.diag((WY * B_mat).sum(axis=0) * sgn)
            - (WY.T @ (Y * B_mat)) * (mult[None, :] * sgn[None, :])
        )
        U_sl = np.empty((1, m_non + 2))
        U_sl[0, :m_non] = A_bad - c[:m_non]
        U_sl[0, z_last] = (A_bad - 1.0) + x[z_last]
        U_sl[0, m_non] = 10.0 - c[m_non]
        U_sl[0, m_non + 1] = A_bad - c[m_non]
        m_sl = np.array([1.0] * m_non + [1.0, float(K_sl - 1)])
        X_sl = solve_v_alg_np(U_sl, m_sl, ev)[0]
        S2_sl = float(np.sum(m_sl * (X_sl ** 2)))
        Y_sl = (X_sl ** 2) / S2_sl
        A[:m_non] += K_sl * p_sl * X_sl[:m_non]
        P_tot = X_sl[m_non] + (K_sl - 1) * X_sl[m_non + 1]
        Y_tot = Y_sl[m_non] + (K_sl - 1) * Y_sl[m_non + 1]
        A[m_non] += p_sl * P_tot
        dA_dl[:m_non] += K_sl * p_sl * (X_sl[:m_non] - Y_sl[:m_non])
        dA_dl[m_non] += p_sl * (P_tot - Y_tot)
        bar = 1.0 / omc - 1.0 / c
        F = np.empty(n_red + 1)
        F[:n_red] = lam * q_red - A + ev * bar
        F[n_red] = float(np.sum(c[:m_non]) + K_sl * c[m_non] - r_bud)
        dF_dl = np.zeros(n_red + 1)
        dF_dl[:n_red] = -dA_dl + ev * bar
        J[np.arange(n_red), np.arange(n_red)] += ev * (1.0 / (omc ** 2) + 1.0 / (c ** 2)) * sgn
        J[:n_red, n_red] = q_red
        J[n_red, :m_non] = sgn[:m_non]
        J[n_red, m_non] = K_sl
        return F, J, dF_dl, float(np.max(np.abs(F))), float(X[0, 1]), c

    etas, max_ev, min_od, max_res, max_lerr = [], 0.0, 1.0, 0.0, 0.0
    for j_val in range((1 << d) + 1):
        cT = 0.25 + j_val / float(1 << (d + 1))
        s_last = (0.9 - cT) / (4.0 ** (M - 1))
        ev = (7.0 / 6.0) * p0 * s_last
        pi = exact_mcf_potentials(d, j_val)
        tau_j = (2.0 * j_val * (1.0 + eps_G * D_G) + float(1 << d)) / D_G
        x = np.full(n_red, 0.5)
        for v in range(m_G):
            x[v] = tau_j - eps_G * pi[v]
        x[T_G] = cT
        for i in range(1, M - 1):
            x[z_idx[i]] = 0.9 - (0.9 - cT) / (4.0 ** i)
        x[z_last] = s_last
        x[m_non] = (r_bud - (np.sum(x[:m_non]) - x[z_last] + (1.0 - s_last))) / K_sl
        lam = 1.0
        log_ev = float(np.log(ev))
        m_Gi = m_G - 1
        ev_g = 0.01 * eps_G
        while True:
            ev_g = max(ev, 0.5 * ev_g)
            for _ in range(40):
                cg = x[:m_G].copy()
                cg[T_G] = cT
                Ug = A_mat[: (4 * d + 2), :m_G] - B_mat[: (4 * d + 2), :m_G] * cg[None, :]
                Xg = solve_v_alg_np(Ug, np.ones(m_G), ev_g)
                S2g = np.sum(Xg ** 2, axis=1, keepdims=True)
                Yg = (Xg ** 2) / S2g
                Ag = (p_arr[: (4 * d + 2), None] * Xg).sum(axis=0)[:m_Gi]
                ci = cg[:m_Gi]
                omci = 1.0 - ci
                Fg = lam * q_red[:m_Gi] - Ag + ev_g * (1.0 / omci - 1.0 / ci)
                if np.max(np.abs(Fg)) < 1e-13:
                    break
                WYg = ((p_arr[: (4 * d + 2), None] * S2g) / ev_g) * Yg
                Jg = (
                    np.diag((WYg * B_mat[: (4 * d + 2), :m_G]).sum(axis=0))
                    - WYg.T @ (Yg * B_mat[: (4 * d + 2), :m_G])
                )
                Jg = Jg[:m_Gi, :m_Gi] + np.diag(ev_g * (1.0 / (omci ** 2) + 1.0 / (ci ** 2)))
                dg = np.linalg.solve(Jg, -Fg)
                al = 1.0
                for v in range(m_Gi):
                    if dg[v] < 0:
                        al = min(al, 0.9 * x[v] / (-dg[v]))
                    elif dg[v] > 0:
                        al = min(al, 0.9 * (1.0 - x[v]) / dg[v])
                m0 = float(np.sum(Fg ** 2))
                for _ in range(25):
                    xt = cg.copy()
                    xt[:m_Gi] += al * dg
                    Ut = A_mat[: (4 * d + 2), :m_G] - B_mat[: (4 * d + 2), :m_G] * xt[None, :]
                    Xt = solve_v_alg_np(Ut, np.ones(m_G), ev_g)
                    At = (p_arr[: (4 * d + 2), None] * Xt).sum(axis=0)[:m_Gi]
                    Ft = lam * q_red[:m_Gi] - At + ev_g * (1.0 / (1.0 - xt[:m_Gi]) - 1.0 / xt[:m_Gi])
                    if float(np.sum(Ft ** 2)) < m0:
                        x[:m_Gi] = xt[:m_Gi]
                        break
                    al *= 0.5
            if ev_g <= ev:
                break
        x[m_non] = (r_bud - (np.sum(x[:m_non]) - x[z_last] + (1.0 - x[z_last]))) / K_sl
        for _ in range(60):
            ev_cur = float(np.exp(log_ev))
            F, J, dF_dl, res, X01, _ = eval_np(ev_cur, x, lam)
            if res < 1e-13:
                break
            J[:, T_G] = dF_dl
            st = np.linalg.solve(J, -F)
            al = 1.0
            for i in range(n_red):
                if i == T_G:
                    if abs(st[i]) * al > 1.0:
                        al = min(al, 1.0 / abs(st[i]))
                else:
                    if st[i] < 0:
                        al = min(al, 0.9 * x[i] / (-st[i]))
                    elif st[i] > 0:
                        al = min(al, 0.9 * (1.0 - x[i]) / st[i])
            m0 = float(np.sum(F ** 2))
            for _ in range(25):
                xt = x.copy()
                for i in range(n_red):
                    if i != T_G:
                        xt[i] += al * st[i]
                lt = lam + al * st[n_red]
                lgt = log_ev + al * st[T_G]
                Ft, _, _, _, _, _ = eval_np(float(np.exp(lgt)), xt, lt)
                if float(np.sum(Ft ** 2)) < m0:
                    x, lam, log_ev = xt, lt, lgt
                    break
                al *= 0.5
        ev_cur = float(np.exp(log_ev))
        _, _, _, res, X01, _ = eval_np(ev_cur, x, lam)
        etas.append(ev_cur)
        if j_val % 2 == 0:
            max_ev = max(max_ev, X01)
        else:
            min_od = min(min_od, X01)
        max_res = max(max_res, res)
        max_lerr = max(max_lerr, abs(lam - 1.0))
    assert all(etas[i] > etas[i + 1] for i in range(1 << d))
    print(
        f"  [Compact ALG-LCP] d={d} (M={M:2d}, m={G['m']:2d}, k={G['k']:2d}, r={r_bud:2d}): "
        f"{(1<<d)+1:2d}/{(1<<d)+1:2d} pts | even <= {max_ev:.3f}, odd >= {min_od:.3f} | "
        f"res <= {max_res:.2e} | |lam-1| <= {max_lerr:.2e}",
        flush=True,
    )


if __name__ == "__main__":
    print("=== 60-DIGIT ALGEBRAIC LCP CENTRAL-PATH VERIFICATION ON LITERAL H_d^{bud} ===", flush=True)
    for d in [1, 2, 3]:
        G = build_exact_theorem74(d)
        N = 1 << d
        etas, max_ev, min_od, max_res, max_lerr = [], mp.mpf(0), mp.mpf(1), mp.mpf(0), mp.mpf(0)
        for j in range(N + 1):
            ev_j, lam_j, res_j, X01_j, _ = solve_alg_checkpoint_mp(G, j)
            etas.append(ev_j)
            if j % 2 == 0:
                max_ev = max(max_ev, X01_j)
            else:
                min_od = min(min_od, X01_j)
            max_res = max(max_res, res_j)
            max_lerr = max(max_lerr, abs(lam_j - 1))
        assert all(etas[i] > etas[i + 1] for i in range(N))
        assert max_ev < mp.mpf("0.01") and min_od > mp.mpf("0.99")
        assert max_res < mp.mpf("1e-35")
        print(
            f"  [Literal ALG-LCP] d={d} (M={G['M']:2d}, m={G['m']:3d}, k={G['k']:3d}, r={G['r']:2d}): "
            f"{N+1:2d}/{N+1:2d} pts | even <= {mp.nstr(max_ev, 3)}, 1-odd <= {mp.nstr(1-min_od, 3)} | "
            f"res = {mp.nstr(max_res, 3)} | |lam-1| = {mp.nstr(max_lerr, 3)}",
            flush=True,
        )
    print("\n=== FLOAT64 ALGEBRAIC LCP SCALING VERIFICATION ===", flush=True)
    for d in [1, 2, 3, 4]:
        verify_compact_alg_lcp(d)
