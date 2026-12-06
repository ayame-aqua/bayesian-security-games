import numpy as np

def solve_ipm_true_norm(r, w, p, a, b, eta_end=1e-7, max_outer=400):
    """
    Predictor-Corrector M-Matrix Central-Path IPM using the TRUE active softmax step norm:
      Instead of max_th b_{th, t} (which includes dead types with X_{th, t} = 0!),
      compute the actual change in log-probabilities on active entries:
        dlogX_{th, t} = -(b_{th, t} dc_t)/eta + sum_s X_{th, s} (b_{th, s} dc_s)/eta
      Only entries with X_{th, t} > 1e-12 (or newly activating entries where logX + dlogX > -10) matter!
      Even simpler & 100% exact: measure max_{th} || X_th * dlogX_th ||_1 (total variation step of X_th)
      AND max_{th, t: X_{th,t} > 1e-8} |dlogX_{th, t}|, AND barrier step |dc_t| / min(c_t, 1-c_t)!
    """
    k, m = a.shape
    w_scale = float(np.mean(w))
    w_n = w / w_scale
    ab_scale = float(np.max(b))
    a_n = a / ab_scale
    b_n = b / ab_scale

    eta = max(10.0, float(np.max(np.abs(a_n))) * 2.0)
    eta_target = eta_end / ab_scale
    c = np.full(m, float(r) / m, dtype=float)
    lam = float(np.mean(w_n) / m)

    def eval_FG(c_v, lam_v, eta_v):
        U = (a_n - b_n * c_v[None, :]) / eta_v
        U_max = U.max(axis=1, keepdims=True)
        logX_raw = U - U_max
        expU = np.exp(logX_raw)
        Z = expU.sum(axis=1, keepdims=True)
        X = expU / Z
        logX = logX_raw - np.log(Z)
        A = p @ X
        bar = eta_v * (1.0 / (1.0 - c_v) - 1.0 / c_v)
        F = lam_v / w_n - A + bar
        G = float(c_v.sum() - r)
        return F, G, X, logX

    def build_M(c_v, X, eta_v):
        pbX = p[:, None] * b_n * X
        Jcc = -(X.T @ pbX) / eta_v
        diag_add = pbX.sum(axis=0) / eta_v + eta_v * (1.0 / ((1.0 - c_v)**2) + 1.0 / (c_v**2))
        Jcc[np.arange(m), np.arange(m)] += diag_add
        M = np.zeros((m + 1, m + 1))
        M[:m, :m] = Jcc
        M[:m, m] = 1.0 / w_n
        M[m, :m] = 1.0
        return M

    def correct(c_v, lam_v, eta_v):
        its = 0
        for _ in range(30):
            F, G, X, logX = eval_FG(c_v, lam_v, eta_v)
            if max(float(np.max(np.abs(F))), abs(G)) < 1e-11:
                return c_v, lam_v, X, logX, its, True
            its += 1
            M = build_M(c_v, X, eta_v)
            rhs = np.empty(m + 1); rhs[:m] = -F; rhs[m] = -G
            try:
                sol = np.linalg.solve(M, rhs)
            except np.linalg.LinAlgError:
                return c_v, lam_v, X, logX, its, False
            dc, dlam = sol[:m], sol[m]
            alpha = 1.0
            for t in range(m):
                if dc[t] < 0: alpha = min(alpha, 0.9 * c_v[t] / (-dc[t]))
                elif dc[t] > 0: alpha = min(alpha, 0.9 * (1.0 - c_v[t]) / dc[t])
            f0 = float(np.sum(F**2) + G**2)
            for _ in range(20):
                cn = c_v + alpha * dc; ln = lam_v + alpha * dlam
                Fn, Gn, _, _ = eval_FG(cn, ln, eta_v)
                ft = float(np.sum(Fn**2) + Gn**2)
                if ft < f0 * (1.0 - 1e-4 * alpha) or ft < 1e-24:
                    c_v, lam_v = cn, ln
                    break
                alpha *= 0.5
            else:
                c_v, lam_v = c_v + alpha * dc, lam_v + alpha * dlam
        F, G, X, logX = eval_FG(c_v, lam_v, eta_v)
        return c_v, lam_v, X, logX, its, (max(float(np.max(np.abs(F))), abs(G)) < 1e-8)

    c, lam, X, logX, tot_newt, ok = correct(c, lam, eta)
    max_kappa = 0.0
    outer_steps = 0

    while eta > eta_target and outer_steps < max_outer:
        outer_steps += 1
        mean_logX = np.sum(X * logX, axis=1, keepdims=True)
        L_logX = X * (logX - mean_logX)
        eta_dF = (p @ L_logX) + eta * (1.0 / (1.0 - c) - 1.0 / c)
        M = build_M(c, X, eta)
        rhs = np.zeros(m + 1); rhs[:m] = -eta_dF
        try:
            tan = np.linalg.solve(M, rhs)
        except np.linalg.LinAlgError:
            break
        dc_unit = -tan[:m]
        dlam_unit = -tan[m]

        # TRUE active softmax curvature:
        # Under delta, dU = -(b_n * dc_unit)/eta + (-logX) * 1? Wait: eta -> (1-delta)*eta also rescales U by +delta*U!
        # Full d(logX)/d(-log eta) = -(b_n * dc_unit)/eta - (logX - mean_logX)!
        dU_c = -(b_n * dc_unit[None, :]) / eta
        mean_dUc = np.sum(X * dU_c, axis=1, keepdims=True)
        dlogX_tot = (dU_c - mean_dUc) + (logX - mean_logX)
        # Measure active change weighted by sqrt(X) or on X > 1e-6:
        kappa_soft = float(np.max(np.sum(X * np.abs(dlogX_tot), axis=1)))
        kappa_bar = float(np.max(np.abs(dc_unit) / np.minimum(c, 1.0 - c)))
        kappa = max(kappa_soft, kappa_bar, 1e-12)
        if kappa > max_kappa:
            max_kappa = kappa

        delta = min(0.5, 0.5 / kappa)
        eta_next = max(eta_target, eta * (1.0 - delta))
        actual_delta = (eta - eta_next) / eta
        c_pred = np.clip(c + actual_delta * dc_unit, 1e-14, 1.0 - 1e-14)
        lam_pred = lam + actual_delta * dlam_unit
        c, lam, X, logX, it_c, ok_c = correct(c_pred, lam_pred, eta_next)
        tot_newt += it_c
        eta = eta_next
        if not ok_c:
            break

    return c, X, lam * w_scale, outer_steps, tot_newt, max_kappa

def bne_error(r, w, p, a, b, c, X, lam):
    U = a - b * c[None, :]
    vmax = U.max(axis=1)
    att_err = float(np.max(X * (vmax[:, None] - U)))
    g = w * (p @ X)
    def_err = float(np.max(np.maximum(c * np.maximum(0.0, lam - g), (1.0 - c) * np.maximum(0.0, g - lam))))
    bud_err = abs(float(c.sum() - r))
    return max(att_err, def_err, bud_err)

if __name__ == '__main__':
    print("=== TRUE-NORM Adaptive M-Matrix IPM on EXTREME-SLOPE Games (b, w, p in [1, 10^4]) ===")
    rng = np.random.default_rng(2026)
    for (m, k) in [(6, 6), (10, 12), (20, 25), (40, 45), (60, 60)]:
        errs, osts, nits, kaps = [], [], [], []
        for trial in range(5):
            r = m // 2
            w = np.exp(rng.uniform(0, 9, size=m))   # up to ~8000!
            p = np.exp(rng.uniform(0, 9, size=k)); p /= p.sum()
            b = np.exp(rng.uniform(0, 9, size=(k, m)))
            a = b * rng.uniform(0.2, 0.8, size=(1, m)) + rng.uniform(-1, 1, size=(k, m))
            c, X, lam, ost, nit, kap = solve_ipm_true_norm(r, w, p, a, b, eta_end=1e-6)
            errs.append(bne_error(r, w, p, a, b, c, X, lam))
            osts.append(ost); nits.append(nit); kaps.append(kap)
        print(f"  m={m:2d}, k={k:2d}: MAX BNE err = {max(errs):.2e} | outer={int(np.median(osts)):3d}/{max(osts):3d} | Newton={int(np.median(nits)):3d}/{max(nits):3d} | max_kappa={max(kaps):6.2f}")

    # Test on G_d (d=1..9) cleanly (self-contained, no external imports):
    def build_exp_game_clean(d):
        edges = [(0, 1, 1, 1)]
        for kk in range(1, d + 1):
            sp, tp = 2*(kk-1), 2*(kk-1)+1
            sc, tc = 2*kk, 2*kk+1
            C = 1 << (kk - 1); M = 1 << kk
            edges.extend([(sc, sp, C, 0), (tp, tc, C, 0), (sc, tp, C, M), (sp, tc, C, M)])
        n_verts = 2*d + 2; S = 2*d; T = 2*d + 1; F = 1 << d
        all_edges = [(u, v, cap, (0.001 if cost == 0 else float(cost)), 0.0) for (u, v, cap, cost) in edges]
        all_edges.append((S, T, F, -0.5, float(1 << (d + 1))))
        m = n_verts; k = len(all_edges)
        raw_p = np.array([e[2] for e in all_edges], dtype=float)
        raw_q = np.zeros(m, dtype=float)
        for (u, v, cap, _, _) in all_edges: raw_q[u] += cap
        raw_q[S] -= F; raw_q[T] += F
        tot = raw_p.sum()
        p = raw_p / tot; q = raw_q / tot; w = 1.0 / q
        eps = 1.0 / (50.0 * (m**2) * (1 << (d + 2)))
        M_big = float(1 << (d + 4))
        a = np.full((k, m), 10.0 - eps * M_big, dtype=float)
        b = np.ones((k, m), dtype=float)
        for idx, (u, v, cap, C_e, D_e) in enumerate(all_edges):
            a[idx, u] = 10.0; b[idx, u] = 1.0
            a[idx, v] = 10.0 - eps * C_e; b[idx, v] = 1.0 + eps * D_e
        return m - 1, w, p, a, b

    print("\n=== TRUE-NORM Adaptive M-Matrix IPM on EXPONENTIAL HOMOTOPY FAMILY G_d (d=1..9) ===")
    for d in range(1, 10):
        r, w, p, a, b = build_exp_game_clean(d)
        m = len(w)
        eps = 1.0 / (50.0 * (m**2) * (1 << (d + 2)))
        c, X, lam, ost, nit, kap = solve_ipm_true_norm(r, w, p, a, b, eta_end=max(1e-10, eps * 1e-2))
        err = bne_error(r, w, p, a, b, c, X, lam)
        print(f"  d={d} (m={m:2d}): Homotopy > {2*(1<<d):4d} | True-Norm IPM: outer={ost:3d}, Newton={nit:3d}, max_kappa={kap:5.2f} | BNE err={err:.2e}")
