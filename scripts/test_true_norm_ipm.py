"""
Compare the historical two-phase homotopy experiment and an adaptive
entropic interior-point method on the literal G_d games in Section 4.2.
The rational pivot experiment perturbs only the priors. The revised
general algorithm also perturbs intercepts. Table 3 reports measurements
for d = 1,...,9 at budgets r = d + 1 and r = m - 1. These finite samples
do not establish asymptotic iteration bounds.
"""

import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_exact_rational_Gd import build_literal_Gd_rational
from verify_exp_security_game import solve_two_phase_homotopy_exact


def solve_ipm_true_norm(r, w, p, a, b, eta_end=1e-7, max_outer=400):
    """Return the corrected endpoint and work counts, raising on incomplete runs."""
    if not np.isfinite(eta_end) or eta_end <= 0:
        raise ValueError("eta_end must be positive and finite")
    k, m = a.shape
    w_scale = float(np.mean(w))
    w_n = w / w_scale
    ab_scale = float(np.max(b))
    # Shift row baseline out of a so float64 retains full 53-bit precision on O(eps) gaps
    a_shift = a - np.max(a, axis=1, keepdims=True)
    a_n = a_shift / ab_scale
    b_n = b / ab_scale

    eta = max(10.0, float(np.max(np.abs(a_n))) * 2.0)
    eta_target = eta_end / ab_scale
    c = np.full(m, float(r) / m, dtype=float)
    lam = float(np.mean(w_n) / m)

    def eval_FG(c_v, lam_v, eta_v):
        U = (a_n - b_n * c_v[None, :]) / eta_v
        U_max = U.max(axis=1, keepdims=True)
        logX_raw = U - U_max
        expU = np.exp(np.maximum(logX_raw, -700.0))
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
        diag_add = pbX.sum(axis=0) / eta_v + eta_v * (1.0 / ((1.0 - c_v) ** 2) + 1.0 / (c_v ** 2))
        Jcc[np.arange(m), np.arange(m)] += diag_add
        M = np.zeros((m + 1, m + 1))
        M[:m, :m] = Jcc
        M[:m, m] = 1.0 / w_n
        M[m, :m] = 1.0
        return M

    def correct(c_v, lam_v, eta_v):
        its = 0
        for _ in range(40):
            F, G, X, logX = eval_FG(c_v, lam_v, eta_v)
            if max(float(np.max(np.abs(F))), abs(G)) < 1e-11:
                return c_v, lam_v, X, logX, its, True
            its += 1
            M = build_M(c_v, X, eta_v)
            rhs = np.empty(m + 1)
            rhs[:m] = -F
            rhs[m] = -G
            try:
                sol = np.linalg.solve(M, rhs)
            except np.linalg.LinAlgError:
                return c_v, lam_v, X, logX, its, False
            dc, dlam = sol[:m], sol[m]
            alpha = 1.0
            for t in range(m):
                if dc[t] < 0:
                    alpha = min(alpha, 0.9 * c_v[t] / (-dc[t]))
                elif dc[t] > 0:
                    alpha = min(alpha, 0.9 * (1.0 - c_v[t]) / dc[t])
            f0 = float(np.sum(F ** 2) + G ** 2)
            for _ in range(25):
                cn = c_v + alpha * dc
                ln = lam_v + alpha * dlam
                Fn, Gn, _, _ = eval_FG(cn, ln, eta_v)
                ft = float(np.sum(Fn ** 2) + Gn ** 2)
                if ft < f0 * (1.0 - 1e-4 * alpha) or ft < 1e-24:
                    c_v, lam_v = cn, ln
                    break
                alpha *= 0.5
            else:
                c_v, lam_v = c_v + alpha * dc, lam_v + alpha * dlam
        F, G, X, logX = eval_FG(c_v, lam_v, eta_v)
        return c_v, lam_v, X, logX, its, (max(float(np.max(np.abs(F))), abs(G)) < 1e-8)

    c, lam, X, logX, tot_newt, ok = correct(c, lam, eta)
    if not ok:
        # Allow one more Newton batch at the initial barrier before any predictor.
        c, lam, X, logX, extra, ok = correct(c, lam, eta)
        tot_newt += extra
        if not ok:
            raise RuntimeError(f"Initial IPM correction failed after retry at eta={eta:g}")
    max_kappa = 0.0
    outer_steps = 0

    while eta > eta_target and outer_steps < max_outer:
        outer_steps += 1
        mean_logX = np.sum(X * logX, axis=1, keepdims=True)
        L_logX = X * (logX - mean_logX)
        eta_dF = (p @ L_logX) + eta * (1.0 / (1.0 - c) - 1.0 / c)
        M = build_M(c, X, eta)
        rhs = np.zeros(m + 1)
        rhs[:m] = -eta_dF
        try:
            tan = np.linalg.solve(M, rhs)
        except np.linalg.LinAlgError as exc:
            raise RuntimeError(f"IPM tangent solve failed at step {outer_steps}, eta={eta:g}") from exc
        dc_unit = -tan[:m]
        dlam_unit = -tan[m]

        dU_c = -(b_n * dc_unit[None, :]) / eta
        mean_dUc = np.sum(X * dU_c, axis=1, keepdims=True)
        dlogX_tot = (dU_c - mean_dUc) + (logX - mean_logX)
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
            raise RuntimeError(f"IPM correction failed at step {outer_steps}, eta={eta:g}")

    if eta > eta_target:
        raise RuntimeError(
            f"IPM step limit reached after {outer_steps} steps at eta={eta:g}, target={eta_target:g}"
        )
    return c, X, lam * w_scale, outer_steps, tot_newt, max_kappa


def bne_error(r, w, p, a, b, c, X, lam):
    a_shift = a - np.max(a, axis=1, keepdims=True)
    U = a_shift - b * c[None, :]
    vmax = U.max(axis=1)
    att_err = float(np.max(X * (vmax[:, None] - U)))
    g = w * (p @ X)
    def_err = float(np.max(np.maximum(c * np.maximum(0.0, lam - g), (1.0 - c) * np.maximum(0.0, g - lam))))
    bud_err = abs(float(c.sum() - r))
    return max(att_err, def_err, bud_err)


def build_literal_Gd_float(d):
    m, k, w_q, p_q, a_q, b_q, eps_q, *_ = build_literal_Gd_rational(d)
    w = np.array([float(v) for v in w_q], dtype=float)
    p = np.array([float(v) for v in p_q], dtype=float)
    a = np.array([[float(v) for v in row] for row in a_q], dtype=float)
    b = np.array([[float(v) for v in row] for row in b_q], dtype=float)
    return m, k, w, p, a, b, float(eps_q)


if __name__ == "__main__":
    print("=== LITERAL G_d COMPARISON (r = d + 1 midpoint & r = m - 1) PRIOR-ONLY HOMOTOPY vs. M-MATRIX IPM ===")
    for d in range(1, 10):
        m, k, w_q, p_q, a_q, b_q, *_ = build_literal_Gd_rational(d)
        _, _, w, p, a, b, eps = build_literal_Gd_float(d)
        r_mid = d + 1
        r_full = m - 1
        if d <= 8:
            tp_mid, cp_mid, _, _, _ = solve_two_phase_homotopy_exact(m, k, w_q, p_q, a_q, b_q, r_mid)
            tp_full, cp_full, _, _, _ = solve_two_phase_homotopy_exact(m, k, w_q, p_q, a_q, b_q, r_full)
            hom_str = f"mid={tp_mid:3d}({cp_mid:3d}), full={tp_full:3d}({cp_full:3d})"
        else:
            tp_full, cp_full, _, _, _ = solve_two_phase_homotopy_exact(m, k, w_q, p_q, a_q, b_q, r_full)
            tp_mid, cp_mid, _, _, _ = solve_two_phase_homotopy_exact(m, k, w_q, p_q, a_q, b_q, r_mid)
            hom_str = f"mid={tp_mid:3d}({cp_mid:3d}), full={tp_full:4d}({cp_full:4d})"

        c, X, lam, ost, nit, kap = solve_ipm_true_norm(r_mid, w, p, a, b, eta_end=1e-8)
        err = bne_error(r_mid, w, p, a, b, c, X, lam)
        c2, X2, lam2, ost2, nit2, kap2 = solve_ipm_true_norm(r_full, w, p, a, b, eta_end=1e-8)
        err2 = bne_error(r_full, w, p, a, b, c2, X2, lam2)
        print(
            f"  d={d} (m={m:2d}): Homotopy [{hom_str}] | "
            f"IPM(r=d+1): out={ost:2d}, Newt={nit:3d}, kap={kap:4.2f}, err={err:.2e} | "
            f"IPM(r=m-1): out={ost2:2d}, Newt={nit2:3d}, kap={kap2:4.2f}, err={err2:.2e}"
        )
