"""
Direct head-to-head benchmark of the adaptive arc-tracking M-matrix IPM
(exact same tangent-predictor step controller as Table 2 / test_true_norm_ipm.py:
kappa = max(kappa_soft, kappa_bar), delta = min(0.5, 0.5 / kappa))
on the compact integer-budget oscillating family H_d^{bud} (d = 1..4) across
the launch window [eta_lo, eta_hi] (where eta_hi / eta_lo = 200).

Demonstrates empirically:
  1. The adaptive arc-tracking IPM (which solved G_d in <= 32 outer steps in Table 2)
     suffers exponential outer-step growth and massive tangent stiffness max(kappa)
     across [eta_lo, eta_hi] on H_d^{bud}, mirroring Corollaries 7.5 & 7.8.
  2. By contrast, discontinuous geometric cooling (eta <- eta / 2 with multi-step
     damped Newton re-centering) crosses the factor-200 window in 8 outer steps
     without tracking intermediate oscillations (Remarks 7.6 & 7.9).
"""

import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_Hd_theorem6 import build_compact_Hd, eval_reduced
from generate_oscillation_plot_data import solve_at_cT


def compute_kappa_and_tangent(G, ev, x, lam):
    """Compute exact unit tangent (dx/d(-ln eta), dlam/d(-ln eta)) and Table-2 stiffness kappa."""
    res, J, dF_dlogev, _, _, c, omc = eval_reduced(G, ev, x, lam)
    # Since F(x(t), lam(t), exp(-t)) = 0 where t = -ln(eta),
    # J * [dx/dt; dlam/dt] = dF/d(ln eta) = dF_dlogev.
    tan = np.linalg.solve(J, dF_dlogev)
    dx_dt = tan[:-1]
    dlam_dt = float(tan[-1])

    m_non = G["m_non"]
    K_sl = G["K_sl"]
    n_red = G["n_red"]
    z_last = G["z_idx"][-1]
    types = G["types"]

    c = x.copy()
    omc = 1.0 - x
    c[z_last] = 1.0 - x[z_last]
    omc[z_last] = x[z_last]
    dc_dt = dx_dt.copy()
    dc_dt[z_last] = -dx_dt[z_last]

    mult = np.ones(n_red, dtype=float)
    mult[m_non] = float(K_sl)

    # Barrier stiffness: max_t |dc_t/dt| / min(c_t, 1 - c_t)
    kappa_bar = float(np.max(np.abs(dc_dt) / np.minimum(c, omc)))

    # Softmax stiffness: max_theta sum_t X_{theta,t} |d(log X_{theta,t})/dt|
    base_u = (-60.0 - c) / ev
    base_u[z_last] = (-61.0 + x[z_last]) / ev
    kappa_soft = 0.0
    for _, inc in types:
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
        e_vec = np.where(du > -700.0, np.exp(np.maximum(du, -700.0)), 0.0)
        Z = float(np.sum(mult * e_vec))
        X_s = e_vec / Z
        act = np.nonzero(X_s)[0]
        # d(U/eta)/dt = (-b * dc/dt)/eta + U/eta  (shifted by umax cancels in centering)
        d_arg = (-b_vec[act] * dc_dt[act]) / ev + du[act]
        mean_d = float(np.sum(mult[act] * X_s[act] * d_arg))
        ks = float(np.sum(mult[act] * X_s[act] * np.abs(d_arg - mean_d)))
        if ks > kappa_soft:
            kappa_soft = ks

    # Coverage-space barrier-scaled speed: (1/eta) * ||dc/d(-ln eta)||_inf
    c_speed = float(np.max(np.abs(dc_dt))) / ev
    return dx_dt, dlam_dt, max(kappa_soft, kappa_bar, 1e-12), c_speed


def correct_fixed_eta(G, ev, x, lam, max_iter=60, tol=1e-10):
    """Damped Newton corrector at fixed barrier parameter ev."""
    x = x.copy()
    lam = float(lam)
    its = 0
    for _ in range(max_iter):
        res, J, _, nrm, X01, _, _ = eval_reduced(G, ev, x, lam)
        if nrm < tol:
            return x, lam, X01, its, True
        its += 1
        try:
            step = np.linalg.solve(J, -res)
        except np.linalg.LinAlgError:
            return x, lam, X01, its, False
        dx, dl = step[:-1], float(step[-1])
        alpha = 1.0
        for i in range(len(x)):
            if dx[i] < 0:
                alpha = min(alpha, 0.9 * x[i] / (-dx[i]))
            elif dx[i] > 0:
                alpha = min(alpha, 0.9 * (1.0 - x[i]) / dx[i])
        f0 = float(np.dot(res, res))
        for _ in range(12):
            xn = x + alpha * dx
            ln = lam + alpha * dl
            rn, _, _, _, _, _, _ = eval_reduced(G, ev, xn, ln)
            fn = float(np.dot(rn, rn))
            if fn < f0 * (1.0 - 1e-4 * alpha) or fn < 1e-24:
                x, lam = xn, ln
                break
            alpha *= 0.5
        else:
            return x, lam, X01, its, False
    _, _, _, nrm, X01, _, _ = eval_reduced(G, ev, x, lam)
    return x, lam, X01, its, (nrm < 1e-7)


def run_adaptive_window(G, x_start, lam_start, ev_hi, ev_lo, max_outer=600, newt_budget=8):
    """Run Table-2 adaptive predictor-corrector IPM from ev_hi down to ev_lo with step backtracking."""
    x = x_start.copy()
    lam = float(lam_start)
    ev = float(ev_hi)
    outer = 0
    tot_newt = 0
    max_kap = 0.0
    max_cspeed = 0.0
    flips = 0
    _, _, _, _, prev_x01, _, _ = eval_reduced(G, ev, x, lam)
    state = 0 if prev_x01 < 0.5 else 1

    while ev > ev_lo * (1.0 + 1e-12) and outer < max_outer:
        dx_dt, dlam_dt, kap, cspeed = compute_kappa_and_tangent(G, ev, x, lam)
        if kap > max_kap:
            max_kap = kap
        if cspeed > max_cspeed:
            max_cspeed = cspeed
        # Start from Table-2 step law delta = min(0.5, 0.5 / kap) and backtrack if Newton corrector exceeds budget
        delta = min(0.5, 0.5 / kap)
        accepted = False
        for _ in range(40):
            ev_next = max(ev_lo, ev * (1.0 - delta))
            dt = float(np.log(ev / ev_next))
            alpha_p = 1.0
            for i in range(len(x)):
                dxi = dt * dx_dt[i]
                if dxi < 0:
                    alpha_p = min(alpha_p, 0.9 * x[i] / (-dxi))
                elif dxi > 0:
                    alpha_p = min(alpha_p, 0.9 * (1.0 - x[i]) / dxi)
            x_pred = x + alpha_p * dt * dx_dt
            lam_pred = lam + alpha_p * dt * dlam_dt
            x_new, lam_new, x01, nit, ok = correct_fixed_eta(
                G, ev_next, x_pred, lam_pred, max_iter=newt_budget, tol=1e-9
            )
            tot_newt += nit
            if ok:
                x, lam, ev = x_new, lam_new, ev_next
                outer += 1
                accepted = True
                if state == 0 and x01 > 0.75:
                    flips += 1
                    state = 1
                elif state == 1 and x01 < 0.25:
                    flips += 1
                    state = 0
                break
            delta *= 0.5
        if not accepted:
            break

    return outer, tot_newt, max_kap, max_cspeed, flips, (ev <= ev_lo * (1.0 + 1e-9))


def run_geometric_halving(G, x_start, lam_start, ev_hi, ev_lo):
    """Discontinuous geometric cooling eta <- eta / 2 with multi-step damped Newton."""
    x = x_start.copy()
    lam = float(lam_start)
    ev = float(ev_hi)
    outer = 0
    tot_newt = 0
    ok = True
    while ev > ev_lo * (1.0 + 1e-12):
        ev_next = max(ev_lo, 0.5 * ev)
        x, lam, _, nit, ok = correct_fixed_eta(G, ev_next, x, lam, max_iter=120)
        outer += 1
        tot_newt += nit
        ev = ev_next
        if not ok:
            break
    return outer, tot_newt, ok


if __name__ == "__main__":
    print("=== ADAPTIVE ARC-TRACKING IPM vs. GEOMETRIC COOLING ON H_d^{bud} (compact, d=1..4) ===")
    for d in range(1, 5):
        G = build_compact_Hd(d)
        # Anchor exact endpoints of the sweep window [c_{T_G} = 0.22 -> 0.78] (strictly containing [1/4, 3/4])
        ev_hi, lam_hi, _, _, _, (x_hi, _, _) = solve_at_cT(G, 0.22)
        ev_lo, lam_lo, _, _, _, (x_lo, _, _) = solve_at_cT(G, 0.78)
        ratio = ev_hi / ev_lo

        out_a, newt_a, max_k, max_cs, flips, ok_a = run_adaptive_window(G, x_hi, lam_hi, ev_hi, ev_lo)
        out_g, newt_g, ok_g = run_geometric_halving(G, x_hi, lam_hi, ev_hi, ev_lo)
        print(
            f"  d={d} (m={G['m']:2d}, 2^d={1<<d:2d}, eta_hi/eta_lo={ratio:4.1f}): "
            f"Adaptive IPM: out={out_a:4d}, Newt={newt_a:5d}, flips={flips:2d}/{1<<d:2d}, "
            f"max_kap={max_k:9.1f}, max_c'/eta={max_cs:10.2e}, ok={ok_a} | "
            f"Geom-halving: out={out_g:2d}, Newt={newt_g:3d}, ok={ok_g}",
            flush=True,
        )
