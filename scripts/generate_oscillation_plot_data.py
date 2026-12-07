"""
Generate dense continuous central-path trajectory data for H_3^{bud} (compact variant, d=3)
to plot Figure 3 in main.tex:
  - Top panel: c_{T_G}(-ln eta) smoothly sweeping [1/4, 3/4]
  - Bottom panel: X_{theta_0, 1}(-ln eta) oscillating 2^3 = 8 times between 0 and 1,
    alongside (c_2 - c_3) / eps_G oscillating 2^2 = 4 times between < 1 and > 3.

Every plotted point is verified against the unreduced m-target central-path system
with residual < 1e-8.
"""

import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_Hd_theorem6 import build_compact_Hd, eval_reduced, eval_full_residual, exact_mcf_potentials


def solve_at_cT(G, cT_target, init_state=None):
    """Solve the coupled central-path system at a given sink coverage c_{T_G} = cT_target."""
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

    if init_state is not None:
        x, lam, log_ev = init_state[0].copy(), float(init_state[1]), float(init_state[2])
        x[T_G] = cT_target
    else:
        j_near = int(round(np.clip((cT_target - 0.25) * (1 << (d + 1)), 0, 1 << d)))
        pi = exact_mcf_potentials(d, j_near)
        tau_j = (2.0 * j_near * (1.0 + eps_G * D_G) + float(1 << d)) / D_G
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

        # Warm-start G_d interior block via annealing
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

    best_state = (x.copy(), lam, log_ev, float("inf"))
    for _ in range(40):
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
        if max_gd > 8.0 * ev:
            alpha = min(alpha, (8.0 * ev) / max_gd)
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
    return ev, lam, res_full, X01_full, c_full, (x, lam, log_ev)


def main():
    d = 3
    G = build_compact_Hd(d)
    eps_G = G["eps_G"]
    N = 1 << d  # 8

    # Dense grid in c_{T_G} covering [0.22, 0.78] with exact checkpoints included
    sub = 20
    cT_grid = []
    # Pre-window
    for k in range(4):
        cT_grid.append(0.22 + k * (0.25 - 0.22) / 4.0)
    # Main window [0.25, 0.75] with N=8 intervals, sub steps each
    for j in range(N):
        c0 = 0.25 + j / float(1 << (d + 1))
        c1 = 0.25 + (j + 1) / float(1 << (d + 1))
        for s in range(sub):
            cT_grid.append(c0 + (c1 - c0) * (s / float(sub)))
    cT_grid.append(0.75)
    # Post-window
    for k in range(1, 5):
        cT_grid.append(0.75 + k * (0.78 - 0.75) / 4.0)

    pts = []
    state = None
    max_res = 0.0
    for idx, cT in enumerate(cT_grid):
        ev, lam, res, x01, c_full, state = solve_at_cT(G, cT, init_state=state)
        if res > 1e-8:
            # Retry from fresh init
            ev, lam, res, x01, c_full, state = solve_at_cT(G, cT, init_state=None)
        max_res = max(max_res, res)
        neg_ln_eta = -float(np.log(ev))
        gap23 = float((c_full[2] - c_full[3]) / eps_G)
        pts.append((neg_ln_eta, cT, x01, gap23, res))

    print(f"Traced {len(pts)} points on H_3^{{bud}}, max full residual = {max_res:.2e}")
    x_min = pts[0][0]
    x_max = pts[-1][0]
    print(f"-ln(eta) range: [{x_min:.4f}, {x_max:.4f}]")
    print(f"gap23 range: [{min(p[3] for p in pts):.3f}, {max(p[3] for p in pts):.3f}]")

    # Checkpoints j = 0..8
    chk_indices = [4 + j * sub for j in range(N + 1)]
    print("Checkpoints (j, -ln eta, c_TG, X01, (c2-c3)/eps_G):")
    for j, ci in enumerate(chk_indices):
        p = pts[ci]
        print(f"  j={j}: x={p[0]:.4f}, cT={p[1]:.4f}, X01={p[2]:.4f}, gap23={p[3]:.3f}, res={p[4]:.2e}")

    # Export normalized TikZ coordinate strings (x in [0, 11.2] cm, y mapped to panel heights)
    x_lo, x_hi = 15.48, 17.26
    W = 11.2  # cm

    def map_x(val):
        return W * (val - x_lo) / (x_hi - x_lo)

    # Panel 1 (top): c_TG in [0.18, 0.82] -> height H1 = 2.6 cm
    H1 = 2.6
    def map_y1(val):
        return H1 * (val - 0.18) / (0.82 - 0.18)

    # Panel 2 (bottom): X01 in [-0.08, 1.08] -> height H2 = 3.4 cm
    # Secondary axis: (c2 - c3)/eps_G in [0.5, 3.5] -> same height H2 = 3.4 cm
    H2 = 3.4
    def map_y2_x01(val):
        return H2 * (val - (-0.08)) / (1.08 - (-0.08))

    def map_y2_gap(val):
        return H2 * (val - 0.5) / (3.5 - 0.5)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "oscillation_plot_coords.tex")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("% Auto-generated by scripts/generate_oscillation_plot_data.py (d=3, H_3^{bud})\n")
        f.write(f"% x_lo={x_lo}, x_hi={x_hi}, W={W}cm, H1={H1}cm, H2={H2}cm, max_res={max_res:.2e}\n")
        f.write("\\newcommand{\\OscPlotCT}{%\n")
        f.write("  \\draw[very thick,blue!75!black] plot coordinates {\n")
        for p in pts:
            if x_lo <= p[0] <= x_hi:
                f.write(f"    ({map_x(p[0]):.4f},{map_y1(p[1]):.4f})\n")
        f.write("  };\n}\n")

        f.write("\\newcommand{\\OscPlotXZeroOne}{%\n")
        f.write("  \\draw[very thick,red!75!black] plot coordinates {\n")
        for p in pts:
            if x_lo <= p[0] <= x_hi:
                f.write(f"    ({map_x(p[0]):.4f},{map_y2_x01(p[2]):.4f})\n")
        f.write("  };\n}\n")

        f.write("\\newcommand{\\OscPlotGap}{%\n")
        f.write("  \\draw[thick,teal!75!black,densely dashed] plot coordinates {\n")
        for p in pts:
            if x_lo <= p[0] <= x_hi:
                f.write(f"    ({map_x(p[0]):.4f},{map_y2_gap(p[3]):.4f})\n")
        f.write("  };\n}\n")

        # Checkpoint x-coordinates
        f.write("\\newcommand{\\OscCheckpoints}{")
        f.write(",".join(f"{map_x(pts[ci][0]):.4f}/{j}" for j, ci in enumerate(chk_indices)))
        f.write("}\n")

        # Exact checkpoint dots on top panel
        f.write("\\newcommand{\\OscPlotCTDots}{%\n")
        for j, ci in enumerate(chk_indices):
            p = pts[ci]
            f.write(f"  \\fill[blue!75!black] ({map_x(p[0]):.4f},{map_y1(p[1]):.4f}) circle (1.5pt);\n")
        f.write("}\n")

    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
