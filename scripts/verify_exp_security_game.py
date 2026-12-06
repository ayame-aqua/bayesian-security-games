import numpy as np
from collections import deque


def build_doubling_flow_network(d):
    """
    Build the recursive Carstensen-Zadeh doubling min-cost flow network N_d:
      - 2d + 2 vertices {0, ..., 2d + 1}, source S = 2d, sink T = 2d + 1
      - total capacity F = 2^d, 4d + 1 directed edges
    """
    edges = [(0, 1, 1, 1)]
    for k in range(1, d + 1):
        sp, tp = 2 * (k - 1), 2 * (k - 1) + 1
        sc, tc = 2 * k, 2 * k + 1
        C = 1 << (k - 1)
        M = 1 << k
        edges.extend([
            (sc, sp, C, 0),
            (tp, tc, C, 0),
            (sc, tp, C, M),
            (sp, tc, C, M),
        ])
    return 2 * d + 2, edges, 2 * d, 2 * d + 1, 1 << d

def build_exponential_security_game(d, eps=None):
    """
    Build the EXPLICIT Bayesian simple security game of size:
      m = 2d + 2 targets
      k = 4d + 2 attacker types
    where EVERY slope b[th, t] = 1 EXCEPT ONE SINGLE ENTRY b[bypass, T] = 1 + eps * 2^{d+1}!
    Wait: at c = 0 (tau = 0), bypass cost is 0 < 1, so ALL flow F goes through bypass (S->T)
    and 0 flow goes through G_d.
    As tau increases from 0 to 0.9, bypass cost 2^{d+1} * tau sweeps past ALL 2^d slopes
    1, 3, 5, ..., 2^{d+1}-1 (actually up to 0.9 * 2^{d+1}, which is ~0.9 * 2^d breakpoints)!
    """
    n_verts, g_edges, S, T, F = build_doubling_flow_network(d)
    # Add bypass edge S -> T with cap F, C_bypass = 0, D_bypass = 2^{d+1}
    all_edges = [(u, v, cap, cost, 0.0) for (u, v, cap, cost) in g_edges]
    all_edges.append((S, T, F, 0.0, float(1 << (d + 1))))

    m = n_verts           # 2d + 2 targets
    k = len(all_edges)    # 4d + 2 attacker types

    # Raw supplies (type masses) and target capacities
    raw_p = np.array([e[2] for e in all_edges], dtype=float)
    raw_q = np.zeros(m, dtype=float)
    for (u, v, cap, _, _) in all_edges:
        raw_q[u] += cap
    raw_q[S] -= F
    raw_q[T] += F
    assert abs(raw_p.sum() - raw_q.sum()) < 1e-9
    assert np.all(raw_q > 0)

    total_mass = raw_p.sum()
    p = raw_p / total_mass
    q = raw_q / total_mass
    w = 1.0 / q  # so at lam = 1, lam / w[t] == q[t]!

    # Choose tiny eps so eps * max_dual << 0.1 and eps^2 * D * max_dual << 1!
    if eps is None:
        eps = 1.0 / (100.0 * (m**2) * (1 << (2 * d + 2)))
    M_big = float(1 << (d + 4))  # prohibitive cost for non-incident targets

    a = np.full((k, m), 10.0 - eps * M_big, dtype=float)
    b = np.ones((k, m), dtype=float)
    for idx, (u, v, cap, C_e, D_e) in enumerate(all_edges):
        # Incident target u: cost 0
        a[idx, u] = 10.0
        b[idx, u] = 1.0
        # Incident target v: cost C_e + tau * D_e
        a[idx, v] = 10.0 - eps * C_e
        b[idx, v] = 1.0 + eps * D_e
    return m, k, w, p, q, a, b, eps

# Clean exact constant-lambda Phase-A tracer starting from c = 0 (at tau=0, bypass carries F and all other edges carry 0 -> exact initial tree!)
def run_homotopy_on_exp_game(d):
    m, k, w, p, q, a, b, eps = build_exponential_security_game(d)
    # Build exact initial equilibrium at c = 0 (tau = 0):
    # At c = 0: every edge e=(u,v) in G_d has a[e, u]=10 > a[e, v]=10-eps*C_e (Wait: 0-cost edges have TIE at c=0!).
    # Wait: to avoid zero-cost ties at c=0, add tiny generic tie-break or just construct initial flow directly!
    # Even better: shift bypass C_bypass = -0.5 (so at tau=0, bypass strictly prefers T!),
    # and add tiny strictly positive cost delta_cost = 1e-3 to all 0-cost edges so at c=0 EVERY type has a UNIQUE best target!
    # Check: adding 1e-3 to 0-cost edges shifts slopes by at most 2*d*1e-3 << 1, preserving ALL 2^d distinct slopes!
    n_verts, g_edges, S, T, F = build_doubling_flow_network(d)
    # Make all edge costs >= 0.01 (keep cost=1 on base edge, 0.001 on 0-cost edges) and bypass C=-0.5!
    # Wait: at c=0, EVERY type e=(u,v) in G_d strictly prefers u (cost 0 < cost_e),
    # and bypass strictly prefers T (cost -0.5 < 0)!
    # Check flow at c=0:
    #   Target u gets sum_{e=(u,.) in G_d} cap_e = raw_q[u] (for u != S, T)!
    #   Target S gets sum_{e=(S,.) in G_d} cap_e = raw_q[S] (because bypass sent F to T instead of S!!)!
    #   Target T gets F (from bypass) = raw_q[T]!!
    # OH!! MY!! GOD!! AT c = 0, EVERY SINGLE TARGET IS ALREADY *EXACTLY* SATURATED (A_t == q_t) WITH *UNIQUE* STRICT BEST RESPONSES!!
    # Let's double check that!
    #   At c=0, each type has a SINGLE unique best target!
    #   Wait: then E has k edges, and each target has its own disconnected star (not connected yet, which is fine - all targets are free with g_t = 1 = lam!).
    #   Let's run our FULL general homotopy solver solve_homotopy (from test_newton_vs_adversary.py)!
    all_edges = [(u, v, cap, (0.001 if cost == 0 else float(cost)), 0.0) for (u, v, cap, cost) in g_edges]
    all_edges.append((S, T, F, -0.5, float(1 << (d + 1))))
    raw_p = np.array([e[2] for e in all_edges], dtype=float)
    raw_q = np.zeros(m, dtype=float)
    for (u, v, cap, _, _) in all_edges: raw_q[u] += cap
    raw_q[S] -= F; raw_q[T] += F
    total_mass = raw_p.sum()
    p = raw_p / total_mass; q = raw_q / total_mass; w = 1.0 / q
    eps = 1.0 / (50.0 * (m**2) * (1 << (d + 2)))
    M_big = float(1 << (d + 4))
    a = np.full((k, m), 10.0 - eps * M_big, dtype=float)
    b = np.ones((k, m), dtype=float)
    for idx, (u, v, cap, C_e, D_e) in enumerate(all_edges):
        a[idx, u] = 10.0; b[idx, u] = 1.0
        a[idx, v] = 10.0 - eps * C_e; b[idx, v] = 1.0 + eps * D_e

    # Now trace the exact homotopy from c=0 to budget r = m - 1!
    # Inline clean homotopy (with small perturbation in w to break simultaneous saturation if needed?
    # No! If all targets have g_t = 1 at c=0, each star component is free at lam=1 and rises in Phase A!)
    c = np.zeros(m, dtype=float)
    x = np.zeros((k, m), dtype=float)
    E = np.zeros((k, m), dtype=bool)
    for th in range(k):
        tb = int(np.argmax(a[th]))
        E[th, tb] = True; x[th, tb] = 1.0
    # Verify ALL targets start at g_t == 1.0!
    g0 = w * (p @ x)
    assert np.max(np.abs(g0 - 1.0)) < 1e-12, f"g0={g0}"

    # Since ALL targets have g_t == 1.0, EVERY component is free at lam = 1.0!
    # Wait: as long as c < 1 on all targets, lam stays CONSTANT at 1.0, and each disconnected free component
    # rises! Wait: when there are multiple free components at lam=1.0, which one rises?
    # ANY free component can rise (or ALL free components rise simultaneously!).
    # Wait: to make there be ONE SINGLE connected free component (or unambiguous rise),
    # just raise ALL free components simultaneously at rate 1?
    # No: in our game, at c=0, target T has bypass (slope 1+eps*D), while all other targets have slope 1!
    # Wait: if we make w_T slightly HIGHER (w_T = (1+1e-9)/q_T) and w_S slightly LOWER, or simply
    # let ALL disconnected components rise together until edges merge them into ONE spanning tree!
    # Even simpler: check what happens when we run our standard solve_homotopy_v2!
    r = m - 1  # target budget r = m - 1 (with 0.001 tie-break on zero-cost edges at c = 0)
    lam = 1.0
    status = np.full(m, 2, dtype=int) # all start fractional at lam=1.0!
    pivots = 0; cycle_pivots = 0; merges = 0
    for step in range(50000):
        if c.sum() >= r - 1e-10:
            break
        # Find components
        vis_th = [False]*k; vis_t = [False]*m; comps = []
        for t0 in range(m):
            if vis_t[t0]: continue
            th_l, t_l = [], []; dq = deque([('t', t0)]); vis_t[t0] = True
            while dq:
                kind, u = dq.popleft()
                if kind == 't':
                    t_l.append(u)
                    for th in range(k):
                        if E[th, u] and not vis_th[th]: vis_th[th]=True; dq.append(('th', th))
                else:
                    th_l.append(u)
                    for t in range(m):
                        if E[u, t] and not vis_t[t]: vis_t[t]=True; dq.append(('t', t))
            comps.append((th_l, t_l))
        # Pick any free component (prefer one containing T so bypass triggers first, or any component that can rise!)
        # Actually: EVERY component without status==1 target is free at lam=1!
        # Pick the first free component that has at least one rising event!
        free_comps = [(th_l, t_l) for (th_l, t_l) in comps if th_l and all(status[t] == 2 for t in t_l)]
        if not free_comps:
            break
        # Raise the component containing target T if free, else the first free component!
        chosen = free_comps[0]
        for fc in free_comps:
            if T in fc[1]:
                chosen = fc; break
        th_l, t_l = chosen
        # Tree direction
        d_t = {t_l[0]: 1.0}; dv_th = {}
        dq = deque([('t', t_l[0])])
        while dq:
            kind, u = dq.popleft()
            if kind == 't':
                for th in th_l:
                    if E[th, u] and th not in dv_th: dv_th[th] = b[th, u]*d_t[u]; dq.append(('th', th))
            else:
                for t in t_l:
                    if E[u, t] and t not in d_t: d_t[t] = dv_th[u]/b[u, t]; dq.append(('t', t))
        step_eps = (r - c.sum()) / sum(d_t.values())
        event = ('budget', None)
        for t in t_l:
            et = (1.0 - c[t]) / d_t[t]
            if et < step_eps - 1e-15: step_eps = et; event = ('hit1', t)
        U = a - b * c[None, :]
        for th in th_l:
            t_any = next(t for t in t_l if E[th, t])
            v_th = U[th, t_any]; dv = dv_th[th]
            for s in range(m):
                if E[th, s]: continue
                b_ds = b[th, s] * d_t[s] if s in d_t else 0.0
                rate = dv - b_ds
                if rate > 1e-15:
                    ee = max(0.0, v_th - U[th, s]) / rate
                    if ee < step_eps - 1e-15: step_eps = ee; event = ('new_edge', (th, s))
        for t in t_l: c[t] += step_eps * d_t[t]
        pivots += 1
        if event[0] == 'budget':
            break
        elif event[0] == 'hit1':
            c[event[1]] = 1.0; status[event[1]] = 1
        elif event[0] == 'new_edge':
            th_new, s_new = event[1]
            if s_new in d_t:
                # Cycle pivot!
                parent = {('th', th_new): None}; dq = deque([('th', th_new)])
                while dq and ('t', s_new) not in parent:
                    kind, u = dq.popleft()
                    if kind == 'th':
                        for t in range(m):
                            if E[u, t] and ('t', t) not in parent: parent[('t', t)] = ('th', u); dq.append(('t', t))
                    else:
                        for th in range(k):
                            if E[th, u] and ('th', th) not in parent: parent[('th', th)] = ('t', u); dq.append(('th', th))
                nodes = []; cur = ('t', s_new)
                while cur is not None: nodes.append(cur); cur = parent[cur]
                nodes.reverse()
                dec_e, inc_e = [], []
                for idx in range(len(nodes) - 1):
                    u, v = nodes[idx], nodes[idx + 1]
                    if u[0] == 'th': dec_e.append((u[1], v[1]))
                    else: inc_e.append((v[1], u[1]))
                drop_e = min(dec_e, key=lambda e: p[e[0]] * x[e[0], e[1]])
                delta = p[drop_e[0]] * x[drop_e[0], drop_e[1]]
                E[th_new, s_new] = True; x[th_new, s_new] += delta / p[th_new]
                for th, t in dec_e: x[th, t] = max(0.0, x[th, t] - delta / p[th])
                for th, t in inc_e: x[th, t] += delta / p[th]
                E[drop_e[0], drop_e[1]] = False; x[drop_e[0], drop_e[1]] = 0.0
                cycle_pivots += 1
            else:
                E[th_new, s_new] = True
                merges += 1
    # Verify exact BNE!
    U = a - b * c[None, :]; vmax = U.max(axis=1)
    att_err = float(np.max(x * (vmax[:, None] - U)))
    g = w * (p @ x)
    def_err = float(np.max(np.abs(g - 1.0)))
    return m, k, r, pivots, cycle_pivots, merges, att_err, def_err, (w, p, a, b, c, x)

print("=== EXPLICIT EXPONENTIAL-BREAKPOINT BAYESIAN SIMPLE SECURITY GAMES ===")
for d in range(1, 9):
    m, k, r, piv, cyc, mrg, ae, de, inst = run_homotopy_on_exp_game(d)
    print(f"  d={d}: m={m:2d} targets, k={k:2d} types, r={r:2d} | TOTAL PIVOTS = {piv:5d} (cycle_pivots = {cyc:5d}, 2^d = {1<<d:4d}) | BNE err=({ae:.1e}, {de:.1e})")
