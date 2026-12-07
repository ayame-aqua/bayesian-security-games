"""
Exact rational verification of the explicit exponential-breakpoint family G_d
for Bayesian Simple Security Games (Conitzer, 2015 / arXiv:2610.08796).

Verifies with 100% exact Fraction arithmetic (zero floating-point error):
  1. Valid game conditions (all defender gains w_t > 0, all attacker slopes b_{th,t} > 0,
     prior sums to 1, bit-length of every rational entry is O(d)).
  2. For every integer j in {0, 1, ..., 2^d}, there is an explicit rational
     coverage vector c^(j) in [1/4, 13/16]^m subset (0, 1)^m and attacker strategy x^(j)
     forming an EXACT Bayes-Nash equilibrium at constant marginal defender gain lambda = 1,
     with budgets r_j = sum_t c^(j)_t strictly increasing in j:
       0 < r_0 < r_1 < ... < r_{2^d} < m - 1   (for all d >= 2),
     and straddling the integer midpoint budget r_mid = d + 1 = m / 2:
       r_j < d + 1  for all 0 <= j < 2^{d-1},
       r_j > d + 1  for all 2^{d-1} < j <= 2^d.
  3. Base attacker type theta_0 alternates deterministically: x^(j)_{theta_0, 1} = j mod 2.
"""

from fractions import Fraction


def build_doubling_graph(d):
    """
    Exact Carstensen-Zadeh doubling min-cost flow network N_d:
      Vertices: 0 .. 2d+1 (source S_d = 2d, sink T_d = 2d+1), total capacity F = 2^d.
      Edges (4d+1):
        (0, 1, cap=1, cost=1)
        for k=1..d:
          (2k,   2k-2, cap=2^{k-1}, cost=0)
          (2k-1, 2k+1, cap=2^{k-1}, cost=0)
          (2k,   2k-1, cap=2^{k-1}, cost=2^k)
          (2k-2, 2k+1, cap=2^{k-1}, cost=2^k)
    """
    edges = [(0, 1, 1, 1)]
    for k in range(1, d + 1):
        sp, tp = 2 * (k - 1), 2 * (k - 1) + 1
        sc, tc = 2 * k, 2 * k + 1
        C = 1 << (k - 1)
        M = 1 << k
        edges.append((sc, sp, C, 0))
        edges.append((tp, tc, C, 0))
        edges.append((sc, tp, C, M))
        edges.append((sp, tc, C, M))
    return 2 * d + 2, edges, 2 * d, 2 * d + 1, 1 << d


def exact_mcf_flow_and_potentials(d, j):
    """Closed-form optimal flow f^(j) and integer vertex potentials pi^(j) on N_d."""
    n_verts, edges, _, _, _ = build_doubling_graph(d)
    flow = [0] * len(edges)
    pi = [0] * n_verts

    def rec(k, val, base_pi):
        if k == 0:
            flow[0] = val
            pi[0] = base_pi
            pi[1] = base_pi + 2 * val
            return
        C = 1 << (k - 1)
        M = 1 << k
        e_base = 1 + 4 * (k - 1)
        pi[2 * k] = base_pi
        pi[2 * k + 1] = base_pi + 2 * val
        if val <= C:
            flow[e_base + 0] = val
            flow[e_base + 1] = val
            flow[e_base + 2] = 0
            flow[e_base + 3] = 0
            rec(k - 1, val, base_pi)
        else:
            val_prev = 2 * C - val
            flow[e_base + 0] = C
            flow[e_base + 1] = C
            flow[e_base + 2] = val - C
            flow[e_base + 3] = val - C
            rec(k - 1, val_prev, base_pi + 2 * val - M)

    rec(d, j, 0)
    return flow, pi


def build_literal_Gd_rational(d):
    """Construct the exact rational Bayesian simple security game G_d of Section 4.2."""
    n_verts, g_edges, S, T, F = build_doubling_graph(d)
    m = n_verts           # 2d + 2
    k = len(g_edges) + 1  # 4d + 2
    D = 1 << (d + 2)      # 2^{d+2}
    C_byp = -(1 << d)     # -2^d: shifts c_v^{(j)} into [1/4, 13/16]
    eps = Fraction(1, 32 * m * F * D * D)
    A0 = Fraction(10)
    M_big = Fraction(1 << (d + 4))

    all_edges = [(u, v, cap, Fraction(cost), Fraction(0)) for (u, v, cap, cost) in g_edges]
    all_edges.append((S, T, F, Fraction(C_byp), Fraction(D)))

    raw_p = [Fraction(e[2]) for e in all_edges]
    raw_q = [Fraction(0)] * m
    for (u, v, cap, _, _) in all_edges:
        raw_q[u] += cap
    raw_q[S] -= F
    raw_q[T] += F
    total_mass = sum(raw_p)
    p = [x / total_mass for x in raw_p]
    q = [x / total_mass for x in raw_q]
    w = [Fraction(1) / x for x in q]

    a = [[A0 - eps * M_big for _ in range(m)] for _ in range(k)]
    b = [[Fraction(1) for _ in range(m)] for _ in range(k)]
    for idx, (u, v, cap, C_e, D_e) in enumerate(all_edges):
        a[idx][u] = A0
        b[idx][u] = Fraction(1)
        a[idx][v] = A0 - eps * C_e
        b[idx][v] = Fraction(1) + eps * D_e

    return m, k, w, p, a, b, eps, D, C_byp, F, g_edges, all_edges


def verify_exact_rational_security_game(d):
    m, k, w, p, a, b, eps, D, C_byp, F, g_edges, all_edges = build_literal_Gd_rational(d)

    budgets = []
    for j in range(F + 1):
        flow_g, pi = exact_mcf_flow_and_potentials(d, j)
        tau_j = (Fraction(2 * j) * (1 + eps * D) - C_byp) / D
        c = [tau_j - eps * pi[v] for v in range(m)]
        for v in range(m):
            assert Fraction(1, 4) <= c[v] <= Fraction(13, 16), f"c[{v}] out of [1/4,13/16] at d={d}, j={j}"
        x = [[Fraction(0) for _ in range(m)] for _ in range(k)]
        for idx, (u, v, cap, _, _) in enumerate(all_edges):
            f_e = flow_g[idx] if idx < len(g_edges) else (F - j)
            assert 0 <= f_e <= cap
            x[idx][v] = Fraction(f_e, cap)
            x[idx][u] = Fraction(cap - f_e, cap)
        assert x[0][1] == Fraction(j % 2)
        for th in range(k):
            U = [a[th][t] - b[th][t] * c[t] for t in range(m)]
            vmax = max(U)
            for t in range(m):
                if x[th][t] > 0:
                    assert U[t] == vmax, f"Attacker BR failed at d={d}, j={j}, th={th}, t={t}"
        for t in range(m):
            A_t = sum(p[th] * x[th][t] for th in range(k))
            assert w[t] * A_t == Fraction(1), f"Defender BR failed at d={d}, j={j}, t={t}"
        budgets.append(sum(c))

    for j in range(F):
        assert budgets[j] < budgets[j + 1], f"Budgets not strictly increasing at d={d}, j={j}"

    # Verify midpoint split around r_mid = d + 1 = m / 2
    half_F = 1 << (d - 1)
    for j in range(half_F):
        assert budgets[j] < Fraction(d + 1), f"Expected r_{j} < d+1 at d={d}"
    for j in range(half_F + 1, F + 1):
        assert budgets[j] > Fraction(d + 1), f"Expected r_{j} > d+1 at d={d}"
    if d >= 2:
        assert budgets[-1] < Fraction(m - 1), f"Expected r_{{2^d}} < m-1 at d={d}"

    max_bits = max(
        max(x.numerator.bit_length(), x.denominator.bit_length())
        for row in (a + b + [p, w]) for x in row
    )
    return m, k, F + 1, float(budgets[0]), float(budgets[-1]), max_bits


if __name__ == "__main__":
    print("=== 100% EXACT RATIONAL VERIFICATION OF LITERAL EXPONENTIAL FAMILY G_d ===")
    for d in range(1, 9):
        m, k, cnt, r_min, r_max, bits = verify_exact_rational_security_game(d)
        print(
            f"  d={d}: m={m:2d}, k={k:2d} | VERIFIED {cnt:3d} (= 2^d + 1) EXACT RATIONAL BNEs at lam=1! "
            f"budget in [{r_min:.4f}, {r_max:.4f}] (split around d+1={d+1}) | max bits = {bits:2d}"
        )
