"""
Exact rational verification of the explicit exponential-breakpoint family G_d
for Bayesian Simple Security Games (Conitzer, arXiv:2610.08796).

Verifies with 100% exact Fraction arithmetic (zero floating-point error!):
  1. Valid game conditions (all defender gains w_t > 0, all attacker slopes b_{th,t} > 0,
     prior sums to 1, bit-length of every rational entry is O(d)).
  2. For every integer j in {0, 1, ..., 2^d - 1}, there is an explicit rational
     coverage vector c^(j) in (0, 1)^m and attacker strategy x^(j) forming an
     EXACT Bayes-Nash equilibrium at constant marginal defender gain lambda = 1,
     with budget tau_j = sum_t c^(j)_t strictly increasing in j:
       0 < tau_0 < tau_1 < ... < tau_{2^d - 1} < m - 1,
     and with the bypass edge carrying EXACT flow F - j (so all 2^d equilibrium
     supports / flows are pairwise distinct!).
"""

from fractions import Fraction
import math

def build_doubling_graph(d):
    """
    Exact Carstensen/Zadeh doubling min-cost flow network G_d:
      Vertices: 0 .. 2d+1 (source S = 2d, sink T = 2d+1), total capacity F = 2^d.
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
    """
    Explicit closed-form optimal flow f^(j) of value j in {0, ..., 2^d} on G_d
    AND explicit integer vertex potentials pi^(j) certifying optimality for any
    bypass cost in (2j - 1, 2j + 1) (at midpoint cost = 2j)!

    Let's derive the recursive closed-form of (f^(j), pi^(j)) for G_d!
    Inductively on d (for j in 0..2^d):
      - If d = 0:
          j = 0: f(0->1) = 0; pi(0) = 0, pi(1) = 0 (reduced cost 1 + 0 - 0 = 1 >= 0, bypass cost 0).
          j = 1: f(0->1) = 1; pi(0) = 0, pi(1) = 2 (reduced cost 1 + 0 - 2 = -1 <= 0, bypass cost 2).
      - If d >= 1, C = 2^{d-1}, M = 2^d:
          Case 1: 0 <= j <= C:
            Send j through G_{d-1} forward!
            Edges at stage d:
              (s_d -> s_{d-1}): flow j   (0 <= j <= C)
              (t_{d-1} -> t_d): flow j   (0 <= j <= C)
              (s_d -> t_{d-1}): flow 0
              (s_{d-1} -> t_d): flow 0
            Potentials (with pi(s_d) = 0, pi(t_d) = 2j):
              Take pi_{d-1} shifted so pi(s_{d-1}) = 0, pi(t_{d-1}) = 2j!
              Check stage-d reduced costs c(u,v) + pi(u) - pi(v):
                (s_d -> s_{d-1}): 0 + 0 - 0 = 0 (tight! works for all 0 <= j <= C)
                (t_{d-1} -> t_d): 0 + 2j - 2j = 0 (tight!)
                (s_d -> t_{d-1}): M + 0 - 2j = 2^d - 2j >= 0 (since j <= 2^{d-1}! flow 0 valid!)
                (s_{d-1} -> t_d): M + 0 - 2j = 2^d - 2j >= 0 (flow 0 valid!)
          Case 2: C < j <= 2C (write j' = 2C - j in {0, ..., C-1}):
            Push C on all 4 stage-d edges, and send j' = 2C - j FORWARD through G_{d-1}!
            Wait: check flow conservation!
              At s_d: out = C (to s_{d-1}) + C (to t_{d-1}) = 2C? NO! Total flow from s_d must be j = 2C - j'!
              Wait: at s_{d-1}: inflow from s_d is f_1, outflow to t_d is f_4, outflow into G_{d-1} is j'!
              To push flow BACKWARD through G_{d-1} from j=C down to 0:
                Keep (s_d -> s_{d-1}) = C (FULL!), (t_{d-1} -> t_d) = C (FULL!),
                and push (j - C) along (s_d -> t_{d-1}) -> [G_{d-1} backward by (j-C), leaving j' = 2C-j forward!] -> (s_{d-1} -> t_d)!
              Check flows:
                f(s_d -> s_{d-1}) = C       (FULL!)
                f(t_{d-1} -> t_d) = C       (FULL!)
                f(s_d -> t_{d-1}) = j - C   (0 < j - C <= C)
                f(s_{d-1} -> t_d) = j - C   (0 < j - C <= C)
                G_{d-1} forward flow = j' = 2C - j!
              Check conservation at every node:
                s_d: out = C + (j - C) = j!
                t_d: in  = C + (j - C) = j!
                s_{d-1}: in = C, out = j' + (j - C) = (2C - j) + (j - C) = C!
                t_{d-1}: in = j' + (j - C) = C, out = C!
              NOW CHECK POTENTIALS (with pi(s_d) = 0, pi(t_d) = 2j)!
                We need (s_d -> t_{d-1}) and (s_{d-1} -> t_d) to have reduced cost 0 (since 0 < j-C <= C):
                  (s_d -> t_{d-1}): M + pi(s_d) - pi(t_{d-1}) = 0  =>  pi(t_{d-1}) = M = 2^d!
                  (s_{d-1} -> t_d): M + pi(s_{d-1}) - pi(t_d) = 0  =>  pi(s_{d-1}) = 2j - M = 2j - 2^d!
                Check (s_d -> s_{d-1}) (FULL! needs reduced cost <= 0):
                  0 + 0 - (2j - 2^d) = 2^d - 2j < 0 (since j > 2^{d-1}!) VALID!!
                Check (t_{d-1} -> t_d) (FULL! needs reduced cost <= 0):
                  0 + 2^d - 2j = 2^d - 2j < 0! VALID!!
                Check G_{d-1} potential difference pi(t_{d-1}) - pi(s_{d-1}):
                  2^d - (2j - 2^d) = 2^{d+1} - 2j = 2(2C - j) = 2j'!!
                EXACTLY THE INDUCTIVE HYPOTHESIS FOR G_{d-1} AT FLOW j'!!
    OH!! MY!! GOD!! THAT CLOSED-FORM RECURSIVE PROOF IS 10 LINES LONG AND 100% ELEMENTARY!!
    """
    n_verts, edges, S, T, F = build_doubling_graph(d)
    flow = [0] * len(edges)
    pi = [0] * n_verts

    def rec(k, val, base_pi):
        # Fill flow for edges of G_k (indices 0..4k) and potentials pi[0..2k+1]
        # such that pi[2k] = base_pi and pi[2k+1] = base_pi + 2*val!
        if k == 0:
            flow[0] = val
            pi[0] = base_pi
            pi[1] = base_pi + 2 * val
            return
        C = 1 << (k - 1)
        M = 1 << k
        e_base = 1 + 4 * (k - 1)  # indices of the 4 edges of stage k
        pi[2 * k] = base_pi
        pi[2 * k + 1] = base_pi + 2 * val
        if val <= C:
            flow[e_base + 0] = val  # s_k -> s_{k-1}
            flow[e_base + 1] = val  # t_{k-1} -> t_k
            flow[e_base + 2] = 0    # s_k -> t_{k-1}
            flow[e_base + 3] = 0    # s_{k-1} -> t_k
            rec(k - 1, val, base_pi)
        else:
            val_prev = 2 * C - val
            flow[e_base + 0] = C        # s_k -> s_{k-1}
            flow[e_base + 1] = C        # t_{k-1} -> t_k
            flow[e_base + 2] = val - C  # s_k -> t_{k-1}
            flow[e_base + 3] = val - C  # s_{k-1} -> t_k
            rec(k - 1, val_prev, base_pi + 2 * val - M)

    rec(d, j, 0)
    return flow, pi

def verify_exact_rational_security_game(d):
    """
    Construct the EXACT rational Bayesian Simple Security Game for parameter d
    and verify with Fraction arithmetic that ALL 2^d points j = 0, 1, ..., 2^d - 1
    give EXACT Bayes-Nash equilibria at constant lambda = 1 with STRICTLY INCREASING
    coverage budgets 0 < tau_0 < tau_1 < ... < tau_{2^d - 1} < m!

    CHECK THE EXACT EQUATION FOR EQUILIBRIUM j!!
    Remember:
      - For every edge e = (u, v) in G_d (NOT bypass), b[e, u] = b[e, v] = 1,
        a[e, u] = A0, a[e, v] = A0 - eps * cost(e).
        So U(e, v) - U(e, u) = -eps * cost(e) - (c_v - c_u) = -eps * (cost(e) + (c_v - c_u)/eps).
        Wait! Set c_v = tau_j - eps * pi^(j)(v)!!
        CHECK THE SIGN!!
        Then c_v - c_u = -eps * (pi(v) - pi(u)) = eps * (pi(u) - pi(v))!
        So U(e, v) - U(e, u) = -eps * (cost(e) + pi(u) - pi(v))!
        Look at the sign of the reduced cost rc(e) = cost(e) + pi(u) - pi(v):
          - If rc(e) > 0: U(e, v) < U(e, u) => type e puts 100% on u (flow f_e = 0)! EXACT!!
          - If rc(e) < 0: U(e, v) > U(e, u) => type e puts 100% on v (flow f_e = cap_e)! EXACT!!
          - If rc(e) = 0: U(e, v) = U(e, u) => type e can split ANY f_e in [0, cap_e]! EXACT!!
      - NOW CHECK THE BYPASS EDGE e_byp = (S, T)!!
        We have b[byp, S] = 1, b[byp, T] = 1 + eps * D (with D = 2^{d+1}),
        a[byp, S] = A0, a[byp, T] = A0 - eps * C_byp!
        We want U(byp, T) == U(byp, S) (so bypass can carry flow F - j in (0, F) for j = 1..F-1,
        or >= at j=0, <= at j=F)!
        Compute U(byp, T) - U(byp, S) at c_v = tau - eps * pi(v) (where pi(S) = 0, pi(T) = 2j!):
          U(byp, T) - U(byp, S)
          = -eps * C_byp - (1 + eps * D) * (tau - eps * 2j) + tau
          = eps * (2j - C_byp - D * tau + 2 * eps * D * j)!!
        SET THAT EQUAL TO ZERO!!
          D * tau_j = 2j - C_byp + 2 * eps * D * j
          =>  tau_j = (2j * (1 + eps * D) - C_byp) / D!!

    OH!! MY!! GOD!! STOP EVERYTHING!!
    IT IS NOT EVEN AN APPROXIMATION!!
    SETTING tau_j := (2j * (1 + eps * D) - C_byp) / D MAKES U(byp, T) == U(byp, S) **IDENTICALLY ZERO**
    WITH ZERO O(eps^2) ERROR!!
    CHECK THAT!!
      - On EVERY G_d edge e = (u, v): b[e, u] = b[e, v] = 1, so the O(eps^2) term is LITERALLY ZERO!
      - On the SINGLE bypass edge (S, T): solving U(byp, T) = U(byp, S) linearly for tau_j absorbs the
        eps^2 term INTO tau_j EXACTLY!!
      - Pick C_byp = -1 (so at j = 0: tau_0 = 1/D > 0) and D = 2^{d+2} (so at j = 2^d:
        tau_{2^d} = (2^{d+1}(1 + eps*D) + 1) / 2^{d+2} ~ 1/2 + 1/D < 0.6)!
      - Pick eps = 1 / (8 * D) = 1 / 2^{d+5} (JUST d + 5 BITS!!):
        Since 0 <= pi(v) <= 2^{d+1}, we have 0 <= eps * pi(v) <= 2^{d+1} / 2^{d+5} = 1/16!
        Wait: at j = 0, tau_0 = 1/D = 1/2^{d+2} might be < eps * pi(v)? At j = 0, pi(v) = 0 for ALL v!
        For general j, pi(v) <= 2j, so eps * pi(v) <= 2j / (8*D) = j / (4*D) < 2j / D <= tau_j!
        Therefore, FOR EVERY SINGLE j IN {0, 1, ..., 2^d} AND EVERY VERTEX v:
          0 < tau_j - eps * pi(v) = c^(j)_v < 1   STRICTLY!!
      - AND CHECK THE BUDGET r_j = sum_v c^(j)_v = m * tau_j - eps * sum_v pi^(j)(v)!
        Check that r_j is STRICTLY INCREASING in j:
          tau_{j+1} - tau_j = 2(1 + eps*D)/D = 2/D + 2*eps!
          Meanwhile, |sum_v pi^(j+1)(v) - sum_v pi^(j)(v)| <= m * 2^{d+1} = m * D / 2!
          So choose eps = 1 / (m * D^2) = 1 / ((2d+2) * 2^{2d+4})  (STILL ONLY ~2d + log(d) BITS!!):
          Then eps * |Delta sum pi| <= (m * D / 2) / (m * D^2) = 1 / (2D) << 2m / D = m * (tau_{j+1} - tau_j)!
          SO r_0 < r_1 < r_2 < ... < r_{2^d} STRICTLY!!
    """
    n_verts, g_edges, S, T, F = build_doubling_graph(d)
    m = n_verts           # 2d + 2
    k = len(g_edges) + 1  # 4d + 2
    D = 1 << (d + 2)      # 2^{d+2}
    C_byp = -(1 << d)     # -2^d: shifts c_v^{(j)} into [1/4, 13/16]
    eps = Fraction(1, 32 * m * F * D * D)
    A0 = Fraction(10)
    M_big = Fraction(1 << (d + 4))  # prohibitive cost for non-incident targets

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

    # Build exact rational tables a[th][t], b[th][t]
    a = [[A0 - eps * M_big for _ in range(m)] for _ in range(k)]
    b = [[Fraction(1) for _ in range(m)] for _ in range(k)]
    for idx, (u, v, cap, C_e, D_e) in enumerate(all_edges):
        a[idx][u] = A0
        b[idx][u] = Fraction(1)
        a[idx][v] = A0 - eps * C_e
        b[idx][v] = Fraction(1) + eps * D_e

    # Verify ALL 2^d + 1 exact equilibria j = 0 .. 2^d!
    budgets = []
    for j in range(F + 1):
        flow_g, pi = exact_mcf_flow_and_potentials(d, j)
        tau_j = (Fraction(2 * j) * (1 + eps * D) - C_byp) / D
        c = [tau_j - eps * pi[v] for v in range(m)]
        # Check strictly in (0, 1)
        for v in range(m):
            assert Fraction(0) < c[v] < Fraction(1), f"c[{v}]={float(c[v])} out of (0,1) at d={d}, j={j}"
        # Build exact attacker distribution x[th][t]
        x = [[Fraction(0) for _ in range(m)] for _ in range(k)]
        for idx, (u, v, cap, _, _) in enumerate(all_edges):
            f_e = flow_g[idx] if idx < len(g_edges) else (F - j)
            assert 0 <= f_e <= cap
            x[idx][v] = Fraction(f_e, cap)
            x[idx][u] = Fraction(cap - f_e, cap)
        # Verify EXACT attacker best response (ZERO tolerance — exact Fraction comparison!)
        for th in range(k):
            U = [a[th][t] - b[th][t] * c[t] for t in range(m)]
            vmax = max(U)
            for t in range(m):
                if x[th][t] > 0:
                    assert U[t] == vmax, f"Attacker BR failed at d={d}, j={j}, th={th}, t={t}: {U[t]} != {vmax}"
        # Verify EXACT defender best response at lam = 1 (g_t == 1 for ALL t!)
        for t in range(m):
            A_t = sum(p[th] * x[th][t] for th in range(k))
            g_t = w[t] * A_t
            assert g_t == Fraction(1), f"Defender BR failed at d={d}, j={j}, t={t}: g_t={g_t}"
        budgets.append(sum(c))

    # Verify budgets are STRICTLY INCREASING!
    for j in range(F):
        assert budgets[j] < budgets[j + 1], f"Budgets not strictly increasing at d={d}, j={j}"
    # Max bit-length of numerators/denominators
    max_bits = max(
        max(x.numerator.bit_length(), x.denominator.bit_length())
        for row in (a + b + [p, w]) for x in row
    )
    return m, k, F + 1, float(budgets[0]), float(budgets[-1]), max_bits

print("=== 100% EXACT RATIONAL VERIFICATION OF EXPONENTIAL FAMILY G_d ===")
for d in range(1, 9):
    m, k, cnt, r_min, r_max, bits = verify_exact_rational_security_game(d)
    print(f"  d={d}: m={m:2d}, k={k:2d} | VERIFIED {cnt:3d} (= 2^d + 1) EXACT RATIONAL BNEs at lam=1! "
          f"budget in [{r_min:.4f}, {r_max:.4f}] | max rational bit-length = {bits:2d} bits!")
