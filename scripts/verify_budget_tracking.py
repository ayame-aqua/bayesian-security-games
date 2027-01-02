"""Exact rational regression for G_d budget tracking, including both tails.

Build the literal game with the checkpoint verifier, then test the new
constructions against all its actions. Flows include the bypass last and
use raw masses. An attack row with flow f puts f at the head and the rest
at the tail. Finite checks supplement the analytic proofs.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import lcm

from verify_exact_rational_Gd import (
    build_doubling_graph,
    build_literal_Gd_rational,
    exact_mcf_flow_and_potentials,
)


@cache
def checkpoint(d, j):
    return exact_mcf_flow_and_potentials(d, j)


def mix(x, y, u):
    return [a + u*(b-a) for a, b in zip(x, y, strict=True)]


def reduced_loss(edges, potentials, flow):
    total = 0
    for (u, v, cap, cost), head in zip(edges, flow, strict=True):
        rho = cost + potentials[u] - potentials[v]
        total += rho*head - min(0, cap*rho)
    return total


def check_box_flows():
    """Test the internal divergence penalty without assuming conservation."""
    _, edges, source, _, F = build_doubling_graph(1)
    cases = 0
    for ticks in product(range(3), repeat=len(edges)):
        flow = [Q(t, 2) for t in ticks]
        div = [0]*4
        for (u, v, _, _), head in zip(edges, flow, strict=True):
            div[u] += head
            div[v] -= head
        H = sum(map(abs, div[:source]))
        for z in (0, F):
            if (z == 0 and div[source] >= 1) or (z == F and div[source] <= 1):
                assert reduced_loss(edges, checkpoint(1, z)[1], flow) >= 1 - 4*H
        cases += 1
    assert cases == 243
    print(f"{cases} box-flow cases passed")


def check_constants(m, F, eps, D, W, h):
    eta = eps*h*h / (256*W)
    assert 6*eps*D + 2*W*eta < Q(1, 32)
    B = 9*eta*W/eps + F*D*(12*eps*D + 2*W*eta)
    H = 8*W*eta + 2*B/(13*F)
    assert B < Q(h*h, 10) and B + 2*h*H < Q(h*h, 4)
    if h >= 4:
        assert B < Q(h*h, 20) and B + 2*h*H < Q(h*h, 8)
    kappa = 2*eps*F*D
    assert kappa == Q(1, 16*m*D)
    assert 18 / (256*(1 - kappa)) < Q(1, 4)


def check_inner_networks(d, j, u, edges):
    """Compare interpolated potentials to each folded subnetwork."""
    full = mix(checkpoint(d, j)[1], checkpoint(d, j + 1)[1], u)
    for i in range(2, d + 1):
        h = 2**i
        t = (j + u) % (2*h)
        z = min(t, 2*h - t)
        low = int(z)
        inner = mix(checkpoint(i, low)[1], checkpoint(i, low + 1)[1], z - low)
        assert [v - full[2*i] for v in full[:2*i + 2]] == inner
        flow = checkpoint(i, int(z + Q(1, 2)))[0]
        assert reduced_loss(edges[:4*i + 1], inner, flow) == 0


def check_game(d):
    m, _, w, p, a, b, eps, D, _, F, edges, all_edges = build_literal_Gd_rational(d)
    W = 5*F - 3
    assert [W*prior for prior in p] == [edge[2] for edge in all_edges]
    loads_q = [W/weight for weight in w]
    step = Q(2, D) + eps
    profiles = 0

    def budget(t):
        return m*(Q(1, 4) + step*t)

    # Drop the common intercept, express the coefficients in epsilon units
    # and clear the coverage denominator when comparing payoffs.
    def integral(value):
        assert value.denominator == 1
        return value.numerator

    coefficients = [
        [(integral((av - 10)/eps), integral(bv/eps))
         for av, bv in zip(arow, brow, strict=True)]
        for arow, brow in zip(a, b, strict=True)
    ]

    def regret(c, flow, r):
        """Check feasibility and optimal defender loads. Return R_A / sigma."""
        nonlocal profiles
        profiles += 1
        assert sum(c) == r and 0 <= min(c) <= max(c) <= 1
        den = lcm(*(value.denominator for value in c))
        ticks = [integral(value*den) for value in c]
        loads = [0]*m
        loss = 0
        for (u, v, cap, _, _), head, row in zip(all_edges, flow, coefficients, strict=True):
            assert 0 <= head <= cap
            loads[u] += cap - head
            loads[v] += head
            utilities = [A*den - B*t for (A, B), t in zip(row, ticks, strict=True)]
            loss += cap*max(utilities) - (cap - head)*utilities[u] - head*utilities[v]
        assert loads == loads_q and loss >= 0
        return Q(loss, den)

    rows = []
    for j in range(F + 1):
        flow, pi = checkpoint(d, j)
        assert sum(val*edge[3] for edge, val in zip(edges, flow, strict=True)) == j*j
        assert reduced_loss(edges, pi, flow) == 0
        c = [Q(2*j + F, D) + eps*(2*j - val) for val in pi]
        attack = flow + [F - j]
        assert regret(c, attack, budget(j)) == 0
        for i in range(d + 1):
            h = 2**i
            if j % h == 0:
                z = sum(flow[k] for k in range(4*i + 1) if edges[k][0] == 2*i)
                assert z == h*((j // h) % 2)
                assert [v - pi[2*i] for v in pi[:2*i + 2]] == checkpoint(i, z)[1]
        rows.append((c, attack))

    half = Q(1, 2)
    fractions = (Q(1, 4), half, Q(3, 4))
    for i in range(d + 1):
        h = 2**i
        check_constants(m, F, eps, D, W, h)
        for j in range(0, F, h):
            c, f = rows[j]
            C, g = rows[j + h]
            # The fixed-attack minimax mixture uses the two integers
            # bracketing the midpoint, whereas a chord mixes both endpoints.
            fixed = mix(rows[j + h//2][1], rows[j + (h+1)//2][1], half)
            optimum = Q(h*h + h % 2, 4)
            assert regret(c, fixed, budget(j)) == optimum
            assert regret(C, fixed, budget(j + h)) == optimum
            for u in fractions:
                point = mix(c, C, u)
                r = budget(j + h*u)
                assert regret(point, mix(f, g, u), r) <= 2*u*(1-u)*h*h
                assert regret(point, fixed, r) <= optimum
            if h == 1:
                for tick in range(1, 8):
                    u = Q(tick, 8)
                    point = mix(c, C, u)
                    if u <= half:
                        assert regret(point, f, budget(j + u)) == 0
                    if u >= half:
                        assert regret(point, g, budget(j + u)) == 0
                    if tick % 2 == 1:
                        check_inner_networks(d, j, u, edges)

    # Nonintegral knots in Proposition A.2. Find the largest secant
    # gap independently at endpoints and interior half-integers, then
    # compare with actual regrets for the slope-matching mixture.
    def phi(t):
        n = int(t + half)
        return 2*n*t - n*n

    def reference(t):
        j = min(int(t), F - 1)
        return mix(rows[j][0], rows[j + 1][0], t - j)

    for a, b in ((Q(1, 8), Q(3, 8)), (Q(1, 4), Q(5, 8)),
                 (Q(1, 3), F - Q(1, 8)), (half, F - half),
                 (F - Q(7, 4), F - Q(1, 5))):
        slope = (phi(b) - phi(a))/(b - a)
        y = slope/2
        lo, hi = int(y), min(int(y) + 1, F)
        fixed = mix(rows[lo][1], rows[hi][1], y - lo)
        knots = [a, b] + [k + half for k in range(F) if a < k + half < b]
        gap = max(phi(a) + slope*(k - a) - phi(k) for k in knots)
        left, right = reference(a), reference(b)
        assert regret(left, fixed, budget(a)) == gap
        assert regret(right, fixed, budget(b)) == gap
        for u in fractions:
            assert regret(mix(left, right, u), fixed, budget(a + u*(b-a))) <= gap

    def flattened(t):
        """Use z_0=1/2 and signed offsets on the last piece."""
        offsets = [half]
        for i in range(1, d + 1):
            h = 2**i
            if t > F:
                offsets.append(t if i == d else F - t)
            else:
                offsets.append(abs((t + h) % (2*h) - h))
        return [budget(t)/m + sign*eps*z for z in offsets for sign in (1, -1)]

    end = (Q(m - 1, m) - Q(1, 4))/step
    assert F < end < Q(3*F, 2)
    zero = [0]*m
    # The final two-index piece must extend to the rightmost budget
    # without a new breakpoint, even though several offsets turn negative.
    for start in range(0, F, 2):
        stop = end if start + 2 == F else start + 2
        left, right = flattened(start), flattened(stop)
        assert all(x < y for x, y in zip(left, right, strict=True))
        for k in range(1, 9):
            t = start + Q(k, 4)
            assert mix(left, right, (t - start)/(stop - start)) == flattened(t)
    for tick in range(4*F + 1):
        t = Q(tick, 4)
        for n in {(tick + 1)//4, (tick + 2)//4}:
            assert regret(flattened(t), rows[n][1], budget(t)) == 0
    for u in (0, *fractions, 1):
        assert regret(mix(zero, flattened(0), u), rows[0][1], u*budget(0)) == 0
        t = F + (end - F)*u
        assert regret(flattened(t), rows[F][1], budget(t)) == 0
        # Verify both exact shifted tails for the original coverage.
        for n, outer in ((0, 0), (F, m - 1)):
            delta = u*(outer - budget(n))
            shifted = [v + delta/m for v in rows[n][0]]
            assert regret(shifted, rows[n][1], budget(n) + delta) == 0
    for n in range(F + 1):
        # The switch-to-switch joint chords include the two outer endpoints.
        left = flattened(n - half) if n else zero
        right = (flattened(n + half) if n < F else
                 [v + (m - 1 - budget(F))/m for v in rows[F][0]])
        for u in fractions:
            r = sum(left) + u*(sum(right) - sum(left))
            assert regret(mix(left, right, u), rows[n][1], r) == 0
    for s in (Q(0), Q(1, 8), *fractions, Q(m - 1, m)):
        attack = mix(rows[0][1], rows[-1][1], s)
        expected = s + s*max(0, 1 - 4*s) + (1 - s)*max(0, 4*s - 1)
        assert regret([s]*m, attack, m*s) == expected*F**2
    print(f"d={d}: {F + 1} checkpoints, {2*F - 1} dyadic chords, {profiles} profile checks")
    return profiles


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    check_box_flows()
    print(sum(check_game(d) for d in range(2, 9)), "full-profile checks passed")
