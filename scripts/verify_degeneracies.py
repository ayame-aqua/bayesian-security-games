"""Exact regressions for simultaneous saturation and a zero attacker slope."""
from fractions import Fraction as Q
from math import factorial

from verify_exp_security_game import solve_two_phase_homotopy_exact


def check_bne(p, a, b, c, x, r, lam):
    """Direct best-response test for unit defender gains."""
    assert sum(c) == r and all(0 <= v <= 1 for v in c)
    assert sum(p) == 1 and all(t > 0 for t in p)
    assert len(x) == len(p) == len(a) == len(b)
    for i, row in enumerate(x):
        assert len(row) == len(c) == len(a[i]) == len(b[i])
        assert sum(row) == 1 and min(row) >= 0
        u = [a[i][j] - b[i][j] * v for j, v in enumerate(c)]
        assert all(z == 0 or u[j] == max(u) for j, z in enumerate(row))
    for j, v in enumerate(c):
        load = sum(p[i] * x[i][j] for i in range(len(p)))
        assert (v == 0 or load >= lam) and (v == 1 or load <= lam)


def simultaneous_saturation():
    # Section 3, k=1, m=4. The instance has integral data, Q=1 and n=10.
    w, p, a = [Q(1)] * 4, [Q(1)], [[Q(3), Q(3), Q(0), Q(0)]]
    b = [w.copy()]
    bound = 3 * (2 + 3 + 8 + 10)
    z = Q(1, 2 * factorial(11) * bound**11)
    try:
        solve_two_phase_homotopy_exact(4, 1, w, p, a, b, 3, z)
    except AssertionError as exc:
        assert "Forest invariant violated" in str(exc), str(exc)
    else:
        raise AssertionError("Expected two saturated roots in the prior-only run")
    # Add the prescribed intercept powers before using the same pivot routine.
    for t in (z, z / 2):
        a1 = [[u + t**(j+1) for j, u in enumerate(a[0])]]
        _, _, _, _, endpoint = solve_two_phase_homotopy_exact(4, 1, w, p, a1, b, 3, t)
        assert endpoint == 0
        # At first saturation the second site is still below one.
        c = [Q(1), 1 - t + t*t, Q(0), Q(0)]
        assert 0 < c[1] < 1
        check_bne(p, a1, b, c, [[Q(1, 2), Q(1, 2), 0, 0]], sum(c), Q(1, 2))
        # The terminal attack and coverage give an explicit recovery witness.
        for intercepts in (a1, a):
            check_bne(p, intercepts, b, [1, 1, 1, 0], [[1, 0, 0, 0]], 3, 0)


def zero_slope():
    p = [Q(2, 3), Q(1, 3)]
    a = [[3, 0], [0, 3]]
    for t in (Q(0), Q(1, 2**40)):
        b = [[t, 1], [1, 1]]
        check_bne(p, a, b, [1, 0], [[1, 0], [0, 1]], 1, Q(1, 3))
        assert all(a[i][i] - b[i][i] > a[i][1-i] for i in range(2))
    # Dropping the first row's zero slope gives zero for the first site.
    assert max(0, (a[1][0] - Q(3)) / b[1][0]) == 0 and p[0] > p[1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    simultaneous_saturation()
    zero_slope()
    print("Passed simultaneous saturation, recovery witness and zero-slope checks.")

