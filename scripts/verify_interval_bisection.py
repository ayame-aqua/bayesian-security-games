"""Exact regression checks for the endpoint-monotone bisection lemma."""
from fractions import Fraction as Q


def exact_bisect(oracle, target, left, right, denominator_bound, *, decreasing=False):
    """Assume monotone endpoints and at least one bounded-denominator root."""
    if decreasing:
        def reflected(x):
            low, high = oracle(x)
            return -high, -low

        return exact_bisect(reflected, -target, left, right, denominator_bound)

    left, right = Q(left), Q(right)
    def contains(x):
        low, high = oracle(x)
        return low <= target <= high

    for edge in (left, right):
        if contains(edge):
            return edge
    cutoff = Q(1, 2 * denominator_bound**2)
    while right - left >= cutoff:
        mid = (left + right) / 2
        low, high = oracle(mid)
        if low <= target <= high:
            return mid
        if target < low:
            right = mid
        else:
            left = mid
    recovered = ((left + right) / 2).limit_denominator(denominator_bound)
    assert left <= recovered <= right and contains(recovered)
    return recovered


def test():
    # At fixed lambda=1, two independent eligible targets have coverage
    # (c_T,c_S), where 0<=c_S<=1. A third target stays uncovered.
    # The budget range is [c_T,c_T+1], so intervals overlap.
    overlap = lambda x: (x, x + 1)
    assert overlap(Q(1, 4))[1] > overlap(Q(3, 4))[0]
    r = exact_bisect(overlap, Q(5, 4), Q(0), Q(1), 4)
    assert Q(1, 4) <= r <= 1

    # Overlapping intervals, but just one root at a nondyadic breakpoint.
    # Both endpoints are nondecreasing, yet the strong cross-order fails.
    point = Q(2, 7)
    def jump(x):
        if x < point:
            return (Q(0), Q(2))
        if x > point:
            return (Q(4), Q(6))
        return (Q(0), Q(6))
    assert jump(Q(0))[1] > jump(Q(1, 8))[0]
    assert exact_bisect(jump, Q(3), Q(0), Q(1), 7) == point
    assert exact_bisect(lambda x: jump(1 - x), Q(3), 0, 1, 7,
                        decreasing=True) == 1 - point

    # Another overlapping family with a nontrivial plateau and a rational hit.
    def plateau(x):
        lower = Q(1) if x < Q(3, 7) else Q(2)
        upper = Q(3) if x < Q(2, 7) else Q(4)
        return lower, upper
    assert exact_bisect(plateau, Q(7, 2), Q(0), Q(1), 7) == 1

    # A continuous singleton oracle exercises continued-fraction recovery.
    assert exact_bisect(lambda x: (x, x), Q(5, 13), Q(0), Q(1), 13) == Q(5, 13)
    # The outer search may stop at a dyadic point whose denominator exceeds
    # the bound for the guaranteed root. The inner bound must be recomputed.
    assert exact_bisect(lambda x: (x, x + Q(1, 12)), Q(1, 3), 0, 1, 3) == Q(1, 4)
    print("Passed: overlapping intervals, both directions, jumps and rational recovery.")


if __name__ == "__main__":
    test()
