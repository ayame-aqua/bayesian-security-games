"""Integer-grid regression for the defender lower bounds and switch geometry.

An index tick is 1/8, so signed offsets and link advantages below are in
units of epsilon/8. These finite checks do not prove the general bounds.
"""

from fractions import Fraction as Q


def fold(t, capacity):
    r = t % (2 * capacity)
    return min(r, 2 * capacity - r)


def nearest(tick):
    """Both choices at half-indices, one elsewhere."""
    return {(tick + 4) // 8, (tick + 3) // 8}


def check_windows(d):
    F, m = 2**d, 2*d + 2
    W, D = 5*F - 3, 4*F
    eps = Q(1, 32*m*F*D**2)
    samples = 0
    for i in range(2, d + 1):
        h = 2**(i - 2)
        err = eps*h*h / (256*W)
        M = 12*eps*D + 2*W*err
        B = 9*err*W/eps + F*D*M
        assert 6*eps*D + 2*W*err < Q(1, 32) and 8*err < Q(1, 2)
        assert B < Q(h*h, 10) and D*M < Q(1, 50)
        assert 4*B/(3*h) + D*M < Q(h, 6)
        if h == 1:
            assert Q(1, 6) + Q(14, 5*m) + Q(1, 8) < 1
        for k in range(F // (4*h)):
            center = (4*k + 1)*h
            for tick in range(8*center - h, 8*center + h + 1):
                for n in nearest(tick):
                    assert abs(n - center)*4 <= h
                    assert min(n, F - n)*4 >= 3*h
                    # Begin with the bypass. Each matching must add two new
                    # vertices, joining the parent pair to the child pair.
                    seen = {2*d, 2*d + 1}
                    flow, offset = n, tick
                    for j in range(d, i - 1, -1):
                        a = 2**(j - 1)
                        assert flow == fold(n, 2*a)
                        assert offset == fold(tick, 16*a)
                        if j == i:
                            assert abs(offset - (24 if k % 2 else 8)*h) <= h
                        low, high = min(a, flow), max(0, flow - a)
                        assert low + high == flow
                        assert (0 < low < a) != (0 < high < a)
                        cross = high > 0
                        split = high if cross else low
                        assert 4*min(split, a - split) >= 3*h
                        child = min(offset, 16*a - offset)
                        # Both split links are tied in reference utility.
                        gain = offset + child - 16*a if cross else offset - child
                        assert gain == 0
                        for side in (0, 1):
                            u, v = 2*j + side, 2*j - 2 + (side ^ cross)
                            assert u in seen and v not in seen
                            seen.add(v)
                        flow, offset = low - high, child
                    assert seen == set(range(2*i - 2, 2*d + 2))
                    if h == 1:
                        assert flow == 1 and n % 2 == 1 and abs(offset - 8) <= 1
                    samples += 1
    return samples


def check_switch_path(d, tick, offsets):
    """At a switch the split ordinary links form a spanning path."""
    # Twice the flow, to represent the midpoint attack exactly.
    twice_flow = tick // 4
    adjacency = [[] for _ in range(2*d + 2)]

    def connect(u, v):
        adjacency[u].append(v)
        adjacency[v].append(u)

    for i in range(d, 0, -1):
        cap = 2**i
        assert twice_flow % 2 == 1 and 0 < twice_flow < 2*cap
        cross = twice_flow > cap
        for side in (0, 1):
            connect(2*i + side, 2*i - 2 + (side ^ cross))
        low_gain = offsets[i] - offsets[i - 1]
        high_gain = offsets[i] + offsets[i - 1] - 8*cap
        if cross:
            assert low_gain > 0 and high_gain == 0
        else:
            assert low_gain == 0 and high_gain < 0
        twice_flow = min(twice_flow, 2*cap - twice_flow)
    assert twice_flow == 1
    connect(0, 1)
    # Walk the path; degree counts alone would not rule out disjoint cycles.
    seen = set()
    prev, cur = None, 2*d
    while cur != 2*d + 1:
        assert cur not in seen
        seen.add(cur)
        nxt, = (v for v in adjacency[cur] if v != prev)
        prev, cur = cur, nxt
    assert adjacency[cur] == [prev] and len(seen) == 2*d + 1


def check_flattened(d):
    """Check link inequalities even beyond the budget cutoff on the right."""
    F = 2**d
    switches = []
    samples = 0
    for tick in range(12*F + 1):
        if tick <= 8*F:
            offsets = [4] + [fold(tick, 8 * 2**i) for i in range(1, d + 1)]
        else:
            offsets = [4] + [8*F - tick] * (d - 1) + [tick]
        if tick % 8 == 4 and tick < 8*F:
            switches.append(offsets[1])
            if len(switches) >= 3:
                assert abs(switches[-1] - 2*switches[-2] + switches[-3]) == 8
            check_switch_path(d, tick, offsets)
        for n in nearest(tick) if tick <= 8*F else (F,):
            flow = n
            for i in range(d, 0, -1):
                a = 2**(i - 1)
                low, high = min(a, flow), max(0, flow - a)
                for head, gain in ((low, offsets[i] - offsets[i - 1]),
                                   (high, offsets[i] + offsets[i - 1] - 16*a)):
                    assert head == 0 or gain >= 0
                    assert head == a or gain <= 0
                flow = low - high
            assert offsets[0] == 4 and offsets[d] == tick
            samples += 1
    assert len(switches) == F
    return len(switches), samples


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    windows = sum(check_windows(d) for d in range(2, 15))
    switches, links = zip(*(check_flattened(d) for d in range(2, 13)))
    assert (windows, sum(switches), sum(links)) == (235507, 8188, 106455)
    print(f"{windows} window samples, {sum(switches)} switch paths, "
          f"{sum(links)} flattened link checks passed")
