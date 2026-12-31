"""Exact regression tests, not a proof. Run python3 verify.py (no -O)."""
from fractions import Fraction as Q
import sys

def fold(t, cap):
    r = t % (2*cap)
    return min(r, 2*cap-r)

def check(d):
    F, m = 2**d, 2*d+2
    W, D = 5*F-3, 4*F
    eps = Q(1, 32*m*F*D**2)
    tests = 0
    for i in range(2, d+1):
        h = 2**(i-2)
        err = eps*h*h/(256*W)
        M = 12*eps*D+2*W*err
        B = 9*err*W/eps+F*D*M
        assert 6*eps*D+2*W*err < Q(1,32) and 8*err < Q(1,2)
        assert B < Q(h*h,10) and D*M < Q(1,50)
        assert 4*B/(3*h)+D*M < Q(h,6)
        for k in range(F//(4*h)):
            center = (4*k+1)*h
            # Every index in eighths; test both choices at half-integers.
            for tick in range(8*center-h,8*center+h+1):
                for n in sorted({(tick+4)//8,(tick+3)//8}):
                    assert abs(n-center)*4 <= h
                    assert min(n,F-n)*4 >= 3*h
                    tree = [(2*d,2*d+1)]
                    z, real = n, tick
                    for j in range(d,i-1,-1):
                        a = 2**(j-1)
                        assert z == fold(n,2*a) and real == fold(tick,16*a)
                        if j == i:
                            assert abs(real-(24 if k%2 else 8)*h) <= h
                        low, high = min(a,z), max(0,z-a)
                        assert low+high == z
                        active = [(b,f) for b,f in enumerate((low,high)) if 0<f<a]
                        assert len(active)==1
                        cross, flow = active[0]
                        assert 4*min(flow,a-flow) >= 3*h
                        # In ticks of epsilon/8 the parent potentials are +/-real.
                        # Check zero reduced cost on the two split links.
                        child = min(real,16*a-real)
                        assert (real-child if not cross else real+child) == 16*a*cross
                        for side in (0,1):
                            tree.append((2*j+side,2*j-2+(side^cross)))
                        z, real = low-high, child
                    seen = {2*d}
                    for u,v in tree:
                        assert u in seen and v not in seen
                        seen.add(v)
                    assert seen == set(range(2*i-2,2*d+2))
                    if h==1:
                        assert z==1 and n%2==1 and abs(real-8)<=1
                        assert Q(1,6)+Q(14,5*m)+Q(1,8)<1
                    tests += 1
    return tests

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    top = int(sys.argv[1]) if len(sys.argv)>1 else 12
    if top < 2:
        raise ValueError("Use dimension >= 2")
    print("window samples including ties:",sum(check(d) for d in range(2,top+1)))
