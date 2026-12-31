#!/usr/bin/env python3
"""Exact finite regression checks for the multiscale proof. No dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import sys

@lru_cache(None)
def network(d, j):
    if not d:
        return [(0,1,1,1)], [j], [0,2*j]
    F = 2**d
    H = F//2
    E,f,p = network(d-1,min(j,F-j))
    S,T = 2*d,2*d+1
    s,t = S-2,T-2
    return (E+[(S,s,H,0),(t,T,H,0),(S,t,H,F),(s,T,H,F)],
            f+[min(j,H)]*2+[max(j-H,0)]*2,
            [a+max(2*j-F,0) for a in p]+[0,2*j])

def K(E,p,f):
    ans=0
    for (u,v,b,c),a in zip(E,f):
        r=c+p[u]-p[v]
        ans+=r*a-min(0,r*b)
    return ans

def test(d):
    m,F,D=2*d+2,2**d,4*2**d
    W=5*F-3
    eps=Q(1,32*m*F*D**2)
    E=network(d,0)[0]
    assert W==sum(e[2] for e in E)+F
    # Add the bypass last. Use unnormalized masses.
    edges=E+[(m-2,m-1,F,-F)]
    q=[sum(b for u,v,b,c in E if u==i)+F*(i==m-1) for i in range(m)]
    def mix(a,b,t):
        return [x+(y-x)*t for x,y in zip(a,b)]
    def check(c,f):
        load=[0]*m
        loss=0
        for (u,v,b,cost),a in zip(edges,f):
            assert 0<=a<=b
            load[u]+=b-a
            load[v]+=a
            # Scores in units epsilon, after dropping the common intercept 10.
            U=-c[u]/eps
            V=-cost-c[v]/eps-(D*c[v] if cost<0 else 0)
            assert -16*F-min(c)/eps<=max(U,V)
            loss+=b*max(U,V)-(b-a)*U-a*V
        assert load==q and 0<min(c)<=max(c)<1
        return loss
    rows=[]
    for j in range(F+1):
        _,f,p=network(d,j)
        assert sum(a*e[3] for e,a in zip(E,f))==j*j
        assert K(E,p,f)==0
        tau=Q(2*j+F,D)+2*j*eps
        c=[tau-eps*a for a in p]
        f=f+[F-j]
        assert check(c,f)==0
        assert not rows or sum(rows[-1][0])<sum(c)
        for i in range(d+1):
            h=2**i
            if j%h==0:
                flow=sum(a for e,a in zip(E[:4*i+1],f) if e[0]==2*i)
                assert flow==h*((j//h)%2)
                z=flow
                pp=network(i,z)[2]
                assert all(p[v]-p[2*i]==pp[v] for v in range(2*i+2))
        rows.append((c,f))
    for i in range(d+1):
        h=2**i
        eta=eps*h*h/(256*W)
        assert 6*eps*D+2*W*eta<Q(1,32)
        B=9*eta*W/eps+F*D*(12*eps*D+2*W*eta)
        assert B<Q(h*h,10)
        assert B+2*h*(8*W*eta+2*B/(13*F))<Q(h*h,4)
        if h>=4:
            assert B<Q(h*h,20)
            assert B+2*h*(8*W*eta+2*B/(13*F))<Q(h*h,8)
        for j in range(0,F,h):
            c,f=rows[j];C,g=rows[j+h]
            for t in (Q(1,4),Q(1,2),Q(3,4)):
                loss=check(mix(c,C,t),mix(f,g,t))
                assert loss<=2*t*(1-t)*h*h
            if h==1:
                cm=mix(c,C,Q(1,2))
                assert check(cm,f)==check(cm,g)==0
                for t in (Q(1,8),Q(3,8),Q(5,8),Q(7,8)):
                    assert check(mix(c,C,t),f if t<Q(1,2) else g)==0
                    for level in range(2,d+1):
                        width=2**level
                        z=(j+t)%(2*width)
                        z=min(z,2*width-z)
                        low=int(z)
                        P=network(level,low)[2]
                        R=network(level,low+1)[2]
                        interp=mix(P,R,z-low)
                        full=mix(network(d,j)[2],network(d,j+1)[2],t)
                        assert [v-full[2*level] for v in full[:2*level+2]]==interp
                        inner=network(level,0)[0]
                        nr=int(z+Q(1,2))
                        assert K(inner,interp,network(level,nr)[1])==0
                assert check(mix(c,cm,Q(1,2)),f)==0
                assert check(mix(cm,C,Q(1,2)),g)==0
    print('d',d,'checkpoints',F+1,'chords',2*F-1,'OK')

def test_infeasible():
    # Exhaustive small arbitrary box flows, not assumed conserved.
    E=network(1,0)[0]
    for f in product(range(3),repeat=len(E)):
        f=[Q(t,2) for t in f]
        div=[0]*4
        for (u,v,b,c),a in zip(E,f):
            div[u]+=a;div[v]-=a
        H=sum(map(abs,div[:2]))
        for z in (0,2):
            if (z==0 and div[2]>=1) or (z==2 and div[2]<=1):
                assert K(E,network(1,z)[2],f)>=1-4*H
    print('243 off-conservation box flows OK')

if __name__=='__main__':
    test_infeasible()
    for d in range(2,1+int(sys.argv[1] if len(sys.argv)>1 else 7)):
        test(d)
