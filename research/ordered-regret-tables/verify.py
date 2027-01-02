"""Exact regression checks. Python 3.10+, standard library, assertions on."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
if not __debug__:
    raise RuntimeError("Enable assertions")

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def step(c,rows,seed,rho,limit):
    # Rows: full utility intercepts, log-rho slope exponents, played masses.
    # Reconstruct the active graph from all targets, not prescribed ties.
    m=len(c)
    arcs=[]; state=[]; loads=[0]*m
    for a,b,x in rows:
        U=[a[i]-rho**b[i]*c[i] for i in range(m)]
        used=[i for i in range(m) if x[i]>0]
        theta=min(U[i] for i in used)
        assert theta==max(U)
        for i in used:
            loads[i]+=x[i]
            for j in range(m):
                if U[j]==theta and x[j]<sum(x):
                    arcs.append((i,j,b[j]-b[i]))
        state.append((U,theta,b,used))
    # All-pairs shortest paths. No negative cycle certifies the proposed
    # min-cost reset; row and column totals are checked by the caller.
    inf=10**6
    dist=[[0 if i==j else inf for j in range(m)] for i in range(m)]
    for i,j,w in arcs:dist[i][j]=min(dist[i][j],w)
    for k in range(m):
        for i in range(m):
            if dist[i][k]>=inf:continue
            for j in range(m):
                if dist[k][j]<inf:
                    dist[i][j]=min(dist[i][j],dist[i][k]+dist[k][j])
    assert all(dist[i][i]==0 for i in range(m))
    rate=[rho**(-v) if v<inf else Q(0) for v in dist[seed]]
    stops=[(limit-sum(c))/sum(rate)]
    stops.extend((1-x)/y for x,y in zip(c,rate) if y)
    for U,theta,b,used in state:
        slopes=[x*rho**j for x,j in zip(rate,b)]
        loss=max(slopes[i] for i in used)
        for val,slope in zip(U,slopes):
            if val==theta:assert slope>=loss
            elif loss>slope:stops.append((theta-val)/(loss-slope))
    h=min(stops)
    assert h>0
    return [x+h*y for x,y in zip(c,rate)],loads

def replay(d):
    F=2**d; m=2*d+2; D=4*F; eps=Q(1,32*m*F*D*D)
    rho=1+eps*D; S=m-2; T=m-1
    def attacks(n):
        rows=[]; q=[0]*m
        def add(u,v,cost,h,f,bypass=False):
            a=[10-16*F*eps]*m; b=[0]*m; x=[0]*m
            a[u]=10;a[v]=10-cost*eps;b[v]=int(bypass)
            x[u]=h-f;x[v]=f
            q[v if bypass else u]+=h
            rows.append((a,b,x))
        add(S,T,-F,F,F-n,True)
        y=n
        for i in range(d,0,-1):
            s=2*i;t=s+1;h=2**(i-1)
            low=min(h,y);high=max(y-h,0)
            add(s,s-2,0,h,low);add(t-2,t,0,h,low)
            add(s,t-2,2*h,h,high);add(s-2,t,2*h,h,high)
            y=low-high
        add(0,1,1,1,y)
        return rows,q
    c=[Q(0)]*m; cuts=[Q(0)]
    for n in range(F+1):
        rows,q=attacks(n)
        for _ in range(2 if n<F else 1):
            c,L=step(c,rows,S,rho,m-1)
            assert L==q
            cuts.append(sum(c))
        if n<F:
            s=n+Q(1,2)
            ref=[]
            for i in range(d+1):
                p=2**(i+1);z=min(s%p,p-s%p)
                mean=Q(1,4)+(Q(2,D)+eps)*s
                ref.extend([mean+eps*z,mean-eps*z])
            assert c==ref
    assert sum(c)==m-1 and len(cuts)==2*F+2
    if d==2:print("d=2 exact cuts:",*cuts)
    return len(cuts)-1

def alternating():
    rows=[([2,Q(15,8)],[0,0],[1,0]),([2,Q(17,8)],[0,1],[0,1])]
    c,_=step([Q(0),Q(0)],rows,0,Q(2),Q(1))
    for j in range(1,101):
        c,_=step(c,rows,1,Q(2),Q(1))
        c,L=step(c,rows,0,Q(2),Q(1))
        t=(1-Q(1,2**j))/4
        assert L==[1,1] and c==[t+Q(1,8),t] and sum(c)<Q(5,8)

def tables():
    # One attacker type; two targets. Enumerate breakpoints for the
    # defender's threshold and the attacker's indifference condition.
    tests=0
    for a,b,c,w,v in product(range(-2,3),range(1,4),range(1,4),range(1,4),range(1,4)):
        H=max(b,c,w,v); r0=Q(v,v+w)
        def node(r):
            lo=max(Q(0),r-1);hi=min(Q(1),r)
            s=min(hi,max(lo,(a+c*r)/(b+c)))
            gap=a-b*s+c*(r-s)
            return (s,r-s), (Q(1) if gap>0 else Q(0) if gap<0 else r0)
        def V(z):return max(a-b*z[0],-c*z[1])
        def e(z,x):
            r=sum(z); score=[x*w,(1-x)*v]
            best=max(score)*min(1,r)+min(score)*max(0,r-1)
            return max(best-dot(z,score),V(z)-x*(a-b*z[0])+(1-x)*c*z[1])
        def mix(x,y,u):return x+u*(y-x)
        nodes=[node(Q(j,8)) for j in range(17)]
        for z,x in nodes:assert not e(z,x)
        def charge(i,j):
            l,_=nodes[i];r,x=nodes[j]
            return V(l)-V(r)+sum(g*(1-t) for t,h,g in zip(l,r,[x*w,(1-x)*v]) if h==1)
        for i,(l,x) in enumerate(nodes):
            for j in range(i+1,len(nodes)):
                r,y=nodes[j];h=Q(j-i,8)
                assert all(a<=b for a,b in zip(l,r))
                C=charge(i,j)
                for u in [Q(1,4),Q(1,2),Q(3,4)]:
                    z=[mix(a,b,u) for a,b in zip(l,r)]
                    assert e(z,mix(x,y,u))<=2*H*h*u*(1-u)
                    assert e(z,y)<=C
                    tests+=1
        # Longest-path DP checks every partition of this grid.
        dp=[Q(0)]
        for j in range(1,17):dp.append(max(dp[i]+charge(i,j) for i in range(j)))
        assert dp[-1]<=max(b,c)+max(w,v)
    return tests

if __name__=="__main__":
    print("successful moves:",sum(replay(d) for d in range(2,8)))
    alternating();print("changing-root pairs: 100")
    print("interpolation samples:",tables())
