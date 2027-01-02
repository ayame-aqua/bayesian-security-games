# Exact equilibrium fibers and sharp defender piece counts

An analytic supplement for the [game $G_d$](https://github.com/ayame-aqua/bayesian-security-games/blob/db744832ee2d24b4305608b8b1532dc03236d4b3/main.tex#L340-L437).
We use [the reference construction, §4](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
and [the elementary interior estimate, §1](https://github.com/ayame-aqua/bayesian-security-games/blob/d7680fd59c64af8b2d9b50c4d504a1e3ae736086/research/defender-only-tracking/README.md).
No new Lean formalization is asserted.

Let $d\ge2$, $F=2^d$, $m=2d+2$, $D=4F$, $W=5F-3$,
$\varepsilon=1/(32mFD^2)$, $\sigma=\varepsilon/W$.
Use the affine index
$$
 r(t)=m/4+m(2/D+\varepsilon)t,\qquad I=r([0,F]),\quad J=[0,m-1].
$$
Write $z_i(t)=\operatorname{dist}(t,2^{i+1}\mathbb Z)$ and
$c^*_{S_i,T_i}(t)=r(t)/m\pm\varepsilon z_i(t)$ on I.
Write $x^n$ for the checkpoint attack of flow n. Pieces are intervals
of budgets with affine output; jumps are allowed. In the defender-only
problem witnesses can vary arbitrarily. All exact claims are pointwise.

**Results.** On I, between half-integer indices every equilibrium has
the nearest-integer attack. At each half-integer $s=j+1/2$ the entire
equilibrium set is
$$
 \{c^*(s)\}\times\operatorname{conv}\{x^j,x^{j+1}\}.
$$
The exact minimum piece counts are:

| Output | I | J |
|---|---:|---:|
| Joint profile, or attacks alone | $F+1$ | $F+1$ |
| Coverage alone | $F/2$ | $F/2+1$ |
| Single site $S_1$ alone | $F/2$ | $F/2+1$ |

Coverage minima allow continuous, coordinatewise nondecreasing
realizations. Indeed on both intervals the coverage and single-site minima remain
unchanged for **uniform** maximum regret at most $\sigma/256$
(defender and ex ante attacker). This is not an exact-count statement
for mean regret. Joint or attack continuity is impossible at zero error.

## 1. A spanning path at every switch

At s use $x^*=(x^j+x^{j+1})/2$, a best response with loads q.
Its ordinary flows coincide with the real-index folded flow: all
link formulas are affine between consecutive integers. At capacity
$2a$ the value z is half-integral. Each zero-cost link carries
$\min(z,a)$ and each costly link carries $(z-a)_+$. Hence precisely
two links split, with at least half a raw unit on each endpoint.
The split links match the parent and child terminal pairs. Adding
these matchings successively to the split base edge gives a spanning
path with endpoints $S_d,T_d$. All other ordinary links strictly
prefer their selected endpoint: in units of $\varepsilon$ the head
advantages are $z-z'$ and $z+z'-2a$ for $z'=\min(z,2a-z)$,
and $z\ne a$. Off-endpoint targets are strictly worse. The bypass
is tied and closes the path into a cycle.

Consider any coverage c in I (meaning its budget r lies in I) and
attack x with maximum regret $e\le\sigma/256$. By the interior estimate
$\|A-q\|_1\le8e$, where A denotes the target loads. Compare to **any**
switch s, not necessarily at the same budget. Put
$B=R_A(c,x^*)/\sigma$, $\Delta=c-c^*(s)$ and $b=(r-r(s))/m$.
Each path edge charges at least half the absolute endpoint difference
of $\Delta$ in units of $\varepsilon$ to B. Summing along paths gives
$$
 \operatorname{diam}\Delta\le2\varepsilon B,\qquad
 \|\Delta-b\mathbf1\|_\infty\le2\varepsilon B.
$$
Reverse regret comparison gives
$$
 R_A(c,x^*)+R_A(c^*(s),x)=
 R_A(c,x)+\langle x-x^*,U(c)-U(c^*(s))\rangle
$$
with prior weights. The common slopes cost at most $8e$ since
$\|\Delta\|_\infty\le1$; the extra bypass slope costs at most
$\sigma FD|\Delta_{T_d}|$. Thus
$$
 (1-\kappa)B\le 9e/\sigma+FD|b|,\qquad
 \kappa=2\varepsilon FD=1/(16mD)<1/2.
$$
At equal budgets and zero error this forces $\Delta=0$.
At zero error and unequal budgets,
$|\Delta_{T_d}-b|\le\kappa|b|/(1-\kappa)<|b|$.
In particular the candidate sink coverage is on the correct side
of **every** switch value.

## 2. All possible attacks

At a switch, exact loads q and the strict preferences fix all
ordinary types outside the path. On the cycle the remaining
variations are circulations in raw units: changing the head mass
subtracts the same mass from the tail. This is a one-dimensional
space, with the base flow as a coordinate. Its box bounds are
$[0,1]$ on that edge and both extremes occur at $x^j,x^{j+1}$
by parity. This proves the stated segment, including all endpoints.

For exact candidates elsewhere on I restrict attacker optimization to
the fixed polytope of probability rows with loads q. The actual attack
belongs to it and maximizes the restricted objective. After dropping
the common term $-q\cdot c$, that objective is
$$
 \sum_{\theta,v}p_\theta a_{\theta v}x_{\theta v}
 -(F/W)\varepsilon D c_{T_d}x_{\mathrm{byp},T_d}.
$$
At a switch its maximizing face is exactly the segment just found:
the unrestricted maximum is attained there, and every q-loaded best
response makes the defender indifferent. Between successive switch
sink values the objective is a strict convex combination of their
objectives. Their maximizing faces intersect at exactly the common
checkpoint attack (use the bypass fractions $1-n/F$). Hence this
attack is the unique maximizer there. Below the first switch,
$x^0$ uniquely maximizes on that face the bypass sink fraction and
already attains its global upper bound one; above the last switch
use $x^F$ and zero. The ordering proved in §1 now identifies the
attack everywhere on I. Conversely at a nonswitch budget the entire
coverage fiber is the feasible slice cut out by requiring every
action used by this unique attack to be a best response, since its
loads are q. These are linear inequalities.

Consequently any attack tracker has at least $F+1$ pieces: an affine
piece constant on an open interval cannot assume a different value
on another open interval. For attainment on J, connect consecutive
switch coverages by chords, adjoining the zero coverage at budget
zero and the right endpoint profile of §4 below. Use the common
nearest-integer attack on each intervening interval. Its optimality
inequalities are affine and hold at both ends; loads q keep the
defender optimal. At zero the attack $x^0$ is optimal by intercepts.
Either adjacent attack works at a switch. This proves the first row.

## 3. Half as many defender pieces

At the switches the detrended scalar $(c^*_{S_1}-r/m)/\varepsilon$
takes successive values $1/2,3/2,3/2,1/2$ repeated. Every consecutive
triple has absolute second difference one. Even at error
$e\le\sigma/256$, §1 at $b=0$ bounds the change of each value by
$18/(256(1-\kappa))<1/4$. No such triple is collinear. Thus an
affine interval covers at most two switches, giving $F/2$ pieces
already for this one site. On J, equality for the scalar would require two switches per piece, with the first
piece including budget zero and the first two switches. Yet the detrended scalar there
starts below $3/4$ at $t=1/2$ and rises with slope greater than $1/2$.
Extrapolating to $r^{-1}(0)=-1/(4(2/D+\varepsilon))<-1$ makes it
negative, impossible at zero budget. Hence one additional piece is
necessary on J even for this scalar.

For the upper bound on I keep all reference pairs except the base,
replacing $z_0$ by the constant $1/2$. Use nearest-integer attacks.
The base is always indifferent. At stage one the zero-cost and
costly head advantages in scaled units are $z_1-1/2$ and
$z_1-3/2$. The rounded flow value there is respectively 0, 1 or 2
as $z_1$ passes the two thresholds, with either adjacent choice at
ties. Thus all played actions remain optimal. Higher stages and the
bypass are unchanged; nonincident targets remain inferior by the
intercept gap. Now all breakpoints are even indices, proving the
upper bound with continuous increasing coverages on I. In particular
the base source itself can be affine throughout I.

## 4. Outer budgets

On the right continue the last affine coverage formula without a
break: for $F\le t\le r^{-1}(m-1)<3F/2$ set
$$
 z_d=t,\qquad z_i=F-t\ (1\le i<d),\qquad z_0=1/2
$$
as **signed offsets** in the coverage formula, retaining $x^F$.
At the top the zero-cost links prefer their heads and the costly
links tie. All inner values of the attack flow are zero. Between
equal negative offsets the zero-cost links tie and costly ones
prefer tails; at stage one both prefer tails. The base ties and
the bypass still ties by the top formula. Coverage is increasing
and feasible since $3F\varepsilon/2<1/m$; its diameter is at most
$3F\varepsilon$, well below the nonincident penalty $16F\varepsilon$
relative to the unit-slope tail. On the left join zero coverage to
the modified profile at $t=0$ with $x^0$. This gives both remaining upper bounds.

## Reproduction

Run `node verify.js` here. The integer checks cover 8,188 switch
paths in dimensions 2 through 12 and 106,455 sampled profile cases
including ties and the signed continuation (link inequalities only
past the final budget). They test the construction, not the general
uniqueness or lower-bound proof.
