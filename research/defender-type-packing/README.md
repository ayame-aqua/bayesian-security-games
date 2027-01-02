# Storing only the defender: two-target type norms and an interim saving

## Model and results

Use the [type-norm model](https://github.com/ayame-aqua/bayesian-security-games/blob/3daef9b716e7a165eb04643b275667b7d1abb332/research/type-norm-tables/README.md).
At budget $r\in[0,2]$ cover $(u,r-u)\in[0,1]^2$. Type $i$ of prior
$\pi_i$ has payoffs $a_{it}-b_{it}c_t$; defender scores are $w_t$ times
the target's aggregate attack probability. Slopes and gains lie in $[0,1]$.
Let $e_q$ be the larger of defender regret and the prior-weighted $L^q$
norm of individual attack regrets, using all types for the maximum.
Take the budget norm $L^p(dr/2)$ afterwards, using pointwise supremum at
infinity. Only affine intervals of $u$ count. Attack witnesses can be
arbitrary measurable functions; the finite type count is unrestricted.

Let $E_{p,q}(K)$ be worst-case optimal error with at most $K$ intervals.
Lower bounds permit jumps. Upper bounds give continuous nondecreasing
coverages of both sites. Uniformly in the budget norm $1\le p\le\infty$:

* For every fixed $1\le q<\infty$,
  $E_{p,q}(K)=\Theta_q(K^{-1-1/q})$.
* For the maximum over types,
  $$
  \frac{c}{K\log(2K)}\le E_{p,\infty}(K)
  \le\frac{C}{K\sqrt{\log(2K)}} .
  $$
  Equivalently the interim length at small tolerance is between order
  $1/(\eta\log(1/\eta))$ and order $1/(\eta\sqrt{\log(1/\eta)})$.
  This leaves a square-root logarithmic gap but **strictly separates**
  defender storage from the joint interim rate $\Theta(1/\eta)$.

The finite-$q$ upper bound follows by storing the coverage from the
linked joint theorem. Its lower-bound family has an easy defense; the
following family does not.

## Alternation with distant anchors

Take even $N=8K+8$, $r_j=1/2+j/(2N)$ for $0\le j\le N$, and
$s_i=(r_{i-1}+r_i)/2$. Give both sites gain one. Use $2N+1$ equal-prior
types, each with utility difference $(\ell(r)-u)/2$:
$$
\ell_i=r/2+(-1)^{i+1}(r-s_i)/4,\quad 1\le i\le N,
$$
plus $N/2$ copies of $r/2+1/8$ and $N/2+1$ copies of $r/2-1/8$.
Use $b_2=\ell'/2$, $b_1=(1-\ell')/2$ and
$a_1=1/2+\ell(0)/4$, $a_2=1/2-\ell(0)/4$. Realized utilities and
slopes are positive and at most one.

Throughout $|r-r_j|\le1/(8N)$, at $u=r/2$ the number favoring site
one is $N+(j\bmod 2)$: half the light lines start above, and successive
crossings alternate. Suppose coverage is on the wrong side, including
equality. Every majority type retains at least its original gap. The
defender can transfer at least $1/6$ of coverage toward that site.
Consequently if $e_q\le\delta$ the aggregate attack on it is at most
$1/2+3\delta$, forcing at least $1/(6N)-3\delta$ majority mass to play
the inferior site.

Let $q'$ be the conjugate and $S=\|(1/k)_{k=1}^N\|_{\ell^{q'}}$ with
counting measure. Each anchor has gap at least $1/16$ if in the majority.
On each side of the window the $k$-th crossing out has gap at least
$k/(64N)$ at equal coverage. Hence the prior-weighted inverse-gap
$q'$-norm restricted to the majority (zero elsewhere) is at most
$80 N^{1/q}S$, by summing the two lists and including the anchors.
Hölder bounds the wrong mass by $80 N^{1/q}S\delta$. Taking
$\delta=1/(1024 N^{1+1/q} S)$ contradicts the required mass.

Thus good points force strictly alternating signs of $u-r/2$. Group
consecutive windows in disjoint triples. A triple with a good point
in every window requires a breakpoint in its span. At least
$\lfloor(N+1)/3\rfloor-(K-1)\ge N/8$ triples lose a whole window;
the normalized mean is at least $\delta/64$. For fixed finite $q$,
$S$ is bounded independently of $N$; at infinity it is harmonic.

## Interim upper bound: reuse the mixing capacity of nearby types

Here the attack is **not** interpolated. At each queried coverage we
may distribute a small amount of suboptimal play over many different
types. We show that intervals where this fails cannot pack densely.

### Exact reference and dual slopes

First take positive defender gains. Set $\alpha=w_2/(w_1+w_2)$.
Represent the preference difference by the sign of $\ell_i(r)-u$,
where for $d_i=b_{i1}+b_{i2}>0$,
$\ell_i=(a_{i1}-a_{i2}+b_{i2}r)/d_i$. The true absolute gap is at most
$2|\ell_i-u|$. For constant differences $D_i$ with $d_i=0$, use the
constant line $2+|D_i|$ if $D_i\ge0$, and $-2-|D_i|$ otherwise.
These artificial preferences imply genuine best replies and the same
gap bound. All line slopes $v_i$ lie in $[0,1]$.

Take the lower weighted $(1-\alpha)$ quantile $z(r)$ of the lines
clipped to $[\max(0,r-1),\min(1,r)]$. Both $z$ and $r-z$ are
nondecreasing and 1-Lipschitz. This is exact equilibrium coverage:
in the interior choose best replies $x_i$ (probabilities on site one)
with $\sum\pi_i x_i=\alpha$ by splitting ties. At a lower clipping
boundary one can choose aggregate at most $\alpha$, at an upper
boundary at least $\alpha$; singleton budgets are automatic.

On the initial and final stretches where some coverage is zero or one,
the vector is already affine on a constant number of pieces. Indeed
each coordinate leaves zero and reaches one at most once. The remaining
open interval has both coverages interior. At its endpoints use limiting
balanced best replies. If it is empty there is nothing to prove.

On this closed interior stretch define
$$
F(r,u)=\alpha u+\sum_i\pi_i(\ell_i(r)-u)_+,\qquad
V(r)=F(r,z(r)).
$$
The affine line $\sum_i\pi_i x_i\ell_i(s)$ of any balanced best reply
at $r$ supports $V(s)$ from below, with equality at $r$. Thus
$g(r)=\sum_i\pi_i v_i x_i(r)$ is nondecreasing in $[0,1]$ for any
consistent choice. On the chord $u$ through exact coverages at $a,b$,
convexity of $F$ and these supporting lines give
$$
0\le F(r,u)-V(r)\le (b-a)(g(b)-g(a)).
$$

### A failed chord pays for slope variation elsewhere

Call a chord good if at every point it admits balanced attacks with
each regret at most $\tau$, $0<\tau\le1$. This is a row-interval
feasibility test: each row may put up to the allowed wrong probability
on its inferior site. Measurable witnesses follow by filling these
intervals in fixed order to reach aggregate $\alpha$. Chords of width
at most $\tau$ are good by using the nearest endpoint's balanced attack:
each payoff changes by at most half the width.

Consider a bad chord $I=[a,b]$ with width $h$ and slope increment
$M=g(b)-g(a)$. At a failing point $r$ suppose $u<z(r)$; otherwise
interchange sites. Write $x=x(r)$ and $P=\{i:\ell_i(r)>u\}$. All
positive $x_i$ occur in $P$. For $i\in P$ put
$y_i=\min(1,\tau/(2(\ell_i(r)-u)))$. We can play site two with
probability $y_i$ without exceeding tolerance. Failure implies
$\sum_P\pi_i(1-y_i)>\alpha$ since playing one throughout $P$ already
gives at least $\alpha$. Therefore
$$
\sum_P\pi_i x_i y_i
<\sum_P\pi_i(1-x_i)(1-y_i)
\le (2/\tau)(F(r,u)-V(r))\le 2hM/\tau. \tag{1}
$$
The middle inequality uses the exact loss identity
$F(r,u)-V(r)=\sum_P\pi_i(1-x_i)(\ell_i(r)-u)$.
In particular $M>0$. For the other sign use $1-x_i$, $1-\alpha$,
and lines $s-\ell_i(s)$: slope increments are unchanged because
both aggregate probabilities are fixed.

Consider any ordered family of disjoint-interior bad chords $I_j$.
For the failing point in $I_i$ and $D\ge h_i$, all chords $I_j$
contained in $[r-D,r+D]$ satisfy collectively
$$
\sum_{j:I_j\subset[r-D,r+D]} M_j
\le 2\sum_{k\in P:\ell_k(r)-u\le 2D}\pi_k x_k. \tag{2}
$$
Indeed their total increment is bounded by the slope difference across
the clipped neighborhood. Compare $x(r)$ separately with the balanced
attacks at its two ends. Each absolute slope difference is at most
the mass removed from $x(r)$, by balance and $0\le v_k\le1$.
A row losing any probability must have $\ell_k(s)\le z(s)$ at that
end $s$. Since $\ell_k-z$ is 1-Lipschitz and $|z(r)-u|\le h_i$,
its gap above the chord at $r$ is at most $2D$. This proves (2).

Put $D_{ij}$ equal to the length of the hull of $I_i,I_j$. Integrate
(2) against $D^{-2}\,dD$ from $h_i$ to infinity. Each chord contributes
at least $M_j/D_{ij}$; each row on the right contributes at most
$2\pi_k x_k\min(1/h_i,2/(\ell_k(r)-u))\le 8\pi_k x_k y_k/\tau$
since bad chords have $h_i>\tau$. Applying (1) gives
$$
\sum_j M_j/D_{ij}\le 16 h_i M_i/\tau^2 .
$$

### Packing and table construction

Divide by $M_i$ and sum over $i$. Pair opposite ratios using AM-GM.
For $n$ bad chords this yields
$$
2\sum_{i<j}1/D_{ij}\le16\sum_i h_i/\tau^2\le32/\tau^2.
$$
For $1\le k\le n/2$, the hulls of pairs $i,i+k$ overlap at most
$k+1$ times almost everywhere, so $\sum_i D_{i,i+k}\le2(k+1)$.
Cauchy-Schwarz now gives a reciprocal sum at least
$(n-k)^2/(2(k+1))$ at that separation. Summing yields
$n^2\log(2n)=O(\tau^{-2})$ for $n\ge2$, hence
$n=O(1/(\tau\sqrt{\log(2/\tau)}))$.

To obtain a table, take a finite grid of spacing at most $\tau$ and
from each retained point take the farthest good endpoint. Extending
each nonfinal selected chord by one grid step makes a bad chord,
regardless of whether goodness is monotone. Every other extended
chord has disjoint interior. The packing bound therefore controls
the total number of pieces. Join the exact boundary stretches.
For zero gains floor them at $\eta/2$ and take $\tau=\eta/2$;
the gain change alters any defender deviation by at most $\eta/2$.
This proves the length bound and, by inversion, the error bound.

The arguments are analytic, not Lean formalizations or claims of priority.
Run **node check.js** for integer checks on sign windows, distance ranks
and the overlap estimate. These regressions do not prove the packing lemma.

