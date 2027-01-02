# Aligned games: the joint budget-table law, including the norm parameter

## Result

There are $m\ge2$ targets and finitely many types of probabilities $\pi_i$.
Coverage $c\in[0,1]^m$ sums to the announced budget $r\in[0,m]$.
Type $i$ plays a distribution $x_i$ with payoffs $a_{it}-b_{it}c_t$.
The defender maximizes $\sum_t w_t A_t c_t$ for fixed aggregate attack
$A_t=\sum_i\pi_i x_{it}$, ignoring terms independent of coverage.
Assume **alignment**:
$$
b_{it}=\beta_i v_t,\qquad w_t=G v_t,\qquad
0\le \beta_i,G,v_t\le1,\quad \max_t v_t=1.
$$
Use the maximum $e$ of defender and ex ante attacker regrets. For
$1\le p\le\infty$ use probability measure $dr/m$ and the normalized
$L^p$ norm (pointwise supremum for infinity).

**Theorem.** The worst-case minimum number of common affine intervals for
a **joint** table of error at most $\eta$, $0<\eta\le1$, is
$$
\Theta\left(\sqrt{\frac{\min\{\log(2m),p,1/\eta\}}{\eta}}\right)
$$
with absolute constants. Upper tables are continuous, spend exactly and
have coordinatewise nondecreasing coverage. Lower bounds count only the
attack vector, allow jumps and arbitrary feasible defense witnesses, and
use strictly positive gains and slopes and realized attack utilities in
$[0,1]$. The number of types is unrestricted.

Thus the mean costs order $1/\sqrt\eta$ independently of dimension.
Uniform error can incur a square-root logarithmic premium before reaching
the dimension-free ceiling. This is not a defender-only lower bound, a
typewise guarantee, or a theorem for arbitrary rank-one slopes. It
complements the two-target result of [PR #13](https://github.com/ayame-aqua/bayesian-security-games/pull/13).

## Upper bound

First assume positive factors. Normalize each type and use the saddle payoff
$$
P(c,x)=\sum_{it}\pi_i x_{it}(a_{it}/\beta_i-v_t c_t).
$$
The defender minimizes, the attacker maximizes. Original defender regret
is the minimizing regret times $G$; type regrets are the normalized ones
times $\beta_i$. Hence $e$ is at most the saddle gap. Write
$f(c)=\max_x P(c,x)$ and $d_x(r)=\min_{\sum c=r}P(c,x)$ on the box.
By finite-dimensional minimax, $V(r)=\min_{\sum c=r} f(c)=\max_x d_x(r)$.
Every pair of primal and dual optimizers is a saddle pair.

**Ordered selection.** Each type maximum satisfies the lattice inequality
$f_i(c\wedge z)+f_i(c\vee z)\le f_i(c)+f_i(z)$: the first term is the
larger value, the second at most the smaller. Regularize $f$ by adding
$\epsilon\sum c_t^2$; this preserves the inequality. Its unique constrained
minimizer at any interior budget also minimizes the regularized objective
minus $g\sum c_t$ on the box, for a supporting slope $g$ of the convex
regularized budget value. For budgets in increasing order the slopes
satisfy $g\le h$. Replacing their minimizers $c,z$ by $c\wedge z,c\vee z$
cannot increase the sum of these two penalized objectives: the linear
change is $(g-h)\sum(c_t-z_t)_+$. Uniqueness forces $c\le z$.
Endpoints are automatic. As $\epsilon\downarrow0$ the minimizers converge
to the unique least-norm primal optimizers (compactness and comparison
with any optimizer). Thus ordered saddle nodes exist.

**Chords.** At fixed $x$, greedy allocation to decreasing $v_t A_t$
makes $d_x$ convex with slopes in $[-1,0]$ and total drop at most one,
since the scores sum to at most one. The same bounds hold for $V$.
At each node choose a slope $g$ of a supporting line to the optimal
$d_x$ in this range, using one-sided slopes at endpoints. It also supports
$V$, so the chosen slopes are nondecreasing. Between $a,b$ interpolate
both strategies at fraction $u$. Convexity of $f$ bounds the primal by
the value chord. Concavity in $x$ of $d_x(r)$ bounds the dual below by
the mixture of the two supporting lines evaluated at $r$. Subtracting gives
$$
e\le u(1-u)(b-a)(g_b-g_a).
$$

On a block of length $L$ and slope variation $D$, tolerance $t>0$
therefore costs $O(1+\sqrt{LD/t})$ pieces. For $D=0$ use one.
Otherwise take a finite mesh of step at most $4t$, including both ends.
From the last retained node go as far as possible with increment of
$r/L+g/D$ at most $\sqrt{t/(LD)}$, or take one step if necessary.
The product bound follows by AM-GM or the mesh bound. Any two consecutive
pieces consume more than this increment limit out of a total of two.

**Dimension-free alternative on any interval.** For $0<t\le1$ split by
value decreases of $t$ (last possibly smaller). On each chord hold the
right attack: its dual value is at least the right endpoint value, while
the primal is at most the left value. To join continuously, interpolate
from the left attack over the first $\min(t,b-a)$ budget units, keeping
the coverage chord. The left attack also loses at most $t$ there by its
dual slope bound; concavity gives the result. Cost is $O(1/t)$.
Use identical endpoint pairs throughout.

**Summation.** For the dyadic blocks $[a,2a]$,
$$
LD\le a(-g_a)\le 2\int_{a/2}^{a}(-V'(r))\,dr.
$$
The preceding half-blocks are disjoint up to endpoints, so the sum is
at most two. For the uniform bound halve from $m$ until the remaining
prefix has length at most one; charge at most one more for it. With
$J=O(\log(2m))$ blocks Cauchy-Schwarz gives $O(J+\sqrt{J/\eta})$.
If $\log(2m)>1/\eta$ use the dimension-free alternative instead.

For finite $p$ with $p\eta<1$, halve from $m$ exactly
$n=\lceil p\log_2(1/(p\eta))\rceil$ times. Give the remaining prefix
tolerance $1/(8p)$ at cost $O(p)$. Give each other block of relative
length $\lambda=2^{-j}$, $1\le j\le n$, tolerance
$t_j=\eta\lambda^{-1/(2p)}/8$. The normalized error to power $p$ is
at most $(\eta/8)^p(1+\sum_{j\ge1}2^{-j/2})\le\eta^p$.
Cauchy-Schwarz and $\sum 2^{-j/(2p)}=O(p)$ give cost
$O(p+n+\sqrt{p/\eta})=O(\sqrt{p/\eta})$ since
$\sqrt z\log(1/z)$ is bounded on $(0,1]$. For $p\eta\ge1$ the
dimension-free alternative suffices. Take the best bound.

Zero factors follow by positive aligned approximation. To avoid
collapsing continuous transitions, partition the dimension-free
alternative on a **fixed** mesh of step at most $t/2$, taking the
farthest endpoint with drop at most $t$. Any two consecutive pieces
before blending consume more than $t$ in total. Include every possible
blend endpoint in the finite candidate set. All chord meshes too can
be fixed independently of parameters. Pass to a subsequence with
identical retained indices and converging node profiles. Original
regrets are continuous, so the block bounds pass to the limit.

## Matching lower bound by groups of switching types

It suffices to take $\eta\le2^{-24}$; otherwise the trivial one-piece
lower bound works up to an absolute factor. Put
$$
K=\lfloor\min(\log_2 m,p,2^{-24}/\eta)\rfloor,\quad
s_0=\lfloor(m-1)/(2^K-1)\rfloor,\qquad s_j=2^j s_0,\quad 0\le j<K .
$$
Use groups of $s_j$ targets and reserve at least one unused target.
Each group has mass $1/K$, divided equally over its sites. At each site
half its mass has threshold 1, the rest is split evenly over the $M$
midpoints of equal subintervals of $[0,1]$, with $M=\lceil8/\sqrt\eta\rceil$.

First use auxiliary unit-scale payoff $P_0$: a type of threshold $q$
gets $q-c_t$ at its own site and zero intercept elsewhere, with slope
one on all group sites and zero on unused sites. Thus its best payoff
is $(q-c_t)_+$. On the budget block of group $j$, fill earlier groups
completely, later groups and unused sites not at all, and every current
site to $z\in[0,1]$, where $r=\sum_{i<j}s_i+s_jz$. Call this $c^*$.
It minimizes the best-response payoff: let anchors play their own site
even at equality and midpoint types play it if $q>c_t$, otherwise play
an unused site. Scores in each group are equal and between $1/(2Ks_i)$
and $1/(Ks_i)$, so the proposed allocation is greedy. This proves the
saddle claim including ties.

For strictly positive data give unused sites slope $\eta$ instead,
obtaining $P_\eta$ within $\eta$ of $P_0$. Use actual attack payoffs
$(1+\text{unit payoff})/2$ and gains $v_t/2$, where $v$ is the
perturbed slope vector. This is aligned with $\beta_i=G=1/2$ and has
the stated payoff bounds. For any witness $(c,x)$,
$$
4e\ge\max_y P_\eta(c,y)-\min_d P_\eta(d,x)
\ge \max_y P_0(c^*,y)-P_0(c^*,x)-\eta .
$$
Indeed the perturbed minimax value drops by at most $\eta$ and
$P_\eta(c^*,x)=P_0(c^*,x)$. Write $E=4e+\eta$; it dominates attack
loss at the known reference coverage regardless of the actual defense.

Intersect an affine attack piece with a group block, in local coordinates
$[a,a+h]$. If $h\ge8/M$, the central quarter contains at least $Mh/8$
threshold midpoints, hence mass at least $h/(16K)$ across current sites.
Pair local fractions $u\in[1/8,1/4]$ and $u+5/8$ of this interval.
For each such type the first budget favors its site and the second
favors leaving it, each by at least $h/8$ relative to the best alternative.
The two wrong-action probabilities sum to at least $3/8$, since the own
probability is affine and bounded in $[0,1]$ on the piece. Integrating
these pairs gives
$$
\int_a^{a+h} E\,dz\ \ge\ h^3/(4096K).
$$
Open ends and jumps do not affect this estimate.

Every block has relative length at least $1/(4\cdot2^K)$, by the floor
bound for $s_0$. Thus its local mean of $e$ is at most $8\eta$ by
Hölder and $K\le p$ (immediate for infinity), so its mean of $E$ is
at most $33\eta$. If there are $n_j$ pieces in the block, either short
pieces cover at least half, giving $n_j\ge M/16$, or the long pieces
have sum of cubes at least $1/(8n_j^2)$ by Jensen. In either case
$n_j\ge 1/\sqrt{8\cdot4096\cdot33K\eta}$. This exceeds three by the
cap on $K$. Cutting at block boundaries adds at most $K-1$ pieces on
their union. Summing proves $\Omega(\sqrt{K/\eta})$, as claimed.

This is an analytic argument, not a Lean formalization or priority claim.
Run **node check.js** for small integer regressions of the midpoint count,
paired probabilities and greedy saddle witnesses.

