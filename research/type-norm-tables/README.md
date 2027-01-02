# Two targets: how aggregation across types changes the optimal exponent

## Statement

For budget $r\in[0,2]$ the defender chooses $c\in[0,1]^2$ with
$c_1+c_2=r$. Type $i$ of prior $\pi_i$ plays a probability row $x_i$
on payoffs $a_{it}-b_{it}c_t$. The defender's scores per unit of coverage
are $w_t\sum_i\pi_i x_{it}$. Assume $0\le b_{it},w_t\le1$ and allow
arbitrarily many (finitely many) types. Write $R_D$ for the best feasible
defender deviation gain and $R_i$ for type $i$'s best deviation gain.
For $1\le q,p\le\infty$, use
$$
e_q(r)=\max\{R_D(r),\| (R_i(r))_i\|_{L^q(\pi)}\},\qquad
E_{p,q}=\|e_q\|_{L^p(dr/2)} .
$$
At infinity take the maximum over all types or the pointwise supremum
over budgets, respectively. The type norm is taken **first**.

**Theorem.** With $K\ge1$ common affine budget intervals, the worst-case
optimal error is
$$
\Theta(K^{-1-1/q}).
$$
Equivalently, for $0<\eta\le1$ the worst-case optimal length is
$\Theta(\eta^{-q/(q+1)})$, interpreting the exponent as one at infinity.
Constants are absolute, including in both norm parameters. The upper
bound requires no lower bound on prior masses, outputs both strategies
continuously and spends the budget exactly with nondecreasing coverages.
The lower bound allows jumps and counts just the **attack vector** on a
common partition, with any measurable feasible defense witness.

In particular the usual ex ante criterion costs order $1/\sqrt\eta$,
whereas controlling every type costs order $1/\eta$. Averaging in budget
does not remove this difference. Even the same equal-prior games witness
all these rates simultaneously over a range of lengths. In those games
one affine defense is exactly optimal at every budget with unrestricted
attack witnesses. This is not a defense-only obstruction.

## One approximation controls all norms

We include the chord argument from the
[two-target ex ante note](https://github.com/ayame-aqua/bayesian-security-games/blob/e9844ed34663b3cd180572551f2a8306e12919bc/research/two-target-tables/README.md)
to track **both** the width and the average regret of each piece.

For now assume positive gains and $d_i=b_{i1}+b_{i2}>0$.
Write $u=c_1$, $I_r=[L,U]=[\max(0,r-1),\min(r,1)]$, and let $x_i$
now denote the probability of action one. The payoff difference is
$d_i(\ell_i(r)-u)$, with
$\ell_i(r)=(a_{i1}-a_{i2}+b_{i2}r)/d_i$ of slope in $[0,1]$.
Set $\alpha=w_2/(w_1+w_2)$ and consider the auxiliary saddle payoff
$$
P_r(u,x)=\alpha u+\sum_i\pi_i x_i(\ell_i(r)-u)
$$
minimized in $u$ and maximized in $x$. Its gap bounds $e_1$ up to
factor two: the original minimizing regret scales by $w_1+w_2$, and
each maximizing regret by $d_i$, all at most two.

At grid nodes take the lower weighted $(1-\alpha)$ quantile of the
lines, clipped to $I_r$. It minimizes the convex primal
$\alpha u+\sum_i\pi_i(\ell_i(r)-u)_+$ by the one-sided derivatives.
Choose best attacks, mixing on ties so that $D=\alpha-\sum_i\pi_i x_i$
is zero in the interior, nonnegative at the lower bound or nonpositive
at the upper bound, as allowed by the same derivatives. At a singleton
any best responses work. Include best replies of zero-mass types.
This gives saddle pairs. The clipped quantile is nondecreasing and
1-Lipschitz because every input and clipping bound is, so both coverage
coordinates are nondecreasing.

On each closed half $[0,1]$ and $[1,2]$, a fixed attack's dual value
$\sum_i\pi_i x_i\ell_i(r)+\min(DL,DU)$ is affine of slope in $[-1,1]$.
At each node the chosen attack's line supports the upper envelope, the
saddle value, so the slopes $g$ are nondecreasing on that half. Use a
single saddle pair at 1 with the appropriate slope on each side.

On a chord of width $s$ at fraction $t$, interpolate both strategies.
By joint convexity in $(r,u)$ the primal is at most the value chord;
by concavity in the attack the dual is at least the mixture of the
endpoint supporting lines evaluated at the current budget. Thus
$$
e_1\le2t(1-t)s\,\Delta g\le s\,\Delta g/2.
$$
Also $R_i\le 2t(1-t)s$ for **every** row: each action payoff falls by
at most the distance in budget, so the two endpoint best actions lose
at most $ts$ and $(1-t)s$, respectively, before mixing.

For integer $k\ge1$ start with mesh $1/k^2$ on each half. From each
retained node take the farthest node with $\Delta(r+g)\le1/k$, falling
back to one step. Every two consecutive chords use more than $1/k$ of
at most three available units per half. This gives at most $12k+2$
pieces. In both cases $s\le1/k$ and $s\Delta g\le2/k^2$. Therefore
$$
e_1\le k^{-2},\qquad e_\infty\le k^{-1},\qquad
e_q\le e_1^{1/q}e_\infty^{1-1/q}\le k^{-1-1/q}.
$$
The middle interpolation inequality follows by bounding $R_i^{q-1}$
by the maximum to that power; it applies to defender regret too.
The same construction works for zero parameters by positive approximation
on this fixed mesh and a convergent subsequence with unchanged retained
indices. Original regret inequalities are closed. Choose $k=\lfloor K/14\rfloor$
for $K\ge14$. For smaller $K$ one may use equal coverage and fixed best
attacks at zero: every regret is at most one.

## A common hard family, even for mean error

Use both gains one. Give each of $4M$ types equal prior. Of these,
$3M$ are identical anchors with $\ell(r)=r/2$. The other $M$ have
$$
s_j=1/2+(j-1/2)/(2M),\qquad
\ell_j(r)=r/2+(r-s_j)/4,\qquad 1\le j\le M.
$$
Realize each line by $b_2=\ell'/2$, $b_1=(1-\ell')/2$,
$a_1=1/2+\ell(0)/4$, $a_2=1/2-\ell(0)/4$.
The gap is $(\ell(r)-u)/2$, slopes are positive, and realized payoffs
lie in $[0,1]$. At $u=r/2$ let the light rows best respond. If their
total mass on action one is $A_{\rm light}$, assign every indifferent
anchor probability $(1/2-A_{\rm light})/(3/4)\in[1/3,2/3]$.
This makes both defender scores equal and proves exact implementability.

Fix any $K\le M/128$, set $n=2K$, $h=1/(16n)$, and partition $[1/2,1]$
into $n$ cells of length $8h$. Around each cell center $s$ collect the
light types with $|s_j-s|\le h/8$. The interval is a fraction $1/(32n)$
of the entire range, so it contains at least $M/(32n)-1\ge M/(64n)$
midpoints. Its prior mass is at least $\mu=1/(256n)$.
Call a point good when $e_q\le\delta=(h/512)\mu^{1/q}$.

**Anchor control.** At a good point with $u<r/2$, moving to $u=r$
increases coverage of target one by at least $1/4$. Thus aggregate
action-one probability is at most $1/2+2\delta$. Anchor mass playing
action two is at least $1/4-2\delta\ge1/8$, losing $(r/2-u)/2$ each.
Since $e_1\le e_q$, this gives $r/2-u\le16\delta$.
The other direction follows by interchanging targets. Consequently
$|u-r/2|\le h/32$.

**Three windows.** In each cell use windows of radius $h/4$ centered
at $s-3h,s-h,s+h$. Throughout each window the clustered switches are
at least $5h/8$ away. At good points the cluster therefore favors
action two in the first two windows and action one in the third,
with payoff advantage at least $(5h/32-h/32)/2=h/16$.
By Hölder, the cluster's conditional average regret is at most
$\delta\mu^{-1/q}=h/512$. Its average wrong probability is at most
$1/32$, in particular at most $1/8$.

If all three windows contain good points, the cluster's average
action-one probability is at most $1/8$ at the first two samples and
at least $7/8$ at the third. The first spacing is at least $3h/2$,
the second at most $5h/2$. No affine function satisfies these secant
bounds. Hence a partition break must occur in that cell's window span.
These closed spans are disjoint. With at most $K-1$ breaks at least
$n/2$ cells each have an entire bad window. Thus
$$
E_{p,q}\ge E_{1,q}\ge (n/2)(h/2)\delta/2
=\delta/128=\Omega(K^{-1-1/q}).
$$
The constants are uniform because $0\le1/q\le1$. No defense regularity
was used. Choosing $M\ge128K$ yields the minimax claim.

This is an analytic proof, not a Lean formalization or a priority claim.
Run **node check.js** for integer regressions of the window margins,
cluster counts and incompatible secants.

