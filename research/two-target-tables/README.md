# Two targets: sharp strategic approximation at fixed dimension

**Theorem.** With two targets, any finite number of types, nonnegative
defender gains and attack slopes at most one (also nonnegative), the
worst-case minimum number of affine budget intervals is
$\Theta(\eta^{-1/2})$ as $\eta\downarrow0$. This holds for every normalized
$L^p$, $1\le p\le\infty$, of $e=\max(R_D,R_A)$ on $[0,2]$, where attack
regret is ex ante. The upper bound outputs a continuous joint profile,
spends the budget exactly and has nondecreasing coverages. The lower
bound counts only one coverage coordinate, allows jumps and arbitrary
measurable attack witnesses, and uses strictly positive slopes and gains
with realized utilities in $[0,1]$. The type count is unrestricted,
not fixed. This is not a typewise regret theorem.

## A scalar saddle representation

Write $u=c_1$, $c_2=r-u$, $I_r=[L,U]=[\max(0,r-1),\min(r,1)]$,
and let $x_i$ be type $i$'s probability of target 1, with prior $p_i$.
Put $A=\sum p_i x_i$, $q=w_2/(w_1+w_2)$. For now assume positive gains
and $d_i=b_{i1}+b_{i2}>0$. The utility difference is
$d_i(\ell_i(r)-u)$ where
$\ell_i(r)=(a_{i1}-a_{i2}+b_{i2}r)/d_i$ has slope in $[0,1]$.
Use the auxiliary payoff
$$
P_r(u,x)=qu+\sum_i p_i x_i(\ell_i(r)-u).
$$
The defender minimizes and the attacker maximizes. The original defender
regret equals the minimizing regret times $w_1+w_2$; the original
attack regret weights the nonnegative typewise maximizing regrets by
$d_i$ before averaging. Hence $e$ is at most twice the saddle gap.
This rescaling works because there is only one payoff difference per type.

Select the smallest minimizer over $I_r$ of
$f_r(u)=qu+\sum p_i(\ell_i(r)-u)_+$.
It is the lower weighted $(1-q)$ quantile (first cumulative mass at
least $1-q$ in ascending order), clipped to $I_r$, by the left and right
derivatives. The quantile and both clipping bounds are nondecreasing
and 1-Lipschitz: moving every entry by between zero and $h$ moves the
quantile by between zero and $h$. Thus both coverages are ordered.
At each selected point choose maximizing attacks, mixing on ties to make
$D=q-A$ zero in the interior, nonnegative at a lower endpoint or
nonpositive at an upper endpoint, as the same derivative conditions
permit. At a singleton any maximizing attack works. These are saddle pairs.

## Paying for interpolation by slope variation

On either closed half $[0,1]$ or $[1,2]$, separately, each fixed attack
has affine dual value
$$
d_x(r)=\min_{u\in I_r}P_r(u,x)=\sum p_i x_i\ell_i(r)+\min(DL,DU).
$$
Its slope lies in $[-1,1]$: the first slope lies in $[0,A]$ and
the second is zero or $q-A$. The saddle value $V$ is their upper
envelope. At selected nodes the corresponding lines touch it, so their
slopes $g$ are nondecreasing within a half. Use one common pair at 1,
but compute slopes separately on each side.

Between nodes $a<b$, interpolate both components with fraction $t$.
Joint convexity in $(r,u)$ bounds the primal value by the chord of $V$.
Concavity in $x$ bounds the dual value below by the same mixture of the
two touching lines evaluated at the current budget. Subtraction gives
$$
e\le 2t(1-t)(b-a)(g_b-g_a)\le (b-a)(g_b-g_a)/2 .
$$
In particular a jump of the dual slope need not be followed exactly.

For $0<\eta\le1$, use a fine mesh of step $1/\lceil1/\eta\rceil$ on
each half. Starting at a retained node, go as far as possible with
$\Delta(r+g)\le\sqrt{\eta}$, taking the next mesh point if necessary.
The first case has product at most $\eta/4$; a single step has product
at most $2\eta$. Any two successive retained intervals together use
more than $\sqrt{\eta}$ of the at most three available units of $r+g$.
Thus at most $12/\sqrt{\eta}+2$ pieces suffice overall. Only the retained
pairs need be stored. For rational data the scan uses sorting, rational
arithmetic and squared comparisons; zero-prior types may be assigned
best actions at nodes.

Zero gains or vanishing slope sums follow by taking positive approximations
within the bounds on the **same finite mesh**. Pass to a subsequence with
identical retained indices and convergent node profiles. Feasibility,
ordering and original regret inequalities are closed (the feasible
interval has continuous endpoints). No limiting normalized threshold
is required.

## Alternating masses: even mean error forces many intervals

Fix even $N\ge2$, both gains one, and $r_j=1/2+j/(2N)$ for $0\le j\le N$.
For each line below take $b_2=\ell'/2$, $b_1=(1-\ell')/2$,
$a_1=1/2+\ell(0)/4$, $a_2=1/2-\ell(0)/4$. Slopes lie in $[1/8,3/8]$
and $|\ell(0)|\le1/4$, so all realized utilities are positive and below one.

* Two anchors $\ell_\pm=r/2\pm1/(16N)$ have masses $1/4\mp1/(4N)$.
* For $h=1,\ldots,N$ use mass $1/(2N)$ on
  $\ell_h=r/2+(-1)^{h+1}(r-(r_{h-1}+r_h)/2)/4$.

On each window $|r-r_j|\le1/(8N)$ the mass above $r/2$ is
$1/2+(-1)^{j+1}/(4N)$: initially half the light lines are above,
then one crosses at a time. Every utility gap there at $u=r/2$
has magnitude at least $1/(64N)$.

Set $\delta=1/(1024N^2)$. If the majority favors 1 and $u\le r/2$,
then $U-u\ge\min(r,2-r)/2\ge1/6$. Defender regret at most $\delta$
forces $A\le1/2+3\delta$ by moving to $U$ when profitable. At least
$1/(4N)-3\delta$ of the majority therefore plays 2, at attack cost
at least $(1/(4N)-3\delta)/(64N)>\delta$. Interchanging targets proves
the reverse case. Thus wherever $e\le\delta$ in those windows,
$u-r/2$ has the strictly alternating prescribed sign.

Pointwise this already costs $\lceil(N+1)/2\rceil$ pieces by the centers.
For the mean, group consecutive windows into disjoint triples, dropping
the remainder. A triple with a good point in every window requires a
break in its closed span, since an affine function cannot have signs
$+,-,+$ or $-,+,-$. Distinct triples have disjoint spans. With $K$ pieces
at least $\lfloor(N+1)/3\rfloor-(K-1)$ triples therefore lose a whole
window. For $N\ge12$ and $K\le N/8$ this is at least $N/8$ windows,
each of length $1/(4N)$. The normalized mean is at least $\delta/64$.
Taking the largest even $N$ with $\delta/64>\eta$ for sufficiently small
$\eta$ proves the asserted order for the mean, hence for every normalized
$L^p$. The upper bound is pointwise.

This separates strategic games from the fixed-response setting of PR #12
at two targets. It does not settle three or more targets or establish
literature priority. The arguments are analytic, not Lean formalizations.
Run `node check.js` for integer regressions: 19,680 window samples
and 32,640 midpoint saddle-gap checks, not a proof by enumeration.

