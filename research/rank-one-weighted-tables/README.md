# Rank-one slopes without alignment: a weighted budget and a separation

Use the [ordered-table model](https://github.com/ayame-aqua/bayesian-security-games/blob/a0c0ad1b2efc420ea0041359fd35c5c6ac9683d3/research/ordered-regret-tables/tables.tex).
Let $m\ge2$, $0<\eta\le1$, and let the type count be arbitrary but finite.
The defender chooses coverage in the unit box summing to $r\in[0,m]$,
and scores $w_t A_t$, where $A_t=\sum_i p_i x_{it}$ is the prior-weighted
attack load. Attack payoffs are $a_{it}-\beta_i\gamma_t c_t$.
All $w_t,\beta_i,\gamma_t$ belong to $[0,1]$, with **no alignment**
between gains and slopes. This includes every nonnegative rank-at-most-one
slope matrix bounded by one, by normalizing the largest column factor.
Use the maximum of defender and ex ante attacker regrets, uniformly in $r$.

**Theorem.** Write $T$ for the worst-case minimum number of common affine
intervals in a continuous joint table with coordinatewise nondecreasing
coverage, exact budgets and regret at most $\eta$. Write
$L=\log_2(2m/\eta)$, $Q=\min(m,L,1/\eta)$. Then
$$
\Omega(\sqrt{Q/\eta})\ \le T\ \le
O\left(\min\{1/\eta,\ m/\sqrt\eta,\ m+\sqrt{L/\eta}\}\right).
$$
In particular, for $\eta\le2^{-16m}$ the answer is
$\Theta(\sqrt{m/\eta})$, with absolute constants. More generally the
bounds match when $m\le\sqrt{L/\eta}$ or $L\ge1/\eta$.
We do not claim a sharp joint law in the remaining regime.

The small-tolerance result separates this class from the aligned
$w_t=G\gamma_t$ case, whose uniform upper bound is
$O(\sqrt{\log(2m)/\eta})$ in that regime by
[the aligned theorem](https://github.com/ayame-aqua/bayesian-security-games/blob/af8686ae911b66b031e6b6fe1fc56f9dc188f558/research/aligned-joint-tables/README.md).
In fact the separating family has **constant attack slopes**. Its lower
bound uses continuity of coverage and counts joint intervals, not a
defender-only output. No conclusion for general higher-rank slopes follows.

## 1. Upper bounds

The dimension-free alternative is the backward construction of the
ordered-table note linked above. For the other two bounds put
$\epsilon=\eta/4$. Raise all gains below $\epsilon$ to $\epsilon$;
this changes the payoff of any defender deviation relative to current
play by at most $\epsilon\sum_t A_t=\epsilon$. First assume positive
type and column factors. Below $w$ denotes the modified gains.

Take the ordered exact nodes of the ordered-table lemma on a **fixed**
ordinary budget grid of step at most $\epsilon$, including both endpoints.
Set
$$
D_t=\gamma_t/w_t,\quad R(c)=\sum D_t c_t,\qquad
P(c,x)=\sum_{it}p_i x_{it}(a_{it}/\beta_i-\gamma_t c_t).
$$
An original equilibrium is a saddle pair at the auxiliary budget $R(c)$:
the minimizing knapsack ranks by $\gamma_t A_t/D_t=w_t A_t$, precisely
the original scores, and type best replies do not change. The two feasible
sets need not coincide. For fixed $x$, the weighted minimum $d_x(R)$
is convex, piecewise affine with slopes in $[-1,0]$ and total drop
$\sum\gamma_t A_t\le1$. The same drop and slope bounds hold for the
convex value function $V(R)=\max_x d_x(R)$ (the pointwise maximum).
At each node the defender threshold $\lambda$ gives supporting slope
$-\lambda$ to $d_x$ and hence to $V$; choose thresholds in $[0,1]$.
Thus $\lambda$ is nonincreasing along the strictly increasing node values
of $R$.

Interpolate both strategies with fraction $u$ between ordered nodes $a,b$.
The weighted budget interpolates too. The primal maximum is convex in
coverage, so is bounded by the value chord. The dual minimum is concave
in the attack at fixed weighted budget, hence at least the mixture of
the two supporting lines evaluated there. Subtracting bounds the original
attack regret (each normalized type regret is multiplied by $\beta_i$) by
$$
u(1-u)(R_b-R_a)(\lambda_a-\lambda_b).
$$
If both nodes have the same empty, interior and full sets, the interpolated
scores satisfy all threshold conditions at the interpolated threshold:
**ordinary defender regret is zero**. For a single ordinary grid step
even with differing sets use the elementary ordered-node bound instead:
holding either endpoint attack costs each player at most the distance
to that endpoint, by monotone coverage, unit slopes and the unit Lipschitz
bound for the defender's best value in budget. Convexity in attack gives
at most half the step length.

Split nodes into consecutive runs of identical status, joining runs by
single grid steps. There are at most $2m+1$ runs by monotonicity.
For a run with weighted length $S$ and threshold drop $B$, use
$O(1+\sqrt{SB/\epsilon})$ pieces: if either factor vanishes one chord
suffices. Otherwise greedily take the farthest node with increment of
$R/S-\lambda/B$ at most $\sqrt{\epsilon/(SB)}$, or one step if necessary.
The product estimate follows by AM-GM, and every two successive chords
consume more than the increment limit out of a total of two.
Only interior sites move, and for each such site $B\le w_t$, so
$SB\le\sum_t\gamma_t\Delta c_t$. Summing gives at most $m$;
Cauchy-Schwarz yields the $O(m/\sqrt\eta)$ alternative.

For the sharper bound **partition by weighted scale first**, then insert
status cuts. Group consecutive nodes by $[0,1)$ and $[a,2a)$ for dyadic
$a\ge1$. There are $O(L)$ nonempty groups since $R\le m/\epsilon$.
Within each group use the same greedy rule, initially ignoring status.
The first group has $SB\le1$; every other group satisfies
$$
SB\le a\lambda_{\rm first}\le 2\int_{a/2}^a -V'(s)\,ds.
$$
The preceding half-blocks are disjoint up to endpoints, so the sum is
at most three. This costs $O(L+\sqrt{L/\eta})$ including single-step
joins. Now retain both endpoints of every grid edge changing status.
This adds at most $4m$ knots and only decreases the two nonnegative
factors of each split chord. Together with the dimension-free alternative
when $L>1/\eta$ this proves the bound.

For zero factors take positive approximations bounded by one, on the same
ordinary grid with the same floored gains. Pass to a subsequence with
identical retained indices and convergent endpoint strategies. All original
regret inequalities persist by continuity; add back at most $\epsilon$
for the gain floor. No divided payoff or weighted budget needs to converge.

## 2. A single population crossing successive sites

We prove the lower bound of order
$\sqrt{\min(m,\log_2(1/\eta))/\eta}$ for $\eta\le2^{-64}$.
The complementary $\sqrt{\min(\log_2 m,1/\eta)/\eta}$ bound is the
uniform case of the aligned theorem cited above, a subclass here.
Their maximum gives the stated lower bound up to constants; for larger
tolerances the trivial one-piece bound suffices with an absolute constant.

Set $K=\min(m-1,\lfloor\log_2(1/\eta)/16\rfloor)$ and $h=1/(16K)$.
Use sites $1,\ldots,K+1$ and pad with any remaining sites. Give site
$j$ gain $16^{1-j}$, also using the last gain for padding.
All gains are at least $\eta^{1/4}$. Payoffs are
$(1+a_{it}-c_t)/2$, so slopes are all $1/2$ and payoffs lie in $[0,1]$.
For a type with step $d$ put $a_{it}=(K+1-t)d$ on the numbered sites
and zero on padding.

* A sentinel of mass $1/2$ has $d=4h$.
* The other half is uniform over the $M=\lceil8/\sqrt\eta\rceil$
  midpoints of an equal partition of $[h,2h]$. Call these types mobile.

Fix any feasible profile with both regrets at most $\eta$ and
$c_j\in[5h/4,7h/4]$ for $j\le K$. Work in unscaled payoffs $a-c$,
so the total attack loss is at most $2\eta$.

**Shielding.** No earlier site can be within $h$ of or above site $j$
for any mobile type. Otherwise the sentinel prefers that earlier site
to $j$ by at least $h$ (the step increases by at least $2h$ per rank),
and prefers $j$ to every later site by at least $4h-7h/4$.
Thus earlier sites receive sentinel mass at least $1/2-2\eta/h$.
On the other hand each earlier site $i$ satisfies
$w_i A_i\le w_j A_j+\eta/h$ by transferring $h$ of coverage from $j$
to $i$ if $1-c_i\ge h$. If $1-c_i<h$, every type prefers $j$ to $i$ by at least $1/2$ in unscaled units:
specifically $j$ gives at least $-7h/4$ while $i$ gives at most
$1/4-1+h$. All such nearly full sites together receive at most $4\eta$.
Hence total earlier mass is at most
$$
4\eta+(1+\eta/(h w_j))\sum_{k\ge1}16^{-k}<1/4,
$$
a contradiction. In fact the same contradiction applies whenever the
sentinel prefers any earlier site by at least $h$.

**Controlling later coverage.** The sentinel may still tie an earlier
site. But it loses at least $2h$ on every later site relative to $j$.
The preceding mass bound therefore gives $A_j\ge1/2-1/4-\eta/h\ge1/8$.
Every later score is at most $w_j/16$, so moving later coverage to $j$
gains at least $w_j/16$ per unit until $j$ fills. Consequently
$$
\sum_{i>j} c_i\le 16\eta/w_j\le16\eta^{3/4}=:\rho
$$
including padding, since $1-c_j>\rho$. The numerical estimates here
follow from $1/h\le\log_2(1/\eta)$ and $\eta\le2^{-64}$.

**Affine obstruction.** Within this window take a joint affine segment
whose $c_j$ spans length $\ell>0$. Parametrize by $c_j$ in ascending
order. Suppose $\ell\ge128\sqrt{\eta h}$. Then $\rho<\ell/8$ and
$\ell\ge8h/M$. The central quarter of the span contains mobile mass at
least $\ell/(16h)$ by midpoint counting. At fractions $1/8$ and $7/8$
of the span, these types respectively favor $j$ over all alternatives,
and site $j+1$ over $j$, by at least $\ell/8$ in unscaled units:
use shielding on the left and $c_{j+1}\le\rho$ on the right.
Their two wrong probabilities (not playing $j$, then playing $j$)
sum to at least $1/4$, since an affine probability in $[0,1]$ changes
by at most $3/4$ between those fractions. The sum of unscaled attack
losses at the two budgets is therefore at least $\ell^2/(512h)>4\eta$,
impossible.

Continuous monotone coverage traverses every window from bottom to top.
The windows are disjoint in budget by the later-coverage bound
$\rho<5h/4$. Restricting the table to them costs at most $2K$ additional
cuts. Their combined spans require at least
$K h/(256\sqrt{\eta h})$ restricted pieces; subtracting $2K$ leaves
$\Omega(\sqrt{K/\eta})$ since $\sqrt{h/\eta}\ge 2^{32}/8$.
This reuses the same mobile population at every stage instead of splitting
its prior mass among stages.

The proof is analytic, not a Lean formalization or a literature priority
claim. Run **node check.js** for finite integer checks of the shielding
comparison, midpoint count, affine probabilities and small-tolerance scales.

