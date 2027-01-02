# Sharp dimension-free regret tables and a two-parameter benchmark

Use the [ordered-table model](https://github.com/ayame-aqua/bayesian-security-games/blob/a0c0ad1b2efc420ea0041359fd35c5c6ac9683d3/research/ordered-regret-tables/tables.tex).
Budgets are real in $[0,m]$, slopes and defender gains belong to
$[0,1]$, and error is the larger of defender regret and **ex ante**
attacker regret. Fix $0<\eta\le1$. Count affine intervals, not entries
or bits. In lower bounds the defender may jump and attacks may be
arbitrary functions of budget. Upper bounds give continuous joint
tables with nondecreasing coverage and exact budget use.

**Main consequences.**

1. Uniformly over all dimensions, the worst minimum length is
   $\Theta(1/\eta)$. Thus no smaller exponent is possible in a bound
   independent of m. The upper bound is the backward partition in
   the linked note. The lower bound below uses only dominant attacks
   and payoffs in $[0,1]$. It may require exponentially many sites in
   $1/\eta$; it is not a matching bound for each fixed m.
2. On the subclass admitting an attack profile that is a best response
   at **every** coverage, the sharp worst-case order at fixed m is
$$
 \Theta\left(\min\left\{m,\frac1\eta,
 \sqrt{\frac{\log(2+m\sqrt\eta)}{\eta}}\right\}\right).
$$
   For general games this expression is a lower bound. The matching
   upper bound at fixed m for strategic attacks is left open.
3. A simple linear-score family has optimal order
   $\Theta(\min\{m,1/\sqrt\eta\})$ even for normalized mean error and
   all normalized $L^p$ errors. We do not extend the multiscale
   uniform lower bound to the mean criterion.

## 1. Reduction that allows the witness to change

Use m types. Type i has intercept one at i and $1/4$ elsewhere,
with slope $1/4$ everywhere. Its own target dominates by at least
$1/2$. For prior p and gains w let $g_i=p_i w_i$ denote the scores
against the own-target profile. At pointwise error e, the total
off-label probability is at most $2e$. Therefore the load change
has one-norm at most $4e$. Every feasible deviation changes each
coverage coordinate by at most one, so replacing the actual witness
by the own-target profile increases defender regret by at most $4e$.
In particular
$$
 0\le V(r)-g\cdot c(r)\le 5e(r),
 \quad V(r)=\max_{0\le z\le1,\ \sum z_i=r} g\cdot z .
$$
This does not assume the reported attack is optimal. Conversely the
fixed own-target attack incurs zero attacker regret. In descending
score order V fills one site per unit of budget. On any affine piece
the attained scalar value is affine and lies below V, hence below
the chord joining V at the piece endpoints. Use one-sided limits
at jumps. Interpolating greedy endpoint coverages attains the chord.

## 2. A quadratic benchmark, including mean error

Take uniform priors and $w_i=(m-i+1)/m$, $1\le i\le m$.
At integers V agrees with
$Q(r)=((2m+1)r-r^2)/(2m^2)$; in between it interpolates linearly.
Thus $0\le Q-V\le1/(8m^2)$. A piece of length h loses at least
$h^3/(12m^2)-h/(8m^2)$ in integrated scalar value: integrate Q
minus its chord and subtract the interpolation error. For P pieces
Jensen gives
$$
 5\,\mathrm{mean}(e)\ \ge\ 1/(12P^2)-1/(8m^2).
$$
For the converse use integer blocks of length at most h. Their
maximum chord loss is at most $\lfloor h^2/4\rfloor/(2m^2)$,
by evaluating the quadratic gap at integer knots. Choose the largest
$1\le h\le m$ meeting this tolerance. This proves claim 3 by
sandwiching normalized norms between mean and supremum.

## 3. Geometric blocks for uniform error

Write $x=m\sqrt\eta$. For $x<2$ the previous family suffices.
For $\eta>1/4096$ the constant one is already a lower bound up to
an absolute factor. Otherwise put
$$
 K=\min\{\lfloor\log_2 x\rfloor,\lfloor 1/(4096\eta)\rfloor\},
 \qquad L=\lfloor m/(2^K-1)\rfloor.
$$
Use K consecutive blocks of sizes $s=L,2L,\ldots,2^{K-1}L$.
Within a block give site $j=0,\ldots,s-1$ raw prior
$(2s-j)/s^2$. Each remaining site has raw prior $1/(2m)$.
These weights are nonincreasing, their sum Z is at most $3K$,
and $L\ge1/(2\sqrt\eta)$. Normalize by Z and take all gains one.

Inside a block the integer values of V have constant second
difference $-1/(Zs^2)$. If a piece contains two integer budgets
distance h apart in the block, the nearest integer to their midpoint
has chord gap $\lfloor h^2/4\rfloor/(2Zs^2)$. Hence
$h^2\le 120K\eta s^2+1$. Count the s integer budgets from the
block start up to but excluding its end. Each piece covers at most
$2+\sqrt{120K\eta}\,s$ of them. Consequently each block needs at
least $1/(15\sqrt{K\eta})$ piece incidences. Across all blocks a
piece boundary can add only one run in this ordered list of samples:
the total incidences are at most $P+K-1$. Since $K\eta\le1/4096$,
$$
 P\ge \frac1{15}\sqrt{K/\eta}-K+1
 \ge \frac1{20}\sqrt{K/\eta}.
$$
Together with the small-x case this yields the stated two-parameter
lower bound. For instance, take $m=\lceil1/\sqrt\eta\rceil\,2^{
\lfloor1/(4096\eta)\rfloor}$ for small tolerance. This proves
the dimension-free obstruction. All lower bounds concern the vector
through a fixed linear functional, **not** a single designated site.

## 4. Matching upper bound for fixed best responses

Fix such a response and sort its nonnegative scores g. Their sum
is at most one. Integer chords give m pieces; cutting whenever
V rises by $\eta$ gives $O(1/\eta)$ since total rise is at most
one and the chord never decreases. Both use a single fixed attack.

For the logarithmic bound take $a=\lceil1/\sqrt\eta\rceil$.
If $m\le a$ use the integer construction. Otherwise take the first
a units individually and group the rest into budget intervals
$[l,\min(2l,m)]$ for $l=a,2a,4a,\ldots<m$. There are
$J=O(\log(2+m\sqrt\eta))$ groups. For a group of length s and
slope range R, set $n=\max(1,\lceil\sqrt{sR/\eta}\rceil)$.
Split at n equal length subdivisions and also wherever the ordered
slopes move to a different one of n equal width bands (omit the
latter if R is zero; assign boundary ties consistently). There are
at most $2n$ pieces. Each has span at most $s/n$ and internal
slope range at most $R/n$, so its chord error is at most
$sR/n^2\le\eta$ by integrating deviation from the average slope.

Finally $sR\le l g_{l+1}$, bounded by twice the mass of the preceding
sites $\lfloor l/2\rfloor+1,\ldots,l$. These preceding sets are
disjoint. Thus $\sum sR\le2$ and Cauchy–Schwarz bounds the number
of pieces by $a+O(J+\sqrt{J/\eta})$. If $J>1/\eta$ use the
total-rise construction instead. This proves claim 2.

## Status

This is a direct analytic argument, not a literature-priority claim
or Lean formalization. Run `node check.js` for exact checks of
12,879 quadratic blocks, 45,760 integer midpoints and 339 geometric
parameter choices. The checks supplement, not replace, the proofs.
