# A multiscale precision law for tracking Bayesian security equilibria

Research note. The reference instance and exact checkpoint lemmas are those of
[the manuscript at db74483](https://github.com/ayame-aqua/bayesian-security-games/blob/db744832ee2d24b4305608b8b1532dc03236d4b3/main.tex#L340-L437).
This note does not alter the manuscript. Its deductions are analytic, not
new Lean theorems. The accompanying finite checks are regression tests,
not the proof for general dimensions.

## 1. Statement and scope

Use the manuscript's unscaled payoffs. Put
$d\ge2,\ F=2^d,\ m=2d+2,\ D=4F,\ W=5F-3,\ \varepsilon=(32mFD^2)^{-1},\ \sigma=\varepsilon/W$.
Here W is the sum of the raw type masses:
$1+4(F-1)+F$. We write $r_j$ for the increasing checkpoint budgets,
$0\le j\le F$, and $I=[r_0,r_F]$.
The defender chooses coverage $c\in[0,1]^m$ of sum r and each type
chooses a probability row $x_\theta$. Let A denote the prior-weighted
target loads, q the normalized reference loads, and $g_v=A_v/q_v$.
Define the two regrets by
$$
 R_D=\max_{c'\text{ feasible at }r}g\cdot(c'-c),\qquad
 R_A=\sum_\theta p_\theta(\max_v U_{\theta v}(c)-x_\theta\cdot U_\theta(c)).
$$
Thus attacker regret is ex ante, not the maximum interim regret. A tracker
must be feasible and satisfy **both** regrets at most $\eta$ at each
budget. No proximity to a preselected equilibrium is assumed.

Let $P(\eta)$ be the minimum number of intervals partitioning I on
which the entire output is affine in r, allowing jumps at interval
boundaries. We count pieces of a representation, not evaluations of a
black box. Then, with absolute constants,
$$
 \boxed{P(\eta)=\Theta\left(1+\frac{F}{\sqrt{1+\eta/\sigma}}\right)}
 \quad(\eta\ge0).
$$
For positive error this holds even if continuity is required. For zero
error the upper bound allows jumps. The lower bound already holds if
accuracy is tested only at the checkpoints. Section 5a extends both bounds to
the entire sweep from 0 to $m-1$.

In particular, $O(\sigma)$ regret still requires exponentially many
affine pieces in d, whereas $\eta\ge \sigma F^2/2$ needs only one on I.
Both scales are small: $\sigma=\Theta(1/(mF^4))$.
This is **not** a constant-error computational hardness result. It is a
quantitative tradeoff between uniform payoff accuracy and the description
of a budget-indexed family of equilibria. A common positive payoff scaling
scales both error levels accordingly.

## 2. A regret transfer estimate

Fix a dyadic $h=2^i\le F$, including h=1. Suppose that
$\eta\le\sigma h^2/256$. Fix any checkpoint j, and abbreviate its exact
profile by $(c^*,x^*)$. Let $(c,x)$ be any feasible profile at the
same budget satisfying the two regret bounds. Set
$$
 S=\sum_\theta p_\theta(x_\theta^*-x_\theta)\cdot U_\theta(c^*),
 \qquad B=S/\sigma.
$$
We prove $B<h^2/10$ and $\|A-q\|_1\le8\eta$.

For every target u and every type, comparison with the least-covered site
shows that the loss from playing u is at least
$c_u-\min c-6\varepsilon D$, by the intercept range $17F\varepsilon$
and the single extra slope $\varepsilon D$. Choose v of maximum defender
score. Since $\sum q_v g_v=1$, we have $A_v\ge q_v\ge1/W$.
Thus $c_v\le\min c+6\varepsilon D+W\eta<7/8$ since
$r_j/m\in[1/4,13/16]$ and $6\varepsilon D+2W\eta<1/32$.
At a most-covered site u, $c_u\ge1/4$. If u differs from v, transferring
1/8 from u to v is feasible, so $g_u\ge g_v-8\eta\ge1/2$; the same
bound is immediate if they coincide. Hence $A_u\ge1/(2W)$ and
$$
 \max c-\min c\le6\varepsilon D+2W\eta<1/32.
$$
All sites are now in $[1/8,7/8]$. Transferring 1/8 from a minimum
score to a maximum score gives score range at most $8\eta$. The
q-weighted mean is one, yielding the stated load bound. Applying the same
diameter argument with zero regret to the exact profile gives
$\|c-c^*\|_\infty\le12\varepsilon D+2W\eta$.

Expand the reference utilities at c. The current-utility term is at most
$R_A$, the unit-slope term is $(q-A)\cdot(c-c^*)$, and the bypass
term is bounded by $(F/W)\varepsilon D\|c-c^*\|_\infty$. Therefore
$$
 0\le B\le9\eta/\sigma+FD(12\varepsilon D+2W\eta)<h^2/10.
$$
Indeed $12F\varepsilon D^2=3/(8m)\le1/16$ and
$2FDW\eta\le h^2/(4096mD)$.
The lower bound follows by optimality of each reference attack row.

## 3. A scale-dependent observable

For every ordinary edge $e=(u,v)$, set $f_e=\mathrm{cap}(e)x_{e,v}$.
This is a box flow, not necessarily conserved. Fold off-endpoint attacks
onto the tail, also for the bypass. At the reference coverage every
off-endpoint action loses at least $13F\varepsilon$: compare with
the tail and use the reference coverage diameter at most
$2F\varepsilon$ from the potential formula. The total off-endpoint
mass in raw units is at most $B/(13F)$. The folded target loads thus
differ from the reference raw loads in one-norm by at most
$$
 H=8W\eta+2B/(13F).
$$

Restrict f to the nested network of capacity h at stage i. Its internal
vertices have no outside incident edges (including the bypass), so
the sum of absolute internal divergences is at most H: the raw load
at each such vertex equals its reference load minus its out-minus-in
divergence. Let $Y_h$ be the outflow from this inner source along
inner edges only. This is a fixed linear observable of x, involving
one edge for h=1 and two otherwise.

At indices $j=\ell h$ the reference inner flow value is
$z=0$ for even $\ell$ and $z=h$ for odd $\ell$.
Indeed each descent from capacity 2a to a folds the parent value t
to $\min(t,2a-t)$, preserving parity in units of h until reaching h.
Reference potentials on the inner network are its own value-z potentials
plus a common shift.

For integer $y\in[0,h]$ write $\pi_y$ for its inner potentials,
and $b_e$ for the edge capacity, $a_e$ for its cost. Set
$$
 K_y(f)=\sum_{e=(u,v)}
 \left[\rho_e f_e-\min(0,b_e\rho_e)\right],\qquad
 \rho_e=a_e+\pi_y(u)-\pi_y(v).
$$
Each term is nonnegative. At z the sum is at most B: these are exactly
the folded endpoint losses in units of $\varepsilon$ and raw mass;
folding onto the tail cannot increase loss. The reference flow of value
y costs $y^2$ by induction: at a stage of capacity 2a the upper
branch costs $(2a-y)^2+4a(y-a)=y^2$, and the lower branch simply
inherits the cost. Complementary slackness and terminal potential
difference 2y give $\sum_e\min(0,b_e\rho_e)=-y^2$.
Consequently
$$
 K_z(f)\ge K_z(f)-K_y(f)\ge
 z^2-y^2+2(y-z)Y_h-2hH.
$$
For the last estimate expand the potential difference against divergences:
after eliminating the sink divergence each internal coefficient is the
difference of two numbers in $[-2h,0]$; the source coefficient is
$2(y-z)$.

For $h\ge2$ take $y=h/2$. If $Y_h$ is on the wrong side of h/2,
including equality, the last expression is at least $h^2/4-2hH$.
But
$$
 B+2hH\le(1+4/13)B+16hW\eta<h^2/4
$$
using $h\le F$ and the parameter choices. For h=1 the sole base edge
has cost 1 and reduced cost $1-2z$, so $|Y_1-z|\le B<1/10$.
We have proved that **every** admissible approximate profile has
$Y_h<h/2$ at even checkpoints in units of h and $Y_h>h/2$ at odd ones.
No selection or integrality assumption on the approximate attacks was used.

## 4. Matching upper bounds

Between consecutive integers interpolate the checkpoint coverages linearly
in a real index $t\in[0,F]$, writing the result as $c(t)$, with
budget $r(t)=\sum_v c_v(t)$. Equivalently interpolate the potentials
and use the original affine formula for $\tau$. In fact the budget grid is exactly
uniform. For the terminal pair of each nested stage $0\le i\le d$ put
$z_i(t)=\operatorname{dist}(t,2^{i+1}\mathbb Z)$. Then
$$
 \pi_{S_i}(t)=t-z_i(t),\qquad \pi_{T_i}(t)=t+z_i(t).
$$
Indeed $z_d=t$, and a descent from capacity $2a$ folds the current
index z to $z'=\min(z,2a-z)$, precisely the distance to the next
finer lattice (spacing $2a$ instead of $4a$). The common potential
offset increases by $\max(0,2z-2a)=z-z'$. Starting at offset zero
this telescopes to $t-z_i$, with terminal difference $2z_i$.
The formulas interpolate correctly since all folds have integer knots.
Summing over pairs and substituting the formula for $\tau$ gives
$$
 \sum_v\pi_v(t)=mt,\qquad
 r(t)=m/4+m(2/D+\varepsilon)t,\qquad
 c_{S_i,T_i}(t)=r(t)/m\ \pm\ \varepsilon z_i(t)
$$
(plus at the source). Every coverage coordinate is strictly increasing:
its slope is either $2/D$ or $2/D+2\varepsilon$. In particular
$2m/D\le r'(t)\le4m/D$, and normalized budget and index averages
on I and $[0,F]$ agree exactly, including all normalized $L^p$ norms.

For $t\in[j,j+1]$ take the attacks at the nearest integer n, ties
either way. This gives an exact equilibrium. To see this, each stage
on a unit interval stays within one of its two branches, including its
endpoints by continuity of the potential recursion. In the lower branch
the zero-cost links are tied and the costly links have nonnegative
reduced cost and zero flow. In the upper branch the zero-cost links
are saturated with nonpositive reduced cost and the costly links tied.
Recursing with the folded parameter preserves nearest-integer rounding
(with a compatible tie choice). On the base edge its reduced cost is
one minus twice the folded parameter, so the rounded assignment is
optimal. Off-endpoint actions remain inferior by affine interpolation
and the bypass stays indifferent. All loads remain q. This gives at
most $2F$ affine pieces, with a possible attack jump at each half-integer.
For every positive tolerance these jumps may instead be smoothed on
arbitrarily short intervals around the half-integers: interpolate the
two attack profiles there, keeping the same coverage. At the switch both
profiles are optimal, all loads remain q, and continuity of the two
fixed-profile regrets gives the required tolerance by convexity in the
attack strategy. This uses at most $3F$ pieces. The change of parameter
from t to r is affine on each unit interval.

For larger tolerances, join exact profiles at j and $j+h$ by a chord
in both strategies. Defender regret stays zero because the loads stay
q. The prior-weighted best-response value is convex in c, so at chord
fraction u the attacker regret is at most
$$
 u(1-u)\sum_\theta p_\theta
 (x^{j+h}_\theta-x^j_\theta)\cdot
 (U_\theta(c^{j+h})-U_\theta(c^j)).
$$
The unit-slope part vanishes by equality of loads. The bypass sink
probability changes by $-h/F$, and sink coverage by exactly $2h/D$.
Thus the upper bound is $2\sigma h^2u(1-u)\le\sigma h^2/2$.
Take the largest dyadic h up to F with $\sigma h^2/2\le\eta$,
using the previous construction if none exists. The $F/h$ chords
give the claimed upper bound.

## 5. Counting pieces and a stronger average-regret theorem

The signs in Section 3 alternate at $F/h+1$ ordered checkpoints.
A single affine piece can contain at most two. More generally, if the
observable on a piece is a rational function with numerator and
denominator degrees at most k and no poles, it contains at most k+1
checkpoints, by counting zeros after subtracting h/2. An identically
zero difference contains none. For coordinatewise rational functions
of degree k with different denominators use 2k instead, since the
observable contains at most two coordinates. Choosing the smallest
dyadic $h\ge\max(1,16\sqrt{\eta/\sigma})$ proves the lower bound;
if it exceeds F the trivial one-piece bound suffices.

**Average instead of uniform accuracy.** The same asymptotic piece
law holds if one requires only
$$
 |I|^{-1}\int_I\max(R_A(r),R_D(r))\,dr\le\eta.
$$
This assertion uses feasibility everywhere but allows arbitrarily bad
regret on a small subset. The upper bound is immediate. For the lower
bound take dyadic $4\le h\le F$ and the disjoint windows
$|t-\ell h|\le h/8$, clipped to $[0,F]$. There are $F/h+1$
windows, each of budget length at least $(2m/D)h/8$.

We first show that at any point in such a window with both regrets
at most $\sigma h^2/256$, the strict sign required by Section 3
persists. Use as reference the exact profile at real t from Section 4.
Section 2 is unchanged, as are the off-endpoint and divergence estimates.
The inner potential now has real folded parameter z in $[0,h/8]$
or $[7h/8,h]$, respectively, by the folding recursion. Its shift
is immaterial. The sum of the minimum reduced-cost terms is now
$n^2-2zn=-z^2+(n-z)^2$ for n a nearest integer to z, by the same
complementary slackness argument. Therefore a wrong sign implies
$$
 B+2hH\ge (h/2-z)^2-1/4\ge 9h^2/64-1/4\ge h^2/8.
$$
This is impossible: $B/h^2\le9/256+1/(16h^2)+1/(4096mD)
<1/20$ for $h\ge4$, and
$B+2hH\le(1+4/13)B+16hW\eta<h^2/8$.

Choose the smallest dyadic $h\ge\max(4,128\sqrt{\eta/\sigma})$.
If $h>F$ use the trivial lower bound again. Otherwise a window
containing no good point costs at least
$(2m/D)(h/8)\sigma h^2/256$ in integrated regret.
Since $|I|\le(4m/D)F$, at most $F/(4h)$ windows can be bad.
Deleting b entries of an alternating sign list destroys at most 2b
sign changes. Choosing a good point in each surviving window thus
leaves at least $F/(2h)$ changes. With P affine pieces there are
at most P within-piece changes and P-1 boundary changes. This proves
the matching average-case lower bound. Here the average is over
budgets **on the same hard instance**, not over random games.
For any fixed rational degree the same proof changes only constants.

**Two consequences.** The same bounds hold for any normalized
$L^p$ norm of the maximum regret, $1\le p\le\infty$, by the
sandwich between the mean and the supremum. And every fixed positive
absolute error eventually permits one chord on this family. Thus a
lower bound at fixed absolute tolerance cannot be obtained merely by
refining the checkpoint argument on these unscaled payoffs.

**Payoff perturbations.** Keep the feasible sets and priors fixed.
If either player's payoff for every feasible profile changes by at most
$\xi$ (a uniform bound for each of the two players, with ex ante
aggregation), each regret changes by at most $2\xi$, by taking the
maximum over deviations. For any of the normalized norms above,
the perturbed minimum piece count at tolerance $\eta$ is at least
the original count at $\eta+2\xi$, and, when $\eta\ge2\xi$,
at most the original count at $\eta-2\xi$.
In particular the matching law survives $\xi\le\eta/4$.
This is a deterministic neighborhood guarantee, not a smoothed
complexity theorem.

**Random access versus explicit tracking.** For a rational query in I
compute $t=(r/m-1/4)/(2/D+\varepsilon)$ and take a nearest integer n.
Section 4 directly gives the coverage vector. For the attacks, stage i
has flow value $z_i(n)$. At capacity $2a$ and value z each zero-cost
link carries $\min(z,a)$ and each costly link carries $(z-a)_+$;
the base edge carries $z_0(n)$. Divide each flow by its capacity for
the head probability and put the remainder at the tail. The bypass
sink probability is $(F-n)/F$.

Thus one downward pass folding t and n suffices, with $O(d)$ exact
arithmetic operations and one rounding, for sparse output given the
family parameter d. The numbers have polynomial bit length in d and
the query size: folding preserves a common denominator and all indices
are bounded by F. A **single** specified coordinate needs only a
constant number of arithmetic and integer-quotient operations given
the dyadic scale, since each distance uses just a remainder and a
minimum. These are operation counts, not constant-time bit bounds;
writing a dense attack matrix takes quadratic space. Conversely even
the single source coverage of stage zero on this particular path has
exactly F affine pieces: the triangular wave $z_0$ reverses slope at
every interior integer and r is affine in t. Explicit representation
complexity is therefore distinct from the cost of an implicit query.

## 5a. The whole budget sweep, including both tails

Put $J=[0,m-1]$. For the same piece model, write $P_{J,p}$ for
the minimum count using the normalized $L^p$ norm of the larger
regret on J. For every $1\le p\le\infty$, including the pointwise
uniform version, we have
$$
 P_{J,p}(\eta)=\Theta\left(1+\frac{F}{\sqrt{1+\eta/\sigma}}\right).
$$
The constants are independent of p. The continuity convention of
Section 1 still applies.

**Exact extensions.** On either tail freeze the attacks at the adjacent
checkpoint $j=0$ or $F$ and set
$$
 c_v(r)=c_v^{(j)}+(r-r_j)/m.
$$
At zero index all potentials vanish, so $r_0=m/4$ and the left
extension is uniform coverage $r/m$. At F all checkpoint coverages
are in $[3/4,3/4+2F\varepsilon]$. Hence the right extension is
nonnegative and bounded above by
$r/m+2F\varepsilon\le 1-1/m+2F\varepsilon<1$.
In both cases the sum is r. Every ordinary type sees the same change
at each target. Relative to every other target, the bypass sink
gains $-\varepsilon D(r-r_j)/m$. This favors its chosen sink on
the left; on the right its chosen source remains optimal. Loads remain
q, so all defender scores equal one. Thus both tails are exact, each
with a single affine piece. The constructions of Section 4 retain
the endpoint profiles, even when smoothed, so the joins incur no
extra error or discontinuity. Single-budget evaluation now only
needs two additional endpoint comparisons and, outside I, a shift.

**Restriction.** Since $|I|\ge m/2$, restricting any tracker to I
does not increase its piece count and increases its normalized
error by at most $(|J|/|I|)^{1/p}\le 2$ (factor one for the
supremum). Apply Section 5 at tolerance $2\eta$ for the lower
bound. Conversely the uniform construction on I plus the two
tails gives the upper bound for every p. This argument uses the
specific constructed endpoints, not a gluing assumption about
arbitrary optimal trackers.

**One piece on J.** Even the two additional pieces are unnecessary
at coarse accuracy. Write $s=r/m$ and take uniform coverage s and
attacks $(1-s)x^{(0)}+s x^{(F)}$. Loads are again q. Each ordinary
type prefers its tail weakly; its loss on the head is exactly
$\varepsilon$ times the edge cost. The raw flow costs are zero
and $F^2$ at the two endpoints. The bypass sink probability is
$1-s$ and its advantage over the source is $\varepsilon F(1-4s)$.
Nonincident targets never beat the source. Consequently
$$
 \frac{R_A}{\sigma F^2}
 =s+s(1-4s)_++(1-s)(4s-1)_+
 =\begin{cases}
  2s-4s^2 & s\le 1/4,\\
  5/4-4(s-3/4)^2 & s\ge 1/4 .
 \end{cases}
$$
Thus $\eta\ge 5\sigma F^2/4$ suffices on J, without claiming
optimality of this constant. The lower bound above implies that
the one-piece threshold is of order $\sigma F^2$ as d grows.

## 6. Consequence for a published algorithm

Li, Conitzer and Korzhyk, [Catcher-Evader Games, IJCAI 2016, §6.2](https://ijcai.org/proceedings/2016/54)
([full version, Algorithms 1–4 and Lemma 4](https://arxiv.org/pdf/1602.01896)),
increase the catcher's resource from zero. Use unit site caps for the
catcher and final budget $m-1$. Give each evader resource and site
caps $p_\theta$, using $z_{\theta v}=p_\theta x_{\theta v}$,
evader marginal payoff $a_{\theta v}-b_{\theta v}c_v$, and catcher
marginal $w_v\sum_\theta z_{\theta v}$. These have the required strict
slope signs. Scaling each evader's simplex in this way preserves best
responses and identifies Nash equilibria with the Bayesian equilibria.

Only Algorithm 3 increases the budget. On each successful step the
evaders are fixed and coverage travels along a segment, increasing
only at open maximal-score sites. The catcher therefore remains optimal
for every intermediate budget. Every evader's inequality against any
fixed feasible alternative is affine along this segment and holds at
both endpoints by the equilibrium invariant, hence throughout. Each
such closed budget interval consequently has constant attack probabilities
at equilibria for all budgets it contains. The manuscript's exact
checkpoint theorem forces the base probability into alternating disjoint
bands. Thus no such interval can contain two checkpoints. These intervals
cover all $F+1$ checkpoints since $r_F<m-1$; Algorithms 2 and 4
cannot skip any budget. There are at least $2^d+1$ successful calls
irrespective of tie choices. This proof needs neither global continuity
of attack strategies nor integral support switching.

There are $O(d^2)$ explicit entries of $O(d)$ bits each.
In the ordinary dense rational encoding, $\Theta(d^2)$ nonincident
intercepts are $10-1/(2mD^2)$, already of reduced denominator
$2mD^2$. Hence $L=\Theta(d^3)$ bits in that encoding; the iteration
bound is exponential in sites and $2^{\Omega(L^{1/3})}$, not asserted
exponential in L. This addresses the stated algorithm, not the
complexity of computing a single equilibrium. In particular it is
compatible with the polynomial-time algorithms proposed in
[Kintali's November 2026 preprint](https://shivakintali.github.io/papers/SecurityGames.pdf).
No priority claim is made.

## 6a. Exact minimax cost of a fixed-attack move

Consider a relaxed move model. A positive budget move keeps x fixed
and traces a coordinatewise nondecreasing coverage segment. At a
shared endpoint attacks may be rebalanced at fixed coverage (convex
interpolation preserves both regret bounds). Count only positive
moves. These are not required to implement the subroutines of Section 6.

**Local theorem.** Prescribe the two coverages $c(a),c(b)$ from
Section 4, with $0\le a<b\le F$ real. Among all fixed x with loads
q, the least possible worst attacker regret along the straight segment
is exactly
$$
 \sigma\,G(a,b),\qquad
 G(a,b)=\max_{a\le t\le b}\{\ell_{ab}(t)-L(t)\},\qquad
 L(t)=\max_{0\le n\le F,\ n\in\mathbb Z}(2nt-n^2),
$$
where $\ell_{ab}$ is the secant of L. Here L denotes a scalar
function, not encoding length. The load condition is equivalent to
zero defender regret at either endpoint, since coverage is interior
and hence all defender scores must agree. The segment is strictly
increasing in every coordinate by Section 4. Its interior need
**not** coincide with the reference curve.

**Proof.** Write $R(t,x)=R_A(c(t),x)$ and $x^n$ for checkpoint
attacks. At the reference coverage the bypass is indifferent.
Summing ordinary reduced costs against flow n telescopes to
$n^2-2tn$ by conservation and the terminal potential difference.
Subtract the corresponding sum for a nearest integer to t, which
is optimal by Section 4. Thus
$$
 R(t,x^n)/\sigma=L(t)-2nt+n^2.
$$
For *every* x with loads q, $R(t,x)/\sigma-L(t)$ is affine in t:
subtract the formula for $x^0$. In the difference of expected
utilities the common unit slopes cancel target by target, and the
only remaining coverage term uses the bypass sink, whose coverage
is $(2t+F)/D$. This argument includes attacks on nonincident sites.
Consequently the secant of $R(\cdot,x)$ exceeds its value at t by
exactly $\sigma(\ell_{ab}(t)-L(t))$. Nonnegativity gives the lower
bound already at the two endpoints.

Let $2y$ be the slope of $\ell_{ab}$, so $0\le y\le F$. Mix the
attacks at the two integers bracketing y with mean y (use just one
if integral). Then $R(t,x)/\sigma$ is L minus a supporting line
of slope $2y$: for nonintegral y the two active lines meet at
$\lfloor y\rfloor+1/2$, and for integral y use the line of index y.
The support touches on $[a,b]$ because the secant slope belongs
to the subdifferential at a maximizer of the gap (if L is affine
on the interval use any interior point). Both endpoint regrets
therefore equal $\sigma G(a,b)$. Convexity in coverage for fixed x
bounds the regret everywhere on the actual chord by the same value.
This proves attainment.

**Sharp consequences.**

* For integer endpoints $j,j+h$, $y=j+h/2$ and
  $G=\lceil h^2/2\rceil/2$: the endpoint loss is the mean square
  distance to the chosen integer, namely $h^2/4$ plus $1/4$ for odd h.
  In particular the one-move threshold on I with prescribed endpoints
  and exact defender optimality is $\sigma F^2/4$.
* For arbitrary reference knots, the minimum count at tolerance
  $\eta$ with loads q is obtained by repeatedly taking the furthest
  b with $\sigma G(a,b)\le\eta$. Indeed a subinterval's secant is
  below the enclosing secant by convexity. Feasibility is thus
  hereditary, so greedy reaches at least as far after each move
  as any other partition. The furthest endpoint exists by continuity
  (set $G(a,a)=0$); each step reaches at least the next linearity
  breakpoint. Only half-integer breakpoints and endpoints need be
  tested to evaluate the gap.
* At zero tolerance the maximal linearity intervals of L give
  exactly $F+1$ moves on I. Extend the first and last segments to
  budgets 0 and $m-1$ respectively by joining the outer endpoint
  directly to the adjacent half-index knot, retaining $x^0$ or
  $x^F$. Both endpoint profiles are exact by Sections 4 and 5a;
  monotonicity and convexity give exactness throughout. Thus even
  **without** prescribing knots the optimum on J is $F+1$: the
  checkpoint argument of Section 6 applies to any exact fixed-attack
  moves. This is sharpness in the relaxed model, not an upper bound
  on the number of calls made by the published algorithm.
* At positive tolerance take the largest dyadic $2\le h\le F$
  with $\sigma h^2/4\le\eta$, or use the exact construction if none
  exists. The $F/h$ blocks plus at most two tails match Section 5's
  order of growth on I and J, even for normalized average or
  $L^p$ accuracy. Indeed any such move sequence gives a piecewise
  affine tracker by choosing one endpoint value at each join.
  The general lower bound therefore survives even if both players
  are allowed regret and the knots are unrestricted. The exact
  local formula and greedy rule above require the stated stronger
  hypotheses.

## 7. Reproduction

Run `python3 verify.py 8` with Python 3.10+ (standard library, assertions
enabled). The script constructs the recursive networks directly, verifies
checkpoint costs and loads, folded values and potentials, midpoint
indifference, chord regret bounds at three interior fractions per dyadic
chord, and the numerical inequalities used for the uniform bound.
It also checks the divergence comparison on a small box-flow grid.
The script also checks real-index interpolation and folded complementary slackness at four additional fractions per unit interval. These tests supplement, rather than replace, the preceding proofs.
