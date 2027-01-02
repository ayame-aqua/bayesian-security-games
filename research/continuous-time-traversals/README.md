# Exact continuation needs pauses; the cost of forbidding them

Research note for the [budget-continuation theorem and scope remark](https://github.com/ayame-aqua/bayesian-security-games/blob/db744832ee2d24b4305608b8b1532dc03236d4b3/main.tex#L424-L460).
No manuscript edits or new Lean claims. We distinguish continuity
**in time** from a continuous single-valued joint strategy **in budget**.
The checkpoint bounds themselves do not require continuity.

Use $d\ge2$, $F=2^d$, $m=2d+2$, $D=4F$, $W=5F-3$,
$\varepsilon=(32mFD^2)^{-1}$ and $\sigma=\varepsilon/W$.
On $I=r([0,F])$ the [reference path, §4](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
has
$$
 r(t)/m=1/4+(2/D+\varepsilon)t,\quad
 c^*_{S_i,T_i}(t)=r(t)/m\pm\varepsilon\operatorname{dist}(t,2^{i+1}\mathbb Z).
$$
The real index t is not traversal time. The flow-n attack is denoted
by $x^n$. Use the [exact switch theorem and comparison, §§1–2](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md).

## 1. Suggested replacement for the continuation consequence

A traversal is a continuous profile in a separate time variable on
a compact interval, at equilibrium throughout, with continuous monotone
budget (weakly increasing forward, weakly decreasing backward).
At every strictly crossed budget $r(s)$ with $s=j+1/2$,
$0\le j<F$, a nondegenerate time interval at that budget is necessary.
Coverage throughout that interval is $c^*(s)$; the attack visits the
entire segment between $x^j$ and $x^{j+1}$. In particular the base
head probability traverses the full unit interval. This is a switch
of endpoint probabilities, not a count of simplex pivots.

Indeed the inverse image of that budget is a closed interval.
Its entering and departing attacks are forced to distinct endpoints
by uniqueness on the neighboring open chambers and continuity.
Hence the interval has positive length and the switch fiber forces
the claim, allowing backtracking within that segment. No continuous
exact joint profile indexed by budget alone crosses even one switch.
This does not preclude continuous coverage alone.

From zero to $m-1$ the minimum is exactly F such pauses, with
$F+1$ moving intervals attainable: join successive switch coverages
by chords with the common attack, and use the zero and final
endpoints as in the switch theorem. Insert a linear attack
interpolation at each switch. This is a relaxed traversal, not a
prescription for the shortest-path algorithm.
The integer midpoint $m/2$ has index $FE/(2E+D)$, $E=1/\varepsilon$,
strictly between $F/2-1/2$ and $F/2$. Thus both the forward traversal
from zero and reverse traversal from m must cross **F/2** switch
budgets each. Existence from m requires a separate argument below;
reversing the path from $m-1$ alone would not suffice.

## 2. Completing the reverse tail from full coverage

Translate $c^*(F)$ uniformly upward until the outer source reaches
one, calling the result h. Its minimum is $1-2F\varepsilon$.
Throughout this translation $x^F$ stays optimal: ordinary differences
are unchanged and the bypass favors its source. The loads remain q.
In the box $h\le c\le\mathbf1$ the bypass strictly prefers its source,
since $c_{S_d}-c_{T_d}\le2F\varepsilon$ while
$\varepsilon(Dc_{T_d}-F)>2F\varepsilon$; nonincident sites lose
by their larger intercept penalty.

For the tail only, freeze the bypass to that source. All remaining
choices have unit slope. For $\lambda\in[0,1]$ minimize on the
**whole** cube
$$
 H(c)+\lambda q\cdot c,\qquad
 H(c)=\sum_\theta p_\theta\max_{v\in V_\theta}(a_{\theta v}-c_v),
$$
where only the bypass has a restricted set. At h the attack $x^F$
supplies subgradient $-q$, so h minimizes at one. H is submodular:
for each maximum term, the value at the coordinatewise minimum is
the larger of the two values, and at the coordinatewise maximum
it is at most the smaller. Consequently for $\alpha>\beta$, any
minimizers u at $\alpha$ and v at $\beta$ satisfy $u\le v$.
Indeed replacing them by their meet and join respectively does not
increase the H sum and decreases the weighted linear sum by
$(\alpha-\beta)\sum_i q_i(u_i-v_i)_+$. Thus all minimizers below
one lie in the desired box. At zero the all-ones vector minimizes.

For completeness this parametric problem yields a **continuous path**,
not just isolated solutions. A bounded epigraph LP (truncate the
epigraph at any upper bound for H on the cube) has finitely many
vertices, so there are finitely many breakpoints of the lower
envelope of their objective lines. On each open parameter interval
the minimizing coverage is constant and unique: any two members
of the common optimal face are ordered in both directions by the
preceding comparison. At a breakpoint connect the neighboring
ordered solutions by their segment, including h at parameter one
and the all-ones vector at zero. Each segment minimizes throughout
at the breakpoint parameter and stays in the box.

At each minimizer LP optimality gives a mixed best response with
loads A and
$$
 A_i\le\lambda q_i\ (c_i=0),\qquad A_i=\lambda q_i\ (0<c_i<1),
 \qquad A_i\ge\lambda q_i\ (c_i=1).
$$
Indeed the subgradients of H are the negatives of precisely the
loads of mixtures on maximizing actions, and these signs are the
box optimality conditions. They implement defender optimality at
the induced budget since its scores are $A_i/q_i$. On a moving
segment choose a witnessing attack at its midpoint. Each supported
action stays optimal along the segment: H is affine there, hence
so is each positive-weight maximum, and an affine action touching
such a maximum in the relative interior agrees throughout. The
score conditions persist since varying coordinates are interior
at the midpoint and have score exactly $\lambda$. At joints mix
the two witnessing attacks at fixed coverage: both best-response
conditions are convex in this mixture. This constructs the required
tail, possibly with additional pauses there. Reverse it and continue
to the midpoint. We assert no exact minimum for pauses outside I
on this reverse traversal.

## 3. Smoothing at strictly moving budgets

Let L be at least one. Require the base head probability alone
to be L-Lipschitz in t on $[0,F]$. Measure uniform error by the
larger of defender regret and **ex ante** attacker regret. For the
unmodified reference coverage $c^*(t)$ the minimum error is exactly
$$
 E_*=\sigma/(8L).
$$
For arbitrary feasible defender selections the infimum is between
$(1-1/(6m))E_*$ and $E_*$. Both upper bounds use a continuous full
profile. The lower bounds impose no regularity on other rows.

**Fixed coverage.** On a unit interval about s the base endpoint
gap is $2\varepsilon|t-s|$. Off-endpoint actions lose at least
as much as the worse endpoint. At $s\pm a$, $a=1/(4L)$, the
two errors of the base head probabilities relative to the required
opposite endpoint values sum to at least $1-2La=1/2$. Hence at
one point the base row alone costs at least $\sigma a/2=E_*$.
For attainment interpolate linearly from $x^j$ to $x^{j+1}$ on
$[s-1/(2L),s+1/(2L)]$, using nearest attacks elsewhere. Loads
remain q; all nonbase rows of either attack are optimal throughout
the unit interval, by the fixed branch in each fold and bypass
indifference. At distance u inside the ramp the loss is
$\sigma u(1-2Lu)$, maximized at $u=a$.

**Free coverage.** It suffices to consider error $e\le E_*$.
The [load estimate, §1](https://github.com/ayame-aqua/bayesian-security-games/blob/d7680fd59c64af8b2d9b50c4d504a1e3ae736086/research/defender-only-tracking/README.md)
gives $\|A-q\|_1\le8e$; its interior argument still applies since
$6\varepsilon D+2We<1/32$ and $8e<1/2$ even at $e=\sigma/8$.
At the point $t=s\pm a$ selected above compare the candidate to
the switch midpoint attack, not the attack at t. The spanning-path
comparison in the switch theorem gives, with $b=(2/D+\varepsilon)(t-s)$
and $B=R_A(c,(x^j+x^{j+1})/2)/\sigma$,
$$
 \|c-c^*(s)-b\mathbf1\|_\infty\le2\varepsilon B,\qquad
 (1-2\varepsilon FD)B\le 9e/\sigma+FD|b|.
$$
Here the comparison needs only the load estimate just checked.
Since $e/\sigma\le a/2$, substitution gives $B<4Fa$.
The triangles are 1-Lipschitz, so
$M=\|c-c^*(t)\|_\infty\le9\varepsilon Fa$.
Compare the actual attack x with the nearest reference attack at t.
Changing coverage from c to $c^*(t)$ changes their weighted payoff
difference by at most $8eM+\sigma FD M$, by common-slope cancellation
and the one exceptional slope. The base-row lower bound at the
reference coverage therefore gives
$$
 E_*\le R_A(c^*(t),x)\le (1+8M)e+\sigma FD M.
$$
Now $8M\le18\varepsilon F<1/(100m)$ and
$\sigma FD M/E_*\le18\varepsilon F^2D=9/(64m)$.
Rearranging proves the claimed factor. In particular allowing a
different defender selection cannot remove the inverse-L cost.

## Reproduction

Run `node verify.js` to check the numerical inequalities in dimensions
2–48 and 15,275 ramp samples by integer arithmetic. These are
regression checks, not a Lean proof. The general claims above are
analytic and depend on the linked reference and switch results.
