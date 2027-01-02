# Counting the extra reverse pauses by a lower envelope

Use the [continuous-time traversal model and reverse-tail construction](https://github.com/ayame-aqua/bayesian-security-games/blob/1c0086a3d398a8503bde6312d68830327337b560/research/continuous-time-traversals/README.md).
Count distinct nontrivial constant-budget pauses required to change
attacks, with the starting attack free. The budget decreases from m
to $m/2$. Write $F=2^d$, $d\ge2$, $m=2d+2$, $D=4F$,
$\varepsilon=1/(32mFD^2)$. Let Q be raw reference loads (outgoing
ordinary capacity plus F at the outer sink), $W=5F-3$, $q=Q/W$.
An ordinary link $u\to v$ has capacity b and cost w.

**Theorem.** The exact minimum is $F/2+N_d$, where $N_d$ is the
number of distinct **nonzero** minimizers persisting on open
subintervals of $0<p<1$ in the following finite lower envelope:
$$
 \min_y \left[
 p\, Q\cdot y - F y_{T_d}
 +\sum_{u\to v} b [y_v-y_u-w]_+
 \right].
$$
The variables are integer coverage deficits $y=(1-c)/\varepsilon$,
with $y_{S_d}=0$, $0\le y_{T_d}\le 2F$, and $0\le y_i\le F$
elsewhere. In particular $N_d\ge2$. This is an exact algorithm, not
a closed form or a polynomial-time claim in d.

| d | Central switches | Extra pauses | Total |
|---:|---:|---:|---:|
| 2 | 2 | 6 | 8 |
| 3 | 4 | 9 | 13 |
| 4 | 8 | 15 | 23 |
| 5 | 16 | 22 | 38 |

## Why the envelope counts unavoidable pauses

At positive coverages let $\lambda$ be the defender threshold:
at interior sites $A_i/q_i=\lambda$, and at fully covered sites
$A_i/q_i\ge\lambda$, with A the attack loads. Throughout
$m-1<r<m$ all coordinates are positive and at least one is interior.
The threshold is continuous along a continuous trajectory there,
since locally it agrees with any currently interior site's score.

We need an ordering valid even for equilibria not on the reference
path. If $\lambda_1>\lambda_2$, then $c^1\le c^2$ coordinatewise.
Indeed let P be where $c^1>c^2$. Any type using P at the first
profile has strictly larger maximum payoff at the second, and can
therefore use only P at the second, by positivity of all slopes.
Thus $A^1(P)\le A^2(P)$, whereas on P positive coverage at the first
and slack at the second imply
$A^1(P)\ge\lambda_1 q(P)>\lambda_2 q(P)\ge A^2(P)$ if P is nonempty.
For equal thresholds we will use the entire optimal face instead.

Let h be the translated terminal coverage of the linked §2, with
outer source one, outer sink $1-2F\varepsilon$, and all other
coordinates $1-F\varepsilon$. It has threshold one with $x^F$.
Hence every equilibrium with $0<\lambda<1$ lies above h.
On this box the bypass strictly chooses the outer source and all
nonincident targets are strictly inferior. Freezing just the bypass,
the whole-cube objective from §2 is the sum of prior-weighted best
payoffs plus $\lambda q\cdot c$. Its optimality conditions are
exactly best responses and the defender score conditions. All its
minimizers for $\lambda<1$ lie above h by the meet/join argument
there. Thus restricting to the box loses none and introduces none.
Subtract constants, multiply by $W/\varepsilon$, and put
$p=1-\lambda$. The ordinary tails contribute outgoing capacities;
the missing reference mass F at the sink gives the negative term
displayed above.

On each cell of the hinge arrangement the objective is affine.
All cell vertices are integral: tight differences have integer
offsets and every connected component of tight differences at a
vertex must have an anchored bound, or it could translate. Thus
integer enumeration recovers the continuous minimum. On each open
interval between envelope breakpoints the minimizing coverage is
unique: any two optimizers common to that interval are ordered both
ways by comparing different parameters. The sequence is coordinatewise
increasing in coverage, so its different vectors have different
budgets. The final zero deficit persists near $p=1$: for example
the all-ones coverage has a best response giving every site positive
load (split both straight chains equally, play costly tails and
bypass source). It therefore minimizes for sufficiently small
positive $\lambda$.

For each nonzero persistent vector the corresponding budget is strictly
between $m-1$ and m. Any reverse traversal must pass through it.
At budgets just above it the threshold is no higher than the bottom
of its open threshold interval, and just below it no lower than
the top, by the ordering argument. Continuity forces a nontrivial
pause at the vector's budget, since all intermediate thresholds give
that same unique coverage. These pauses are additional to the $F/2$
central ones.

Conversely at each breakpoint join consecutive coverage vectors
by a segment with a common witnessing attack, as in §2 of the linked
note (choose a midpoint witness; active affine payoffs stay optimal).
At each persistent nonzero vector interpolate the adjacent attacks
at fixed coverage. Start at full coverage with the first required
attack. At the opposite end the first persistent vector also
minimizes at $p=0$. Connect it to h with $x^F$: this attack has loads
q and is optimal at h, so its affine supporting objective at
$\lambda=1$ is constant and tight at every minimizer. Continue
by uniform translation and switch chords to the midpoint, using
only the central pauses. This attains the bound.

## Two distinct outer pauses for every d

Set all sources to one and all sinks to $1-u$, $0<u\le\varepsilon$.
For $0<u<\varepsilon$ take threshold
$\lambda_0=(F-1)/(2F-1)$, keep the source-chain assignments of
$x^F$, play the tails on all costly links and the bypass source.
Send raw head mass
$$
 g_i=(1-\lambda_0)(2^{i+1}-1),\qquad 0\le i<d
$$
on the straight sink link $T_i\to T_{i+1}$. These are within
capacity $2^i$. Sink loads are $\lambda_0 2^i$ for $0\le i\le d$
by subtraction, and sources have at least their reference loads
(the two outer costly links returned to their tails).
At $u=\varepsilon$ the base ties. For any sufficiently small
$\delta>0$ put $f=(2F-1)\delta$ raw base mass at the head and
replace $g_i$ by $g_i+f-\delta(2^{i+1}-1)$.
All capacities still hold by strict slack at zero perturbation,
source scores remain above $\lambda_0+\delta$, and sink scores
become exactly $\lambda_0+\delta$. Thus this vector persists.
It cannot minimize at threshold one: at most F raw units can go
to the interior sinks, which would require $2F-1$. Consequently
a different nonzero vector persists near threshold one.

## Reproduction and independent certificates

Run `node check.js`. Each supplied row records a rational breakpoint p
and the deficit vector just before it. The terminal vector is zero.
For every adjacent pair the checker constructs an integer max flow
on actions optimal at **both** endpoints, scaling by the denominator
of p. The site arcs require $(1-p)Q_i$ and only sites saturated at
both ends may send excess to an overflow collector. A full flow thus
proves optimality of the segment at its breakpoint. The initial
$x^F$ check anchors $p=0$, and all ones anchors $p=1$. Affinity
in p now proves optimality between consecutive breakpoints; strict
ordering of the rational parameters and distinct vectors certifies
the counts without trusting the search. Numbers in these four
certificates are small exact integers.

To regenerate candidates, minimize the displayed expression at a
rational p by a chain dynamic program: initialize the base pair
with its hinge and weighted deficit, then for each parent pair
minimize over the child pair, adding four link hinges and parent
terms. Recursively query the intersection of the endpoint objective
lines, splitting whenever the optimum lies strictly below that
intersection. Discard lines optimal only at a tie. The certificate
check is the proof of the finite table, not a Lean formalization.
