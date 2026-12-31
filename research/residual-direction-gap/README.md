# A strict step-count gap for the Li–Conitzer–Korzhyk sweep

This is an analytic argument for exact arithmetic, not a simulation
or a Lean theorem. We count **successful positive-budget updates**,
not all iterations or the complexity of solving a single game.

Use the rational family $G_d$, $d\ge2$, and the
[catcher–evader embedding in §6](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
with final catcher budget $m-1$. In particular evader masses and
site caps are their priors, and marginal payoff slopes are precisely
the negatives of the original attack coefficients. Write
$F=2^d$, $D=4F$, $m=2d+2$, $\varepsilon=1/(32mFD^2)$ and
$\rho=1+\varepsilon D$. The only nonunit slope magnitude is
$\rho$ at the bypass sink. The choice of marginal payoff units
here is part of the instance.

**Theorem.** Any completed exact sweep by Li, Conitzer and Korzhyk's
[Algorithms 1–4, full version](https://arxiv.org/pdf/1602.01896#page=7)
on this instance uses at least $2F+1$ successful calls of Algorithm 3,
independently of tie choices. By comparison the optimal exact sweep
by monotone affine coverage segments with fixed attacks on each
segment takes just $F+1$ moves. If we impose only the extra direction
restriction below, its optimum is exactly $2F+1$. The latter upper
bound does **not** assert that the actual algorithm attains it.

## Direction restriction

In a positive move the ratio of any two strictly positive coverage
increments belongs to $\rho^{\mathbb Z}$. Indeed Algorithm 2, line 4,
uses log slope magnitudes; forward, reverse and auxiliary residual
arc lengths are all integer multiples of $\log\rho$. Every finite
shortest-path distance is therefore in that lattice. Algorithm 3,
lines 15 and 29, exponentiates the negative distances and multiplies
by a common step size. Unreachable sites have zero increment.
No restriction on that common size is needed for our lower bound.

During such a move evaders stay fixed. Coverage increases only at
open sites of maximal available catcher score, preserving catcher
optimality at intermediate budgets. Each evader deviation inequality
is affine on the segment and holds at both endpoints by the equilibrium
invariant (see the paper's Lemma 4). Algorithms 2 and 4 may rebalance
evaders but cannot change coverage. Thus a successful call gives a
closed segment of equilibria in budget, with a single attack profile
throughout. This reasoning uses the published algorithm, not an
assumption about all possible equilibrium algorithms.

## Forced cuts and forbidden chords

By the [switch rigidity theorem, §§1–2](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md),
at each $s=j+1/2$, $0\le j<F$, the coverage is unique and equals
$$
 c_{S_i,T_i}(s)=r(s)/m\ \pm\ \varepsilon z_i(s),\qquad
 z_i(t)=\operatorname{dist}(t,2^{i+1}\mathbb Z),\qquad
 r(t)/m=1/4+(2/D+\varepsilon)t .
$$
On the two adjacent open intervals the unique attacks are different.
Thus a fixed-attack move cannot contain a switch in its interior.
Every switch must be an actual coverage iterate, even with arbitrary
attack rebalancing at fixed coverage.

Between consecutive switches the base source and outer sink increments
are $2/D+\varepsilon$ and $2/D$, respectively, since $z_0=1/2$
at both endpoints and $z_d(t)=t$. Their ratio is
$(1+\rho)/2$, strictly between 1 and $\rho$. Hence each of the
$F-1$ interior gaps requires at least two positive moves.

The initial gap is forbidden too. At the first switch every source
has coverage $u+\varepsilon$ and every sink coverage u, where
$u=1/4+1/D$. Starting from zero, the ratio would be
$1+\varepsilon/u\in(1,\rho)$ because $u>1/D$.
The last switch lies strictly below the final budget, so at least
one further positive move is necessary. This gives
$2+2(F-1)+1=2F+1$.

## Sharpness for the direction restriction alone

Allow attack changes at fixed coverage and require each positive move
to be monotone, affine, exact, with fixed attacks and the stated
ratio restriction. The following constructs a matching sweep.

1. Raise all sources to $\varepsilon$, leaving all sinks at zero.
   Then translate all coverages by u to reach the first switch.
   Keep the zero-flow attacks throughout. At the intermediate point
   the base endpoints tie, zero-cost links tie, costly links have
   cost at least two in scaled units, and the bypass prefers its
   sink. Off-endpoint actions remain inferior. The same attacks are
   optimal at zero and at the first switch. Loads remain q, so
   endpoint optimality extends over both segments.
2. Between consecutive switches take the reference path, cutting at
   the intervening integer. Use its checkpoint attack for both
   halves. By the [reference interpolation, §4](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
   these are exact equilibria. Coordinate rates in t are $2/D$
   or $2/D+2\varepsilon$, with ratio $\rho$.
3. Translate the final switch coverage uniformly up to budget $m-1$
   with the full-flow attacks. Ordinary rankings do not change,
   and the steep bypass sink only gets worse relative to its chosen
   source. Maximum final coverage is at most $1-1/m+\varepsilon F<1$.

Adjacent attacks are jointly optimal at their common switch and
retain q under interpolation. Dropping the direction restriction,
replace each interior pair by its chord and join zero directly to
the first switch. Fixed attacks and equal scores again give exactness.
This attains $F+1$, optimal by the forced cuts alone. Thus the ratio
of the algorithmic lower bound to this unrestricted optimum tends
to two. Reachability by a particular residual root and maximal step
selection are additional requirements not certified by this construction.

## Reproduction

Run `node verify.js` here. Expected: 8177 interior gaps across
dimensions 2 through 12. The checks use integer coverage ticks within
the exact integer range and test forced chord increments and the two
half-step rates; they do not simulate the algorithm.
