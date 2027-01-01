# Nested defender schedules without enumerating affine pieces

**Implementation corollary.** The [exact increasing coverage selector,
§§3–4](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md)
needs exponentially many affine intervals as a real-budget curve.
Nevertheless a single private draw can implement it simultaneously
at all budgets, never removing a covered site. Moreover one can draw
K **dependent** schedules, each individually exact in distribution
at the level of site marginals, whose empirical marginal errors are
strictly below $1/K$ simultaneously at every site and every budget.

This is a rounding application, not a priority claim. The tools are
Birkhoff–von Neumann decomposition and bipartite edge coloring.
For background see [Catcher-Evader Games](https://ijcai.org/proceedings/2016/54)
and the related [Monotone Randomized Apportionment](https://www.jamie.tuckerfoltz.com/Papers/2024-05-MonRandApportionment/main.pdf).

## Statement

Let $c:[0,R]\to[0,1]^m$ be coordinatewise nondecreasing with
$\sum_j c_j(r)=r$, for an integer $1\le R\le m$. For any positive
integer K there exist jointly sampled nested sets $S_b(r)$,
$1\le b\le K$, with
$$
 |S_b(r)|\in\{\lfloor r\rfloor,\lceil r\rceil\},\qquad
 \Pr(j\in S_b(r))=c_j(r).
$$
For every draw, every j and all r,
$$
 \sum_b \mathbf1_{j\in S_b(r)}
 \in\{\lfloor Kc_j(r)\rfloor,\lceil Kc_j(r)\rceil\}.
$$
The order $1/K$ for the empirical sup error cannot be improved
uniformly with equal weights: if a marginal takes the value $1/(2K)$,
every empirical frequency misses it by at least $1/(2K)$.

**Budget and information.** Each schedule spends r in expectation,
not necessarily on each realization. At integers its size is exact.
At nonintegers the probability of the larger size is the fractional
part of r. This is not a hard ex post fractional budget, and the
empirical average over K schedules need not spend exactly r.
The equilibrium interpretation requires hidden randomization and
payoffs depending only on the one-budget marginals. Revealing the
count or conditioning on previous observed allocations can change
incentives; no dynamic equilibrium is asserted.

## Construction

For K=1, take the matrix whose row i is $c(i+1)-c(i)$,
$0\le i<R$. Pad with $m-R$ identical rows sharing the column
deficits equally if needed. This is doubly stochastic. Draw a
permutation from a Birkhoff decomposition. At $r=i+u$, $0\le u<1$,
include its first i sites and include the next site j exactly when
$$
 U\le \frac{c_j(r)-c_j(i)}{c_j(i+1)-c_j(i)}
$$
for an independent uniform $U\in(0,1)$ reused everywhere. Only
positive entries can be selected. At R include the first R sites.
Monotonicity gives nesting. Earlier positions contribute probability
$c_j(i)$ and the next contributes the difference.

**Stratified extension.** For general K, split target j into K
unit slots indexed by $0\le l<K$, with cumulative levels
$$
 f_{jl}(r)=\min(1,\max(0,Kc_j(r)-l)).
$$
Their sum over l is $Kc_j(r)$. Put
$w_{i,jl}=f_{jl}(i+1)-f_{jl}(i)$. Each row sums to K; pad as
before using the deficits $1-f_{jl}(R)$ divided equally among
dummy rows. Replace each row by K copies divided by K. This
$Km\times Km$ matrix is doubly stochastic. Draw a permutation from
its decomposition. A slot is assigned to row group i with probability
$w_{i,jl}$ since its K possible copy assignments are disjoint.

Forget the copies but keep slot labels. Assignments are now a
K-regular bipartite multigraph between row groups and original sites.
Decompose into K perfect matchings (Hall's condition by degree
counting, then remove a matching and repeat). Uniformly randomly
relabel the matchings, independently of the threshold. Each becomes
one schedule; discard dummy positions. In row i assigned slot jl
use the same threshold rule as above with f in place of c, using
one independent U common to the whole batch.

Each schedule uses any target at most once and is nested. For a
slot the chance of having entered by r, across the batch, is
$f_{jl}(r)$ by the same telescoping calculation. By exchangeability
of matching labels each schedule's site probability is
$\sum_l f_{jl}(r)/K=c_j(r)$.
For the simultaneous deterministic bound, every slot with level
one must already have entered: no later row has positive weight
and a current threshold ratio would be one. Likewise a slot with
level zero cannot have entered. At most one slot of a given site
has intermediate level. This argument holds pathwise, not merely
almost surely for each separately fixed budget.

## Cost and interpretation for the game

A greedy decomposition subtracts a supported perfect matching times
its minimum entry at each step, killing at least one support entry.
It takes at most $(Km)^2$ steps, with a common denominator available
for rational inputs. Preprocessing uses only the integer profiles.
At query time one scalar coverage evaluation suffices per schedule
besides returning the stored prefix; the conditional comparison can
use lazy uniform bits at rational queries. An ideal real threshold
is not a claim of a bounded-bit seed for every possible real query.

For the family take $R=m-1$. There are just m integer profiles.
Use the [direct folded-index formula](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
with the flattened base and outer continuations of the exact selector.
No exponential breakpoint list is required. This does not shorten
the real-budget sweep of an algorithm that explicitly follows it,
even when its terminal budget happens to be integral.

## Regression tests

Run `node verify.js` with BigInt support. For d=2 through 9 and K=1,3
the test decomposes the integer-increment matrices, checks all support
matchings, verifies the slot telescoping calculation at 22,864 marginal
coordinates, and checks nesting, size and discrepancy on one selected
atom per scenario with threshold 2/5. Expected: 16 scenarios and
5,657 permutation atoms in total. These are finite checks, not Lean
formalization or the proof for the continuum.
