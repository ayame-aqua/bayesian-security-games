# Which fixed first sites attain the minimum?

Use the [published algorithm, §6.2](https://arxiv.org/pdf/1602.01896#page=7),
the [direction obstruction](https://github.com/ayame-aqua/bayesian-security-games/blob/8f2870537a2fd2ee2b30fafb7b4d8366bbafb3f4/research/residual-direction-gap/README.md)
and the [adaptive schedule and notation](https://github.com/ayame-aqua/bayesian-security-games/blob/2af3f9d90c8562c4203f88f022303a9d927d4e11/research/sharp-li-move-count/README.md).
Assume the balanced initialization $x^0$ (straight links take their tails)
and a fixed site order in Algorithm 3. Count successful calls in exact
arithmetic, with final budget $m-1$.

**Theorem.** The minimum $2F+1$ is attained **if and only if** the first
site is $S_d$ or $T_0$. Both runs have no failed calls. Even if the
initialization must use the same global order, either first site works:
interleave the lists $S_d,\ldots,S_0$ and $T_0,\ldots,T_d$ preserving
their internal orders. Among these balanced shuffles exactly
$2\binom{2d+1}{d}=\binom{2d+2}{d+1}$ are optimal, i.e. all of them.
This does not classify unbalanced initializations.

## 1. Necessary first sites and the initial gap

All sites are open and tied for the catcher on the constructed runs
because loads are q and coverage stays below one. As in the adaptive
proof, compress residual transfers between endpoints of a tied row.
Only the bypass has nonzero transfer costs, $\pm\lambda$, where
$\lambda=\log\rho$, $\rho=1+\varepsilon D$. Ordinary arcs point
from played to available endpoints. At zero the graph consists of the
two directed chains listed above, with no connection. The initial
min-cost reallocation is unique by the forest argument.

From any first site other than the two chain heads the first call
leaves at least one source and one sink untouched. They would have
to increase in ratio $(u+\varepsilon)/u\in(1,\rho)$ in a single
remaining call to the first switch, where $u=1/4+1/D$. This is
impossible by the direction obstruction. There must therefore be at
least three initial calls, since no call can pass through the switch.
The other gaps already require $2(F-1)+1$ calls.

For $S_d$ the two initial moves are those of the adaptive schedule.
For $T_0$ first increase just the sinks uniformly. The sole closing
endpoint gap is the bypass, tying at $\varepsilon F/\rho$.
Reallocation keeps $x^0$: the two chains plus the bypass are a tree.
The reverse bypass now connects the sinks to the sources. Sink
distances are zero and source distances $-\lambda$, giving speeds
1 and $\rho$. When sinks reach u, sources reach
$\rho u-\varepsilon F=u+\varepsilon$. The base then ties for the
first time. Both steps preserve all straight ties and crossed links
remain strict. These are maximal steps, ending exactly at the first
switch. Coverage spread throughout is at most $\varepsilon F$.

## 2. Interior gaps: a critical stage

Consider $n-1/2$ to $n+1/2$, $1\le n<F$. The min-cost reallocation at
the left switch selects $x^n$ as in the adaptive proof. Let
$k=\nu_2(n)$ and $a=2^k$. Call stages $0,\ldots,k$ the subtree;
the critical stage immediately above it has capacity $2a$.
Above the critical stage all tied matching links are split under
$x^n$: n is not a multiple of their half-capacities. They therefore
form two bidirectional exterior tracks, H through $S_d$ and L through
$T_d$ (possibly singletons). They have canonical high and low rates,
respectively, with no turn at n.

We give the local graph explicitly. Write P and Q for the critical
parent terminals on H and L. Write V and U for the child sink and
source, respectively. The child has folded value $a-1/2$ at the left
switch and its attack flow is a. Its active path runs from V to U,
as seen by undoing the last unit of child flow. All its links are
pure because this flow saturates the child stage and leaves zero
flow inside it (for $a=1$ it is just the saturated base). At the
critical stage the straight links are saturated, the crossed unused.

* At the left switch the active transfers are $Q\to V$ and $U\to P$.
  The inactive alternatives, if tied, would give $P\to V$ and
  $U\to Q$, each initially short of a tie by $\varepsilon$.
* Indeed if the critical folded index increases from $a-1/2$, P is
  the source, the active links are straight and the inactive links
  crossed. If it decreases from $a+1/2$, P is the sink and these
  roles reverse. Substitution in the straight and crossed head
  advantages $z-z'$ and $z+z'-2a$ proves both assertions in scaled units.

In both constructions below use increments $1/D$ on slow sites
and $\rho/D$ on fast sites per step. These advance H (fast) and L
(slow) exactly as on the reference half-steps. Their difference is
$\varepsilon$. The subtree receives one fast and one slow increment,
in either order: every inner triangle has an extremum at n and hence
equal values at the two switches. Consequently these two steps end
at the required right switch. Their intermediate point is generally
**not** the integer checkpoint.

### Seed $S_d$

Initially exactly H is reachable at cost zero; all remaining sites
are reached via the forward bypass at cost $\lambda$ and the path
from Q through V to U. No reverse crossing can give a shorter route,
since a simple path from $S_d$ cannot return to it. Thus the subtree
is initially slow. After the first step $P\to V$ opens, $U\to P$
drops out, and the other two critical gaps are unchanged. Now the
entire subtree is reachable at zero cost from H via V; L still
requires the forward bypass. The subtree is fast on the second step.

### Seed $T_0$

For even n this is the unplayed base site, so the adaptive proof
applies directly (use the canonical integer checkpoint instead of
the two uniform subtree translations).

For odd n the subtree is just the base, with seed V. Initially
$V\to U\to P$ reaches H at zero cost. L requires the forward
bypass at cost $\lambda$. The subtree is initially fast. After
the first step $U\to Q$ opens, $Q\to V$ drops out, and the other
two critical gaps are unchanged. Now L and the subtree are at
zero distance; the reverse bypass reaches H at $-\lambda$.
There is no arc back from H to the subtree, so the subtree is slow
on the second step.

### Why these moves are maximal

For the translated subtrees, all internal differences are fixed.
On the first step the indicated new arc closes exactly one scaled
unit of gap. No exterior inactive tie intervenes, since the exterior
follows the canonical rates and its folded values do not meet a
half-capacity anywhere in the open gap. The bypass stays tied.
The intermediate budget is strictly between switches; its attack
is uniquely $x^n$ by [attack rigidity](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md).
On the second step the other initially inactive critical link ties
at the endpoint. Optimality at both ends and affine inequalities
exclude an earlier new tie. Throughout, the spread is bounded by
$2F\varepsilon+\varepsilon$ by comparison with canonical coverage
(the intermediate subtree deviations are at most $\varepsilon$,
all of the same sign). Thus nonincident actions stay inferior.
The coordinates increase between interior profiles, so caps and
the budget limit cannot truncate either step.

## 3. Final gap

At $x^F$ the only ordinary active transfers form the directed path
$$
 T_d\to S_{d-1}\to\cdots\to S_0\to T_0\to\cdots\to T_{d-1}\to S_d.
$$
The only bypass direction is $S_d\to T_d$ of cost $\lambda$.
From either proposed root the path suffix beginning there is fast;
the preceding sites are slow. The bypass remains tied. Active arcs
along the path run only from slower to faster or between equal rates.
For root $S_d$ no ordinary type plays that site. For root $T_0$
the extra fast sites are the inner sinks: any ordinary row playing
one of them either has its other endpoint fast (straight links along
the sink chain and the top crossed link to $S_d$) or does not occur,
since all inner flows are zero. Hence no inactive endpoint can catch
up. The spread increases by at most $\rho-1=4F\varepsilon$ before
the budget limit, so remains below $6F\varepsilon<1/m$; this excludes
caps and nonincident ties. One final call completes each run.

## Verification

Run `node verify-fixed.js` for 8,194 calls in dimensions 2 through 10,
counting both roots. Integer ticks, common denominators and BigInt
check endpoint inequalities, loads, shortest paths and event stops.
This regression check is not a substitute for the proof.
