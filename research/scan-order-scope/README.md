# Fixed versus changing scan order in the budget sweep

Consider the exact-arithmetic [Li–Conitzer–Korzhyk sweep, §6.2,
Algorithms 1–4](https://arxiv.org/pdf/1602.01896#page=7).
The distinction here is whether Algorithm 3 uses the same site order
on every call or may restart with a different order each time. We
use the evader threshold convention of §2 (minimum over played sites)
and ignore parallel constraints with no finite meeting time.

For [the embedded family](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md)
start at the balanced zero-budget profile $x^0$, independently of the
order used for scanning. Set $F=2^d$, $d\ge2$, $m=2d+2$, $D=4F$,
$\varepsilon=1/(32mFD^2)$, $\rho=1+\varepsilon D$. Stop at $m-1$.

* **Fixed order.** Every such run completes, with successful call count
  between $2F+1$ and $13F+8d+1$. In particular even the worst fixed
  first site costs $\Theta(F)$ calls. This upper bound is not claimed sharp.
* **Order allowed to change per call.** Even just the two chain heads
  suffice to produce an infinite strictly advancing execution. Among
  completed executions the successful count has no finite upper bound
  even at fixed d. The minimum remains $2F+1$.

The second statement concerns a scheduling variant. It is not a
nontermination claim for fixed-order pseudocode. In particular the
distance argument in [Lemma 8, pp. 9–10](https://arxiv.org/pdf/1602.01896#page=10)
requires care when comparing distances from different roots.

## 1. Why a fixed root stays available

Algorithm 2 preserves the q loads: all played mass is active and
both exterior layers of the flow graph saturate. Positive moves keep
attacks fixed. As long as these loads hold all catcher scores are one.
In fact every q-loaded equilibrium on this budget range is uncapped.
For a direct proof let $v$ be a most-covered target. Some type plays
v since $q_v>0$. Comparing to a least-covered site shows
$$
 \max c-\min c\le 17F\varepsilon+\varepsilon D <1/m
$$
by the intercept range and the sole extra slope. The mean is at most
$1-1/m$. Thus no cap can be the first stopping event, since the
equilibrium invariant holds also at the endpoint. All sites are open;
the first site always qualifies, and Algorithm 4 is never needed.
This induction concerns only the balanced start.

We recall the [switch argument](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md).
The F switches have indices $s=j+1/2$ and budgets
$r(s)=m/4+m(2/D+\varepsilon)s$. They divide the range into $F+1$
chambers. In each open chamber n the attack is $x^n$.
For clarity the same reasoning works in the outer chambers with q
loads: §1 of that argument compares to a switch by the path estimate
and common-slope cancellation, using only $A=q$ at zero error, not
interiority of the budget index. Thus sink coverage lies on the
correct side of every switch sink value. The restricted objective in
§2 uniquely selects $x^0$ before the first and $x^F$ after the last.
At a switch Algorithm 2 selects the larger index by minimizing bypass
sink mass. No positive step crosses a switch in its interior.

## 2. Charging distance changes to split-link components

Compress each residual transfer from played u to available tied v
of the same type to a site arc of length $\log(b_v/b_u)$, with b the
positive slope magnitude. This is the [residual convention and rate
calculation](https://github.com/ayame-aqua/bayesian-security-games/blob/2af3f9d90c8562c4203f88f022303a9d927d4e11/research/sharp-li-move-count/README.md).
In units of $\log\rho$ every site distance is in
$\{\infty,1,0,-1\}$: nonzero arcs enter the outer sink at cost 1
or leave it at cost $-1$. A simple shortest path visits it at most
once, and two nonzero contributions cancel. The min-cost reset
excludes negative cycles.

Until a chamber ends the attack is fixed, including after resets.
For a fixed root no distance increases. Indeed a tied transfer that
disappears must have $b_v\gamma_v>b_u\gamma_u$, with $\gamma$
the site rates. Its shortest-path inequality was strict, so no old
shortest path used it. Conversely every positive step ending strictly
inside the chamber must hit a previously inferior action v, since
neither a cap nor the budget limit intervenes. Its played comparator
u satisfies $b_v\gamma_v<b_u\gamma_u$. Hence u was reachable and
the new transfer strictly improves v's distance, even if v was
unreachable. This uses that split played sites have equal payoff
decline by reciprocal transfers. A fixed root is essential here.
Thus either outer chamber uses at most $3m+1$ calls.

In interior chamber $1\le n<F$ all sites are reachable already
at the left switch: the backward ordinary path and forward bypass
form a directed cycle through every site. Reachability persists.
Moreover set $k=\nu_2(n)$. At every stage of capacity $2a$ with
$a>2^k$, the folded integer n is neither zero nor a nor $2a$
after folding to that stage, since n is not divisible by a.
Two matching ordinary links therefore split strictly at that stage.
They are tied throughout the chamber, with reciprocal zero arcs.
Contracting these matchings leaves at most two exterior tracks and
$2(k+1)$ remaining sites, i.e. $2k+4$ distance labels. This
partition depends only on n, not on the iterates. Each finite label
can decrease at most twice. At most $4k+9$ calls, including the
exit call, are possible. The strict-improvement argument also rules
out staying in a chamber forever.

Since $\sum_{n=1}^{F-1}\nu_2(n)=F-d-1$, summing gives
$$
 2(3m+1)+4(F-d-1)+9(F-1)=13F+8d+1.
$$
The [direction lower bound](https://github.com/ayame-aqua/bayesian-security-games/blob/8f2870537a2fd2ee2b30fafb7b4d8366bbafb3f4/research/residual-direction-gap/README.md)
and [fixed-order construction](https://github.com/ayame-aqua/bayesian-security-games/blob/6ca6070a01b9109f9fb0a0b3abfe76d053ef9782/research/fixed-order-li-sweep/README.md)
supply the matching order and exact minimum.

## 3. An exact infinite increasing trace under changing roots

Measure coverage in units of $\varepsilon$. Let S and T denote the
common levels of the sources and sinks. The straight-link chains
are directed from $S_d$ down to $S_0$ and from $T_0$ up to $T_d$.
With $x^0$, the base prefers its source when $S-T\le1$ and the
bypass prefers its sink when $\rho T-S\le F$ (weak preferences).
The two equalities meet at
$$
 T=C_*=(F+1)/(\rho-1),\qquad S=C_*+1,
$$
exactly the first switch. Begin with root $S_d$ at zero: only the
sources rise until the base ties at $(1,0)$.

Suppose $(S,T)=(C+1,C)$ with $0\le C<C_*$. Use the following pair:

1. Choose $T_0$. The base transfer points from source to sink,
   so only sinks rise. The base tie breaks and the bypass ties
   after $a=(F+1-(\rho-1)C)/\rho>0$.
2. Choose $S_d$. The bypass transfer points from sink to source,
   so only sources rise. The bypass tie breaks and the base ties
   after exactly a. The original shape returns with $C'=C+a$.

Each is the first positive event. Indeed $-F\le S-T\le1$ throughout,
so all crossed links (cost at least two, source tail and sink head)
stay strict. Straight ties persist and nonincident targets are
inferior by the intercept margin. Both coordinates stay below their
first-switch values. At each reset the active ordinary chains plus
just one connector form a tree, so fixed loads determine the
allocation uniquely by leaf elimination. No other root or failed
call is forced. The recurrence is
$$
 C_*-C'=(C_*-C)/\rho .
$$
Every step is positive and maximal, but no finite prefix reaches
the first switch. The same edge status recurs after each pair,
with the shortest-path root changing **within** the pair.

Alternatively after any N pairs take $S_d$ again at a base tie.
All sites now rise uniformly to the first switch; continue with the
optimal fixed $S_d$ schedule. This gives completed runs of exactly
$2F+1+2N$ successful calls.

## 4. A two-site illustration independent of the recursive network

Take two sites S,T, catcher caps one, budget one and equal positive
score weights. Use two evaders with budgets and per-site caps $1/2$.
In ordinary coverage units their marginal payoffs on S,T are
respectively $(2-S,2-1/8-T)$ and $(2-S,2+1/8-2T)$.
They play S and T respectively. At zero raise S to $1/8$.
At each base tie $S=T+1/8$ choose T until $2T=S+1/8$,
then S until $S=T+1/8$. Only the selected site is reachable in
each step, and the single tie at each endpoint cannot reallocate
mass at fixed loads. After j pairs,
$$
 T=(1-2^{-j})/4,\qquad S=T+1/8.
$$
The limiting budget is $5/8<1$. This example isolates the order
issue without a large instance or a precision limit.

## Checks

Run `node verify.js` to check 32,751 interior component counts,
832 rational recurrence pairs and 100 two-site pairs. These are
regression checks, not a simulation of all orders or a Lean proof.
