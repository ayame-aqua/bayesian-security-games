# Exact best-case move count for the published catcher–evader sweep

**Theorem.** For the embedding of $G_d$ in [the precision note, §6](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md),
the minimum number of successful Algorithm 3 calls, over legal choices
of the first eligible site **at each call**, is exactly $2F+1$,
where $F=2^d$, $d\ge2$. There is a run with no failed calls.
We use [Li, Conitzer and Korzhyk, full version, §6.2](https://arxiv.org/pdf/1602.01896#page=7)
in exact arithmetic, taking a parallel inactive constraint to give no
finite event. We do not require the same iteration order in every
execution of the site loop. This is neither a count for every
tie rule nor an upper bound on the worst run.

The [direction obstruction](https://github.com/ayame-aqua/bayesian-security-games/blob/8f2870537a2fd2ee2b30fafb7b4d8366bbafb3f4/research/residual-direction-gap/README.md)
gives the lower bound. We show that the previously relaxed upper
construction is realizable by the actual shortest paths, min-cost
reallocations and maximal steps.

## Conventions and schedule

Use $D=4F$, $m=2d+2$, $\varepsilon=1/(32mFD^2)$,
$\rho=1+\varepsilon D$, and $\lambda=\log\rho$.
Coverage at index t is
$$
 c_{S_i,T_i}(t)=1/4+(2/D+\varepsilon)t
 \ \pm\ \varepsilon\operatorname{dist}(t,2^{i+1}\mathbb Z).
$$
The flow-n attack $x^n$ has bypass sink fraction $1-n/F$.
At a stage with capacity $2a$ and value y its two straight links
carry $\min(y,a)$ each, the crossed links $(y-a)_+$ each, and
the child value is $\min(y,2a-y)$. The base flow is n modulo two.
Head probabilities equal flow divided by link capacity.

| Start | Seed | End | Fixed attacks |
|---|---|---|---|
| Zero | $S_d$ | sources at $\varepsilon$, sinks at zero | $x^0$ |
| Previous end | $S_d$ | $c(1/2)$ | $x^0$ |
| $c(n-1/2)$ | unplayed base site | $c(n)$ | $x^n$ |
| $c(n)$ | same | $c(n+1/2)$ | $x^n$ |
| $c(F-1/2)$ | $T_d$ | uniform translation to budget $m-1$ | $x^F$ |

Repeat the middle pair for $1\le n<F$ in order. The unplayed base
site is $S_0$ for odd n, $T_0$ for even n.

## Reallocation and distances

Initially choose the tails on zero-cost links; all other choices are
forced by intercepts. This gives $x^0$. Equivalently the initialization
can visit sources in decreasing stage order and sinks in increasing
stage order. All scheduled attacks have loads q. Thus all catcher scores
are one and every site remains open (the last coverage is bounded by
$1-1/m+\varepsilon F<1$). Every proposed seed passes the reachability
test.

Each evader has budget and site caps equal to its prior. Use the
evader threshold **minimum over positive sites** (definition in §2
of the full version, immediately before Table 1), hence the best
score on this simplex. All allocated evader mass is active.
Algorithm 2 therefore preserves the full site loads: both outer
sets of arcs saturate in any maximum flow. Its cost is just
$\lambda$ times the bypass sink mass. At a switch the feasible
reallocations are exactly the segment between consecutive attacks
by [switch rigidity](https://github.com/ayame-aqua/bayesian-security-games/blob/ac995cff13f000a2bc591e2b5351a648dc2f5d1f/research/exact-equilibrium-fibers/README.md),
so the larger index is selected. At interior integers the attack
is unique. At the first two starting profiles the bypass strictly
prefers its sink and the only ordinary ties are on a forest
(straight chains and possibly the base), so fixed loads determine
every tied flow by leaf elimination.

Compress each residual site–evader–site transfer from a played
endpoint u to another tied endpoint v into an arc of length
$\log(b_v/b_u)$, where b denotes the positive slope magnitude for
that row. Saturation of the outer arcs precludes shortcuts through
the auxiliary source or sink. The length is zero except for the
bypass. If positive proposed site speeds g keep the scheduled
attacks optimal immediately after departure, then
$b_u g_u\le b_v g_v$ on each such arc. Thus
$\log(g_{\rm seed}/g_v)$ is a lower bound on distance from the seed
by telescoping. It suffices to exhibit paths achieving these labels.
The evader rate in Algorithm 3 is the maximum of the scaled speeds
of its played sites, by the final reverse arc into the evader.
Hence it is the rate of the played payoff loss (up to common
normalization), including when an unplayed tie breaks.

## Interior steps

The canonical path on both halves keeps $x^n$ optimal by
[reference interpolation, §4](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md).
Its speeds are low $2/D$ and high $2\rho/D$. On each open
half the two ordinary links per stage tied throughout match
the two parent terminals to the two child terminals. They preserve
speed across each match. Together with the base they form a
spanning path. Removing the base leaves the high chain containing
$S_d$ and the low chain containing $T_d$.

**First half.** At the left switch the path is directed from $T_d$
to $S_d$ in the residual graph for $x^n$: transferring from $x^n$
back to $x^{n-1}$ increases bypass sink mass by one raw unit, so
the ordinary path must carry one compensating unit in that direction
by load conservation. In particular the base transfer is played to
unplayed. From the unplayed base endpoint the entire high chain is
reachable at zero length, then the forward bypass reaches $T_d$ at
cost $\lambda$ and the low chain follows at zero additional cost.
These are precisely the proposed labels.

**Second half.** Consider instead the next switch and the change
from $x^n$ to $x^{n+1}$. Its ordinary path runs from $S_d$ to $T_d$
by the opposite conservation equation. All its matching links are
already tied at n by continuity from the open second half, with
unchanged played mass. Only the base arc need not be present.
Starting just after that missing arc, at the unplayed base site,
one reaches the entire low chain at zero cost, then $S_d$ by the
reverse bypass of cost $-\lambda$, then the high chain. Again these
are the labels. Both bypass directions exist since $0<n<F$.

**Stopping.** An ordinary endpoint advantage in units of
$\varepsilon$ is either $z-z'$ or $z+z'-2a$ with
$z'=\min(z,2a-z)$ and z the folded stage index. Thus no inactive
ordinary link becomes tied strictly inside a half-step; the base
ties only at half-integers. At n a previously strict link ties
at the stage $a=2^{\nu_2(n)}$ since there $z=a$. At the next
switch the base ties. Nonincident actions remain inferior
(coverage diameter at most $2F\varepsilon$, penalty
$16F\varepsilon$ relative to the tail); the bypass remains tied.
The prescribed endpoints are therefore exactly the first inactive
events, with caps and final budget still slack.

## Outer steps

From zero the straight links point along the source chain toward
$S_0$ and the sink chain toward $T_d$. Only sources are reachable
from $S_d$, with zero distances. The first new tie is the base at
source coverage $\varepsilon$ (crossed costs are at least two).
Now the base joins the two chains in the forward direction, making
all distances zero. Uniform translation by $u=1/4+1/D$ first ties
the bypass, since its sink advantage is initially
$\varepsilon(F+1)$ and decreases at rate $\varepsilon D$.
This is precisely $c(1/2)$.

At the last switch the backward ordinary path from $T_d$ to $S_d$
is present as in the first-half argument, now with n equal to F.
It reaches all sites at cost zero and the reverse bypass is absent.
Uniform translation leaves ordinary differences unchanged and only
worsens the bypass sink relative to its chosen source. No new tie
or cap intervenes before the budget limit. Throughout the outer
steps the same strict nonincident bounds apply.

This proves attainability with $2+2(F-1)+1=2F+1$ positive calls.
The seed qualification matters: for example, with the same initial
attack a first seed $T_d$ increases only that sink. A second call
cannot finish the initial gap since the untouched pair $S_0,T_0$
would need increment ratio $(u+\varepsilon)/u$ strictly between
one and $\rho$. Thus not all seed choices attain the minimum.

## Regression check

Run `node verify.js` for 4,097 moves in dimensions 2 through 10.
Integer ticks and Bellman–Ford labels in log-slope units check
endpoint preferences, loads, seed directions and stopping events.
This checks the specified endpoint-row schedule, not all runs or
an independent min-cost solver. The general result is an analytic
proof, not a Lean formalization.
