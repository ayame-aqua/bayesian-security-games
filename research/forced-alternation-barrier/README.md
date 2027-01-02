# A crossing-reuse obstruction to interim lower bounds

This note limits a **proof method**, not the complexity of arbitrary
defender tables. It explains why adjusting the priors, switches or test
spacing in the alternating-line example of
[the defender-only note](https://github.com/ayame-aqua/bayesian-security-games/blob/2a49ef252fef41c53feb9a09458bd5f668a93de9/research/defender-type-packing/README.md)
cannot remove the remaining square-root logarithmic gap.

## Statement

There are two targets, defender gains $w_1,w_2>0$, attack utilities
$a_{it}-b_{it}c_t$ with $0\le b_{it}\le1$, and arbitrary finite priors
$\pi_i$. Write $r=c_1+c_2\in[0,2]$ with $c_t\in[0,1]$. A coverage
qualifies at $r$ if some attack has both defender regret and **every**
type's conditional regret at most $\eta$, where $0<\eta\le1$.

Compare the first coverage to $f(r)$, with both $f(r)$ and $r-f(r)$
feasible and nondecreasing. It suffices to impose this at the tests.
At a forced test every qualifying first coverage is strictly above
$f(r)$, or every one strictly below it.

**Theorem.** Suppose there are $2n$ increasing tests with alternating
forced sides. Pair consecutive tests into disjoint intervals $I_j$.
In a pair, say type $i$ crosses if at both ends it strictly prefers the
site whose coverage is forced upward relative to the comparator.
Let $B$ be the maximum number of such pairs for any positive-prior type.
Then
$$
\eta n\log(2n)\le C B .
$$
In particular a single affine comparator permits only
$O(1/(\eta\log(2/\eta)))$ tests. This order is attained by the
equal-prior alternating construction in the linked note (at type norm
infinity its tolerance is $1/(1024 N H_N)$, $H_N$ the harmonic sum).
The same upper bound holds for any convex or concave comparator:
the utility difference is affine minus $(b_{i1}+b_{i2}) f$, so each
type can change strict sign at most twice. A comparator with $s$
affine pieces gives $B\le s$ for continuous piecewise affine $f$,
by counting sign reversals. An odd final test may be dropped.

In fact high reuse must occur **on many pairs**, not merely for one
exceptional type. Define $k_i$ to be type $i$'s crossing count, $C_j$
the set crossing pair $j$, and
$$
M_j=\sum_{i\in C_j}\pi_i,\qquad
W_j=\sum_{i\in C_j}\pi_i/k_i,\qquad b_j^*=M_j/W_j.
$$
Each $b_j^*$ is the prior-weighted harmonic mean of the reuse counts
inside that pair. For every subset $S$ of $s\ge1$ pairs,
$$
\sum_{j\in S} b_j^*\ \ge\ c\eta s^2\log(2s).
$$
Thus at least half the pairs have $b_j^*\gtrsim\eta n\log(2n)$
(apply the bound to the smallest half, rounding up). A template trying
to reach order $1/(\eta\sqrt{\log(2/\eta)})$ tests must attain at least
order $\sqrt{\log(2/\eta)}$ effective reuse on that scale.

## Proof

**Capacity at one test.** Put $\alpha_1=w_2/(w_1+w_2)$ and
$\alpha_2=1-\alpha_1$. These aggregate attack masses equalize defender
scores. At a test let $t$ be the site forced upward and $P$ the types
strictly preferring $t$ at the comparison coverage. Write $d_i$ for
the absolute utility difference there. Then
$$
E=\pi(P)-\alpha_t >
A=\sum_{i\in P}\pi_i\min(1,\eta/d_i).
$$
Indeed the possible aggregate mass on a site ranges over an interval:
its minimum is the strict preference mass less this capacity, and its
maximum is one minus the other site's minimum. This follows by mixing
each row independently, including unrestricted ties. If the balance
point belongs to that interval, comparison itself qualifies. Otherwise
one site's minimum exceeds its balance mass. This site must be $t$:
as its coverage decreases at fixed budget its preference advantage
can only increase, so at every lower coverage its strict best-response
mass exceeds balance. No exact equilibrium could cover it strictly
less, since the defender could transfer coverage toward it. Exact
equilibria exist by the finite game on the feasible segment endpoints
and pure type-contingent plans, choosing best replies for zero-prior
types. A forced decrease would contradict such an equilibrium.

**Opposite endpoints.** For pair $j$ let $P^-,P^+$ be its two preferred
sets, $C_j=P^-\cap P^+$ and $Z_j$ the types in neither. Adding the
two inequalities and using $\alpha_1+\alpha_2=1$ gives
$$
A^-+A^+<E^-+E^+=M_j-\pi(Z_j).
$$
Thus $M_j>0$. At the tests every type's signed utility difference
is 1-Lipschitz in budget: each coverage rises by at most the budget
increment, and its two utility changes have the same weak sign.
Hence a crossing type has magnitude at most $h_j=|I_j|$ at either
endpoint. Necessarily $h_j>\eta$, else the crossing types alone
would supply at least $2M_j$ in capacity.

**Fractional charging.** Let $D_{jl}$ be the length of the hull of
$I_j,I_l$, including $D_{jj}=h_j$. Charge type $i$ at pair $j$ by
$$
Q_{ij}=\sum_{l:i\in C_l}\frac{\eta}{k_i D_{jl}},
$$
zero for no crossings. It is at most $\eta/h_j$. At either endpoint
of pair $j$ the magnitude of its gap is at most $D_{jl}$ whenever
it crosses pair $l$: one of the two signs there opposes its present
sign, or the present gap is zero. Thus **each** membership in
$P^-,P^+$ supplies at least $Q_{ij}$ in conditional capacity.
For a double membership the second copy supplies at least
$\eta/h_j$; for no membership the missing charge costs at most
$\eta/h_j$. Summing over types proves
$$
A^-+A^+\ge \eta\sum_l W_l/D_{jl}
+(\eta/h_j)(M_j-\pi(Z_j)).
$$
The correction is positive. In particular
$M_j>\eta\sum_l W_l/D_{jl}$. This step does not assume that comparisons
are affine or that a type crossing elsewhere still has a specific sign.

**Packing.** Divide by $W_j$ and restrict both indices to $S$.
Pair reciprocal ratios by AM-GM to obtain
$$
\sum_{j\in S} b_j^*\ge\eta\sum_{j,l\in S}1/D_{jl}.
$$
Renumber the selected pairs in increasing order. The diagonal gives
at least $s^2/2$ before multiplication by $\eta$. At index distance
$1\le k\le s/2$ the hulls overlap at most $k+1$ times almost everywhere
in $[0,2]$. Their lengths therefore sum to at most $2(k+1)$.
Cauchy-Schwarz gives a reciprocal sum at least
$(s-k)^2/(2(k+1))$. Summing yields the subset inequality. Since
$b_j^*\le B$, the theorem follows.

The argument concerns forced sides against **one comparator**.
It does not bound the number of distinct local comparisons needed
to describe the feasible coverage correspondence. In particular it
does not establish a new upper bound for general defender storage.

This is an analytic proof, not a Lean formalization. Run **node check.js**
to check the per-type charge inequality on integer Lipschitz gap paths
(including ties and repeated crossings) and the hull overlap bound.

