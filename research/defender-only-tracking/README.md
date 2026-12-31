# The defender alone has exponential tracking complexity

Analytic research supplement for the family $G_d$, not a Lean formalization.
See the [game and checkpoint construction](https://github.com/ayame-aqua/bayesian-security-games/blob/db744832ee2d24b4305608b8b1532dc03236d4b3/main.tex#L340-L437)
and the [precision note, §§1–5a](https://github.com/ayame-aqua/bayesian-security-games/blob/db58aa7e33d84bdecd4a671ab76f86a78328cba2/research/budget-precision-law/README.md).
We use its notation, elementary interior estimate and constructive upper bounds,
**not** its attack-coordinate oscillation lower bound.

## Theorem

Write $d\ge2$, $F=2^d$, $m=2d+2$, $D=4F$, $W=5F-3$,
$\varepsilon=1/(32mFD^2)$ and $\sigma=\varepsilon/W$.
On either the checkpoint interval I or the entire sweep $J=[0,m-1]$,
count only affine pieces of the **coverage** vector as a function of budget.
Allow jumps, and allow an arbitrary attack witness at every budget, with
no restriction on its complexity or continuity. The error is the larger
of defender regret and ex ante attacker regret, measured pointwise
uniformly or in normalized $L^p$, $1\le p\le\infty$ (use measurable
errors). Equivalently one may minimize this maximum over attack witnesses
at each budget, by compactness and continuity. Then the minimum count is
$$
 P_D(\eta)=\Theta\left(1+\frac{F}{\sqrt{1+\eta/\sigma}}\right)
$$
with absolute constants. The same law holds with **continuous coverage**,
even at zero error. At high accuracy one fixed site suffices: on I,
if $\eta\le\sigma/16384$, the source of the capacity-four stage
alone requires at least $F/16$ affine pieces, even for mean error.
On J the same assertion holds for $\eta\le\sigma/32768$.

This concerns any coverage admitting approximate equilibrium witnesses,
not coverage against one preassigned attacker, nor computation at one
budget. In particular the scalar lower bound does not assume the
reference selection is unique.

## 1. Reverse comparison

Parameterize I by $0\le t\le F$. With
$z_i(t)=\operatorname{dist}(t,2^{i+1}\mathbb Z)$, the reference profile
from §4 of the precision note has
$$
 r=m/4+m(2/D+\varepsilon)t,\qquad
 c^*_{S_i,T_i}=r/m\ \pm\ \varepsilon z_i(t).
$$
The attack $x^*$ uses the nearest integer n to t (either at ties),
loads q, and bypass sink fraction $(F-n)/F$. In particular
$c^*_{T_d}=(2t+F)/D$. Let $(c,x)$ be any feasible profile at this
budget, loads A, maximum regret e. Fix a dyadic $1\le h\le F/4$ and assume
$e\le\sigma h^2/256$.

For clarity, the interior argument works unchanged at real t. A
maximum-score site v has $A_v\ge q_v\ge1/W$ because the q-average
score is one. Playing any site u loses at least
$c_u-\min c-6\varepsilon D$ by the intercept and slope ranges.
Thus $c_v\le\min c+6\varepsilon D+We<7/8$.
From a most-covered site ($c_u\ge1/4$) we can transfer $1/8$ to v
if distinct, so its score is at least $1-8e\ge1/2$. Its load is at
least $1/(2W)$. Hence the coverage diameter is at most
$6\varepsilon D+2We<1/32$. All sites lie in $[1/8,7/8]$ since
the mean lies in $[1/4,13/16]$. A transfer between extreme scores gives
$\|A-q\|_1\le8e$. Comparing diameters at equal means gives
$\|c-c^*\|_\infty\le M=12\varepsilon D+2We$.

The key is to bound the regret of the **reference attacks at the
candidate coverage**. Write U for all attacker utilities and use
prior-weighted inner products. Then
$$
 R_A(c,x^*)+R_A(c^*,x)
 =R_A(c,x)+\langle x-x^*,U(c)-U(c^*)\rangle .
$$
Indeed the reference profile has zero regret. Common unit slopes
contribute at most $8e$ by the load estimate; only the bypass sink
has extra slope, contributing at most $(F/W)\varepsilon D M$.
Dropping the nonnegative second term on the left gives
$$
 B:=R_A(c,x^*)/\sigma\le 9e/\sigma+FD M<h^2/10,\qquad DM<1/50 .
$$
Here $12F\varepsilon D^2=3/(8m)\le1/16$ and
$2FDWe\le h^2/(4096mD)$; for the last inequality use
$DM\le 3/(8mF)+2D\varepsilon F^2/256$.

## 2. A connected set of split types pins the coverage

Take windows $|t-(4k+1)h|\le h/8$, $0\le k<F/(4h)$.
The rounded n differs from the center by at most $h/4$
(for $h=1,2$ it equals the center; for $h\ge4$ add $1/2$).
The bypass puts at least $3h/4$ raw mass on each endpoint.
At each stage of capacity $2a\ge4h$, the reference flow value
$z_i(n)$ is at distance at least $3h/4$ from $0,a,2a$:
folding preserves distance to multiples of a, and a is a multiple
of $2h$. Below a both zero-cost links are split, above a both
costly links are split. In either case each selected link type puts
at least $3h/4$ raw mass on **each** endpoint. These two links
match the parent terminal pair to its child pair. Together with
the bypass they form a tree on all terminal pairs of capacities
at least $2h$.

Set $\delta_v=(c_v-c_v^*)/\varepsilon$. Each selected ordinary
link is indifferent at the reference profile. Its contribution
to B is at least $(3h/4)|\delta_u-\delta_v|$ because the worse
endpoint loses at least the endpoint utility difference. The same
holds on the bypass with the difference replaced by
$\delta_{S_d}-\delta_{T_d}-D(c_{T_d}-c^*_{T_d})$.
Sum along any simple tree path, charging each type only once:
$$
 \operatorname{diam}_{\rm tree}\delta
 \le 4B/(3h)+DM < h/6.
$$
There is no depth factor. For $2^i=4h$, $z_i(t)$ is within $h/8$
of h for even k and of $3h$ for odd k. Therefore
$$
 (c_{S_i}-c_{T_i})/(2\varepsilon)-2h
$$
has strictly alternating signs, negative first. This observable
uses no attack coordinates.

## 3. One fixed site at the finest scale

For $h=1$ the tree misses just the base pair. Let $\mu$ be the mean
of $\delta$ on the tree. Each tree deviation differs from $\mu$
by less than $1/6$. The rounded n is odd, so stage one has flow
one. Both zero-cost links are saturated and the base edge is
saturated. Each selected head has one unit of raw mass. By $B<1/10$,
$$
 c_{S_0}\le c_{S_1}+\varepsilon/10,\quad
 c_{T_0}\ge c_{T_1}-\varepsilon/10,\quad
 c_{S_0}\ge c_{T_0}+9\varepsilon/10 .
$$
Since $z_1(t)\le9/8$, both base coverages differ from
$r/m+\varepsilon\mu$ by at most $7\varepsilon/5$.
The reference base pair sums to $2r/m$ and $\sum_v\delta_v=0$,
so $m|\mu|\le14/5$. In particular
$|\delta_{S_2}|<1/6+14/(5m)<7/8$.
Hence **the single scalar** $c_{S_2}-r/m-2\varepsilon$ already
alternates strictly on the good parts of the windows.

## 4. Counting and matching

Take the least dyadic $h\ge\max(1,128\sqrt{\eta/\sigma})$.
If $h>F/4$, the right side of the theorem is bounded by an absolute
constant and one piece suffices for the lower bound argument.
Otherwise there are $K=F/(4h)$ disjoint windows of length $h/4$.
The normalized mean error in t is at most $\eta$ by the affine
budget formula and the norm inequality. A window with no point
of error at most $\sigma h^2/256$ costs at least $\sigma h^3/1024$
in the integral. Thus at most $K/4$ windows are bad.
Deleting b signs loses at most $2b$ transitions, leaving at least
$K-1-2b$ changes in the ordered good samples. P affine pieces can
realize at most $2P-1$ changes, including jumps, so $P\ge K/4$.
For $h=1$ this argument applies to the single site of §3.
Restriction from J to I costs at most a factor two in normalized
error since $|I|\ge m/2$.

For the upper bound project the full-profile constructions of
§§4–5a of the precision note. Coverage stays continuous even when
nearest-integer attacks jump; for coarser tolerances use the
checkpoint chords, and attach the two exact tails. The resulting
count matches the lower bound. This proves the theorem.

## 5. A scalar depth separation

As a consequence, even a univariate ReLU network outputting only
$c_{S_2}$, provided its output admits completion to such profiles
on I with mean error at most $\sigma/16384$, must satisfy
$$
 \prod_{\ell=1}^L(1+w_\ell)\ge F/16
$$
for hidden widths $w_\ell$ and affine readout. Indeed, on each old
affine interval the next layer's preactivations create at most
$w_\ell$ new cuts. Thus fixed depth requires exponential width.
Conversely a width-two network with $O(d)$ hidden layers realizes
the reference scalar exactly on I: compute t affinely, then iterate
$z\mapsto z-2\max(0,z-a)$ for capacities $2a$ from F down to
8, starting at z=t. Pass the original budget directly to the
readout by an affine skip; **without** a skip use width three,
carrying the nonnegative budget in the extra channel. Each fold
uses $\max(0,z)$ and $\max(0,z-a)$, with the difference formed
in the next affine map. Return $r/m+\varepsilon z_2(t)$.
This is a separation for a scalar equilibrium component, not a
claim about representing discontinuous attack selections.

### 5.1. Matching width and size at every depth

In fact arbitrary positive integer widths suffice with a budget-to-output
skip whenever
$$
 \prod_{\ell=1}^L w_\ell\ge F/4.
$$
Without a skip it suffices that $\prod_\ell(w_\ell-1)\ge F/4$ with
each width at least two. Neither condition requires powers of two.

**Construction.** Take integer radices $k_\ell$ equal to the available
widths (reserve one channel per layer for r if necessary). Pad the
initial domain to $M_0=4\prod_\ell k_\ell\ge F$, and put
$M_\ell=M_{\ell-1}/k_\ell$. On $[0,ka]$ the map
$$
 T_{k,a}(z)=[z]_+ + 2\sum_{j=1}^{k-1}(-1)^j[z-ja]_+
 =\operatorname{dist}(z,2a\mathbb Z)
$$
has range $[0,a]$: it starts at zero and its slopes alternate between
one and minus one. It uses k ReLUs with the linear combination absorbed
in the next affine map or final readout. Starting at t, apply
$T_{k_\ell,M_\ell}$ in order. For $b/a$ integral, folding first
modulo $2b$ changes the input only by a sign and a multiple of $2a$,
so it does not change the distance to $2a\mathbb Z$. Thus the last
output is exactly $\operatorname{dist}(t,8\mathbb Z)=z_2(t)$,
since $M_L=4$. Padding avoids any divisibility constraint on F.
The readout adds $r/m$ to $\varepsilon z_2(t)$ as before.

**Optimal orders.** For exactly L nonempty hidden layers, put
$u=(F/4)^{1/L}$. Equal radices $\lceil u\rceil$ give maximum width
at most $\lceil u\rceil+1$ even without a skip. Conversely, by the
piece lower bound and AM–GM the average width is at least
$\max(1,(F/16)^{1/L}-1)\ge u/8$. Hence both minimum maximum width
and minimum total hidden units have matching orders, respectively
$$
 \Theta(2^{d/L})\qquad\text{and}\qquad\Theta(L\,2^{d/L}).
$$
The constants are uniform in depth. These bounds sandwich even the
minimum over all scalar selections admitting the stated mean error:
the lower bound allows arbitrary witnesses, while the upper bound
computes one exact selection. In particular optimizing over depth
gives $\Theta(d)$ hidden units (use $1+w\le 2^w$ for the lower
bound as d grows). This counts units, not nonzero weights or bits.
For a fixed depth a small description of the game therefore need not
give a small shallow network for even this one defender output.

## Reproduction

Run `python3 verify.py 14` in this directory (standard library, assertions on).
Expected: 235507 window samples including both nearest-integer choices
at ties. The checks use eighth-index grids in dimensions 2 through 14
and test the constants, split masses, reduced costs, tree connectivity
and finest-scale bounds. They are regression tests, not a substitute
for the proof over arbitrary real budgets and strategies.
