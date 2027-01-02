# Exponential Path-Following and Central-Path Lower Bounds for Bayesian Simple Security Games

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24898559.svg)](https://doi.org/10.5281/zenodo.24898559)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.33.1-blue?logo=lean&logoColor=white)](https://lean-lang.org/)
[![Sorries](https://img.shields.io/badge/sorry-0-brightgreen)](#overview)
[![CI](https://github.com/ayame-aqua/bayesian-security-games/actions/workflows/ci.yml/badge.svg)](https://github.com/ayame-aqua/bayesian-security-games/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-yellow.svg)](LICENSE)

Companion repository for the paper:

> **Exponential Path-Following and Central-Path Lower Bounds for Bayesian Simple Security Games**
> Lewis Tang (Independent Researcher), December 2026

## Overview

The paper studies the cost of following equilibrium paths in [Conitzer's Bayesian simple security games](https://arxiv.org/abs/2610.08796). A direct solver can skip intermediate states. See [Kintali's discrete algorithm](https://shivakintali.github.io/papers/SecurityGames.pdf) and the [Lean formalization via reduction R3](https://lefttosolve.com/p/Arxiv.2610.08796.exists_isPolyTime_bayesNash). The latter reports an accepted proof of the formal statement with statement review pending.

### Scope of this revision

- Corollary 4.4 proves at least $2^d+1$ successful budget increases for Algorithm 3 of [Li, Conitzer and Korzhyk](https://arxiv.org/abs/1602.01896) on $G_d$ with final budget $m-1$. Table 2 measures a separate two-phase method with only the priors perturbed. Algorithm 1 in Section 3 also perturbs intercepts to separate simultaneous saturations. Continuous paths may pause at a switch to rebalance attacks.
- Theorems 4.7–4.8 characterize the equilibrium sets at and between switches on the checkpoint interval. For $F=2^d$, the minimum number of affine pieces for a single-valued selection is given below. Every interval counts, including singletons. The exact attack necessarily jumps.

| Output | Checkpoint interval $I$ | Budget range $J=[0,m-1]$ |
| --- | ---: | ---: |
| Joint profile, attacks or just $x_{\mathrm{byp},T_d}$ | $F+1$ | $F+1$ |
| Coverage or just site $S_1$ | $F/2$ | $F/2+1$ |

- The coverage row remains sharp for pointwise maximum regret at most $\sigma/256$, where $\sigma=\varepsilon/(5F-3)$. For the joint profile, coverage alone and attacks alone, Theorem 4.9 and Proposition A.1 give matching orders $\Theta(1+F/\sqrt{1+\eta/\sigma})$ for uniform and normalized $L^p$ regret, including mean regret. Every fixed positive tolerance eventually allows one piece on this family. The error is the larger of defender regret and ex ante attacker regret.
- Appendix A also gives the exact cost of a fixed-attack chord with prescribed reference endpoints and exact loads, and a width–depth bound for the single coverage output $c_{S_2}$. Figure 2 illustrates the distinct roles of a continuous path and a budget-indexed selection.
- Corollary 2.3 gives a sufficient generic condition for unique coverage at a positive multiplier. Saturation at zero admits a continuum of equilibrium coverages even under small perturbations.
- Theorem 4.3 uses integer transportation margins to obtain exact changes of support at successive budgets. Theorem 5.1 permits overlapping budget intervals and bounds the denominator separately after the outer search.
- On the coupled game, strategy tracking uses a constant absolute tolerance below 0.49. Coverage tracking requires an error below $2^{-d-7}$. The argument after Corollary 7.8 extends both bounds to piecewise polynomial predictors of polynomially bounded degree.
- The explicit tables use $\Theta(m^3)$ bits in both families. The exponential bound in the number of targets is superpolynomial in this input length. Earlier releases are available via the DOI above.

### Contents
- [Current manuscript (PDF)](bayesian_security_games.pdf), [LaTeX source](main.tex) and [independent review in Chinese](REVIEW.md).
- `BayesianSecurityGames.lean`: Standalone Lean 4 (`v4.33.1`, Mathlib) formalization verifying **22 declarations** with zero `sorry`, zero warnings, auto-implicits disabled, and standard axioms only (`[propext, Classical.choice, Quot.sound]`):
  - **Part I — Game, homotopy and doubling-network results (over arbitrary linearly ordered fields `F`, covering both `ℚ` and `ℝ`, plus real continuous IVT):**
    - `lambda_monotonicity` (Theorem 2.2; plus auxiliary corollary `lambda_budget_antitone` for Corollary 2.3)
    - `cycle_entering_rate_iff_contracting`, `perturbed_prior_tie_break`, & `cycle_potential_strict_decrease` (Theorem 3.1)
    - `expGame_single_perturbed_slope`, `expGame_exact_BNE`, `expGame_strictly_increasing_budget`, `expGame_budget_lt_m_sub_one`, `expGame_budget_split_mid`, & `expGame_base_type_flips` (Theorem 4.2, for all `d : ℕ`, including bidirectional midpoint split around `r_mid = d + 1`)
    - `expGame_all_BNE_flip` & `expGame_continuous_homotopy_flips` (**Theorem 4.3**: branch-selection-free checkpoint proximity and real IVT checkpoint order)
    - `dPot_stage1_mod4` (Theorem 7.7 stage-1 mod-4 potential alternation)
  - **Part II — Central-Path Linear-Algebraic, Variational & Arc-Tracking Building Blocks (over `ℝ`):**
    - `mMatrix_injective`, `mMatrix_L1_accretive`, & `gain2Chain_pStar_witness` (Theorem 6.1)
    - `logBarrier_convex_subgradient` & `algLCP_variational_gap` (Lemma 7.3 for both entropic/logit and standard algebraic LCP barriers)
    - `central_path_TV_from_alternation`, `ipm_piecewise_linear_lower_bound`, `ipm_c_space_lower_bound`, & `ipm_c_space_softmax_scaled_lower_bound` (Theorems 7.4 & 7.7 / Corollaries 7.5 & 7.8)

### Budget tracking in Lean

[BayesianTracking.lean](BayesianTracking.lean) imports the original game definitions. Its 39 additional dependency checks bring the total to 61 audited declarations, including intermediate lemmas. The game-specific results quantify over arbitrary dimension with the hypotheses in the paper.

| Result | Main declarations | Scope |
| --- | --- | --- |
| Corollary 4.4 | `FixedAttackMove.intermediate`, `expGame_fixed_attack_moves` | At least $2^d+1$ moves covering $J$ from equilibrium endpoints and the marginal-gain rule. Checking the published algorithm against these hypotheses and establishing termination uses the paper proof. |
| Lemmas 4.5–4.6 | `expGame_budget_grid`, `expGame_cell_bne`, `expGame_tail_endpoints`, `expGame_track_interior_full`, `reverse_regret` | Equilibria throughout each checkpoint cell, both roundings at ties, endpoint equilibria, interiority, load control and reverse regret. |
| Theorem 4.7 | `expGame_switch_segment`, `expGame_switch_split`, `expGame_switch_rigidity`, `expGame_bypass_plateau` | All neighboring mixtures at a switch, unique switch coverage, ordered sink coverage and the forced bypass probability off switches. The complete classification of other attack rows uses a circulation argument on paper. |
| Theorem 4.8 | `expGame_attack_piece_bound`, `expGame_joint_minimum`, `expGame_scalar_regret_bounds` | Exact joint minimum $F+1$ for every domain between $I$ and $J$, including the upper construction. The same lower bound holds for the bypass output alone. The lower bounds for $c_{S_1}$ with arbitrary completions and regret at most $\sigma/256$ are $F/2$ on $I$ and $F/2+1$ on $J$. Attainment for coverage alone is analytical. |
| Theorem 4.9 | `expGame_chord_feasible`, `expGame_chord_regret`, `tracking_mean_count` | Unit defender gains, interpolated budget and the bound $2\sigma h^2u(1-u)$ on attack regret. The finite count $N\le4P$ assumes alternating good samples and per-window cost bounds. The passage from integrated regret to samples and the full matching rates remain paper proofs. |

### Other proof boundaries

The original module proves the $1/4$ checkpoint estimate and ordered visits in Theorem 4.3. Exact purification uses transportation integrality on paper. Other paper arguments include positive-threshold uniqueness, joint perturbation, finite termination and LP recovery, the polynomial-time algorithms, global existence and smoothness of the central paths, estimates producing alternation, the polynomial predictor extension and Appendix A. Section 8 distinguishes these from the formalized implications.

### Scripts

- `scripts/verify_degeneracies.py` reproduces failure with prior perturbation alone, tests the intercept perturbation on that example, verifies a recovery witness and checks a zero slope. The general recovery LP remains a paper argument.

- `scripts/verify_budget_tracking.py` checks the literal games for $2\le d\le8$ using exact rational arithmetic. It checks all target utilities and loads, switch mixtures, dyadic chords, the fixed-attack minimax construction, signed offsets and both tails. A separate grid checks the divergence penalty on 243 box flows.
- `scripts/verify_tracking_windows.py` checks 235,507 dyadic window samples through $d=14$ and 8,188 switch paths and 106,455 link cases through $d=12$, including ties. Both new scripts use only the Python standard library (3.10+). Run with assertions enabled.
The scripts distinguish the literal theorem instances from the smaller numerical variants. Install NumPy and mpmath for the numerical tests. The bisection tests use only the Python standard library.

- `scripts/verify_interval_bisection.py` covers overlapping intervals, both monotonicity directions, a nondyadic jump, a plateau and rational reconstruction.
- `scripts/verify_exact_rational_Gd.py`: Exact `fractions.Fraction` verifier for literal $G_d$ ($C_{\mathrm{byp}} = -2^d$, $D = 2^{d+2}$, $\varepsilon = \frac{1}{32 m \cdot 2^d D^2}$, exact zero-cost edges, $d = 1 \dots 8$, certifying all $2^d + 1$ rational equilibria at $\lambda = 1$ and the midpoint split around $r = d + 1$, Table 2).
- `scripts/verify_exp_security_game.py`: Historical exact rational two-phase run with prior perturbation only on literal $G_d$ ($d = 1 \dots 8$) at both $r = d + 1$ and $r = m - 1$, checking the implemented invariants on these instances (Table 2).
- `scripts/verify_polytime_rank1_plus_col.py` checks exact rational equilibria for $G_d$ at the midpoint for $1\le d\le 6$. Its fixed iteration limits are instance-specific. The general denominator and degeneracy arguments are in Theorem 5.1.
- `scripts/test_true_norm_ipm.py`: Comparison of the prior-only experiment and adaptive M-matrix log-barrier IPM on literal $G_d$ ($d = 1 \dots 9$) at both $r = d + 1$ and $r = m - 1$ (Table 3).
- `scripts/certify_exact_theorem74.py`: 60-digit `mpmath` verification of all $2^d + 1$ alternating checkpoints along the **entropic/logit central path** on the **literal** Section 7.1 game $H_d^{\mathrm{bud}}$ ($a_{\mathrm{non}} = -2^{4d+32}$, $M = 2d+14$, $m = 16d+60$, $k = 18d+61$, $r = 8d+30$, Table 4 Panel A).
- `scripts/certify_alg_lcp_central_path.py`: 60-digit `mpmath` verification of all $2^d + 1$ alternating checkpoints along the **standard algebraic primal–dual LCP log-barrier central path** ($x_{\theta,t} s_{\theta,t} = \eta$) on the **exact same literal** $H_d^{\mathrm{bud}}$ instance (Table 4 Panel B), plus float64 compact scaling verification.
- `scripts/certify_Hd_theorem6.py`: Float64 scaling verification of all $2^d + 1$ alternating central-path points on the compact integer-budget variant ($d = 1 \dots 7$, up to $129$ points, Table 4 Panel C).
- `scripts/generate_oscillation_plot_data.py`: High-resolution central-path trajectory tracer generating `scripts/oscillation_plot_coords.tex` for Figure 4 ($d = 3$, 169 verified points).
- `scripts/benchmark_ipm_on_Hd.py`: Direct benchmark of the Table-3 adaptive predictor-corrector M-matrix IPM on the compact $H_d^{\mathrm{bud}}$ sweep window, reporting observed outer steps and tangent stiffness (Remark 7.9, Table 5).

## Verification

### Manuscript

From the repository root run `tectonic main.tex`. The TikZ figures use the checked-in coordinate data under `scripts/`.

### Lean 4
```bash
lake exe cache get
lake build
lake env python scripts/check_lean_axioms.py
```

The audit compiles the base module into a temporary directory and imports that freshly built module for the tracking proofs. It checks for warnings, unfinished proofs and nonstandard dependencies. The accepted dependency set is `propext`, `Classical.choice` and `Quot.sound`.

### Python Exact Rational & Central-Path Checks
```bash
python scripts/verify_degeneracies.py
python scripts/verify_interval_bisection.py
python scripts/verify_exact_rational_Gd.py
python scripts/verify_budget_tracking.py
python scripts/verify_tracking_windows.py
python scripts/verify_exp_security_game.py
python scripts/verify_polytime_rank1_plus_col.py
python scripts/test_true_norm_ipm.py
python scripts/certify_exact_theorem74.py
python scripts/certify_alg_lcp_central_path.py
python scripts/certify_Hd_theorem6.py
python scripts/benchmark_ipm_on_Hd.py
```

## License
Apache-2.0
