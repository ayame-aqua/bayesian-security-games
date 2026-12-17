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

This repository provides the full LaTeX manuscript, compiled PDF, machine-checked Lean 4 formalization, and exact rational / high-precision numerical verification scripts addressing the complexity of path-following and interior-point continuation methods for Conitzer's open problem on computing Bayes–Nash equilibria in Bayesian simple security games (2015 Simons Institute; `arXiv:2610.08796`).

### Contents
- `main.tex` / `bayesian_security_games.pdf`: Complete manuscript (Theorems 2.2, 3.1, 4.2, 4.3, 5.1, 6.1, 7.4, 7.7, Corollaries 7.5 & 7.8, Figures 1–3, Tables 1–6, Related Work, and Lean 4 verification map).
- `BayesianSecurityGames.lean`: Standalone Lean 4 (`v4.33.1`, Mathlib) formalization verifying **22 declarations** with zero `sorry`, zero warnings, auto-implicits disabled, and standard axioms only (`[propext, Classical.choice, Quot.sound]`):
  - **Part I — End-to-End Game, Homotopy & Doubling-Network Theorems (over arbitrary linearly ordered fields `F`, covering both `ℚ` and `ℝ`, plus real continuous IVT):**
    - `lambda_monotonicity` (Theorem 2.2; plus auxiliary corollary `lambda_budget_antitone` for Corollary 2.3)
    - `cycle_entering_rate_iff_contracting`, `perturbed_prior_tie_break`, & `cycle_potential_strict_decrease` (Theorem 3.1)
    - `expGame_single_perturbed_slope`, `expGame_exact_BNE`, `expGame_strictly_increasing_budget`, `expGame_budget_lt_m_sub_one`, `expGame_budget_split_mid`, & `expGame_base_type_flips` (Theorem 4.2, for all `d : ℕ`, including bidirectional midpoint split around `r_mid = d + 1`)
    - `expGame_all_BNE_flip` & `expGame_continuous_homotopy_flips` (**Theorem 4.3**: branch-selection-free checkpoint proximity and real IVT checkpoint order)
    - `dPot_stage1_mod4` (Theorem 7.7 stage-1 mod-4 potential alternation)
  - **Part II — Central-Path Linear-Algebraic, Variational & Arc-Tracking Building Blocks (over `ℝ`):**
    - `mMatrix_injective`, `mMatrix_L1_accretive`, & `gain2Chain_pStar_witness` (Theorem 6.1)
    - `logBarrier_convex_subgradient` & `algLCP_variational_gap` (Lemma 7.3 for both entropic/logit and standard algebraic LCP barriers)
    - `central_path_TV_from_alternation`, `ipm_piecewise_linear_lower_bound`, `ipm_c_space_lower_bound`, & `ipm_c_space_softmax_scaled_lower_bound` (Theorems 7.4 & 7.7 / Corollaries 7.5 & 7.8)

### Precise Verification Scope
- **End-to-end machine-verified in Lean 4 (for all `d : ℕ`)**: Global $\lambda$-monotonicity over any linearly ordered field `F` (Theorem 2.2), blocking-rate cycle-contraction equivalence, geometric prior tie-breaking, and strict decrease of $\Psi$ (Theorem 3.1(1)–(2)), exact equilibrium family, budget monotonicity, and midpoint budget split on $G_d$ over `F` (Theorem 4.2), the branch-selection-free 1/4 checkpoint estimate and the real IVT checkpoint ordering over `F` and `ℝ` (Theorem 4.3), and the central-path M-matrix, variational, mod-4 potential, and pigeonhole arc-tracking building blocks listed in Part II above.
- **Analytically proved in manuscript (not in Lean 4)**: The exact polynomial-time algorithms of Theorem 5.1 (Section 5), the Brouwer fixed-point / Implicit Function Theorem global path proof of Theorem 6.1(1), and the three-module chain-sweep analytic estimates on $H_d^{\mathrm{bud}}$ in Lemmas 7.1–7.2 and Theorems 7.4 & 7.7 (independently corroborated at 60-digit precision on both the entropic/logit central path and the standard algebraic LCP central path in Table 4).

- **Added on the review branch (paper proofs, not new Lean declarations):** transportation integrality upgrades the 1/4 checkpoint estimate to exact purity and genuine support switches on G_d. Nested bisection now permits overlapping oracle intervals. Neither extension changes the two central-path constructions or claims a lower bound for arbitrary equilibrium solvers.
- **Input size:** O(m) bits is a bound per coefficient. Both constructions use Θ(m³) bits with an explicit payoff table; the lower bounds are still superpolynomial in input length.

### Scripts
All experiments run directly on the **literal** manuscript definitions of $G_d$ (Section 4.2) and $H_d^{\mathrm{bud}}$ (Section 7.1):
- `scripts/verify_exact_rational_Gd.py`: Exact `fractions.Fraction` verifier for literal $G_d$ ($C_{\mathrm{byp}} = -2^d$, $D = 2^{d+2}$, $\varepsilon = \frac{1}{32 m \cdot 2^d D^2}$, exact zero-cost edges, $d = 1 \dots 8$, certifying all $2^d + 1$ rational equilibria at $\lambda = 1$ and the midpoint split around $r = d + 1$, Table 2).
- `scripts/verify_exp_security_game.py`: Exact `fractions.Fraction` implementation of the complete Two-Phase $\lambda$-Homotopy (Algorithm 1, Phase A + Phase B with geometric prior perturbation) on literal $G_d$ ($d = 1 \dots 8$) at both $r = d + 1$ and $r = m - 1$, certifying every invariant of Theorem 3.1 (Table 2).
- `scripts/verify_polytime_rank1_plus_col.py`: Exact `fractions.Fraction` implementation of Theorem 5.1(2) (nested 1D binary search + exact min-cost flow dual oracle + continued-fraction recovery), certifying exact rational BNEs on literal $G_d$ at $r = d + 1$ in polynomial LP/MCF calls.
- `scripts/test_true_norm_ipm.py`: Head-to-head comparison of exact Algorithm 1 vs. adaptive M-matrix log-barrier IPM on literal $G_d$ ($d = 1 \dots 9$) at both $r = d + 1$ and $r = m - 1$ (Table 3).
- `scripts/certify_exact_theorem74.py`: 60-digit `mpmath` verification of all $2^d + 1$ alternating checkpoints along the **entropic/logit central path** on the **literal** Section 7.1 game $H_d^{\mathrm{bud}}$ ($a_{\mathrm{non}} = -2^{4d+32}$, $M = 2d+14$, $m = 16d+60$, $k = 18d+61$, $r = 8d+30$, Table 4 Panel A).
- `scripts/certify_alg_lcp_central_path.py`: 60-digit `mpmath` verification of all $2^d + 1$ alternating checkpoints along the **standard algebraic primal–dual LCP log-barrier central path** ($x_{\theta,t} s_{\theta,t} = \eta$) on the **exact same literal** $H_d^{\mathrm{bud}}$ instance (Table 4 Panel B), plus float64 compact scaling verification.
- `scripts/certify_Hd_theorem6.py`: Float64 scaling verification of all $2^d + 1$ alternating central-path points on the compact integer-budget variant ($d = 1 \dots 7$, up to $129$ points, Table 4 Panel C).
- `scripts/generate_oscillation_plot_data.py`: High-resolution central-path trajectory tracer generating `scripts/oscillation_plot_coords.tex` for Figure 3 ($d = 3$, 169 verified points).
- `scripts/benchmark_ipm_on_Hd.py`: Direct benchmark of the Table-3 adaptive predictor-corrector M-matrix IPM on the compact $H_d^{\mathrm{bud}}$ sweep window, empirically demonstrating exponential outer-step and tangent-stiffness growth (Remark 7.9, Table 5).

## Verification

### Lean 4
```bash
lake exe cache get
lake build BayesianSecurityGames
```
Or directly inside an existing Lean `v4.33.1` + Mathlib workspace:
```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false BayesianSecurityGames.lean
```

### Python Exact Rational & Central-Path Checks
```bash
python scripts/verify_exact_rational_Gd.py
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
