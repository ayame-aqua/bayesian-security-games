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

This repository provides the full LaTeX manuscript, compiled PDF, machine-checked Lean 4 formalization, and exact rational / numerical verification scripts addressing Conitzer's open problem on computing Bayes–Nash equilibria in Bayesian simple security games (`arXiv:2610.08796`).

### Contents
- `main.tex` / `bayesian_security_games.pdf`: Complete manuscript (Theorems 2.2, 3.1, 4.2, 4.3, 5.1, 6.1, 7.4, 7.7, Corollaries 7.5 & 7.8, TikZ figures, Tables 1–4, Related Work, and Lean 4 verification map).
- `BayesianSecurityGames.lean`: Standalone Lean 4 (`v4.33.1`, Mathlib) formalization verifying 17 core theorems and lemmas with zero `sorry`, zero warnings, auto-implicits disabled, and standard axioms only (`[propext, Classical.choice, Quot.sound]`):
  - `lambda_monotonicity` & `lambda_budget_antitone` (Theorem 2.2 / Corollary 2.3)
  - `cycle_potential_strict_decrease` (Theorem 3.1)
  - `expGame_exact_BNE`, `expGame_strictly_increasing_budget`, `expGame_budget_lt_m_sub_one`, `expGame_base_type_flips`, `expGame_single_perturbed_slope` (Theorem 4.2, for all `d : ℕ`, with `0 < r_j < m - 1` for `d ≥ 2`)
  - `expGame_all_BNE_flip` (**Theorem 4.3**: branch-selection-free budget-continuation lower bound — for every `d : ℕ`, every `j ≤ 2^d`, and *every* BNE `(c, x)` of `G_d` at budget `r_j`, `IsLambdaBNE (expGame d) 1 c x`, `∀ v, 0 < c v ∧ c v < 1`, and `|x 0 1 - (j mod 2)| ≤ 1/4`)
  - `mMatrix_L1_accretive`, `mMatrix_injective`, `gain2Chain_pStar_witness` (Theorem 6.1)
  - `logBarrier_convex_subgradient` (Lemma 7.3) & `dPot_stage1_mod4` (Theorem 7.7)
  - `central_path_TV_from_alternation`, `ipm_piecewise_linear_lower_bound`, `ipm_c_space_lower_bound`, & `ipm_c_space_softmax_scaled_lower_bound` (Theorems 7.4 & 7.7 / **Corollaries 7.5 & 7.8**: non-skipping strategy-space and softmax-scaled coverage-space central-path IPM iteration lower bounds, without assuming checkpoint landing)

### Precise Verification Scope
- **End-to-end machine-verified in Lean 4 (for all `d : ℕ`)**: Global $\lambda$-monotonicity (Theorem 2.2), cycle potential strict decrease (Theorem 3.1), exact rational equilibrium family and budget bounds on $G_d$ (Theorem 4.2), the complete branch-selection-free budget-continuation support-flip lower bound (Theorem 4.3 — formalized over $\mathbb{Q}$ to directly certify the exact rational entries and equilibria of $G_d$, using only ordered-field axioms valid verbatim over $\mathbb{R}$), M-matrix $L_1$-accretivity / nonsingularity / exponential $P_*(\kappa)$ witness (Theorem 6.1(1,2,4)), convex log-barrier subgradient inequality (Lemma 7.3), stage-1 mod-4 potential law (`dPot_stage1_mod4`, Theorem 7.7), and the alternation-to-TV and non-skipping strategy-space and softmax-scaled coverage-space IPM iteration lower bounds (Theorems 7.4 & 7.7 / Corollaries 7.5 & 7.8).
- **Analytically proved in manuscript (not in Lean 4)**: The exact polynomial-time algorithms of Theorem 5.1 (Section 5), the Implicit Function Theorem smoothness step of Theorem 6.1(1), and the continuous IVT chain-sweep proof of Lemmas 7.1–7.2 (Sections 6–7 of `main.tex`, corroborated by 60-digit floating-point numerical verification in Table 3 via `scripts/certify_exact_theorem74.py` and float64 scaling in `scripts/certify_Hd_theorem6.py`).

### Scripts
- `scripts/verify_exact_rational_Gd.py`: Exact `fractions.Fraction` verifier for $G_d$ ($C_{\mathrm{byp}} = -2^d$, $\varepsilon = \frac{1}{32 m \cdot 2^d D^2}$, $d = 1 \dots 8$, all $2^d + 1$ rational equilibria at $\lambda = 1$).
- `scripts/verify_exp_security_game.py`: Standalone two-phase $\lambda$-homotopy pivot verifier on $G_d$ ($d = 1 \dots 8$, with $10^{-3}$ zero-cost tie-breaking at $c = 0$).
- `scripts/test_true_norm_ipm.py`: Standalone adaptive M-matrix log-barrier IPM vs. $\lambda$-homotopy head-to-head on $G_d$ ($d = 1 \dots 9$) and random extreme-slope games.
- `scripts/certify_exact_theorem74.py`: 60-digit floating-point (`mpmath`) numerical verification of all $2^d + 1$ alternating central-path points on the **literal Theorem 7.4 instance** ($M = 2d+14$, $K_{\mathrm{sl}} = 3 m_{\mathrm{non}}$, $m = 16d+60$, $k = 18d+61$, $r = 8d+30$), reporting un-truncated full-system residuals.
- `scripts/certify_Hd_theorem6.py`: Float64 scaling verification of all $2^d + 1$ alternating central-path points on the compact integer-budget variant ($M = \lfloor(3d+11)/2\rfloor$, $K_{\mathrm{sl}} = 2d+6$, $d = 1 \dots 7$, up to $129$ points).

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
python scripts/certify_exact_theorem74.py
python scripts/certify_Hd_theorem6.py
```

## Citation & Permanent DOI

- **Permanent Concept DOI (always resolves to the latest released paper & formalization):** [`10.5281/zenodo.24898559`](https://doi.org/10.5281/zenodo.24898559)
- Publishing any new GitHub Release (via GitHub Releases UI, pushing a `v*` tag, or running the **Release Paper & Sync Zenodo DOI** workflow) automatically archives the updated snapshot + compiled PDF and binds `10.5281/zenodo.24898559` to the newest release.

## License
Apache-2.0
