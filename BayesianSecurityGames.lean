/-
Copyright (c) 2026 Lewis Tang. All rights reserved.
Released under Apache 2.0 license.

Formal verification of structural, algorithmic, and obstruction theorems for
Bayesian Simple Security Games (Conitzer, arXiv:2610.08796):
  - Theorem 1: Global λ-Monotonicity and Budget Antitonicity
  - Theorem 2: Cycle Potential Monotonicity for Exact Two-Phase λ-Homotopy
  - Theorem 3: Explicit 2^d-Flip Exponential Homotopy Family G_d (for ALL d : ℕ)
  - Theorem 5: M-Matrix L1-Accretivity, Nonsingularity, and Exponential P_*(κ) Obstruction
  - Theorem 6 (Core Lemma): Convex Log-Barrier Subgradient Inequality
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace BayesianSecurityGames

open scoped BigOperators

/-! ## Section 1: Game Model and Exact Correspondence with Conitzer's Formulation -/

/-- A Bayesian simple security game in canonical slope form over any linearly ordered field `F` (covering both `F` and `ℝ`):
  - `m` targets, `k` attacker types
  - `w t > 0`: defender marginal gain `u₁¹(t) - u₁⁰(t)` from covering target `t`
  - `p θ > 0`: prior probability of attacker type `θ`, summing to `1`
  - `a θ t`: attacker uncovered utility `u₂⁰(θ, t)`
  - `b θ t > 0`: attacker marginal loss `u₂⁰(θ, t) - u₂¹(θ, t)` from coverage -/
structure SecurityGame (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (m k : ℕ) where
  w : Fin m → F
  p : Fin k → F
  a : Fin k → Fin m → F
  b : Fin k → Fin m → F
  hw : ∀ t, 0 < w t
  hp : ∀ θ, 0 < p θ
  hp_sum : ∑ θ, p θ = 1
  hb : ∀ θ t, 0 < b θ t

/-- Attacker utility of type `θ` attacking target `t` under coverage vector `c`. -/
def atkUtil {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) (c : Fin m → F) (θ : Fin k) (t : Fin m) : F :=
  G.a θ t - G.b θ t * c t

/-- Total weighted attack mass on target `t` under attacker strategy `x`. -/
def atkMass {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) (x : Fin k → Fin m → F) (t : Fin m) : F :=
  ∑ θ, G.p θ * x θ t

/-- Defender marginal coverage gain at target `t`. -/
def defGain {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) (x : Fin k → Fin m → F) (t : Fin m) : F :=
  G.w t * atkMass G x t

/-- A `λ`-equilibrium `(c, x)` of `G`. -/
structure IsLambdaBNE {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) (lam : F)
    (c : Fin m → F) (x : Fin k → Fin m → F) : Prop where
  hc_nonneg : ∀ t, 0 ≤ c t
  hc_le_one : ∀ t, c t ≤ 1
  hx_nonneg : ∀ θ t, 0 ≤ x θ t
  hx_sum : ∀ θ, ∑ t, x θ t = 1
  hatk_br : ∀ θ t s, 0 < x θ t → atkUtil G c θ s ≤ atkUtil G c θ t
  hdef_lo : ∀ t, 0 < c t → lam ≤ defGain G x t
  hdef_hi : ∀ t, c t < 1 → defGain G x t ≤ lam

/-- Exact Bayes–Nash equilibrium predicate (matching `Arxiv.2610.08796.GameInput.IsBayesNash`)
for a rational budget `r`. -/
structure IsBayesNash {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) (r : F)
    (c : Fin m → F) (x : Fin k → Fin m → F) : Prop where
  hc_sum : ∑ t, c t = r
  hc_nonneg : ∀ t, 0 ≤ c t
  hc_le_one : ∀ t, c t ≤ 1
  hx_nonneg : ∀ θ t, 0 ≤ x θ t
  hx_sum : ∀ θ, ∑ t, x θ t = 1
  hatk_br : ∀ θ t s, 0 < x θ t → atkUtil G c θ s ≤ atkUtil G c θ t
  hdef_br : ∀ t s, 0 < c t → c s < 1 → defGain G x s ≤ defGain G x t

/-- Every `λ`-equilibrium with total coverage `r` is an exact Bayes–Nash equilibrium for budget `r`. -/
theorem IsLambdaBNE.toIsBayesNash {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} {G : SecurityGame F m k} {lam r : F}
    {c : Fin m → F} {x : Fin k → Fin m → F}
    (h : IsLambdaBNE G lam c x) (hsum : ∑ t, c t = r) :
    IsBayesNash G r c x where
  hc_sum := hsum
  hc_nonneg := h.hc_nonneg
  hc_le_one := h.hc_le_one
  hx_nonneg := h.hx_nonneg
  hx_sum := h.hx_sum
  hatk_br := h.hatk_br
  hdef_br := fun t s ht hs => le_trans (h.hdef_hi s hs) (h.hdef_lo t ht)

/-! ## Section 2: Theorem 1 — Global Monotonicity in `λ` -/

/-- **Theorem 1 (Global Monotonicity)**: For every valid Bayesian simple security game `G`,
if `lam₁ < lam₂` and `(c₁, x₁)`, `(c₂, x₂)` are `λ₁`- and `λ₂`-equilibria respectively,
then `c₂ t ≤ c₁ t` holds component-wise for every target `t`. -/
theorem lambda_monotonicity {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k)
    {lam₁ lam₂ : F} {c₁ c₂ : Fin m → F} {x₁ x₂ : Fin k → Fin m → F}
    (h₁ : IsLambdaBNE G lam₁ c₁ x₁) (h₂ : IsLambdaBNE G lam₂ c₂ x₂)
    (hlam : lam₁ < lam₂) :
    ∀ t : Fin m, c₂ t ≤ c₁ t := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀⟩ := hnot
  let S : Finset (Fin m) := Finset.univ.filter (fun t => c₁ t < c₂ t)
  have hS_nonempty : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  have hmass_lt : ∀ t ∈ S, atkMass G x₁ t < atkMass G x₂ t := by
    intro t ht
    have hlt : c₁ t < c₂ t := (Finset.mem_filter.mp ht).2
    have hc₁_lt : c₁ t < 1 := lt_of_lt_of_le hlt (h₂.hc_le_one t)
    have hc₂_pos : 0 < c₂ t := lt_of_le_of_lt (h₁.hc_nonneg t) hlt
    have hdg₁ : defGain G x₁ t ≤ lam₁ := h₁.hdef_hi t hc₁_lt
    have hdg₂ : lam₂ ≤ defGain G x₂ t := h₂.hdef_lo t hc₂_pos
    have hdg_lt : G.w t * atkMass G x₁ t < G.w t * atkMass G x₂ t :=
      lt_of_le_of_lt hdg₁ (lt_of_lt_of_le hlam hdg₂)
    exact (mul_lt_mul_iff_right₀ (G.hw t)).mp hdg_lt
  have hsum_lt : ∑ t ∈ S, atkMass G x₁ t < ∑ t ∈ S, atkMass G x₂ t :=
    Finset.sum_lt_sum_of_nonempty hS_nonempty hmass_lt
  have hswap₁ : ∑ t ∈ S, atkMass G x₁ t = ∑ θ : Fin k, G.p θ * ∑ t ∈ S, x₁ θ t := by
    simp only [atkMass, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap₂ : ∑ t ∈ S, atkMass G x₂ t = ∑ θ : Fin k, G.p θ * ∑ t ∈ S, x₂ θ t := by
    simp only [atkMass, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap₁, hswap₂] at hsum_lt
  have hex_θ : ∃ θ : Fin k, ∑ t ∈ S, x₁ θ t < ∑ t ∈ S, x₂ θ t := by
    by_contra hall
    push Not at hall
    have hle : ∑ θ : Fin k, G.p θ * ∑ t ∈ S, x₂ θ t ≤
        ∑ θ : Fin k, G.p θ * ∑ t ∈ S, x₁ θ t :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hall θ) (le_of_lt (G.hp θ))
    linarith
  obtain ⟨θ, hθ_lt⟩ := hex_θ
  have hex_t : ∃ t ∈ S, 0 < x₂ θ t := by
    by_contra hall
    push Not at hall
    have hzero₂ : ∑ t ∈ S, x₂ θ t ≤ 0 := Finset.sum_nonpos fun t ht => hall t ht
    have hnonneg₁ : 0 ≤ ∑ t ∈ S, x₁ θ t := Finset.sum_nonneg fun t _ => h₁.hx_nonneg θ t
    linarith
  obtain ⟨t_star, ht_mem, hx₂_pos⟩ := hex_t
  have hcompl_lt : ∑ s ∈ Sᶜ, x₂ θ s < ∑ s ∈ Sᶜ, x₁ θ s := by
    have h1 := Finset.sum_add_sum_compl S (fun t => x₁ θ t)
    have h2 := Finset.sum_add_sum_compl S (fun t => x₂ θ t)
    rw [h₁.hx_sum θ] at h1
    rw [h₂.hx_sum θ] at h2
    linarith
  have hex_s : ∃ s ∈ Sᶜ, 0 < x₁ θ s := by
    by_contra hall
    push Not at hall
    have hzero₁ : ∑ s ∈ Sᶜ, x₁ θ s ≤ 0 := Finset.sum_nonpos fun s hs => hall s hs
    have hnonneg₂ : 0 ≤ ∑ s ∈ Sᶜ, x₂ θ s := Finset.sum_nonneg fun s _ => h₂.hx_nonneg θ s
    linarith
  obtain ⟨s_star, hs_mem, hx₁_pos⟩ := hex_s
  have ht_lt : c₁ t_star < c₂ t_star := (Finset.mem_filter.mp ht_mem).2
  have hs_le : c₂ s_star ≤ c₁ s_star := by
    have hnotmem : s_star ∉ S := Finset.mem_compl.mp hs_mem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
    exact hnotmem
  have hbr₂ : atkUtil G c₂ θ s_star ≤ atkUtil G c₂ θ t_star :=
    h₂.hatk_br θ t_star s_star hx₂_pos
  have hbr₁ : atkUtil G c₁ θ t_star ≤ atkUtil G c₁ θ s_star :=
    h₁.hatk_br θ s_star t_star hx₁_pos
  have hutil_t : atkUtil G c₂ θ t_star < atkUtil G c₁ θ t_star := by
    simp only [atkUtil]
    have := mul_lt_mul_of_pos_left ht_lt (G.hb θ t_star)
    linarith
  have hutil_s : atkUtil G c₁ θ s_star ≤ atkUtil G c₂ θ s_star := by
    simp only [atkUtil]
    have := mul_le_mul_of_nonneg_left hs_le (le_of_lt (G.hb θ s_star))
    linarith
  linarith

/-- Corollary: Total equilibrium coverage budget is antitone in `λ`. -/
theorem lambda_budget_antitone {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k)
    {lam₁ lam₂ : F} {c₁ c₂ : Fin m → F} {x₁ x₂ : Fin k → Fin m → F}
    (h₁ : IsLambdaBNE G lam₁ c₁ x₁) (h₂ : IsLambdaBNE G lam₂ c₂ x₂)
    (hlam : lam₁ < lam₂) :
    ∑ t, c₂ t ≤ ∑ t, c₁ t :=
  Finset.sum_le_sum fun t _ => lambda_monotonicity G h₁ h₂ hlam t

/-! ## Section 3: Theorem 2 — Cycle Potential Monotonicity -/

/-- Log-slope potential `Ψ(f) = ∑_{θ, t} f_{θ, t} * log(b_{θ, t})` over `ℝ`. -/
noncomputable def cyclePotential {m k : ℕ} (b : Fin k → Fin m → ℝ)
    (f : Fin k → Fin m → ℝ) : ℝ :=
  ∑ θ : Fin k, ∑ t : Fin m, f θ t * Real.log (b θ t)

/-- **Theorem 2 (Cycle Potential Monotonicity)**: Pushing `δ > 0` around a contracting cycle
`(θ_i, t_i⁺, t_i⁻)` of length `L` with `∏_i b_{θ_i, t_i⁺} < ∏_i b_{θ_i, t_i⁻}` strictly
decreases the log-slope potential `Ψ`. -/
theorem cycle_potential_strict_decrease {L : ℕ}
    (bPlus bMinus : Fin L → ℝ)
    (hbP : ∀ i, 0 < bPlus i) (hbM : ∀ i, 0 < bMinus i)
    (hcontract : ∏ i, bPlus i < ∏ i, bMinus i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ i : Fin L, (δ * Real.log (bPlus i) - δ * Real.log (bMinus i)) < 0 := by
  have hprodP_pos : 0 < ∏ i, bPlus i := Finset.prod_pos fun i _ => hbP i
  have hprodM_pos : 0 < ∏ i, bMinus i := Finset.prod_pos fun i _ => hbM i
  have hlog_lt : Real.log (∏ i, bPlus i) < Real.log (∏ i, bMinus i) :=
    Real.log_lt_log hprodP_pos hcontract
  have hlogP : Real.log (∏ i, bPlus i) = ∑ i, Real.log (bPlus i) :=
    Real.log_prod fun i _ => ne_of_gt (hbP i)
  have hlogM : Real.log (∏ i, bMinus i) = ∑ i, Real.log (bMinus i) :=
    Real.log_prod fun i _ => ne_of_gt (hbM i)
  rw [hlogP, hlogM] at hlog_lt
  have hsum_eq : ∑ i : Fin L, (δ * Real.log (bPlus i) - δ * Real.log (bMinus i)) =
      δ * ((∑ i, Real.log (bPlus i)) - (∑ i, Real.log (bMinus i))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  rw [hsum_eq]
  exact mul_neg_of_pos_of_neg hδ (sub_neg.mpr hlog_lt)

/-- Along a spanning-tree alternating path `P = (θ_0, t_0, ..., θ_{L-1}, t_{L-1})` (`L ≥ 1`)
where tree indifference holds (`dv_i = bPlus_{i+1} * dc_i` for `i + 1 < L` and `dv_i = bMinus_i * dc_i`),
a cycle-closing edge `(θ_0, t_{L-1})` with slope `bEnter = bPlus_0` has strictly positive entering
rate `dv_0 - bPlus_0 * dc_{L-1} > 0` if and only if the oriented cycle gain is strictly contracting:
`∏ i, bPlus i < ∏ i, bMinus i`. -/
theorem cycle_entering_rate_iff_contracting :
    ∀ (k : ℕ)
      (bPlus bMinus dv dc : Fin (k + 1) → ℝ),
      (∀ i, 0 < bPlus i) → (∀ i, 0 < bMinus i) →
      (∀ i, 0 < dc i) →
      (∀ i : Fin (k + 1), dv i = bMinus i * dc i) →
      (∀ (i : ℕ) (hi : i + 1 < k + 1),
        dv ⟨i + 1, hi⟩ = bPlus ⟨i + 1, hi⟩ * dc ⟨i, by omega⟩) →
      (0 < dv 0 - bPlus 0 * dc ⟨k, by omega⟩ ↔
        ∏ i : Fin (k + 1), bPlus i < ∏ i : Fin (k + 1), bMinus i) := by
  intro k
  induction k with
  | zero =>
    intro bPlus bMinus dv dc _hbP _hbM hdc h_minus _h_plus
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have h0 : dv 0 = bMinus 0 * dc 0 := h_minus 0
    have hdc0 : 0 < dc 0 := hdc 0
    have heq0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [heq0, h0]
    constructor <;> intro h <;> nlinarith
  | succ k ih =>
    intro bPlus bMinus dv dc hbP hbM hdc h_minus h_plus
    let lastIdx : Fin (k + 2) := ⟨k + 1, by omega⟩
    let prevIdx : Fin (k + 2) := ⟨k, by omega⟩
    have hrel : bMinus lastIdx * dc lastIdx = bPlus lastIdx * dc prevIdx := by
      have h1 := h_minus lastIdx
      have h2 := h_plus k (by omega)
      linarith
    let bPlus' : Fin (k + 1) → ℝ := fun i =>
      if i.val = 0 then bPlus 0 * bPlus lastIdx / bMinus lastIdx
      else bPlus ⟨i.val, by omega⟩
    let bMinus' : Fin (k + 1) → ℝ := fun i => bMinus ⟨i.val, by omega⟩
    let dv' : Fin (k + 1) → ℝ := fun i => dv ⟨i.val, by omega⟩
    let dc' : Fin (k + 1) → ℝ := fun i => dc ⟨i.val, by omega⟩
    have hbP' : ∀ i, 0 < bPlus' i := by
      intro i; dsimp [bPlus']; split_ifs
      · exact div_pos (mul_pos (hbP _) (hbP _)) (hbM _)
      · exact hbP _
    have hbM' : ∀ i, 0 < bMinus' i := fun i => hbM _
    have hdc' : ∀ i, 0 < dc' i := fun i => hdc _
    have hm' : ∀ i, dv' i = bMinus' i * dc' i := fun i => h_minus _
    have hp' : ∀ (i : ℕ) (hi : i + 1 < k + 1),
        dv' ⟨i + 1, hi⟩ = bPlus' ⟨i + 1, hi⟩ * dc' ⟨i, by omega⟩ := by
      intro i hi
      dsimp [dv', bPlus', dc']
      exact h_plus i (by omega)
    have hih := ih bPlus' bMinus' dv' dc' hbP' hbM' hdc' hm' hp'
    have hbm_pos : 0 < bMinus lastIdx := hbM lastIdx
    have hbm_ne : bMinus lastIdx ≠ 0 := ne_of_gt hbm_pos
    have hrate_eq : bPlus' 0 * dc' ⟨k, by omega⟩ =
        bPlus 0 * dc lastIdx := by
      change (bPlus 0 * bPlus lastIdx / bMinus lastIdx) * dc prevIdx =
        bPlus 0 * dc lastIdx
      rw [div_mul_eq_mul_div, div_eq_iff hbm_ne]
      calc bPlus 0 * bPlus lastIdx * dc prevIdx
          = bPlus 0 * (bPlus lastIdx * dc prevIdx) := by ring
        _ = bPlus 0 * (bMinus lastIdx * dc lastIdx) := by rw [hrel]
        _ = bPlus 0 * dc lastIdx * bMinus lastIdx := by ring
    change 0 < dv' 0 - bPlus 0 * dc lastIdx ↔ _
    rw [← hrate_eq, hih]
    have hprodM : (∏ i : Fin (k + 2), bMinus i) =
        (∏ i : Fin (k + 1), bMinus' i) * bMinus lastIdx := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hprodP : (∏ i : Fin (k + 2), bPlus i) =
        (∏ i : Fin (k + 1), bPlus' i) * bMinus lastIdx := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hrest : (∏ i : Fin k, bPlus' i.succ) =
          ∏ i : Fin k, bPlus i.succ.castSucc := by
        refine Finset.prod_congr rfl fun i _ => rfl
      rw [hrest]
      have h0p : bPlus' 0 = bPlus 0 * bPlus lastIdx / bMinus lastIdx := rfl
      rw [h0p]
      have hcast0 : bPlus (Fin.castSucc (0 : Fin (k + 1))) = bPlus 0 := rfl
      have hcastL : bPlus (Fin.last (k + 1)) = bPlus lastIdx := rfl
      rw [hcast0, hcastL]
      field_simp
    rw [hprodP, hprodM]
    exact ⟨fun h => mul_lt_mul_of_pos_right h hbm_pos,
           fun h => (mul_lt_mul_iff_left₀ hbm_pos).mp h⟩

-- 3. Section 3: Explicit prior perturbation breaks all degenerate flow-balance ties!
theorem perturbed_prior_tie_break {k : ℕ}
    (p : Fin k → ℝ) (S₁ S₂ : Finset (Fin k))
    (hdisj : Disjoint S₁ S₂) (hne : (S₁ ∪ S₂).Nonempty)
    (W₁ W₂ : ℝ) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (htie : W₂ * (∑ θ ∈ S₁, p θ) = W₁ * (∑ θ ∈ S₂, p θ))
    (η : ℝ) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hη_small : η * ((k : ℝ) * max W₁ W₂) < min W₁ W₂) :
    W₂ * (∑ θ ∈ S₁, (p θ + η ^ (θ.val + 1))) ≠
    W₁ * (∑ θ ∈ S₂, (p θ + η ^ (θ.val + 1))) := by
  let U := S₁ ∪ S₂
  let θmin : Fin k := U.min' hne
  have hmemU : θmin ∈ S₁ ∪ S₂ := Finset.min'_mem U hne
  have hmin_le : ∀ θ ∈ S₁ ∪ S₂, θmin.val ≤ θ.val := fun θ hθ =>
    Fin.le_iff_val_le_val.mp (Finset.min'_le U θ hθ)
  simp only [Finset.sum_add_distrib, mul_add]
  intro heq
  have hpert_eq : W₂ * (∑ θ ∈ S₁, η ^ (θ.val + 1)) = W₁ * (∑ θ ∈ S₂, η ^ (θ.val + 1)) := by
    linarith
  -- Helper: if θmin ∉ A and A ⊆ S₁ ∪ S₂, then ∑ θ ∈ A, η^(θ+1) ≤ k * η^(θmin + 2)
  have hbound_other : ∀ (A : Finset (Fin k)), A ⊆ S₁ ∪ S₂ → θmin ∉ A →
      ∑ θ ∈ A, η ^ (θ.val + 1) ≤ (k : ℝ) * η ^ (θmin.val + 2) := by
    intro A hA hnot
    have hterm : ∀ θ ∈ A, η ^ (θ.val + 1) ≤ η ^ (θmin.val + 2) := by
      intro θ hθ
      have hle : θmin.val ≤ θ.val := hmin_le θ (hA hθ)
      have hne_θ : θ ≠ θmin := fun h => hnot (h ▸ hθ)
      have hne_val : θ.val ≠ θmin.val := fun h => hne_θ (Fin.ext h)
      have hge2 : θmin.val + 2 ≤ θ.val + 1 := by omega
      exact pow_le_pow_of_le_one (le_of_lt hη_pos) (le_of_lt hη_lt1) hge2
    calc ∑ θ ∈ A, η ^ (θ.val + 1)
        ≤ ∑ _θ ∈ A, η ^ (θmin.val + 2) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * η ^ (θmin.val + 2) := by simp
      _ ≤ (k : ℝ) * η ^ (θmin.val + 2) := by
          have hcard : A.card ≤ k := le_trans (Finset.card_le_univ A) (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hpow_pos : 0 < η ^ (θmin.val + 1) := pow_pos hη_pos _
  have hpow_succ : η ^ (θmin.val + 2) = η ^ (θmin.val + 1) * η := by
    have : θmin.val + 2 = (θmin.val + 1) + 1 := by omega
    rw [this, pow_succ]
  rcases Finset.mem_union.mp hmemU with h1 | h2
  · have hnot2 : θmin ∉ S₂ := Finset.disjoint_left.mp hdisj h1
    have hlb : W₂ * η ^ (θmin.val + 1) ≤ W₂ * ∑ θ ∈ S₁, η ^ (θ.val + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hW₂)
      exact Finset.single_le_sum (f := fun θ : Fin k => η ^ (θ.val + 1))
        (fun θ _ => le_of_lt (pow_pos hη_pos (θ.val + 1))) h1
    have hub : W₁ * ∑ θ ∈ S₂, η ^ (θ.val + 1) ≤ W₁ * ((k : ℝ) * η ^ (θmin.val + 2)) :=
      mul_le_mul_of_nonneg_left (hbound_other S₂ Finset.subset_union_right hnot2) (le_of_lt hW₁)
    have hW1_le : W₁ ≤ max W₁ W₂ := le_max_left _ _
    have hmin_le_W2 : min W₁ W₂ ≤ W₂ := min_le_right _ _
    rw [hpow_succ] at hub
    have h1' : η * ((k : ℝ) * W₁) ≤ η * ((k : ℝ) * max W₁ W₂) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1_le (Nat.cast_nonneg k)) (le_of_lt hη_pos)
    have hlt1 : W₁ * (k : ℝ) * η < W₂ := by linarith
    have hstrict : W₁ * ((k : ℝ) * (η ^ (θmin.val + 1) * η)) < W₂ * η ^ (θmin.val + 1) := by
      calc W₁ * ((k : ℝ) * (η ^ (θmin.val + 1) * η))
          = (W₁ * (k : ℝ) * η) * η ^ (θmin.val + 1) := by ring
        _ < W₂ * η ^ (θmin.val + 1) := mul_lt_mul_of_pos_right hlt1 hpow_pos
    linarith
  · have hnot1 : θmin ∉ S₁ := Finset.disjoint_right.mp hdisj h2
    have hlb : W₁ * η ^ (θmin.val + 1) ≤ W₁ * ∑ θ ∈ S₂, η ^ (θ.val + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hW₁)
      exact Finset.single_le_sum (f := fun θ : Fin k => η ^ (θ.val + 1))
        (fun θ _ => le_of_lt (pow_pos hη_pos (θ.val + 1))) h2
    have hub : W₂ * ∑ θ ∈ S₁, η ^ (θ.val + 1) ≤ W₂ * ((k : ℝ) * η ^ (θmin.val + 2)) :=
      mul_le_mul_of_nonneg_left (hbound_other S₁ Finset.subset_union_left hnot1) (le_of_lt hW₂)
    have hW2_le : W₂ ≤ max W₁ W₂ := le_max_right _ _
    have hmin_le_W1 : min W₁ W₂ ≤ W₁ := min_le_left _ _
    rw [hpow_succ] at hub
    have h2' : η * ((k : ℝ) * W₂) ≤ η * ((k : ℝ) * max W₁ W₂) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2_le (Nat.cast_nonneg k)) (le_of_lt hη_pos)
    have hlt2 : W₂ * (k : ℝ) * η < W₁ := by linarith
    have hstrict : W₂ * ((k : ℝ) * (η ^ (θmin.val + 1) * η)) < W₁ * η ^ (θmin.val + 1) := by
      calc W₂ * ((k : ℝ) * (η ^ (θmin.val + 1) * η))
          = (W₂ * (k : ℝ) * η) * η ^ (θmin.val + 1) := by ring
        _ < W₁ * η ^ (θmin.val + 1) := mul_lt_mul_of_pos_right hlt2 hpow_pos
    linarith

/-! ## Section 4: Theorem 3 — Explicit `2^d`-Flip Exponential Homotopy Family `G_d` (for ALL `d : ℕ`) -/

/-- Edge specification `(src, dst, cap, cost)` of the doubling network `G_d` on `2*d + 2` vertices
and `4*d + 1` edges, defined recursively in `d`. -/
def dEdge : (d : ℕ) → Fin (4 * d + 1) → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (0, 1, 1, 1)
  | d + 1, e =>
    if h : e.val < 4 * d + 1 then
      dEdge d ⟨e.val, h⟩
    else if e.val = 4 * d + 1 then
      (2 * d + 2, 2 * d, 2 ^ d, 0)         -- s_{d+1} → s_d
    else if e.val = 4 * d + 2 then
      (2 * d + 1, 2 * d + 3, 2 ^ d, 0)     -- t_d → t_{d+1}
    else if e.val = 4 * d + 3 then
      (2 * d + 2, 2 * d + 1, 2 ^ d, 2 ^ (d + 1)) -- s_{d+1} → t_d
    else
      (2 * d, 2 * d + 3, 2 ^ d, 2 ^ (d + 1))     -- s_d → t_{d+1}

def dSrc (d : ℕ) (e : Fin (4 * d + 1)) : ℕ := (dEdge d e).1
def dDst (d : ℕ) (e : Fin (4 * d + 1)) : ℕ := (dEdge d e).2.1
def dCap (d : ℕ) (e : Fin (4 * d + 1)) : ℕ := (dEdge d e).2.2.1
def dCost (d : ℕ) (e : Fin (4 * d + 1)) : ℕ := (dEdge d e).2.2.2

/-- Closed-form recursive optimal flow `f^(j)` of value `j ≤ 2^d` on `G_d`. -/
def dFlow : (d : ℕ) → ℕ → Fin (4 * d + 1) → ℕ
  | 0, j, _ => j
  | d + 1, j, e =>
    if h : e.val < 4 * d + 1 then
      if j ≤ 2 ^ d then dFlow d j ⟨e.val, h⟩ else dFlow d (2 ^ (d + 1) - j) ⟨e.val, h⟩
    else if e.val = 4 * d + 1 then
      if j ≤ 2 ^ d then j else 2 ^ d
    else if e.val = 4 * d + 2 then
      if j ≤ 2 ^ d then j else 2 ^ d
    else if e.val = 4 * d + 3 then
      if j ≤ 2 ^ d then 0 else j - 2 ^ d
    else
      if j ≤ 2 ^ d then 0 else j - 2 ^ d

/-- Closed-form recursive integer vertex potentials `π^(j)` on `G_d` (taking values in `[0, 2j]`). -/
def dPot : (d : ℕ) → ℕ → Fin (2 * d + 2) → ℕ
  | 0, j, v => if v.val = 0 then 0 else 2 * j
  | d + 1, j, v =>
    if h : v.val < 2 * d + 2 then
      if j ≤ 2 ^ d then
        dPot d j ⟨v.val, h⟩
      else
        (2 * j - 2 ^ (d + 1)) + dPot d (2 ^ (d + 1) - j) ⟨v.val, h⟩
    else if v.val = 2 * d + 2 then
      0
    else
      2 * j

lemma dEdge_bounds (d : ℕ) (e : Fin (4 * d + 1)) :
    dSrc d e < 2 * d + 2 ∧ dDst d e < 2 * d + 2 ∧ dSrc d e ≠ dDst d e ∧ 0 < dCap d e := by
  induction d with
  | zero =>
    simp [dSrc, dDst, dCap, dEdge]
  | succ d ih =>
    unfold dSrc dDst dCap dEdge
    split_ifs with h1 h2 h3 h4
    · obtain ⟨hs, hd, hne, hcap⟩ := ih ⟨e.val, h1⟩
      change (dEdge d ⟨e.val, h1⟩).1 < 2 * d + 2 at hs
      change (dEdge d ⟨e.val, h1⟩).2.1 < 2 * d + 2 at hd
      change (dEdge d ⟨e.val, h1⟩).1 ≠ (dEdge d ⟨e.val, h1⟩).2.1 at hne
      change 0 < (dEdge d ⟨e.val, h1⟩).2.2.1 at hcap
      exact ⟨by omega, by omega, hne, hcap⟩
    · simp only; exact ⟨by omega, by omega, by omega, Nat.two_pow_pos d⟩
    · simp only; exact ⟨by omega, by omega, by omega, Nat.two_pow_pos d⟩
    · simp only; exact ⟨by omega, by omega, by omega, Nat.two_pow_pos d⟩
    · simp only; exact ⟨by omega, by omega, by omega, Nat.two_pow_pos d⟩

lemma dEdge_cost_le (d : ℕ) (e : Fin (4 * d + 1)) : dCost d e ≤ 2 ^ d := by
  induction d with
  | zero => simp [dCost, dEdge]
  | succ d ih =>
    unfold dCost dEdge
    split_ifs with h1 h2 h3 h4
    · have h := ih ⟨e.val, h1⟩
      unfold dCost at h
      have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact le_rfl
    · exact le_rfl

lemma dFlow_base_parity (d j : ℕ) (hj : j ≤ 2 ^ d) :
    dFlow d j ⟨0, by omega⟩ = j % 2 := by
  induction d generalizing j with
  | zero =>
    simp only [dFlow]
    have : j ≤ 1 := by simpa using hj
    omega
  | succ d ih =>
    simp only [dFlow, Nat.zero_lt_succ, ↓reduceDIte]
    split_ifs with hle
    · exact ih j hle
    · have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hrem : 2 ^ (d + 1) - j ≤ 2 ^ d := by omega
      rw [ih (2 ^ (d + 1) - j) hrem]
      omega

lemma dFlow_le_cap (d j : ℕ) (hj : j ≤ 2 ^ d) (e : Fin (4 * d + 1)) :
    dFlow d j e ≤ dCap d e := by
  induction d generalizing j with
  | zero =>
    simpa [dFlow, dCap, dEdge] using hj
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    unfold dFlow dCap dEdge
    split_ifs with h1 hle h2 hle2 h3 hle3 h4 hle4 <;> (try simp only) <;> try omega
    · exact ih j hle ⟨e.val, h1⟩
    · exact ih (2 ^ (d + 1) - j) (by omega) ⟨e.val, h1⟩

lemma dPot_source (d j : ℕ) : dPot d j ⟨2 * d, by omega⟩ = 0 := by
  cases d with
  | zero => simp [dPot]
  | succ d =>
    unfold dPot
    dsimp only
    split_ifs <;> omega

lemma dPot_sink (d j : ℕ) : dPot d j ⟨2 * d + 1, by omega⟩ = 2 * j := by
  cases d with
  | zero => simp [dPot]
  | succ d =>
    unfold dPot
    dsimp only
    split_ifs <;> omega

lemma dPot_le (d j : ℕ) (hj : j ≤ 2 ^ d) (v : Fin (2 * d + 2)) :
    dPot d j v ≤ 2 * j := by
  induction d generalizing j with
  | zero =>
    simp only [dPot]
    split_ifs <;> omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [dPot]
    split_ifs with h1 hle h2
    · exact ih j hle ⟨v.val, h1⟩
    · have hle' := ih (2 ^ (d + 1) - j) (by omega) ⟨v.val, h1⟩
      omega
    · omega
    · omega

/-- Complementary slackness for all `4*d + 1` edges of `G_d` at EVERY `j ≤ 2^d`. -/
lemma dFlow_complementary_slackness (d j : ℕ) (hj : j ≤ 2 ^ d) (e : Fin (4 * d + 1)) :
    (dFlow d j e < dCap d e →
      dPot d j ⟨dDst d e, (dEdge_bounds d e).2.1⟩ ≤
        dCost d e + dPot d j ⟨dSrc d e, (dEdge_bounds d e).1⟩) ∧
    (0 < dFlow d j e →
      dCost d e + dPot d j ⟨dSrc d e, (dEdge_bounds d e).1⟩ ≤
        dPot d j ⟨dDst d e, (dEdge_bounds d e).2.1⟩) := by
  induction d generalizing j with
  | zero =>
    have hj1 : j ≤ 1 := by simpa using hj
    simp [dFlow, dCap, dCost, dSrc, dDst, dEdge, dPot]
    omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    by_cases h1 : e.val < 4 * d + 1
    · have hsrc_lt : dSrc d ⟨e.val, h1⟩ < 2 * d + 2 := (dEdge_bounds d ⟨e.val, h1⟩).1
      have hdst_lt : dDst d ⟨e.val, h1⟩ < 2 * d + 2 := (dEdge_bounds d ⟨e.val, h1⟩).2.1
      have heq_src : dSrc (d + 1) e = dSrc d ⟨e.val, h1⟩ := by simp [dSrc, dEdge, h1]
      have heq_dst : dDst (d + 1) e = dDst d ⟨e.val, h1⟩ := by simp [dDst, dEdge, h1]
      have heq_cap : dCap (d + 1) e = dCap d ⟨e.val, h1⟩ := by simp [dCap, dEdge, h1]
      have heq_cost : dCost (d + 1) e = dCost d ⟨e.val, h1⟩ := by simp [dCost, dEdge, h1]
      by_cases hle : j ≤ 2 ^ d
      · have hfl : dFlow (d + 1) j e = dFlow d j ⟨e.val, h1⟩ := by simp [dFlow, h1, hle]
        have hp_s : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ =
            dPot d j ⟨dSrc d ⟨e.val, h1⟩, hsrc_lt⟩ := by
          simp [dPot, heq_src, hsrc_lt, hle]
        have hp_d : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ =
            dPot d j ⟨dDst d ⟨e.val, h1⟩, hdst_lt⟩ := by
          simp [dPot, heq_dst, hdst_lt, hle]
        have ⟨hcs1, hcs2⟩ := ih j hle ⟨e.val, h1⟩
        rw [hfl, hp_s, hp_d]
        exact ⟨fun h => by rw [heq_cap] at h; rw [heq_cost]; exact hcs1 h,
               fun h => by rw [heq_cost]; exact hcs2 h⟩
      · have hfl : dFlow (d + 1) j e = dFlow d (2 ^ (d + 1) - j) ⟨e.val, h1⟩ := by
          simp [dFlow, h1, hle]
        have hp_s : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ =
            (2 * j - 2 ^ (d + 1)) + dPot d (2 ^ (d + 1) - j) ⟨dSrc d ⟨e.val, h1⟩, hsrc_lt⟩ := by
          simp [dPot, heq_src, hsrc_lt, hle]
        have hp_d : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ =
            (2 * j - 2 ^ (d + 1)) + dPot d (2 ^ (d + 1) - j) ⟨dDst d ⟨e.val, h1⟩, hdst_lt⟩ := by
          simp [dPot, heq_dst, hdst_lt, hle]
        have ⟨hcs1, hcs2⟩ := ih (2 ^ (d + 1) - j) (by omega) ⟨e.val, h1⟩
        rw [hfl, hp_s, hp_d]
        exact ⟨fun h => by rw [heq_cap] at h; rw [heq_cost]; have := hcs1 h; omega,
               fun h => by rw [heq_cost]; have := hcs2 h; omega⟩
    · -- One of the 4 stage-(d+1) edges
      have hps_d : dPot d j ⟨2 * d, by omega⟩ = 0 := dPot_source d j
      have hpt_d : dPot d j ⟨2 * d + 1, by omega⟩ = 2 * j := dPot_sink d j
      have hps_d' : dPot d (2 ^ (d + 1) - j) ⟨2 * d, by omega⟩ = 0 := dPot_source d _
      have hpt_d' : dPot d (2 ^ (d + 1) - j) ⟨2 * d + 1, by omega⟩ = 2 * (2 ^ (d + 1) - j) :=
        dPot_sink d _
      by_cases h2 : e.val = 4 * d + 1
      · have hs : dSrc (d + 1) e = 2 * d + 2 := by simp [dSrc, dEdge, h2]
        have hd : dDst (d + 1) e = 2 * d := by simp [dDst, dEdge, h2]
        have hc : dCap (d + 1) e = 2 ^ d := by simp [dCap, dEdge, h2]
        have hk : dCost (d + 1) e = 0 := by simp [dCost, dEdge, h2]
        have hfl : dFlow (d + 1) j e = if j ≤ 2 ^ d then j else 2 ^ d := by simp [dFlow, h2]
        have hps : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ = 0 := by
          simp [dPot, hs]
        have hpd : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ =
            if j ≤ 2 ^ d then 0 else 2 * j - 2 ^ (d + 1) := by
          simp [dPot, hd, show 2 * d < 2 * d + 2 by omega, hps_d, hps_d']
        rw [hfl, hps, hpd]
        constructor <;> intro h <;> (try rw [hc] at h) <;> rw [hk] <;> split_ifs at h ⊢ <;> omega
      · by_cases h3 : e.val = 4 * d + 2
        · have hs : dSrc (d + 1) e = 2 * d + 1 := by simp [dSrc, dEdge, h3]
          have hd : dDst (d + 1) e = 2 * d + 3 := by simp [dDst, dEdge, h3]
          have hc : dCap (d + 1) e = 2 ^ d := by simp [dCap, dEdge, h3]
          have hk : dCost (d + 1) e = 0 := by simp [dCost, dEdge, h3]
          have hfl : dFlow (d + 1) j e = if j ≤ 2 ^ d then j else 2 ^ d := by
            simp [dFlow, h3]
          have hps : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ =
              if j ≤ 2 ^ d then 2 * j else (2 * j - 2 ^ (d + 1)) + 2 * (2 ^ (d + 1) - j) := by
            simp [dPot, hs, show 2 * d + 1 < 2 * d + 2 by omega, hpt_d, hpt_d']
          have hpd : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ = 2 * j := by
            simp [dPot, hd]
          rw [hfl, hps, hpd]
          constructor <;> intro h <;> (try rw [hc] at h) <;> rw [hk] <;> split_ifs at h ⊢ <;> omega
        · by_cases h4 : e.val = 4 * d + 3
          · have hs : dSrc (d + 1) e = 2 * d + 2 := by simp [dSrc, dEdge, h4]
            have hd : dDst (d + 1) e = 2 * d + 1 := by simp [dDst, dEdge, h4]
            have hc : dCap (d + 1) e = 2 ^ d := by simp [dCap, dEdge, h4]
            have hk : dCost (d + 1) e = 2 ^ (d + 1) := by simp [dCost, dEdge, h4]
            have hfl : dFlow (d + 1) j e = if j ≤ 2 ^ d then 0 else j - 2 ^ d := by
              simp [dFlow, h4]
            have hps : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ = 0 := by
              simp [dPot, hs]
            have hpd : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ =
                if j ≤ 2 ^ d then 2 * j else (2 * j - 2 ^ (d + 1)) + 2 * (2 ^ (d + 1) - j) := by
              simp [dPot, hd, show 2 * d + 1 < 2 * d + 2 by omega, hpt_d, hpt_d']
            rw [hfl, hps, hpd]
            constructor <;> intro h <;> (try rw [hc] at h) <;> rw [hk] <;> split_ifs at h ⊢ <;> omega
          · have hs : dSrc (d + 1) e = 2 * d := by simp [dSrc, dEdge, h1, h2, h3, h4]
            have hd : dDst (d + 1) e = 2 * d + 3 := by simp [dDst, dEdge, h1, h2, h3, h4]
            have hc : dCap (d + 1) e = 2 ^ d := by simp [dCap, dEdge, h1, h2, h3, h4]
            have hk : dCost (d + 1) e = 2 ^ (d + 1) := by simp [dCost, dEdge, h1, h2, h3, h4]
            have hfl : dFlow (d + 1) j e = if j ≤ 2 ^ d then 0 else j - 2 ^ d := by
              simp [dFlow, h1, h2, h3, h4]
            have hps : dPot (d + 1) j ⟨dSrc (d + 1) e, (dEdge_bounds (d + 1) e).1⟩ =
                if j ≤ 2 ^ d then 0 else 2 * j - 2 ^ (d + 1) := by
              simp [dPot, hs, show 2 * d < 2 * d + 2 by omega, hps_d, hps_d']
            have hpd : dPot (d + 1) j ⟨dDst (d + 1) e, (dEdge_bounds (d + 1) e).2.1⟩ = 2 * j := by
              simp [dPot, hd]
            rw [hfl, hps, hpd]
            constructor <;> intro h <;> (try rw [hc] at h) <;> rw [hk] <;> split_ifs at h ⊢ <;> omega

/-- Unnormalized attack mass on vertex `v` from all `4*d + 1` edges of `G_d` under flow `f^(j)`. -/
def dNetMass (d j v : ℕ) : ℕ :=
  ∑ e : Fin (4 * d + 1),
    ((if dSrc d e = v then dCap d e - dFlow d j e else 0) +
     (if dDst d e = v then dFlow d j e else 0))

/-- Unnormalized out-capacity of vertex `v` in `G_d`. -/
def dOutCap (d v : ℕ) : ℕ :=
  ∑ e : Fin (4 * d + 1), if dSrc d e = v then dCap d e else 0

/-- Helper: split a sum over `Fin (n + 4)` into `Fin n` plus the last 4 elements. -/
lemma sum_fin_add_four {n : ℕ} (f : Fin (n + 4) → ℕ) :
    ∑ e : Fin (n + 4), f e =
      (∑ e : Fin n, f ⟨e.val, by omega⟩) +
        f ⟨n, by omega⟩ + f ⟨n + 1, by omega⟩ + f ⟨n + 2, by omega⟩ + f ⟨n + 3, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

lemma dOutCap_succ (d v : ℕ) :
    dOutCap (d + 1) v = dOutCap d v +
      (if 2 * d + 2 = v then 2 ^ d else 0) +
      (if 2 * d + 1 = v then 2 ^ d else 0) +
      (if 2 * d + 2 = v then 2 ^ d else 0) +
      (if 2 * d = v then 2 ^ d else 0) := by
  unfold dOutCap
  let g : Fin ((4 * d + 1) + 4) → ℕ :=
    fun e => if dSrc (d + 1) e = v then dCap (d + 1) e else 0
  change ∑ e : Fin ((4 * d + 1) + 4), g e = _
  rw [sum_fin_add_four]
  have hsub : ∑ e : Fin (4 * d + 1), g ⟨e.val, by omega⟩ =
      ∑ e : Fin (4 * d + 1), if dSrc d e = v then dCap d e else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [g, dSrc, dCap, dEdge, e.isLt, ↓reduceDIte]
    rfl
  rw [hsub]
  simp only [g, dSrc, dCap, dEdge, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
    show ¬(4 * d + 2 < 4 * d + 1) by omega, show ¬(4 * d + 3 < 4 * d + 1) by omega,
    show ¬(4 * d + 4 < 4 * d + 1) by omega,
    show ¬(4 * d + 2 = 4 * d + 1) by omega, show ¬(4 * d + 3 = 4 * d + 1) by omega,
    show ¬(4 * d + 4 = 4 * d + 1) by omega, show ¬(4 * d + 3 = 4 * d + 2) by omega,
    show ¬(4 * d + 4 = 4 * d + 2) by omega, show ¬(4 * d + 4 = 4 * d + 3) by omega]

lemma dOutCap_eq_zero_of_ge (d v : ℕ) (hv : 2 * d + 2 ≤ v) : dOutCap d v = 0 := by
  unfold dOutCap
  apply Finset.sum_eq_zero
  intro e _
  have hlt := (dEdge_bounds d e).1
  simp [show dSrc d e ≠ v by omega]

lemma dNetMass_eq_zero_of_ge (d j v : ℕ) (hv : 2 * d + 2 ≤ v) : dNetMass d j v = 0 := by
  unfold dNetMass
  apply Finset.sum_eq_zero
  intro e _
  have hs := (dEdge_bounds d e).1
  have hd := (dEdge_bounds d e).2.1
  simp [show dSrc d e ≠ v by omega, show dDst d e ≠ v by omega]

lemma dNetMass_succ (d j v : ℕ) :
    dNetMass (d + 1) j v =
      (if j ≤ 2 ^ d then dNetMass d j v else dNetMass d (2 ^ (d + 1) - j) v) +
      ((if 2 * d + 2 = v then 2 ^ d - (if j ≤ 2 ^ d then j else 2 ^ d) else 0) +
       (if 2 * d = v then (if j ≤ 2 ^ d then j else 2 ^ d) else 0)) +
      ((if 2 * d + 1 = v then 2 ^ d - (if j ≤ 2 ^ d then j else 2 ^ d) else 0) +
       (if 2 * d + 3 = v then (if j ≤ 2 ^ d then j else 2 ^ d) else 0)) +
      ((if 2 * d + 2 = v then 2 ^ d - (if j ≤ 2 ^ d then 0 else j - 2 ^ d) else 0) +
       (if 2 * d + 1 = v then (if j ≤ 2 ^ d then 0 else j - 2 ^ d) else 0)) +
      ((if 2 * d = v then 2 ^ d - (if j ≤ 2 ^ d then 0 else j - 2 ^ d) else 0) +
       (if 2 * d + 3 = v then (if j ≤ 2 ^ d then 0 else j - 2 ^ d) else 0)) := by
  unfold dNetMass
  let g : Fin ((4 * d + 1) + 4) → ℕ := fun e =>
    (if dSrc (d + 1) e = v then dCap (d + 1) e - dFlow (d + 1) j e else 0) +
    (if dDst (d + 1) e = v then dFlow (d + 1) j e else 0)
  change ∑ e : Fin ((4 * d + 1) + 4), g e = _
  rw [sum_fin_add_four]
  have hsub : ∑ e : Fin (4 * d + 1), g ⟨e.val, by omega⟩ =
      (if j ≤ 2 ^ d then
        ∑ e : Fin (4 * d + 1),
          ((if dSrc d e = v then dCap d e - dFlow d j e else 0) +
           (if dDst d e = v then dFlow d j e else 0))
       else
        ∑ e : Fin (4 * d + 1),
          ((if dSrc d e = v then dCap d e - dFlow d (2 ^ (d + 1) - j) e else 0) +
           (if dDst d e = v then dFlow d (2 ^ (d + 1) - j) e else 0))) := by
    split_ifs with hle
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [g, dSrc, dDst, dCap, dFlow, dEdge, e.isLt, ↓reduceDIte, hle, ↓reduceIte]
      rfl
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [g, dSrc, dDst, dCap, dFlow, dEdge, e.isLt, ↓reduceDIte, hle, ↓reduceIte]
      rfl
  rw [hsub]
  simp only [g, dSrc, dDst, dCap, dFlow, dEdge, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
    show ¬(4 * d + 2 < 4 * d + 1) by omega, show ¬(4 * d + 3 < 4 * d + 1) by omega,
    show ¬(4 * d + 4 < 4 * d + 1) by omega,
    show ¬(4 * d + 2 = 4 * d + 1) by omega, show ¬(4 * d + 3 = 4 * d + 1) by omega,
    show ¬(4 * d + 4 = 4 * d + 1) by omega, show ¬(4 * d + 3 = 4 * d + 2) by omega,
    show ¬(4 * d + 4 = 4 * d + 2) by omega, show ¬(4 * d + 4 = 4 * d + 3) by omega]

/-- Exact flow conservation on `G_d` for ALL `d : ℕ`, ALL `j ≤ 2^d`, and ALL vertices `v < 2d + 2`! -/
lemma dFlow_conservation (d j : ℕ) (hj : j ≤ 2 ^ d) (v : ℕ) (hv : v < 2 * d + 2) :
    dNetMass d j v + (if v = 2 * d then j else 0) =
      dOutCap d v + (if v = 2 * d + 1 then j else 0) := by
  induction d generalizing j v with
  | zero =>
    have hj1 : j ≤ 1 := by simpa using hj
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl <;> (simp [dNetMass, dOutCap, dSrc, dDst, dCap, dFlow, dEdge]; try omega)
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [dNetMass_succ, dOutCap_succ]
    by_cases hv_old : v < 2 * d + 2
    · by_cases hle : j ≤ 2 ^ d
      · have hih := ih j hle v hv_old
        simp only [hle, ↓reduceIte]
        split_ifs at hih ⊢ <;> omega
      · have hih := ih (2 ^ (d + 1) - j) (by omega) v hv_old
        simp only [hle, ↓reduceIte]
        split_ifs at hih ⊢ <;> omega
    · have hnet0 : dNetMass d j v = 0 := dNetMass_eq_zero_of_ge d j v (by omega)
      have hnet0' : dNetMass d (2 ^ (d + 1) - j) v = 0 := dNetMass_eq_zero_of_ge d _ v (by omega)
      have hout0 : dOutCap d v = 0 := dOutCap_eq_zero_of_ge d v (by omega)
      rw [hout0]
      split_ifs <;> simp only [hnet0, hnet0'] <;> omega

lemma dOutCap_pos_of_lt_sink (d v : ℕ) (hv : v < 2 * d + 1) : 0 < dOutCap d v := by
  induction d generalizing v with
  | zero =>
    have : v = 0 := by omega
    subst this
    simp [dOutCap, dSrc, dCap, dEdge]
  | succ d ih =>
    rw [dOutCap_succ]
    by_cases hv_lt : v < 2 * d + 1
    · have := ih v hv_lt; omega
    · have : v = 2 * d + 1 ∨ v = 2 * d + 2 := by omega
      have hpos := Nat.two_pow_pos d
      rcases this with rfl | rfl <;> split_ifs <;> omega

/-- Unnormalized defender target weight `raw_q(v)` of the embedded game `expGame F d`. -/
def expRawQ (d : ℕ) (v : Fin (2 * d + 2)) : ℕ :=
  dOutCap d v.val + (if v.val = 2 * d + 1 then 2 ^ d else 0)

lemma expRawQ_pos (d : ℕ) (v : Fin (2 * d + 2)) : 0 < expRawQ d v := by
  unfold expRawQ
  by_cases hv : v.val < 2 * d + 1
  · have := dOutCap_pos_of_lt_sink d v.val hv; omega
  · have : v.val = 2 * d + 1 := by omega
    simp [this, Nat.two_pow_pos d]

/-- Unnormalized attacker type mass `raw_p(θ)` for `θ : Fin (4*d + 2)` (`4*d + 1` edges + bypass). -/
def expRawP (d : ℕ) (θ : Fin (4 * d + 2)) : ℕ :=
  if h : θ.val < 4 * d + 1 then dCap d ⟨θ.val, h⟩ else 2 ^ d

lemma expRawP_pos (d : ℕ) (θ : Fin (4 * d + 2)) : 0 < expRawP d θ := by
  unfold expRawP
  split_ifs with h
  · exact (dEdge_bounds d ⟨θ.val, h⟩).2.2.2
  · exact Nat.two_pow_pos d

def expTotalMass (d : ℕ) : ℕ := ∑ θ : Fin (4 * d + 2), expRawP d θ

lemma expTotalMass_pos (d : ℕ) : 0 < expTotalMass d := by
  unfold expTotalMass
  exact Finset.sum_pos (fun θ _ => expRawP_pos d θ) Finset.univ_nonempty

/-- Rational scaling parameters for `expGame F d`:
  `D = 2^(d+2)`, `ε = 1 / (32 * (2*d + 2) * 2^d * D^2)` (still `O(d)` bits!). -/
def expD (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) : F := (2 ^ (d + 2) : ℕ)
def expEps (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) : F :=
  1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d)

lemma expD_pos (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) : 0 < expD F d := by
  unfold expD; positivity

lemma expEps_pos (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) : 0 < expEps F d := by
  unfold expEps
  have h1 : (0 : F) < ((2 * d + 2 : ℕ) : F) := by positivity
  have h2 : (0 : F) < ((2 ^ d : ℕ) : F) := by positivity
  have h3 := expD_pos F d
  positivity

/-- Explicit `O(d)`-bit Bayesian simple security game `expGame F d` (`m = 2d+2`, `k = 4d+2`)
with ONLY ONE non-unit slope entry (`θ = 4d+1`, `t = 2d+1`, `b = 1 + ε * D`) and shifted
bypass offset `C_byp = -2^d` keeping every equilibrium coverage in `[1/4, 13/16]`. -/
def expGame (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) : SecurityGame F (2 * d + 2) (4 * d + 2) where
  w t := (expTotalMass d : F) / (expRawQ d t : F)
  p θ := (expRawP d θ : F) / (expTotalMass d : F)
  a θ t :=
    if h : θ.val < 4 * d + 1 then
      let e : Fin (4 * d + 1) := ⟨θ.val, h⟩
      if t.val = dSrc d e then 10
      else if t.val = dDst d e then 10 - expEps F d * (dCost d e : F)
      else 10 - expEps F d * ((2 ^ (d + 4) : ℕ) : F)
    else
      if t.val = 2 * d then 10
      else if t.val = 2 * d + 1 then 10 + expEps F d * ((2 ^ d : ℕ) : F)
      else 10 - expEps F d * ((2 ^ (d + 4) : ℕ) : F)
  b θ t :=
    if θ.val = 4 * d + 1 ∧ t.val = 2 * d + 1 then 1 + expEps F d * expD F d else 1
  hw t := div_pos (Nat.cast_pos.mpr (expTotalMass_pos d)) (Nat.cast_pos.mpr (expRawQ_pos d t))
  hp θ := div_pos (Nat.cast_pos.mpr (expRawP_pos d θ)) (Nat.cast_pos.mpr (expTotalMass_pos d))
  hp_sum := by
    rw [← Finset.sum_div]
    have hpos : (expTotalMass d : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (expTotalMass_pos d))
    have hsum : (∑ θ : Fin (4 * d + 2), (expRawP d θ : F)) = (expTotalMass d : F) := by
      unfold expTotalMass; push_cast; rfl
    rw [hsum, div_self hpos]
  hb θ t := by
    split_ifs
    · have h1 := expEps_pos F d; have h2 := expD_pos F d; have h3 := mul_pos h1 h2; linarith
    · norm_num

/-- Exact rational equilibrium coverage `c^(j)` of `expGame F d` at step `j ≤ 2^d`. -/
def expTau (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) : F := ((2 * j : F) * (1 + expEps F d * expD F d) + ((2 ^ d : ℕ) : F)) / expD F d

def expCov (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (v : Fin (2 * d + 2)) : F :=
  expTau F d j - expEps F d * (dPot d j v : F)

/-- Exact rational equilibrium attacker strategy `x^(j)` of `expGame F d` at step `j ≤ 2^d`. -/
def expAtk (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (θ : Fin (4 * d + 2)) (t : Fin (2 * d + 2)) : F :=
  if h : θ.val < 4 * d + 1 then
    let e : Fin (4 * d + 1) := ⟨θ.val, h⟩
    if t.val = dSrc d e then ((dCap d e - dFlow d j e : ℕ) : F) / (dCap d e : F)
    else if t.val = dDst d e then (dFlow d j e : F) / (dCap d e : F)
    else 0
  else
    if t.val = 2 * d then (j : F) / ((2 ^ d : ℕ) : F)
    else if t.val = 2 * d + 1 then ((2 ^ d - j : ℕ) : F) / ((2 ^ d : ℕ) : F)
    else 0

lemma expCov_box (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) (v : Fin (2 * d + 2)) :
    (1 / 4 : F) ≤ expCov F d j v ∧ expCov F d j v ≤ 13 / 16 := by
  have hD_pos : 0 < expD F d := expD_pos F d
  have heps_pos : 0 < expEps F d := expEps_pos F d
  have hpot_le : (dPot d j v : F) ≤ (2 * j : F) := by
    exact_mod_cast dPot_le d j hj v
  have hj_le : (j : F) ≤ (2 ^ d : F) := by exact_mod_cast hj
  have hD_eq : expD F d = 4 * (2 ^ d : F) := by
    unfold expD; push_cast; ring
  have hm_ge : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) := by
    have : 2 ≤ 2 * d + 2 := by omega
    exact_mod_cast this
  have h2d_ge : (1 : F) ≤ (2 ^ d : F) := one_le_pow₀ (by norm_num)
  have hD_ge : (4 : F) ≤ expD F d := by linarith
  have hepsD_le : expEps F d * expD F d ≤ 1 / 256 := by
    unfold expEps
    have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
    have h2d_pos : (0 : F) < ((2 ^ d : ℕ) : F) := by positivity
    have hrew : 1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d) * expD F d =
        1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d) := by field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2d_eq : ((2 ^ d : ℕ) : F) = (2 ^ d : F) := by push_cast; rfl
    rw [h2d_eq]
    have hprod : (8 : F) ≤ ((2 * d + 2 : ℕ) : F) * (2 ^ d : F) * expD F d := by
      have h12 : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) * (2 ^ d : F) := by nlinarith
      nlinarith
    linarith
  have htau_split : expTau F d j = ((2 * j : F) + (2 ^ d : F)) / expD F d + (2 * j : F) * expEps F d := by
    unfold expTau
    have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
    push_cast
    field_simp
    ring
  constructor
  · unfold expCov
    rw [htau_split]
    have h1 : expEps F d * (dPot d j v : F) ≤ (2 * j : F) * expEps F d := by nlinarith
    have h2 : (1 / 4 : F) ≤ ((2 * j : F) + (2 ^ d : F)) / expD F d := by
      rw [div_le_div_iff₀ (by norm_num) hD_pos]
      have hj0 : (0 : F) ≤ (j : F) := Nat.cast_nonneg j
      linarith
    linarith
  · unfold expCov
    rw [htau_split]
    have hpot_nn : (0 : F) ≤ expEps F d * (dPot d j v : F) := by positivity
    have h1 : ((2 * j : F) + (2 ^ d : F)) / expD F d ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num)]
      linarith
    have h2 : (2 * j : F) * expEps F d ≤ 1 / 16 := by
      have h2j_le : (2 * j : F) ≤ expD F d := by linarith
      nlinarith
    linarith

lemma expCov_bounds (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) (v : Fin (2 * d + 2)) :
    0 < expCov F d j v ∧ expCov F d j v < 1 := by
  have ⟨h1, h2⟩ := expCov_box F d j hj v
  exact ⟨by linarith, by linarith⟩

/-- Helper: exact sum of `expAtk` over all targets `t` equals `1`. -/
lemma expAtk_sum (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) (θ : Fin (4 * d + 2)) :
    ∑ t : Fin (2 * d + 2), expAtk F d j θ t = 1 := by
  unfold expAtk
  split_ifs with h
  · set e : Fin (4 * d + 1) := ⟨θ.val, h⟩
    have ⟨hs, hd, hne, hcap_pos⟩ := dEdge_bounds d e
    have hfl_le : dFlow d j e ≤ dCap d e := dFlow_le_cap d j hj e
    let sFin : Fin (2 * d + 2) := ⟨dSrc d e, hs⟩
    let dFin : Fin (2 * d + 2) := ⟨dDst d e, hd⟩
    have hsd_ne : sFin ≠ dFin := fun heq => hne (congrArg Fin.val heq)
    have hsum : ∑ t : Fin (2 * d + 2),
        (if t.val = dSrc d e then ((dCap d e - dFlow d j e : ℕ) : F) / (dCap d e : F)
         else if t.val = dDst d e then (dFlow d j e : F) / (dCap d e : F)
         else 0) =
        ((dCap d e - dFlow d j e : ℕ) : F) / (dCap d e : F) +
          (dFlow d j e : F) / (dCap d e : F) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sFin)]
      have hs_val : sFin.val = dSrc d e := rfl
      simp only [hs_val, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single dFin]
      · simp [dFin, show dDst d e ≠ dSrc d e from Ne.symm hne]
      · intro t ht htd
        have hts : t ≠ sFin := (Finset.mem_erase.mp ht).1
        have ht1 : t.val ≠ dSrc d e := fun hv => hts (Fin.ext hv)
        have ht2 : t.val ≠ dDst d e := fun hv => htd (Fin.ext hv)
        simp [ht1, ht2]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hsd_ne, Finset.mem_univ _⟩) hnot
    rw [hsum, ← add_div]
    have hcap_ne : (dCap d e : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hcap_pos)
    have hnat : ((dCap d e - dFlow d j e : ℕ) : F) + (dFlow d j e : F) = (dCap d e : F) := by
      exact_mod_cast Nat.sub_add_cancel hfl_le
    rw [hnat, div_self hcap_ne]
  · let sFin : Fin (2 * d + 2) := ⟨2 * d, by omega⟩
    let tFin : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
    have hst_ne : sFin ≠ tFin := by
      intro heq
      have hval : (2 * d : ℕ) = 2 * d + 1 := congrArg Fin.val heq
      omega
    have hsum : ∑ t : Fin (2 * d + 2),
        (if t.val = 2 * d then (j : F) / ((2 ^ d : ℕ) : F)
         else if t.val = 2 * d + 1 then ((2 ^ d - j : ℕ) : F) / ((2 ^ d : ℕ) : F)
         else 0) =
        (j : F) / ((2 ^ d : ℕ) : F) + ((2 ^ d - j : ℕ) : F) / ((2 ^ d : ℕ) : F) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sFin)]
      simp only [sFin, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single tFin]
      · simp [tFin]
      · intro t ht htt
        have hts : t ≠ sFin := (Finset.mem_erase.mp ht).1
        have ht1 : t.val ≠ 2 * d := fun hv => hts (Fin.ext hv)
        have ht2 : t.val ≠ 2 * d + 1 := fun hv => htt (Fin.ext hv)
        simp [ht1, ht2]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hst_ne, Finset.mem_univ _⟩) hnot
    rw [hsum, ← add_div]
    have h2_ne : ((2 ^ d : ℕ) : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.two_pow_pos d))
    have hnat : (j : F) + ((2 ^ d - j : ℕ) : F) = ((2 ^ d : ℕ) : F) := by
      exact_mod_cast Nat.add_sub_of_le hj
    rw [hnat, div_self h2_ne]

/-- Exact defender marginal gain equals `1` on EVERY target `t` for EVERY `j ≤ 2^d`! -/
lemma expGame_defGain_eq_one (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) (t : Fin (2 * d + 2)) :
    defGain (expGame F d) (expAtk F d j) t = 1 := by
  unfold defGain atkMass expGame
  simp only
  have hsplit : ∑ θ : Fin (4 * d + 2),
      ((expRawP d θ : F) / (expTotalMass d : F)) * expAtk F d j θ t =
      ((∑ θ : Fin (4 * d + 1),
          (expRawP d ⟨θ.val, by omega⟩ : F) * expAtk F d j ⟨θ.val, by omega⟩ t) +
       (expRawP d ⟨4 * d + 1, by omega⟩ : F) * expAtk F d j ⟨4 * d + 1, by omega⟩ t) /
      (expTotalMass d : F) := by
    have h1 : ∀ θ : Fin (4 * d + 2),
        ((expRawP d θ : F) / (expTotalMass d : F)) * expAtk F d j θ t =
        ((expRawP d θ : F) * expAtk F d j θ t) / (expTotalMass d : F) := fun θ => div_mul_eq_mul_div _ _ _
    simp_rw [h1]
    rw [Fin.sum_univ_castSucc (n := 4 * d + 1), ← Finset.sum_div, ← add_div]
    rfl
  rw [hsplit]
  have hmain : ∑ e : Fin (4 * d + 1),
      (expRawP d ⟨e.val, by omega⟩ : F) * expAtk F d j ⟨e.val, by omega⟩ t =
      (dNetMass d j t.val : F) := by
    unfold dNetMass
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    have hne := (dEdge_bounds d e).2.2.1
    have hcap_ne : (dCap d e : F) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (dEdge_bounds d e).2.2.2)
    simp only [expRawP, expAtk, e.isLt, ↓reduceDIte]
    by_cases h1 : t.val = dSrc d e
    · have h2 : dDst d e ≠ dSrc d e := Ne.symm hne
      simp [h1, h2]
      field_simp
    · by_cases h2 : t.val = dDst d e
      · simp [h2, hne, Ne.symm hne]
        field_simp
      · have h1' : dSrc d e ≠ t.val := Ne.symm h1
        have h2' : dDst d e ≠ t.val := Ne.symm h2
        simp [h1, h2, h1', h2']
  have hbyp : (expRawP d ⟨4 * d + 1, by omega⟩ : F) * expAtk F d j ⟨4 * d + 1, by omega⟩ t =
      ((if t.val = 2 * d then j else 0) + (if t.val = 2 * d + 1 then 2 ^ d - j else 0) : ℕ) := by
    have h2_ne : ((2 ^ d : ℕ) : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.two_pow_pos d))
    simp only [expRawP, expAtk, lt_self_iff_false, ↓reduceDIte]
    by_cases h1 : t.val = 2 * d
    · simp [h1]; field_simp
    · by_cases h2 : t.val = 2 * d + 1
      · simp [h2]; field_simp
      · simp [h1, h2]
  rw [hmain, hbyp]
  have hcons := dFlow_conservation d j hj t.val t.isLt
  have htot_eq : (dNetMass d j t.val : F) +
      (((if t.val = 2 * d then j else 0) + (if t.val = 2 * d + 1 then 2 ^ d - j else 0) : ℕ) : F) =
      (expRawQ d t : F) := by
    unfold expRawQ
    exact_mod_cast (by
      split_ifs at hcons ⊢ <;> omega :
        dNetMass d j t.val +
          ((if t.val = 2 * d then j else 0) + (if t.val = 2 * d + 1 then 2 ^ d - j else 0)) =
          dOutCap d t.val + if t.val = 2 * d + 1 then 2 ^ d else 0)
  rw [htot_eq]
  have hq_ne : (expRawQ d t : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (expRawQ_pos d t))
  have hm_ne : (expTotalMass d : F) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (expTotalMass_pos d))
  field_simp

/-- **Theorem 3(a) (Exact Exponential Equilibrium Family)**: For EVERY `d : ℕ` and EVERY `j ≤ 2^d`,
`(expCov F d j, expAtk F d j)` is an EXACT rational `1`-equilibrium of `expGame F d` with strictly
interior coverages `0 < expCov F d j v < 1`. -/
theorem expGame_exact_BNE (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) :
    IsLambdaBNE (expGame F d) 1 (expCov F d j) (expAtk F d j) where
  hc_nonneg t := le_of_lt (expCov_bounds F d j hj t).1
  hc_le_one t := le_of_lt (expCov_bounds F d j hj t).2
  hx_nonneg θ t := by
    unfold expAtk
    split_ifs <;> positivity
  hx_sum θ := expAtk_sum F d j hj θ
  hdef_lo t _ := le_of_eq (expGame_defGain_eq_one F d j hj t).symm
  hdef_hi t _ := le_of_eq (expGame_defGain_eq_one F d j hj t)
  hatk_br θ t s hxpos := by
    have heps_pos : 0 < expEps F d := expEps_pos F d
    have hD_pos : 0 < expD F d := expD_pos F d
    have hj_le : (j : F) ≤ (2 ^ d : F) := by exact_mod_cast hj
    have hpot_s : (dPot d j s : F) ≤ (2 * j : F) := by exact_mod_cast dPot_le d j hj s
    have hpot_t : (dPot d j t : F) ≤ (2 * j : F) := by exact_mod_cast dPot_le d j hj t
    have hpot_s_bound : (dPot d j s : F) ≤ (2 ^ (d + 1) : F) := by
      have : (2 * j : F) ≤ (2 ^ (d + 1) : F) := by rw [pow_succ]; linarith
      linarith
    have hbig : ((2 ^ (d + 1) : ℕ) : F) + ((2 ^ d : ℕ) : F) ≤ ((2 ^ (d + 4) : ℕ) : F) := by
      push_cast
      have h1 : (0 : F) < (2 ^ d : F) := by positivity
      have : (2 : F) ^ (d + 1) = 2 * 2 ^ d := by ring
      have : (2 : F) ^ (d + 4) = 16 * 2 ^ d := by ring
      linarith
    by_cases hθ : θ.val < 4 * d + 1
    · -- Network edge e = (u, v) of G_d: b[θ, ·] ≡ 1 identically!
      set e : Fin (4 * d + 1) := ⟨θ.val, hθ⟩
      have hne := (dEdge_bounds d e).2.2.1
      have hcost_le : (dCost d e : F) ≤ ((2 ^ d : ℕ) : F) := by exact_mod_cast dEdge_cost_le d e
      have hcs := dFlow_complementary_slackness d j hj e
      have hb_all : ∀ r : Fin (2 * d + 2), (expGame F d).b θ r = 1 := by
        intro r; simp [expGame, show θ.val ≠ 4 * d + 1 by omega]
      have hutil_src : ∀ r : Fin (2 * d + 2), r.val = dSrc d e →
          atkUtil (expGame F d) (expCov F d j) θ r =
            10 - expTau F d j + expEps F d * (dPot d j r : F) := by
        intro r hr; unfold atkUtil expCov; rw [hb_all r]
        dsimp [expGame]; simp [hθ, e, hr]; ring
      have hutil_dst : ∀ r : Fin (2 * d + 2), r.val = dDst d e →
          atkUtil (expGame F d) (expCov F d j) θ r =
            10 - expTau F d j + expEps F d * ((dPot d j r : F) - (dCost d e : F)) := by
        intro r hr
        unfold atkUtil expCov; rw [hb_all r]
        dsimp [expGame]; simp [hθ, e, hr, Ne.symm hne]; ring
      have hutil_other : ∀ r : Fin (2 * d + 2), r.val ≠ dSrc d e → r.val ≠ dDst d e →
          atkUtil (expGame F d) (expCov F d j) θ r =
            10 - expTau F d j + expEps F d * ((dPot d j r : F) - ((2 ^ (d + 4) : ℕ) : F)) := by
        intro r h1 h2; unfold atkUtil expCov; rw [hb_all r]
        dsimp [expGame]; simp [hθ, e, h1, h2]; ring
      -- Determine whether t = src or t = dst from hxpos
      have ht_cases : (t.val = dSrc d e ∧ dFlow d j e < dCap d e) ∨
          (t.val = dDst d e ∧ 0 < dFlow d j e) := by
        simp only [expAtk, hθ, ↓reduceDIte] at hxpos
        split_ifs at hxpos with ht1 ht2
        · left
          refine ⟨ht1, ?_⟩
          have hpos_num : (0 : F) < ((dCap d e - dFlow d j e : ℕ) : F) := by
            by_contra hle; push Not at hle
            have h0 : ((dCap d e - dFlow d j e : ℕ) : F) = 0 :=
              le_antisymm hle (Nat.cast_nonneg _)
            rw [h0, zero_div] at hxpos; exact lt_irrefl 0 hxpos
          have : 0 < dCap d e - dFlow d j e := by exact_mod_cast hpos_num
          omega
        · right
          refine ⟨ht2, ?_⟩
          have hpos_num : (0 : F) < (dFlow d j e : F) := by
            by_contra hle; push Not at hle
            have h0 : (dFlow d j e : F) = 0 := le_antisymm hle (Nat.cast_nonneg _)
            rw [h0, zero_div] at hxpos; exact lt_irrefl 0 hxpos
          exact_mod_cast hpos_num
        · exact absurd hxpos (lt_irrefl 0)
      rcases ht_cases with ⟨ht_src, hfl_lt⟩ | ⟨ht_dst, hfl_pos⟩
      · rw [hutil_src t ht_src]
        have ht_eq : t = ⟨dSrc d e, (dEdge_bounds d e).1⟩ := Fin.ext ht_src
        by_cases hs1 : s.val = dSrc d e
        · rw [hutil_src s hs1, Fin.ext (hs1.trans ht_src.symm)]
        · by_cases hs2 : s.val = dDst d e
          · rw [hutil_dst s hs2]
            have hs_eq : s = ⟨dDst d e, (dEdge_bounds d e).2.1⟩ := Fin.ext hs2
            have hle_nat := hcs.1 hfl_lt
            have hle_q : (dPot d j s : F) ≤ (dCost d e : F) + (dPot d j t : F) := by
              rw [hs_eq, ht_eq]; exact_mod_cast hle_nat
            nlinarith
          · rw [hutil_other s hs1 hs2]
            have hp0 : (0 : F) ≤ (dPot d j t : F) := Nat.cast_nonneg _
            have h1 : (dPot d j s : F) - ((2 ^ (d + 4) : ℕ) : F) ≤ 0 := by
              have : ((2 ^ (d + 1) : ℕ) : F) = (2 ^ (d + 1) : F) := by push_cast; rfl
              have h2d_nn : (0 : F) ≤ ((2 ^ d : ℕ) : F) := Nat.cast_nonneg _
              linarith
            nlinarith
      · rw [hutil_dst t ht_dst]
        have ht_eq : t = ⟨dDst d e, (dEdge_bounds d e).2.1⟩ := Fin.ext ht_dst
        by_cases hs1 : s.val = dSrc d e
        · rw [hutil_src s hs1]
          have hs_eq : s = ⟨dSrc d e, (dEdge_bounds d e).1⟩ := Fin.ext hs1
          have hle_nat := hcs.2 hfl_pos
          have hle_q : (dCost d e : F) + (dPot d j s : F) ≤ (dPot d j t : F) := by
            rw [hs_eq, ht_eq]; exact_mod_cast hle_nat
          nlinarith
        · by_cases hs2 : s.val = dDst d e
          · rw [hutil_dst s hs2, Fin.ext (hs2.trans ht_dst.symm)]
          · rw [hutil_other s hs1 hs2]
            have hp0 : (0 : F) ≤ (dPot d j t : F) := Nat.cast_nonneg _
            have h1 : (dPot d j s : F) - ((2 ^ (d + 4) : ℕ) : F) ≤ -(dCost d e : F) := by
              have : ((2 ^ (d + 1) : ℕ) : F) = (2 ^ (d + 1) : F) := by push_cast; rfl
              linarith
            nlinarith
    · -- Bypass edge θ = 4d + 1: EXACT identity U(byp, S) = U(byp, T) = 10 - expTau F d j!
      have hθ_eq : θ.val = 4 * d + 1 := by omega
      have hutil_S : ∀ r : Fin (2 * d + 2), r.val = 2 * d →
          atkUtil (expGame F d) (expCov F d j) θ r = 10 - expTau F d j := by
        intro r hr
        have hpot0 : dPot d j r = 0 := by
          have : r = ⟨2 * d, by omega⟩ := Fin.ext hr
          rw [this]; exact dPot_source d j
        unfold atkUtil expCov
        dsimp [expGame]
        simp [hθ, hr, hpot0]
      have hutil_T : ∀ r : Fin (2 * d + 2), r.val = 2 * d + 1 →
          atkUtil (expGame F d) (expCov F d j) θ r = 10 - expTau F d j := by
        intro r hr
        have hpotT : dPot d j r = 2 * j := by
          have : r = ⟨2 * d + 1, by omega⟩ := Fin.ext hr
          rw [this]; exact dPot_sink d j
        unfold atkUtil expCov expTau
        dsimp [expGame]
        simp [hθ_eq, hr, hpotT]
        have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
        field_simp
        ring
      have hutil_other : ∀ r : Fin (2 * d + 2), r.val ≠ 2 * d → r.val ≠ 2 * d + 1 →
          atkUtil (expGame F d) (expCov F d j) θ r =
            10 - expTau F d j + expEps F d * ((dPot d j r : F) - ((2 ^ (d + 4) : ℕ) : F)) := by
        intro r h1 h2
        unfold atkUtil expCov
        dsimp [expGame]
        simp [hθ, h1, h2]
        ring
      -- From hxpos, t must be 2*d or 2*d+1, so U(byp, t) = 10 - expTau F d j!
      have ht_util : atkUtil (expGame F d) (expCov F d j) θ t = 10 - expTau F d j := by
        simp only [expAtk, hθ, ↓reduceDIte] at hxpos
        split_ifs at hxpos with ht1 ht2
        · exact hutil_S t ht1
        · exact hutil_T t ht2
        · exact absurd hxpos (lt_irrefl 0)
      rw [ht_util]
      by_cases hs1 : s.val = 2 * d
      · rw [hutil_S s hs1]
      · by_cases hs2 : s.val = 2 * d + 1
        · rw [hutil_T s hs2]
        · rw [hutil_other s hs1 hs2]
          have h1 : (dPot d j s : F) - ((2 ^ (d + 4) : ℕ) : F) ≤ 0 := by
            have : ((2 ^ (d + 1) : ℕ) : F) = (2 ^ (d + 1) : F) := by push_cast; rfl
            have h2d_nn : (0 : F) ≤ ((2 ^ d : ℕ) : F) := Nat.cast_nonneg _
            linarith
          nlinarith

/-- **Theorem 3(b) (Strictly Increasing Budgets)**: Along the `2^d + 1` exact equilibria
`(expCov F d j, expAtk F d j)` at constant `λ = 1`, the total coverage budget `∑ v, expCov F d j v`
is strictly increasing in `j`. -/
theorem expGame_strictly_increasing_budget (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j < 2 ^ d) :
    ∑ v : Fin (2 * d + 2), expCov F d j v < ∑ v : Fin (2 * d + 2), expCov F d (j + 1) v := by
  have hD_pos : 0 < expD F d := expD_pos F d
  have heps_pos : 0 < expEps F d := expEps_pos F d
  have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
  have hm_pos : (0 : F) < ((2 * d + 2 : ℕ) : F) := by positivity
  have hsum_eq : ∀ r : ℕ, ∑ v : Fin (2 * d + 2), expCov F d r v =
      ((2 * d + 2 : ℕ) : F) * expTau F d r - expEps F d * ∑ v : Fin (2 * d + 2), (dPot d r v : F) := by
    intro r
    unfold expCov
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_eq j, hsum_eq (j + 1)]
  have htau_diff : expTau F d (j + 1) - expTau F d j = 2 / expD F d + 2 * expEps F d := by
    unfold expTau; push_cast; field_simp; ring
  have hpot_nn : (0 : F) ≤ ∑ v : Fin (2 * d + 2), (dPot d j v : F) :=
    Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hpot_ub : ∑ v : Fin (2 * d + 2), (dPot d (j + 1) v : F) ≤
      ((2 * d + 2 : ℕ) : F) * (expD F d / 2) := by
    have hD_eq : expD F d = 4 * (2 ^ d : F) := by unfold expD; push_cast; ring
    have hle_each : ∀ v : Fin (2 * d + 2), (dPot d (j + 1) v : F) ≤ expD F d / 2 := by
      intro v
      have h1 : dPot d (j + 1) v ≤ 2 * (j + 1) := dPot_le d (j + 1) (by omega) v
      have h2 : (dPot d (j + 1) v : F) ≤ 2 * ((j + 1 : ℕ) : F) := by exact_mod_cast h1
      have h3 : ((j + 1 : ℕ) : F) ≤ (2 ^ d : F) := by exact_mod_cast (show j + 1 ≤ 2 ^ d by omega)
      linarith
    calc ∑ v : Fin (2 * d + 2), (dPot d (j + 1) v : F)
        ≤ ∑ _v : Fin (2 * d + 2), (expD F d / 2) := Finset.sum_le_sum fun v _ => hle_each v
      _ = ((2 * d + 2 : ℕ) : F) * (expD F d / 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have heps_pot : expEps F d * ∑ v : Fin (2 * d + 2), (dPot d (j + 1) v : F) ≤ 1 / (2 * expD F d) := by
    calc expEps F d * ∑ v : Fin (2 * d + 2), (dPot d (j + 1) v : F)
        ≤ expEps F d * (((2 * d + 2 : ℕ) : F) * (expD F d / 2)) :=
          mul_le_mul_of_nonneg_left hpot_ub (le_of_lt heps_pos)
      _ ≤ 1 / (2 * expD F d) := by
          unfold expEps
          have hm_ne : ((2 * d + 2 : ℕ) : F) ≠ 0 := ne_of_gt hm_pos
          have h2d_ge : (1 : F) ≤ ((2 ^ d : ℕ) : F) := by exact_mod_cast Nat.one_le_two_pow
          have h2d_pos : (0 : F) < ((2 ^ d : ℕ) : F) := by positivity
          have hrew : 1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d) *
              (((2 * d + 2 : ℕ) : F) * (expD F d / 2)) =
              1 / (64 * ((2 ^ d : ℕ) : F) * expD F d) := by field_simp; ring
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hmain_lb : 1 / (2 * expD F d) < ((2 * d + 2 : ℕ) : F) * (2 / expD F d + 2 * expEps F d) := by
    have h1 : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) := by
      have : 2 ≤ 2 * d + 2 := by omega
      exact_mod_cast this
    have h2 : 1 / (2 * expD F d) < 4 / expD F d := by
      rw [div_lt_div_iff₀ (by positivity) hD_pos]; linarith
    have h3 : 4 / expD F d ≤ ((2 * d + 2 : ℕ) : F) * (2 / expD F d) := by
      have h4eq : (4 : F) / expD F d = 2 * (2 / expD F d) := by ring
      have h2pos : (0 : F) < 2 / expD F d := by positivity
      rw [h4eq]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt h2pos)
    nlinarith
  nlinarith

lemma dSrc_zero (d : ℕ) : dSrc d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dSrc, dEdge]; exact ih

lemma dDst_zero (d : ℕ) : dDst d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dDst, dEdge]; exact ih

lemma dCap_zero (d : ℕ) : dCap d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dCap, dEdge]; exact ih

lemma dCost_zero (d : ℕ) : dCost d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dCost, dEdge]; exact ih

/-- **Theorem 3(c) (Single-Type `2^d`-Flip Theorem)**: The single base attacker type `θ = 0`
alternates deterministically between `0` and `1` on target `t = 1` across ALL `2^d + 1` equilibria! -/
theorem expGame_base_type_flips (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d) :
    expAtk F d j ⟨0, by omega⟩ ⟨1, by omega⟩ = if j % 2 = 0 then 0 else 1 := by
  have hfl := dFlow_base_parity d j hj
  have h0eq : (⟨0, by omega⟩ : Fin (4 * d + 1)) = 0 := rfl
  rw [h0eq] at hfl
  unfold expAtk
  simp only [Nat.zero_lt_succ, ↓reduceDIte, h0eq, dSrc_zero d, dDst_zero d, dCap_zero d, hfl,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.cast_one, div_one]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Theorem 3(d) (Rank-1 Plus Single Perturbed Entry)**: In `expGame F d`, EVERY entry
`(θ, t) ≠ (4d+1, 2d+1)` has unit slope `b θ t = 1`. -/
theorem expGame_single_perturbed_slope (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) (θ : Fin (4 * d + 2)) (t : Fin (2 * d + 2))
    (hne : ¬(θ.val = 4 * d + 1 ∧ t.val = 2 * d + 1)) :
    (expGame F d).b θ t = 1 := by
  simp [expGame, hne]

/-! ### Fixed-Budget Universal Support-Flip Theorem (Resolves Branch Selection Unconditionally!) -/

/-- Exact potential gap on the base edge `(0 → 1)`: `π(1) - π(0) = 0` for even `j`, `2` for odd `j`. -/
lemma dPot_base_diff (d j : ℕ) (hj : j ≤ 2 ^ d) :
    dPot d j ⟨1, by omega⟩ = dPot d j ⟨0, by omega⟩ + if j % 2 = 0 then 0 else 2 := by
  induction d generalizing j with
  | zero =>
    have hj1 : j ≤ 1 := by simpa using hj
    have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [dPot]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [dPot, show 1 < 2 * d + 2 by omega, show 0 < 2 * d + 2 by omega, ↓reduceDIte]
    by_cases hle : j ≤ 2 ^ d
    · simp only [hle, ↓reduceIte]
      exact ih j hle
    · simp only [hle, ↓reduceIte]
      have hih := ih (2 ^ (d + 1) - j) (by omega)
      have hmod : (2 ^ (d + 1) - j) % 2 = j % 2 := by omega
      rw [hmod] at hih
      omega

/-- Exact Stage-1 potential mod-4 alternation law on `N_d` (`d ≥ 1`, even `j ≤ 2^d`):
  - if `j % 4 = 0`, all four stage-1 vertices `{0, 1, 2, 3}` share equal potential `π(2)`;
  - if `j % 4 = 2`, `π(0) = π(1) = π(2) + 2` and `π(3) = π(2) + 4` (driving the `2 ε_G`
    macroscopic `c`-space oscillation of `c_2(η) - c_3(η)` across `j ≡ 0` vs `2 (mod 4)`). -/
theorem dPot_stage1_mod4 (d : ℕ) (hd : 1 ≤ d) (j : ℕ) (hj : j ≤ 2 ^ d) (heven : j % 2 = 0) :
    (j % 4 = 0 →
      dPot d j ⟨0, by omega⟩ = dPot d j ⟨2, by omega⟩ ∧
      dPot d j ⟨1, by omega⟩ = dPot d j ⟨2, by omega⟩ ∧
      dPot d j ⟨3, by omega⟩ = dPot d j ⟨2, by omega⟩) ∧
    (j % 4 = 2 →
      dPot d j ⟨0, by omega⟩ = dPot d j ⟨2, by omega⟩ + 2 ∧
      dPot d j ⟨1, by omega⟩ = dPot d j ⟨2, by omega⟩ + 2 ∧
      dPot d j ⟨3, by omega⟩ = dPot d j ⟨2, by omega⟩ + 4) := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hj2 : j ≤ 2 := by simpa using hj
      have hj_cases : j = 0 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl <;> simp [dPot]
    | succ k =>
      have hd_ge : 1 ≤ k + 1 := by omega
      have hpow4 : (2 ^ (k + 1 + 1)) % 4 = 0 := by
        have : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
        omega
      have hpow_eq : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      have hv0 : 0 < 2 * (k + 1) + 2 := by omega
      have hv1 : 1 < 2 * (k + 1) + 2 := by omega
      have hv2 : 2 < 2 * (k + 1) + 2 := by omega
      have hv3 : 3 < 2 * (k + 1) + 2 := by omega
      by_cases hle : j ≤ 2 ^ (k + 1)
      · have hih := ih hd_ge j hle heven
        have h0 : dPot (k + 1 + 1) j ⟨0, by omega⟩ = dPot (k + 1) j ⟨0, hv0⟩ := by simp [dPot, hv0, hle]
        have h1 : dPot (k + 1 + 1) j ⟨1, by omega⟩ = dPot (k + 1) j ⟨1, hv1⟩ := by simp [dPot, hv1, hle]
        have h2 : dPot (k + 1 + 1) j ⟨2, by omega⟩ = dPot (k + 1) j ⟨2, hv2⟩ := by simp [dPot, hv2, hle]
        have h3 : dPot (k + 1 + 1) j ⟨3, by omega⟩ = dPot (k + 1) j ⟨3, hv3⟩ := by simp [dPot, hv3, hle]
        rw [h0, h1, h2, h3]
        exact hih
      · set j' : ℕ := 2 ^ (k + 1 + 1) - j
        have hj'_le : j' ≤ 2 ^ (k + 1) := by omega
        have hj'_even : j' % 2 = 0 := by omega
        have hih := ih hd_ge j' hj'_le hj'_even
        have h0 : dPot (k + 1 + 1) j ⟨0, by omega⟩ = (2 * j - 2 ^ (k + 1 + 1)) + dPot (k + 1) j' ⟨0, hv0⟩ := by
          simp [dPot, hv0, hle, j']
        have h1 : dPot (k + 1 + 1) j ⟨1, by omega⟩ = (2 * j - 2 ^ (k + 1 + 1)) + dPot (k + 1) j' ⟨1, hv1⟩ := by
          simp [dPot, hv1, hle, j']
        have h2 : dPot (k + 1 + 1) j ⟨2, by omega⟩ = (2 * j - 2 ^ (k + 1 + 1)) + dPot (k + 1) j' ⟨2, hv2⟩ := by
          simp [dPot, hv2, hle, j']
        have h3 : dPot (k + 1 + 1) j ⟨3, by omega⟩ = (2 * j - 2 ^ (k + 1 + 1)) + dPot (k + 1) j' ⟨3, hv3⟩ := by
          simp [dPot, hv3, hle, j']
        rw [h0, h1, h2, h3]
        constructor
        · intro hm0
          have hm0' : j' % 4 = 0 := by omega
          have ⟨e0, e1, e3⟩ := hih.1 hm0'
          exact ⟨by omega, by omega, by omega⟩
        · intro hm2
          have hm2' : j' % 4 = 2 := by omega
          have ⟨e0, e1, e3⟩ := hih.2 hm2'
          exact ⟨by omega, by omega, by omega⟩

/-- Every `IsBayesNash` with budget strictly in `(0, m)` is an `IsLambdaBNE` for some `lam`. -/
lemma IsBayesNash.exists_isLambdaBNE {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} {G : SecurityGame F m k} {r : F}
    {c : Fin m → F} {x : Fin k → Fin m → F}
    (h : IsBayesNash G r c x) (hr_lt : r < (m : F)) :
    ∃ lam : F, IsLambdaBNE G lam c x := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun s => c s < 1)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall1 : ∀ s : Fin m, 1 ≤ c s := by
      intro s
      by_contra hlt; push Not at hlt
      have : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hempty] at this; exact Finset.notMem_empty s this
    have hsum_ge : (m : F) ≤ ∑ s : Fin m, c s := by
      calc (m : F) = ∑ _s : Fin m, (1 : F) := by simp
        _ ≤ ∑ s : Fin m, c s := Finset.sum_le_sum fun s _ => hall1 s
    linarith [h.hc_sum]
  let lam : F := S.sup' hS_ne (fun s => defGain G x s)
  refine ⟨lam, ⟨h.hc_nonneg, h.hc_le_one, h.hx_nonneg, h.hx_sum, h.hatk_br, ?_, ?_⟩⟩
  · intro t ht
    exact Finset.sup'_le hS_ne _ fun s hs => h.hdef_br t s ht (Finset.mem_filter.mp hs).2
  · intro s hs
    exact Finset.le_sup' (fun s => defGain G x s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

/-- Sum of `atkMass` over all targets equals `1` for any valid attacker strategy. -/
lemma atkMass_sum_eq_one {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) {x : Fin k → Fin m → F}
    (hx_sum : ∀ θ, ∑ t, x θ t = 1) :
    ∑ t : Fin m, atkMass G x t = 1 := by
  unfold atkMass
  rw [Finset.sum_comm]
  have h1 : ∀ θ : Fin k, ∑ t : Fin m, G.p θ * x θ t = G.p θ := by
    intro θ; rw [← Finset.mul_sum, hx_sum θ, mul_one]
  simp_rw [h1]
  exact G.hp_sum

/-- Sum of `1 / w_t` on `expGame F d` equals `1`. -/
lemma expGame_inv_w_sum (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) :
    ∑ t : Fin (2 * d + 2), (1 / (expGame F d).w t) = 1 := by
  have h0 := expGame_defGain_eq_one F d 0 (Nat.zero_le _)
  have hterm : ∀ t : Fin (2 * d + 2), 1 / (expGame F d).w t = atkMass (expGame F d) (expAtk F d 0) t := by
    intro t
    have hg := h0 t
    unfold defGain at hg
    have hw_ne : (expGame F d).w t ≠ 0 := ne_of_gt ((expGame F d).hw t)
    field_simp
    linarith
  simp_rw [hterm]
  exact atkMass_sum_eq_one (expGame F d) (expAtk_sum F d 0 (Nat.zero_le _))

/-- Helper: best-response expectation inequality for any distribution `y` against a BR `x`. -/
lemma atkBR_sum_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ} (G : SecurityGame F m k) {c : Fin m → F} {x y : Fin k → Fin m → F}
    (hx_nn : ∀ θ t, 0 ≤ x θ t) (hx_sum : ∀ θ, ∑ t, x θ t = 1)
    (hy_nn : ∀ θ t, 0 ≤ y θ t) (hy_sum : ∀ θ, ∑ t, y θ t = 1)
    (hbr : ∀ θ t s, 0 < x θ t → atkUtil G c θ s ≤ atkUtil G c θ t) (θ : Fin k) :
    ∑ t : Fin m, y θ t * atkUtil G c θ t ≤ ∑ t : Fin m, x θ t * atkUtil G c θ t := by
  have hex : ∃ t₀ : Fin m, 0 < x θ t₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ t : Fin m, x θ t ≤ 0 := Finset.sum_nonpos fun t _ => hall t
    linarith [hx_sum θ]
  obtain ⟨t₀, ht₀⟩ := hex
  have hle_y : ∑ t : Fin m, y θ t * atkUtil G c θ t ≤ atkUtil G c θ t₀ := by
    calc ∑ t : Fin m, y θ t * atkUtil G c θ t
        ≤ ∑ t : Fin m, y θ t * atkUtil G c θ t₀ :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hbr θ t₀ t ht₀) (hy_nn θ t)
      _ = (∑ t : Fin m, y θ t) * atkUtil G c θ t₀ := by rw [← Finset.sum_mul]
      _ = atkUtil G c θ t₀ := by rw [hy_sum θ, one_mul]
  have heq_x : ∑ t : Fin m, x θ t * atkUtil G c θ t = atkUtil G c θ t₀ := by
    have hterm : ∀ t : Fin m, x θ t * atkUtil G c θ t = x θ t * atkUtil G c θ t₀ := by
      intro t
      by_cases hpos : 0 < x θ t
      · have h1 := hbr θ t₀ t ht₀
        have h2 := hbr θ t t₀ hpos
        rw [le_antisymm h1 h2]
      · have h0 : x θ t = 0 := le_antisymm (not_lt.mp hpos) (hx_nn θ t)
        simp [h0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hx_sum θ, one_mul]
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 4.3 (Budget-Parametric Universal Support-Flip Theorem — Branch-Selection Free!)**:
For EVERY `d : ℕ`, EVERY `j ≤ 2^d`, and EVERY Bayes–Nash equilibrium `(c, x)` of `expGame F d`
at total coverage budget `r_j = ∑ v, expCov F d j v` (regardless of equilibrium branch or tie-breaking!),
we have `IsLambdaBNE (expGame F d) 1 c x`, `∀ v, 0 < c v ∧ c v < 1`, and
  `|x 0 1 - (if j % 2 = 0 then 0 else 1)| ≤ 1 / 4`.
Combined with `expGame_budget_lt_m_sub_one` (`0 < r_0 < ... < r_{2^d} < m - 1` for `d ≥ 2`),
ANY continuous budget-increasing equilibrium continuation path of the single game `expGame F d`
from budget `0` to `r_target = m - 1` MUST flip `x 0 1` across `[≤ 1/4, ≥ 3/4]` at least `2^d` times! -/
theorem expGame_all_BNE_flip (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d j : ℕ) (hj : j ≤ 2 ^ d)
    {c : Fin (2 * d + 2) → F} {x : Fin (4 * d + 2) → Fin (2 * d + 2) → F}
    (hbne : IsBayesNash (expGame F d) (∑ v, expCov F d j v) c x) :
    IsLambdaBNE (expGame F d) 1 c x ∧
    (∀ v : Fin (2 * d + 2), 0 < c v ∧ c v < 1) ∧
    |x ⟨0, by omega⟩ ⟨1, by omega⟩ - (if j % 2 = 0 then (0 : F) else 1)| ≤ 1 / 4 := by
  have hD_pos : 0 < expD F d := expD_pos F d
  have heps_pos : 0 < expEps F d := expEps_pos F d
  have hD_eq : expD F d = 4 * (2 ^ d : F) := by unfold expD; push_cast; ring
  have h2d_pos : (0 : F) < ((2 ^ d : ℕ) : F) := by positivity
  have hm_pos : (0 : F) < ((2 * d + 2 : ℕ) : F) := by positivity
  -- Step 1: r_j ∈ [m/4, 13m/16] ⊂ (0, m), so ∃ lam with IsLambdaBNE (expGame F d) lam c x
  have hr_lo : ((2 * d + 2 : ℕ) : F) * (1 / 4) ≤ ∑ v, expCov F d j v := by
    calc ((2 * d + 2 : ℕ) : F) * (1 / 4) = ∑ _v : Fin (2 * d + 2), (1 / 4 : F) := by simp
      _ ≤ ∑ v, expCov F d j v := Finset.sum_le_sum fun v _ => (expCov_box F d j hj v).1
  have hr_hi : ∑ v, expCov F d j v ≤ ((2 * d + 2 : ℕ) : F) * (13 / 16) := by
    calc ∑ v, expCov F d j v ≤ ∑ _v : Fin (2 * d + 2), (13 / 16 : F) :=
          Finset.sum_le_sum fun v _ => (expCov_box F d j hj v).2
      _ = ((2 * d + 2 : ℕ) : F) * (13 / 16) := by simp
  obtain ⟨lam, hlam_bne⟩ := hbne.exists_isLambdaBNE (by linarith)
  -- Step 2: Prove lam = 1 via Theorem 1 (lambda_monotonicity)!
  have href_bne : IsLambdaBNE (expGame F d) 1 (expCov F d j) (expAtk F d j) := expGame_exact_BNE F d j hj
  have hlam_eq_one : lam = 1 := by
    by_contra hne_lam
    rcases lt_or_gt_of_ne hne_lam with hlt | hgt
    · have hge : ∀ v, expCov F d j v ≤ c v := lambda_monotonicity (expGame F d) hlam_bne href_bne hlt
      have heq_c : ∀ v, c v = expCov F d j v := by
        intro v
        by_contra hne
        have hstrict : expCov F d j v < c v := lt_of_le_of_ne (hge v) (Ne.symm hne)
        have hsum_lt : ∑ u, expCov F d j u < ∑ u, c u :=
          Finset.sum_lt_sum (fun u _ => hge u) ⟨v, Finset.mem_univ v, hstrict⟩
        linarith [hbne.hc_sum]
      have hall_mass : ∀ v, atkMass (expGame F d) x v = lam * (1 / (expGame F d).w v) := by
        intro v
        have ⟨hc0, hc1⟩ := expCov_bounds F d j hj v
        rw [← heq_c v] at hc0 hc1
        have hdg : defGain (expGame F d) x v = lam :=
          le_antisymm (hlam_bne.hdef_hi v hc1) (hlam_bne.hdef_lo v hc0)
        unfold defGain at hdg
        have hw_ne : (expGame F d).w v ≠ 0 := ne_of_gt ((expGame F d).hw v)
        field_simp; linarith
      have hsum1 := atkMass_sum_eq_one (expGame F d) hbne.hx_sum
      simp_rw [hall_mass] at hsum1
      rw [← Finset.mul_sum, expGame_inv_w_sum F d, mul_one] at hsum1
      linarith
    · have hle : ∀ v, c v ≤ expCov F d j v := lambda_monotonicity (expGame F d) href_bne hlam_bne hgt
      have heq_c : ∀ v, c v = expCov F d j v := by
        intro v
        by_contra hne
        have hstrict : c v < expCov F d j v := lt_of_le_of_ne (hle v) hne
        have hsum_lt : ∑ u, c u < ∑ u, expCov F d j u :=
          Finset.sum_lt_sum (fun u _ => hle u) ⟨v, Finset.mem_univ v, hstrict⟩
        linarith [hbne.hc_sum]
      have hall_mass : ∀ v, atkMass (expGame F d) x v = lam * (1 / (expGame F d).w v) := by
        intro v
        have ⟨hc0, hc1⟩ := expCov_bounds F d j hj v
        rw [← heq_c v] at hc0 hc1
        have hdg : defGain (expGame F d) x v = lam :=
          le_antisymm (hlam_bne.hdef_hi v hc1) (hlam_bne.hdef_lo v hc0)
        unfold defGain at hdg
        have hw_ne : (expGame F d).w v ≠ 0 := ne_of_gt ((expGame F d).hw v)
        field_simp; linarith
      have hsum1 := atkMass_sum_eq_one (expGame F d) hbne.hx_sum
      simp_rw [hall_mass] at hsum1
      rw [← Finset.mul_sum, expGame_inv_w_sum F d, mul_one] at hsum1
      linarith
  subst hlam_eq_one
  -- Step 3: Universal diameter bound: ∀ u t, c u - c t ≤ expEps F d * (6 * expD F d)
  have ha_le : ∀ θ u, (expGame F d).a θ u ≤ 10 + expEps F d * ((2 ^ d : ℕ) : F) := by
    intro θ u
    dsimp [expGame]
    split_ifs with h1
    · have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
    · have : (0 : F) ≤ expEps F d * (dCost d ⟨θ.val, h1⟩ : F) := by positivity
      have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
    · have : (0 : F) ≤ expEps F d * ((2 ^ (d + 4) : ℕ) : F) := by positivity
      have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
    · have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
    · exact le_rfl
    · have : (0 : F) ≤ expEps F d * ((2 ^ (d + 4) : ℕ) : F) := by positivity
      have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
  have ha_ge : ∀ θ t, 10 - expEps F d * ((2 ^ (d + 4) : ℕ) : F) ≤ (expGame F d).a θ t := by
    intro θ t
    dsimp [expGame]
    split_ifs with h1
    · have : (0 : F) ≤ expEps F d * ((2 ^ (d + 4) : ℕ) : F) := by positivity
      linarith
    · have hcle : (dCost d ⟨θ.val, h1⟩ : F) ≤ ((2 ^ (d + 4) : ℕ) : F) := by
        have h1' : dCost d ⟨θ.val, h1⟩ ≤ 2 ^ d := dEdge_cost_le d ⟨θ.val, h1⟩
        have h2' : 2 ^ d ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast le_trans h1' h2'
      nlinarith
    · exact le_rfl
    · have : (0 : F) ≤ expEps F d * ((2 ^ (d + 4) : ℕ) : F) := by positivity
      linarith
    · have : (0 : F) ≤ expEps F d * ((2 ^ (d + 4) : ℕ) : F) := by positivity
      have : (0 : F) ≤ expEps F d * ((2 ^ d : ℕ) : F) := by positivity
      linarith
    · exact le_rfl
  have hb_ge : ∀ θ u, 1 ≤ (expGame F d).b θ u := by
    intro θ u; dsimp [expGame]; split_ifs
    · have : 0 ≤ expEps F d * expD F d := by positivity
      linarith
    · exact le_rfl
  have hb_le : ∀ θ t, (expGame F d).b θ t ≤ 1 + expEps F d * expD F d := by
    intro θ t; dsimp [expGame]; split_ifs
    · exact le_rfl
    · have : 0 ≤ expEps F d * expD F d := by positivity
      linarith
  have hdiam : ∀ u t : Fin (2 * d + 2), c u - c t ≤ expEps F d * (6 * expD F d) := by
    intro u t
    by_cases hcu : c u = 0
    · have hct : 0 ≤ c t := hbne.hc_nonneg t
      have hrhs : 0 ≤ expEps F d * (6 * expD F d) := by positivity
      linarith
    · have hcu_pos : 0 < c u := lt_of_le_of_ne (hbne.hc_nonneg u) (Ne.symm hcu)
      have hdg : 1 ≤ defGain (expGame F d) x u := hlam_bne.hdef_lo u hcu_pos
      have hmass_pos : 0 < atkMass (expGame F d) x u := by
        unfold defGain at hdg
        by_contra hle; push Not at hle
        have : (expGame F d).w u * atkMass (expGame F d) x u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt ((expGame F d).hw u)) hle
        linarith
      have hex_θ : ∃ θ : Fin (4 * d + 2), 0 < x θ u := by
        by_contra hall; push Not at hall
        have h0 : atkMass (expGame F d) x u ≤ 0 :=
          Finset.sum_nonpos fun θ _ =>
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ((expGame F d).hp θ)) (hall θ)
        linarith
      obtain ⟨θ, hxθ⟩ := hex_θ
      have hbr := hbne.hatk_br θ u t hxθ
      unfold atkUtil at hbr
      have h1 : (expGame F d).a θ u - (expGame F d).b θ u * c u ≤
          10 + expEps F d * ((2 ^ d : ℕ) : F) - c u := by
        have := ha_le θ u
        have := mul_le_mul_of_nonneg_right (hb_ge θ u) (hbne.hc_nonneg u)
        linarith
      have h2 : 10 - expEps F d * ((2 ^ (d + 4) : ℕ) : F) - (c t + expEps F d * expD F d) ≤
          (expGame F d).a θ t - (expGame F d).b θ t * c t := by
        have := ha_ge θ t
        have hbt : (expGame F d).b θ t * c t ≤ (1 + expEps F d * expD F d) * c t :=
          mul_le_mul_of_nonneg_right (hb_le θ t) (hbne.hc_nonneg t)
        have hct1 : expEps F d * expD F d * c t ≤ expEps F d * expD F d :=
          mul_le_of_le_one_right (by positivity) (hbne.hc_le_one t)
        have hdist : (1 + expEps F d * expD F d) * c t = c t + expEps F d * expD F d * c t := by ring
        linarith
      have hpow_bound : ((2 ^ (d + 4) : ℕ) : F) + ((2 ^ d : ℕ) : F) + expD F d ≤ 6 * expD F d := by
        push_cast
        have h4 : (2 : F) ^ (d + 4) = 4 * expD F d := by rw [hD_eq]; ring
        have h1' : (2 : F) ^ d ≤ expD F d := by linarith
        linarith
      nlinarith
  -- Step 4: Every c v ∈ (0, 1), atkMass x v = atkMass (expAtk F d j) v, and |c T - expCov T| ≤ 12*eps*D!
  have heps6D : expEps F d * (6 * expD F d) ≤ 1 / 32 := by
    unfold expEps
    have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
    have hm_ge : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) := by
      have : 2 ≤ 2 * d + 2 := by omega
      exact_mod_cast this
    have h2d_ge : (1 : F) ≤ ((2 ^ d : ℕ) : F) := by exact_mod_cast Nat.one_le_two_pow
    have hD_ge : (4 : F) ≤ expD F d := by
      have : (1 : F) ≤ (2 ^ d : F) := one_le_pow₀ (by norm_num)
      linarith
    have hrew : 1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d) *
        (6 * expD F d) = 6 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod : (8 : F) ≤ ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d := by
      have h12 : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) := by nlinarith
      nlinarith
    linarith
  have hc_avg_bound : ∀ u : Fin (2 * d + 2),
      ((2 * d + 2 : ℕ) : F) * c u - ∑ v, expCov F d j v ≤
        ((2 * d + 2 : ℕ) : F) * (expEps F d * (6 * expD F d)) ∧
      ∑ v, expCov F d j v - ((2 * d + 2 : ℕ) : F) * c u ≤
        ((2 * d + 2 : ℕ) : F) * (expEps F d * (6 * expD F d)) := by
    intro u
    constructor
    · have hsum : ∑ t : Fin (2 * d + 2), (c u - c t) ≤
          ∑ _t : Fin (2 * d + 2), (expEps F d * (6 * expD F d)) :=
        Finset.sum_le_sum fun t _ => hdiam u t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hbne.hc_sum] at hsum
      exact hsum
    · have hsum : ∑ t : Fin (2 * d + 2), (c t - c u) ≤
          ∑ _t : Fin (2 * d + 2), (expEps F d * (6 * expD F d)) :=
        Finset.sum_le_sum fun t _ => hdiam t u
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hbne.hc_sum] at hsum
      exact hsum
  have hc_interior : ∀ u : Fin (2 * d + 2), 0 < c u ∧ c u < 1 := by
    intro u
    have ⟨hhi, hlo⟩ := hc_avg_bound u
    constructor <;> nlinarith
  have hmass_eq : ∀ v : Fin (2 * d + 2),
      atkMass (expGame F d) x v = atkMass (expGame F d) (expAtk F d j) v := by
    intro v
    have ⟨hc0, hc1⟩ := hc_interior v
    have hdg_x : defGain (expGame F d) x v = 1 :=
      le_antisymm (hlam_bne.hdef_hi v hc1) (hlam_bne.hdef_lo v hc0)
    have hdg_ref : defGain (expGame F d) (expAtk F d j) v = 1 := expGame_defGain_eq_one F d j hj v
    unfold defGain at hdg_x hdg_ref
    exact mul_left_cancel₀ (ne_of_gt ((expGame F d).hw v)) (hdg_x.trans hdg_ref.symm)
  -- Bound |c T_d - expCov F d j T_d| ≤ 12 * eps * D
  let tSink : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
  have hcov_diam : ∀ u t : Fin (2 * d + 2),
      expCov F d j u - expCov F d j t ≤ expEps F d * (6 * expD F d) := by
    intro u t
    unfold expCov
    have hpu : (0 : F) ≤ (dPot d j u : F) := Nat.cast_nonneg _
    have hpt : (dPot d j t : F) ≤ (2 * j : F) := by exact_mod_cast dPot_le d j hj t
    have h2j : (2 * j : F) ≤ expD F d := by
      have : (j : F) ≤ (2 ^ d : F) := by exact_mod_cast hj
      linarith
    nlinarith
  have href_avg :
      ((2 * d + 2 : ℕ) : F) * expCov F d j tSink - ∑ v, expCov F d j v ≤
        ((2 * d + 2 : ℕ) : F) * (expEps F d * (6 * expD F d)) ∧
      ∑ v, expCov F d j v - ((2 * d + 2 : ℕ) : F) * expCov F d j tSink ≤
        ((2 * d + 2 : ℕ) : F) * (expEps F d * (6 * expD F d)) := by
    constructor
    · have hsum : ∑ t : Fin (2 * d + 2), (expCov F d j tSink - expCov F d j t) ≤
          ∑ _t : Fin (2 * d + 2), (expEps F d * (6 * expD F d)) :=
        Finset.sum_le_sum fun t _ => hcov_diam tSink t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      exact hsum
    · have hsum : ∑ t : Fin (2 * d + 2), (expCov F d j t - expCov F d j tSink) ≤
          ∑ _t : Fin (2 * d + 2), (expEps F d * (6 * expD F d)) :=
        Finset.sum_le_sum fun t _ => hcov_diam t tSink
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      exact hsum
  have hcT_diff : |c tSink - expCov F d j tSink| ≤ expEps F d * (12 * expD F d) := by
    have ⟨h1, h2⟩ := hc_avg_bound tSink
    have ⟨h3, h4⟩ := href_avg
    rw [abs_le]
    constructor <;> nlinarith
  -- Step 5: Exact zero-error duality inequality!
  let Sgap : F := ∑ θ : Fin (4 * d + 2),
      (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
        (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) (expCov F d j) θ t
  -- 5(a) Upper bound: Sgap ≤ p(byp) * eps * D * |c T_d - expCov T_d|
  have hS_upper : Sgap ≤
      (expGame F d).p ⟨4 * d + 1, by omega⟩ * (expEps F d * expD F d * (expEps F d * (12 * expD F d))) := by
    have hsplit_util : ∀ θ t,
        atkUtil (expGame F d) (expCov F d j) θ t =
        atkUtil (expGame F d) c θ t + (c t - expCov F d j t) +
          (if θ.val = 4 * d + 1 ∧ t.val = 2 * d + 1 then
            expEps F d * expD F d * (c t - expCov F d j t) else 0) := by
      intro θ t
      unfold atkUtil
      dsimp [expGame]
      split_ifs <;> ring
    have hbr_nonpos : ∑ θ : Fin (4 * d + 2), (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
        (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) c θ t ≤ 0 := by
      refine Finset.sum_nonpos fun θ _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt ((expGame F d).hp θ)) ?_
      have hle := atkBR_sum_le (expGame F d) hbne.hx_nonneg hbne.hx_sum
        href_bne.hx_nonneg href_bne.hx_sum hbne.hatk_br θ
      have hsub : ∑ t, (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) c θ t =
          (∑ t, expAtk F d j θ t * atkUtil (expGame F d) c θ t) -
          (∑ t, x θ t * atkUtil (expGame F d) c θ t) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hcancel_zero : ∑ θ : Fin (4 * d + 2), (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
        (expAtk F d j θ t - x θ t) * (c t - expCov F d j t) = 0 := by
      trans ∑ t : Fin (2 * d + 2),
          (atkMass (expGame F d) (expAtk F d j) t - atkMass (expGame F d) x t) * (c t - expCov F d j t)
      · have h1 : ∀ θ : Fin (4 * d + 2),
            (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
              (expAtk F d j θ t - x θ t) * (c t - expCov F d j t) =
            ∑ t : Fin (2 * d + 2),
              ((expGame F d).p θ * expAtk F d j θ t - (expGame F d).p θ * x θ t) * (c t - expCov F d j t) := by
          intro θ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold atkMass
        rw [← Finset.sum_sub_distrib, ← Finset.sum_mul]
      · refine Finset.sum_eq_zero fun t _ => ?_
        rw [hmass_eq t, sub_self, zero_mul]
    let θByp : Fin (4 * d + 2) := ⟨4 * d + 1, by omega⟩
    have hbyp_only : ∑ θ : Fin (4 * d + 2), (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
        (expAtk F d j θ t - x θ t) *
          (if θ.val = 4 * d + 1 ∧ t.val = 2 * d + 1 then
            expEps F d * expD F d * (c t - expCov F d j t) else 0) =
        (expGame F d).p θByp * (expAtk F d j θByp tSink - x θByp tSink) *
          (expEps F d * expD F d * (c tSink - expCov F d j tSink)) := by
      rw [Finset.sum_eq_single θByp]
      · rw [Finset.sum_eq_single tSink]
        · simp only [θByp, tSink, and_self, ↓reduceIte]; ring
        · intro t _ hne_t
          have hv : t.val ≠ 2 * d + 1 := fun h => hne_t (Fin.ext h)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro θ _ hne_θ
        have hv : θ.val ≠ 4 * d + 1 := fun h => hne_θ (Fin.ext h)
        simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hS_eq : Sgap =
        (∑ θ, (expGame F d).p θ * ∑ t, (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) c θ t) +
        (∑ θ, (expGame F d).p θ * ∑ t, (expAtk F d j θ t - x θ t) * (c t - expCov F d j t)) +
        (∑ θ, (expGame F d).p θ * ∑ t, (expAtk F d j θ t - x θ t) *
          (if θ.val = 4 * d + 1 ∧ t.val = 2 * d + 1 then
            expEps F d * expD F d * (c t - expCov F d j t) else 0)) := by
      unfold Sgap
      simp_rw [hsplit_util]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hS_eq, hcancel_zero, hbyp_only]
    have hxdiff_abs : |expAtk F d j θByp tSink - x θByp tSink| ≤ 1 := by
      have h1 : 0 ≤ expAtk F d j θByp tSink := href_bne.hx_nonneg θByp tSink
      have h2 : expAtk F d j θByp tSink ≤ 1 := by
        calc expAtk F d j θByp tSink ≤ ∑ t, expAtk F d j θByp t :=
              Finset.single_le_sum (fun t _ => href_bne.hx_nonneg θByp t) (Finset.mem_univ _)
          _ = 1 := href_bne.hx_sum θByp
      have h3 : 0 ≤ x θByp tSink := hbne.hx_nonneg θByp tSink
      have h4 : x θByp tSink ≤ 1 := by
        calc x θByp tSink ≤ ∑ t, x θByp t :=
              Finset.single_le_sum (fun t _ => hbne.hx_nonneg θByp t) (Finset.mem_univ _)
          _ = 1 := hbne.hx_sum θByp
      rw [abs_le]; constructor <;> linarith
    have hprod_le : (expAtk F d j θByp tSink - x θByp tSink) *
        (expEps F d * expD F d * (c tSink - expCov F d j tSink)) ≤
        expEps F d * expD F d * (expEps F d * (12 * expD F d)) := by
      calc (expAtk F d j θByp tSink - x θByp tSink) *
            (expEps F d * expD F d * (c tSink - expCov F d j tSink))
          ≤ |(expAtk F d j θByp tSink - x θByp tSink) *
              (expEps F d * expD F d * (c tSink - expCov F d j tSink))| := le_abs_self _
        _ = |expAtk F d j θByp tSink - x θByp tSink| *
            (|expEps F d * expD F d| * |c tSink - expCov F d j tSink|) := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (expEps F d * expD F d * (expEps F d * (12 * expD F d))) := by
            rw [abs_of_pos (mul_pos heps_pos hD_pos)]
            refine mul_le_mul hxdiff_abs
              (mul_le_mul_of_nonneg_left hcT_diff (le_of_lt (mul_pos heps_pos hD_pos)))
              (by positivity) (by norm_num)
        _ = expEps F d * expD F d * (expEps F d * (12 * expD F d)) := one_mul _
    have hp_pos := (expGame F d).hp θByp
    nlinarith
  -- 5(b) Lower bound: Sgap ≥ p(0) * eps * |x 0 1 - (j % 2)|
  let θ0 : Fin (4 * d + 2) := ⟨0, by omega⟩
  let v0 : Fin (2 * d + 2) := ⟨0, by omega⟩
  let v1 : Fin (2 * d + 2) := ⟨1, by omega⟩
  have hS_lower : (expGame F d).p θ0 * (expEps F d * |x θ0 v1 - (if j % 2 = 0 then (0 : F) else 1)|) ≤ Sgap := by
    have hnn_each : ∀ θ : Fin (4 * d + 2),
        0 ≤ (expGame F d).p θ * ∑ t : Fin (2 * d + 2),
          (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) (expCov F d j) θ t := by
      intro θ
      refine mul_nonneg (le_of_lt ((expGame F d).hp θ)) ?_
      have hle := atkBR_sum_le (expGame F d) href_bne.hx_nonneg href_bne.hx_sum
        hbne.hx_nonneg hbne.hx_sum href_bne.hatk_br θ
      have hsub : ∑ t, (expAtk F d j θ t - x θ t) * atkUtil (expGame F d) (expCov F d j) θ t =
          (∑ t, expAtk F d j θ t * atkUtil (expGame F d) (expCov F d j) θ t) -
          (∑ t, x θ t * atkUtil (expGame F d) (expCov F d j) θ t) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hle_S : (expGame F d).p θ0 * ∑ t : Fin (2 * d + 2),
        (expAtk F d j θ0 t - x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 t ≤ Sgap :=
      Finset.single_le_sum (fun θ _ => hnn_each θ) (Finset.mem_univ θ0)
    -- Compute exact utility gaps on θ0 = base edge (0 → 1, cost 1)
    have hb0 : ∀ t : Fin (2 * d + 2), (expGame F d).b θ0 t = 1 := fun t =>
      expGame_single_perturbed_slope F d θ0 t (by intro ⟨h, _⟩; simp [θ0] at h)
    have hU0 : atkUtil (expGame F d) (expCov F d j) θ0 v0 =
        10 - expTau F d j + expEps F d * (dPot d j v0 : F) := by
      unfold atkUtil expCov; rw [hb0 v0]; dsimp [expGame]
      simp [θ0, v0, dSrc_zero d]; ring
    have hU1 : atkUtil (expGame F d) (expCov F d j) θ0 v1 =
        10 - expTau F d j + expEps F d * ((dPot d j v1 : F) - 1) := by
      unfold atkUtil expCov; rw [hb0 v1]; dsimp [expGame]
      simp [θ0, v1, dSrc_zero d, dDst_zero d, dCost_zero d]; ring
    have hUother : ∀ t : Fin (2 * d + 2), t ≠ v0 → t ≠ v1 →
        atkUtil (expGame F d) (expCov F d j) θ0 t ≤
        10 - expTau F d j + expEps F d * ((dPot d j v0 : F) - 1) := by
      intro t ht0 ht1
      have htv0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
      have htv1 : t.val ≠ 1 := fun h => ht1 (Fin.ext h)
      unfold atkUtil expCov; rw [hb0 t]; dsimp [expGame]
      simp [θ0, dSrc_zero d, dDst_zero d, htv0, htv1]
      have hpt : (dPot d j t : F) ≤ (2 ^ (d + 1) : F) := by
        have h1 : dPot d j t ≤ 2 * j := dPot_le d j hj t
        have h2 : 2 * j ≤ 2 ^ (d + 1) := by rw [pow_succ]; omega
        exact_mod_cast le_trans h1 h2
      have hbig : (2 ^ (d + 1) : F) + 1 ≤ (2 : F) ^ (d + 4) := by
        have : (1 : F) ≤ (2 ^ d : F) := one_le_pow₀ (by norm_num)
        have : (2 : F) ^ (d + 1) = 2 * 2 ^ d := by ring
        have : (2 : F) ^ (d + 4) = 16 * 2 ^ d := by ring
        linarith
      have hp0_nn : (0 : F) ≤ (dPot d j v0 : F) := Nat.cast_nonneg _
      nlinarith
    have hdiff_pot := dPot_base_diff d j hj
    have hfl0 := expGame_base_type_flips F d j hj
    have hgap_θ0 : expEps F d * |x θ0 v1 - (if j % 2 = 0 then (0 : F) else 1)| ≤
        ∑ t : Fin (2 * d + 2), (expAtk F d j θ0 t - x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 t := by
      by_cases heven : j % 2 = 0
      · simp only [heven, ↓reduceIte, sub_zero, abs_of_nonneg (hbne.hx_nonneg θ0 v1)]
        have hpot_eq : (dPot d j v1 : F) = (dPot d j v0 : F) := by
          exact_mod_cast (by simpa [heven, v0, v1] using hdiff_pot)
        have hatk0 : expAtk F d j θ0 v0 = 1 := by
          have hfl_p : dFlow d j 0 = 0 := by
            have := dFlow_base_parity d j hj
            rw [heven] at this; exact this
          unfold expAtk
          simp [θ0, v0, dSrc_zero d, dCap_zero d, hfl_p]
        have hsum_ref : ∑ t, expAtk F d j θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t =
            atkUtil (expGame F d) (expCov F d j) θ0 v0 := by
          rw [Finset.sum_eq_single v0]
          · rw [hatk0, one_mul]
          · intro t _ hne_t
            have h0 : expAtk F d j θ0 t = 0 := by
              have hle_sum : expAtk F d j θ0 v0 + expAtk F d j θ0 t ≤ ∑ s, expAtk F d j θ0 s :=
                Finset.add_le_sum (fun s _ => href_bne.hx_nonneg θ0 s)
                  (Finset.mem_univ v0) (Finset.mem_univ t) (Ne.symm hne_t)
              have hnn := href_bne.hx_nonneg θ0 t
              linarith [href_bne.hx_sum θ0]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_x_ub : ∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t ≤
            atkUtil (expGame F d) (expCov F d j) θ0 v0 - expEps F d * x θ0 v1 := by
          have hterm_le : ∀ t : Fin (2 * d + 2),
              x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t ≤
              x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 v0 -
                (if t = v1 then expEps F d * x θ0 v1 else 0) := by
            intro t
            by_cases ht1 : t = v1
            · subst ht1; simp only [↓reduceIte]; rw [hU0, hU1, hpot_eq]; ring_nf; exact le_rfl
            · simp only [ht1, ↓reduceIte, sub_zero]
              by_cases ht0 : t = v0
              · subst ht0; exact le_rfl
              · have := hUother t ht0 ht1
                have hle_u : atkUtil (expGame F d) (expCov F d j) θ0 t ≤
                    atkUtil (expGame F d) (expCov F d j) θ0 v0 := by rw [hU0]; linarith
                exact mul_le_mul_of_nonneg_left hle_u (hbne.hx_nonneg θ0 t)
          calc ∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t
              ≤ ∑ t, (x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 v0 -
                  (if t = v1 then expEps F d * x θ0 v1 else 0)) :=
                Finset.sum_le_sum fun t _ => hterm_le t
            _ = (∑ t, x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 v0 - expEps F d * x θ0 v1 := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
                simp
            _ = atkUtil (expGame F d) (expCov F d j) θ0 v0 - expEps F d * x θ0 v1 := by
                rw [hbne.hx_sum θ0, one_mul]
        have hsub : ∑ t, (expAtk F d j θ0 t - x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 t =
            (∑ t, expAtk F d j θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t) -
            (∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
        linarith
      · simp only [heven, ↓reduceIte]
        have hx1_le : x θ0 v1 ≤ 1 := by
          calc x θ0 v1 ≤ ∑ t, x θ0 t :=
                Finset.single_le_sum (fun t _ => hbne.hx_nonneg θ0 t) (Finset.mem_univ _)
            _ = 1 := hbne.hx_sum θ0
        rw [abs_of_nonpos (by linarith)]
        have hpot_eq : (dPot d j v1 : F) = (dPot d j v0 : F) + 2 := by
          exact_mod_cast (by simpa [heven, v0, v1] using hdiff_pot)
        have hatk1 : expAtk F d j θ0 v1 = 1 := by simpa [θ0, v1, heven] using hfl0
        have hsum_ref : ∑ t, expAtk F d j θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t =
            atkUtil (expGame F d) (expCov F d j) θ0 v1 := by
          rw [Finset.sum_eq_single v1]
          · rw [hatk1, one_mul]
          · intro t _ hne_t
            have h0 : expAtk F d j θ0 t = 0 := by
              have hle_sum : expAtk F d j θ0 v1 + expAtk F d j θ0 t ≤ ∑ s, expAtk F d j θ0 s :=
                Finset.add_le_sum (fun s _ => href_bne.hx_nonneg θ0 s)
                  (Finset.mem_univ v1) (Finset.mem_univ t) (Ne.symm hne_t)
              have hnn := href_bne.hx_nonneg θ0 t
              linarith [href_bne.hx_sum θ0]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_x_ub : ∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t ≤
            atkUtil (expGame F d) (expCov F d j) θ0 v1 - expEps F d * (1 - x θ0 v1) := by
          have hterm_le : ∀ t : Fin (2 * d + 2),
              x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t ≤
              x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 v1 -
                (if t = v1 then 0 else expEps F d * x θ0 t) := by
            intro t
            by_cases ht1 : t = v1
            · subst ht1; simp
            · simp only [ht1, ↓reduceIte]
              have hle_u : atkUtil (expGame F d) (expCov F d j) θ0 t ≤
                  atkUtil (expGame F d) (expCov F d j) θ0 v1 - expEps F d := by
                by_cases ht0 : t = v0
                · subst ht0; rw [hU0, hU1, hpot_eq]; linarith
                · have := hUother t ht0 ht1; rw [hU1, hpot_eq]; linarith
              have := mul_le_mul_of_nonneg_left hle_u (hbne.hx_nonneg θ0 t)
              linarith
          have hsum_ne : ∑ t : Fin (2 * d + 2), (if t = v1 then (0 : F) else expEps F d * x θ0 t) =
              expEps F d * (1 - x θ0 v1) := by
            have h1 : ∑ t : Fin (2 * d + 2), (if t = v1 then (0 : F) else expEps F d * x θ0 t) +
                expEps F d * x θ0 v1 = ∑ t : Fin (2 * d + 2), expEps F d * x θ0 t := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1)]
              simp only [↓reduceIte, zero_add]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl fun t ht => ?_
              simp [(Finset.mem_erase.mp ht).1]
            rw [← Finset.mul_sum, hbne.hx_sum θ0, mul_one] at h1
            linarith
          calc ∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t
              ≤ ∑ t, (x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 v1 -
                  (if t = v1 then 0 else expEps F d * x θ0 t)) :=
                Finset.sum_le_sum fun t _ => hterm_le t
            _ = (∑ t, x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 v1 -
                  expEps F d * (1 - x θ0 v1) := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_ne]
            _ = atkUtil (expGame F d) (expCov F d j) θ0 v1 - expEps F d * (1 - x θ0 v1) := by
                rw [hbne.hx_sum θ0, one_mul]
        have hsub : ∑ t, (expAtk F d j θ0 t - x θ0 t) * atkUtil (expGame F d) (expCov F d j) θ0 t =
            (∑ t, expAtk F d j θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t) -
            (∑ t, x θ0 t * atkUtil (expGame F d) (expCov F d j) θ0 t) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
        linarith
    exact le_trans (mul_le_mul_of_nonneg_left hgap_θ0 (le_of_lt ((expGame F d).hp θ0))) hle_S
  -- Step 6: Combine lower & upper bounds and cancel p(0) * eps > 0!
  have hp_ratio : (expGame F d).p ⟨4 * d + 1, by omega⟩ =
      ((2 ^ d : ℕ) : F) * (expGame F d).p θ0 := by
    dsimp [expGame, θ0, expRawP]
    simp only [lt_self_iff_false, ↓reduceDIte, dCap_zero d, Nat.cast_one]
    ring
  have hcomb : (expGame F d).p θ0 * (expEps F d * |x θ0 v1 - (if j % 2 = 0 then (0 : F) else 1)|) ≤
      (expGame F d).p θ0 * (expEps F d * (((2 ^ d : ℕ) : F) * (12 * expEps F d * expD F d * expD F d))) := by
    have hle := le_trans hS_lower hS_upper
    rw [hp_ratio] at hle
    linarith
  have hpe_pos : 0 < (expGame F d).p θ0 * expEps F d := mul_pos ((expGame F d).hp θ0) heps_pos
  have hcancel : |x θ0 v1 - (if j % 2 = 0 then (0 : F) else 1)| ≤
      ((2 ^ d : ℕ) : F) * (12 * expEps F d * expD F d * expD F d) := by
    nlinarith
  have hfinal_ub : ((2 ^ d : ℕ) : F) * (12 * expEps F d * expD F d * expD F d) ≤ 1 / 4 := by
    unfold expEps
    have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
    have hm_ne : ((2 * d + 2 : ℕ) : F) ≠ 0 := ne_of_gt hm_pos
    have h2d_ne : ((2 ^ d : ℕ) : F) ≠ 0 := ne_of_gt h2d_pos
    have hrew : ((2 ^ d : ℕ) : F) *
        (12 * (1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d)) *
          expD F d * expD F d) = 12 / (32 * ((2 * d + 2 : ℕ) : F)) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm_ge : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) := by
      have : 2 ≤ 2 * d + 2 := by omega
      exact_mod_cast this
    linarith
  exact ⟨hlam_bne, hc_interior, le_trans hcancel hfinal_ub⟩

/-- For every `d ≥ 2` and every `j ≤ 2^d`, the checkpoint budget `r_j = ∑ v, expCov F d j v`
lies strictly inside the open interval `(0, m - 1)` where `m - 1 = 2*d + 1`. -/
theorem expGame_budget_lt_m_sub_one (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) (hd : 2 ≤ d) (j : ℕ) (hj : j ≤ 2 ^ d) :
    0 < ∑ v : Fin (2 * d + 2), expCov F d j v ∧
    ∑ v : Fin (2 * d + 2), expCov F d j v < ((2 * d + 1 : ℕ) : F) := by
  have hr_lo : ((2 * d + 2 : ℕ) : F) * (1 / 4) ≤ ∑ v, expCov F d j v := by
    calc ((2 * d + 2 : ℕ) : F) * (1 / 4) = ∑ _v : Fin (2 * d + 2), (1 / 4 : F) := by simp
      _ ≤ ∑ v, expCov F d j v := Finset.sum_le_sum fun v _ => (expCov_box F d j hj v).1
  have hr_hi : ∑ v, expCov F d j v ≤ ((2 * d + 2 : ℕ) : F) * (13 / 16) := by
    calc ∑ v, expCov F d j v ≤ ∑ _v : Fin (2 * d + 2), (13 / 16 : F) :=
          Finset.sum_le_sum fun v _ => (expCov_box F d j hj v).2
      _ = ((2 * d + 2 : ℕ) : F) * (13 / 16) := by simp
  have hd_q : (2 : F) ≤ (d : F) := by exact_mod_cast hd
  have hm_cast : ((2 * d + 2 : ℕ) : F) = 2 * (d : F) + 2 := by push_cast; ring
  have hm1_cast : ((2 * d + 1 : ℕ) : F) = 2 * (d : F) + 1 := by push_cast; ring
  rw [hm_cast] at hr_lo hr_hi
  rw [hm1_cast]
  constructor <;> linarith


/-- **Bidirectional Midpoint Budget Split (`r_mid = d + 1 = m / 2`)**:
For every `d ≥ 1`, the `2^d + 1` equilibrium budgets `r_j` straddle the integer midpoint `d + 1`:
all `2^(d-1)` lower checkpoints `j < 2^(d-1)` satisfy `r_j < d + 1`, while all `2^(d-1)` upper
checkpoints `2^(d-1) < j ≤ 2^d` satisfy `d + 1 < r_j`, ruling out both forward (`0 ↑ d+1`) and
reverse (`m ↓ d+1`) budget-continuation shortcuts. -/
theorem expGame_budget_split_mid (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ j : ℕ, j < 2 ^ (d - 1) → ∑ v : Fin (2 * d + 2), expCov F d j v < ((d + 1 : ℕ) : F)) ∧
    (∀ j : ℕ, 2 ^ (d - 1) < j → j ≤ 2 ^ d →
      ((d + 1 : ℕ) : F) < ∑ v : Fin (2 * d + 2), expCov F d j v) := by
  have hD_eq : expD F d = 4 * (2 ^ d : F) := by unfold expD; push_cast; ring
  have h2d_pos : (0 : F) < (2 ^ d : F) := by positivity
  have hD_pos : (0 : F) < expD F d := by linarith
  have heps_pos : (0 : F) < expEps F d := expEps_pos F d
  have hpow_half : 2 * 2 ^ (d - 1) = 2 ^ d := by
    have : d = (d - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have huniv_ne : (Finset.univ : Finset (Fin (2 * d + 2))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hhalf_sum : ∑ _v : Fin (2 * d + 2), (1 / 2 : F) = ((d + 1 : ℕ) : F) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  constructor
  · intro j hj
    have h2j_le : 2 * j + 2 ≤ 2 ^ d := by linarith [Nat.succ_le_of_lt hj, hpow_half]
    have h2j_cast : (2 * (j : F)) + 2 ≤ (2 ^ d : F) := by exact_mod_cast h2j_le
    have h2j_epsD : (2 * (j : F)) * (expEps F d * expD F d) < 1 := by
      unfold expEps
      have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
      have h2d_c : ((2 ^ d : ℕ) : F) = (2 ^ d : F) := by push_cast; rfl
      have hm_pos : (0 : F) < ((2 * d + 2 : ℕ) : F) := by positivity
      have hm_ge : (2 : F) ≤ ((2 * d + 2 : ℕ) : F) := by
        have : 2 ≤ 2 * d + 2 := by omega
        exact_mod_cast this
      have hD_ge : (4 : F) ≤ expD F d := by
        have : (1 : F) ≤ (2 ^ d : F) := one_le_pow₀ (by norm_num)
        linarith
      have hrew : (2 * (j : F)) *
          (1 / (32 * ((2 * d + 2 : ℕ) : F) * ((2 ^ d : ℕ) : F) * expD F d * expD F d) * expD F d) =
          (2 * (j : F)) / (32 * ((2 * d + 2 : ℕ) : F) * (2 ^ d : F) * expD F d) := by
        rw [h2d_c]; field_simp
      rw [hrew, div_lt_one (by positivity)]
      have hprod_ge : (2 ^ d : F) ≤ 32 * ((2 * d + 2 : ℕ) : F) * (2 ^ d : F) * expD F d := by
        have hc1 : (1 : F) ≤ 32 * ((2 * d + 2 : ℕ) : F) * expD F d := by nlinarith
        nlinarith
      linarith
    have htau_lt : expTau F d j < 1 / 2 := by
      unfold expTau
      have h2d_c : ((2 ^ d : ℕ) : F) = (2 ^ d : F) := by push_cast; rfl
      rw [h2d_c, div_lt_div_iff₀ hD_pos (by norm_num)]
      nlinarith
    have hcov_lt : ∀ v : Fin (2 * d + 2), expCov F d j v < 1 / 2 := by
      intro v
      unfold expCov
      have hpot_nn : (0 : F) ≤ expEps F d * (dPot d j v : F) :=
        mul_nonneg (le_of_lt heps_pos) (Nat.cast_nonneg _)
      linarith
    rw [← hhalf_sum]
    exact Finset.sum_lt_sum_of_nonempty huniv_ne fun v _ => hcov_lt v
  · intro j hj_gt hj_le
    have h2j_ge : 2 ^ d + 2 ≤ 2 * j := by linarith [Nat.succ_le_of_lt hj_gt, hpow_half]
    have h2j_cast : (2 ^ d : F) + 2 ≤ 2 * (j : F) := by exact_mod_cast h2j_ge
    have hbase_gt : (1 / 2 : F) < ((2 * (j : F)) + ((2 ^ d : ℕ) : F)) / expD F d := by
      have h2d_c : ((2 ^ d : ℕ) : F) = (2 ^ d : F) := by push_cast; rfl
      rw [h2d_c, div_lt_div_iff₀ (by norm_num) hD_pos]
      linarith
    have hcov_gt : ∀ v : Fin (2 * d + 2), (1 / 2 : F) < expCov F d j v := by
      intro v
      have hpot_le : (dPot d j v : F) ≤ 2 * (j : F) := by exact_mod_cast dPot_le d j hj_le v
      have hsplit : expCov F d j v =
          ((2 * (j : F)) + ((2 ^ d : ℕ) : F)) / expD F d +
            expEps F d * (2 * (j : F) - (dPot d j v : F)) := by
        unfold expCov expTau
        have hD_ne : expD F d ≠ 0 := ne_of_gt hD_pos
        push_cast
        field_simp
        ring
      rw [hsplit]
      have hdiff_nn : (0 : F) ≤ expEps F d * (2 * (j : F) - (dPot d j v : F)) :=
        mul_nonneg (le_of_lt heps_pos) (by linarith)
      linarith
    rw [← hhalf_sum]
    exact Finset.sum_lt_sum_of_nonempty huniv_ne fun v _ => hcov_gt v

theorem continuous_ordered_checkpoints_ivt :
    ∀ (N : ℕ) {a b : ℝ}, a ≤ b → ∀ {r : ℝ → ℝ},
      ContinuousOn r (Set.Icc a b) →
      ∀ (y : Fin (N + 1) → ℝ),
      (∀ i j : Fin (N + 1), i < j → y i < y j) →
      r a < y ⟨0, by omega⟩ →
      y ⟨N, by omega⟩ < r b →
      ∃ s : Fin (N + 1) → ℝ,
        (∀ j, a < s j ∧ s j < b) ∧
        (∀ i j : Fin (N + 1), i < j → s i < s j) ∧
        (∀ j, r (s j) = y j) := by
  intro N
  induction N with
  | zero =>
    intro a b hab r hr y _hy hlo hhi
    have hy0 : y ⟨0, by omega⟩ = y 0 := rfl
    rw [hy0] at hlo hhi
    have hy_mem : y 0 ∈ Set.Icc (r a) (r b) := ⟨le_of_lt hlo, le_of_lt hhi⟩
    obtain ⟨s0, hs0_mem, hs0_eq⟩ := intermediate_value_Icc hab hr hy_mem
    have hsa : a < s0 := lt_of_le_of_ne hs0_mem.1 (fun h => by subst h; linarith)
    have hsb : s0 < b := lt_of_le_of_ne hs0_mem.2 (fun h => by subst h; linarith)
    refine ⟨fun _ => s0, fun _ => ⟨hsa, hsb⟩, fun i j hij => ?_, fun j => ?_⟩
    · exfalso; have : i.val < 1 ∧ j.val < 1 ∧ i.val < j.val := ⟨i.isLt, j.isLt, hij⟩; omega
    · have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0]; exact hs0_eq
  | succ k ih =>
    intro a b hab r hr y hy_inc hlo hhi
    let lastIdx : Fin (k + 2) := ⟨k + 1, by omega⟩
    let prevIdx : Fin (k + 2) := ⟨k, by omega⟩
    have hy0_lt_last : y ⟨0, by omega⟩ < y lastIdx :=
      hy_inc ⟨0, by omega⟩ lastIdx (Fin.lt_def.mpr (by dsimp [lastIdx]; omega))
    have hlast_mem : y lastIdx ∈ Set.Icc (r a) (r b) :=
      ⟨le_of_lt (lt_trans hlo hy0_lt_last), le_of_lt hhi⟩
    obtain ⟨sL, hsL_mem, hsL_eq⟩ := intermediate_value_Icc hab hr hlast_mem
    have hsL_gt : a < sL := lt_of_le_of_ne hsL_mem.1 (fun h => by subst h; linarith)
    have hsL_lt : sL < b := lt_of_le_of_ne hsL_mem.2 (fun h => by subst h; linarith)
    let y' : Fin (k + 1) → ℝ := fun i => y i.castSucc
    have hy'_inc : ∀ i j : Fin (k + 1), i < j → y' i < y' j := fun i j hij =>
      hy_inc i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hr_sub : ContinuousOn r (Set.Icc a sL) :=
      hr.mono (Set.Icc_subset_Icc_right (le_of_lt hsL_lt))
    have hhi' : y' ⟨k, by omega⟩ < r sL := by
      rw [hsL_eq]
      exact hy_inc prevIdx lastIdx (Fin.lt_def.mpr (by dsimp [prevIdx, lastIdx]; omega))
    obtain ⟨s', hs'_bnd, hs'_inc, hs'_eq⟩ :=
      ih (le_of_lt hsL_gt) hr_sub y' hy'_inc hlo hhi'
    let s : Fin (k + 2) → ℝ := fun j =>
      if h : j.val < k + 1 then s' ⟨j.val, h⟩ else sL
    refine ⟨s, ?_, ?_, ?_⟩
    · intro j
      dsimp [s]
      split_ifs with h
      · exact ⟨(hs'_bnd ⟨j.val, h⟩).1, lt_trans (hs'_bnd ⟨j.val, h⟩).2 hsL_lt⟩
      · exact ⟨hsL_gt, hsL_lt⟩
    · intro i j hij
      dsimp [s]
      have hi_lt : i.val < k + 1 := by omega
      rw [dif_pos hi_lt]
      split_ifs with hj_lt
      · exact hs'_inc ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (Fin.lt_def.mpr hij)
      · exact (hs'_bnd ⟨i.val, hi_lt⟩).2
    · intro j
      dsimp [s]
      split_ifs with h
      · have heq := hs'_eq ⟨j.val, h⟩
        have hj_eq : (⟨j.val, h⟩ : Fin (k + 1)).castSucc = j := Fin.ext rfl
        simpa [y', hj_eq] using heq
      · have hj_last : j = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
        rw [hj_last]; exact hsL_eq

/-- **Theorem 4.3 (End-to-End Real Continuous Budget-Homotopy Flip Lower Bound)**:
For every `d ≥ 2` and ANY continuous real BNE path `(c_path, x_path)` of `expGame ℝ d` on `[0, 1]`
whose total coverage budget starts at `≤ 0` and reaches `≥ m - 1 = 2d + 1`, there exist `2^d + 1`
strictly increasing times `0 < s_0 < ... < s_{2^d} < 1` along which the base attacker coordinate
`x_path (s_j) 0 1` alternates within `1/4` of `0` (even `j`) and `1` (odd `j`), forcing discrete
total variation at least `(1/2) * 2^d`. The manuscript separately uses transportation integrality to deduce exact support changes. -/
theorem expGame_continuous_homotopy_flips (d : ℕ) (hd : 2 ≤ d)
    (c_path : ℝ → Fin (2 * d + 2) → ℝ)
    (x_path : ℝ → Fin (4 * d + 2) → Fin (2 * d + 2) → ℝ)
    (hcont : ContinuousOn (fun s => ∑ v, c_path s v) (Set.Icc (0 : ℝ) 1))
    (hbne : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsBayesNash (expGame ℝ d) (∑ v, c_path s v) (c_path s) (x_path s))
    (hstart : ∑ v, c_path 0 v ≤ 0)
    (hend : ((2 * d + 1 : ℕ) : ℝ) ≤ ∑ v, c_path 1 v) :
    ∃ s : Fin (2 ^ d + 1) → ℝ,
      (∀ j, 0 < s j ∧ s j < 1) ∧
      (∀ i j : Fin (2 ^ d + 1), i < j → s i < s j) ∧
      (∀ j : Fin (2 ^ d + 1),
        |x_path (s j) ⟨0, by omega⟩ ⟨1, by omega⟩ -
          (if j.val % 2 = 0 then (0 : ℝ) else 1)| ≤ 1 / 4) := by
  let y : Fin (2 ^ d + 1) → ℝ := fun j => ∑ v, expCov ℝ d j.val v
  have hmono_nat : ∀ a b : ℕ, a < b → b ≤ 2 ^ d →
      (∑ v, expCov ℝ d a v) < ∑ v, expCov ℝ d b v := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ k ih =>
      have hk_lt : k < 2 ^ d := by omega
      have hstep := expGame_strictly_increasing_budget ℝ d k hk_lt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep
      · exact lt_trans (ih hlt (le_of_lt hk_lt)) hstep
  have hy_inc : ∀ i j : Fin (2 ^ d + 1), i < j → y i < y j := fun i j hij =>
    hmono_nat i.val j.val hij (Nat.le_of_lt_succ j.isLt)
  have hbnd0 := expGame_budget_lt_m_sub_one ℝ d hd 0 (Nat.zero_le _)
  have hbndN := expGame_budget_lt_m_sub_one ℝ d hd (2 ^ d) (le_rfl)
  have hlo : ∑ v, c_path 0 v < y ⟨0, Nat.zero_lt_succ _⟩ := lt_of_le_of_lt hstart hbnd0.1
  have hhi : y ⟨2 ^ d, Nat.lt_succ_self _⟩ < ∑ v, c_path 1 v := lt_of_lt_of_le hbndN.2 hend
  obtain ⟨s, hs_bnd, hs_inc, hs_eq⟩ :=
    continuous_ordered_checkpoints_ivt (2 ^ d) (by norm_num : (0 : ℝ) ≤ 1) hcont y hy_inc hlo hhi
  refine ⟨s, hs_bnd, hs_inc, fun j => ?_⟩
  have hs_mem : s j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (hs_bnd j).1, le_of_lt (hs_bnd j).2⟩
  have h_is_bne := hbne (s j) hs_mem
  rw [hs_eq j] at h_is_bne
  exact (expGame_all_BNE_flip ℝ d j.val (Nat.le_of_lt_succ j.isLt) h_is_bne).2.2

/-! ## Section 5: Theorem 5 — M-Matrix `L₁`-Accretivity, Nonsingularity & `P_*(κ)` Obstruction -/

/-- **Theorem 5(a) (`L₁`-Accretivity of Strictly Column-Diagonally Dominant M-Matrices)**:
If `M` has nonpositive off-diagonals and positive column sums `∑ i, M i j = dbar j > 0`,
then for EVERY vector `x : Fin m → ℝ`,
  `∑ j, dbar j * |x j| ≤ ∑ i, |∑ j, M i j * x j|`.
Equivalently, `‖D_bar M⁻¹‖₁ ≤ 1` (with equality on positive vectors) and `M` is nonsingular. -/
theorem mMatrix_L1_accretive {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (dbar : Fin m → ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, ∑ i, M i j = dbar j)
    (x : Fin m → ℝ) :
    ∑ j, dbar j * |x j| ≤ ∑ i, |∑ j, M i j * x j| := by
  let σ : Fin m → ℝ := fun i => if 0 ≤ x i then 1 else -1
  have hσ_abs : ∀ i, |σ i| = 1 := by
    intro i; simp only [σ]; split_ifs <;> norm_num
  have hσ_mul : ∀ i, σ i * x i = |x i| := by
    intro i; simp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hσ_le : ∀ i j, σ i * x j ≤ |x j| := by
    intro i j
    calc σ i * x j ≤ |σ i * x j| := le_abs_self _
      _ = |σ i| * |x j| := abs_mul _ _
      _ = |x j| := by rw [hσ_abs i, one_mul]
  have hstep1 : ∑ i, σ i * (∑ j, M i j * x j) ≤ ∑ i, |∑ j, M i j * x j| := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc σ i * (∑ j, M i j * x j) ≤ |σ i * (∑ j, M i j * x j)| := le_abs_self _
      _ = |σ i| * |∑ j, M i j * x j| := abs_mul _ _
      _ = |∑ j, M i j * x j| := by rw [hσ_abs i, one_mul]
  have hswap : ∑ i, σ i * (∑ j, M i j * x j) = ∑ j, ∑ i, M i j * (σ i * x j) := by
    trans ∑ i, ∑ j, M i j * (σ i * x j)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_comm
  have hstep2 : ∑ j, dbar j * |x j| ≤ ∑ j, ∑ i, M i j * (σ i * x j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hcol j, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i = j
    · subst hij; rw [hσ_mul i]
    · exact mul_le_mul_of_nonpos_left (hσ_le i j) (hoff i j hij)
  linarith

/-- Corollary: Every strictly column-diagonally dominant M-matrix is injective (nonsingular). -/
theorem mMatrix_injective {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (dbar : Fin m → ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, ∑ i, M i j = dbar j)
    (hdbar : ∀ j, 0 < dbar j)
    {x : Fin m → ℝ} (hx : ∀ i, ∑ j, M i j * x j = 0) :
    x = 0 := by
  have hacc := mMatrix_L1_accretive M dbar hoff hcol x
  simp only [hx, abs_zero, Finset.sum_const_zero] at hacc
  funext j
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ dbar k * |x k| :=
    fun k _ => mul_nonneg (le_of_lt (hdbar k)) (abs_nonneg _)
  have hzero : ∑ k, dbar k * |x k| = 0 := le_antisymm hacc (Finset.sum_nonneg hnonneg)
  have hterm : dbar j * |x j| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hterm with h1 | h2
  · exact absurd h1 (ne_of_gt (hdbar j))
  · exact abs_eq_zero.mp h2

/-- The gain-2 chain Jacobian matrix `J_chain m` (`m ≥ 2`):
  `(J_chain x)_0 = x_0 - 2 x_1`,
  `(J_chain x)_k = -x_{k-1} + 3 x_k - 2 x_{k+1}` for `0 < k < m - 1`,
  `(J_chain x)_{m-1} = -x_{m-2} + 2 x_{m-1}`. -/
def gain2ChainAction (m : ℕ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (if h : 0 < i.val then -x ⟨i.val - 1, by omega⟩ else 0) +
  ((if 0 < i.val then 2 else 0) + (if i.val + 1 < m then 1 else 0)) * x i +
  (if h : i.val + 1 < m then -2 * x ⟨i.val + 1, h⟩ else 0)

/-- **Theorem 5(b) (Exponential `P_*(κ)` Obstruction on the Gain-2 Chain)**:
For EVERY `m ≥ 2`, on the gain-2 chain vector `x_k = 2^(m - 1 - k) + 1`, the action `y = J x`
satisfies `y_0 = -1`, `y_{m-1} = +1`, and `y_k = 0` for all `0 < k < m - 1`!
Consequently, `x_0 y_0 = -(2^(m-1) + 1)` while `x_{m-1} y_{m-1} = +2`, forcing the
Kojima–Megiddo–Noma–Yoshise `P_*(κ)` parameter to satisfy `1 + 4κ ≥ (2^(m-1) + 1) / 2`
(i.e. `κ ≥ (2^(m-1) - 1) / 8 = Ω(2^m)`). -/
theorem gain2Chain_pStar_witness (m : ℕ) (hm : 2 ≤ m) :
    let x : Fin m → ℝ := fun k => (2 : ℝ) ^ (m - 1 - k.val) + 1
    let y : Fin m → ℝ := gain2ChainAction m x
    x ⟨0, by omega⟩ * y ⟨0, by omega⟩ = -((2 : ℝ) ^ (m - 1) + 1) ∧
    x ⟨m - 1, by omega⟩ * y ⟨m - 1, by omega⟩ = 2 ∧
    (∀ i : Fin m, 0 < i.val → i.val + 1 < m → x i * y i = 0) := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · -- i = 0
    have h1 : (1 : ℕ) < m := by omega
    have hpow : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    simp only [y, gain2ChainAction, x, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
      zero_add, h1, Nat.sub_zero]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub, hpow]
    ring
  · -- i = m - 1
    have hpos : 0 < m - 1 := by omega
    have hnotlt : ¬((m - 1) + 1 < m) := by omega
    have hsub1 : m - 1 - (m - 1) = 0 := by omega
    have hsub2 : m - 1 - (m - 1 - 1) = 1 := by omega
    simp only [y, gain2ChainAction, x, hpos, hnotlt, ↓reduceDIte, ↓reduceIte, hsub1, hsub2]
    norm_num
  · -- interior 0 < i < m - 1
    intro i hi1 hi2
    have hsub_prev : m - 1 - (i.val - 1) = (m - 1 - (i.val + 1)) + 2 := by omega
    have hsub_curr : m - 1 - i.val = (m - 1 - (i.val + 1)) + 1 := by omega
    simp only [y, gain2ChainAction, x, hi1, hi2, ↓reduceDIte, ↓reduceIte]
    rw [hsub_prev, hsub_curr, pow_succ, pow_succ]
    ring

/-! ## Section 6: Theorem 6 (Core Analytical Lemma) — Convex Log-Barrier Subgradient -/

/-- The standard unit-interval log-barrier `h(c) = -log(c) - log(1 - c)`. -/
noncomputable def logBarrier (c : ℝ) : ℝ := -Real.log c - Real.log (1 - c)

/-- **Theorem 6 (Core Convex Barrier Subgradient Inequality)**:
For any `c, c₀ ∈ (0, 1)`,
  `logBarrier c - logBarrier c₀ ≤ (c - c₀) * (1 / (1 - c) - 1 / c)`.
This is the exact non-negativity/upper-bound step (`-η (c - c₀) h'(c) ≤ η (h(c₀) - h(c))`)
that eliminates barrier blowup near `{0, 1}` in the Gibbs–barrier proof of Theorem 6. -/
theorem logBarrier_convex_subgradient {c c₀ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (h0 : 0 < c₀) (h1 : c₀ < 1) :
    logBarrier c - logBarrier c₀ ≤ (c - c₀) * (1 / (1 - c) - 1 / c) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h1c0 : 0 < 1 - c₀ := sub_pos.mpr h1
  have hlog1 : Real.log (c₀ / c) ≤ c₀ / c - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h0 hc0)
  have hlog2 : Real.log ((1 - c₀) / (1 - c)) ≤ (1 - c₀) / (1 - c) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1c0 h1c)
  rw [Real.log_div (ne_of_gt h0) (ne_of_gt hc0)] at hlog1
  rw [Real.log_div (ne_of_gt h1c0) (ne_of_gt h1c)] at hlog2
  have hrhs : (c₀ / c - 1) + ((1 - c₀) / (1 - c) - 1) =
      (c - c₀) * (1 / (1 - c) - 1 / c) := by
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    have h1c_ne : 1 - c ≠ 0 := ne_of_gt h1c
    field_simp
    ring
  unfold logBarrier
  linarith

theorem algLCP_variational_gap {m : ℕ} (U x y : Fin m → ℝ) (v η : ℝ)
    (hy_nn : ∀ t, 0 ≤ y t) (hy_sum : ∑ t, y t = 1)
    (hx_sum : ∑ t, x t = 1)
    (hslack_nn : ∀ t, U t ≤ v)
    (hlcp : ∀ t, x t * (v - U t) = η) :
    ∑ t, (y t - x t) * U t ≤ (m : ℝ) * η := by
  have h1 : ∑ t, y t * U t ≤ v := by
    calc ∑ t, y t * U t ≤ ∑ t, y t * v :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hslack_nn t) (hy_nn t)
      _ = (∑ t, y t) * v := (Finset.sum_mul _ _ _).symm
      _ = v := by rw [hy_sum, one_mul]
  have h2 : ∑ t, x t * U t = v - (m : ℝ) * η := by
    have hterm : ∀ t, x t * U t = x t * v - η := fun t => by
      have := hlcp t; linarith
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsub : ∑ t, (y t - x t) * U t = (∑ t, y t * U t) - (∑ t, x t * U t) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- **Theorem 6 (Total Variation Lower Bound from Alternating Checkpoints)**:
If a path `f : Fin (N + 1) → ℝ` alternates within tolerance `δ` of `0` (even indices) and `1`
(odd indices), then its discrete total variation is at least `(1 - 2*δ) * N`. -/
theorem central_path_TV_from_alternation (N : ℕ) (f : Fin (N + 1) → ℝ) (δ : ℝ)
    (halt : ∀ j : Fin (N + 1), |f j - (if j.val % 2 = 0 then (0 : ℝ) else 1)| ≤ δ) :
    (1 - 2 * δ) * (N : ℝ) ≤ ∑ j : Fin N, |f j.succ - f j.castSucc| := by
  have hstep : ∀ j : Fin N, 1 - 2 * δ ≤ |f j.succ - f j.castSucc| := by
    intro j
    have h1 := halt j.castSucc
    have h2 := halt j.succ
    rw [abs_le] at h1 h2
    have hmod : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
    rcases hmod with h0 | h1m
    · have hsucc : j.succ.val % 2 = 1 := by simp [Fin.val_succ]; omega
      simp only [Fin.val_castSucc, h0, ↓reduceIte, sub_zero] at h1
      simp only [hsucc, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h2
      have : 1 - 2 * δ ≤ f j.succ - f j.castSucc := by linarith
      exact le_trans this (le_abs_self _)
    · have hsucc : j.succ.val % 2 = 0 := by simp [Fin.val_succ]; omega
      simp only [Fin.val_castSucc, h1m, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
      simp only [hsucc, ↓reduceIte, sub_zero] at h2
      have : 1 - 2 * δ ≤ -(f j.succ - f j.castSucc) := by linarith
      exact le_trans this (neg_le_abs _)
  calc (1 - 2 * δ) * (N : ℝ) = ∑ _j : Fin N, (1 - 2 * δ) := by simp; ring
    _ ≤ ∑ j : Fin N, |f j.succ - f j.castSucc| := Finset.sum_le_sum fun j _ => hstep j

/-- **Corollary 7.5 (Non-Skipping Iteration Lower Bound for Piecewise-Linear Central-Path IPMs)**:
Suppose a central-path-following IPM generates monotone barrier values `η_step 0 ≥ ... ≥ η_step T`
spanning `N + 1` strictly decreasing central-path checkpoints `η_chk 0 > ... > η_chk N`
(`N ≥ 1`, `η_step T ≤ η_chk N`, `η_chk 0 ≤ η_step 0`) at which the central-path coordinate `X`
alternates within `δ` of `0` (even) and `1` (odd).
WITHOUT assuming that the algorithm lands on any checkpoint `η_chk j`, suppose only that on each
step `t : Fin T`, the linear predictor segment `(1 - u) * z(t) + u * z(t+1)` approximates the
continuous central-path arc `X([η_step(t+1), η_step(t)])` within error `γ` (where `δ + γ < 1/2`)
under any antitone reparameterization `s t : ℝ → ℝ`.
Then NO step interval `[η_step(t+1), η_step(t)]` can contain 3 checkpoints (a linear segment cannot
approximate a full `0 → 1 → 0` or `1 → 0 → 1` oscillation within `< 1/2 - δ`), hence
  `N + 1 ≤ 2 * T`.
In particular, for `N = 2^d` (`δ = 0.01`, `γ < 0.49`), every such IPM requires `T ≥ 2^(d-1) + 1`! -/
theorem ipm_piecewise_linear_lower_bound (N T : ℕ) (hN : 1 ≤ N)
    (η_chk : Fin (N + 1) → ℝ)
    (hchk_strict : ∀ i j : Fin (N + 1), i < j → η_chk j < η_chk i)
    (η_step : Fin (T + 1) → ℝ)
    (hstep_anti : ∀ i j : Fin (T + 1), i ≤ j → η_step j ≤ η_step i)
    (hstart : η_chk ⟨0, by omega⟩ ≤ η_step ⟨0, by omega⟩)
    (hend : η_step ⟨T, by omega⟩ ≤ η_chk ⟨N, by omega⟩)
    (X : ℝ → ℝ) (δ γ : ℝ) (hgap : δ + γ < 1 / 2)
    (halt : ∀ j : Fin (N + 1),
      |X (η_chk j) - (if j.val % 2 = 0 then (0 : ℝ) else 1)| ≤ δ)
    (z : Fin (T + 1) → ℝ) (s : Fin T → ℝ → ℝ)
    (hs_anti : ∀ (t : Fin T) (η₁ η₂ : ℝ),
      η_step t.succ ≤ η₁ → η₁ ≤ η₂ → η₂ ≤ η_step t.castSucc → s t η₂ ≤ s t η₁)
    (htrack : ∀ (t : Fin T) (η : ℝ),
      η_step t.succ ≤ η → η ≤ η_step t.castSucc →
        |(1 - s t η) * z t.castSucc + s t η * z t.succ - X η| ≤ γ) :
    N + 1 ≤ 2 * T := by
  classical
  -- Step 1: Every checkpoint η_chk j lies in [η_step t.succ, η_step t.castSucc] for some t : Fin T
  have hcover : ∀ (M : ℕ) (g : Fin (M + 1) → ℝ) (y : ℝ),
      g ⟨M, by omega⟩ ≤ y → y ≤ g ⟨0, by omega⟩ →
      (M = 0 ∧ y = g ⟨0, by omega⟩) ∨
      ∃ t : Fin M, g t.succ ≤ y ∧ y ≤ g t.castSucc := by
    intro M
    induction M with
    | zero =>
      intro g y hlo hhi
      exact Or.inl ⟨rfl, le_antisymm hhi hlo⟩
    | succ k ih =>
      intro g y hlo hhi
      by_cases hmid : g ⟨k, by omega⟩ ≤ y
      · rcases ih (fun i => g i.castSucc) y hmid hhi with ⟨hk0, _⟩ | ⟨t, ht1, ht2⟩
        · subst hk0
          exact Or.inr ⟨⟨0, by omega⟩, hlo, hhi⟩
        · exact Or.inr ⟨t.castSucc, ht1, ht2⟩
      · push Not at hmid
        exact Or.inr ⟨Fin.last k, hlo, le_of_lt hmid⟩
  have hT_pos : 1 ≤ T := by
    by_contra hT0; push Not at hT0
    have hTeq : T = 0 := by omega
    subst hTeq
    have hlt : η_chk ⟨N, by omega⟩ < η_chk ⟨0, by omega⟩ :=
      hchk_strict ⟨0, by omega⟩ ⟨N, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    linarith
  have hchk_covered : ∀ j : Fin (N + 1),
      ∃ t : Fin T, η_step t.succ ≤ η_chk j ∧ η_chk j ≤ η_step t.castSucc := by
    intro j
    have hlo : η_step ⟨T, by omega⟩ ≤ η_chk j := by
      by_cases hjN : j.val = N
      · have : j = ⟨N, by omega⟩ := Fin.ext hjN
        rw [this]; exact hend
      · have hlt : j < ⟨N, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
        exact le_trans hend (le_of_lt (hchk_strict j ⟨N, by omega⟩ hlt))
    have hhi : η_chk j ≤ η_step ⟨0, by omega⟩ := by
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this]; exact hstart
      · have hlt : ⟨0, by omega⟩ < j := Fin.lt_def.mpr (by dsimp; omega)
        exact le_trans (le_of_lt (hchk_strict ⟨0, by omega⟩ j hlt)) hstart
    rcases hcover T η_step (η_chk j) hlo hhi with ⟨hT0, _⟩ | h
    · omega
    · exact h
  -- Step 2: Helper — an affine function of u is monotone, so L u1 lies between L u0 and L u2
  have haff_between : ∀ (a b u0 u1 u2 : ℝ), u0 ≤ u1 → u1 ≤ u2 →
      min ((1 - u0) * a + u0 * b) ((1 - u2) * a + u2 * b) ≤ (1 - u1) * a + u1 * b ∧
      (1 - u1) * a + u1 * b ≤ max ((1 - u0) * a + u0 * b) ((1 - u2) * a + u2 * b) := by
    intro a b u0 u1 u2 h01 h12
    rcases le_total a b with hab | hba
    · have h1 : (1 - u0) * a + u0 * b ≤ (1 - u1) * a + u1 * b := by nlinarith
      have h2 : (1 - u1) * a + u1 * b ≤ (1 - u2) * a + u2 * b := by nlinarith
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · have h1 : (1 - u1) * a + u1 * b ≤ (1 - u0) * a + u0 * b := by nlinarith
      have h2 : (1 - u2) * a + u2 * b ≤ (1 - u1) * a + u1 * b := by nlinarith
      exact ⟨le_trans (min_le_right _ _) h2, le_trans h1 (le_max_left _ _)⟩
  -- Step 3: Each step interval S t contains at most 2 checkpoints!
  let S : Fin T → Finset (Fin (N + 1)) := fun t =>
    Finset.univ.filter fun j : Fin (N + 1) =>
      η_step t.succ ≤ η_chk j ∧ η_chk j ≤ η_step t.castSucc
  have hS_le_two : ∀ t : Fin T, (S t).card ≤ 2 := by
    intro t
    by_contra hgt; push Not at hgt
    have hne : (S t).Nonempty := Finset.card_pos.mp (by omega)
    let jmin : Fin (N + 1) := (S t).min' hne
    let jmax : Fin (N + 1) := (S t).max' hne
    have hjmin_mem : jmin ∈ S t := Finset.min'_mem (S t) hne
    have hjmax_mem : jmax ∈ S t := Finset.max'_mem (S t) hne
    -- Since card ≥ 3 and S t ⊆ Icc jmin jmax, jmin.val + 2 ≤ jmax.val
    have hsub : S t ⊆ Finset.Icc jmin jmax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le (S t) j hj, Finset.le_max' (S t) j hj⟩
    have hcard_icc : (Finset.Icc jmin jmax).card ≤ jmax.val + 1 - jmin.val := by
      have hle_map : (Finset.Icc jmin jmax).card =
          ((Finset.Icc jmin jmax).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hle_map]
      have hsub_nat : (Finset.Icc jmin jmax).image Fin.val ⊆ Finset.Icc jmin.val jmax.val := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      calc ((Finset.Icc jmin jmax).image Fin.val).card
          ≤ (Finset.Icc jmin.val jmax.val).card := Finset.card_le_card hsub_nat
        _ = jmax.val + 1 - jmin.val := Nat.card_Icc _ _
    have hcard_le := Finset.card_le_card hsub
    have hspan : jmin.val + 2 ≤ jmax.val := by omega
    let j0 : Fin (N + 1) := jmin
    let j1 : Fin (N + 1) := ⟨jmin.val + 1, by omega⟩
    let j2 : Fin (N + 1) := ⟨jmin.val + 2, by omega⟩
    have h01_lt : j0 < j1 := Fin.lt_def.mpr (by simp [j0, j1])
    have h12_lt : j1 < j2 := Fin.lt_def.mpr (by simp [j1, j2])
    have h2max_le : j2 ≤ jmax := Fin.le_iff_val_le_val.mpr (by simp [j2]; omega)
    have hη_min_hi : η_chk j0 ≤ η_step t.castSucc := (Finset.mem_filter.mp hjmin_mem).2.2
    have hη_max_lo : η_step t.succ ≤ η_chk jmax := (Finset.mem_filter.mp hjmax_mem).2.1
    have hη2_ge : η_chk jmax ≤ η_chk j2 := by
      rcases eq_or_lt_of_le h2max_le with heq | hlt
      · rw [heq]
      · exact le_of_lt (hchk_strict j2 jmax hlt)
    have hη1_gt : η_chk j2 < η_chk j1 := hchk_strict j1 j2 h12_lt
    have hη0_gt : η_chk j1 < η_chk j0 := hchk_strict j0 j1 h01_lt
    -- All three lie in [η_step t.succ, η_step t.castSucc]
    have hs01 : s t (η_chk j0) ≤ s t (η_chk j1) :=
      hs_anti t (η_chk j1) (η_chk j0) (by linarith) (le_of_lt hη0_gt) hη_min_hi
    have hs12 : s t (η_chk j1) ≤ s t (η_chk j2) :=
      hs_anti t (η_chk j2) (η_chk j1) (by linarith) (le_of_lt hη1_gt) (by linarith)
    let L : ℝ → ℝ := fun u => (1 - u) * z t.castSucc + u * z t.succ
    have hL_btw := haff_between (z t.castSucc) (z t.succ)
      (s t (η_chk j0)) (s t (η_chk j1)) (s t (η_chk j2)) hs01 hs12
    have htr0 := htrack t (η_chk j0) (by linarith) hη_min_hi
    have htr1 := htrack t (η_chk j1) (by linarith) (by linarith)
    have htr2 := htrack t (η_chk j2) (by linarith) (by linarith)
    have ha0 := halt j0; have ha1 := halt j1; have ha2 := halt j2
    rw [abs_le] at htr0 htr1 htr2 ha0 ha1 ha2
    have hmod : j0.val % 2 = 0 ∨ j0.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j0.val
    rcases hmod with h0 | h1m
    · have hm1 : j1.val % 2 = 1 := by simp [j1]; omega
      have hm2 : j2.val % 2 = 0 := by simp [j2]; omega
      simp only [h0, ↓reduceIte, sub_zero] at ha0
      simp only [hm1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at ha1
      simp only [hm2, ↓reduceIte, sub_zero] at ha2
      have hmax_le : max (L (s t (η_chk j0))) (L (s t (η_chk j2))) ≤ δ + γ :=
        max_le (by dsimp [L]; linarith) (by dsimp [L]; linarith)
      have hL1_le : L (s t (η_chk j1)) ≤ δ + γ := le_trans hL_btw.2 hmax_le
      dsimp [L] at hL1_le
      linarith
    · have hm1 : j1.val % 2 = 0 := by simp [j1]; omega
      have hm2 : j2.val % 2 = 1 := by simp [j2]; omega
      simp only [h1m, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at ha0
      simp only [hm1, ↓reduceIte, sub_zero] at ha1
      simp only [hm2, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at ha2
      have hmin_ge : 1 - δ - γ ≤ min (L (s t (η_chk j0))) (L (s t (η_chk j2))) :=
        le_min (by dsimp [L]; linarith) (by dsimp [L]; linarith)
      have hL1_ge : 1 - δ - γ ≤ L (s t (η_chk j1)) := le_trans hmin_ge hL_btw.1
      dsimp [L] at hL1_ge
      linarith
  -- Step 4: Pigeonhole over all T step intervals
  have huniv_sub : (Finset.univ : Finset (Fin (N + 1))) ⊆ Finset.univ.biUnion S := by
    intro j _
    rcases hchk_covered j with ⟨t, ht1, ht2⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht1, ht2⟩⟩
  calc N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := (Finset.card_fin (N + 1)).symm
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ t : Fin T, (S t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin T, 2 := Finset.sum_le_sum fun t _ => hS_le_two t
    _ = 2 * T := by simp; ring

/-- **Theorem 7.7 / Corollary 7.8 (`c`-Space Predictor-Corrector Non-Skipping Iteration Lower Bound)**:
Suppose the coverage central path `c_path : ℝ → Fin m → ℝ` possesses two targets `u, v` whose coverage
difference `c_path η u - c_path η v` alternates between `≤ ε_G` (even checkpoints) and `≥ 3 * ε_G`
(odd checkpoints) across `M_chk + 1` strictly decreasing barrier values `η_chk 0 > ... > η_chk M_chk`.
Then ANY coverage-space IPM generating iterates `c_step 0, ..., c_step T` at monotone `η_step`
spanning `[η_chk M_chk, η_chk 0]` whose linear predictor segments track `c_path` in `ℓ_∞`-norm
within `γ_c < ε_G / 2` satisfies `M_chk + 1 ≤ 2 * T`! -/
theorem ipm_c_space_lower_bound {m : ℕ} (M_chk T : ℕ) (hM : 1 ≤ M_chk)
    (u v : Fin m) (ε_G γ_c : ℝ) (hgap : γ_c < ε_G / 2)
    (η_chk : Fin (M_chk + 1) → ℝ)
    (hchk_strict : ∀ i j : Fin (M_chk + 1), i < j → η_chk j < η_chk i)
    (η_step : Fin (T + 1) → ℝ)
    (_hstep_anti : ∀ i j : Fin (T + 1), i ≤ j → η_step j ≤ η_step i)
    (hstart : η_chk ⟨0, by omega⟩ ≤ η_step ⟨0, by omega⟩)
    (hend : η_step ⟨T, by omega⟩ ≤ η_chk ⟨M_chk, by omega⟩)
    (c_path : ℝ → Fin m → ℝ)
    (halt_even : ∀ q : Fin (M_chk + 1), q.val % 2 = 0 →
      c_path (η_chk q) u - c_path (η_chk q) v ≤ ε_G)
    (halt_odd : ∀ q : Fin (M_chk + 1), q.val % 2 = 1 →
      3 * ε_G ≤ c_path (η_chk q) u - c_path (η_chk q) v)
    (c_step : Fin (T + 1) → Fin m → ℝ) (s : Fin T → ℝ → ℝ)
    (hs_anti : ∀ (t : Fin T) (η₁ η₂ : ℝ),
      η_step t.succ ≤ η₁ → η₁ ≤ η₂ → η₂ ≤ η_step t.castSucc → s t η₂ ≤ s t η₁)
    (htrack : ∀ (t : Fin T) (η : ℝ),
      η_step t.succ ≤ η → η ≤ η_step t.castSucc →
        ∀ i : Fin m, |(1 - s t η) * c_step t.castSucc i + s t η * c_step t.succ i - c_path η i| ≤ γ_c) :
    M_chk + 1 ≤ 2 * T := by
  classical
  have hcover : ∀ (K : ℕ) (g : Fin (K + 1) → ℝ) (y : ℝ),
      g ⟨K, by omega⟩ ≤ y → y ≤ g ⟨0, by omega⟩ →
      (K = 0 ∧ y = g ⟨0, by omega⟩) ∨
      ∃ t : Fin K, g t.succ ≤ y ∧ y ≤ g t.castSucc := by
    intro K
    induction K with
    | zero =>
      intro g y hlo hhi
      exact Or.inl ⟨rfl, le_antisymm hhi hlo⟩
    | succ k ih =>
      intro g y hlo hhi
      by_cases hmid : g ⟨k, by omega⟩ ≤ y
      · rcases ih (fun i => g i.castSucc) y hmid hhi with ⟨hk0, _⟩ | ⟨t, ht1, ht2⟩
        · subst hk0; exact Or.inr ⟨⟨0, by omega⟩, hlo, hhi⟩
        · exact Or.inr ⟨t.castSucc, ht1, ht2⟩
      · push Not at hmid
        exact Or.inr ⟨Fin.last k, hlo, le_of_lt hmid⟩
  have hT_pos : 1 ≤ T := by
    by_contra hT0; push Not at hT0
    have hTeq : T = 0 := by omega
    subst hTeq
    have hlt : η_chk ⟨M_chk, by omega⟩ < η_chk ⟨0, by omega⟩ :=
      hchk_strict ⟨0, by omega⟩ ⟨M_chk, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    linarith
  have hchk_covered : ∀ q : Fin (M_chk + 1),
      ∃ t : Fin T, η_step t.succ ≤ η_chk q ∧ η_chk q ≤ η_step t.castSucc := by
    intro q
    have hlo : η_step ⟨T, by omega⟩ ≤ η_chk q := by
      by_cases hqM : q.val = M_chk
      · have hqeq : q = ⟨M_chk, by omega⟩ := Fin.ext hqM
        rw [hqeq]; exact hend
      · exact le_trans hend (le_of_lt (hchk_strict q ⟨M_chk, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))))
    have hhi : η_chk q ≤ η_step ⟨0, by omega⟩ := by
      by_cases hq0 : q.val = 0
      · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
        rw [hqeq]; exact hstart
      · exact le_trans (le_of_lt (hchk_strict ⟨0, by omega⟩ q (Fin.lt_def.mpr (by dsimp; omega)))) hstart
    rcases hcover T η_step (η_chk q) hlo hhi with ⟨hT0, _⟩ | h
    · omega
    · exact h
  have haff_between : ∀ (a b u0 u1 u2 : ℝ), u0 ≤ u1 → u1 ≤ u2 →
      min ((1 - u0) * a + u0 * b) ((1 - u2) * a + u2 * b) ≤ (1 - u1) * a + u1 * b ∧
      (1 - u1) * a + u1 * b ≤ max ((1 - u0) * a + u0 * b) ((1 - u2) * a + u2 * b) := by
    intro a b u0 u1 u2 h01 h12
    rcases le_total a b with hab | hba
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  let S : Fin T → Finset (Fin (M_chk + 1)) := fun t =>
    Finset.univ.filter fun q : Fin (M_chk + 1) =>
      η_step t.succ ≤ η_chk q ∧ η_chk q ≤ η_step t.castSucc
  have hS_le_two : ∀ t : Fin T, (S t).card ≤ 2 := by
    intro t
    by_contra hgt; push Not at hgt
    have hne : (S t).Nonempty := Finset.card_pos.mp (by omega)
    let qmin : Fin (M_chk + 1) := (S t).min' hne
    let qmax : Fin (M_chk + 1) := (S t).max' hne
    have hqmin_mem : qmin ∈ S t := Finset.min'_mem (S t) hne
    have hqmax_mem : qmax ∈ S t := Finset.max'_mem (S t) hne
    have hsub : S t ⊆ Finset.Icc qmin qmax := fun q hq =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le (S t) q hq, Finset.le_max' (S t) q hq⟩
    have hcard_icc : (Finset.Icc qmin qmax).card ≤ qmax.val + 1 - qmin.val := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have hsub_nat : (Finset.Icc qmin qmax).image Fin.val ⊆ Finset.Icc qmin.val qmax.val := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rcases Finset.mem_Icc.mp hq with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      exact (Finset.card_le_card hsub_nat).trans (le_of_eq (Nat.card_Icc _ _))
    have hcard_le := Finset.card_le_card hsub
    have hspan : qmin.val + 2 ≤ qmax.val := by omega
    let q0 : Fin (M_chk + 1) := qmin
    let q1 : Fin (M_chk + 1) := ⟨qmin.val + 1, by omega⟩
    let q2 : Fin (M_chk + 1) := ⟨qmin.val + 2, by omega⟩
    have h01_lt : q0 < q1 := Fin.lt_def.mpr (by simp [q0, q1])
    have h12_lt : q1 < q2 := Fin.lt_def.mpr (by simp [q1, q2])
    have h2max_le : q2 ≤ qmax := Fin.le_iff_val_le_val.mpr (by simp [q2]; omega)
    have hη_min_hi : η_chk q0 ≤ η_step t.castSucc := (Finset.mem_filter.mp hqmin_mem).2.2
    have hη_max_lo : η_step t.succ ≤ η_chk qmax := (Finset.mem_filter.mp hqmax_mem).2.1
    have hη2_ge : η_chk qmax ≤ η_chk q2 := by
      rcases eq_or_lt_of_le h2max_le with heq | hlt
      · rw [heq]
      · exact le_of_lt (hchk_strict q2 qmax hlt)
    have hη1_gt : η_chk q2 < η_chk q1 := hchk_strict q1 q2 h12_lt
    have hη0_gt : η_chk q1 < η_chk q0 := hchk_strict q0 q1 h01_lt
    have hs01 : s t (η_chk q0) ≤ s t (η_chk q1) :=
      hs_anti t (η_chk q1) (η_chk q0) (by linarith) (le_of_lt hη0_gt) hη_min_hi
    have hs12 : s t (η_chk q1) ≤ s t (η_chk q2) :=
      hs_anti t (η_chk q2) (η_chk q1) (by linarith) (le_of_lt hη1_gt) (by linarith)
    let a_d : ℝ := c_step t.castSucc u - c_step t.castSucc v
    let b_d : ℝ := c_step t.succ u - c_step t.succ v
    let L : ℝ → ℝ := fun w => (1 - w) * a_d + w * b_d
    have hL_btw := haff_between a_d b_d (s t (η_chk q0)) (s t (η_chk q1)) (s t (η_chk q2)) hs01 hs12
    have hdiff_err : ∀ (η : ℝ), η_step t.succ ≤ η → η ≤ η_step t.castSucc →
        |L (s t η) - (c_path η u - c_path η v)| ≤ 2 * γ_c := by
      intro η hlo hhi
      have hu := abs_le.mp (htrack t η hlo hhi u)
      have hv := abs_le.mp (htrack t η hlo hhi v)
      have hid : L (s t η) - (c_path η u - c_path η v) =
          ((1 - s t η) * c_step t.castSucc u + s t η * c_step t.succ u - c_path η u) -
          ((1 - s t η) * c_step t.castSucc v + s t η * c_step t.succ v - c_path η v) := by
        dsimp [L, a_d, b_d]; ring
      rw [hid, abs_le]
      constructor <;> linarith
    have he0 := abs_le.mp (hdiff_err (η_chk q0) (by linarith) hη_min_hi)
    have he1 := abs_le.mp (hdiff_err (η_chk q1) (by linarith) (by linarith))
    have he2 := abs_le.mp (hdiff_err (η_chk q2) (by linarith) (by linarith))
    rcases Nat.mod_two_eq_zero_or_one q0.val with h0 | h0
    · have hm1 : q1.val % 2 = 1 := by simp [q1]; omega
      have hm2 : q2.val % 2 = 0 := by simp [q2]; omega
      have hc0 := halt_even q0 h0
      have hc1 := halt_odd q1 hm1
      have hc2 := halt_even q2 hm2
      have hmax_le : max (L (s t (η_chk q0))) (L (s t (η_chk q2))) ≤ ε_G + 2 * γ_c :=
        max_le (by linarith) (by linarith)
      have hL1_le : L (s t (η_chk q1)) ≤ ε_G + 2 * γ_c := le_trans hL_btw.2 hmax_le
      linarith
    · have hm1 : q1.val % 2 = 0 := by simp [q1]; omega
      have hm2 : q2.val % 2 = 1 := by simp [q2]; omega
      have hc0 := halt_odd q0 h0
      have hc1 := halt_even q1 hm1
      have hc2 := halt_odd q2 hm2
      have hmin_ge : 3 * ε_G - 2 * γ_c ≤ min (L (s t (η_chk q0))) (L (s t (η_chk q2))) :=
        le_min (by linarith) (by linarith)
      have hL1_ge : 3 * ε_G - 2 * γ_c ≤ L (s t (η_chk q1)) := le_trans hmin_ge hL_btw.1
      linarith
  have huniv_sub : (Finset.univ : Finset (Fin (M_chk + 1))) ⊆ Finset.univ.biUnion S := by
    intro q _
    rcases hchk_covered q with ⟨t, ht1, ht2⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ht1, ht2⟩⟩
  calc M_chk + 1 = (Finset.univ : Finset (Fin (M_chk + 1))).card := (Finset.card_fin (M_chk + 1)).symm
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ t : Fin T, (S t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin T, 2 := Finset.sum_le_sum fun t _ => hS_le_two t
    _ = 2 * T := by simp; ring

/-- **Softmax-Scaled Neighborhood Corollary in `c`-Space**:
If each linear predictor segment tracks `c_path(η)` within softmax-scaled neighborhood width `K * η`
(`|(L_c(η))_i - c_path(η)_i| ≤ K * η` on `[η_step(t+1), η_step(t)]`, with `0 ≤ K` and
`K * η_step 0 < ε_G / 2`), then `M_chk + 1 ≤ 2 * T`. -/
theorem ipm_c_space_softmax_scaled_lower_bound {m : ℕ} (M_chk T : ℕ) (hM : 1 ≤ M_chk)
    (u v : Fin m) (ε_G K : ℝ) (hK : 0 ≤ K)
    (η_chk : Fin (M_chk + 1) → ℝ)
    (hchk_strict : ∀ i j : Fin (M_chk + 1), i < j → η_chk j < η_chk i)
    (η_step : Fin (T + 1) → ℝ)
    (hstep_anti : ∀ i j : Fin (T + 1), i ≤ j → η_step j ≤ η_step i)
    (hstart : η_chk ⟨0, by omega⟩ ≤ η_step ⟨0, by omega⟩)
    (hend : η_step ⟨T, by omega⟩ ≤ η_chk ⟨M_chk, by omega⟩)
    (hscale : K * η_step ⟨0, by omega⟩ < ε_G / 2)
    (c_path : ℝ → Fin m → ℝ)
    (halt_even : ∀ q : Fin (M_chk + 1), q.val % 2 = 0 →
      c_path (η_chk q) u - c_path (η_chk q) v ≤ ε_G)
    (halt_odd : ∀ q : Fin (M_chk + 1), q.val % 2 = 1 →
      3 * ε_G ≤ c_path (η_chk q) u - c_path (η_chk q) v)
    (c_step : Fin (T + 1) → Fin m → ℝ) (s : Fin T → ℝ → ℝ)
    (hs_anti : ∀ (t : Fin T) (η₁ η₂ : ℝ),
      η_step t.succ ≤ η₁ → η₁ ≤ η₂ → η₂ ≤ η_step t.castSucc → s t η₂ ≤ s t η₁)
    (htrack_scaled : ∀ (t : Fin T) (η : ℝ),
      η_step t.succ ≤ η → η ≤ η_step t.castSucc →
        ∀ i : Fin m, |(1 - s t η) * c_step t.castSucc i + s t η * c_step t.succ i - c_path η i| ≤ K * η) :
    M_chk + 1 ≤ 2 * T := by
  refine ipm_c_space_lower_bound M_chk T hM u v ε_G (K * η_step ⟨0, by omega⟩) hscale
    η_chk hchk_strict η_step hstep_anti hstart hend c_path halt_even halt_odd c_step s hs_anti ?_
  intro t η hlo hhi i
  have hη_le0 : η ≤ η_step ⟨0, by omega⟩ :=
    le_trans hhi (hstep_anti ⟨0, by omega⟩ t.castSucc (Fin.zero_le _))
  exact le_trans (htrack_scaled t η hlo hhi i) (mul_le_mul_of_nonneg_left hη_le0 hK)

end BayesianSecurityGames

#print axioms BayesianSecurityGames.lambda_monotonicity
#print axioms BayesianSecurityGames.cycle_potential_strict_decrease
#print axioms BayesianSecurityGames.expGame_exact_BNE
#print axioms BayesianSecurityGames.expGame_strictly_increasing_budget
#print axioms BayesianSecurityGames.expGame_base_type_flips
#print axioms BayesianSecurityGames.expGame_all_BNE_flip
#print axioms BayesianSecurityGames.expGame_budget_lt_m_sub_one
#print axioms BayesianSecurityGames.expGame_single_perturbed_slope
#print axioms BayesianSecurityGames.dPot_stage1_mod4
#print axioms BayesianSecurityGames.mMatrix_L1_accretive
#print axioms BayesianSecurityGames.mMatrix_injective
#print axioms BayesianSecurityGames.gain2Chain_pStar_witness
#print axioms BayesianSecurityGames.logBarrier_convex_subgradient
#print axioms BayesianSecurityGames.central_path_TV_from_alternation
#print axioms BayesianSecurityGames.ipm_piecewise_linear_lower_bound
#print axioms BayesianSecurityGames.ipm_c_space_lower_bound
#print axioms BayesianSecurityGames.ipm_c_space_softmax_scaled_lower_bound

#print axioms BayesianSecurityGames.cycle_entering_rate_iff_contracting
#print axioms BayesianSecurityGames.perturbed_prior_tie_break
#print axioms BayesianSecurityGames.expGame_budget_split_mid
#print axioms BayesianSecurityGames.expGame_continuous_homotopy_flips
#print axioms BayesianSecurityGames.algLCP_variational_gap
