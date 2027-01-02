/-
Copyright (c) 2027 Lewis Tang. Released under the Apache 2.0 license.
-/
import BayesianSecurityGames

/-! # Explicit budget tracking in Bayesian simple security games

Theorems are over the full finite game and arbitrary dimension unless the
statement specifies an abstract sample or path hypothesis. See the README
for the links between the numerical constants and the manuscript.
-/

namespace BayesianSecurityGames
open scoped BigOperators

/-! ### Budget moves with fixed attacks (Corollary 4.4) -/

/-- The endpoint invariant of a successful budget increase. Only sites maximizing
the marginal defender score among initially open sites may increase. -/
structure FixedAttackMove {m k : ℕ} (G : SecurityGame ℝ m k) where
  lo : ℝ
  hi : ℝ
  left : Fin m → ℝ
  right : Fin m → ℝ
  attack : Fin k → Fin m → ℝ
  inc : lo < hi
  startBR : IsBayesNash G lo left attack
  endBR : IsBayesNash G hi right attack
  rise : ∀ i, left i ≤ right i
  best : ∀ i j, left i < right i → left j < 1 → defGain G attack j ≤ defGain G attack i

/-- Equilibria exist at every intervening budget with exactly the same attack.
No assumption on how endpoints of different moves are joined is needed. -/
theorem FixedAttackMove.intermediate {m k : ℕ} {G : SecurityGame ℝ m k}
    (M : FixedAttackMove G) {r : ℝ} (hl : M.lo ≤ r) (hr : r ≤ M.hi) :
    ∃ c, IsBayesNash G r c M.attack := by
  let u := (r - M.lo) / (M.hi - M.lo)
  have hpos : 0 < M.hi - M.lo := sub_pos.mpr M.inc
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hpos.le
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
  let c := fun i => (1-u)*M.left i + u*M.right i
  have hb (i) : M.left i ≤ c i ∧ c i ≤ M.right i := by
    dsimp only [c]
    constructor <;> nlinarith [M.rise i]
  refine ⟨c, ?_, fun i => (M.startBR.hc_nonneg i).trans (hb i).1,
    fun i => (hb i).2.trans (M.endBR.hc_le_one i),
    M.startBR.hx_nonneg, M.startBR.hx_sum, ?_, ?_⟩
  · dsimp only [c]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      M.startBR.hc_sum, M.endBR.hc_sum]
    have he : u * (M.hi - M.lo) = r - M.lo := div_mul_cancel₀ _ hpos.ne'
    linarith
  · intro θ i j hx
    have ha := mul_le_mul_of_nonneg_left (M.startBR.hatk_br θ i j hx) hv
    have he := mul_le_mul_of_nonneg_left (M.endBR.hatk_br θ i j hx) hu
    unfold atkUtil at *
    dsimp only [c]
    linarith
  · intro i j hi hj
    have hj' := lt_of_le_of_lt (hb j).1 hj
    rcases (M.rise i).eq_or_lt with he|ht
    · exact M.startBR.hdef_br i j (by linarith [(hb i).2]) hj'
    · exact M.best i j ht hj'

/-- The literal one-exception game needs at least 2^d+1 fixed-attack
moves to cover the full sweep. This is independent of pivot tie-breaking. -/
theorem expGame_fixed_attack_moves (d N : ℕ) (hd : 2 ≤ d)
    (M : Fin N → FixedAttackMove (expGame ℝ d))
    (cover : ∀ r : ℝ, 0 ≤ r → r ≤ ((2*d+1 : ℕ) : ℝ) →
      ∃ i, (M i).lo ≤ r ∧ r ≤ (M i).hi) :
    2^d + 1 ≤ N := by
  let cp := fun j => ∑ v, expCov ℝ d j v
  have hmono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2^d) : cp a ≤ cp b := by
    induction b with
    | zero => have : a = 0 := by omega
              exact this ▸ le_rfl
    | succ n ih =>
      by_cases h : a = n+1
      · exact h ▸ le_rfl
      · exact (ih (by omega) (by omega)).trans
          (expGame_strictly_increasing_budget ℝ d n (by omega)).le
  have hcp (j : Fin (2^d+1)) : ∃ i, (M i).lo ≤ cp j.val ∧ cp j.val ≤ (M i).hi := by
    obtain ⟨l,r⟩ := expGame_budget_lt_m_sub_one ℝ d hd j.val (by omega)
    exact cover _ l.le r.le
  choose f hf using hcp
  have sep (i j : Fin (2^d+1)) (hlt : i < j) : f i ≠ f j := by
    intro he
    have hnext : cp (i.val+1) ≤ (M (f i)).hi :=
      (hmono _ j.val hlt (by omega)).trans (he.symm ▸ (hf j).2)
    obtain ⟨_,h₀⟩ := (M (f i)).intermediate (hf i).1 (hf i).2
    obtain ⟨_,h₁⟩ := (M (f i)).intermediate
      ((hf i).1.trans (expGame_strictly_increasing_budget ℝ d i.val (by omega)).le) hnext
    have a := abs_le.mp (expGame_all_BNE_flip ℝ d i.val (by omega) h₀).2.2
    have b := abs_le.mp (expGame_all_BNE_flip ℝ d (i.val+1) (by omega) h₁).2.2
    by_cases p : i.val % 2 = 0
    · rw [if_pos p] at a
      rw [if_neg (show (i.val+1)%2 ≠ 0 by omega)] at b
      linarith
    · rw [if_neg p] at a
      rw [if_pos (show (i.val+1)%2 = 0 by omega)] at b
      linarith
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hl|he|hg
    · exact (sep i j hl h).elim
    · exact he
    · exact (sep j i hg h.symm).elim
  simpa using Fintype.card_le_of_injective f inj

end BayesianSecurityGames

namespace BayesianSecurityGames

theorem expGame_total_mass (d : ℕ) : expTotalMass d + 3 = 5 * 2^d := by
  have cap : ∀ n, (∑ e, dCap n e) + 3 = 4 * 2^n := by
    intro n
    induction n with
    | zero => simp [dCap,dEdge]
    | succ n ih =>
      let g : Fin ((4*n+1)+4) → ℕ := dCap (n+1)
      change (∑ e, g e) + 3 = _
      rw [sum_fin_add_four]
      have hcap (e : Fin (4*n+1)) : g ⟨e.val, by omega⟩ = dCap n e := by
        simp [g,dCap,dEdge,e.isLt]
      simp_rw [hcap]
      simp only [g,dCap,dEdge] at *
      simp only [lt_self_iff_false, dite_false, if_true] at *
      rw [pow_succ]
      split_ifs <;> first | omega | (dsimp only; omega)
  unfold expTotalMass
  rw [Fin.sum_univ_castSucc]
  have head (θ : Fin (4*d+1)) : expRawP d θ.castSucc = dCap d θ := by
    simp [expRawP,θ.isLt]
  have tail : expRawP d (Fin.last (4*d+1)) = 2^d := by simp [expRawP]
  simp_rw [head, tail]
  have := cap d
  omega

end BayesianSecurityGames

namespace BayesianSecurityGames

/-! ## Regret comparison for a single exceptional slope and switch rigidity -/

section TrackingRegret

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m k : ℕ}

/-- Ex ante expected attack utility, with one strategy row per type. -/
def atkValue (G : SecurityGame F m k) (c : Fin m → F) (x : Fin k → Fin m → F) : F :=
  ∑ θ, G.p θ * ∑ v, x θ v * atkUtil G c θ v

/-- The site s only witnesses that the target set is nonempty. -/
def atkBest (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F) (θ : Fin k) : F :=
  Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (atkUtil G c θ)

/-- Ex ante attacker regret, in the game's original payoff units. -/
def atkRegret (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (x : Fin k → Fin m → F) : F :=
  (∑ θ, G.p θ * atkBest G s c θ) - atkValue G c x

theorem atkUtil_le_best (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (θ : Fin k) (v : Fin m) : atkUtil G c θ v ≤ atkBest G s c θ :=
  Finset.le_sup' (atkUtil G c θ) (Finset.mem_univ v)

def atkRowLoss (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (x : Fin k → Fin m → F) (θ : Fin k) : F :=
  ∑ v, G.p θ * x θ v * (atkBest G s c θ - atkUtil G c θ v)

theorem atkRegret_sum (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (x : Fin k → Fin m → F) (hsum : ∀ θ, ∑ v, x θ v = 1) :
    atkRegret G s c x = ∑ θ, atkRowLoss G s c x θ := by
  unfold atkRegret atkValue
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [atkRowLoss, mul_sub, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]

theorem atkRowLoss_nonneg (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (x : Fin k → Fin m → F) (hx : ∀ θ v, 0 ≤ x θ v) (θ : Fin k) :
    0 ≤ atkRowLoss G s c x θ :=
  Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (G.hp θ).le (hx θ v))
    (sub_nonneg.mpr (atkUtil_le_best G s c θ v))

theorem atkRegret_nonneg (G : SecurityGame F m k) (s : Fin m) (c : Fin m → F)
    (x : Fin k → Fin m → F) (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1) :
    0 ≤ atkRegret G s c x := by
  rw [atkRegret_sum G s c x hsum]
  exact Finset.sum_nonneg fun θ _ => atkRowLoss_nonneg G s c x hx θ

theorem atkRegret_bne (G : SecurityGame F m k) (s : Fin m)
    {r : F} {c : Fin m → F} {x : Fin k → Fin m → F} (h : IsBayesNash G r c x) :
    atkRegret G s c x = 0 := by
  rw [atkRegret_sum G s c x h.hx_sum]
  refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun v _ => ?_
  rcases (h.hx_nonneg θ v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero, zero_mul]
  have he : atkBest G s c θ = atkUtil G c θ v :=
    le_antisymm (Finset.sup'_le _ _ fun w _ => h.hatk_br θ v w hv) (atkUtil_le_best G s c θ v)
  rw [he, sub_self, mul_zero]

/-- Coverage dependence of expected utility. All deviations from the common
unit-slope term are isolated in the exceptional entry (τ,s). -/
theorem atkValue_slope_delta (G : SecurityGame F m k) (τ : Fin k) (s : Fin m) (α : F)
    (hb : ∀ θ v, G.b θ v = if θ = τ ∧ v = s then 1 + α else 1)
    (c c₀ : Fin m → F) (x : Fin k → Fin m → F) :
    atkValue G c₀ x - atkValue G c x =
    (∑ v, atkMass G x v * (c v - c₀ v)) + G.p τ * x τ s * α * (c s - c₀ s) := by
  have hs (θ : Fin k) (v : Fin m) :
      G.p θ * (x θ v * (atkUtil G c₀ θ v - atkUtil G c θ v)) =
      G.p θ * x θ v * (c v - c₀ v) +
      (if θ = τ then if v = s then G.p θ * x θ v * α * (c v - c₀ v) else 0 else 0) := by
    unfold atkUtil
    rw [hb]
    by_cases ht : θ = τ <;> by_cases hv : v = s <;> simp [ht, hv] <;> ring
  unfold atkValue
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, hs,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  unfold atkMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- On a game with a single exceptional slope, compare the attack regrets
at the two crossed profiles. The candidate may have a different budget.
The load estimate is the hypothesis supplied by the interior argument. -/
theorem reverse_regret (G : SecurityGame F m k) (τ : Fin k) (s : Fin m)
    {α r₀ e : F} (ha : 0 ≤ α)
    (hb : ∀ θ v, G.b θ v = if θ = τ ∧ v = s then 1 + α else 1)
    {c c₀ : Fin m → F} {x x₀ : Fin k → Fin m → F}
    (h₀ : IsBayesNash G r₀ c₀ x₀)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret G s c x ≤ e)
    (hload : ∑ v, |atkMass G x₀ v - atkMass G x v| ≤ 8 * e) :
    atkRegret G s c x₀ + atkRegret G s c₀ x ≤
      9 * e + G.p τ * α * |c s - c₀ s| := by
  have hsplit : atkRegret G s c x₀ + atkRegret G s c₀ x =
      atkRegret G s c x +
      (∑ v, (atkMass G x₀ v - atkMass G x v) * (c v - c₀ v)) +
      (x₀ τ s - x τ s) * (G.p τ * α) * (c s - c₀ s) := by
    have hzero := atkRegret_bne G s h₀
    unfold atkRegret at hzero ⊢
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith only [hzero, atkValue_slope_delta G τ s α hb c c₀ x,
      atkValue_slope_delta G τ s α hb c c₀ x₀]
  have hterm (a b : F) (h : |b| ≤ 1) : a * b ≤ |a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) h
  have hmain : (∑ v, (atkMass G x₀ v - atkMass G x v) * (c v - c₀ v)) ≤ 8 * e := by
    refine le_trans (Finset.sum_le_sum fun v _ => hterm _ _ ?_) hload
    exact abs_sub_le_iff.mpr ⟨by linarith [hc' v, h₀.hc_nonneg v],
      by linarith [hc v, h₀.hc_le_one v]⟩
  have hxt : x τ s ≤ 1 :=
    (Finset.single_le_sum (f := x τ) (fun v _ => hx τ v)
      (Finset.mem_univ s)).trans (hsum τ).le
  have hx₀t : x₀ τ s ≤ 1 :=
    (Finset.single_le_sum (f := x₀ τ) (fun v _ => h₀.hx_nonneg τ v)
      (Finset.mem_univ s)).trans (h₀.hx_sum τ).le
  have hprob : |x₀ τ s - x τ s| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hx τ s], by linarith [h₀.hx_nonneg τ s]⟩
  have hextra := hterm (c s - c₀ s) (x₀ τ s - x τ s) hprob
  rw [hsplit]
  linarith only [he, hmain, mul_le_mul_of_nonneg_left hextra (mul_nonneg (G.hp τ).le ha)]

/-- A split row of unit slopes controls one difference of coverage shifts.
The inverse minimum endpoint mass is bounded by L. -/
private theorem split_shift (G : SecurityGame F m k) (s : Fin m)
    {r₀ L : F} (hL : 0 ≤ L) {c₀ : Fin m → F} {x₀ : Fin k → Fin m → F}
    (h₀ : IsBayesNash G r₀ c₀ x₀) (c : Fin m → F) (θ : Fin k) (u v : Fin m)
    (hu : G.b θ u = 1 ∧ 1 ≤ L * (G.p θ * x₀ θ u))
    (hv : G.b θ v = 1 ∧ 1 ≤ L * (G.p θ * x₀ θ v)) :
    |(c u - c₀ u) - (c v - c₀ v)| ≤ L * atkRowLoss G s c x₀ θ := by
  have hdir (i j : Fin m)
      (hi : G.b θ i = 1 ∧ 1 ≤ L * (G.p θ * x₀ θ i))
      (hj : G.b θ j = 1 ∧ 1 ≤ L * (G.p θ * x₀ θ j)) :
      (c i - c₀ i) - (c j - c₀ j) ≤ L * atkRowLoss G s c x₀ θ := by
    have hxj : 0 < x₀ θ j := by
      by_contra! hh
      have := mul_nonpos_of_nonneg_of_nonpos hL
        (mul_nonpos_of_nonneg_of_nonpos (G.hp θ).le hh)
      linarith [hj.2]
    have hbr := h₀.hatk_br θ j i hxj
    have hdiff : (c i - c₀ i) - (c j - c₀ j) ≤ atkBest G s c θ - atkUtil G c θ i := by
      have hmax := atkUtil_le_best G s c θ j
      unfold atkUtil at hmax hbr ⊢
      rw [hi.1, hj.1] at hbr
      rw [hj.1] at hmax
      rw [hi.1]
      linarith
    have hloss : G.p θ * x₀ θ i * (atkBest G s c θ - atkUtil G c θ i) ≤
        atkRowLoss G s c x₀ θ := by
      unfold atkRowLoss
      exact Finset.single_le_sum (fun v _ =>
        mul_nonneg (mul_nonneg (G.hp θ).le (h₀.hx_nonneg θ v))
          (sub_nonneg.mpr (atkUtil_le_best G s c θ v))) (Finset.mem_univ i)
    refine hdiff.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hloss hL))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sub_nonneg.mpr (atkUtil_le_best G s c θ i)) hi.2
  exact abs_sub_le_iff.mpr ⟨hdir u v hu hv, hdir v u hv hu⟩

/-- Every pair of sites is joined by split ordinary rows. Rows must be
distinct along each path, and each endpoint receives prior-weighted
mass at least 1/L. At a half-index in G_d one takes L = 2W. -/
def SplitConnected (G : SecurityGame F m k) (x₀ : Fin k → Fin m → F) (L : F) : Prop :=
  ∀ u v : Fin m, ∃ (n : ℕ) (p : ℕ → Fin m) (a : ℕ → Fin k),
    p 0 = u ∧ p n = v ∧ Set.InjOn a ↑(Finset.range n) ∧
    ∀ i < n, (G.b (a i) (p i) = 1 ∧ 1 ≤ L * (G.p (a i) * x₀ (a i) (p i))) ∧
      (G.b (a i) (p (i+1)) = 1 ∧ 1 ≤ L * (G.p (a i) * x₀ (a i) (p (i+1))))

/-- A path uses each row at most once, so the diameter bound has no
factor depending on the number of sites. -/
theorem splitConnected_diameter (G : SecurityGame F m k) (s : Fin m)
    {r₀ L : F} (hL : 0 ≤ L) {c₀ : Fin m → F} {x₀ : Fin k → Fin m → F}
    (h₀ : IsBayesNash G r₀ c₀ x₀) (hpath : SplitConnected G x₀ L)
    (c : Fin m → F) (u v : Fin m) :
    |(c u - c₀ u) - (c v - c₀ v)| ≤ L * atkRegret G s c x₀ := by
  obtain ⟨n,p,a,hv,hu,ha,hedge⟩ := hpath v u
  let f := fun i => c (p i) - c₀ (p i)
  have heq : (∑ i ∈ Finset.range n, (f (i+1) - f i)) =
      (c u - c₀ u) - (c v - c₀ v) := by
    rw [Finset.sum_range_sub]
    simp [f, hu, hv]
  rw [← heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrows : (∑ i ∈ Finset.range n, atkRowLoss G s c x₀ (a i)) ≤ atkRegret G s c x₀ := by
    rw [← Finset.sum_image ha, atkRegret_sum G s c x₀ h₀.hx_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun θ _ _ => atkRowLoss_nonneg G s c x₀ h₀.hx_nonneg θ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrows hL)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hv',hu'⟩ := hedge i (Finset.mem_range.mp hi)
  exact split_shift G s hL h₀ c (a i) (p (i+1)) (p i) hu' hv'

/-- Average the diameter estimate to compare with the change in mean budget. -/
theorem splitConnected_mean (G : SecurityGame F m k) (s : Fin m)
    {r r₀ L : F} (hL : 0 ≤ L) {c c₀ : Fin m → F} {x₀ : Fin k → Fin m → F}
    (h₀ : IsBayesNash G r₀ c₀ x₀) (hpath : SplitConnected G x₀ L)
    (hr : ∑ t, c t = r) (u : Fin m) :
    |c u - c₀ u - (r-r₀)/m| ≤ L * atkRegret G s c x₀ := by
  have hm : (0 : F) < m := Nat.cast_pos.mpr (Nat.zero_le s.val |>.trans_lt s.isLt)
  have heq : (∑ v, ((c u - c₀ u) - (c v - c₀ v))) =
      (c u - c₀ u - (r-r₀)/m) * m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_sub_distrib, hr, h₀.hc_sum,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sub_mul, div_mul_cancel₀ _ hm.ne', mul_comm]
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, ← heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_card_nsmul Finset.univ
    (fun v => |(c u - c₀ u) - (c v - c₀ v)|) (L * atkRegret G s c x₀)
    (fun v _ => splitConnected_diameter G s hL h₀ hpath c u v)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hh

/-- Candidate relative to a switch equilibrium. The load bound is kept
explicit to separate the interior estimate from the path argument. -/
structure SwitchComparison (G : SecurityGame F m k) (τ : Fin k) (s : Fin m)
    (α L r r₀ e : F) (c c₀ : Fin m → F) (x x₀ : Fin k → Fin m → F) : Prop where
  ha : 0 ≤ α
  hL : 0 < L
  hb : ∀ θ v, G.b θ v = if θ = τ ∧ v = s then 1 + α else 1
  href : IsBayesNash G r₀ c₀ x₀
  hpath : SplitConnected G x₀ L
  hr : ∑ v, c v = r
  hc : ∀ v, 0 ≤ c v
  hc' : ∀ v, c v ≤ 1
  hx : ∀ θ v, 0 ≤ x θ v
  hsum : ∀ θ, ∑ v, x θ v = 1
  he : atkRegret G s c x ≤ e
  hload : ∑ v, |atkMass G x₀ v - atkMass G x v| ≤ 8 * e

variable {G : SecurityGame F m k} {τ : Fin k} {s : Fin m} {α L r r₀ e : F}
  {c c₀ : Fin m → F} {x x₀ : Fin k → Fin m → F}

/-- Unscaled switch inequality. For L = 2W the feedback coefficient
is 2W times the bypass prior times its extra slope. -/
theorem switch_bound (h : SwitchComparison G τ s α L r r₀ e c c₀ x x₀) :
    (1 - L * (G.p τ * α)) * atkRegret G s c x₀ ≤
      9 * e + G.p τ * α * |(r-r₀)/m| := by
  have hcross := reverse_regret G τ s h.ha h.hb h.href h.hc h.hc' h.hx h.hsum h.he h.hload
  have hd := splitConnected_mean G s h.hL.le h.href h.hpath h.hr s
  have htri := abs_sub_le (c s - c₀ s) ((r-r₀)/m) 0
  rw [sub_zero, sub_zero] at htri
  have hmul := mul_le_mul_of_nonneg_left
    (htri.trans (add_le_add_left hd _)) (mul_nonneg (G.hp τ).le h.ha)
  linarith only [hcross, hmul, atkRegret_nonneg G s c₀ x h.hx h.hsum]

/-- The tolerance σ/256 is ε/(128 L) when L = 2W. -/
theorem switch_close (h : SwitchComparison G τ s α L r₀ r₀ e c c₀ x x₀)
    (hk : L * (G.p τ * α) < 1/2) {ε : F} (hε : 0 < ε) (he : e ≤ ε/(128 * L))
    (u : Fin m) : |c u - c₀ u| < ε/4 := by
  have hb := switch_bound h
  have hm := splitConnected_mean G s h.hL.le h.href h.hpath h.hr u
  simp only [sub_self, zero_div, abs_zero, mul_zero, add_zero, sub_zero] at hb hm
  have hr := atkRegret_nonneg G s c x₀ h.href.hx_nonneg h.href.hx_sum
  have hr' : atkRegret G s c x₀ ≤ 18 * e := by
    linarith only [hb, mul_le_mul_of_nonneg_right hk.le hr]
  have hL := h.hL
  have he' := (le_div_iff₀ (by positivity : 0 < 128 * L)).mp he
  linarith only [he', hε, hm, mul_le_mul_of_nonneg_left hr' hL.le]

/-- With zero error, the reference coverage is unique at its own budget.
At a different budget the sink lies strictly on the corresponding side. -/
theorem switch_rigidity (h : SwitchComparison G τ s α L r r₀ 0 c c₀ x x₀)
    (hk : L * (G.p τ * α) < 1/2) :
    (r = r₀ → c = c₀) ∧ (r < r₀ → c s < c₀ s) ∧ (r₀ < r → c₀ s < c s) := by
  have hm : (0 : F) < m := Nat.cast_pos.mpr ((Nat.zero_le s.val).trans_lt s.isLt)
  have hmul := mul_le_mul_of_nonneg_left (switch_bound h) h.hL.le
  have hr := mul_nonneg h.hL.le (atkRegret_nonneg G s c x₀ h.href.hx_nonneg h.href.hx_sum)
  have hmean := splitConnected_mean G s h.hL.le h.href h.hpath h.hr
  have hh := mul_le_mul_of_nonneg_right hk.le hr
  have hclose (hne : r ≠ r₀) : |c s - c₀ s - (r-r₀)/m| < |(r-r₀)/m| := by
    have hpos := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) hm.ne')
    linarith only [hmul, hh, hmean s, mul_lt_mul_of_pos_right hk hpos]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    funext u
    have hu := hmean u
    rw [heq, sub_self, zero_div, abs_zero] at hmul
    rw [heq, sub_self, zero_div, sub_zero] at hu
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hmul, hh, hu]))
  · intro hlt
    have hc := hclose hlt.ne
    rw [abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hlt) hm)] at hc
    linarith only [(abs_lt.mp hc).2]
  · intro hgt
    have hc := hclose hgt.ne'
    rw [abs_of_pos (div_pos (sub_pos.mpr hgt) hm)] at hc
    linarith only [(abs_lt.mp hc).1]

/-- Defender regret ≤ e expressed by all feasible deviations. -/
def DefenderErrorLE (G : SecurityGame F m k) (c : Fin m → F)
    (x : Fin k → Fin m → F) (e : F) : Prop :=
  ∀ y : Fin m → F, (∀ v, 0 ≤ y v) → (∀ v, y v ≤ 1) → (∑ v, y v) = ∑ v, c v →
    ∑ v, defGain G x v * (y v - c v) ≤ e

private theorem transfer_eighth (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (hd : DefenderErrorLE G c x e) (u v : Fin m)
    (hu : 1/8 ≤ c u) (hv : c v ≤ 7/8) : defGain G x v - defGain G x u ≤ 8*e := by
  let y := fun t => c t + (if t = v then 1/8 else 0) - (if t = u then 1/8 else 0)
  have hbox : ∀ t, 0 ≤ y t ∧ y t ≤ 1 := by
    intro t
    unfold y
    have hlo := hc t
    have hhi := hc' t
    split_ifs <;> subst_vars <;> constructor <;> linarith only [hu, hv, hlo, hhi]
  have hsum : (∑ v, y v) = ∑ v, c v := by
    simp [y, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hgain := hd y (fun t => (hbox t).1) (fun t => (hbox t).2) hsum
  have hstep (t : Fin m) : defGain G x t * (y t - c t) =
      (if t = v then defGain G x t / 8 else 0) -
      (if t = u then defGain G x t / 8 else 0) := by
    unfold y
    split_ifs <;> ring
  simp only [hstep, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hgain
  linarith only [hgain]

/-- If one action loses at least a in each row, its total mass times a
is bounded by the ex ante regret. -/
theorem site_loss_bound (hz : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret G s c x ≤ e) (u : Fin m) (a : F)
    (hgap : ∀ θ, a ≤ atkBest G s c θ - atkUtil G c θ u) :
    atkMass G x u * a ≤ e := by
  rw [atkRegret_sum G s c x hsum] at he
  unfold atkMass
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun θ _ => ?_) he
  refine le_trans (mul_le_mul_of_nonneg_left (hgap θ)
    (mul_nonneg (G.hp θ).le (hz θ u))) ?_
  unfold atkRowLoss
  exact Finset.single_le_sum (fun t _ => mul_nonneg (mul_nonneg (G.hp θ).le (hz θ t))
    (sub_nonneg.mpr (atkUtil_le_best G s c θ t))) (Finset.mem_univ u)

theorem bne_defender_error (h : IsBayesNash G r c x) : DefenderErrorLE G c x 0 := by
  intro y hy hy' hsum
  by_cases hr : ∀ v, c v = 1
  · have heq : ∀ v, y v = c v := by
      intro v
      refine le_antisymm ((hy' v).trans (hr v).ge) ?_
      by_contra! hlt
      exact (Finset.sum_lt_sum (fun i _ => (hy' i).trans (hr i).ge)
        ⟨v, Finset.mem_univ _, hlt⟩).ne hsum
    simp [heq]
  obtain ⟨v,hv⟩ := not_forall.mp hr
  have hlt := lt_of_le_of_ne (h.hc_le_one v) hv
  have htot : (∑ t, c t) < (m : F) := by
    simpa using (Finset.sum_lt_sum (fun i _ => h.hc_le_one i)
      ⟨v, Finset.mem_univ v, hlt⟩)
  rw [h.hc_sum] at htot
  obtain ⟨lam,hlam⟩ := h.exists_isLambdaBNE htot
  calc
    _ ≤ ∑ t, lam * (y t - c t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rcases lt_trichotomy (y t) (c t) with ht|ht|ht
      · exact mul_le_mul_of_nonpos_right (hlam.hdef_lo t ((hy t).trans_lt ht))
          (sub_nonpos.mpr ht.le)
      · rw [ht, sub_self, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hlam.hdef_hi t (ht.trans_le (hy' t)))
          (sub_nonneg.mpr ht.le)
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self, mul_zero]

/-- Small regret forces interior coverages and small load error. The
utility gap is uniform in each row. W bounds the largest defender gain. -/
theorem tracking_interior (G : SecurityGame F m k) (s : Fin m)
    {W δ : F} (hw : 0 < W) (hw' : ∀ v, G.w v ≤ W)
    (hq : ∑ v, 1 / G.w v = 1)
    (hgap : ∀ θ u v, c u - c v - δ ≤ atkUtil G c θ v - atkUtil G c θ u)
    (hlo : (m : F)/4 ≤ ∑ v, c v) (hhi : (∑ v, c v) ≤ 13*(m : F)/16)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret G s c x ≤ e) (hd : DefenderErrorLE G c x e)
    (he' : 8*e ≤ 1/2) (hδ : δ + 2*W*e ≤ 1/32) :
    (∀ v, 1/8 ≤ c v ∧ c v ≤ 7/8) ∧
    (∑ v, |1 / G.w v - atkMass G x v|) ≤ 8 * e := by
  have hm : (0 : F) < m := Nat.cast_pos.mpr ((Nat.zero_le s.val).trans_lt s.isLt)
  have he0 := (atkRegret_nonneg G s c x hx hsum).trans he
  have hmass : ∀ t, (1/G.w t) * defGain G x t = atkMass G x t := by
    intro t
    rw [defGain, ← mul_assoc, one_div_mul_cancel (G.hw t).ne', one_mul]
  have hwgt : (∑ t, (1/G.w t) * defGain G x t) = 1 := by
    simp_rw [hmass]
    exact atkMass_sum_eq_one G hsum
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ c ⟨s, Finset.mem_univ _⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ c ⟨s, Finset.mem_univ _⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ (defGain G x) ⟨s, Finset.mem_univ _⟩
  obtain ⟨w,_,hwmin⟩ := Finset.exists_min_image Finset.univ (defGain G x) ⟨s, Finset.mem_univ _⟩
  have hu' : 1/4 ≤ c u := by
    have hs := Finset.sum_le_sum hu
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hs,hlo]
  have ht' : c t ≤ 13/16 := by
    have hs := Finset.sum_le_sum ht
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hs,hhi]
  have hgmax : 1 ≤ defGain G x v := by
    have hg := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi)
      (one_div_pos.mpr (G.hw i)).le)
    rw [hwgt, ← Finset.sum_mul, hq, one_mul] at hg
    exact hg
  have hgmin : defGain G x w ≤ 1 := by
    have hg := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hwmin i hi)
      (one_div_pos.mpr (G.hw i)).le)
    rw [hwgt, ← Finset.sum_mul, hq, one_mul] at hg
    exact hg
  have hdiam (a : Fin m) (ha : 1/2 ≤ defGain G x a) : c a - c t ≤ 1/32 := by
    have hsite := site_loss_bound hx hsum he a (c a - c t - δ) (fun θ =>
      (hgap θ a t).trans (sub_le_sub_right (atkUtil_le_best G s c θ t) _))
    have hprod := mul_le_mul_of_nonneg_left hsite (G.hw a).le
    rw [← mul_assoc, ← defGain] at hprod
    by_cases hneg : c a - c t - δ ≤ 0
    · linarith only [hneg, hδ, mul_nonneg hw.le he0]
    · linarith only [mul_le_mul_of_nonneg_right ha (le_of_not_ge hneg), hprod,
        mul_le_mul_of_nonneg_right (hw' a) he0, hδ]
  have hv' := hdiam v (by linarith only [hgmax])
  have hgain := transfer_eighth hc hc' hd u v (by linarith only [hu'])
    (by linarith only [hv', ht'])
  have hdiff := hdiam u (by linarith only [hgain, hgmax, he'])
  have hbox (i : Fin m) : 1/8 ≤ c i ∧ c i ≤ 7/8 := by
    constructor <;> linarith only [hu i (Finset.mem_univ _), ht i (Finset.mem_univ _), hu',ht',hdiff]
  have hspread := transfer_eighth hc hc' hd w v (hbox w).1 (hbox v).2
  refine ⟨hbox, ?_⟩
  calc
    _ ≤ ∑ i, (1/G.w i) * (8 * e) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hgi : |1 - defGain G x i| ≤ 8*e := by
        rw [abs_sub_le_iff]
        constructor <;> linarith only [hv i (Finset.mem_univ _), hwmin i (Finset.mem_univ _),
          hspread,hgmax,hgmin]
      have hqpos := (one_div_pos.mpr (G.hw i)).le
      have hfac : 1/G.w i - atkMass G x i = (1/G.w i) * (1 - defGain G x i) := by
        rw [mul_sub, mul_one, hmass i]
      rw [hfac, abs_mul, abs_of_nonneg hqpos]
      exact mul_le_mul_of_nonneg_left hgi hqpos
    _ = _ := by rw [← Finset.sum_mul, hq, one_mul]

theorem expGame_loss_gap {d : ℕ} {c : Fin (2*d+2) → ℝ}
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (θ : Fin (4*d+2)) (u v : Fin (2*d+2)) :
    c u - c v - 6 * expEps ℝ d * expD ℝ d ≤
    atkUtil (expGame ℝ d) c θ v - atkUtil (expGame ℝ d) c θ u := by
  have hε := expEps_pos ℝ d
  have hD := expD_pos ℝ d
  have hF : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have heq : expD ℝ d = 4 * ((2 ^ d : ℕ) : ℝ) := by unfold expD; push_cast; ring
  have hpow : ((2 ^ (d+4) : ℕ) : ℝ) = 16 * ((2 ^ d : ℕ) : ℝ) := by push_cast; ring
  have ha (t : Fin (2*d+2)) :
      10 - expEps ℝ d * ((2^(d+4) : ℕ) : ℝ) ≤ (expGame ℝ d).a θ t ∧
      (expGame ℝ d).a θ t ≤ 10 + expEps ℝ d * ((2^d : ℕ) : ℝ) := by
    have hn : (0 : ℝ) ≤ expEps ℝ d * ((2^d : ℕ) : ℝ) := by positivity
    dsimp [expGame]
    rw [hpow]
    split_ifs with h
    all_goals try constructor <;> linarith only [hn]
    have hcost : (dCost d ⟨θ.val,h⟩ : ℝ) ≤ ((2^d : ℕ) : ℝ) := by
      exact_mod_cast dEdge_cost_le d ⟨θ.val,h⟩
    have hcost' : 0 ≤ expEps ℝ d * (dCost d ⟨θ.val,h⟩ : ℝ) := by positivity
    constructor <;> linarith only [hn, hcost',mul_le_mul_of_nonneg_left hcost hε.le]
  have hb (t : Fin (2*d+2)) : 1 ≤ (expGame ℝ d).b θ t ∧
      (expGame ℝ d).b θ t ≤ 1 + expEps ℝ d * expD ℝ d := by
    dsimp [expGame]
    split_ifs <;> constructor <;> linarith only [mul_pos hε hD]
  have hu := mul_le_mul_of_nonneg_right (hb u).1 (hc u)
  have hv := mul_le_mul_of_nonneg_right (hb v).2 (hc v)
  have hv' := mul_le_of_le_one_right (mul_pos hε hD).le (hc' v)
  have hv'' := (ha v).1
  rw [hpow] at hv''
  unfold atkUtil
  linarith only [hu, hv, hv', hv'', (ha u).2, congrArg (fun y => expEps ℝ d * y) heq,
    mul_pos hε hF]

/-- Interior estimate for the literal game throughout the checkpoint mean range,
including the largest dyadic error used in the precision law. -/
theorem expGame_track_interior_full {d : ℕ} {c : Fin (2*d+2) → ℝ}
    {x : Fin (4*d+2) → Fin (2*d+2) → ℝ} {e : ℝ} (s : Fin (2*d+2))
    (hlo : ((2*d+2:ℕ) : ℝ)/4 ≤ ∑ v, c v)
    (hhi : (∑ v, c v) ≤ 13*((2*d+2:ℕ) : ℝ)/16)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret (expGame ℝ d) s c x ≤ e)
    (hd : DefenderErrorLE (expGame ℝ d) c x e)
    (het : e ≤ expEps ℝ d * ((2^d : ℕ) : ℝ)^2 / (256*(expTotalMass d:ℝ))) :
    (∀ v, 1/8 ≤ c v ∧ c v ≤ 7/8) ∧
    (∑ v, |1 / (expGame ℝ d).w v - atkMass (expGame ℝ d) x v|) ≤ 8 * e := by
  have hε := expEps_pos ℝ d
  have hW : 0 < (expTotalMass d : ℝ) := Nat.cast_pos.mpr (expTotalMass_pos d)
  have hw' (t : Fin (2*d+2)) : (expGame ℝ d).w t ≤ expTotalMass d := by
    dsimp [expGame]
    apply div_le_self hW.le
    exact_mod_cast (expRawQ_pos d t)
  have hm : (2 : ℝ) ≤ ((2*d+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*d+2)
  have hF : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos d
  have hW' : (1 : ℝ) ≤ expTotalMass d := by exact_mod_cast expTotalMass_pos d
  have heq : expD ℝ d = 4 * ((2 ^ d : ℕ) : ℝ) := by unfold expD; push_cast; ring
  have hbase : expEps ℝ d * ((2 ^ d : ℕ) : ℝ)^2 ≤ 1/1024 := by
    have hF' : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
    have hm' : (0 : ℝ) < ((2*d+2 : ℕ) : ℝ) := by positivity
    unfold expEps
    rw [heq]
    field_simp
    linarith only [hm, mul_le_mul_of_nonneg_left hF hm'.le]
  have hbase' := mul_le_mul_of_nonneg_left
    (le_self_pow₀ hF (by norm_num : (2:ℕ) ≠ 0)) hε.le
  have hne := (atkRegret_nonneg _ s c x hx hsum).trans he
  have htot := (le_div_iff₀ (by positivity)).mp het
  have hlim := mul_le_mul_of_nonneg_right hW' hne
  apply tracking_interior (expGame ℝ d) s hW hw' (expGame_inv_w_sum ℝ d)
    (expGame_loss_gap hc hc') hlo hhi hc hc' hx hsum he hd
  · linarith only [hbase,htot,hlim]
  · rw [heq]
    linarith only [hbase,htot,hbase']

theorem expGame_track_interior {d : ℕ} {c : Fin (2*d+2) → ℝ}
    {x : Fin (4*d+2) → Fin (2*d+2) → ℝ} {e : ℝ} (s : Fin (2*d+2))
    (hlo : ((2*d+2:ℕ) : ℝ)/4 ≤ ∑ v, c v)
    (hhi : (∑ v, c v) ≤ 13*((2*d+2:ℕ) : ℝ)/16)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1)
    (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret (expGame ℝ d) s c x ≤ e)
    (hd : DefenderErrorLE (expGame ℝ d) c x e)
    (het : e ≤ expEps ℝ d/(256*(expTotalMass d:ℝ))) :
    (∀ v, 1/8 ≤ c v ∧ c v ≤ 7/8) ∧
    (∑ v, |1 / (expGame ℝ d).w v - atkMass (expGame ℝ d) x v|) ≤ 8 * e := by
  refine expGame_track_interior_full s hlo hhi hc hc' hx hsum he hd (het.trans ?_)
  have hF : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos d
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (expEps_pos ℝ d).le (one_le_pow₀ hF)) (by positivity)

end TrackingRegret

end BayesianSecurityGames

namespace BayesianSecurityGames
noncomputable section
section Chords

variable {m k : ℕ}

def covChord (u : ℝ) (c b : Fin m → ℝ) (v : Fin m) : ℝ := (1-u)*c v + u*b v

def atkChord (u : ℝ) (x y : Fin k → Fin m → ℝ) (θ : Fin k) :=
  covChord u (x θ) (y θ)

lemma covChord_sum (u : ℝ) (c b : Fin m → ℝ) :
    ∑ v, covChord u c b v = (1-u) * ∑ v, c v + u * ∑ v, b v := by
  simp only [covChord, Finset.sum_add_distrib, Finset.mul_sum]

lemma atkValue_covChord (G : SecurityGame ℝ m k) (u : ℝ) (c b : Fin m → ℝ)
    (x : Fin k → Fin m → ℝ) :
    atkValue G (covChord u c b) x = (1-u) * atkValue G c x + u * atkValue G b x := by
  simp only [atkValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun v _ => ?_
  unfold atkUtil covChord
  ring

lemma atkValue_atkChord (G : SecurityGame ℝ m k) (u : ℝ) (c : Fin m → ℝ)
    (x y : Fin k → Fin m → ℝ) :
    atkValue G c (atkChord u x y) = (1-u) * atkValue G c x + u * atkValue G c y := by
  simp only [atkValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun v _ => ?_
  unfold atkChord covChord
  ring

/-- Interpolating two equilibria. This estimate holds for any slope matrix. -/
theorem atkRegret_chord (G : SecurityGame ℝ m k) (s : Fin m) (u : ℝ)
    (hu : 0 ≤ u) (hv : u ≤ 1) {r t : ℝ} {c b : Fin m → ℝ}
    {x y : Fin k → Fin m → ℝ} (h₀ : IsBayesNash G r c x) (h₁ : IsBayesNash G t b y) :
    atkRegret G s (covChord u c b) (atkChord u x y) ≤
      u*(1-u)*((atkValue G c x - atkValue G b x) - (atkValue G c y - atkValue G b y)) := by
  have h (θ : Fin k) : atkBest G s (covChord u c b) θ ≤
      (1-u)*atkBest G s c θ + u*atkBest G s b θ := by
    refine Finset.sup'_le _ _ fun v _ => ?_
    have l := mul_le_mul_of_nonneg_left (atkUtil_le_best G s c θ v) (sub_nonneg.mpr hv)
    have r' := mul_le_mul_of_nonneg_left (atkUtil_le_best G s b θ v) hu
    unfold atkUtil at *
    dsimp only [covChord]
    linarith
  have hs : (∑ θ, G.p θ * atkBest G s (covChord u c b) θ) ≤
      (1-u) * (∑ θ, G.p θ * atkBest G s c θ) + u * (∑ θ, G.p θ * atkBest G s b θ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ _ => ?_
    linarith [mul_le_mul_of_nonneg_left (h θ) (G.hp θ).le]
  have h₀' := sub_eq_zero.mp (atkRegret_bne G s h₀)
  have h₁' := sub_eq_zero.mp (atkRegret_bne G s h₁)
  rw [h₀', h₁'] at hs
  rw [atkRegret, atkValue_atkChord, atkValue_covChord, atkValue_covChord]
  linarith

theorem expGame_chord_feasible (d j l : ℕ) (hj : j ≤ 2^d) (hl : l ≤ 2^d)
    (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    let c := covChord u (expCov ℝ d j) (expCov ℝ d l)
    let x := atkChord u (expAtk ℝ d j) (expAtk ℝ d l)
    (∀ v, 0 ≤ c v ∧ c v ≤ 1) ∧
    (∑ v, c v) = (1-u)*(∑ v, expCov ℝ d j v) + u*(∑ v, expCov ℝ d l v) ∧
    (∀ θ v, 0 ≤ x θ v) ∧ (∀ θ, ∑ v, x θ v = 1) ∧
    (∀ v, defGain (expGame ℝ d) x v = 1) := by
  have a := expGame_exact_BNE ℝ d j hj
  have b := expGame_exact_BNE ℝ d l hl
  have hn := sub_nonneg.mpr hv
  refine ⟨fun v => ?_, covChord_sum _ _ _, fun θ v => ?_, fun θ => ?_, fun v => ?_⟩
  · dsimp only [covChord]
    constructor
    · exact add_nonneg (mul_nonneg hn (a.hc_nonneg v)) (mul_nonneg hu (b.hc_nonneg v))
    · linarith [mul_le_mul_of_nonneg_left (a.hc_le_one v) hn,
        mul_le_mul_of_nonneg_left (b.hc_le_one v) hu]
  · exact add_nonneg (mul_nonneg hn (a.hx_nonneg θ v)) (mul_nonneg hu (b.hx_nonneg θ v))
  · simp only [atkChord, covChord_sum, a.hx_sum, b.hx_sum]
    ring
  · suffices ∀ (G : SecurityGame ℝ (2*d+2) (4*d+2)) (x y),
      defGain G (atkChord u x y) v = (1-u)*defGain G x v + u*defGain G y v by
      rw [this, expGame_defGain_eq_one ℝ d j hj, expGame_defGain_eq_one ℝ d l hl]
      ring
    intro G x y
    simp only [defGain, atkMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    unfold atkChord covChord
    ring

set_option maxHeartbeats 800000 in
/-- On the actual checkpoint games the entire payoff cross term reduces to
the exceptional entry. No assumption on an optimizer or on its support. -/
lemma expGame_cross_exact (d j l : ℕ) (hj : j ≤ 2^d) (hl : l ≤ 2^d) :
    let G := expGame ℝ d
    let c := expCov ℝ d j
    let b := expCov ℝ d l
    let x := expAtk ℝ d j
    let y := expAtk ℝ d l
    (atkValue G c x - atkValue G b x) - (atkValue G c y - atkValue G b y)
      = 2 * (expEps ℝ d / (expTotalMass d : ℝ)) * ((l : ℝ) - j)^2 := by
  dsimp only
  let G := expGame ℝ d
  let τ : Fin (4*d+2) := ⟨4*d+1,by omega⟩
  let s : Fin (2*d+2) := ⟨2*d+1,by omega⟩
  have hb (θ v) : G.b θ v = if θ = τ ∧ v = s then 1 + expEps ℝ d * expD ℝ d else 1 := by
    simp only [G, expGame, Fin.ext_iff, τ, s]
  have hm (v) : atkMass G (expAtk ℝ d l) v = atkMass G (expAtk ℝ d j) v := by
    apply mul_left_cancel₀ (G.hw v).ne'
    exact (expGame_defGain_eq_one ℝ d l hl v).trans (expGame_defGain_eq_one ℝ d j hj v).symm
  have ht (n : ℕ) (hn : n ≤ 2^d) :
      G.p τ * expAtk ℝ d n τ s = (((2^d : ℕ) : ℝ) - n) / expTotalMass d := by
    have hp : (↑(2^d : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [G, expGame, τ, s, expAtk, expRawP, lt_self_iff_false, dite_false,
      Nat.succ_ne_self, if_false, if_true, Nat.cast_sub hn]
    field_simp
  have hc (n : ℕ) :
      expCov ℝ d n s * expD ℝ d = 2*n + ((2^d : ℕ) : ℝ) := by
    unfold expCov expTau
    rw [sub_mul, div_mul_cancel₀ _ (expD_pos ℝ d).ne', dPot_sink]
    push_cast
    ring
  rw [atkValue_slope_delta G τ s _ hb, atkValue_slope_delta G τ s _ hb]
  simp_rw [hm]
  rw [ht j hj, ht l hl]
  have hdiff : expD ℝ d * (expCov ℝ d l s - expCov ℝ d j s) = 2*((l:ℝ)-j) := by
    linarith [hc j, hc l]
  rw [add_sub_add_left_eq_sub, ← sub_mul, ← sub_mul]
  have hfact : ∀ a b c e : ℝ, a * (b*c) * e = a*b*(c*e) := by intros; ring
  rw [hfact, hdiff]
  ring

theorem expGame_chord_regret (d j l : ℕ) (hj : j ≤ 2^d) (hl : l ≤ 2^d)
    (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    atkRegret (expGame ℝ d) ⟨2*d+1,by omega⟩
      (covChord u (expCov ℝ d j) (expCov ℝ d l))
      (atkChord u (expAtk ℝ d j) (expAtk ℝ d l)) ≤
    2 * (expEps ℝ d / (expTotalMass d : ℝ)) * ((l : ℝ) - j)^2 * u*(1-u) := by
  let G := expGame ℝ d
  let τ : Fin (4*d+2) := ⟨4*d+1,by omega⟩
  let s : Fin (2*d+2) := ⟨2*d+1,by omega⟩
  refine (atkRegret_chord G s u hu hv
    ((expGame_exact_BNE ℝ d j hj).toIsBayesNash rfl)
    ((expGame_exact_BNE ℝ d l hl).toIsBayesNash rfl)).trans (le_of_eq ?_)
  have cross := expGame_cross_exact d j l hj hl
  dsimp only at cross
  unfold G
  rw [cross]
  ring

end Chords
end
end BayesianSecurityGames

namespace BayesianSecurityGames
noncomputable section
open scoped BigOperators

/-- At adjacent checkpoints every pure action of the base row incurs a
combined loss of at least ε, whichever target is chosen. -/
lemma expGame_base_gap (d j : ℕ) (hj : j < 2^d) (v : Fin (2*d+2)) :
    let G := expGame ℝ d
    let θ : Fin (4*d+2) := ⟨0,by omega⟩
    let c := expCov ℝ d j
    let b := expCov ℝ d (j+1)
    atkUtil G c θ v + atkUtil G b θ v + expEps ℝ d ≤
      atkBest G 0 c θ + atkBest G 0 b θ := by
  let G := expGame ℝ d
  let θ : Fin (4*d+2) := ⟨0,by omega⟩
  let s : Fin (2*d+2) := ⟨0,by omega⟩
  let t : Fin (2*d+2) := ⟨1,by omega⟩
  let V := fun n => atkUtil G (expCov ℝ d n) θ
  let A := fun n => atkBest G 0 (expCov ℝ d n) θ
  have he := expEps_pos ℝ d
  have heq (n) (i) : V n i = G.a θ i - expTau ℝ d n + expEps ℝ d * (dPot d n i : ℝ) := by
    unfold V atkUtil
    rw [show G.b θ i = 1 from expGame_single_perturbed_slope ℝ d θ i (by dsimp [θ]; omega)]
    unfold expCov
    ring
  have ha (i) : G.a θ i =
      if i.val = 0 then 10 else if i.val = 1 then 10-expEps ℝ d
      else 10-expEps ℝ d * ((2^(d+4) : ℕ) : ℝ) := by
    have z : (⟨0, by omega⟩ : Fin (4*d+1)) = 0 := rfl
    simp only [G, expGame, θ, Nat.zero_lt_succ, dite_true, z, dSrc_zero, dDst_zero,
      dCost_zero, Nat.cast_one, mul_one]
  have hd (n) (hn : n ≤ 2^d) :
      V n t - V n s = if n%2=0 then -expEps ℝ d else expEps ℝ d := by
    rw [heq, heq, ha, ha, dPot_base_diff d n hn]
    by_cases h : n%2=0 <;> simp [t,s,h]
    ring
  have hmax (n) (i) : V n i ≤ A n := atkUtil_le_best G 0 _ θ i
  have h1 := hd j hj.le
  have h2 := hd (j+1) hj
  change V j v + V (j+1) v + expEps ℝ d ≤ A j + A (j+1)
  have aux : V j s + V (j+1) s + expEps ℝ d ≤ A j + A (j+1) ∧
             V j t + V (j+1) t + expEps ℝ d ≤ A j + A (j+1) := by
    have a₁ := hmax j s
    have a₂ := hmax j t
    have a₃ := hmax (j+1) s
    have a₄ := hmax (j+1) t
    split_ifs at h1 h2 <;> first | omega | (constructor <;> linarith)
  by_cases h : v.val = 0
  · rw [show v = s from Fin.ext h]; exact aux.1
  by_cases h' : v.val = 1
  · rw [show v = t from Fin.ext h']; exact aux.2
  have hoff (n) (hn : n ≤ 2^d) : V n v ≤ V n s := by
    rw [heq, heq, ha, ha, if_neg h, if_neg h']
    have hp : (dPot d n v : ℝ) ≤ ((2^(d+4) : ℕ) : ℝ) := by
      exact_mod_cast (dPot_le d n hn v).trans (show 2*n ≤ 2^(d+4) by rw [pow_add]; omega)
    simp only [s, if_true]
    linarith [mul_le_mul_of_nonneg_left hp he.le, mul_nonneg he.le
      (Nat.cast_nonneg (α := ℝ) (dPot d n s))]
  exact (add_le_add_left (add_le_add (hoff j hj.le) (hoff (j+1) hj)) _).trans aux.1

set_option maxHeartbeats 600000 in
/-- At the switch the base row absorbs all the chord slack. -/
theorem expGame_switch_bne (d j : ℕ) (hj : j < 2^d) :
    IsBayesNash (expGame ℝ d) (∑ v, covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)) v)
      (covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)))
      (atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))) := by
  let G := expGame ℝ d
  let c := expCov ℝ d j
  let b := expCov ℝ d (j+1)
  let x := expAtk ℝ d j
  let y := expAtk ℝ d (j+1)
  let a := covChord (1/2) c b
  let z := atkChord (1/2) x y
  let θ₀ : Fin (4*d+2) := ⟨0,by omega⟩
  have hh (θ) : G.p θ * atkBest G 0 a θ ≤
      G.p θ * atkBest G 0 c θ / 2 + G.p θ * atkBest G 0 b θ / 2 -
      (if θ = θ₀ then expEps ℝ d / (expTotalMass d : ℝ) / 2 else 0) := by
    have gap : atkBest G 0 a θ ≤
        (atkBest G 0 c θ + atkBest G 0 b θ - (if θ = θ₀ then expEps ℝ d else 0))/2 := by
      refine Finset.sup'_le _ _ fun v _ => ?_
      have mix : atkUtil G a θ v = (atkUtil G c θ v + atkUtil G b θ v)/2 := by
        unfold atkUtil a covChord
        ring
      rw [mix]
      split_ifs with ht
      · subst θ
        have h : atkUtil G c θ₀ v + atkUtil G b θ₀ v + expEps ℝ d ≤
            atkBest G 0 c θ₀ + atkBest G 0 b θ₀ := expGame_base_gap d j hj v
        linarith
      · linarith [atkUtil_le_best G 0 c θ v, atkUtil_le_best G 0 b θ v]
    have hmul := mul_le_mul_of_nonneg_left gap (G.hp θ).le
    split_ifs at hmul ⊢ with ht
    · subst θ
      have hp : G.p θ₀ = 1 / (expTotalMass d : ℝ) := by
        have z' : (⟨0, by omega⟩ : Fin (4*d+1)) = 0 := rfl
        simp only [G, expGame, expRawP, θ₀, Nat.zero_lt_succ, dite_true, z', dCap_zero, Nat.cast_one]
      rw [hp] at hmul ⊢
      simp only [div_eq_mul_inv] at *
      linarith only [hmul]
    · linarith
  obtain ⟨hbox,_,hn,hs,hg⟩ := expGame_chord_feasible d j (j+1) hj.le hj (1/2) (by norm_num) (by norm_num)
  have he : atkRegret G 0 a z ≤ 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun θ _ => hh θ)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have h₀ : (∑ θ, G.p θ * atkBest G 0 c θ) = atkValue G c x :=
      sub_eq_zero.mp (atkRegret_bne G 0 ((expGame_exact_BNE ℝ d j hj.le).toIsBayesNash rfl))
    have h₁ : (∑ θ, G.p θ * atkBest G 0 b θ) = atkValue G b y :=
      sub_eq_zero.mp (atkRegret_bne G 0 ((expGame_exact_BNE ℝ d (j+1) hj).toIsBayesNash rfl))
    rw [h₀,h₁] at h
    have hcross := expGame_cross_exact d j (j+1) hj.le hj
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_pow,mul_one] at hcross
    change (∑ θ, G.p θ * atkBest G 0 a θ) - atkValue G (covChord (1/2) c b) (atkChord (1/2) x y) ≤ 0
    rw [atkValue_atkChord, atkValue_covChord, atkValue_covChord]
    unfold c b x y G at *
    linarith only [h,hcross]
  refine ⟨rfl,fun v => (hbox v).1,fun v => (hbox v).2,hn,hs,?_,fun i t _ _ => le_of_eq ((hg t).trans (hg i).symm)⟩
  intro θ v w hx
  change atkUtil G a θ w ≤ atkUtil G a θ v
  have hrow : atkRowLoss G 0 a z θ ≤ 0 := by
    rw [atkRegret_sum G 0 a z hs] at he
    exact le_trans (Finset.single_le_sum (f := atkRowLoss G 0 a z)
      (fun i _ => atkRowLoss_nonneg G 0 a z hn i) (Finset.mem_univ θ)) he
  have hentry : G.p θ * z θ v * (atkBest G 0 a θ - atkUtil G a θ v) ≤ 0 := by
    exact le_trans (Finset.single_le_sum (f := fun i => G.p θ * z θ i *
      (atkBest G 0 a θ - atkUtil G a θ i))
      (fun i _ => mul_nonneg (mul_nonneg (G.hp θ).le (hn θ i))
        (sub_nonneg.mpr (atkUtil_le_best G 0 a θ i))) (Finset.mem_univ v)) hrow
  exact (atkUtil_le_best G 0 a θ w).trans (sub_nonpos.mp
    (nonpos_of_mul_nonpos_right hentry (mul_pos (G.hp θ) hx)))

end
end BayesianSecurityGames

namespace BayesianSecurityGames

/-- Every noninitial vertex has an incident lower-index neighbour whose
edge flow changes between j and j+1. This also handles a reflection at capacity. -/
theorem dFlow_changed_parent (d j v : ℕ) (hj : j < 2^d)
    (hv : 0 < v) (hbound : v < 2*d+2) :
    ∃ e, max (dSrc d e) (dDst d e) = v ∧ dFlow d j e ≠ dFlow d (j+1) e := by
  induction d generalizing j with
  | zero =>
    have : v = 1 := by omega
    subst v
    exact ⟨0, by simp [dSrc,dDst,dEdge,dFlow]⟩
  | succ n ih =>
    rw [pow_succ] at hj
    by_cases h : v < 2*n+2
    · let fold := fun t : ℕ => if t ≤ 2^n then t else 2^(n+1) - t
      obtain ⟨e,hm,hf⟩ : ∃ e, max (dSrc n e) (dDst n e) = v ∧
          dFlow n (fold j) e ≠ dFlow n (fold (j+1)) e := by
        by_cases small : j < 2^n
        · simp only [fold, if_pos small.le, if_pos (show j+1 ≤ 2^n from small)]
          exact ih j small h
        · have heq : fold j = fold (j+1)+1 := by
            unfold fold
            rw [pow_succ]
            split_ifs <;> omega
          have hlt : fold (j+1) < 2^n := by
            unfold fold
            rw [pow_succ]
            split_ifs <;> omega
          obtain ⟨e,hm,hne⟩ := ih _ hlt h
          rw [heq]
          exact ⟨e,hm,hne.symm⟩
      let e' : Fin (4*(n+1)+1) := ⟨e.val,by omega⟩
      have he (r) : dFlow (n+1) r e' = dFlow n (fold r) e := by
        rw [dFlow, dif_pos (show e'.val < 4*n+1 from e.isLt)]
        dsimp only [fold]
        split <;> rfl
      refine ⟨e',?_,by rw [he,he]; exact hf⟩
      simpa only [dSrc,dDst,dEdge,e',dif_pos e.isLt] using hm
    rcases (show v = 2*n+2 ∨ v = 2*n+3 by omega) with rfl|rfl
    · by_cases hsmall : j < 2^n
      · refine ⟨⟨4*n+1,by omega⟩,?_⟩
        simp [dSrc,dDst,dEdge,dFlow,hsmall.le,show j+1 ≤ 2^n from hsmall]
      · refine ⟨⟨4*n+3,by omega⟩,?_⟩
        simp [dSrc,dDst,dEdge,dFlow,show ¬ 4*n+3 < 4*n+1 by omega]
        split_ifs <;> omega
    · by_cases hsmall : j < 2^n
      · refine ⟨⟨4*n+2,by omega⟩,?_⟩
        simp [dSrc,dDst,dEdge,dFlow,hsmall.le,show j+1 ≤ 2^n from hsmall,
          show ¬ 4*n+2 < 4*n+1 by omega]
      · refine ⟨⟨4*n+4,by omega⟩,?_⟩
        simp [dSrc,dDst,dEdge,dFlow,show ¬ 4*n+4 < 4*n+1 by omega]
        split_ifs <;> omega

end BayesianSecurityGames

namespace BayesianSecurityGames
open scoped BigOperators

private def SplitWalk {m k : ℕ} (ok : Fin k → Fin m → Prop)
    (tag : Fin k → ℕ) (b : ℕ) (u v : Fin m) : Prop :=
  ∃ (n : ℕ) (p : ℕ → Fin m) (a : ℕ → Fin k),
    p 0 = u ∧ p n = v ∧ Set.InjOn a ↑(Finset.range n) ∧
      ∀ i < n, tag (a i) ≤ b ∧ ok (a i) (p i) ∧ ok (a i) (p (i+1))

private lemma splitWalk_level {m k : ℕ} {ok : Fin k → Fin m → Prop} {tag : Fin k → ℕ}
    {b : ℕ} {u v : Fin m} (h : SplitWalk ok tag b u v) :
    SplitWalk ok tag (b+1) u v := by
  obtain ⟨n,p,a,hu,hv,hi,ha⟩ := h
  exact ⟨n,p,a,hu,hv,hi,fun i hlt => ⟨(ha i hlt).1.trans (Nat.le_succ b), (ha i hlt).2⟩⟩

private lemma splitWalk_extend {m k : ℕ} {ok : Fin k → Fin m → Prop} {tag : Fin k → ℕ}
    {b : ℕ} {u v w : Fin m} {e : Fin k} (he : tag e = b+1)
    (h₁ : ok e u) (h₂ : ok e v) (h : SplitWalk ok tag b v w) :
    SplitWalk ok tag (b+1) u w := by
  obtain ⟨n,p,a,hv,hw,hi,ha⟩ := h
  let q := fun i : ℕ => if i = 0 then u else p (i-1)
  let f := fun i : ℕ => if i = 0 then e else a (i-1)
  have hn (i) (hlt : i < n) : e ≠ a i := by
    intro eq
    have := (ha i hlt).1
    rw [← eq, he] at this
    omega
  refine ⟨n+1,q,f,by simp [q],by simp [q,hw],?_,?_⟩
  · intro i hi' j hj' eq
    simp only [Finset.mem_coe, Finset.mem_range] at hi' hj'
    cases i <;> cases j <;> simp [f] at eq ⊢
    · exact (hn _ (by omega) eq).elim
    · exact (hn _ (by omega) eq.symm).elim
    · exact hi (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq
  · intro i hlt
    cases i with
    | zero => simpa [f,q,he,hv,h₁] using h₂
    | succ i =>
      obtain ⟨h₃,h₄,h₅⟩ := ha i (by omega)
      simpa [q,f] using And.intro (h₃.trans (Nat.le_succ b)) (And.intro h₄ h₅)

private lemma splitWalk_flip {m k : ℕ} {ok : Fin k → Fin m → Prop} {tag : Fin k → ℕ}
    {b : ℕ} {u v : Fin m} (h : SplitWalk ok tag b u v) :
    SplitWalk ok tag b v u := by
  obtain ⟨n,p,a,hu,hv,hi,ha⟩ := h
  refine ⟨n,fun i => p (n-i),fun i => a (n-1-i),by simpa using hv,by simpa using hu,?_,?_⟩
  · intro i hi' j hj' eq
    simp only [Finset.mem_coe, Finset.mem_range] at hi' hj'
    have h' : n-1-i = n-1-j :=
      hi (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq
    omega
  · intro i hlt
    obtain ⟨hr,hs,ht⟩ := ha (n-1-i) (by omega)
    rw [show n-1-i+1 = n-i by omega] at ht
    dsimp only
    rw [show n-(i+1) = n-1-i by omega]
    exact ⟨hr,ht,hs⟩

private lemma paths_from_parents {m k : ℕ} [NeZero k] (ok : Fin k → Fin m → Prop)
    (tag : Fin k → ℕ) (parent : ∀ v : Fin m, 0 < v.val →
    ∃ (u : Fin m) (e : Fin k), u.val < v.val ∧ tag e = v.val ∧ ok e v ∧ ok e u)
    (b : ℕ) (u v : Fin m) (hu : u.val ≤ b) (hv : v.val ≤ b) : SplitWalk ok tag b u v := by
  induction b generalizing u v with
  | zero =>
    exact ⟨0,fun _ => u,fun _ => 0,rfl,Fin.ext (show u.val = v.val by omega),by simp,by simp⟩
  | succ b ih =>
    by_cases eq : u.val = v.val
    · exact ⟨0,fun _ => u,fun _ => 0,rfl,Fin.ext eq,by simp,by simp⟩
    by_cases h : u.val = b+1
    · obtain ⟨w,e,hw,he,ho,hw'⟩ := parent u (by omega)
      exact splitWalk_extend (he.trans h) ho hw' (ih w v (by omega) (by omega))
    by_cases h' : v.val = b+1
    · obtain ⟨w,e,hw,he,ho,hw'⟩ := parent v (by omega)
      exact splitWalk_flip (splitWalk_extend (he.trans h') ho hw' (ih w u (by omega) (by omega)))
    exact splitWalk_level (ih u v (by omega) (by omega))

end BayesianSecurityGames

namespace BayesianSecurityGames
noncomputable section

/-- Raw endpoint masses on an ordinary row of the midpoint attack. -/
lemma expGame_split_masses (d j : ℕ) (hj : j < 2^d)
    (e : Fin (4*d+1)) (h : dFlow d j e ≠ dFlow d (j+1) e)
    (v : Fin (2*d+2)) (hv : v.val = dSrc d e ∨ v.val = dDst d e) :
    let θ : Fin (4*d+2) := ⟨e.val,by omega⟩
    let x := atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))
    (expGame ℝ d).b θ v = 1 ∧
      1 ≤ 2*(expTotalMass d : ℝ)*((expGame ℝ d).p θ * x θ v) := by
  obtain ⟨_,_,hne,hcap⟩ := dEdge_bounds d e
  have ha := dFlow_le_cap d j hj.le e
  have hb := dFlow_le_cap d (j+1) hj e
  have hW : (expTotalMass d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (expTotalMass_pos d)).ne'
  have hC : (dCap d e : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcap).ne'
  refine ⟨expGame_single_perturbed_slope ℝ d _ v (by dsimp; omega),?_⟩
  have cancel (a b : ℕ) (hp : 1 ≤ a+b) :
      1 ≤ 2*(expTotalMass d : ℝ) * ((dCap d e / (expTotalMass d : ℝ)) *
        ((1 - 1/2)* (a / (dCap d e : ℝ)) + 1/2 * (b / (dCap d e : ℝ)))) := by
    have he : 2*(expTotalMass d : ℝ) * ((dCap d e / (expTotalMass d : ℝ)) *
        ((1 - 1/2)* (a / (dCap d e : ℝ)) + 1/2 * (b / (dCap d e : ℝ)))) =
          (a:ℝ)+b := by field_simp; ring
    rw [he]
    exact_mod_cast hp
  simp only [expGame, expRawP, atkChord, covChord, expAtk, dif_pos e.isLt]
  rcases hv with hv|hv
  · simp only [if_pos hv]
    exact cancel (dCap d e - dFlow d j e) (dCap d e - dFlow d (j+1) e) (by omega)
  · simp only [if_neg (show v.val ≠ dSrc d e by omega), if_pos hv]
    exact cancel (dFlow d j e) (dFlow d (j+1) e) (by omega)

/-- A split path with no repeated type between any two sites of the
literal game, for each of its 2^d half-integer switches. -/
theorem expGame_switch_split (d j : ℕ) (hj : j < 2^d) :
    SplitConnected (expGame ℝ d) (atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1)))
      (2*(expTotalMass d : ℝ)) := by
  let G := expGame ℝ d
  let x := atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))
  let ok := fun θ v => G.b θ v = 1 ∧ 1 ≤ 2*(expTotalMass d : ℝ) * (G.p θ * x θ v)
  let tag := fun θ : Fin (4*d+2) =>
    if h : θ.val < 4*d+1 then max (dSrc d ⟨θ.val,h⟩) (dDst d ⟨θ.val,h⟩) else 0
  have hp (v : Fin (2*d+2)) (hv : 0 < v.val) :
      ∃ (u : Fin (2*d+2)) (θ : Fin (4*d+2)), u.val < v.val ∧ tag θ = v.val ∧
         ok θ v ∧ ok θ u := by
    obtain ⟨e,hm,hne⟩ := dFlow_changed_parent d j v.val hj hv v.isLt
    obtain ⟨hs,ht,hst,_⟩ := dEdge_bounds d e
    let u : Fin (2*d+2) := ⟨min (dSrc d e) (dDst d e),by omega⟩
    refine ⟨u,⟨e.val,by omega⟩,by dsimp [u]; omega,?_,
      expGame_split_masses d j hj e hne v (by omega),
      expGame_split_masses d j hj e hne u (by dsimp [u]; omega)⟩
    simpa only [tag,dif_pos e.isLt] using hm
  intro u v
  obtain ⟨n,p,a,hu,hv,hi,hsteps⟩ :=
    paths_from_parents ok tag hp (2*d+2) u v u.isLt.le v.isLt.le
  exact ⟨n,p,a,hu,hv,hi,fun i hlt => (hsteps i hlt).2⟩

end
end BayesianSecurityGames

namespace BayesianSecurityGames

/-! ## Section 4.5: scalar coverage counts from the switch estimates -/

/-- The interval labels of a scalar affine tracker on a set of budgets.
Adjacent pieces may meet with a jump. Each budget has exactly one label,
including at breakpoints, and monotonicity orders the intervals. -/
structure OrderedAffinePieces (K : Set ℝ) (f : ℝ → ℝ) (P : ℕ) where
  label : ℝ → ℕ
  bound : ∀ r ∈ K, label r < P
  ordered : ∀ r ∈ K, ∀ s ∈ K, r ≤ s → label r ≤ label s
  affine : ∀ i : ℕ, ∃ a b : ℝ, ∀ r ∈ K, label r = i → f r = a * r + b

/-- Switch index `j+1/2` on the affine budget grid `r(t)=r₀+δt`. -/
noncomputable def switchBudget (r₀ δ : ℝ) (j : ℕ) : ℝ := r₀ + δ * ((j : ℝ) + 1/2)

/-- Stage-one triangular offset at switch `j+1/2`. -/
noncomputable def switchOffset (j : ℕ) : ℝ :=
  if j % 4 = 0 ∨ j % 4 = 3 then 1/2 else 3/2

/-- The periodic switch values are precisely the distance to the lattice 4ℤ. -/
theorem switchOffset_distance (j : ℕ) :
    IsLeast {y : ℝ | ∃ n : ℤ, y = |(j : ℝ) + 1/2 - 4 * n|} (switchOffset j) := by
  let k : ℤ := Int.ofNat (j / 4)
  have hk : (j : ℝ) = 4 * k + (j % 4 : ℕ) := by
    have hc := congrArg (fun i : ℕ => (i : ℝ)) (show j = 4 * (j / 4) + j % 4 from by omega)
    change (j : ℝ) = 4 * (((j / 4 : ℕ) : ℤ) : ℝ) + ((j % 4 : ℕ) : ℝ)
    rw [Int.cast_natCast]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hc
  have hv : switchOffset j = min ((↑(j % 4) : ℝ) + 1/2) (7/2 - (j % 4 : ℕ)) := by
    have cases4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases cases4 with h | h | h | h <;> norm_num [switchOffset, h]
  rw [hv]
  constructor
  · rcases le_total ((↑(j % 4) : ℝ) + 1/2) (7/2 - (j % 4 : ℕ)) with h | h
    · refine ⟨k, ?_⟩
      rw [min_eq_left h, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j % 4)])]
      linarith
    · refine ⟨k + 1, ?_⟩
      have h3 : ((j % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show j % 4 ≤ 3 from by omega)
      push_cast
      rw [min_eq_right h, abs_of_nonpos (by linarith)]
      linarith
  · rintro y ⟨n, rfl⟩
    rcases le_or_gt n k with h | h
    · have hr : (n : ℝ) ≤ k := by exact_mod_cast h
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have hr : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n from by omega)
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))

private theorem switchOffset_curvature (j : ℕ) :
    switchOffset j - 2 * switchOffset (j + 1) + switchOffset (j + 2) = 1 ∨
    switchOffset j - 2 * switchOffset (j + 1) + switchOffset (j + 2) = -1 := by
  unfold switchOffset
  split_ifs <;> first | omega | norm_num

private theorem switchBudget_mono {r₀ δ : ℝ} (hδ : 0 < δ) :
    Monotone (switchBudget r₀ δ) := by
  intro j k hjk
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr hjk) _) hδ.le) _

/-- Any three consecutive samples within ε/4 of the prescribed scalar
coverages have nonzero second difference. No continuity is assumed. -/
private theorem switchSamples_advance {K : Set ℝ} {c : ℝ → ℝ} {P F : ℕ}
    {r₀ δ m ε : ℝ} (hδ : 0 < δ) (p : OrderedAffinePieces K c P)
    (hmem : ∀ j < F, switchBudget r₀ δ j ∈ K)
    (hclose : ∀ j < F,
      |c (switchBudget r₀ δ j) - switchBudget r₀ δ j / m - ε * switchOffset j| < ε/4)
    (j : ℕ) (hj : j + 2 < F) :
    p.label (switchBudget r₀ δ j) < p.label (switchBudget r₀ δ (j+2)) := by
  let r := switchBudget r₀ δ
  have mem0 := hmem j (by omega)
  have mem1 := hmem (j+1) (by omega)
  have mem2 := hmem (j+2) hj
  have h01 : p.label (r j) ≤ p.label (r (j+1)) :=
    p.ordered _ mem0 _ mem1 (switchBudget_mono hδ (by omega))
  have h12 : p.label (r (j+1)) ≤ p.label (r (j+2)) :=
    p.ordered _ mem1 _ mem2 (switchBudget_mono hδ (by omega))
  change p.label (r j) < p.label (r (j+2))
  by_contra! heq
  obtain ⟨a,b,ha⟩ := p.affine (p.label (r j))
  have flat : c (r j) - r j / m - 2 * (c (r (j+1)) - r (j+1) / m) +
      (c (r (j+2)) - r (j+2) / m) = 0 := by
    rw [ha _ mem0 rfl, ha _ mem1 (h01.antisymm (h12.trans heq)).symm,
        ha _ mem2 (heq.antisymm (h01.trans h12))]
    unfold r switchBudget
    push_cast
    ring
  dsimp [r] at flat
  obtain ⟨lo0, hi0⟩ := abs_lt.mp (hclose j (by omega))
  obtain ⟨lo1, hi1⟩ := abs_lt.mp (hclose (j+1) (by omega))
  obtain ⟨lo2, hi2⟩ := abs_lt.mp (hclose (j+2) hj)
  rcases switchOffset_curvature j with h | h <;>
    linarith only [flat, lo0, hi0, lo1, hi1, lo2, hi2, congrArg (fun x : ℝ => ε*x) h]

private theorem switchSamples_count {N P : ℕ} (hN : 0 < N) (lab : ℕ → ℕ)
    (bounds : ∀ j < 2*N, lab j < P)
    (steps : ∀ j, j+2 < 2*N → lab j < lab (j+2)) :
    N + lab 1 ≤ P := by
  have grow : ∀ i < N, i + lab 1 ≤ lab (2*i+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h := steps (2*i+1) (by omega)
      have g := ih (by omega)
      rw [show 2 * i.succ + 1 = 2*i+1+2 from by omega]
      omega
  have hlo := grow (N-1) (by omega)
  have hhi := bounds (2*(N-1)+1) (by omega)
  omega

/-- Theorem 4.8, coverage lower bounds. For 2N switches, every ordered
affine representation of the single coverage coordinate requires at least N
pieces. If the budget interval reaches zero and the affine grid has
r(−1) > 0, the count rises to N + 1. The hypotheses on the samples are
the strict error estimates obtained at switches, in coverage units. -/
theorem switch_coverage_piece_bounds {K : Set ℝ} {c : ℝ → ℝ} {P N : ℕ}
    {r₀ δ m ε : ℝ} (hN : 0 < N) (hδ : 0 < δ) (p : OrderedAffinePieces K c P)
    (hmem : ∀ j < 2*N, switchBudget r₀ δ j ∈ K)
    (hclose : ∀ j < 2*N,
      |c (switchBudget r₀ δ j) - switchBudget r₀ δ j / m - ε * switchOffset j| < ε/4) :
    N ≤ P ∧ (0 ∈ K → c 0 = 0 → δ < r₀ → N + 1 ≤ P) := by
  have count : N + p.label (switchBudget r₀ δ 1) ≤ P :=
    switchSamples_count hN (fun j => p.label (switchBudget r₀ δ j))
      (fun j hj => p.bound _ (hmem j hj)) (switchSamples_advance hδ p hmem hclose)
  refine ⟨by omega, ?_⟩
  intro hzero hc0 hr
  suffices hpos : 0 < p.label (switchBudget r₀ δ 1) by omega
  by_contra! hfirst
  have mem0 := hmem 0 (by omega)
  have mem1 := hmem 1 (by omega)
  have z : 0 ≤ switchBudget r₀ δ 0 := by
    unfold switchBudget
    norm_num
    linarith
  have h01 := p.ordered _ mem0 _ mem1 (switchBudget_mono hδ (by decide))
  have hz0 := p.ordered _ hzero _ mem0 z
  obtain ⟨a,b,ha⟩ := p.affine 0
  have hb := ha _ hzero (by omega)
  rw [hc0] at hb
  have hb0 : b = 0 := by linarith
  have u := abs_lt.mp (hclose 0 (by omega))
  have v := abs_lt.mp (hclose 1 (by omega))
  rw [ha _ mem0 (by omega), hb0] at u
  rw [ha _ mem1 (by omega), hb0] at v
  let A := a - 1/m
  have huv : A * (r₀ + δ/2) < 3*ε/4 ∧ 5*ε/4 < A * (r₀ + 3*δ/2) := by
    norm_num [switchBudget, switchOffset, div_eq_mul_inv] at u v
    unfold A
    simp only [div_eq_mul_inv]
    constructor <;> linarith
  have hε : 0 < ε := by linarith [u.1, u.2]
  have hslope : ε/2 < A * δ := by linarith [huv.1, huv.2]
  have hA : 0 < A := pos_of_mul_pos_left (by linarith : 0 < A * δ) hδ.le
  linarith [mul_lt_mul_of_pos_left hr hA, huv.1]

private theorem dPot_sum_grid (d j : ℕ) (hj : j ≤ 2^d) :
    (∑ v, dPot d j v) = (2*d+2) * j := by
  induction d generalizing j with
  | zero =>
    change (∑ v : Fin 2, dPot 0 j v) = 2 * j
    simp [Fin.sum_univ_two, dPot]
  | succ d ih =>
    let g : Fin ((2*d+2)+2) → ℕ := dPot (d+1) j
    change (∑ v, g v) = _
    have hs : (∑ v, g v) = (∑ v : Fin (2*d+2), g ⟨v.val, by omega⟩) + 0 + 2*j := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hsrc : g (Fin.last (2*d+2)).castSucc = 0 := dPot_source (d+1) j
      have hsnk : g (Fin.last (2*d+2+1)) = 2*j := dPot_sink (d+1) j
      rw [hsrc, hsnk]
      rfl
    rw [hs]
    by_cases hl : j ≤ 2^d
    · have he (v : Fin (2*d+2)) : g ⟨v.val, by omega⟩ = dPot d j v := by
        unfold g
        rw [dPot, dif_pos v.isLt, if_pos hl]
      simp_rw [he]
      rw [ih _ hl]
      ring
    · have he (v : Fin (2*d+2)) : g ⟨v.val, by omega⟩ =
          (2*j-2^(d+1)) + dPot d (2^(d+1)-j) v := by
        unfold g
        rw [dPot, dif_pos v.isLt, if_neg hl]
      have hp : 2^(d+1) = 2^d * 2 := pow_succ 2 d
      have hj' : 2^(d+1)-j ≤ 2^d := by omega
      have hfold : 2*j-2^(d+1)+(2^(d+1)-j) = j := by omega
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, ih _ hj', ← mul_add, hfold]
      ring

/-- Adjacent checkpoint spacing in the literal one-exception game. -/
noncomputable def expGridStep (d : ℕ) : ℝ :=
  ((2*d+2 : ℕ) : ℝ) * (2 / expD ℝ d + expEps ℝ d)

noncomputable def expGridBudget (d : ℕ) (t : ℝ) : ℝ :=
  ((2*d+2 : ℕ) : ℝ) / 4 + expGridStep d * t

noncomputable def expGridSwitch (d j : ℕ) : ℝ :=
  expGridBudget d ((j : ℝ) + 1/2)

noncomputable def expGridInterval (d : ℕ) : Set ℝ :=
  Set.Icc (expGridBudget d 0) (expGridBudget d (2^d))

/-- Lemma 4.5, exact budget formula at all integer indices, obtained by
summing the recursive potentials of the actual game. -/
theorem expGame_budget_grid (d j : ℕ) (hj : j ≤ 2^d) :
    (∑ v, expCov ℝ d j v) = expGridBudget d j := by
  unfold expCov
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, dPot_sum_grid d j hj, Nat.cast_mul]
  have he : expD ℝ d = 4 * (2 : ℝ)^d := by unfold expD; push_cast; ring
  unfold expGridBudget expGridStep expTau
  rw [he]
  push_cast
  field_simp
  ring

theorem expGridStep_pos (d : ℕ) : 0 < expGridStep d := by
  have hp := expEps_pos ℝ d
  have hd := expD_pos ℝ d
  unfold expGridStep
  positivity

theorem expGridBudget_strict (d : ℕ) : StrictMono (expGridBudget d) := by
  intro u v huv
  exact add_lt_add_right (mul_lt_mul_of_pos_left huv (expGridStep_pos d)) _

/-- The checkpoint interval is contained in the full sweep. -/
theorem expGridInterval_subset (d : ℕ) (hd : 2 ≤ d) :
    expGridInterval d ⊆ Set.Icc 0 ((2*d+1 : ℕ) : ℝ) := by
  have hl := (expGame_budget_lt_m_sub_one ℝ d hd 0 (Nat.zero_le _)).1
  have hu := (expGame_budget_lt_m_sub_one ℝ d hd (2^d) le_rfl).2
  rw [expGame_budget_grid _ _ (Nat.zero_le _), Nat.cast_zero] at hl
  rw [expGame_budget_grid _ _ le_rfl, Nat.cast_pow, Nat.cast_ofNat] at hu
  intro r hr
  exact ⟨hl.le.trans hr.1, hr.2.trans hu.le⟩

/-- Theorem 4.8, specialized to the literal grid with F = 2^d.
Taking K = I gives the first bound, and K = J with zero initial
coverage gives the second. The error hypotheses are only at switches. -/
theorem expGame_switch_coverage_bounds (d : ℕ) (hd : 2 ≤ d)
    {K : Set ℝ} {c : ℝ → ℝ} {P : ℕ} (p : OrderedAffinePieces K c P)
    (hcovers : expGridInterval d ⊆ K)
    (hclose : ∀ j < 2^d,
      |c (expGridSwitch d j) -
        (expGridSwitch d j / ((2*d+2 : ℕ) : ℝ) + expEps ℝ d * switchOffset j)| <
       expEps ℝ d / 4) :
    2^(d-1) ≤ P ∧ (0 ∈ K → c 0 = 0 → 2^(d-1) + 1 ≤ P) := by
  have hF : 2 * 2^(d-1) = (2 : ℕ)^d := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  have hm (j : ℕ) (hj : j < 2 * 2^(d-1)) : expGridSwitch d j ∈ K := by
    rw [hF] at hj
    have hr : (j : ℝ)+1 ≤ 2^d := by exact_mod_cast (show j + 1 ≤ 2^d from hj)
    exact hcovers ⟨(expGridBudget_strict d).monotone (by positivity),
      (expGridBudget_strict d).monotone (by linarith)⟩
  have hsmall : expGridStep d < ((2*d+2 : ℕ) : ℝ)/4 := by
    have hF4 : (4 : ℝ) ≤ 2^d := by
      exact_mod_cast (show 2^2 ≤ (2 : ℕ)^d from Nat.pow_le_pow_right (by decide) hd)
    have hu := (expGame_budget_lt_m_sub_one ℝ d hd (2^d) le_rfl).2
    rw [expGame_budget_grid _ _ le_rfl, Nat.cast_pow, Nat.cast_ofNat] at hu
    unfold expGridBudget at hu
    push_cast at hu ⊢
    linarith [mul_le_mul_of_nonneg_left hF4 (expGridStep_pos d).le, Nat.cast_nonneg (α := ℝ) d]
  have hh := switch_coverage_piece_bounds (N := 2^(d-1)) (m := ((2*d+2 : ℕ) : ℝ))
    (ε := expEps ℝ d) (by positivity) (expGridStep_pos d) p hm
    (fun j hj => by rw [← sub_add_eq_sub_sub]; exact hclose j (hF ▸ hj))
  exact ⟨hh.1, fun hz hc => hh.2 hz hc hsmall⟩

private def firstFold (j : ℕ) : ℕ := min (j%4) (4 - j%4)

private theorem dPot_at_stage_one (d j : ℕ) (hd : 1 ≤ d) (hj : j ≤ 2^d) :
    dPot d j ⟨2, by omega⟩ + firstFold j = j := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      rw [show dPot 1 j ⟨2, by omega⟩ = 0 from dPot_source 1 j]
      unfold firstFold
      norm_num at hj
      omega
    | succ k =>
      have h₀ : 2 < 2*(k+1)+2 := by omega
      have h₁ : 2^(k+1+1) = 4 * 2^k := by ring
      have h₂ : 2^(k+1+1) = 2 * 2^(k+1) := by ring
      rw [dPot, dif_pos h₀]
      split_ifs with h
      · exact ih j (by omega) h
      · have hf := ih (2^(k+1+1)-j) (by omega) (by omega)
        have hmod : firstFold (2^(k+1+1)-j) = firstFold j := by
          have hsum : (2^(k+1+1)-j)%4 = (4-j%4)%4 := by omega
          unfold firstFold
          rw [hsum]
          have hc : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
          rcases hc with hh | hh | hh | hh <;> rw [hh] <;> decide
        rw [hmod] at hf
        rw [add_assoc]
        exact (congrArg ((2*j-2^(k+1+1)) + ·) hf).trans (by omega)

private theorem firstFold_interp (j : ℕ) :
    ((firstFold j : ℝ) + firstFold (j + 1)) / 2 = switchOffset j := by
  have h : firstFold j + firstFold (j+1) = if j%4 = 0 ∨ j%4 = 3 then 1 else 3 := by
    unfold firstFold
    split_ifs <;> omega
  rw [← Nat.cast_add, h]
  unfold switchOffset
  split_ifs <;> norm_num

private theorem expGame_stage_one (d j : ℕ) (hd : 2 ≤ d) (hj : j ≤ 2^d) :
    expCov ℝ d j ⟨2, by omega⟩ =
    expGridBudget d j / ((2*d+2 : ℕ) : ℝ) + expEps ℝ d * firstFold j := by
  have hsum := expGame_budget_grid d j hj
  unfold expCov at *
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, dPot_sum_grid d j hj, Nat.cast_mul] at hsum
  have hv : (dPot d j ⟨2, by omega⟩ : ℝ) + firstFold j = (j : ℝ) := by
    exact_mod_cast dPot_at_stage_one d j (by omega) hj
  have hm : ((2*d+2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← sub_eq_iff_eq_add, eq_div_iff hm]
  linarith only [hsum, congrArg (fun t : ℝ => t * expEps ℝ d * ((2*d+2 : ℕ) : ℝ)) hv]

theorem expGame_switch_budget (d j : ℕ) (hj : j < 2^d) :
    (∑ v, covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)) v) = expGridSwitch d j := by
  rw [covChord_sum, expGame_budget_grid d j hj.le, expGame_budget_grid d (j+1) hj]
  unfold expGridSwitch expGridBudget
  push_cast
  ring

/-- S₁ at each half-index is the mean coverage plus ε times the triangular offset. -/
theorem expGame_switch_site (d j : ℕ) (hd : 2 ≤ d) (hj : j < 2^d) :
    covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)) ⟨2, by omega⟩ =
    expGridSwitch d j / ((2*d+2 : ℕ) : ℝ) + expEps ℝ d * switchOffset j := by
  unfold covChord
  rw [expGame_stage_one _ _ hd hj.le, expGame_stage_one d (j+1) hd hj, ← firstFold_interp]
  unfold expGridSwitch expGridBudget
  push_cast
  ring

private theorem expGame_switch_range (d j : ℕ) (hj : j < 2^d) :
    ((2*d+2 : ℕ) : ℝ) / 4 ≤ expGridSwitch d j ∧
    expGridSwitch d j ≤ 13 * ((2*d+2 : ℕ) : ℝ) / 16 := by
  have h (v : Fin (2*d+2)) :
      1/4 ≤ covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)) v ∧
      covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)) v ≤ 13/16 := by
    unfold covChord
    constructor <;> linarith [expCov_box ℝ d j hj.le v, expCov_box ℝ d (j+1) hj v]
  rw [← expGame_switch_budget d j hj]
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (h v).1)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (h v).2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  constructor <;> linarith

theorem expGame_switch_slope (d : ℕ) (θ : Fin (4*d+2)) (v : Fin (2*d+2)) :
    (expGame ℝ d).b θ v =
      if θ = Fin.last (4*d+1) ∧ v = Fin.last (2*d+1)
      then 1 + expEps ℝ d * expD ℝ d else 1 := by
  simp only [expGame, Fin.ext_iff, Fin.val_last]

private theorem expGame_switch_feedback (d : ℕ) :
    (2 * (expTotalMass d : ℝ)) * ((expGame ℝ d).p (Fin.last (4*d+1)) *
      (expEps ℝ d * expD ℝ d)) < 1/2 := by
  have hp : (expGame ℝ d).p (Fin.last (4*d+1)) = (2:ℝ)^d / (expTotalMass d:ℝ) := by
    simp [expGame, expRawP]
  have hm : 2 ≤ ((2*d+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 2*d+2 from by omega)
  have hD : 1 ≤ expD ℝ d := by
    unfold expD
    exact_mod_cast Nat.two_pow_pos (d+2)
  have hW : (0 : ℝ) < expTotalMass d := Nat.cast_pos.mpr (expTotalMass_pos d)
  have he : 0 < expD ℝ d := expD_pos ℝ d
  rw [hp]
  unfold expEps
  rw [Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm he.le]

private theorem expGame_switch_close_aux (d j : ℕ) (hd : 2 ≤ d) (hj : j < 2^d)
    (hpath : SplitConnected (expGame ℝ d)
      (atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))) (2*(expTotalMass d : ℝ)))
    {e : ℝ} (het : e ≤ expEps ℝ d / (256 * (expTotalMass d : ℝ)))
    {c : Fin (2*d+2) → ℝ} {x : Fin (4*d+2) → Fin (2*d+2) → ℝ}
    (hr : ∑ v, c v = expGridSwitch d j)
    (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, c v ≤ 1) (hx : ∀ θ v, 0 ≤ x θ v)
    (hsum : ∀ θ, ∑ v, x θ v = 1)
    (he : atkRegret (expGame ℝ d) (Fin.last (2*d+1)) c x ≤ e)
    (hload : (∑ v, |1 / (expGame ℝ d).w v - atkMass (expGame ℝ d) x v|) ≤ 8*e) :
    |c ⟨2, by omega⟩ - (expGridSwitch d j / ((2*d+2 : ℕ) : ℝ)
        + expEps ℝ d * switchOffset j)| < expEps ℝ d / 4 := by
  let G := expGame ℝ d
  let x₀ := atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))
  let c₀ := covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1))
  have hq (v : Fin (2*d+2)) : atkMass G x₀ v = 1 / G.w v := by
    have hv : defGain G x₀ v = 1 :=
      (expGame_chord_feasible d j (j+1) hj.le hj (1/2) (by norm_num) (by norm_num)).2.2.2.2 v
    exact (eq_div_iff (G.hw v).ne').mpr ((mul_comm _ _).trans hv)
  have href := expGame_switch_bne d j hj
  rw [expGame_switch_budget d j hj] at href
  have hW : 0 < (expTotalMass d : ℝ) := Nat.cast_pos.mpr (expTotalMass_pos d)
  have H : SwitchComparison G (Fin.last (4*d+1)) (Fin.last (2*d+1))
      (expEps ℝ d * expD ℝ d) (2*(expTotalMass d : ℝ))
      (expGridSwitch d j) (expGridSwitch d j) e c c₀ x x₀ := by
    refine ⟨(mul_pos (expEps_pos ℝ d) (expD_pos ℝ d)).le, by positivity,
      expGame_switch_slope d, href, hpath, hr, hc, hc', hx, hsum, he, ?_⟩
    simp_rw [hq]
    exact hload
  rw [← expGame_switch_site d j hd hj]
  apply switch_close H (expGame_switch_feedback d) (expEps_pos ℝ d)
  rw [show (128 : ℝ) * (2 * (expTotalMass d : ℝ)) = 256 * (expTotalMass d : ℝ) by ring]
  exact het

/-- Theorem 4.8, scalar lower bounds under uniform regret in the literal game.
Arbitrary completion witnesses may be used at each budget.
The full sweep gains one piece because feasibility forces f(0) = 0. -/
theorem expGame_scalar_regret_bounds (d : ℕ) (hd : 2 ≤ d)
    {K : Set ℝ} {f : ℝ → ℝ} {P : ℕ} (p : OrderedAffinePieces K f P)
    (hcovers : expGridInterval d ⊆ K)
    {e : ℝ} (het : e ≤ expEps ℝ d / (256 * (expTotalMass d : ℝ)))
    (completion : ∀ r ∈ K, ∃ (c : Fin (2*d+2) → ℝ) (x : Fin (4*d+2) → Fin (2*d+2) → ℝ),
      f r = c ⟨2, by omega⟩ ∧ (∑ v, c v) = r ∧ (∀ v, 0 ≤ c v) ∧ (∀ v, c v ≤ 1) ∧
      (∀ θ v, 0 ≤ x θ v) ∧ (∀ θ, ∑ v, x θ v = 1) ∧
      atkRegret (expGame ℝ d) (Fin.last (2*d+1)) c x ≤ e ∧
      DefenderErrorLE (expGame ℝ d) c x e) :
    2^(d-1) ≤ P ∧ (0 ∈ K → 2^(d-1) + 1 ≤ P) := by
  have hclose (j : ℕ) (hj : j < 2^d) :
      |f (expGridSwitch d j) -
        (expGridSwitch d j / ((2*d+2 : ℕ) : ℝ) + expEps ℝ d * switchOffset j)| <
       expEps ℝ d / 4 := by
    have hrj : (j : ℝ) + 1 ≤ 2^d := by exact_mod_cast (show j + 1 ≤ 2^d from hj)
    have hm : expGridSwitch d j ∈ K :=
      hcovers ⟨(expGridBudget_strict d).monotone (by positivity),
        (expGridBudget_strict d).monotone (by linarith)⟩
    obtain ⟨c,x,hf,hr,hc,hc',hx,hsum,he,hdef⟩ := completion _ hm
    have hrange := expGame_switch_range d j hj
    rw [← hr] at hrange
    have hload := (expGame_track_interior (Fin.last (2*d+1))
      hrange.1 hrange.2 hc hc' hx hsum he hdef het).2
    rw [hf]
    exact expGame_switch_close_aux d j hd hj (expGame_switch_split d j hj) het hr hc hc' hx hsum he hload
  have h := expGame_switch_coverage_bounds d hd p hcovers hclose
  refine ⟨h.1, fun hz => h.2 hz ?_⟩
  obtain ⟨c,x,hf,hr,hc,_⟩ := completion 0 hz
  rw [hf]
  exact le_antisymm ((Finset.single_le_sum (f := c) (fun v _ => hc v)
    (Finset.mem_univ _)).trans hr.le) (hc _)

end BayesianSecurityGames

namespace BayesianSecurityGames

/-! ## Piece counting and integrated window costs for mean regret

A sample is chosen in each window, arbitrarily in a bad one. Labels give
the index of the affine interval containing the sample and may skip pieces.
No continuity or matching condition is imposed at a change of label. -/

section TrackingMean

/-- Within a piece, count the side of zero in the direction of the slope. -/
private noncomputable def orientedSide (a y : ℝ) : ℕ :=
  if 0 ≤ a then (if 0 < y then 1 else 0) else (if y < 0 then 1 else 0)

private theorem orientedSide_le (a y : ℝ) : orientedSide a y ≤ 1 := by
  unfold orientedSide
  split_ifs <;> decide

private theorem orientedSide_step {a b t u : ℝ} (ht : t < u) :
    orientedSide a (a*t+b) ≤ orientedSide a (a*u+b) ∧
    ((a*t+b < 0 ∧ 0 < a*u+b) ∨ (0 < a*t+b ∧ a*u+b < 0) →
      orientedSide a (a*t+b) < orientedSide a (a*u+b)) := by
  by_cases ha : 0 ≤ a
  · have h := mul_le_mul_of_nonneg_left ht.le ha
    simp only [orientedSide, if_pos ha]
    constructor
    · split_ifs <;> first | decide | linarith
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · rw [if_neg (not_lt.mpr h₁.le), if_pos h₂]
        decide
      · linarith
  · have h := mul_le_mul_of_nonpos_left ht.le (le_of_not_ge ha)
    simp only [orientedSide, if_neg ha]
    constructor
    · split_ifs <;> first | decide | linarith
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · linarith
      · rw [if_neg (not_lt.mpr h₁.le), if_pos h₂]
        decide

/-- Counting step for sampled affine pieces. Good samples in adjacent
windows have opposite signs. Each bad window can erase at most two forced
changes, and the oriented sign can advance only once per piece. -/
theorem tracking_count_samples (N P : ℕ) (t y : ℕ → ℝ)
    (piece : ℕ → ℕ) (a b : ℕ → ℝ) (bad : ℕ → Bool)
    (ht : ∀ i, i+1 < N → t i < t (i+1))
    (hp : ∀ i, i < N → piece i < P)
    (hmono : ∀ i, i+1 < N → piece i ≤ piece (i+1))
    (haff : ∀ i, i < N → y i = a (piece i) * t i + b (piece i))
    (hflip : ∀ i, i+1 < N → bad i = false → bad (i+1) = false →
      (y i < 0 ∧ 0 < y (i+1)) ∨ (0 < y i ∧ y (i+1) < 0))
    (hbad : 4 * (∑ i ∈ Finset.range N, if bad i then 1 else 0) ≤ N) :
    N ≤ 4 * P := by
  let loss := fun i => if bad i then (1 : ℕ) else 0
  let code := fun i => 2 * piece i + orientedSide (a (piece i)) (y i)
  have hstep (i : ℕ) (hi : i+1 < N) :
      code i + 1 ≤ code (i+1) + loss i + loss (i+1) := by
    rcases (hmono i hi).eq_or_lt with heq | hlt
    · have hside := orientedSide_step (a := a (piece i)) (b := b (piece i)) (ht i hi)
      have heq' := haff (i+1) hi
      rw [← heq] at heq'
      rw [← haff i (by omega), ← heq'] at hside
      unfold code loss
      rw [← heq]
      by_cases hl : bad i = false
      · by_cases hr : bad (i+1) = false
        · have := hside.2 (hflip i hi hl hr)
          omega
        · have hb : bad (i+1) = true := Bool.eq_true_of_not_eq_false hr
          rw [if_pos hb]
          omega
      · have hb : bad i = true := Bool.eq_true_of_not_eq_false hl
        rw [if_pos hb]
        omega
    · have := orientedSide_le (a (piece i)) (y i)
      unfold code
      omega
  have hprefix (j : ℕ) (hj : j < N) :
      j ≤ code j + 2 * (∑ i ∈ Finset.range j, loss i) + loss j := by
    induction j with
    | zero => omega
    | succ j ih =>
        rw [Finset.sum_range_succ]
        have := hstep j hj
        specialize ih (by omega)
        omega
  cases N with
  | zero => omega
  | succ n =>
      have hh := hprefix n (by omega)
      have hlast := hp n (by omega)
      have hside := orientedSide_le (a (piece n)) (y n)
      change 4 * (∑ i ∈ Finset.range (n+1), loss i) ≤ n+1 at hbad
      rw [Finset.sum_range_succ] at hbad
      unfold code at hh
      omega

/-- Finite accounting of integrated regret over disjoint windows of length
h/4. The inputs C i bound the cost in each window, with total bounded by
η times the sweep length 4hN. A window with no low-error point costs
at least σ h³/1024. The real integration step is a separate argument. -/
theorem tracking_bad_windows (N : ℕ) (bad : ℕ → Bool) (C : ℕ → ℝ)
    {h σ η : ℝ} (hh : 0 < h) (hs : 0 < σ) (hscale : 16384 * η ≤ σ * h^2)
    (hcost : ∀ i, i < N → (if bad i then σ * h^3 / 1024 else 0) ≤ C i)
    (htotal : (∑ i ∈ Finset.range N, C i) ≤ η * (4*h*N)) :
    4 * (∑ i ∈ Finset.range N, if bad i then 1 else 0) ≤ N := by
  let b := ∑ i ∈ Finset.range N, if bad i then (1 : ℕ) else 0
  have hb : (b : ℝ) * (σ * h^3 / 1024) ≤ η * (4*h*N) := by
    apply le_trans _ htotal
    unfold b
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
      using hcost i (Finset.mem_range.mp hi)
  have hmul := mul_le_mul_of_nonneg_right hscale
    (by positivity : 0 ≤ h * (N : ℝ))
  have hv : (4 : ℝ) * b ≤ N := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < σ * h^3)).mp
    linarith only [hb,hmul]
  change 4*b ≤ N
  exact_mod_cast hv

/-- Combining the scaled budget with forced signs on the good windows
gives the lower bound P ≥ N/4 for a tracker with jumps. -/
theorem tracking_mean_count (N P : ℕ) (t y : ℕ → ℝ)
    (piece : ℕ → ℕ) (a b : ℕ → ℝ) (bad : ℕ → Bool) (C : ℕ → ℝ)
    (ht : ∀ i, i+1 < N → t i < t (i+1))
    (hp : ∀ i, i < N → piece i < P)
    (hmono : ∀ i, i+1 < N → piece i ≤ piece (i+1))
    (haff : ∀ i, i < N → y i = a (piece i) * t i + b (piece i))
    (hsign : ∀ i, i < N → bad i = false →
      if i%2 = 0 then y i < 0 else 0 < y i)
    {h σ η : ℝ} (hh : 0 < h) (hs : 0 < σ) (hscale : 16384 * η ≤ σ * h^2)
    (hcost : ∀ i, i < N → (if bad i then σ * h^3 / 1024 else 0) ≤ C i)
    (htotal : (∑ i ∈ Finset.range N, C i) ≤ η * (4*h*N)) :
    N ≤ 4 * P := by
  refine tracking_count_samples N P t y piece a b bad ht hp hmono haff ?_
    (tracking_bad_windows N bad C hh hs hscale hcost htotal)
  intro i hi hl hr
  have h₁ := hsign i (by omega) hl
  have h₂ := hsign (i+1) hi hr
  split_ifs at h₁ h₂ <;> first | omega | exact Or.inl ⟨h₁,h₂⟩ | exact Or.inr ⟨h₁,h₂⟩

end TrackingMean

end BayesianSecurityGames

namespace BayesianSecurityGames

/-! ## Section 4.5: forced bypass probabilities and attack pieces -/

private theorem expGame_eq_load {d : ℕ} {r : ℝ} (hr : r ∈ expGridInterval d)
    {c : Fin (2*d+2) → ℝ} {x : Fin (4*d+2) → Fin (2*d+2) → ℝ}
    (h : IsBayesNash (expGame ℝ d) r c x) (v : Fin (2*d+2)) :
    atkMass (expGame ℝ d) x v = 1 / (expGame ℝ d).w v := by
  let s := Fin.last (2*d+1)
  have hbox (j : ℕ) (hj : j ≤ 2^d) :
      ((2*d+2:ℕ):ℝ)/4 ≤ expGridBudget d j ∧
      expGridBudget d j ≤ 13*((2*d+2:ℕ):ℝ)/16 := by
    rw [← expGame_budget_grid d j hj]
    have lo := Finset.sum_le_sum (s := Finset.univ) (fun w _ => (expCov_box ℝ d j hj w).1)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun w _ => (expCov_box ℝ d j hj w).2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
    constructor <;> linarith
  have l := (hbox 0 (Nat.zero_le _)).1
  have u := (hbox (2^d) le_rfl).2
  rw [Nat.cast_zero] at l
  rw [Nat.cast_pow, Nat.cast_ofNat] at u
  have hε := expEps_pos ℝ d
  have hW : 0 < (expTotalMass d : ℝ) := Nat.cast_pos.mpr (expTotalMass_pos d)
  have hload := (expGame_track_interior s ((l.trans hr.1).trans h.hc_sum.ge)
    ((h.hc_sum.le.trans hr.2).trans u) h.hc_nonneg h.hc_le_one h.hx_nonneg h.hx_sum
    (atkRegret_bne _ s h).le (bne_defender_error h) (by positivity)).2
  rw [mul_zero] at hload
  have hs : |1 / (expGame ℝ d).w v - atkMass (expGame ℝ d) x v| ≤ 0 :=
    (Finset.single_le_sum (f := fun t => |1 / (expGame ℝ d).w t -
      atkMass (expGame ℝ d) x t|) (fun t _ => abs_nonneg _) (Finset.mem_univ v)).trans hload
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hs)).symm

/-- With equal loads and zero attacker regret, the exceptional probability
and coverage of the exceptional site move in opposite directions. -/
private theorem bypass_opposed {m k : ℕ} (G : SecurityGame ℝ m k)
    (τ : Fin k) (s : Fin m) {α : ℝ} (ha : 0 < α)
    (hb : ∀ θ v, G.b θ v = if θ = τ ∧ v = s then 1 + α else 1)
    {c c₀ : Fin m → ℝ} {x x₀ : Fin k → Fin m → ℝ}
    (hx : ∀ θ v, 0 ≤ x θ v) (hsum : ∀ θ, ∑ v, x θ v = 1)
    (hx₀ : ∀ θ v, 0 ≤ x₀ θ v) (hsum₀ : ∀ θ, ∑ v, x₀ θ v = 1)
    (hl : ∀ v, atkMass G x₀ v = atkMass G x v)
    (hr : atkRegret G s c x = 0) (hr₀ : atkRegret G s c₀ x₀ = 0) :
    (c s < c₀ s → x₀ τ s ≤ x τ s) ∧ (c₀ s < c s → x τ s ≤ x₀ τ s) := by
  have hxr := atkRegret_nonneg G s c x₀ hx₀ hsum₀
  have hxr₀ := atkRegret_nonneg G s c₀ x hx hsum
  have h₀ := atkValue_slope_delta G τ s α hb c c₀ x₀
  have h := atkValue_slope_delta G τ s α hb c c₀ x
  simp_rw [hl] at h₀
  unfold atkRegret at hr hr₀ hxr hxr₀
  have hsign : 0 ≤ (x₀ τ s - x τ s) * (G.p τ * α) * (c s - c₀ s) := by
    linarith only [h₀, h, hr, hr₀, hxr, hxr₀]
  have hp := mul_pos (G.hp τ) ha
  constructor
  · intro he
    by_contra! hlt
    exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hlt) hp) (sub_neg.mpr he)).not_ge hsign
  · intro he
    by_contra! hlt
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp)
      (sub_pos.mpr he)).not_ge hsign

/-- All equilibria have the specified coverage at the switch. The sink
coverage lies strictly on the corresponding side at any other budget in I. -/
theorem expGame_switch_rigidity (d j : ℕ) (hj : j < 2^d)
    {r : ℝ} (hr : r ∈ expGridInterval d)
    {c : Fin (2*d+2) → ℝ} {x : Fin (4*d+2) → Fin (2*d+2) → ℝ}
    (h : IsBayesNash (expGame ℝ d) r c x) :
    let s := Fin.last (2*d+1)
    let c₀ := covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1))
    (r = expGridSwitch d j → c = c₀) ∧
    (r < expGridSwitch d j → c s < c₀ s) ∧ (expGridSwitch d j < r → c₀ s < c s) := by
  let G := expGame ℝ d
  let τ := Fin.last (4*d+1)
  let s := Fin.last (2*d+1)
  let c₀ := covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1))
  let x₀ := atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))
  have href : IsBayesNash G (expGridSwitch d j) c₀ x₀ := by
    rw [← expGame_switch_budget d j hj]
    exact expGame_switch_bne d j hj
  have hq (v) : atkMass G x₀ v = atkMass G x v := by
    have hv : defGain G x₀ v = 1 :=
      (expGame_chord_feasible d j (j+1) hj.le hj (1/2) (by norm_num) (by norm_num)).2.2.2.2 v
    exact ((eq_div_iff (G.hw v).ne').mpr ((mul_comm _ _).trans hv)).trans
      (expGame_eq_load hr h v).symm
  have hw : 0 < (expTotalMass d : ℝ) := Nat.cast_pos.mpr (expTotalMass_pos d)
  have ha := mul_pos (expEps_pos ℝ d) (expD_pos ℝ d)
  have H : SwitchComparison G τ s (expEps ℝ d * expD ℝ d)
      (2*(expTotalMass d : ℝ)) r (expGridSwitch d j) 0 c c₀ x x₀ := by
    refine ⟨ha.le, by positivity, expGame_switch_slope d, href, expGame_switch_split d j hj,
      h.hc_sum, h.hc_nonneg, h.hc_le_one, h.hx_nonneg, h.hx_sum, (atkRegret_bne G s h).le, ?_⟩
    simp [hq]
  exact switch_rigidity H (expGame_switch_feedback d)

private theorem expGame_switch_sides (d j : ℕ) (hj : j < 2^d)
    {r : ℝ} (hr : r ∈ expGridInterval d)
    {c : Fin (2*d+2) → ℝ} {x : Fin (4*d+2) → Fin (2*d+2) → ℝ}
    (h : IsBayesNash (expGame ℝ d) r c x) :
    let τ := Fin.last (4*d+1)
    let s := Fin.last (2*d+1)
    (r < expGridSwitch d j → expAtk ℝ d j τ s ≤ x τ s) ∧
    (expGridSwitch d j < r → x τ s ≤ expAtk ℝ d (j+1) τ s) := by
  let G := expGame ℝ d
  let τ := Fin.last (4*d+1)
  let s := Fin.last (2*d+1)
  let c₀ := covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1))
  let x₀ := atkChord (1/2) (expAtk ℝ d j) (expAtk ℝ d (j+1))
  have href : IsBayesNash G (expGridSwitch d j) c₀ x₀ := by
    rw [← expGame_switch_budget d j hj]
    exact expGame_switch_bne d j hj
  have ha := mul_pos (expEps_pos ℝ d) (expD_pos ℝ d)
  have hc := (expGame_switch_rigidity d j hj hr h).2
  have hj₀ := expGame_exact_BNE ℝ d j hj.le
  have hj₁ := expGame_exact_BNE ℝ d (j+1) hj
  have hr₀ : atkRegret G s c₀ (expAtk ℝ d j) = 0 ∧
      atkRegret G s c₀ (expAtk ℝ d (j+1)) = 0 := by
    have hav := atkRegret_bne G s href
    have h0 := atkRegret_nonneg G s c₀ _ hj₀.hx_nonneg hj₀.hx_sum
    have h1 := atkRegret_nonneg G s c₀ _ hj₁.hx_nonneg hj₁.hx_sum
    unfold atkRegret at *
    unfold x₀ at hav
    rw [atkValue_atkChord] at hav
    constructor <;> linarith only [h0, h1, hav]
  have hq' (n : ℕ) (hn : n ≤ 2^d) (v) :
      atkMass G (expAtk ℝ d n) v = atkMass G x v := by
    have hv : defGain G (expAtk ℝ d n) v = 1 := expGame_defGain_eq_one ℝ d n hn v
    exact ((eq_div_iff (G.hw v).ne').mpr ((mul_comm _ _).trans hv)).trans
      (expGame_eq_load hr h v).symm
  exact ⟨fun hl => (bypass_opposed G τ s ha (expGame_switch_slope d)
      h.hx_nonneg h.hx_sum hj₀.hx_nonneg hj₀.hx_sum (hq' j hj.le)
      (atkRegret_bne G s h) hr₀.1).1 (hc.1 hl),
    fun hu => (bypass_opposed G τ s ha (expGame_switch_slope d)
      h.hx_nonneg h.hx_sum hj₁.hx_nonneg hj₁.hx_sum (hq' (j+1) hj)
      (atkRegret_bne G s h) hr₀.2).2 (hc.2 hu)⟩

theorem expAtk_sink_formula (d j : ℕ) (hj : j ≤ 2^d) :
    expAtk ℝ d j (Fin.last (4*d+1)) (Fin.last (2*d+1)) =
      ((2:ℝ)^d - j) / 2^d := by
  simp [expAtk, Nat.cast_sub hj]

/-- Theorem 4.7, the bypass coordinate of every exact attack between switches.
The conclusion holds at all real indices with a unique nearest integer. -/
theorem expGame_bypass_plateau (d j : ℕ) (hj : j ≤ 2^d)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2^d) (hnear : |t - j| < 1/2)
    {c : Fin (2*d+2) → ℝ} {x : Fin (4*d+2) → Fin (2*d+2) → ℝ}
    (h : IsBayesNash (expGame ℝ d) (expGridBudget d t) c x) :
    x (Fin.last (4*d+1)) (Fin.last (2*d+1)) = ((2:ℝ)^d - j) / 2^d := by
  have hr : expGridBudget d t ∈ expGridInterval d :=
    ⟨(expGridBudget_strict d).monotone ht, (expGridBudget_strict d).monotone ht'⟩
  let τ := Fin.last (4*d+1)
  let s := Fin.last (2*d+1)
  rw [← expAtk_sink_formula d j hj]
  change x τ s = expAtk ℝ d j τ s
  apply le_antisymm
  · cases j with
    | zero =>
      have hu : x τ s ≤ 1 := (Finset.single_le_sum (f := x τ) (fun v _ => h.hx_nonneg τ v)
        (Finset.mem_univ s)).trans (h.hx_sum τ).le
      unfold τ s
      rw [expAtk_sink_formula d 0 hj, Nat.cast_zero, sub_zero, div_self (by positivity : (2:ℝ)^d ≠ 0)]
      exact hu
    | succ n =>
      apply (expGame_switch_sides d n hj hr h).2
      apply expGridBudget_strict d
      rw [Nat.cast_succ] at hnear
      linarith [(abs_lt.mp hnear).1]
  · rcases hj.eq_or_lt with htop | hlt
    · unfold τ s
      rw [expAtk_sink_formula d j hj, htop, Nat.cast_pow, Nat.cast_ofNat, sub_self, zero_div]
      exact h.hx_nonneg _ _
    · apply (expGame_switch_sides d j hlt hr h).1
      apply expGridBudget_strict d
      linarith [(abs_lt.mp hnear).2]

/-- Theorem 4.8, attack lower bound on I and on any enclosing interval.
Even a single bypass output requires F+1 pieces if each output can be
completed to an equilibrium. Quarter-index samples rule out fitting
two successive integer indices into one affine interval. -/
theorem expGame_attack_piece_bound (d : ℕ) {K : Set ℝ} {f : ℝ → ℝ} {P : ℕ}
    (p : OrderedAffinePieces K f P) (hcovers : expGridInterval d ⊆ K)
    (completion : ∀ r ∈ K, ∃ (c : Fin (2*d+2) → ℝ) (x : Fin (4*d+2) → Fin (2*d+2) → ℝ),
      f r = x (Fin.last (4*d+1)) (Fin.last (2*d+1)) ∧ IsBayesNash (expGame ℝ d) r c x) :
    2^d+1 ≤ P := by
  have mem (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2^d) : expGridBudget d t ∈ K :=
    hcovers ⟨(expGridBudget_strict d).monotone ht, (expGridBudget_strict d).monotone hu⟩
  have sample (j : ℕ) (hj : j ≤ 2^d) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2^d)
      (hn : |t - j| < 1/2) : f (expGridBudget d t) = ((2:ℝ)^d - j) / 2^d := by
    obtain ⟨c,x,hf,h⟩ := completion _ (mem t ht hu)
    exact hf.trans (expGame_bypass_plateau d j hj ht hu hn h)
  have grow (j : ℕ) (hj : j ≤ 2^d) : j ≤ p.label (expGridBudget d j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 : (n : ℝ)+1 ≤ 2^d := by exact_mod_cast hj
      have hn : (n : ℝ) ≤ 2^d := by linarith
      have hq : (n : ℝ)+1/4 ≤ 2^d := by linarith
      have m0 := mem n (by positivity) hn
      have mq := mem (n+1/4) (by positivity) hq
      have m1 := mem (n+1) (by positivity) h1
      have o0 := p.ordered _ m0 _ mq ((expGridBudget_strict d).monotone (by linarith))
      have o1 := p.ordered _ mq _ m1 ((expGridBudget_strict d).monotone (by linarith))
      have first := ih (by omega)
      rw [Nat.cast_succ]
      by_contra! hf
      obtain ⟨a,b,ha⟩ := p.affine (p.label (expGridBudget d n))
      have s0 := sample n (by omega) n (by positivity) hn (by norm_num)
      have sq := sample n (by omega) (n+1/4) (by positivity) hq (by norm_num)
      have s1 := sample (n+1) hj (n+1) (by positivity) h1 (by norm_num)
      rw [ha _ m0 rfl] at s0
      rw [ha _ mq (by omega)] at sq
      rw [ha _ m1 (by omega), Nat.cast_succ] at s1
      have same : ((2:ℝ)^d - n)/2^d = ((2:ℝ)^d - (n+1))/2^d := by
        calc
          _ = 4*(a*expGridBudget d (n+1/4)+b) - 3*(a*expGridBudget d n+b) := by
            rw [sq, s0]
            ring
          _ = a*expGridBudget d (n+1)+b := by unfold expGridBudget; ring
          _ = _ := s1
      have heq := (div_left_inj' (by positivity : (2:ℝ)^d ≠ 0)).mp same
      linarith
  exact Nat.succ_le_of_lt ((grow (2^d) le_rfl).trans_lt
    (p.bound _ (mem _ (by positivity) (by push_cast; exact le_rfl))))

end BayesianSecurityGames

namespace BayesianSecurityGames

/-- Every mixture of the neighboring attacks works at the same switch coverage. -/
theorem expGame_switch_segment (d j : ℕ) (hj : j < 2^d)
    (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    IsBayesNash (expGame ℝ d) (expGridSwitch d j)
      (covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1)))
      (atkChord u (expAtk ℝ d j) (expAtk ℝ d (j+1))) := by
  obtain ⟨_, _, hx, hs, hg⟩ := expGame_chord_feasible d j (j+1) hj.le hj u hu hv
  have h := expGame_switch_bne d j hj
  refine ⟨expGame_switch_budget d j hj, h.hc_nonneg, h.hc_le_one, hx, hs, ?_, ?_⟩
  · intro θ t s ht
    apply h.hatk_br θ t s
    simp only [atkChord, covChord] at ht ⊢
    have h₀ := (expGame_exact_BNE ℝ d j hj.le).hx_nonneg θ t
    have h₁ := (expGame_exact_BNE ℝ d (j+1) hj).hx_nonneg θ t
    by_contra! hbad
    have a : expAtk ℝ d j θ t = 0 := by linarith
    have b : expAtk ℝ d (j+1) θ t = 0 := by linarith
    simp [a,b] at ht
  · intro t s _ _
    rw [hg s, hg t]

/-- Best response and feasibility persist on an entire chord with a fixed attack. -/
theorem bne_fixed_attack_chord {m k : ℕ} {G : SecurityGame ℝ m k} {r q : ℝ}
    {c b : Fin m → ℝ} {x : Fin k → Fin m → ℝ}
    (h : IsBayesNash G r c x) (g : IsBayesNash G q b x)
    (hg : ∀ v, defGain G x v = 1) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    IsBayesNash G ((1-u)*r + u*q) (covChord u c b) x := by
  have hn := sub_nonneg.mpr hv
  refine ⟨?_, ?_, ?_, h.hx_nonneg, h.hx_sum, ?_, ?_⟩
  · rw [covChord_sum, h.hc_sum, g.hc_sum]
  · exact fun v => add_nonneg (mul_nonneg hn (h.hc_nonneg v)) (mul_nonneg hu (g.hc_nonneg v))
  · intro v
    unfold covChord
    linarith [mul_le_mul_of_nonneg_left (h.hc_le_one v) hn,
      mul_le_mul_of_nonneg_left (g.hc_le_one v) hu]
  · intro θ t s ht
    have a := mul_le_mul_of_nonneg_left (h.hatk_br θ t s ht) hn
    have b' := mul_le_mul_of_nonneg_left (g.hatk_br θ t s ht) hu
    unfold atkUtil at a b' ⊢
    unfold covChord
    linarith only [a,b']
  · intro t s _ _
    rw [hg s, hg t]

/-- Interpolate the coverages on a unit cell and round the attack to a nearest
checkpoint. Both roundings are valid at the tie. -/
theorem expGame_cell_bne (d j : ℕ) (hj : j < 2^d)
    (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    let G := expGame ℝ d
    let r := expGridBudget d ((j : ℝ)+u)
    let c := covChord u (expCov ℝ d j) (expCov ℝ d (j+1))
    (u ≤ 1/2 → IsBayesNash G r c (expAtk ℝ d j)) ∧
    (1/2 ≤ u → IsBayesNash G r c (expAtk ℝ d (j+1))) := by
  let a := covChord (1/2) (expCov ℝ d j) (expCov ℝ d (j+1))
  have hl := expGame_switch_segment d j hj 0 le_rfl zero_le_one
  have hr := expGame_switch_segment d j hj 1 zero_le_one le_rfl
  have left : IsBayesNash (expGame ℝ d) (expGridSwitch d j) a (expAtk ℝ d j) := by
    convert hl using 1
    funext θ v
    simp [atkChord, covChord]
  have right : IsBayesNash (expGame ℝ d) (expGridSwitch d j) a (expAtk ℝ d (j+1)) := by
    convert hr using 1
    funext θ v
    simp [atkChord, covChord]
  have h₀ := (expGame_exact_BNE ℝ d j hj.le).toIsBayesNash (expGame_budget_grid d j hj.le)
  have h₁ := (expGame_exact_BNE ℝ d (j+1) hj).toIsBayesNash (expGame_budget_grid d (j+1) hj)
  constructor
  · intro hs
    have h := bne_fixed_attack_chord h₀ left (expGame_defGain_eq_one ℝ d j hj.le)
      (2*u) (by linarith) (by linarith)
    convert h using 1
    · unfold expGridSwitch expGridBudget
      ring
    · funext v
      unfold a covChord
      ring
  · intro hs
    have h := bne_fixed_attack_chord right h₁ (expGame_defGain_eq_one ℝ d (j+1) hj)
      (2*u-1) (by linarith) (by linarith)
    convert h using 1
    · unfold expGridSwitch expGridBudget
      push_cast
      ring
    · funext v
      unfold a covChord
      ring

end BayesianSecurityGames

/-! ## Exact joint piece count on both domains -/

namespace BayesianSecurityGames

private theorem expGame_tail_shift (d j : ℕ) (hj : j ≤ 2^d)
    (z r : ℝ) (hz : (j = 0 ∧ z ≤ 0) ∨ (j = 2^d ∧ 0 ≤ z))
    (hr : (∑ v, (expCov ℝ d j v + z)) = r)
    (hb : ∀ v, 0 ≤ expCov ℝ d j v + z ∧ expCov ℝ d j v + z ≤ 1) :
    IsBayesNash (expGame ℝ d) r (fun v => expCov ℝ d j v + z) (expAtk ℝ d j) := by
  have h := expGame_exact_BNE ℝ d j hj
  refine ⟨hr, fun v => (hb v).1, fun v => (hb v).2, h.hx_nonneg, h.hx_sum, ?_, ?_⟩
  · intro θ t s ht
    have hslope : (expGame ℝ d).b θ t * z ≤ (expGame ℝ d).b θ s * z := by
      have hα := mul_pos (expEps_pos ℝ d) (expD_pos ℝ d)
      simp only [expGame]
      by_cases he : θ.val = 4*d+1
      · have hn : ¬ θ.val < 4*d+1 := by omega
        rcases hz with ⟨rfl, hnz⟩ | ⟨rfl, hpz⟩
        · have hv : t.val = 2*d+1 := by
            by_contra hh
            simp [expAtk, hn, hh] at ht
          simp only [he, hv, true_and, and_self, ↓reduceIte]
          split_ifs <;> linarith [mul_nonpos_of_nonneg_of_nonpos hα.le hnz]
        · have hv : t.val ≠ 2*d+1 := by
            intro hh
            simp [expAtk, hn, hh] at ht
          simp only [he, true_and, if_neg hv]
          split_ifs <;> linarith [mul_nonneg hα.le hpz]
      · simp [he]
    have hu := h.hatk_br θ t s ht
    unfold atkUtil at hu ⊢
    linarith
  · intro t s _ _
    rw [expGame_defGain_eq_one ℝ d j hj s, expGame_defGain_eq_one ℝ d j hj t]

/-- The adjacent checkpoint attacks extend unchanged to both endpoints of J. -/
theorem expGame_tail_endpoints (d : ℕ) (hd : 2 ≤ d) :
    (∃ c, IsBayesNash (expGame ℝ d) 0 c (expAtk ℝ d 0)) ∧
    ∃ c, IsBayesNash (expGame ℝ d) ((2*d+1:ℕ) : ℝ) c (expAtk ℝ d (2^d)) := by
  constructor
  · have hu (v) : expCov ℝ d 0 v + (-expTau ℝ d 0) = 0 := by
      have hv : dPot d 0 v = 0 := Nat.eq_zero_of_le_zero (dPot_le d 0 (Nat.zero_le _) v)
      simp [expCov, hv]
    refine ⟨_, expGame_tail_shift d 0 (Nat.zero_le _) (-expTau ℝ d 0) 0
      (.inl ⟨rfl, ?_⟩) ?_ ?_⟩
    · have he := expEps_pos ℝ d
      have hD := expD_pos ℝ d
      unfold expTau
      exact neg_nonpos.mpr (by positivity)
    · simp [hu]
    · intro v; rw [hu]; norm_num
  · let m : ℝ := ((2*d+2 : ℕ) : ℝ)
    let r : ℝ := ((2*d+1 : ℕ) : ℝ)
    let c := expCov ℝ d (2^d)
    let z := (r - ∑ v, c v) / m
    have hm : 0 < m := by unfold m; positivity
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr
      (expGame_budget_lt_m_sub_one ℝ d hd (2^d) le_rfl).2.le) hm.le
    have hr : (∑ v, (c v + z)) = r := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact add_eq_of_eq_sub' (mul_div_cancel₀ _ hm.ne')
    refine ⟨_, expGame_tail_shift d (2^d) le_rfl z r (.inr ⟨rfl,hz⟩) hr ?_⟩
    intro v
    refine ⟨add_nonneg (expCov_bounds ℝ d (2^d) le_rfl v).1.le hz, ?_⟩
    have he : 0 < expEps ℝ d := expEps_pos ℝ d
    have hD : 1 ≤ expD ℝ d := by unfold expD; exact_mod_cast Nat.two_pow_pos (d+2)
    have hD' := expD_pos ℝ d
    have hs : expEps ℝ d * (2 * ((2^d : ℕ) : ℝ)) ≤ 1 / m := by
      unfold expEps
      change 1 / (32 * m * _ * _ * _) * _ ≤ 1 / m
      field_simp
      nlinarith
    have hi (w) : c v + z ≤ (c w + z) + 1/m := by
      have hp : (dPot d (2^d) w : ℝ) ≤ 2 * ((2^d : ℕ) : ℝ) := by
        exact_mod_cast dPot_le d (2^d) le_rfl w
      unfold c expCov
      linarith only [hs, mul_le_mul_of_nonneg_left hp he.le,
        mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (dPot d (2^d) v))]
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hi w)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hu
    change m * (c v + z) ≤ r + m * (1/m) at hu
    rw [mul_div_cancel₀ _ hm.ne', show r + 1 = m by unfold r m; push_cast; ring] at hu
    exact (mul_le_mul_iff_right₀ hm).mp (by rw [mul_one]; exact hu)

end BayesianSecurityGames

namespace BayesianSecurityGames

/-- A single ordered partition for all coordinates of the exact joint output. -/
def JointPieces {m k : ℕ} (G : SecurityGame ℝ m k) (K : Set ℝ) (P : ℕ) : Prop :=
  ∃ (c : ℝ → Fin m → ℝ) (x : ℝ → Fin k → Fin m → ℝ) (label : ℝ → ℕ),
    (∀ r ∈ K, IsBayesNash G r (c r) (x r)) ∧
    (∀ r ∈ K, label r < P) ∧
    (∀ r ∈ K, ∀ s ∈ K, r ≤ s → label r ≤ label s) ∧
    (∀ i v, ∃ a b : ℝ, ∀ r ∈ K, label r = i → c r v = a*r+b) ∧
    (∀ i θ v, ∃ a b : ℝ, ∀ r ∈ K, label r = i → x r θ v = a*r+b)

private theorem ordered_bins {N : ℕ} (cut : ℕ → ℝ) :
    ∃ idx : ℝ → ℕ, Monotone idx ∧ ∀ r, r ≤ cut N →
      idx r ≤ N ∧ r ≤ cut (idx r) ∧ (∀ j, idx r = j+1 → cut j < r) := by
  classical
  have h (r : ℝ) : ∃ i, r ≤ cut i ∨ i = N := ⟨N, Or.inr rfl⟩
  refine ⟨fun r => Nat.find (h r), ?_, ?_⟩
  · intro a b hab
    exact Nat.find_min' (h a) ((Nat.find_spec (h b)).imp_left (le_trans hab))
  · intro r hr
    dsimp only
    refine ⟨Nat.find_min' (h r) (Or.inr rfl), ?_, ?_⟩
    · exact (Nat.find_spec (h r)).elim id fun he => he.symm ▸ hr
    · intro j hj
      exact lt_of_not_ge fun hn => (Nat.find_min (h r) (show j < Nat.find (h r) by omega))
        (Or.inl hn)

private theorem fixed_attack_affine {m k : ℕ} {G : SecurityGame ℝ m k}
    {s t : ℝ} {x : Fin k → Fin m → ℝ} (hst : s < t)
    (hg : ∀ v, defGain G x v = 1) (hs : ∃ c, IsBayesNash G s c x)
    (ht : ∃ c, IsBayesNash G t c x) :
    ∃ a b : Fin m → ℝ, ∀ r : ℝ, s ≤ r → r ≤ t →
      IsBayesNash G r (fun v => a v*r + b v) x := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨y,hy⟩ := ht
  refine ⟨fun v => (y v-c v)/(t-s), fun v => c v - (y v-c v)/(t-s)*s, ?_⟩
  intro r h₀ h₁
  have hp := sub_pos.mpr hst
  have h := bne_fixed_attack_chord hc hy hg ((r-s)/(t-s))
    (div_nonneg (sub_nonneg.mpr h₀) hp.le) ((div_le_one hp).mpr (by linarith))
  convert h using 1
  · field_simp
    ring
  · funext v
    unfold covChord
    ring

/-- Theorem 4.8, the exact minimum for the joint profile, on either I or J
or any intermediate domain. Each attack is held fixed until the next switch. -/
theorem expGame_joint_minimum (d : ℕ) (hd : 2 ≤ d)
    {K : Set ℝ} (hi : expGridInterval d ⊆ K) (ho : K ⊆ Set.Icc 0 ((2*d+1 : ℕ) : ℝ)) :
    IsLeast {P | JointPieces (expGame ℝ d) K P} (2^d+1) := by
  constructor
  case right =>
    rintro P ⟨c,x,l,h,hl,hm,_,hx⟩
    let f := fun r => x r (Fin.last (4*d+1)) (Fin.last (2*d+1))
    have hp : OrderedAffinePieces K f P :=
      ⟨l,hl,hm,fun i => hx i (Fin.last (4*d+1)) (Fin.last (2*d+1))⟩
    exact expGame_attack_piece_bound d hp hi fun r hr => ⟨c r,x r,rfl,h r hr⟩
  let G := expGame ℝ d
  let M := ((2*d+1 : ℕ) : ℝ)
  let cut := fun i : ℕ => if i < 2^d then expGridSwitch d i else M
  let lo := fun i : ℕ => if i = 0 then (0 : ℝ) else cut (i-1)
  have ends := expGame_tail_endpoints d hd
  have cell (i : ℕ) (hi' : i < 2^d) :
      (∃ c, IsBayesNash G (cut i) c (expAtk ℝ d i)) ∧
      (∃ c, IsBayesNash G (cut i) c (expAtk ℝ d (i+1))) := by
    have h := expGame_cell_bne d i hi' (1/2) (by norm_num) (by norm_num)
    dsimp [cut, G]
    rw [if_pos hi']
    exact ⟨⟨_,h.1 le_rfl⟩,⟨_,h.2 le_rfl⟩⟩
  have hmono := expGridBudget_strict d
  have piece (i : ℕ) (h : i ≤ 2^d) :
      ∃ a b : Fin (2*d+2) → ℝ, ∀ r : ℝ, lo i ≤ r → r ≤ cut i →
        IsBayesNash G r (fun v => a v*r + b v) (expAtk ℝ d i) := by
    have hcp := expGame_budget_lt_m_sub_one ℝ d hd i h
    rw [expGame_budget_grid d i h] at hcp
    have h₀ : lo i < expGridBudget d i ∧ ∃ c, IsBayesNash G (lo i) c (expAtk ℝ d i) := by
      cases i with
      | zero => exact ⟨hcp.1, ends.1⟩
      | succ j =>
        have he : lo (j+1) = cut j := by simp [lo]
        rw [he]
        refine ⟨?_,(cell j h).2⟩
        rw [show cut j = expGridSwitch d j by exact if_pos h]
        apply hmono
        push_cast
        linarith
    have h₁ : expGridBudget d i < cut i ∧ ∃ c, IsBayesNash G (cut i) c (expAtk ℝ d i) := by
      rcases h.eq_or_lt with rfl | hl
      · rw [show cut (2^d) = M by exact if_neg (lt_irrefl _)]
        exact ⟨hcp.2, ends.2⟩
      · refine ⟨?_,(cell i hl).1⟩
        rw [show cut i = expGridSwitch d i by exact if_pos hl]
        apply hmono
        linarith
    exact fixed_attack_affine (h₀.1.trans h₁.1) (expGame_defGain_eq_one ℝ d i h) h₀.2 h₁.2
  choose! a b H using piece
  obtain ⟨idx,hm,hs⟩ := ordered_bins (N := 2^d) cut
  have hh (r : ℝ) (hr : r ∈ K) := hs r (show r ≤ cut (2^d) by simpa [cut,M] using (ho hr).2)
  refine ⟨fun r v => a (idx r) v*r + b (idx r) v, fun r => expAtk ℝ d (idx r), idx,
    ?_, fun r hr => Nat.lt_succ_of_le (hh r hr).1, fun _ _ _ _ hrs => hm hrs, ?_, ?_⟩
  · intro r hr
    apply H _ (hh r hr).1 r _ (hh r hr).2.1
    cases he : idx r with
    | zero => exact (ho hr).1
    | succ n => simpa [lo] using ((hh r hr).2.2 n he).le
  · exact fun i v => ⟨a i v,b i v,fun r _ hr => by simp [hr]⟩
  · exact fun i θ v => ⟨0,expAtk ℝ d i θ v,fun r _ hr => by simp [hr]⟩

end BayesianSecurityGames

/-! ## Dependency audit -/

#print axioms BayesianSecurityGames.FixedAttackMove.intermediate
#print axioms BayesianSecurityGames.expGame_fixed_attack_moves
#print axioms BayesianSecurityGames.expGame_total_mass
#print axioms BayesianSecurityGames.atkRegret_bne
#print axioms BayesianSecurityGames.atkValue_slope_delta
#print axioms BayesianSecurityGames.reverse_regret
#print axioms BayesianSecurityGames.splitConnected_diameter
#print axioms BayesianSecurityGames.splitConnected_mean
#print axioms BayesianSecurityGames.switch_bound
#print axioms BayesianSecurityGames.switch_close
#print axioms BayesianSecurityGames.switch_rigidity
#print axioms BayesianSecurityGames.bne_defender_error
#print axioms BayesianSecurityGames.tracking_interior
#print axioms BayesianSecurityGames.expGame_track_interior_full
#print axioms BayesianSecurityGames.expGame_track_interior
#print axioms BayesianSecurityGames.atkRegret_chord
#print axioms BayesianSecurityGames.expGame_chord_feasible
#print axioms BayesianSecurityGames.expGame_chord_regret
#print axioms BayesianSecurityGames.expGame_switch_bne
#print axioms BayesianSecurityGames.expGame_switch_split
#print axioms BayesianSecurityGames.switchOffset_distance
#print axioms BayesianSecurityGames.switch_coverage_piece_bounds
#print axioms BayesianSecurityGames.expGame_budget_grid
#print axioms BayesianSecurityGames.expGridInterval_subset
#print axioms BayesianSecurityGames.expGame_switch_coverage_bounds
#print axioms BayesianSecurityGames.expGame_switch_budget
#print axioms BayesianSecurityGames.expGame_switch_site
#print axioms BayesianSecurityGames.expGame_scalar_regret_bounds
#print axioms BayesianSecurityGames.tracking_count_samples
#print axioms BayesianSecurityGames.tracking_bad_windows
#print axioms BayesianSecurityGames.tracking_mean_count
#print axioms BayesianSecurityGames.expGame_bypass_plateau
#print axioms BayesianSecurityGames.expGame_attack_piece_bound
#print axioms BayesianSecurityGames.expGame_switch_rigidity
#print axioms BayesianSecurityGames.expGame_switch_segment
#print axioms BayesianSecurityGames.bne_fixed_attack_chord
#print axioms BayesianSecurityGames.expGame_cell_bne
#print axioms BayesianSecurityGames.expGame_tail_endpoints
#print axioms BayesianSecurityGames.expGame_joint_minimum
