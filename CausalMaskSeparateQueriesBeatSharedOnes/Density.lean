/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Heads
public import CausalMaskSeparateQueriesBeatSharedOnes.Levels
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# From densities to heads

Lemma 1 of the written proof. Let `d ≥ 2` and `β > 0`, let `e` be a unit vector, and let `g ≥ 0` be a bounded
measurable function on the unit sphere that is `0` outside a set `Ω`. For each `x ∈ Ω` let `Q(x)` be a unit vector,
and suppose that the integral of `g(y) e^{β⟨Q(x), y - x⟩}` over the `y` with `⟨e, y⟩ ≤ ⟨e, x⟩` is at most `D`, where
`D ≥ 0`. Then `∫ g dσ ≤ R · D`, where `R` is `R_sep`, and also `R_sh` if `Q(x) = x` on `Ω`. The proof takes one
point of `Ω` in each small cell that meets `Ω`. For an integer `N ≥ 1` the keys are these points, each repeated `⌊N
m⌋` times, where `m` is the integral of `g` over its cell. Then `N → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d : ℕ} {β : ℝ}

/-- The finite partition into small Borel cells in the proof of Lemma 1: the cells are the level sets of `p`. -/
theorem exists_simpleFunc_close (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : SimpleFunc (Sph d) (Sph d), ∀ y, dist (p y) y < δ := by
  obtain ⟨x, hx⟩ := exists_unit hd
  have : Nonempty (Sph d) := ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩⟩
  let s := TopologicalSpace.denseSeq (Sph d)
  let U : ℕ → Set (Sph d) := fun N => ⋃ k ≤ N, Metric.ball (s k) δ
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U
    (fun N => isOpen_biUnion fun k _ => Metric.isOpen_ball) (fun y _ => by
      obtain ⟨k, h1⟩ := (TopologicalSpace.denseRange_denseSeq (Sph d)).exists_mem_open
        Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδ⟩
      exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨k, le_rfl, Metric.mem_ball_comm.1 h1⟩⟩)
    (directed_of_isDirected_le fun N N' h => Set.biUnion_subset_biUnion_left fun k hk => le_trans hk h)
  refine ⟨SimpleFunc.nearestPt s N, fun y => ?_⟩
  obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.1 (hN (Set.mem_univ y))
  have h1 := SimpleFunc.edist_nearestPt_le s y hk
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
  exact h1.trans_lt (by rw [dist_comm]; exact hy)

/-- One application of the cells, before the limits in the proof of Lemma 1. -/
theorem density_step {S : Prop} (hd : 2 ≤ d) (hβ : 0 < β) {e : Vec d} (he : ‖e‖ = 1) {Ω : Set (Sph d)}
    {g : Sph d → ℝ} (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) {F : ℝ} (hF : ∀ y, g y ≤ F) (hΩ : ∀ y, y ∉ Ω → g y = 0)
    (Q : Sph d → Vec d) (hQ : ∀ x ∈ Ω, ‖Q x‖ = 1) (hS : S → ∀ x ∈ Ω, Q x = x) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∫ y : Sph d, (if inner ℝ e (y : Vec d) ≤ inner ℝ e (x : Vec d) then
      g y * Real.exp (β * inner ℝ (Q x) ((y : Vec d) - x)) else 0) ∂uniformSphere d ≤ D)
    {η δ δ' : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδδ : δ ≤ δ')
    (hb : ∀ a, (uniformSphere d).real {y | a < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ a + δ'} ≤ η) :
    ∫ y, g y ∂uniformSphere d
      ≤ headLimit S d β * (Real.exp (β * δ) * (D + F * Real.exp (2 * β) * η) + η) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_uniformSphere hd1
  obtain ⟨v₀, hv₀⟩ := exists_unit hd1
  have hF0 : 0 ≤ F := (h0 ⟨v₀, mem_sphere_zero_iff_norm.2 hv₀⟩).trans (hF _)
  have hgi : Integrable g (uniformSphere d) := (integrable_const F).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact hF y)
  obtain ⟨p, hp⟩ := exists_simpleFunc_close hd1 (half_pos hδ)
  let X : Sph d → Sph d := fun c => if h : ∃ y ∈ Ω, p y = c then h.choose else c
  have hX : ∀ y ∈ Ω, X (p y) ∈ Ω ∧ p (X (p y)) = p y := fun y hy => by
    have h : ∃ y' ∈ Ω, p y' = p y := ⟨y, hy, rfl⟩
    simp only [X, h, dite_true]
    exact h.choose_spec
  have hXd : ∀ y ∈ Ω, ‖((X (p y) : Sph d) : Vec d) - y‖ ≤ δ := fun y hy => by
    have h1 := hp (X (p y))
    rw [(hX y hy).2, dist_comm] at h1
    have h2 := (dist_triangle (X (p y)) (p y) y).trans (add_le_add h1.le (hp y).le)
    rw [Subtype.dist_eq, dist_eq_norm] at h2
    linarith
  have hpm : ∀ c, MeasurableSet {y | p y = c} := fun c => p.measurableSet_fiber c
  let m : Sph d → ℝ := fun c => ∫ y, (if p y = c then g y else 0) ∂uniformSphere d
  have hi : ∀ c, Integrable (fun y => if p y = c then g y else 0) (uniformSphere d) := fun c =>
    (hgi.indicator (hpm c)).congr (Eventually.of_forall fun y => by simp [Set.indicator_apply])
  have hm0 : ∀ c, 0 ≤ m c := fun c => integral_nonneg fun y => by
    dsimp only
    split_ifs
    · exact h0 y
    · exact le_rfl
  have hmΩ : ∀ c, m c ≠ 0 → ∃ y ∈ Ω, p y = c := fun c hc => by
    by_contra h
    push Not at h
    refine hc (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    by_cases hy : p y = c
    · simp only [hy, ite_true, Pi.zero_apply]
      exact hΩ y fun hy' => h y hy' hy
    · simp [hy]
  have hpick : ∀ f : Sph d → ℝ, ∀ y, ∑ c ∈ p.range, (if p y = c then f c else 0) = f (p y) := fun f y => by
    rw [Finset.sum_ite_eq, ite_eq_left (p.mem_range_self y)]
  have hsum : ∑ c ∈ p.range, m c = ∫ y, g y ∂uniformSphere d := by
    rw [← integral_finsetSum _ fun c _ => hi c]
    exact integral_congr_ae (Eventually.of_forall fun y => hpick (fun _ => g y) y)
  set G := Real.exp (β * δ) * (D + F * Real.exp (2 * β) * η) + η with hG
  have hG0 : 0 < G := by positivity
  set b := headLimit S d β
  -- the bound for the row of the point `X c`
  have hrow : ∀ x ∈ Ω, ∑ c ∈ p.range, m c * (if inner ℝ e (X c : Vec d) ≤ inner ℝ e (x : Vec d) then
      Real.exp (β * inner ℝ (Q x) ((X c : Vec d) - x)) else 0) ≤ G := fun x hx => by
    set s := inner ℝ e (x : Vec d)
    let E : Sph d → ℝ := fun y => Real.exp (β * inner ℝ (Q x) ((y : Vec d) - x))
    have hE : Continuous E := by
      simp only [E]
      fun_prop
    let W : Sph d → ℝ := fun c => if inner ℝ e (X c : Vec d) ≤ s then E (X c) else 0
    have hB : MeasurableSet {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'} :=
      (isOpen_lt continuous_const (show Continuous fun y : Sph d => (inner ℝ e (y : Vec d) : ℝ) by
        fun_prop)).measurableSet.inter (measurableSet_le_level e _)
    have hE2 : ∀ y, E y ≤ Real.exp (2 * β) := fun y => by
      simp only [E]
      rw [Real.exp_le_exp, inner_sub_right]
      have h1 := (abs_le.1 (abs_inner_le_one (hQ x hx) (norm_sph y))).2
      have h2 := (abs_le.1 (abs_inner_le_one (hQ x hx) (norm_sph x))).1
      nlinarith
    have i1 : Integrable (fun y : Sph d => if inner ℝ e (y : Vec d) ≤ s then g y * E y else 0) (uniformSphere d) := by
      refine (integrable_const (F * Real.exp (2 * β))).mono' (Measurable.ite (measurableSet_le_level e s)
        (hg.mul hE.measurable) measurable_const).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (h0 y) (Real.exp_pos _).le)]
        exact mul_le_mul (hF y) (hE2 y) (Real.exp_pos _).le hF0
      · rw [norm_zero]
        positivity
    have i2 : Integrable ({y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'}.indicator
        fun _ => F * Real.exp (2 * β)) (uniformSphere d) := (integrable_const _).indicator hB
    have h1 : ∑ c ∈ p.range, m c * W c = ∫ y, g y * W (p y) ∂uniformSphere d := by
      simp_rw [m, ← integral_mul_const]
      rw [← integral_finsetSum _ fun c _ => (hi c).mul_const _]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change _ = g y * W (p y)
      rw [← hpick (fun c => g y * W c) y]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    have h2 : ∀ y, g y * W (p y) ≤ Real.exp (β * δ) * ((if inner ℝ e (y : Vec d) ≤ s then g y * E y else 0)
        + {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'}.indicator
          (fun _ => F * Real.exp (2 * β)) y) := fun y => by
      have hr1 : 0 ≤ (if inner ℝ e (y : Vec d) ≤ s then g y * E y else 0) := by
        split_ifs
        · exact mul_nonneg (h0 y) (Real.exp_pos _).le
        · exact le_rfl
      have hr2 : 0 ≤ {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'}.indicator
          (fun _ => F * Real.exp (2 * β)) y := Set.indicator_nonneg (fun _ _ => by positivity) _
      by_cases hy : y ∈ Ω
      swap
      · rw [hΩ y hy, zero_mul]
        rw [hΩ y hy] at hr1
        exact mul_nonneg (Real.exp_pos _).le (add_nonneg hr1 hr2)
      by_cases hw : inner ℝ e (X (p y) : Vec d) ≤ s
      swap
      · simp only [W, hw, ite_false, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (add_nonneg hr1 hr2)
      simp only [W, hw, ite_true]
      have h3 := hXd y hy
      have h4 : E (X (p y)) ≤ Real.exp (β * δ) * E y := by
        simp only [E]
        rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        have h5 : inner ℝ (Q x) ((X (p y) : Vec d) - y) ≤ δ :=
          (real_inner_le_norm _ _).trans (by rw [hQ x hx, one_mul]; exact h3)
        simp only [inner_sub_right] at h5 ⊢
        linarith
      have h6 : inner ℝ e (y : Vec d) ≤ s + δ' := by
        have h7 : inner ℝ e ((y : Vec d) - X (p y)) ≤ δ :=
          (real_inner_le_norm _ _).trans (by rw [he, one_mul, norm_sub_rev]; exact h3)
        rw [inner_sub_right] at h7
        linarith
      calc g y * E (X (p y)) ≤ g y * (Real.exp (β * δ) * E y) := mul_le_mul_of_nonneg_left h4 (h0 y)
        _ = Real.exp (β * δ) * (g y * E y) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          by_cases hs : inner ℝ e (y : Vec d) ≤ s
          · rw [ite_eq_left hs]
            linarith
          · have h7 : y ∈ {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'} :=
              ⟨not_le.1 hs, h6⟩
            rw [ite_eq_right hs, zero_add, Set.indicator_of_mem h7]
            exact mul_le_mul (hF y) (hE2 y) (Real.exp_pos _).le hF0
    calc _ = ∫ y, g y * W (p y) ∂uniformSphere d := h1
      _ ≤ ∫ y, Real.exp (β * δ) * ((if inner ℝ e (y : Vec d) ≤ s then g y * E y else 0)
        + {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'}.indicator
          (fun _ => F * Real.exp (2 * β)) y) ∂uniformSphere d := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) ((i1.add i2).const_mul _)
          (Eventually.of_forall h2)
        refine mul_nonneg (h0 y) ?_
        simp only [W]
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      _ ≤ G := by
        rw [integral_const_mul, integral_add i1 i2, integral_indicator_const _ hB, smul_eq_mul, hG]
        have h8 := hD x hx
        have h9 := mul_le_mul_of_nonneg_right (hb s) (show 0 ≤ F * Real.exp (2 * β) by positivity)
        have h10 : (∫ y : Sph d, (if inner ℝ e (y : Vec d) ≤ s then g y * E y else 0) ∂uniformSphere d)
            + (uniformSphere d).real {y : Sph d | s < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ s + δ'}
              * (F * Real.exp (2 * β)) ≤ D + F * Real.exp (2 * β) * η := by linarith
        linarith [mul_le_mul_of_nonneg_left h10 (Real.exp_pos (β * δ)).le]
  -- the heads
  have hN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * (∫ y, g y ∂uniformSphere d) - p.range.card ≤ b * (N * G) := fun N hN => by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    let ν : Sph d → ℕ := fun c => ⌊N * m c⌋₊
    have hν : ∀ c, (ν c : ℝ) ≤ N * m c := fun c => Nat.floor_le (mul_nonneg hN0.le (hm0 c))
    let ι := Σ c : p.range, Fin (ν c)
    have hιΩ : ∀ i : ι, X i.1 ∈ Ω := fun i => by
      obtain ⟨y, hy, hyc⟩ := hmΩ i.1 fun h => by
        have h1 := i.2.2
        simp only [ν, h, mul_zero, Nat.floor_zero] at h1
        omega
      rw [← hyc]
      exact (hX y hy).1
    have hτ : 0 < 1 / (N * G) := by positivity
    have h1 := card_mem_headLengths (S := S) (β := β) hτ (ι := ι) (fun i => Q (X i.1)) (fun i => (X i.1 : Vec d))
      (fun i => inner ℝ e (X i.1 : Vec d)) (fun i => hQ _ (hιΩ i)) (fun i => norm_sph _)
      (fun hs => funext fun i => hS hs _ (hιΩ i)) fun i => by
        rw [one_div_one_div, Finset.sum_filter, Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 := hrow _ (hιΩ i)
        rw [← Finset.sum_coe_sort] at h2
        refine le_trans (Finset.sum_le_sum fun c _ => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left h2 hN0.le))
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (hν c) ?_
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
    have h3 := le_headLimit hd1 hβ hτ h1
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h3
    refine le_trans ?_ h3
    simp only [ι, Fintype.card_sigma, Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort p.range fun c => (ν c : ℝ), ← hsum, Finset.mul_sum, sub_le_iff_le_add]
    have h4 : (p.range.card : ℝ) = ∑ c ∈ p.range, (1 : ℝ) := by simp
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => (Nat.lt_floor_add_one _).le
  by_contra h
  push Not at h
  obtain ⟨N, hN'⟩ := exists_nat_gt ((p.range.card : ℝ) / ((∫ y, g y ∂uniformSphere d) - b * G))
  have h1 : 0 < (∫ y, g y ∂uniformSphere d) - b * G := by linarith
  have h2 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN'
  rw [div_lt_iff₀ h1] at hN'
  have h3 := hN N (by exact_mod_cast h2)
  linarith

/-- Lemma 1 of the written proof as a product, with `g = f 1_Ω`. It also covers the case `D = 0`. -/
theorem density_to_heads {S : Prop} (hd : 2 ≤ d) (hβ : 0 < β) {e : Vec d} (he : ‖e‖ = 1) {Ω : Set (Sph d)}
    {g : Sph d → ℝ} (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) {F : ℝ} (hF : ∀ y, g y ≤ F) (hΩ : ∀ y, y ∉ Ω → g y = 0)
    (Q : Sph d → Vec d) (hQ : ∀ x ∈ Ω, ‖Q x‖ = 1) (hS : S → ∀ x ∈ Ω, Q x = x) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∫ y : Sph d, (if inner ℝ e (y : Vec d) ≤ inner ℝ e (x : Vec d) then
      g y * Real.exp (β * inner ℝ (Q x) ((y : Vec d) - x)) else 0) ∂uniformSphere d ≤ D) :
    ∫ y, g y ∂uniformSphere d ≤ headLimit S d β * D := by
  have h1 : Tendsto (fun η : ℝ => headLimit S d β *
      (Real.exp (β * η) * (D + F * Real.exp (2 * β) * η) + η)) (𝓝[>] 0) (𝓝 (headLimit S d β * D)) := by
    have : Tendsto (fun η : ℝ => headLimit S d β *
        (Real.exp (β * η) * (D + F * Real.exp (2 * β) * η) + η)) (𝓝 0) (𝓝 (headLimit S d β *
        (Real.exp (β * 0) * (D + F * Real.exp (2 * β) * 0) + 0))) := Continuous.tendsto (by fun_prop) 0
    simp only [mul_zero, Real.exp_zero, add_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη0 : 0 < η := hη
  obtain ⟨δ', hδ', hb⟩ := exists_band hd hη0
  have hR : 0 ≤ headLimit S d β := by
    have := le_headLimit (S := S) (n := 0) (τ := 1) (by omega : 1 ≤ d) hβ one_pos
      ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun i => i.elim0⟩
    simpa using this
  have hF0 : 0 ≤ F := by
    obtain ⟨v₀, hv₀⟩ := exists_unit (d := d) (by omega)
    exact (h0 ⟨v₀, mem_sphere_zero_iff_norm.2 hv₀⟩).trans (hF _)
  refine (density_step hd hβ he hg h0 hF hΩ Q hQ hS hD0 hD hη0 (lt_min hδ' hη0) (min_le_left _ _) (hb e he)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hR
  have h2 : Real.exp (β * min δ' η) ≤ Real.exp (β * η) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le)
  have h3 : 0 ≤ D + F * Real.exp (2 * β) * η := by positivity
  linarith [mul_le_mul_of_nonneg_right h2 h3]

/-- Lemma 1 of the written proof, with `g = f 1_Ω`. The number `D*` there is the least possible `D`. -/
theorem density_lower_bound {S : Prop} (hd : 2 ≤ d) (hβ : 0 < β) {e : Vec d} (he : ‖e‖ = 1) {Ω : Set (Sph d)}
    {g : Sph d → ℝ} (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) {F : ℝ} (hF : ∀ y, g y ≤ F) (hΩ : ∀ y, y ∉ Ω → g y = 0)
    (hpos : 0 < ∫ y, g y ∂uniformSphere d)
    (Q : Sph d → Vec d) (hQ : ∀ x ∈ Ω, ‖Q x‖ = 1) (hS : S → ∀ x ∈ Ω, Q x = x) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∫ y : Sph d, (if inner ℝ e (y : Vec d) ≤ inner ℝ e (x : Vec d) then
      g y * Real.exp (β * inner ℝ (Q x) ((y : Vec d) - x)) else 0) ∂uniformSphere d ≤ D) :
    0 < D ∧ (∫ y, g y ∂uniformSphere d) / D ≤ headLimit S d β := by
  have h := density_to_heads hd hβ he hg h0 hF hΩ Q hQ hS hD0 hD
  have hD1 : 0 < D := by
    refine lt_of_le_of_ne hD0 fun h1 => ?_
    rw [← h1, mul_zero] at h
    linarith
  exact ⟨hD1, (div_le_iff₀ hD1).2 h⟩

end CausalMaskSeparateQueriesBeatSharedOnes
