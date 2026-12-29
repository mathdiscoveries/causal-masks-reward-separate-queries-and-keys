/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.SphereLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Integrals over the part of the sphere below a level

For `d ≥ 2`, `β ≥ 0`, a unit vector `e` and a bounded measurable `φ`, the integral of `φ(y) K(x, y)` over the unit
vectors `y` with `⟨e, y⟩ ≤ t` is continuous in the real number `t` and the unit vector `x`, because the level sets of
`⟨e, ·⟩` have measure `0`. So the measure of a thin band `a < ⟨e, y⟩ ≤ a + δ` is small, uniformly in `a` and `e`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d : ℕ} {β : ℝ}

/-- The integral of `φ(y) K(x, y)` over the unit vectors `y` with `⟨e, y⟩ ≤ t`. -/
def cut (β : ℝ) (φ : Sph d → ℝ) (e : Vec d) (t : ℝ) (x : Vec d) : ℝ :=
  ∫ y : Sph d, (if inner ℝ e (y : Vec d) ≤ t then φ y * kern β x y else 0) ∂uniformSphere d

theorem measurableSet_le_level (e : Vec d) (t : ℝ) : MeasurableSet {y : Sph d | inner ℝ e (y : Vec d) ≤ t} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem ae_ne_level (hd : 2 ≤ d) {e : Vec d} (he : ‖e‖ = 1) (a : ℝ) :
    ∀ᵐ y : Sph d ∂uniformSphere d, inner ℝ e (y : Vec d) ≠ a := by
  rw [ae_iff]
  simp only [not_not]
  simp_rw [real_inner_comm _ e]
  exact uniformSphere_level hd he a

/-- The continuity that Steps 3 and 4 of the written proof use. -/
theorem continuous_cut (hd : 2 ≤ d) (hβ : 0 ≤ β) {e : Vec d} (he : ‖e‖ = 1) {φ : Sph d → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ y, |φ y| ≤ M) : Continuous fun p : ℝ × Sph d => cut β φ e p.1 p.2 := by
  have := isProbabilityMeasure_uniformSphere (d := d) (by omega)
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => Eventually.of_forall fun y => ?_) (integrable_const _) ?_
  · exact (Measurable.ite (measurableSet_le_level e p.1) (hφ.mul (continuous_kern_sph β _).measurable)
      measurable_const).aestronglyMeasurable
  · have h1 := abs_nonneg (φ y)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kern_pos _ _ _)]
      exact (mul_le_of_le_one_right h1 (kern_le_one hβ (norm_sph _) (norm_sph _))).trans (hM y)
    · rw [norm_zero]
      exact h1.trans (hM y)
  · filter_upwards [ae_ne_level hd he p₀.1] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have h1 : ∀ᶠ p : ℝ × Sph d in 𝓝 p₀, inner ℝ e (y : Vec d) < p.1 :=
        continuous_fst.continuousAt.eventually (lt_mem_nhds h)
      have h2 : Tendsto (fun p : ℝ × Sph d => φ y * kern β (p.2 : Vec d) y) (𝓝 p₀) (𝓝 (φ y * kern β (p₀.2 : Vec d) y)) := by
        refine Continuous.tendsto (f := fun p : ℝ × Sph d => φ y * kern β (p.2 : Vec d) y) ?_ p₀
        unfold kern
        fun_prop
      rw [ite_eq_left h.le]
      refine h2.congr' ?_
      filter_upwards [h1] with p hp
      rw [ite_eq_left hp.le]
    · have h1 : ∀ᶠ p : ℝ × Sph d in 𝓝 p₀, p.1 < inner ℝ e (y : Vec d) :=
        continuous_fst.continuousAt.eventually (gt_mem_nhds h)
      rw [ite_eq_right (not_le.2 h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with p hp
      rw [ite_eq_right (not_le.2 hp)]

theorem measure_band_rot (L : Vec d ≃ₗᵢ[ℝ] Vec d) (e : Vec d) (a b : ℝ) :
    uniformSphere d {y | a < inner ℝ (L e) (y : Vec d) ∧ inner ℝ (L e) (y : Vec d) ≤ b}
      = uniformSphere d {y | a < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ b} := by
  have hc : Continuous fun v : Vec d => (inner ℝ (L e) v : ℝ) := by fun_prop
  have hs : MeasurableSet {v : Vec d | a < inner ℝ (L e) v ∧ inner ℝ (L e) v ≤ b} :=
    (isOpen_lt continuous_const hc).measurableSet.inter (isClosed_le hc continuous_const).measurableSet
  have h := uniformSphere_rotation L hs
  simp only [Set.mem_ofPred_eq, LinearIsometryEquiv.inner_map_map] at h
  exact h.symm

/-- The statement `s(δ) → 0` in the proof of Lemma 1. -/
theorem exists_band (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Vec d, ‖e‖ = 1 → ∀ a,
      (uniformSphere d).real {y | a < inner ℝ e (y : Vec d) ∧ inner ℝ e (y : Vec d) ≤ a + δ} ≤ η := by
  have := isProbabilityMeasure_uniformSphere (d := d) (by omega)
  obtain ⟨e₀, he₀⟩ := exists_unit (d := d) (by omega)
  let F : ℝ → ℝ := fun t => cut 0 (fun _ => 1) e₀ t e₀
  have hF : ∀ t, F t = (uniformSphere d).real {y : Sph d | inner ℝ e₀ (y : Vec d) ≤ t} := fun t => by
    rw [← integral_indicator_one (measurableSet_le_level e₀ t)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Set.indicator_apply, kern]
  have hc : Continuous F := (continuous_cut hd le_rfl he₀ measurable_const (M := 1) (by simp)).comp
    (f := fun t : ℝ => (t, (⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩ : Sph d))) (by fun_prop)
  obtain ⟨δ₀, hδ₀, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-2 : ℝ) 2) hc.continuousOn) η hη
  refine ⟨min (δ₀ / 2) 1, by positivity, fun e he a => ?_⟩
  set δ := min (δ₀ / 2) 1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨L, hL⟩ := exists_isometry (he₀.trans he.symm)
  rw [Measure.real, ← hL, measure_band_rot, ← Measure.real]
  by_cases ha : a ∈ Set.Icc (-2 : ℝ) 1
  · have h1 := h (a + δ) ⟨by linarith [ha.1], by linarith [ha.2]⟩ a ⟨ha.1, by linarith [ha.2]⟩ (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
      exact hδ2)
    rw [Real.dist_eq, hF, hF] at h1
    have h2 : {y : Sph d | a < inner ℝ e₀ (y : Vec d) ∧ inner ℝ e₀ (y : Vec d) ≤ a + δ}
        = {y : Sph d | inner ℝ e₀ (y : Vec d) ≤ a + δ} \ {y : Sph d | inner ℝ e₀ (y : Vec d) ≤ a} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      exact and_comm
    have h3 : {y : Sph d | inner ℝ e₀ (y : Vec d) ≤ a} ⊆ {y : Sph d | inner ℝ e₀ (y : Vec d) ≤ a + δ} := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith
    rw [h2, measureReal_sdiff h3 (measurableSet_le_level e₀ a)]
    exact (le_abs_self _).trans h1.le
  · have h2 : {y : Sph d | a < inner ℝ e₀ (y : Vec d) ∧ inner ℝ e₀ (y : Vec d) ≤ a + δ} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ha ?_
      have h3 := abs_le.1 (abs_inner_le_one he₀ (norm_sph y))
      simp only [Set.mem_ofPred_eq] at hy
      exact ⟨by linarith [hy.2, h3.1], by linarith [hy.1, h3.2]⟩
    rw [h2, measureReal_empty]
    exact hη.le

end CausalMaskSeparateQueriesBeatSharedOnes
