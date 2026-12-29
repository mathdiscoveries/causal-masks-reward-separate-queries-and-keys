/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.SphereLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Area on the sphere and coordinates along a unit vector

Let `n ≥ 0` and let `L` be a linear isometry of `ℝ^{n+1}` that sends the first basis vector to `x`. Then
`emb L h u = L (h, u)` writes a point of `ℝ^{n+1}` by its coordinate `h` along `x` and its other coordinates `u ∈ ℝ^n`,
and this preserves volume. The main result: let `U` be a measurable set in the open unit ball of `ℝ^n`, and let `A` be a
measurable set on the unit sphere that contains `emb L (√(1 - |u|²)) u` for all `u ∈ U`. Then the surface area of `A` is
at least the volume of `U`. The written proof uses that the orthogonal projection does not increase area; here the area is
`n + 1` times the volume of the cone over `A`, and the volumes are compared on lines parallel to `x`.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise ENNReal NNReal

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {n : ℕ}

/-- The point with the coordinate `h` along `L e_0` and the other coordinates `u`. -/
def emb (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) (h : ℝ) (u : Vec n) : Vec (n + 1) :=
  L (WithLp.toLp 2 (Fin.cons h (WithLp.ofLp u) : Fin (n + 1) → ℝ))

/-- The other coordinates `u` of a point. -/
def coords (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) : Vec (n + 1) →ₗ[ℝ] Vec n where
  toFun p := WithLp.toLp 2 fun i => (L.symm p) i.succ
  map_add' p q := by
    ext i
    simp
  map_smul' c p := by
    ext i
    simp

theorem continuous_coords (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) : Continuous (coords L) :=
  LinearMap.continuous_of_finiteDimensional _

theorem inner_emb (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) (h h' : ℝ) (u u' : Vec n) :
    inner ℝ (emb L h u) (emb L h' u') = h * h' + inner ℝ u u' := by
  rw [emb, emb, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  simp [mul_comm]

theorem norm_emb_sq (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) (h : ℝ) (u : Vec n) :
    ‖emb L h u‖ ^ 2 = h ^ 2 + ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb, real_inner_self_eq_norm_sq]
  ring

theorem coords_emb (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) (h : ℝ) (u : Vec n) : coords L (emb L h u) = u := by
  ext i
  simp [coords, emb]

theorem emb_coords {L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)} {x : Vec (n + 1)} (hL : L (EuclideanSpace.single 0 1) = x)
    (p : Vec (n + 1)) : emb L (inner ℝ x p) (coords L p) = p := by
  have h1 : inner ℝ x p = (L.symm p) 0 := by
    rw [← hL, ← L.symm.inner_map_map, L.symm_apply_apply, EuclideanSpace.inner_single_left]
    simp
  rw [emb, ← L.symm.injective.eq_iff, L.symm_apply_apply, h1]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [coords]

theorem emb_one_zero {L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)} {x : Vec (n + 1)}
    (hL : L (EuclideanSpace.single 0 1) = x) : emb L 1 0 = x := by
  rw [← hL, emb]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem emb_add_smul (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) (a b h h' : ℝ) (u u' : Vec n) :
    a • emb L h u + b • emb L h' u' = emb L (a * h + b * h') (a • u + b • u') := by
  rw [emb, emb, emb, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem measurePreserving_emb (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) :
    MeasurePreserving (fun p : ℝ × Vec n => emb L p.1 p.2) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (Prod.map id (WithLp.ofLp : Vec n → Fin n → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Vec n))) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin (n + 1))
  have h4 : (fun p : ℝ × Vec n => emb L p.1 p.2) = ((L ∘ WithLp.toLp 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm) ∘ Prod.map id WithLp.ofLp := by
    funext p
    simp only [Function.comp_apply, emb]
    congr 2
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove]
    · simp [MeasurableEquiv.piFinSuccAbove]
  rw [h4]
  exact ((L.measurePreserving.comp h3).comp h2).comp h1

theorem volume_eq_emb (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) {A : Set (Vec (n + 1))} (hA : MeasurableSet A) :
    volume A = (volume.prod volume) {p : ℝ × Vec n | emb L p.1 p.2 ∈ A} :=
  ((measurePreserving_emb L).measure_preimage hA.nullMeasurableSet).symm

/-- A map of the line that does not increase distances on `s` does not increase the length of `s`. -/
theorem volume_image_le {f : ℝ → ℝ} {s : Set ℝ} (hf : LipschitzOnWith 1 f s) : volume (f '' s) ≤ volume s := by
  have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at h
  simpa using h

theorem lipschitz_sqrt (a : ℝ) : LipschitzWith 1 fun h : ℝ => √(h ^ 2 + a ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun h h' => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← Complex.norm_add_mul_I, ← Complex.norm_add_mul_I]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem lintegral_pow_Ioo (n : ℕ) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ n) = ((n : ℝ≥0∞) + 1)⁻¹ := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ n) (Set.Ioo 0 1) :=
    ((continuous_pow n).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
    pow_nonneg hr.1.le n), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have h2 : ((1 : ℝ) ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by simp
  rw [h2, ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  exact_mod_cast ENNReal.ofReal_natCast (n + 1)

/-- Replaces the projection argument at the end of Step 8 (c). -/
theorem volume_le_toSphere (L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)) {U : Set (Vec n)} (hU : MeasurableSet U)
    (hU1 : ∀ u ∈ U, ‖u‖ < 1) {A : Set (Sph (n + 1))} (hA : MeasurableSet A)
    (hUA : ∀ u ∈ U, ∃ y ∈ A, (y : Vec (n + 1)) = emb L √(1 - ‖u‖ ^ 2) u) :
    volume U ≤ (volume : Measure (Vec (n + 1))).toSphere A := by
  let S : Set (ℝ × Vec n) :=
    {p | 0 < p.1 ∧ √(p.1 ^ 2 + ‖p.2‖ ^ 2) < 1 ∧ (√(p.1 ^ 2 + ‖p.2‖ ^ 2))⁻¹ • p.2 ∈ U}
  let W : Set (ℝ × Vec n) := {p | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ U}
  have hr : Measurable fun p : ℝ × Vec n => √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt hr measurable_const).inter ((hr.inv.smul measurable_snd) hU))
  have hW : MeasurableSet W := (measurable_fst measurableSet_Ioo).inter
    ((measurable_fst.inv.smul measurable_snd) hU)
  -- the cone over `A` contains the image of `S`
  have h1 : (volume.prod volume) S ≤ volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A : Set (Vec (n + 1)))) := by
    refine le_trans (measure_mono fun p hp => ?_) ((measurePreserving_emb L).measure_preimage_le _)
    obtain ⟨hp1, hp2, hp3⟩ := hp
    set r := √(p.1 ^ 2 + ‖p.2‖ ^ 2) with hrdef
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨y, hy, hyu⟩ := hUA _ hp3
    refine Set.mem_smul.2 ⟨r, ⟨hr0, hp2⟩, y, ⟨y, hy, rfl⟩, ?_⟩
    have h2 : √(1 - ‖r⁻¹ • p.2‖ ^ 2) = r⁻¹ * p.1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
      linarith
    rw [hyu, h2]
    have h3 := emb_add_smul L r 0 (r⁻¹ * p.1) 0 (r⁻¹ • p.2) 0
    rw [zero_smul, add_zero, zero_mul, add_zero, smul_zero, add_zero, smul_smul, mul_inv_cancel_left₀ hr0.ne',
      mul_inv_cancel₀ hr0.ne', one_smul] at h3
    exact h3
  -- comparison on the lines parallel to `x`
  have h2 : (volume.prod volume) W ≤ (volume.prod volume) S := by
    rw [Measure.prod_apply_symm hW, Measure.prod_apply_symm hS]
    refine lintegral_mono fun u => ?_
    refine le_trans (measure_mono ?_) (volume_image_le ((lipschitz_sqrt ‖u‖).lipschitzOnWith
      (s := (fun h => (h, u)) ⁻¹' S)))
    rintro r ⟨⟨hr0, hr1⟩, hrU⟩
    simp only at hr0 hr1 hrU
    have h3 := hU1 _ hrU
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_one] at h3
    have h4 : 0 < r ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have h5 : √(√(r ^ 2 - ‖u‖ ^ 2) ^ 2 + ‖u‖ ^ 2) = r := by
      rw [Real.sq_sqrt h4.le, sub_add_cancel, Real.sqrt_sq hr0.le]
    refine ⟨√(r ^ 2 - ‖u‖ ^ 2), ⟨Real.sqrt_pos.2 h4, ?_, ?_⟩, h5⟩
    · simp only
      rw [h5]
      exact hr1
    · simp only
      rw [h5]
      exact hrU
  -- the volume of `W`
  have h3 : (volume.prod volume) W = ((n : ℝ≥0∞) + 1)⁻¹ * volume U := by
    rw [Measure.prod_apply hW, ← lintegral_pow_Ioo, ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hr]
      have h4 : Prod.mk r ⁻¹' W = (fun u : Vec n => r⁻¹ • u) ⁻¹' U := by
        ext u
        simp only [W, Set.mem_preimage, Set.mem_ofPred_eq]
        exact and_iff_right hr
      rw [h4, Measure.addHaar_preimage_smul _ (inv_ne_zero hr.1.ne'), finrank_euclideanSpace, Fintype.card_fin,
        inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.1.le n)]
    · rw [Set.indicator_of_notMem hr]
      have h4 : Prod.mk r ⁻¹' W = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hr hu.1
      rw [h4, measure_empty]
  rw [Measure.toSphere_apply' _ hA, finrank_euclideanSpace, Fintype.card_fin]
  have h4 := (h3.symm.trans_le h2).trans h1
  have h5 : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
  have h6 : ((n : ℝ≥0∞) + 1) ≠ ∞ := by finiteness
  calc volume U = ((n : ℝ≥0∞) + 1) * (((n : ℝ≥0∞) + 1)⁻¹ * volume U) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h5 h6, one_mul]
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_right h4 _

end CausalMaskSeparateQueriesBeatSharedOnes
