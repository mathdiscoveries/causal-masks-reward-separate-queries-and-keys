/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# John's theorem for symmetric convex bodies

Let `n ≥ 1` and let `K` be a compact convex set in `ℝ^n` with `K = -K` that contains a ball about `0`. Then there is
an invertible linear map `T` that sends the unit ball `B` into `K` and for which `K` lies in `√n · T B`. The proof
takes a `T` with the largest `|det T|` among the linear maps with `T B ⊆ K`. If some point `x` of `T⁻¹ K` had norm
above `√n`, then a map that stretches `B` along `x` and shrinks it a little across `x` would still send `B` into
`T⁻¹ K`, and its determinant would exceed `1`. The file ends with the lower bound `n^{-n/2} |B|²` for the product of
the volumes of `K` and of its polar body, which Step 8 (e) of the written proof takes from John's theorem.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The linear map with the factor `a` along the unit vector `e` and the factor `b` across it. -/
noncomputable def stretch (a b : ℝ) (e : 𝔼 n) : (𝔼 n) →L[ℝ] (𝔼 n) :=
  b • ContinuousLinearMap.id ℝ (𝔼 n) + (a - b) • (innerSL ℝ e).smulRight e

theorem stretch_apply (a b : ℝ) (e u : 𝔼 n) : stretch a b e u = b • u + ((a - b) * inner ℝ e u) • e := by
  simp [stretch, smul_smul]

theorem det_stretch {a b : ℝ} (hb : b ≠ 0) {e : 𝔼 n} (he : ‖e‖ = 1) :
    (stretch a b e).det = b ^ n * (a / b) := by
  have h1 : ((stretch a b e : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n))
      = b • LinearMap.transvection (((a - b) / b) • (innerSL ℝ e : (𝔼 n) →L[ℝ] ℝ).toLinearMap) e := by
    ext1 u
    simp only [ContinuousLinearMap.coe_coe, stretch_apply, LinearMap.smul_apply, LinearMap.transvection.apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_add, smul_smul, smul_eq_mul]
    congr 2
    field_simp
  rw [ContinuousLinearMap.det, h1, LinearMap.det_smul, LinearMap.transvection.det, finrank_euclideanSpace,
    Fintype.card_fin]
  congr 1
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq, he]
  field_simp
  ring

/-- The numbers `a` and `b` of the stretching map, for a point at the distance `r > √n`. -/
theorem exists_stretch_factors (p : ℕ) {r : ℝ} (hr : ((p + 1 : ℕ) : ℝ) < r ^ 2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ^ 2 ≤ 1 ∧ a ^ 2 < r ^ 2 ∧ a ^ 2 = r ^ 2 - b ^ 2 * (r ^ 2 - 1) ∧
      1 < b ^ (p + 1) * (a / b) := by
  push_cast at hr
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  set q := r ^ 2 - 1 with hq
  have hpq : (p : ℝ) < q := by linarith
  have hq0 : 0 < q := by linarith
  have hpq0 : 0 ≤ (p : ℝ) * q := mul_nonneg hp hq0.le
  set D := 2 * (p * q) + 2 * q + 2 with hD
  have hD0 : 0 < D := by positivity
  set δ := (q - p) / D with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hD0
  have hδD : δ * D = q - p := div_mul_cancel₀ _ hD0.ne'
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one hD0]
    linarith
  have ha0 : 0 < 1 + δ * q := by positivity
  have hb0 : 0 < 1 - δ := by linarith
  have hsa := Real.sq_sqrt ha0.le
  have hsb := Real.sq_sqrt hb0.le
  refine ⟨√(1 + δ * q), √(1 - δ), Real.sqrt_pos.2 ha0, Real.sqrt_pos.2 hb0, by rw [hsb]; linarith, ?_, ?_, ?_⟩
  · rw [hsa]
    nlinarith
  · rw [hsa, hsb]
    linear_combination hq
  · have h1 : √(1 - δ) ^ (p + 1) * (√(1 + δ * q) / √(1 - δ)) = √(1 - δ) ^ p * √(1 + δ * q) := by
      have := (Real.sqrt_pos.2 hb0).ne'
      field_simp
      ring
    rw [h1]
    have h2 : 0 ≤ √(1 - δ) ^ p * √(1 + δ * q) := by positivity
    refine (one_lt_sq_iff₀ h2).1 ?_
    rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, hsa, hsb]
    have h3 : 1 - p * δ ≤ (1 - δ) ^ p := by
      have := one_add_mul_le_pow (a := -δ) (by linarith) p
      calc 1 - p * δ = 1 + p * -δ := by ring
        _ ≤ (1 + -δ) ^ p := this
        _ = _ := by ring
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h3 ha0.le)
    have h4 : p * q * δ < q - p := by
      have : p * q * δ < D * δ := mul_lt_mul_of_pos_right (by linarith) hδ0
      linarith [mul_comm D δ]
    nlinarith [mul_pos hδ0 (sub_pos.2 h4)]

/-- The stretched ball stays inside the convex hull of the ball and the two points `±x`. -/
theorem stretch_mem {a b r : ℝ} (ha : 0 < a) (hr : 1 < r) (hb1 : b ^ 2 ≤ 1) (har : a ^ 2 < r ^ 2)
    (hab : a ^ 2 = r ^ 2 - b ^ 2 * (r ^ 2 - 1)) {e u : 𝔼 n} (he : ‖e‖ = 1) (hu : ‖u‖ ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ s : 𝔼 n, ‖s‖ ≤ 1 ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      stretch a b e u = l • (t • r • e) + (1 - l) • s := by
  set c := inner ℝ e u with hc
  have hc1 : |c| ≤ 1 := (abs_real_inner_le_norm e u).trans (by rw [he, one_mul]; exact hu)
  have hq : 0 < r ^ 2 - 1 := by nlinarith
  have har' : a < r := lt_of_pow_lt_pow_left₀ 2 (by linarith) har
  have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  have hc2 : |c| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg c) hc1
  have hnorm : ∀ z : ℝ, ‖b • u + z • e‖ ^ 2 ≤ b ^ 2 * (1 - c ^ 2) + (b * c + z) ^ 2 := fun z => by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, he, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, real_inner_comm, ← hc]
    nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg b)]
  by_cases h : a * |c| * r ≤ 1
  · refine ⟨0, le_rfl, zero_le_one, stretch a b e u, ?_, 1, Or.inl rfl, by simp⟩
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [stretch_apply]
    refine (hnorm _).trans ?_
    have h1 : b * c + (a - b) * c = a * c := by ring
    rw [h1, mul_pow, ← sq_abs c]
    have h2 : 1 ≤ a ^ 2 := by nlinarith
    have h3 : r ^ 2 * |c| ^ 2 ≤ 1 := by
      have h4 : 0 ≤ a * |c| * r := by positivity
      have h5 : (a * |c| * r) ^ 2 ≤ 1 := pow_le_one₀ h4 h
      have h6 : 0 ≤ r ^ 2 * |c| ^ 2 := by positivity
      nlinarith
    rw [hab]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hb1)]
  · push Not at h
    set A := a * |c| with hA
    set l := (A * r - 1) / (r ^ 2 - 1) with hl
    have hlq : l * (r ^ 2 - 1) = A * r - 1 := div_mul_cancel₀ _ hq.ne'
    have hAr : A < r := (mul_le_of_le_one_right ha.le hc1).trans_lt har'
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hq.le
    have hl1 : l < 1 := by
      rw [hl, div_lt_one hq]
      nlinarith
    obtain ⟨t, ht, htc⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ c = t * |c| := by
      rcases abs_cases c with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨1, Or.inl rfl, by rw [h1, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨l, hl0, hl1.le, (1 - l)⁻¹ • (stretch a b e u - l • (t • r • e)), ?_, t, ht, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_le_iff₀ (by linarith), mul_one]
      refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
      have h1 : stretch a b e u - l • (t • r • e) = b • u + ((a - b) * c - l * t * r) • e := by
        rw [stretch_apply]
        module
      rw [h1]
      refine (hnorm _).trans ?_
      have h2 : b * c + ((a - b) * c - l * t * r) = t * (A - l * r) := by
        rw [hA]
        linear_combination a * htc
      rw [h2, mul_pow, ht2, one_mul, ← sq_abs c]
      have h3 : (r ^ 2 - 1) * ((1 - l) ^ 2 - (A - l * r) ^ 2) = (r - A) ^ 2 := by
        linear_combination (2 * (A * r - 1) - l * (r ^ 2 - 1) - (A * r - 1)) * hlq
      have h4 : (r - A) ^ 2 - (r ^ 2 - 1) * (b ^ 2 * (1 - |c| ^ 2)) = (r * |c| - a) ^ 2 := by
        rw [hA]
        linear_combination (|c| ^ 2 - 1) * hab
      have h5 : 0 ≤ (r ^ 2 - 1) * ((1 - l) ^ 2 - (A - l * r) ^ 2 - b ^ 2 * (1 - |c| ^ 2)) := by
        have := sq_nonneg (r * |c| - a)
        linarith
      have h6 := nonneg_of_mul_nonneg_right h5 hq
      linarith
    · rw [smul_smul (1 - l), mul_inv_cancel₀ (by linarith), one_smul]
      abel

/-- John's theorem for a symmetric convex body. -/
theorem exists_john (hn : 1 ≤ n) {K : Set (𝔼 n)} (hc : Convex ℝ K) (hk : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.closedBall 0 ρ ⊆ K) :
    ∃ T : (𝔼 n) →L[ℝ] (𝔼 n), T.det ≠ 0 ∧ (∀ u, ‖u‖ ≤ 1 → T u ∈ K) ∧ ∀ y ∈ K, ∃ u, ‖u‖ ≤ √n ∧ T u = y := by
  let 𝒯 : Set ((𝔼 n) →L[ℝ] (𝔼 n)) := {T | ∀ u, ‖u‖ ≤ 1 → T u ∈ K}
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  have h0K : (0 : 𝔼 n) ∈ K := hball (Metric.mem_closedBall_self hρ.le)
  have hR0 : 0 ≤ R := by simpa using hR h0K
  have hclosed : IsClosed 𝒯 := by
    have : 𝒯 = ⋂ u : 𝔼 n, ⋂ _ : ‖u‖ ≤ 1, {T | T u ∈ K} := by
      ext T
      simp [𝒯]
    rw [this]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      hk.isClosed.preimage (ContinuousLinearMap.apply ℝ (𝔼 n) u).continuous
  have hbdd : Bornology.IsBounded 𝒯 := by
    refine (Metric.isBounded_closedBall (x := (0 : (𝔼 n) →L[ℝ] (𝔼 n))) (r := R)).subset fun T hT => ?_
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hR0 fun u hu => ?_
    simpa using hR (hT u hu.le)
  have : ProperSpace ((𝔼 n) →L[ℝ] (𝔼 n)) := FiniteDimensional.proper ℝ _
  have hcomp : IsCompact 𝒯 := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hρT : ρ • ContinuousLinearMap.id ℝ (𝔼 n) ∈ 𝒯 := fun u hu => hball (by
    rw [mem_closedBall_zero_iff]
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hu)
  obtain ⟨T, hT, hmax⟩ := hcomp.exists_isMaxOn ⟨_, hρT⟩
    (ContinuousLinearMap.continuous_det.abs.continuousOn (s := 𝒯))
  have hdet : T.det ≠ 0 := by
    have h1 := hmax hρT
    have h2 : (ρ • ContinuousLinearMap.id ℝ (𝔼 n)).det = ρ ^ n := by
      simp [ContinuousLinearMap.det, LinearMap.det_smul]
    simp only [Set.mem_ofPred_eq, h2] at h1
    intro h3
    rw [h3, abs_zero] at h1
    have : 0 < |ρ ^ n| := by positivity
    linarith
  refine ⟨T, hdet, hT, fun y hy => ?_⟩
  let e := T.toContinuousLinearEquivOfDetNeZero hdet
  have heT : ∀ u, e u = T u := fun u => T.toContinuousLinearEquivOfDetNeZero_apply hdet u
  refine ⟨e.symm y, ?_, by rw [← heT, e.apply_symm_apply]⟩
  by_contra hlt
  push Not at hlt
  set x := e.symm y with hx
  have hxT : T x = y := by rw [← heT, e.apply_symm_apply]
  set r := ‖x‖ with hr
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hr2 : ((p + 1 : ℕ) : ℝ) < r ^ 2 := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p + 1))
    have h2 := Real.sqrt_nonneg ((p + 1 : ℕ) : ℝ)
    nlinarith
  have hr1 : 1 < r := by
    have h1 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast at hr2
    nlinarith [norm_nonneg x]
  obtain ⟨a, b, ha, hb, hb1, har, hab, hgt⟩ := exists_stretch_factors p hr2
  set v := r⁻¹ • x with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  have hrv : r • v = x := by rw [hv, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have hmem : T.comp (stretch a b v) ∈ 𝒯 := fun u hu => by
    obtain ⟨l, hl0, hl1, s, hs1, t, ht, hst⟩ := stretch_mem ha hr1 hb1 har hab hv1 hu
    rw [ContinuousLinearMap.comp_apply, hst, hrv, map_add, map_smul, map_smul, map_smul, hxT]
    refine hc ?_ (hT s hs1) hl0 (by linarith) (by ring)
    rcases ht with rfl | rfl
    · rwa [one_smul]
    · rw [neg_one_smul]
      exact hs y hy
  have h1 := hmax hmem
  have h2 : (T.comp (stretch a b v)).det = T.det * (b ^ (p + 1) * (a / b)) := by
    rw [← det_stretch hb.ne' hv1]
    exact LinearMap.det_comp _ _
  simp only [Set.mem_ofPred_eq, h2, abs_mul] at h1
  have h3 : 0 < |T.det| := abs_pos.2 hdet
  have h4 : 1 < |b ^ (p + 1)| * |a / b| := by
    rw [← abs_mul]
    exact hgt.trans_le (le_abs_self _)
  nlinarith

theorem det_adjoint (T : (𝔼 n) →L[ℝ] (𝔼 n)) : (ContinuousLinearMap.adjoint T).det = T.det := by
  have h := LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ)
    (T : (𝔼 n) →ₗ[ℝ] (𝔼 n))
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at h1
  exact h1

/-- The product of volumes in Step 8 (e) of the written proof. -/
theorem volume_mul_polar (hn : 1 ≤ n) {K : Set (𝔼 n)} (hc : Convex ℝ K) (hk : IsCompact K)
    (hs : ∀ x ∈ K, -x ∈ K) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.closedBall 0 ρ ⊆ K) :
    ENNReal.ofReal ((n : ℝ) ^ (-((n : ℝ) / 2))) * volume (Metric.ball (0 : 𝔼 n) 1) ^ 2
      ≤ volume K * volume {v : 𝔼 n | ∀ k ∈ K, inner ℝ k v ≤ 1} := by
  obtain ⟨T, hdet, hT1, hT2⟩ := exists_john hn hc hk hs hρ hball
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdet' : (ContinuousLinearMap.adjoint T).det ≠ 0 := by rwa [det_adjoint]
  have h1 : ENNReal.ofReal |T.det| * volume (Metric.ball (0 : 𝔼 n) 1) ≤ volume K := by
    rw [← Measure.addHaar_image_continuousLinearMap]
    refine measure_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hT1 u (mem_ball_zero_iff.1 hu).le
  have h2 : ENNReal.ofReal |T.det⁻¹| * (ENNReal.ofReal ((n : ℝ) ^ (-((n : ℝ) / 2)))
      * volume (Metric.ball (0 : 𝔼 n) 1)) ≤ volume {v : 𝔼 n | ∀ k ∈ K, inner ℝ k v ≤ 1} := by
    have h3 : volume (Metric.ball (0 : 𝔼 n) (√n)⁻¹)
        = ENNReal.ofReal ((n : ℝ) ^ (-((n : ℝ) / 2))) * volume (Metric.ball (0 : 𝔼 n) 1) := by
      rw [Measure.addHaar_ball volume 0 (by positivity), finrank_euclideanSpace, Fintype.card_fin, inv_pow]
      congr 3
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
      congr 1
      ring
    rw [← h3, ← det_adjoint T, ← Measure.addHaar_preimage_continuousLinearMap volume hdet']
    refine measure_mono fun v hv k hkK => ?_
    obtain ⟨u, hu, rfl⟩ := hT2 k hkK
    rw [Set.mem_preimage, mem_ball_zero_iff] at hv
    rw [← ContinuousLinearMap.adjoint_inner_right]
    calc _ ≤ ‖u‖ * ‖ContinuousLinearMap.adjoint T v‖ := real_inner_le_norm _ _
      _ ≤ √n * (√n)⁻¹ := mul_le_mul hu hv.le (norm_nonneg _) hsn.le
      _ = 1 := mul_inv_cancel₀ hsn.ne'
  refine le_trans (le_of_eq ?_) (mul_le_mul' h1 h2)
  have h4 : ENNReal.ofReal |T.det| * ENNReal.ofReal |T.det⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hdet, abs_one, ENNReal.ofReal_one]
  calc _ = 1 * (ENNReal.ofReal ((n : ℝ) ^ (-((n : ℝ) / 2))) * volume (Metric.ball (0 : 𝔼 n) 1) ^ 2) := (one_mul _).symm
    _ = _ := by
      rw [← h4]
      ring

end CausalMaskSeparateQueriesBeatSharedOnes
