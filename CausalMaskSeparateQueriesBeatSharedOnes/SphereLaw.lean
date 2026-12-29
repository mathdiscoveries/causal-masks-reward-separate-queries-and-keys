/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The uniform measure on the sphere

Rotations preserve the uniform measure, so the average of `f ⟨x, y⟩` over a uniform unit vector `y` is the same for all
unit vectors `x`. For `d ≥ 2` the unit vectors `y` with `⟨y, e⟩ = a` have measure `0`, for every unit vector `e` and
every real `a`. The kernel `K(x, y) = e^{β(⟨x, y⟩ - 1)}` has the integral `1/C` in `y`, for `d ≥ 1` and every unit
vector `x`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-- The unit sphere of `ℝ^d` as a type. -/
abbrev Sph (d : ℕ) : Type := Metric.sphere (0 : Vec d) 1

variable {d : ℕ} {β : ℝ}

theorem norm_sph (y : Sph d) : ‖(y : Vec d)‖ = 1 := by simp

/-! ## Rotations -/

/-- A linear isometry `L` of `ℝ^d`, acting on the unit sphere. -/
def rot (L : Vec d ≃ₗᵢ[ℝ] Vec d) : Sph d ≃ₜ Sph d where
  toFun y := ⟨L y, mem_sphere_zero_iff_norm.2 ((L.norm_map y).trans (norm_sph y))⟩
  invFun y := ⟨L.symm y, mem_sphere_zero_iff_norm.2 ((L.symm.norm_map y).trans (norm_sph y))⟩
  left_inv y := Subtype.ext (L.symm_apply_apply y)
  right_inv y := Subtype.ext (L.apply_symm_apply y)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_rot (L : Vec d ≃ₗᵢ[ℝ] Vec d) (y : Sph d) : (rot L y : Vec d) = L y := rfl

theorem measurePreserving_rot (L : Vec d ≃ₗᵢ[ℝ] Vec d) :
    MeasurePreserving (rot L) (uniformSphere d) (uniformSphere d) := by
  refine ⟨(rot L).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (rot L).continuous.measurable hs]
  have h := uniformSphere_rotation L
    ((MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).measurableSet_image.2 hs)
  have h1 : {x : Sph d | L (x : Vec d) ∈ Subtype.val '' s} = rot L ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h3 : y = rot L x := Subtype.ext hyx
      rw [Set.mem_preimage, ← h3]
      exact hy
    · exact fun hx => ⟨rot L x, hx, rfl⟩
  have h2 : {x : Sph d | (x : Vec d) ∈ Subtype.val '' s} = s := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [h1, h2] at h

theorem integral_rot (L : Vec d ≃ₗᵢ[ℝ] Vec d) (f : Sph d → ℝ) :
    ∫ y, f (rot L y) ∂uniformSphere d = ∫ y, f y ∂uniformSphere d :=
  (measurePreserving_rot L).integral_comp (rot L).measurableEmbedding f

theorem exists_isometry {x x' : Vec d} (h : ‖x‖ = ‖x'‖) : ∃ L : Vec d ≃ₗᵢ[ℝ] Vec d, L x = x' :=
  ⟨_, Submodule.reflection_sub h⟩

theorem integral_inner_eq (f : ℝ → ℝ) {x x' : Vec d} (h : ‖x‖ = ‖x'‖) :
    ∫ y : Sph d, f (inner ℝ x (y : Vec d)) ∂uniformSphere d
      = ∫ y : Sph d, f (inner ℝ x' (y : Vec d)) ∂uniformSphere d := by
  obtain ⟨L, rfl⟩ := exists_isometry h
  rw [← integral_rot L fun y : Sph d => f (inner ℝ (L x) (y : Vec d))]
  simp only [coe_rot, L.inner_map_map]

theorem sphereMean_eq_Phi (hd : 1 ≤ d) (β : ℝ) {x : Vec d} (hx : ‖x‖ = 1) : sphereMean β x = Phi d β := by
  have := isProbabilityMeasure_uniformSphere hd
  have h : ∀ x' : Sph d, sphereMean β (x' : Vec d) = sphereMean β x := fun x' =>
    integral_inner_eq (fun s => Real.exp (β * s)) (by simp [hx])
  rw [Phi, integral_congr_ae (Eventually.of_forall h)]
  simp

/-! ## The kernel `K` -/

/-- The kernel `K(x, y) = e^{β(⟨x, y⟩ - 1)}` of the written proof. -/
def kern (β : ℝ) (x y : Vec d) : ℝ := Real.exp (β * (inner ℝ x y - 1))

theorem kern_pos (β : ℝ) (x y : Vec d) : 0 < kern β x y := Real.exp_pos _

theorem kern_comm (β : ℝ) (x y : Vec d) : kern β x y = kern β y x := by
  rw [kern, real_inner_comm, kern]

theorem kern_self (β : ℝ) {x : Vec d} (hx : ‖x‖ = 1) : kern β x x = 1 := by
  simp [kern, hx]

theorem inner_le_one {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : inner ℝ x y ≤ 1 :=
  (abs_le.1 (abs_inner_le_one hx hy)).2

theorem kern_le_one (hβ : 0 ≤ β) {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : kern β x y ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.2 (inner_le_one hx hy)))

@[fun_prop]
theorem continuous_kern (β : ℝ) : Continuous fun p : Vec d × Vec d => kern β p.1 p.2 := by
  unfold kern
  fun_prop

theorem continuous_kern_sph (β : ℝ) (x : Vec d) : Continuous fun y : Sph d => kern β x y := by
  unfold kern
  fun_prop

/-- Equation (0.1) of the written proof, for the kernel. -/
theorem kern_eq_dist (β : ℝ) {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    kern β x y = Real.exp (-(β * ‖x - y‖ ^ 2 / 2)) := by
  rw [kern, norm_sub_sq_real, hx, hy]
  ring_nf

theorem Phi_pos (hd : 1 ≤ d) (hβ : 0 ≤ β) : 0 < Phi d β := (Real.exp_pos _).trans_le (Phi_mem hd hβ).1

theorem capacityConst_pos (hd : 1 ≤ d) (hβ : 0 ≤ β) : 0 < capacityConst d β :=
  div_pos (Real.exp_pos _) (Phi_pos hd hβ)

theorem integral_kern (hd : 1 ≤ d) (β : ℝ) {x : Vec d} (hx : ‖x‖ = 1) :
    ∫ y : Sph d, kern β x y ∂uniformSphere d = 1 / capacityConst d β := by
  have h : ∀ y : Sph d, kern β x y = Real.exp (-β) * Real.exp (β * inner ℝ x (y : Vec d)) := fun y => by
    rw [kern, ← Real.exp_add]
    ring_nf
  simp only [h]
  rw [integral_const_mul]
  change Real.exp (-β) * sphereMean β x = _
  rw [sphereMean_eq_Phi hd β hx, capacityConst, Real.exp_neg, one_div_div]
  ring

/-! ## Level sets of the latitude -/

/-- The part of a level cone off its axis has disjoint translates along the axis. -/
theorem volume_cone_diff {e : Vec d} (he : ‖e‖ = 1) (a : ℝ) :
    (volume : Measure (Vec d)) {v | inner ℝ v e = a * ‖v‖ ∧ v ≠ (inner ℝ v e : ℝ) • e} = 0 := by
  have hm : MeasurableSet {v : Vec d | inner ℝ v e = a * ‖v‖ ∧ v ≠ (inner ℝ v e : ℝ) • e} := by
    refine (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter ?_
    exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc : Function.Injective c := fun m n h => by
    simp only [c] at h
    have : (m : ℝ) + 1 = n + 1 := by
      have := congrArg (fun t : ℝ => 1 / t) h
      simpa using this
    exact_mod_cast add_right_cancel this
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume (u := fun n => c n • e) ?_ ?_ hm
  · refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · intro m n hmn
    refine Set.disjoint_left.2 fun p hp hp' => hmn (hc ?_)
    simp only [Set.singleton_add, Set.mem_image, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨v, ⟨hv, hv0⟩, rfl⟩ := hp
    obtain ⟨v', ⟨hv', hv0'⟩, h⟩ := hp'
    have hvv : v = v' + (c n - c m) • e := by
      rw [sub_smul]
      rw [eq_sub_of_add_eq' h.symm]
      abel
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hs : inner ℝ v e = inner ℝ v' e + (c n - c m) := by
      rw [hvv, inner_add_left, real_inner_smul_left, hee, mul_one]
    have hrho : ∀ u : Vec d, u ≠ (inner ℝ u e : ℝ) • e → 0 < ‖u‖ ^ 2 - inner ℝ u e ^ 2 := fun u hu => by
      have h1 : 0 < ‖u - (inner ℝ u e : ℝ) • e‖ ^ 2 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 hu)
        positivity
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs] at h1
      linarith
    have h1 := hrho v hv0
    have h2 : ‖v‖ ^ 2 - inner ℝ v e ^ 2 = ‖v'‖ ^ 2 - inner ℝ v' e ^ 2 := by
      rw [hs, hvv, norm_add_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    set s := inner ℝ v e
    set s' := inner ℝ v' e
    have hN := norm_nonneg v
    have hN' := norm_nonneg v'
    -- both heights solve the same equation and have the sign of `a`
    have h3 : s ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by rw [hv]; ring
    have h4 : s' ^ 2 = a ^ 2 * ‖v'‖ ^ 2 := by rw [hv']; ring
    have h5 : a ^ 2 < 1 := by
      by_contra h5
      push Not at h5
      nlinarith [sq_nonneg ‖v‖]
    have h6 : s ^ 2 = s' ^ 2 := by nlinarith
    have h7 : 0 ≤ s * s' := by
      rw [hv, hv']
      nlinarith [mul_nonneg hN hN', sq_nonneg a, mul_nonneg (sq_nonneg a) (mul_nonneg hN hN')]
    have h8 : s = s' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h8 | h8
      · exact h8
      · have : s' ^ 2 ≤ 0 := by rw [h8] at h7; nlinarith
        have h9 : s' = 0 := by nlinarith [sq_nonneg s', pow_eq_zero_iff (n := 2) (a := s') two_ne_zero]
        rw [h8, h9, neg_zero]
    linarith

theorem uniformSphere_level (hd : 2 ≤ d) {e : Vec d} (he : ‖e‖ = 1) (a : ℝ) :
    uniformSphere d {y | inner ℝ (y : Vec d) e = a} = 0 := by
  have hm : MeasurableSet {y : Sph d | inner ℝ (y : Vec d) e = a} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h1 : (volume : Measure (Vec d)) {v | inner ℝ v e = a * ‖v‖} = 0 := by
    have h2 : (volume : Measure (Vec d)) (Submodule.span ℝ {e} : Set (Vec d)) = 0 := by
      refine Measure.addHaar_submodule _ _ fun h => ?_
      have h3 := finrank_span_singleton (K := ℝ) (v := e) (by
        intro h0
        simp [h0] at he)
      rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h3
      omega
    refine measure_mono_null (fun v hv => ?_) (measure_union_null (volume_cone_diff he a) h2)
    by_cases h3 : v = (inner ℝ v e : ℝ) • e
    · exact Or.inr (Submodule.mem_span_singleton.2 ⟨_, h3.symm⟩)
    · exact Or.inl ⟨hv, h3⟩
  rw [uniformSphere, Measure.smul_apply, Measure.toSphere_apply' _ hm]
  have h4 : (volume : Measure (Vec d)) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' {y : Sph d | inner ℝ (y : Vec d) e = a})) = 0 := by
    refine measure_mono_null ?_ h1
    rintro _ ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [real_inner_smul_left, hy, norm_smul, norm_sph, Real.norm_of_nonneg hr.1.le]
    ring
  rw [h4]
  simp

/-- The antipodal map preserves the uniform measure. -/
theorem integral_neg_sph (f : Vec d → ℝ) :
    ∫ y : Sph d, f (-(y : Vec d)) ∂uniformSphere d = ∫ y : Sph d, f y ∂uniformSphere d :=
  integral_rot (LinearIsometryEquiv.neg ℝ) fun y : Sph d => f y

end CausalMaskSeparateQueriesBeatSharedOnes
