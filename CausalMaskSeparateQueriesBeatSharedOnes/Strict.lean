/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Density

/-!
# The mask raises the shared limit

For `d ≥ 2` and `β > 0`, `C < R_sh`. Fix a unit vector `e` and let `H(x)` be the integral of `K(x, y)` over the `y` with
`⟨e, y⟩ ≤ ⟨e, x⟩`. Then `H(x) < 1/C` for all unit vectors `x ≠ e`. The density `1 + ε φ` with `φ(y) = a - K(e, y)` has
total mass above `1` and lowers the integral at `x = e`, for a suitable `a` and all small `ε > 0`. So Lemma 1 applies
with `D = 1/C`. The written proof uses a density with two values instead.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d : ℕ} {β : ℝ}

theorem uniformSphere_open_ne_zero (hd : 1 ≤ d) {U : Set (Sph d)} (hU : IsOpen U) (h : U.Nonempty) :
    uniformSphere d U ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (hU.measure_ne_zero _ h)

theorem exp_inner_eq_kern (β : ℝ) (x y : Sph d) :
    Real.exp (β * inner ℝ (x : Vec d) ((y : Vec d) - x)) = kern β (x : Vec d) y := by
  rw [kern, inner_sub_right, real_inner_self_eq_norm_sq, norm_sph, one_pow]

theorem cut_top (β : ℝ) (φ : Sph d → ℝ) {e : Vec d} (he : ‖e‖ = 1) (x : Vec d) :
    cut β φ e 1 x = ∫ y : Sph d, φ y * kern β x y ∂uniformSphere d :=
  integral_congr_ae (Eventually.of_forall fun y => ite_eq_left (inner_le_one he (norm_sph y)))

theorem integrable_cut (hd : 1 ≤ d) (β : ℝ) {φ : Sph d → ℝ} (hφ : Continuous φ) (e : Vec d) (t : ℝ) (x : Vec d) :
    Integrable (fun y : Sph d => if inner ℝ e (y : Vec d) ≤ t then φ y * kern β x y else 0) (uniformSphere d) :=
  ((integrable_of_continuous hd (hφ.mul (continuous_kern_sph β x))).indicator (measurableSet_le_level e t)).congr
    (Eventually.of_forall fun y => by simp [Set.indicator_apply])

/-- `H(x) < 1/C` for `x ≠ e`, from Step 4. -/
theorem cut_one_lt (hd : 1 ≤ d) (β : ℝ) {e x : Sph d} (hx : x ≠ e) :
    cut β (fun _ => 1) (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d) < 1 / capacityConst d β := by
  rw [← integral_kern hd β (norm_sph x)]
  have h1 : inner ℝ (e : Vec d) (x : Vec d) < 1 := by
    refine lt_of_le_of_ne (inner_le_one (norm_sph _) (norm_sph _)) fun h => hx ?_
    exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_sph e) (norm_sph x)).1 h).symm
  have i1 := integrable_cut hd β (φ := fun _ => 1) continuous_const (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d)
  have i2 := integrable_of_continuous hd (continuous_kern_sph (d := d) β (x : Vec d))
  have i3 := i2.sub i1
  rw [cut, ← sub_pos, ← integral_sub i2 i1]
  refine (integral_pos_iff_support_of_nonneg (fun y => ?_) i3).2 ?_
  rotate_left
  · have h2 : IsOpen {y : Sph d | inner ℝ (e : Vec d) (x : Vec d) < inner ℝ (e : Vec d) (y : Vec d)} :=
      isOpen_lt continuous_const (by fun_prop)
    have h3 := uniformSphere_open_ne_zero hd h2 ⟨e, by
      simp only [Set.mem_ofPred_eq]
      rw [real_inner_self_eq_norm_sq, norm_sph, one_pow]
      exact h1⟩
    refine pos_iff_ne_zero.2 fun h4 => h3 (measure_mono_null (fun y hy => ?_) h4)
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Function.mem_support, Pi.sub_apply]
    rw [ite_eq_right (not_le.2 hy), sub_zero]
    exact (kern_pos _ _ _).ne'
  · simp only [Pi.zero_apply, Pi.sub_apply]
    split_ifs
    · rw [one_mul, sub_self]
    · rw [sub_zero]
      exact (kern_pos _ _ _).le

/-- The second moment of `K(e, ·)` exceeds the square of the first. -/
theorem sq_lt_integral_kern_sq (hd : 1 ≤ d) (hβ : 0 < β) (e : Sph d) :
    (1 / capacityConst d β) ^ 2 < ∫ y : Sph d, kern β (e : Vec d) y * kern β (e : Vec d) y ∂uniformSphere d := by
  have := isProbabilityMeasure_uniformSphere hd
  set m := 1 / capacityConst d β
  have hK := continuous_kern_sph (d := d) β (e : Vec d)
  have i1 : Integrable (fun y : Sph d => kern β (e : Vec d) y * kern β (e : Vec d) y) (uniformSphere d) :=
    integrable_of_continuous hd (hK.mul hK)
  have i2 := integrable_of_continuous hd hK
  have h1 : 0 < ∫ y : Sph d, (kern β (e : Vec d) y - m) ^ 2 ∂uniformSphere d := by
    have hc : Continuous fun y : Sph d => (kern β (e : Vec d) y - m) ^ 2 := by fun_prop
    rw [integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _) (integrable_of_continuous hd hc)]
    refine pos_iff_ne_zero.2 (uniformSphere_open_ne_zero hd hc.isOpen_support ?_)
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h
    have h2 : ∀ y : Sph d, kern β (e : Vec d) y = m := fun y => by
      have := congrFun h y
      simp only [Pi.zero_apply] at this
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    have h3 := h2 e
    have h4 := h2 (-e)
    rw [kern_self β (norm_sph e)] at h3
    rw [← h3, kern, Real.exp_eq_one_iff] at h4
    have h5 : ((-e : Sph d) : Vec d) = -(e : Vec d) := rfl
    rw [h5, inner_neg_right, real_inner_self_eq_norm_sq, norm_sph] at h4
    nlinarith
  have h2 : ∀ y : Sph d, (kern β (e : Vec d) y - m) ^ 2
      = kern β (e : Vec d) y * kern β (e : Vec d) y - 2 * m * kern β (e : Vec d) y + m ^ 2 := fun y => by ring
  simp_rw [h2] at h1
  have i3 : Integrable (fun y : Sph d => 2 * m * kern β (e : Vec d) y) (uniformSphere d) := i2.const_mul _
  have i4 : Integrable (fun y : Sph d => kern β (e : Vec d) y * kern β (e : Vec d) y - 2 * m * kern β (e : Vec d) y)
    (uniformSphere d) := i1.sub i3
  rw [integral_add i4 (integrable_const _), integral_sub i1 i3, integral_const_mul,
    integral_kern hd β (norm_sph e), integral_const, probReal_univ, one_smul] at h1
  change 0 < _ - 2 * m * m + m ^ 2 at h1
  linarith

/-- The strict inequality of Step 4. -/
theorem lt_sharedLimit (hd : 2 ≤ d) (hβ : 0 < β) : capacityConst d β < sharedLimit d β := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_uniformSphere hd1
  obtain ⟨v, hv⟩ := exists_unit hd1
  let e : Sph d := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  have he : ‖(e : Vec d)‖ = 1 := norm_sph e
  have hC := capacityConst_pos hd1 hβ.le
  set m := 1 / capacityConst d β with hm
  have hm0 : 0 < m := one_div_pos.2 hC
  have hs := sq_lt_integral_kern_sq hd1 hβ e
  set s := ∫ y : Sph d, kern β (e : Vec d) y * kern β (e : Vec d) y ∂uniformSphere d
  obtain ⟨a, ha1, ha2⟩ : ∃ a, m < a ∧ a * m < s := by
    obtain ⟨a, h1, h2⟩ := exists_between ((lt_div_iff₀ hm0).2 (show m * m < s by linarith [sq m]))
    exact ⟨a, h1, (lt_div_iff₀ hm0).1 h2⟩
  let φ : Sph d → ℝ := fun y => a - kern β (e : Vec d) y
  have hK := continuous_kern_sph (d := d) β (e : Vec d)
  have hφ : Continuous φ := continuous_const.sub hK
  set M := a + 1
  have hM0 : 0 < M := by linarith
  have hM : ∀ y, |φ y| ≤ M := fun y => by
    have h1 := kern_pos β (e : Vec d) (y : Vec d)
    have h2 := kern_le_one hβ.le he (norm_sph y)
    rw [abs_le]
    constructor <;> simp only [φ, M] <;> linarith
  have hφi := integrable_of_continuous hd1 hφ
  have hφ1 : ∫ y, φ y ∂uniformSphere d = a - m := by
    simp only [φ]
    rw [integral_sub (integrable_const _) (integrable_of_continuous hd1 hK), integral_const, probReal_univ, one_smul,
      integral_kern hd1 β he]
  let H : Sph d → ℝ := fun x => cut β (fun _ => 1) (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d)
  let G : Sph d → ℝ := fun x => cut β φ (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d)
  have hcomp : Continuous fun x : Sph d => ((inner ℝ (e : Vec d) (x : Vec d) : ℝ), x) := by fun_prop
  have hH : Continuous H := (continuous_cut hd hβ.le he measurable_const (M := 1) (by simp)).comp hcomp
  have hG : Continuous G := (continuous_cut hd hβ.le he hφ.measurable hM).comp hcomp
  have hGe : G e < 0 := by
    have h1 : inner ℝ (e : Vec d) (e : Vec d) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    simp only [G]
    rw [h1, cut_top β φ he]
    simp only [φ, sub_mul]
    have i1 : Integrable (fun y : Sph d => a * kern β (e : Vec d) y) (uniformSphere d) :=
      integrable_of_continuous hd1 (continuous_const.mul hK)
    have i2 : Integrable (fun y : Sph d => kern β (e : Vec d) y * kern β (e : Vec d) y) (uniformSphere d) :=
      integrable_of_continuous hd1 (hK.mul hK)
    rw [integral_sub i1 i2, integral_const_mul, integral_kern hd1 β he]
    linarith
  have hGM : ∀ x, G x ≤ M := fun x => by
    have h1 : G x ≤ ∫ _ : Sph d, M ∂uniformSphere d := by
      refine integral_mono (integrable_cut hd1 β hφ _ _ _) (integrable_const _) fun y => ?_
      dsimp only
      split_ifs
      · have h2 := (abs_le.1 (hM y)).2
        have h3 := kern_pos β (x : Vec d) (y : Vec d)
        have h4 := kern_le_one hβ.le (norm_sph x) (norm_sph y)
        nlinarith
      · exact hM0.le
    rwa [integral_const, probReal_univ, one_smul] at h1
  obtain ⟨ε, hε0, hεM, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * M ≤ 1 ∧ ∀ x, H x + ε * G x ≤ m := by
    have hle : ∀ x, G x < 0 → ∀ ε : ℝ, 0 < ε → H x + ε * G x ≤ m := fun x hx ε hε => by
      have h1 : H x ≤ m := by
        by_cases hxe : x = e
        · subst hxe
          have h1 : inner ℝ (e : Vec d) (e : Vec d) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
          simp only [H]
          rw [h1, cut_top β _ he]
          simp only [one_mul]
          exact (integral_kern hd1 β he).le
        · exact (cut_one_lt hd1 β hxe).le
      nlinarith
    have hZ : IsCompact {x | 0 ≤ G x} := (isClosed_le continuous_const hG).isCompact
    rcases ({x | 0 ≤ G x} : Set (Sph d)).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1 / M, by positivity, (one_div_mul_cancel hM0.ne').le, fun x => hle x ?_ _ (by positivity)⟩
      by_contra hx
      have : x ∈ ({x | 0 ≤ G x} : Set (Sph d)) := not_lt.1 hx
      rw [h0] at this
      exact this
    · obtain ⟨x₀, hx₀, hmax⟩ := hZ.exists_isMaxOn h0 hH.continuousOn
      have h1 : H x₀ < m := cut_one_lt hd1 β fun h => by
        rw [h] at hx₀
        exact absurd hx₀ (not_le.2 hGe)
      refine ⟨min (1 / M) ((m - H x₀) / M), lt_min (by positivity) (div_pos (by linarith) hM0), ?_, fun x => ?_⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hM0.le).trans (one_div_mul_cancel hM0.ne').le
      · by_cases hx : 0 ≤ G x
        · have h2 : H x ≤ H x₀ := hmax hx
          have h3 : min (1 / M) ((m - H x₀) / M) * G x ≤ (m - H x₀) / M * M :=
            mul_le_mul (min_le_right _ _) (hGM x) hx (div_nonneg (by linarith) hM0.le)
          rw [div_mul_cancel₀ _ hM0.ne'] at h3
          linarith
        · exact hle x (not_le.1 hx) _ (lt_min (by positivity) (div_pos (by linarith) hM0))
  have hεφ : ∀ y, |ε * φ y| ≤ 1 := fun y => by
    rw [abs_mul, abs_of_pos hε0]
    exact (mul_le_mul_of_nonneg_left (hM y) hε0.le).trans hεM
  have h1 := density_to_heads (S := True) hd hβ he (Ω := Set.univ) (g := fun y => 1 + ε * φ y)
    (measurable_const.add (hφ.measurable.const_mul _)) (fun y => by linarith [(abs_le.1 (hεφ y)).1]) (F := 2)
    (fun y => by linarith [(abs_le.1 (hεφ y)).2]) (fun y hy => absurd (Set.mem_univ y) hy) (fun x => x)
    (fun x _ => norm_sph x) (fun _ x _ => rfl) hm0.le fun x _ => by
      refine le_trans (le_of_eq ?_) (hε x)
      simp only [H, G, cut]
      rw [← integral_const_mul, ← integral_add (integrable_cut hd1 β continuous_const _ _ _)
        ((integrable_cut hd1 β hφ _ _ _).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [exp_inner_eq_kern]
      split_ifs
      · ring
      · ring
  rw [integral_add (integrable_const _) (hφi.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
    hφ1, headLimit_true, hm, mul_one_div, le_div_iff₀ hC] at h1
  have h2 : 0 < ε * (a - 1 / capacityConst d β) := mul_pos hε0 (by linarith)
  nlinarith

end CausalMaskSeparateQueriesBeatSharedOnes
