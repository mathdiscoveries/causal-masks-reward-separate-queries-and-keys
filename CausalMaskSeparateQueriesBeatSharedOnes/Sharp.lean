/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Density
public import CausalMaskSeparateQueriesBeatSharedOnes.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The factor `2` is sharp

For `d ≥ 2`, `R_sh / C` tends to `2` as `β → ∞`. Let `H(x)` be the integral of `K(x, y)` over the unit vectors `y`
with `⟨e, y⟩ ≤ ⟨e, x⟩`, and let `y' = 2⟨x, y⟩x - y`. Averaging over `y` and `y'` gives `H(x) ≤ 1/(2C) + E(x)/2`,
where `E(x)` is the integral of `K(x, y)` over the `y` for which neither `y` nor `y'` is higher than `x`. For `y ≠
x` close to `x` this happens only for a set of directions `e` of small measure. So `E(x)` is small on average over
`e` and `x`, and some direction `e` has `H(x) ≤ (1 + ε)/(2C)` for most `x`. Lemma 1 with the uniform density on
these `x` finishes the proof. The written proof bounds `E(x)` for one fixed `e` and all `x` with `⟨e, x⟩ ≤ 1 - η`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d : ℕ} {β : ℝ}

/-- Neither `y` nor its reflection `2⟨x, y⟩x - y` is higher than `x` in the direction `e`. -/
def BothLow (e x y : Vec d) : Prop :=
  inner ℝ e y ≤ inner ℝ e x ∧ 2 * inner ℝ x y * inner ℝ e x - inner ℝ e y ≤ inner ℝ e x

theorem measurableSet_bothLow : MeasurableSet {p : Sph d × Sph d × Sph d | BothLow (p.1 : Vec d) p.2.1 p.2.2} := by
  have h1 : Continuous fun p : Sph d × Sph d × Sph d => (inner ℝ (p.1 : Vec d) (p.2.2 : Vec d) : ℝ) := by fun_prop
  have h2 : Continuous fun p : Sph d × Sph d × Sph d => (inner ℝ (p.1 : Vec d) (p.2.1 : Vec d) : ℝ) := by fun_prop
  have h3 : Continuous fun p : Sph d × Sph d × Sph d => (inner ℝ (p.2.1 : Vec d) (p.2.2 : Vec d) : ℝ) := by fun_prop
  exact (isClosed_le h1 h2).measurableSet.inter
    (isClosed_le (((continuous_const.mul h3).mul h2).sub h1) h2).measurableSet

open Classical in
/-- The kernel on the pairs with `BothLow`, and `0` elsewhere. -/
def lowKern (β : ℝ) (e x y : Sph d) : ℝ≥0∞ :=
  if BothLow (e : Vec d) (x : Vec d) (y : Vec d) then ENNReal.ofReal (kern β (x : Vec d) y) else 0

theorem measurable_lowKern (β : ℝ) :
    Measurable fun p : Sph d × Sph d × Sph d => lowKern β p.1 p.2.1 p.2.2 := by
  refine Measurable.ite measurableSet_bothLow (Measurable.ennreal_ofReal ?_) measurable_const
  refine Continuous.measurable ?_
  unfold kern
  fun_prop

theorem measurable_lintegral_lowKern (hd : 1 ≤ d) (β : ℝ) :
    Measurable fun q : Sph d × Sph d => ∫⁻ y, lowKern β q.1 q.2 y ∂uniformSphere d := by
  have := isProbabilityMeasure_uniformSphere hd
  have h1 : Measurable fun q : (Sph d × Sph d) × Sph d => (q.1.1, q.1.2, q.2) := by fun_prop
  exact ((measurable_lowKern β).comp h1).lintegral_prod_right'

/-- The averaging over `y` and `y'` in Step 6. -/
theorem cut_le_half (hd : 1 ≤ d) (β : ℝ) (e x : Sph d) :
    cut β (fun _ => 1) (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d)
      ≤ 1 / capacityConst d β / 2 + (∫⁻ y, lowKern β e x y ∂uniformSphere d).toReal / 2 := by
  classical
  have := isProbabilityMeasure_uniformSphere hd
  let L : Vec d ≃ₗᵢ[ℝ] Vec d := (ℝ ∙ (x : Vec d)).reflection
  have hL : ∀ y : Vec d, L y = (2 * inner ℝ (x : Vec d) y) • (x : Vec d) - y := fun y => by
    have h := Submodule.reflection_singleton_apply (𝕜 := ℝ) (x : Vec d) y
    simp only [norm_sph] at h
    rw [show L y = _ from h]
    simp [two_smul, two_mul, add_smul]
  let V : Sph d → ℝ := fun y => if inner ℝ (e : Vec d) (y : Vec d) ≤ inner ℝ (e : Vec d) (x : Vec d) then
    1 * kern β (x : Vec d) y else 0
  have hV : Integrable V (uniformSphere d) := integrable_cut hd β continuous_const e _ x
  have h1 : ∫ y, V (rot L y) ∂uniformSphere d = ∫ y, V y ∂uniformSphere d := integral_rot L V
  have hVL : Integrable (fun y => V (rot L y)) (uniformSphere d) :=
    (measurePreserving_rot L).integrable_comp_of_integrable hV
  have hm : Measurable fun y => lowKern β e x y :=
    (measurable_lowKern β).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hle1 : ∀ y, lowKern β e x y ≤ ENNReal.ofReal (kern β (x : Vec d) y) := fun y => by
    unfold lowKern
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hKi := integrable_of_continuous hd (continuous_kern_sph (d := d) β (x : Vec d))
  have hfin : ∫⁻ y, lowKern β e x y ∂uniformSphere d ≠ ∞ :=
    ((lintegral_mono hle1).trans_lt hKi.lintegral_lt_top).ne
  have hBi : Integrable (fun y => (lowKern β e x y).toReal) (uniformSphere d) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  have h2 : ∀ y, V y + V (rot L y) ≤ kern β (x : Vec d) y + (lowKern β e x y).toReal := fun y => by
    have hk := kern_pos β (x : Vec d) (y : Vec d)
    have h3 : kern β (x : Vec d) (rot L y : Vec d) = kern β (x : Vec d) y := by
      rw [coe_rot, hL, kern, kern, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sph]
      ring_nf
    have h4 : inner ℝ (e : Vec d) (rot L y : Vec d)
        = 2 * inner ℝ (x : Vec d) (y : Vec d) * inner ℝ (e : Vec d) (x : Vec d) - inner ℝ (e : Vec d) (y : Vec d) := by
      rw [coe_rot, hL, inner_sub_right, real_inner_smul_right]
    simp only [V, h3, h4, one_mul]
    by_cases h5 : BothLow (e : Vec d) (x : Vec d) (y : Vec d)
    · rw [lowKern, ite_eq_left h5, ite_eq_left h5.1, ite_eq_left h5.2, ENNReal.toReal_ofReal hk.le]
    · rw [lowKern, ite_eq_right h5, ENNReal.toReal_zero, add_zero]
      by_cases h6 : inner ℝ (e : Vec d) (y : Vec d) ≤ inner ℝ (e : Vec d) (x : Vec d)
      · rw [ite_eq_left h6, ite_eq_right fun h7 => h5 ⟨h6, h7⟩, add_zero]
      · rw [ite_eq_right h6, zero_add]
        split_ifs
        · exact le_rfl
        · exact hk.le
  have h5 := integral_mono (hV.add hVL) (hKi.add hBi) h2
  simp only [Pi.add_apply] at h5
  rw [integral_add hV hVL, integral_add hKi hBi, h1, integral_kern hd β (norm_sph x)] at h5
  change ∫ y, V y ∂uniformSphere d ≤ _
  linarith

/-- Few directions `e` make both `y` and its reflection low, if `y ≠ x` is close to `x`. -/
theorem exists_few_directions (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x y : Sph d, 1 - ρ < inner ℝ (x : Vec d) (y : Vec d) →
      inner ℝ (x : Vec d) (y : Vec d) < (1 : ℝ) →
      uniformSphere d {e | BothLow (e : Vec d) (x : Vec d) (y : Vec d)} ≤ ENNReal.ofReal η := by
  have := isProbabilityMeasure_uniformSphere (d := d) (by omega)
  obtain ⟨δ, hδ, hb⟩ := exists_band hd hη
  refine ⟨min ((δ / 3) ^ 2) 1, by positivity, min_le_right _ _, fun x y h1 h2 => ?_⟩
  set ρ := min ((δ / 3) ^ 2) 1
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρ2 : ρ ≤ (δ / 3) ^ 2 := min_le_left _ _
  set c := inner ℝ (x : Vec d) (y : Vec d) with hc
  set w := (y : Vec d) - c • (x : Vec d) with hw
  have hwn : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [hw, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, ← hc, norm_sph, norm_sph,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hw0 : 0 < ‖w‖ := by
    refine (norm_nonneg w).lt_of_ne fun h => ?_
    rw [← h] at hwn
    nlinarith
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hr : 1 - c ≤ δ / 3 * ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hwn]
    have h3 : ρ * (1 - c ^ 2) ≤ (δ / 3) ^ 2 * (1 - c ^ 2) := mul_le_mul_of_nonneg_right hρ2 (by nlinarith)
    have h4 : (1 - c) * (1 - c) ≤ (1 - c) * (ρ * (1 + c)) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    nlinarith
  have h3 := hb _ hv (-(2 * (δ / 3)))
  rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le] at h3
  refine le_trans (measure_mono fun e he => ?_) h3
  obtain ⟨h4, h5⟩ := he
  have h6 := inner_le_one (norm_sph e) (norm_sph x)
  have h7 : inner ℝ (‖w‖⁻¹ • w) (e : Vec d)
      = ‖w‖⁻¹ * (inner ℝ (e : Vec d) (y : Vec d) - c * inner ℝ (e : Vec d) (x : Vec d)) := by
    rw [real_inner_smul_left, real_inner_comm, hw, inner_sub_right, real_inner_smul_right]
  have h8 : ‖w‖⁻¹ * (δ / 3 * ‖w‖) = δ / 3 := by field_simp
  have h9 : 0 < ‖w‖⁻¹ := inv_pos.2 hw0
  have h10 : (1 - c) * inner ℝ (e : Vec d) (x : Vec d) ≤ δ / 3 * ‖w‖ := by nlinarith
  have h11 := mul_le_mul_of_nonneg_left (show inner ℝ (e : Vec d) (y : Vec d) - c * inner ℝ (e : Vec d) (x : Vec d)
    ≤ δ / 3 * ‖w‖ by linarith) h9.le
  have h12 := mul_le_mul_of_nonneg_left (show -(δ / 3 * ‖w‖) ≤ inner ℝ (e : Vec d) (y : Vec d)
    - c * inner ℝ (e : Vec d) (x : Vec d) by linarith) h9.le
  rw [mul_neg, h8] at h12
  rw [h8] at h11
  simp only [Set.mem_ofPred_eq]
  rw [h7]
  constructor <;> linarith

/-- The average over `e` and `x` of the excess, which replaces the angular estimate of Step 6. -/
theorem lintegral_lowKern_le (hd : 2 ≤ d) (hβ : 0 ≤ β) {η ρ : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y : Sph d, 1 - ρ < inner ℝ (x : Vec d) (y : Vec d) → inner ℝ (x : Vec d) (y : Vec d) < (1 : ℝ) →
      uniformSphere d {e | BothLow (e : Vec d) (x : Vec d) (y : Vec d)} ≤ ENNReal.ofReal η) :
    ∫⁻ e, ∫⁻ x, ∫⁻ y, lowKern β e x y ∂uniformSphere d ∂uniformSphere d ∂uniformSphere d
      ≤ ENNReal.ofReal (Real.exp (-β * ρ) + η * (1 / capacityConst d β)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_uniformSphere hd1
  set σ := uniformSphere d
  have hm := measurable_lowKern (d := d) β
  have h1 : ∀ e : Sph d, ∫⁻ x, ∫⁻ y, lowKern β e x y ∂σ ∂σ = ∫⁻ p, lowKern β e p.1 p.2 ∂(σ.prod σ) := fun e =>
    (lintegral_prod (fun p : Sph d × Sph d => lowKern β e p.1 p.2)
      (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun (e : Sph d) (p : Sph d × Sph d) => lowKern β e p.1 p.2) hm.aemeasurable]
  have h2 : ∀ p : Sph d × Sph d, ∫⁻ e, lowKern β e p.1 p.2 ∂σ
      = ENNReal.ofReal (kern β (p.1 : Vec d) p.2) * σ {e | BothLow (e : Vec d) (p.1 : Vec d) (p.2 : Vec d)} := fun p => by
    have h3 : MeasurableSet {e : Sph d | BothLow (e : Vec d) (p.1 : Vec d) (p.2 : Vec d)} :=
      measurableSet_bothLow.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_const h3]
    refine lintegral_congr fun e => ?_
    simp [lowKern, Set.indicator_apply]
  simp_rw [h2]
  rw [lintegral_prod _ (by
    have h3 := (hm.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun q : (Sph d × Sph d) × Sph d => (q.2, q.1))).lintegral_prod_right' (ν := σ)
    simp only [Function.comp_def] at h3
    simp_rw [h2] at h3
    exact h3.aemeasurable)]
  have h4 : ∀ x : Sph d, ∫⁻ y, ENNReal.ofReal (kern β (x : Vec d) y) * σ {e | BothLow (e : Vec d) (x : Vec d) (y : Vec d)} ∂σ
      ≤ ENNReal.ofReal (Real.exp (-β * ρ) + η * (1 / capacityConst d β)) := fun x => by
    have hKi := integrable_of_continuous hd1 (continuous_kern_sph (d := d) β (x : Vec d))
    have hKi' : Integrable (fun y : Sph d => Real.exp (-β * ρ) + η * kern β (x : Vec d) y) σ :=
      (integrable_const _).add (hKi.const_mul _)
    have h5 : ∫ y : Sph d, (Real.exp (-β * ρ) + η * kern β (x : Vec d) y) ∂σ
        = Real.exp (-β * ρ) + η * (1 / capacityConst d β) := by
      rw [integral_add (integrable_const _) (hKi.const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_kern hd1 β (norm_sph x)]
    rw [← h5, ofReal_integral_eq_lintegral_ofReal hKi'
      (Eventually.of_forall fun y => add_nonneg (Real.exp_pos _).le (mul_nonneg hη (kern_pos _ _ _).le))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_level hd (norm_sph x) 1] with y hy
    have hy1 : inner ℝ (x : Vec d) (y : Vec d) < (1 : ℝ) := lt_of_le_of_ne (inner_le_one (norm_sph _) (norm_sph _)) hy
    by_cases h6 : 1 - ρ < inner ℝ (x : Vec d) (y : Vec d)
    · refine (mul_le_mul_right (h x y h6 hy1) _).trans ?_
      rw [← ENNReal.ofReal_mul (kern_pos _ _ _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [Real.exp_pos (-β * ρ), mul_comm η (kern β (x : Vec d) y)]
    · refine (mul_le_mul_right prob_le_one _).trans ?_
      rw [mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 : kern β (x : Vec d) y ≤ Real.exp (-β * ρ) := by
        rw [kern, Real.exp_le_exp]
        nlinarith [not_lt.1 h6]
      linarith [mul_nonneg hη (kern_pos β (x : Vec d) (y : Vec d)).le]
  refine (lintegral_mono h4).trans ?_
  simp

/-- The lower bound for `R_sh / C` before the limits. -/
theorem sharedLimit_ge (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ β ε : ℝ, 0 < β → 0 < ε →
    2 * (1 - (capacityConst d β * Real.exp (-β * ρ) + η) / ε) / (1 + ε) ≤ sharedLimit d β / capacityConst d β := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_uniformSphere hd1
  obtain ⟨ρ, hρ, -, h⟩ := exists_few_directions hd hη
  refine ⟨ρ, hρ, fun β ε hβ hε => ?_⟩
  have hC := capacityConst_pos hd1 hβ.le
  set m := 1 / capacityConst d β with hm
  have hm0 : 0 < m := one_div_pos.2 hC
  have h1 := lintegral_lowKern_le hd hβ.le hη.le h
  have hmA := (measurable_lintegral_lowKern (d := d) hd1 β).lintegral_prod_right' (ν := uniformSphere d)
  obtain ⟨e, he⟩ := exists_le_lintegral (μ := uniformSphere d) hmA.aemeasurable
  have h2 := he.trans h1
  let H : Sph d → ℝ := fun x => cut β (fun _ => 1) (e : Vec d) (inner ℝ (e : Vec d) (x : Vec d)) (x : Vec d)
  have hH : Continuous H := (continuous_cut hd hβ.le (norm_sph e) measurable_const (M := 1) (by simp)).comp
    (f := fun x : Sph d => ((inner ℝ (e : Vec d) (x : Vec d) : ℝ), x)) (by fun_prop)
  let Ω : Set (Sph d) := {x | H x ≤ (1 + ε) * m / 2}
  have hΩ : MeasurableSet Ω := (isClosed_le hH continuous_const).measurableSet
  have h3 : ENNReal.ofReal (ε * m) * uniformSphere d Ωᶜ ≤ ENNReal.ofReal (Real.exp (-β * ρ) + η * m) := by
    have hme : Measurable fun x => ∫⁻ y, lowKern β e x y ∂uniformSphere d :=
      (measurable_lintegral_lowKern hd1 β).comp measurable_prodMk_left
    refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _)
      ((mul_meas_ge_le_lintegral hme (ENNReal.ofReal (ε * m))).trans h2)
    simp only [Ω, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have h4 := cut_le_half hd1 β e x
    have h5 : ε * m ≤ (∫⁻ y, lowKern β e x y ∂uniformSphere d).toReal := by
      change H x ≤ m / 2 + _ at h4
      linarith
    exact ENNReal.ofReal_le_of_le_toReal h5
  have h4 : ε * m * (uniformSphere d).real Ωᶜ ≤ Real.exp (-β * ρ) + η * m := by
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h5
    exact h5
  have h5 : (uniformSphere d).real Ω = 1 - (uniformSphere d).real Ωᶜ := by
    rw [probReal_compl_eq_one_sub hΩ]
    ring
  have h6 := density_to_heads (S := True) hd hβ (norm_sph e) (Ω := Ω) (g := Ω.indicator fun _ => 1)
    (measurable_const.indicator hΩ) (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (F := 1)
    (fun y => Set.indicator_le_self' (fun _ _ => zero_le_one) _) (fun y hy => Set.indicator_of_notMem hy _)
    (fun x => x) (fun x _ => norm_sph x) (fun _ x _ => rfl) (D := (1 + ε) * m / 2) (by positivity) fun x hx => by
      refine le_trans ?_ (show H x ≤ (1 + ε) * m / 2 from hx)
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (integrable_cut hd1 β continuous_const e _ x)
        (Eventually.of_forall fun y => ?_)
      · dsimp only
        split_ifs
        · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
        · exact le_rfl
      · simp only [exp_inner_eq_kern]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (Set.indicator_le_self' (fun _ _ => zero_le_one) _) (kern_pos _ _ _).le
        · exact le_rfl
  rw [integral_indicator_const _ hΩ, smul_eq_mul, mul_one, headLimit_true, h5] at h6
  have h7 : (uniformSphere d).real Ωᶜ ≤ (capacityConst d β * Real.exp (-β * ρ) + η) / ε := by
    rw [le_div_iff₀ hε]
    have h8 := mul_le_mul_of_nonneg_left h4 hC.le
    have h9 : capacityConst d β * m = 1 := mul_one_div_cancel hC.ne'
    calc _ = (capacityConst d β * m) * (ε * (uniformSphere d).real Ωᶜ) := by rw [h9]; ring
      _ = capacityConst d β * (ε * m * (uniformSphere d).real Ωᶜ) := by ring
      _ ≤ _ := h8
      _ = capacityConst d β * Real.exp (-β * ρ) + η * (capacityConst d β * m) := by ring
      _ = _ := by rw [h9, mul_one]
  rw [div_le_iff₀ (by positivity)]
  have h10 : sharedLimit d β / capacityConst d β = sharedLimit d β * m := by rw [hm, mul_one_div]
  rw [h10]
  linarith

/-- The limit in part (1). -/
theorem tendsto_sharedLimit_div (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => sharedLimit d β / capacityConst d β) atTop (𝓝 2) := by
  have hd1 : 1 ≤ d := by omega
  have hup : ∀ β : ℝ, 0 < β → sharedLimit d β / capacityConst d β ≤ 2 := fun β hβ => by
    rw [div_le_iff₀ (capacityConst_pos hd1 hβ.le)]
    exact sharedLimit_le hd1 hβ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  swap
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (hup β hβ).trans_lt ha
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ a < 2 * (1 - 2 * ε) / (1 + ε) := by
    have h1 : Tendsto (fun ε : ℝ => 2 * (1 - 2 * ε) / (1 + ε)) (𝓝[>] 0) (𝓝 2) := by
      have : ContinuousAt (fun ε : ℝ => 2 * (1 - 2 * ε) / (1 + ε)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have h2 := this.tendsto
      norm_num at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨ρ, hρ, h⟩ := sharedLimit_ge hd (sq_pos_of_pos hε0)
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨A, hA, hCA⟩ := exists_capacityConst_le m
  have h1 : Tendsto (fun β : ℝ => A * (β ^ (m : ℝ) * Real.exp (-ρ * β))) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) ρ hρ).const_mul A
    rwa [mul_zero] at this
  filter_upwards [h1.eventually (gt_mem_nhds (sq_pos_of_pos hε0)), eventually_ge_atTop 1] with β h2 h3
  have hβ : 0 < β := by linarith
  refine hε.trans_le (le_trans ?_ (h β ε hβ hε0))
  have h4 : capacityConst (m + 1) β * Real.exp (-β * ρ) ≤ ε ^ 2 := by
    refine le_trans ?_ h2.le
    rw [← mul_assoc, Real.rpow_natCast, show -β * ρ = -ρ * β by ring]
    refine mul_le_mul_of_nonneg_right ((hCA β h3).trans ?_) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ m) hA.le
    rw [Real.sqrt_le_left hβ.le]
    nlinarith
  have h5 : (capacityConst (m + 1) β * Real.exp (-β * ρ) + ε ^ 2) / ε ≤ 2 * ε := by
    rw [div_le_iff₀ hε0]
    linarith [sq ε]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

end CausalMaskSeparateQueriesBeatSharedOnes
