/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.SphereLaw
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The minimum-energy inequality

For `d ≥ 1`, `β > 0` and unit vectors `k_1, …, k_n` in `ℝ^d`, `∑_{i,j} K(k_i, k_j) ≥ n²/C`. This is the inequality of
Step 2 of the written proof. There the kernel `K` is positive definite because of its power series. Here `K(x, y)` is,
up to a constant factor, the integral over `z` of `g_x(z) g_y(z)` with the Gaussian bumps `g_x(z) = e^{-β|z - x|²}`, and
the inequality says that the square of `∑_i g_{k_i} - n ∫ g_x dσ(x)` has a nonnegative integral.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d : ℕ} {β : ℝ}

/-- The Gaussian bump `g_x(z) = e^{-β|z - x|²}`. -/
def bump (β : ℝ) (x z : Vec d) : ℝ := Real.exp (-β * ‖z - x‖ ^ 2)

theorem bump_pos (β : ℝ) (x z : Vec d) : 0 < bump β x z := Real.exp_pos _

@[fun_prop]
theorem continuous_bump (β : ℝ) : Continuous fun p : Vec d × Vec d => bump β p.1 p.2 := by
  unfold bump
  fun_prop

/-- The factor between `K` and the integral of two bumps. -/
def bumpConst (d : ℕ) (β : ℝ) : ℝ := (Real.pi / (2 * β)) ^ ((d : ℝ) / 2)

theorem bumpConst_pos (hβ : 0 < β) : 0 < bumpConst d β := by
  unfold bumpConst
  positivity

theorem bump_mul_bump (β : ℝ) (x y z : Vec d) :
    bump β x z * bump β y z
      = Real.exp (-β * ‖x‖ ^ 2 - β * ‖y‖ ^ 2) * Real.exp (-(2 * β) * ‖z‖ ^ 2 + inner ℝ ((2 * β) • (x + y)) z) := by
  rw [bump, bump, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
    inner_add_left, real_inner_comm x z, real_inner_comm y z]
  ring_nf

theorem gauss_ofReal (b : ℝ) (w x : Vec d) :
    Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + (1 : ℂ) * (inner ℝ w x : ℝ))
      = ((Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x) : ℝ) : ℂ) := by
  push_cast
  ring_nf

theorem integrable_gauss {b : ℝ} (hb : 0 < b) (w : Vec d) :
    Integrable fun x : Vec d => Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (b : ℂ)) (by simpa using hb) 1 w
  simp_rw [gauss_ofReal] at h
  exact h.re.congr (Eventually.of_forall fun x => Complex.ofReal_re _)

theorem integral_gauss {b : ℝ} (hb : 0 < b) (w : Vec d) :
    ∫ x : Vec d, Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x)
      = (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (‖w‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec d) (b := (b : ℂ)) (by simpa using hb) 1 w
  simp_rw [gauss_ofReal] at h
  rw [integral_complex_ofReal] at h
  have h2 : (0 : ℝ) ≤ Real.pi / b := by positivity
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rw [Complex.ofReal_cpow h2]
  simp

theorem integrable_bump_mul (hβ : 0 < β) (x y : Vec d) : Integrable fun z => bump β x z * bump β y z := by
  simp_rw [bump_mul_bump]
  exact (integrable_gauss (by linarith) _).const_mul _

theorem integral_bump_mul (hβ : 0 < β) {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∫ z, bump β x z * bump β y z = bumpConst d β * kern β x y := by
  simp_rw [bump_mul_bump]
  rw [integral_const_mul, integral_gauss (by linarith), norm_smul, mul_pow, norm_add_sq_real, hx, hy, bumpConst, kern,
    Real.norm_eq_abs, sq_abs, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Exchange of the two integrals for a nonnegative continuous function whose inner integral is known. -/
theorem integral_swap_uniform (hd : 1 ≤ d) (F : Sph d → Vec d → ℝ) (hF : Continuous (Function.uncurry F))
    (hF0 : ∀ x z, 0 ≤ F x z) (hi : ∀ x, Integrable (F x)) {I : Sph d → ℝ} (hI : Continuous I)
    (h : ∀ x, ∫ z, F x z = I x) :
    Integrable (fun z => ∫ x, F x z ∂uniformSphere d) ∧
      ∫ z, ∫ x, F x z ∂uniformSphere d = ∫ x, I x ∂uniformSphere d := by
  have := isProbabilityMeasure_uniformSphere hd
  have h1 : Integrable (Function.uncurry F) ((uniformSphere d).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨Eventually.of_forall hi, ?_⟩
    refine (integrable_of_continuous hd hI).congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, Real.norm_of_nonneg (hF0 _ _)]
    exact (h x).symm
  refine ⟨h1.integral_prod_right, ?_⟩
  rw [← integral_integral_swap h1]
  simp_rw [h]

/-- The average of the bumps over the sphere. -/
def meanBump (d : ℕ) (β : ℝ) (z : Vec d) : ℝ := ∫ x : Sph d, bump β x z ∂uniformSphere d

theorem continuous_meanBump (hd : 1 ≤ d) (β : ℝ) : Continuous (meanBump d β) := by
  have := isProbabilityMeasure_uniformSphere hd
  have h1 : Continuous (Function.uncurry fun (z : Vec d) (x : Sph d) => bump β (x : Vec d) z) := by
    unfold bump Function.uncurry
    fun_prop
  have h2 := continuous_parametric_integral_of_continuous (μ := uniformSphere d) h1 isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h2

theorem meanBump_nonneg (β : ℝ) (z : Vec d) : 0 ≤ meanBump d β z :=
  integral_nonneg fun _ => (bump_pos _ _ _).le

theorem integral_meanBump_mul (hd : 1 ≤ d) (hβ : 0 < β) {y : Vec d} (hy : ‖y‖ = 1) :
    Integrable (fun z => meanBump d β z * bump β y z) ∧
      ∫ z, meanBump d β z * bump β y z = bumpConst d β / capacityConst d β := by
  let F : Sph d → Vec d → ℝ := fun x z => bump β (x : Vec d) z * bump β y z
  have hF : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : Sph d × Vec d => bump β (p.1 : Vec d) p.2 := by
      unfold bump
      fun_prop
    have h2 : Continuous fun p : Sph d × Vec d => bump β y p.2 := by
      unfold bump
      fun_prop
    exact h1.mul h2
  have hI : Continuous fun x : Sph d => bumpConst d β * kern β y (x : Vec d) :=
    continuous_const.mul (continuous_kern_sph β y)
  have h0 : ∀ (x : Sph d) (z : Vec d), 0 ≤ F x z := fun x z => (mul_pos (bump_pos _ _ _) (bump_pos _ _ _)).le
  have h1 : ∀ x : Sph d, Integrable (F x) := fun x => integrable_bump_mul (d := d) (β := β) hβ (x : Vec d) y
  have h2 : ∀ x : Sph d, ∫ z, F x z = bumpConst d β * kern β y (x : Vec d) := fun x => by
    rw [kern_comm]
    exact integral_bump_mul hβ (norm_sph x) hy
  obtain ⟨h5, h6⟩ := integral_swap_uniform hd F hF h0 h1 hI h2
  have h3 : (fun z => ∫ x : Sph d, F x z ∂uniformSphere d) = fun z => meanBump d β z * bump β y z :=
    funext fun z => integral_mul_const _ _
  have h4 : ∫ x : Sph d, bumpConst d β * kern β y (x : Vec d) ∂uniformSphere d = bumpConst d β / capacityConst d β := by
    rw [integral_const_mul, integral_kern hd β hy, mul_one_div]
  rw [h3] at h5 h6
  exact ⟨h5, h6.trans h4⟩

theorem integral_meanBump_sq (hd : 1 ≤ d) (hβ : 0 < β) :
    Integrable (fun z => meanBump d β z * meanBump d β z) ∧
      ∫ z, meanBump d β z * meanBump d β z = bumpConst d β / capacityConst d β := by
  have := isProbabilityMeasure_uniformSphere hd
  have hF : Continuous (Function.uncurry fun (y : Sph d) (z : Vec d) => meanBump d β z * bump β (y : Vec d) z) := by
    have h1 : Continuous fun p : Sph d × Vec d => bump β (p.1 : Vec d) p.2 := by
      unfold bump
      fun_prop
    exact ((continuous_meanBump hd β).comp continuous_snd).mul h1
  have h := integral_swap_uniform hd (fun y z => meanBump d β z * bump β y z) hF
    (fun y z => mul_nonneg (meanBump_nonneg _ _) (bump_pos _ _ _).le)
    (fun y => (integral_meanBump_mul hd hβ (norm_sph y)).1)
    (I := fun _ => bumpConst d β / capacityConst d β) continuous_const
    fun y => (integral_meanBump_mul hd hβ (norm_sph y)).2
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  exact h

/-- The minimum-energy inequality of Step 2. -/
theorem sum_kern_ge (hd : 1 ≤ d) (hβ : 0 < β) {ι : Type*} [Fintype ι] {k : ι → Vec d} (hk : ∀ i, ‖k i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 / capacityConst d β ≤ ∑ i, ∑ j, kern β (k i) (k j) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set c := bumpConst d β
  set C := capacityConst d β
  have hc : 0 < c := bumpConst_pos hβ
  have i1 : ∀ i ∈ Finset.univ, Integrable fun z => ∑ j, bump β (k i) z * bump β (k j) z := fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_bump_mul hβ _ _
  have i2 : ∀ i ∈ Finset.univ, Integrable fun z => meanBump d β z * bump β (k i) z := fun i _ =>
    (integral_meanBump_mul hd hβ (hk i)).1
  have i3 := (integral_meanBump_sq hd hβ).1
  have h1 : 0 ≤ ∫ z, (∑ i, bump β (k i) z - N * meanBump d β z) ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h2 : ∀ z, (∑ i, bump β (k i) z - N * meanBump d β z) ^ 2
      = (∑ i, ∑ j, bump β (k i) z * bump β (k j) z) - 2 * N * ∑ i, meanBump d β z * bump β (k i) z
        + N ^ 2 * (meanBump d β z * meanBump d β z) := fun z => by
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [h2] at h1
  have j1 : Integrable fun z => ∑ i, ∑ j, bump β (k i) z * bump β (k j) z := integrable_finsetSum _ i1
  have j2 : Integrable fun z => 2 * N * ∑ i, meanBump d β z * bump β (k i) z :=
    (integrable_finsetSum _ i2).const_mul _
  have j3 : Integrable fun z => (∑ i, ∑ j, bump β (k i) z * bump β (k j) z)
      - 2 * N * ∑ i, meanBump d β z * bump β (k i) z := j1.sub j2
  rw [integral_add j3 (i3.const_mul _), integral_sub j1 j2, integral_const_mul,
    integral_const_mul, integral_finsetSum _ i1, integral_finsetSum _ i2, (integral_meanBump_sq hd hβ).2] at h1
  have h3 : ∀ i, ∫ z, ∑ j, bump β (k i) z * bump β (k j) z = c * ∑ j, kern β (k i) (k j) := fun i => by
    rw [integral_finsetSum _ fun j _ => integrable_bump_mul hβ _ _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => integral_bump_mul hβ (hk i) (hk j)
  have h4 : ∀ i, ∫ z, meanBump d β z * bump β (k i) z = c / C := fun i => (integral_meanBump_mul hd hβ (hk i)).2
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h1
  change 0 ≤ c * (∑ i, ∑ j, kern β (k i) (k j)) - 2 * N * (N * (c / C)) + N ^ 2 * (c / C) at h1
  have h5 : c * (∑ i, ∑ j, kern β (k i) (k j)) - 2 * N * (N * (c / C)) + N ^ 2 * (c / C)
      = c * ((∑ i, ∑ j, kern β (k i) (k j)) - N ^ 2 / C) := by ring
  rw [h5] at h1
  linarith [nonneg_of_mul_nonneg_right h1 hc]

end CausalMaskSeparateQueriesBeatSharedOnes
