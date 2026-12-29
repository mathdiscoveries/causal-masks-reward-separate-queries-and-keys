/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.SphereLaw
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Small cells on the sphere

For `d ≥ 1` and `δ > 0` the unit sphere of `ℝ^d` splits into finitely many cells of diameter at most `δ`. Let `β ≥
0`. If the kernel sums `∑_j K(p_j, y)` over finitely many unit vectors `p_j` are at least `a > 0` for every unit
vector `y`, then `C` is at most the number of the `p_j` divided by `a`. With cells of side `β^{-1/2}` this gives `C
≤ A β^{(d-1)/2}` for `d ≥ 1` and `β ≥ 1`, with `A` depending on `d` only. The written proof reads this bound off an
integral over the angle.
-/

@[expose] public section

namespace CausalMaskSeparateQueriesBeatSharedOnes

open MeasureTheory

variable {d : ℕ} {β : ℝ}

theorem capacityConst_le_of_cover (hd : 1 ≤ d) {ι : Type*} [Fintype ι] (p : ι → Sph d) (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a)
    (h : ∀ y : Sph d, a ≤ ∑ j, kern β (p j : Vec d) y) : capacityConst d β ≤ Fintype.card ι / a := by
  have := isProbabilityMeasure_uniformSphere hd
  have hC := capacityConst_pos hd hβ
  have hi : ∀ j ∈ Finset.univ, Integrable (fun y : Sph d => kern β (p j : Vec d) y) (uniformSphere d) :=
    fun j _ => integrable_of_continuous hd (continuous_kern_sph β _)
  have h1 := integral_mono (integrable_const a) (integrable_finsetSum _ hi) h
  rw [integral_finsetSum _ hi] at h1
  simp only [integral_kern hd β (norm_sph _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [le_div_iff₀ ha]
  have h2 : (Fintype.card ι : ℝ) * (1 / capacityConst d β) = Fintype.card ι / capacityConst d β := by ring
  rw [h2, le_div_iff₀ hC] at h1
  linarith

theorem kern_eq_dist' (x y : Sph d) :
    kern β (x : Vec d) y = Real.exp (-(β * ‖(x : Vec d) - y‖ ^ 2 / 2)) := by
  have hx : ‖(x : Vec d)‖ = 1 := by simp
  have hy : ‖(y : Vec d)‖ = 1 := by simp
  rw [kern, norm_sub_sq_real, hx, hy]
  ring_nf

theorem capacityConst_le_of_cells (hd : 1 ≤ d) (hβ : 0 < β) {ι : Type*} [Fintype ι] (l : Sph d → ι) {D : ℝ}
    (h : ∀ y y', l y = l y' → ‖(y : Vec d) - y'‖ ^ 2 ≤ D) :
    capacityConst d β ≤ Fintype.card ι * Real.exp (β * D / 2) := by
  classical
  obtain ⟨v, hv⟩ := exists_unit hd
  let x₀ : Sph d := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  let p : ι → Sph d := fun c => if hc : ∃ y, l y = c then hc.choose else x₀
  have hp : ∀ y, l (p (l y)) = l y := fun y => by
    have hc : ∃ y', l y' = l y := ⟨y, rfl⟩
    simp only [p, hc, dite_true]
    exact hc.choose_spec
  refine (capacityConst_le_of_cover hd p hβ.le (Real.exp_pos (-(β * D / 2))) fun y => ?_).trans_eq ?_
  · refine le_trans ?_ (Finset.single_le_sum (f := fun j => kern β (p j : Vec d) y)
      (fun j _ => (kern_pos _ _ _).le) (Finset.mem_univ (l y)))
    rw [kern_eq_dist', Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (h _ _ (hp y)) hβ.le
    linarith
  · rw [Real.exp_neg, div_inv_eq_mul]

/-! ## Cells of the sphere -/

section Cells

variable {m : ℕ}

theorem sum_sq_eq_one (y : Sph (m + 1)) (i : Fin (m + 1)) :
    (y : Vec (m + 1)) i ^ 2 + ∑ j : Fin m, (y : Vec (m + 1)) (i.succAbove j) ^ 2 = 1 := by
  have hy : ‖(y : Vec (m + 1))‖ = 1 := by simp
  have h := EuclideanSpace.real_norm_sq_eq (y : Vec (m + 1))
  rw [hy, Fin.sum_univ_succAbove _ i] at h
  linarith

theorem exists_large_coord (y : Sph (m + 1)) : ∃ i, 1 / ((m : ℝ) + 1) ≤ (y : Vec (m + 1)) i ^ 2 := by
  by_contra h
  push Not at h
  have h1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (m + 1))) fun i _ => h i
  have h2 := sum_sq_eq_one y 0
  rw [← Fin.sum_univ_succAbove (fun i => (y : Vec (m + 1)) i ^ 2) 0] at h2
  rw [h2] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  rw [mul_one_div_cancel (by positivity)] at h1
  exact lt_irrefl _ h1

theorem abs_coord_le_one (y : Sph (m + 1)) (i : Fin (m + 1)) : |(y : Vec (m + 1)) i| ≤ 1 := by
  have h := sum_sq_eq_one y i
  have h2 : 0 ≤ ∑ j : Fin m, (y : Vec (m + 1)) (i.succAbove j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- A large coordinate is determined up to its sign by the other ones, with a Lipschitz bound. -/
theorem large_coord_close {a b s : ℝ} {M : ℝ} (hM : 0 < M) (ha : 1 / M ≤ a ^ 2) (hb : 1 / M ≤ b ^ 2)
    (hab : 0 ≤ a * b) (hs : |a ^ 2 - b ^ 2| ≤ s) : (a - b) ^ 2 ≤ M * s ^ 2 / 4 := by
  have h1 : 4 / M ≤ (a + b) ^ 2 := by
    have h2 : 1 / M ≤ a * b := by
      refine (pow_le_pow_iff_left₀ (by positivity) hab two_ne_zero).1 ?_
      have : (1 / M) * (1 / M) ≤ a ^ 2 * b ^ 2 := mul_le_mul ha hb (by positivity) (sq_nonneg _)
      calc (1 / M) ^ 2 = (1 / M) * (1 / M) := sq _
        _ ≤ a ^ 2 * b ^ 2 := this
        _ = (a * b) ^ 2 := by ring
    have : 4 / M = 4 * (1 / M) := by ring
    nlinarith
  have h3 : (a - b) ^ 2 * (a + b) ^ 2 ≤ s ^ 2 := by
    have h4 : (a - b) ^ 2 * (a + b) ^ 2 = |a ^ 2 - b ^ 2| ^ 2 := by
      rw [sq_abs]
      ring
    rw [h4]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h5 : (a - b) ^ 2 * (4 / M) ≤ s ^ 2 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans h3
  rw [mul_div_assoc', div_le_iff₀ hM] at h5
  linarith

/-- The cell of a unit vector: a large coordinate, its sign, and the rounded values of the others. -/
noncomputable def cell (b : ℝ) (y : Sph (m + 1)) : Fin (m + 1) × Bool × (Fin m → Fin (⌊2 * b⌋₊ + 1)) :=
  ((exists_large_coord y).choose, decide (0 ≤ (y : Vec (m + 1)) (exists_large_coord y).choose), fun j =>
    ⟨min ⌊b * ((y : Vec (m + 1)) ((exists_large_coord y).choose.succAbove j) + 1)⌋₊ ⌊2 * b⌋₊,
      Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem cell_close {b : ℝ} (hb : 0 < b) (y y' : Sph (m + 1)) (h : cell b y = cell b y') :
    ‖(y : Vec (m + 1)) - y'‖ ^ 2 ≤ ((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / b ^ 2 := by
  have hi : (exists_large_coord y).choose = (exists_large_coord y').choose := congrArg Prod.fst h
  have hy := (exists_large_coord y).choose_spec
  have hy' := (exists_large_coord y').choose_spec
  have hsgn := congrArg (fun c => c.2.1) h
  have hfl := congrArg (fun c => c.2.2) h
  simp only [cell] at hsgn hfl
  rw [← hi] at hy' hsgn
  simp only [← hi] at hfl
  set i := (exists_large_coord y).choose
  have hc : ∀ j, |(y : Vec (m + 1)) (i.succAbove j) - (y' : Vec (m + 1)) (i.succAbove j)| ≤ 1 / b := by
    intro j
    have h1 := congrArg Fin.val (congrFun hfl j)
    simp only at h1
    have h2 : ∀ x : Sph (m + 1), 0 ≤ b * ((x : Vec (m + 1)) (i.succAbove j) + 1) ∧
        b * ((x : Vec (m + 1)) (i.succAbove j) + 1) ≤ 2 * b := fun x => by
      have := abs_le.1 (abs_coord_le_one x (i.succAbove j))
      constructor <;> nlinarith [this.1, this.2]
    rw [min_eq_left (Nat.floor_le_floor (h2 y).2), min_eq_left (Nat.floor_le_floor (h2 y').2)] at h1
    have h3 := Nat.floor_le (h2 y).1
    have h4 := Nat.lt_floor_add_one (b * ((y : Vec (m + 1)) (i.succAbove j) + 1))
    have h5 := Nat.floor_le (h2 y').1
    have h6 := Nat.lt_floor_add_one (b * ((y' : Vec (m + 1)) (i.succAbove j) + 1))
    rw [h1] at h3 h4
    have h7 : ∀ u : ℝ, |u| * b = |u * b| := fun u => by rw [abs_mul, abs_of_pos hb]
    rw [le_div_iff₀ hb, h7, abs_le]
    constructor <;> linarith
  have hsum := sum_sq_eq_one y i
  have hsum' := sum_sq_eq_one y' i
  have h7 : |(y : Vec (m + 1)) i ^ 2 - (y' : Vec (m + 1)) i ^ 2| ≤ 2 * m / b := by
    have h8 : (y : Vec (m + 1)) i ^ 2 - (y' : Vec (m + 1)) i ^ 2
        = ∑ j : Fin m, ((y' : Vec (m + 1)) (i.succAbove j) ^ 2 - (y : Vec (m + 1)) (i.succAbove j) ^ 2) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [h8]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 / b) fun j _ => ?_).trans_eq ?_)
    · have h9 : (y' : Vec (m + 1)) (i.succAbove j) ^ 2 - (y : Vec (m + 1)) (i.succAbove j) ^ 2
          = -((y : Vec (m + 1)) (i.succAbove j) - (y' : Vec (m + 1)) (i.succAbove j))
            * ((y' : Vec (m + 1)) (i.succAbove j) + (y : Vec (m + 1)) (i.succAbove j)) := by ring
      rw [h9, abs_mul, abs_neg]
      have h10 := (abs_add_le ((y' : Vec (m + 1)) (i.succAbove j)) ((y : Vec (m + 1)) (i.succAbove j))).trans
        (add_le_add (abs_coord_le_one y' _) (abs_coord_le_one y _))
      calc _ ≤ 1 / b * (1 + 1) := mul_le_mul (hc j) h10 (abs_nonneg _) (by positivity)
        _ = 2 / b := by ring
    · simp
      ring
  have hsg : 0 ≤ (y : Vec (m + 1)) i * (y' : Vec (m + 1)) i := by
    have h11 : (0 ≤ (y : Vec (m + 1)) i) ↔ (0 ≤ (y' : Vec (m + 1)) i) := by simpa using hsgn
    by_cases h12 : 0 ≤ (y : Vec (m + 1)) i
    · exact mul_nonneg h12 (h11.1 h12)
    · have h13 : ¬ 0 ≤ (y' : Vec (m + 1)) i := fun h => h12 (h11.2 h)
      push Not at h12 h13
      exact (mul_pos_of_neg_of_neg h12 h13).le
  have h14 := large_coord_close (show (0 : ℝ) < m + 1 by positivity) hy hy' hsg h7
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  have h15 : ∑ j : Fin m, ((y : Vec (m + 1)) - (y' : Vec (m + 1))) (i.succAbove j) ^ 2 ≤ m / b ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => 1 / b ^ 2) fun j _ => ?_).trans_eq ?_
    · have h16 := pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
      rw [sq_abs, div_pow, one_pow] at h16
      exact h16
    · simp
      ring
  have h17 : (((m : ℝ) + 1) * (2 * m / b) ^ 2 / 4) + m / b ^ 2 = ((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / b ^ 2 := by
    field_simp
    ring
  rw [← h17]
  exact add_le_add h14 h15

/-- The upper bound for `C` in Step 5, with `d = m + 1`. The power `β^{(d-1)/2}` is written as `√β ^ m`. -/
theorem exists_capacityConst_le (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ β : ℝ, 1 ≤ β → capacityConst (m + 1) β ≤ A * √β ^ m := by
  refine ⟨(m + 1) * 2 * 3 ^ m * Real.exp (((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / 2), by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hb : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  have h := capacityConst_le_of_cells (by omega : 1 ≤ m + 1) hβ0 (cell (m := m) √β) (cell_close (by linarith))
  refine h.trans ?_
  rw [Real.sq_sqrt hβ0.le]
  have h1 : β * (((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / β) / 2 = ((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / 2 := by
    field_simp
  rw [h1]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ]
  push_cast
  have h2 : ((⌊2 * √β⌋₊ : ℝ) + 1) ^ m ≤ (3 * √β) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have := Nat.floor_le (show 0 ≤ 2 * √β by positivity)
    linarith
  rw [mul_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (m + 1) * 2 *
    Real.exp (((m : ℝ) + ((m : ℝ) + 1) * m ^ 2) / 2) by positivity)
  linarith

end Cells

/-- The cover in Step 1 of the written proof. -/
theorem exists_cells (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (l : Sph d → Fin M), ∀ y y' : Sph d, l y = l y' → ‖(y : Vec d) - y'‖ ≤ δ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set D : ℝ := (m : ℝ) + ((m : ℝ) + 1) * m ^ 2 + 1 with hD
  have hD0 : 1 ≤ D := by
    have : 0 ≤ (m : ℝ) + ((m : ℝ) + 1) * m ^ 2 := by positivity
    linarith
  have hb : 0 < D / δ := by positivity
  refine ⟨_, fun y => Fintype.equivFin _ (cell (m := m) (D / δ) y), fun y y' h => ?_⟩
  have h1 := cell_close hb y y' ((Fintype.equivFin _).injective h)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 (h1.trans ?_)
  rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : (m : ℝ) + ((m : ℝ) + 1) * m ^ 2 ≤ D ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg δ)]

end CausalMaskSeparateQueriesBeatSharedOnes
