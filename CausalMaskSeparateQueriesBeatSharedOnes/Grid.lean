/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Heads
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Dist

/-!
# Explicit grids of keys

Two lower bounds: `C` is at least a fixed multiple of `β^{(d-1)/2}` for `d ≥ 1` and `β ≥ 1`, and `R_sep` is at least
a fixed multiple of `β^{d/2}` for `d ≥ 2` and `β > 0`. Both come from an explicit grid of keys on the sphere. For
`C` the coordinates of the keys, but the last, lie in `β^{-1/2} ℕ`, and the minimum-energy inequality applies. For
`R_sep` the first coordinate, which is the height of the key, lies in `β^{-1} ℕ` instead, and the query of the key
`z` is `(z + e) / |z + e|`, where `e` is the first basis vector. Every row sum is at most a product of geometric
sums, so it is bounded by a number that depends on `d` only. The written proof integrates over the sphere instead,
in Steps 5 and 7.
-/

@[expose] public section

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-! ## Geometric sums -/

theorem sum_geom_inj_le {ι : Type*} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f S) : ∑ j ∈ S, r ^ f j ≤ (1 - r)⁻¹ := by
  classical
  rw [← Finset.sum_image (f := fun k => r ^ k) hf, ← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => pow_nonneg hr0 k

/-- One factor of the row sum of the grid. It replaces the Gaussian integrals in Steps 5 and 7. -/
theorem sum_geom_dist_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, r ^ Nat.dist i j ≤ 2 * (1 - r)⁻¹ := by
  have h1 : ∑ j : Fin N, r ^ Nat.dist i j ≤ ∑ j ∈ Finset.Iic i, r ^ ((i : ℕ) - j) + ∑ j ∈ Finset.Ici i, r ^ ((j : ℕ) - i) := by
    have h2 : (Finset.univ : Finset (Fin N)) = Finset.Iic i ∪ Finset.Ici i := by
      ext j
      simp [le_total]
    rw [h2]
    refine (Finset.sum_union_inter (s₁ := Finset.Iic i) (s₂ := Finset.Ici i)
      (f := fun j : Fin N => r ^ Nat.dist i j) ▸ le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => pow_nonneg hr0.le _)).trans ?_
    refine (add_le_add (Finset.sum_congr rfl fun j hj => ?_).le (Finset.sum_congr rfl fun j hj => ?_).le)
    · rw [Nat.dist_eq_sub_of_le_right (Fin.le_def.1 (Finset.mem_Iic.1 hj))]
    · rw [Nat.dist_eq_sub_of_le (Fin.le_def.1 (Finset.mem_Ici.1 hj))]
  have h3 := sum_geom_inj_le hr0.le hr1 (Finset.Iic i) (fun j : Fin N => (i : ℕ) - j) (by
    intro a ha b hb hab
    have ha' := Fin.le_def.1 (Finset.mem_Iic.1 (Finset.mem_coe.1 ha))
    have hb' := Fin.le_def.1 (Finset.mem_Iic.1 (Finset.mem_coe.1 hb))
    dsimp only at hab
    exact Fin.ext (by omega))
  have h4 := sum_geom_inj_le hr0.le hr1 (Finset.Ici i) (fun j : Fin N => (j : ℕ) - i) (by
    intro a ha b hb hab
    have ha' := Fin.le_def.1 (Finset.mem_Ici.1 (Finset.mem_coe.1 ha))
    have hb' := Fin.le_def.1 (Finset.mem_Ici.1 (Finset.mem_coe.1 hb))
    dsimp only at hab
    exact Fin.ext (by omega))
  linarith

/-! ## Points of the grid -/

/-- The point `(v_1, …, v_n, √(1 - |v|²))`. -/
noncomputable def capVec {n : ℕ} (v : Fin n → ℝ) : Vec (n + 1) :=
  WithLp.toLp 2 (Fin.snoc v √(1 - ∑ i, v i ^ 2) : Fin (n + 1) → ℝ)

theorem norm_capVec {n : ℕ} {v : Fin n → ℝ} (h : ∑ i, v i ^ 2 ≤ 1) : ‖capVec v‖ = 1 := by
  have h1 : ‖capVec v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [capVec, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Real.sq_sqrt (by linarith)]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

theorem dist_capVec_ge {n : ℕ} (v v' : Fin n → ℝ) : ∑ i, (v i - v' i) ^ 2 ≤ ‖capVec v - capVec v'‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [capVec, PiLp.sub_apply, Fin.snoc_castSucc, Fin.snoc_last]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem cast_dist_le_sq (a b : ℕ) : (Nat.dist a b : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
  have h1 : (Nat.dist a b : ℤ) ≤ ((a : ℤ) - b) ^ 2 := by
    have h2 : (Nat.dist a b : ℤ) = |(a : ℤ) - b| := by
      rcases le_total a b with h | h
      · rw [Nat.dist_eq_sub_of_le h, abs_of_nonpos (by omega)]
        omega
      · rw [Nat.dist_eq_sub_of_le_right h, abs_of_nonneg (by omega)]
        omega
    rw [h2, ← sq_abs]
    exact Int.le_self_sq _
  exact_mod_cast h1

theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  linarith

/-- The ratio of the geometric sums. -/
noncomputable def gridRatio : ℝ := Real.exp (-(1 / 4))

theorem gridRatio_pos : 0 < gridRatio := Real.exp_pos _

theorem gridRatio_lt_one : gridRatio < 1 := Real.exp_lt_one_iff.2 (by norm_num)

/-- The bound for one geometric factor. -/
noncomputable def gridBound : ℝ := 2 * (1 - gridRatio)⁻¹

theorem gridBound_pos : 0 < gridBound := mul_pos two_pos (inv_pos.2 (by linarith [gridRatio_lt_one]))

theorem sum_prod_dist_le {m : ℕ} (B : ℕ) (f : Fin m → Fin B) :
    ∑ g : Fin m → Fin B, ∏ i, gridRatio ^ Nat.dist (f i) (g i) ≤ gridBound ^ m := by
  rw [← Fintype.prod_sum fun i (j : Fin B) => gridRatio ^ Nat.dist (f i) j]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg gridRatio_pos.le _)
    fun i _ => sum_geom_dist_le gridRatio_pos gridRatio_lt_one B (f i)).trans_eq ?_
  simp [gridBound]

theorem prod_ratio {m : ℕ} (D : Fin m → ℕ) :
    ∏ i, gridRatio ^ D i = Real.exp (-(1 / 4) * ∑ i, (D i : ℝ)) := by
  rw [Finset.prod_pow_eq_pow_sum, gridRatio, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- Middle coordinates `(f_i / √β)`: their squares have a small sum. -/
theorem sum_sq_grid_le {m B : ℕ} {b : ℝ} (hb : 0 < b) (hB : (B : ℝ) ≤ b / (m + 2)) (f : Fin m → Fin B) :
    ∑ i, (((f i : ℕ) : ℝ) / b) ^ 2 ≤ 1 / 2 := by
  have h1 : ∀ i ∈ Finset.univ, (((f i : ℕ) : ℝ) / b) ^ 2 ≤ (1 / ((m : ℝ) + 2)) ^ 2 := fun i _ => by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ hb]
    have : ((f i : ℕ) : ℝ) ≤ B := by exact_mod_cast (f i).2.le
    refine this.trans (hB.trans_eq ?_)
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem sum_dist_le {m B : ℕ} {b : ℝ} (hb : 0 < b) (f g : Fin m → Fin B) :
    ∑ i, (Nat.dist (f i) (g i) : ℝ) ≤ b ^ 2 * ∑ i, (((f i : ℕ) : ℝ) / b - ((g i : ℕ) : ℝ) / b) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (cast_dist_le_sq _ _).trans_eq ?_
  field_simp

/-! ## The lower bound for `C` -/

/-- The energy inequality for a grid with `B` values of each of the first `m` coordinates. -/
theorem capacityConst_grid_ge {m : ℕ} {β : ℝ} (hβ : 0 < β) {B : ℕ} (hB0 : 0 < B) (hB : (B : ℝ) ≤ √β / (m + 2)) :
    (B : ℝ) ^ m / gridBound ^ m ≤ capacityConst (m + 1) β := by
  have hb0 : 0 < √β := Real.sqrt_pos.2 hβ
  have hC := capacityConst_pos (d := m + 1) (by omega) hβ.le
  let k : (Fin m → Fin B) → Vec (m + 1) := fun f => capVec fun i => ((f i : ℕ) : ℝ) / √β
  have hk : ∀ f, ‖k f‖ = 1 := fun f => norm_capVec ((sum_sq_grid_le hb0 hB f).trans (by norm_num))
  have h1 := sum_kern_ge (by omega) hβ hk
  have h2 : ∀ f, ∑ g, kern β (k f) (k g) ≤ gridBound ^ m := fun f => by
    refine le_trans (Finset.sum_le_sum fun g _ => ?_) (sum_prod_dist_le B f)
    rw [prod_ratio, kern_eq_dist β (hk f) (hk g), Real.exp_le_exp]
    have h3 := sum_dist_le hb0 f g
    rw [Real.sq_sqrt hβ.le] at h3
    have h4 := mul_le_mul_of_nonneg_left (dist_capVec_ge (fun i => ((f i : ℕ) : ℝ) / √β)
      fun i => ((g i : ℕ) : ℝ) / √β) hβ.le
    have h5 : (0 : ℝ) ≤ ∑ i, (Nat.dist (f i) (g i) : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    simp only [k]
    linarith
  have h3 := h1.trans (Finset.sum_le_sum fun f _ => h2 f)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_le_iff₀ hC] at h3
  have h4 : (Fintype.card (Fin m → Fin B) : ℝ) = (B : ℝ) ^ m := by simp
  rw [h4] at h3
  have h5 : 0 < (B : ℝ) ^ m := by positivity
  rw [div_le_iff₀ (pow_pos gridBound_pos m)]
  refine le_of_mul_le_mul_left ?_ h5
  linarith

/-- The lower bound for `C` in Step 5 for large `β`, with `d = m + 1`. The power `β^{(d-1)/2}` is written as `√β ^ m`. -/
theorem exists_capacityConst_ge (m : ℕ) : ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 0 < β → (m : ℝ) + 2 ≤ √β →
    a * √β ^ m ≤ capacityConst (m + 1) β := by
  refine ⟨(1 / (2 * ((m : ℝ) + 2))) ^ m / gridBound ^ m, div_pos (by positivity) (pow_pos gridBound_pos m),
    fun β hβ hb => ?_⟩
  have hb1 : 1 ≤ √β / (m + 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 := capacityConst_grid_ge (m := m) hβ ((Nat.one_le_floor_iff _).2 hb1)
    (Nat.floor_le (by positivity : 0 ≤ √β / (m + 2)))
  refine le_trans ?_ h1
  rw [div_mul_eq_mul_div, ← mul_pow]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ m) (pow_pos gridBound_pos m).le
  refine le_trans (le_of_eq ?_) (half_le_floor hb1)
  field_simp

/-- The lower bound for `C` in Step 5, with `d = m + 1`. For small `β` it follows from `C ≥ 1`. -/
theorem exists_capacityConst_ge_of_one_le (m : ℕ) : ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 1 ≤ β →
    a * √β ^ m ≤ capacityConst (m + 1) β := by
  obtain ⟨a, ha, h⟩ := exists_capacityConst_ge m
  have hm : (0 : ℝ) < ((m : ℝ) + 2) ^ m := by positivity
  refine ⟨min a (1 / ((m : ℝ) + 2) ^ m), by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  rcases le_total ((m : ℝ) + 2) √β with h1 | h1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h β hβ0 h1)
  · refine le_trans ?_ (one_le_capacityConst (by omega) hβ0.le)
    calc _ ≤ 1 / ((m : ℝ) + 2) ^ m * ((m : ℝ) + 2) ^ m :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 m) (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel hm.ne'

/-! ## The lower bound for separate queries -/

/-- Replaces the tilted query `Q(x)` of Step 7 and the bound for its inner products. -/
theorem exists_query {d : ℕ} {e z : Vec d} (he : ‖e‖ = 1) (h1 : ‖z‖ = 1) (hz : 0 ≤ inner ℝ e z) :
    ∃ q : Vec d, ‖q‖ = 1 ∧ ∀ z' : Vec d, ‖z'‖ = 1 → inner ℝ e z' ≤ inner ℝ e z →
      inner ℝ q (z' - z) ≤ -((‖z - z'‖ ^ 2 / 2 + (inner ℝ e z - inner ℝ e z')) / 2) := by
  have h2 : ‖z + e‖ ^ 2 = 2 + 2 * inner ℝ e z := by
    rw [norm_add_sq_real, h1, he, real_inner_comm]
    ring
  have h3 : inner ℝ e z ≤ 1 := by simpa [h1, he] using real_inner_le_norm e z
  have h4 : 0 < ‖z + e‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at h2
    linarith
  have h5 : ‖z + e‖ ≤ 2 := by nlinarith
  refine ⟨‖z + e‖⁻¹ • (z + e), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne'],
    fun z' h6 hz' => ?_⟩
  rw [real_inner_smul_left]
  have h7 : inner ℝ (z + e) (z' - z) = -(‖z - z'‖ ^ 2 / 2 + (inner ℝ e z - inner ℝ e z')) := by
    rw [norm_sub_sq_real, inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, h1, h6]
    ring
  rw [h7]
  set Q := ‖z - z'‖ ^ 2 / 2 + (inner ℝ e z - inner ℝ e z')
  have hQ0 : 0 ≤ Q := add_nonneg (by positivity) (sub_nonneg.2 hz')
  have h8 : 2⁻¹ ≤ ‖z + e‖⁻¹ := inv_anti₀ h4 h5
  have := mul_le_mul_of_nonneg_right h8 hQ0
  linarith

/-- A head from a grid with `A` heights and `B` values of each of the `m` middle coordinates. -/
theorem grid_mem_separateLengths {m : ℕ} {β : ℝ} (hβ : 0 < β) {A B : ℕ} (hA : (A : ℝ) ≤ β / 2)
    (hB : (B : ℝ) ≤ √β / (m + 2)) :
    A * B ^ m ∈ separateLengths (m + 2) β (1 / gridBound ^ (m + 1)) := by
  have hb0 : 0 < √β := Real.sqrt_pos.2 hβ
  let ι := Fin A × (Fin m → Fin B)
  let s : ι → ℝ := fun p => ((p.1 : ℕ) : ℝ) / β
  let v : ι → Fin m → ℝ := fun p i => ((p.2 i : ℕ) : ℝ) / √β
  let z : ι → Vec (m + 2) := fun p => capVec (Fin.cons (s p) (v p) : Fin (m + 1) → ℝ)
  have hs0 : ∀ p, 0 ≤ s p := fun p => by positivity
  have hs1 : ∀ p, s p ≤ 1 / 2 := fun p => by
    simp only [s]
    rw [div_le_iff₀ hβ]
    have : ((p.1 : ℕ) : ℝ) ≤ A := by exact_mod_cast p.1.2.le
    linarith
  have hz : ∀ p, ‖z p‖ = 1 := fun p => norm_capVec (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have := sum_sq_grid_le hb0 hB p.2
    nlinarith [hs0 p, hs1 p])
  set e : Vec (m + 2) := EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) with hedef
  have he : ‖e‖ = 1 := by simp [e]
  have hez : ∀ p, inner ℝ e (z p) = s p := fun p => by
    have h1 : (0 : Fin (m + 2)) = Fin.castSucc 0 := rfl
    simp only [e, z, capVec, EuclideanSpace.inner_single_left, h1, Fin.snoc_castSucc, Fin.cons_zero, map_one, one_mul]
  choose q hq1 hq using fun p => exists_query he (hz p) (by rw [hez]; exact hs0 p)
  have hcard : Fintype.card ι = A * B ^ m := by simp [ι]
  rw [← hcard, ← headLengths_false]
  refine card_mem_headLengths (one_div_pos.2 (pow_pos gridBound_pos _)) q z s hq1 hz False.elim fun p => ?_
  rw [one_div_one_div]
  have hterm : ∀ p' ∈ Finset.univ.filter (fun p' => s p' ≤ s p), Real.exp (β * inner ℝ (q p) (z p' - z p))
      ≤ gridRatio ^ Nat.dist p.1 p'.1 * ∏ i, gridRatio ^ Nat.dist (p.2 i) (p'.2 i) := by
    intro p' hp'
    have hle : s p' ≤ s p := (Finset.mem_filter.1 hp').2
    have h1 := hq p (z p') (hz p') (by rw [hez, hez]; exact hle)
    rw [hez, hez] at h1
    have h2 : ∑ i, (v p i - v p' i) ^ 2 ≤ ‖z p - z p'‖ ^ 2 := by
      refine le_trans ?_ (dist_capVec_ge _ _)
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h3 := sum_dist_le hb0 p.2 p'.2
    rw [Real.sq_sqrt hβ.le] at h3
    have h5 : β * (s p - s p') = (Nat.dist p.1 p'.1 : ℝ) := by
      have h6 : ((p'.1 : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        simp only [s] at hle
        exact (div_le_div_iff_of_pos_right hβ).1 hle
      have h7 : (p'.1 : ℕ) ≤ p.1 := by exact_mod_cast h6
      rw [Nat.dist_eq_sub_of_le_right h7, Nat.cast_sub h7]
      simp only [s]
      field_simp
    have h8 : gridRatio ^ Nat.dist p.1 p'.1 = Real.exp (-(1 / 4) * (Nat.dist p.1 p'.1 : ℝ)) := by
      rw [gridRatio, ← Real.exp_nat_mul]
      ring_nf
    rw [h8, prod_ratio, ← Real.exp_add, Real.exp_le_exp]
    have h9 := mul_le_mul_of_nonneg_left h1 hβ.le
    have h10 := mul_le_mul_of_nonneg_left h2 hβ.le
    have h11 : (0 : ℝ) ≤ Nat.dist p.1 p'.1 := Nat.cast_nonneg _
    simp only [v] at h10
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  have hpos : ∀ p' : ι, 0 ≤ gridRatio ^ Nat.dist p.1 p'.1 * ∏ i, gridRatio ^ Nat.dist (p.2 i) (p'.2 i) := fun p' =>
    mul_nonneg (pow_nonneg gridRatio_pos.le _) (Finset.prod_nonneg fun i _ => pow_nonneg gridRatio_pos.le _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p' _ _ => hpos p').trans ?_
  rw [Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, pow_succ, mul_comm]
  exact mul_le_mul (sum_prod_dist_le B p.2) (sum_geom_dist_le gridRatio_pos gridRatio_lt_one A p.1)
    (Finset.sum_nonneg fun j _ => pow_nonneg gridRatio_pos.le _) (pow_pos gridBound_pos _).le

/-- The lower bound for `R_sep` in Step 7, for all large `β`, with `d = m + 2`. The power `β^{d/2}` is written as
`√β ^ (m + 2)`. -/
theorem exists_separateLimit_ge (m : ℕ) : ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 0 < β → (m : ℝ) + 2 ≤ √β →
    a * √β ^ (m + 2) ≤ separateLimit (m + 2) β := by
  refine ⟨(1 / 4) * (1 / (2 * ((m : ℝ) + 2))) ^ m / gridBound ^ (m + 1),
    div_pos (by positivity) (pow_pos gridBound_pos _), fun β hβ hb => ?_⟩
  have hb0 : 0 < √β := Real.sqrt_pos.2 hβ
  have hb2 : √β ^ 2 = β := Real.sq_sqrt hβ.le
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hβ2 : 1 ≤ β / 2 := by nlinarith
  have hb1 : 1 ≤ √β / (m + 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 := grid_mem_separateLengths (m := m) hβ (Nat.floor_le (show 0 ≤ β / 2 by positivity))
    (Nat.floor_le (show 0 ≤ √β / (m + 2) by positivity))
  rw [← headLengths_false] at h1
  have h2 := le_headLimit (by omega) hβ (one_div_pos.2 (pow_pos gridBound_pos _)) h1
  rw [headLimit_false, one_div_mul_eq_div] at h2
  refine le_trans ?_ h2
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (pow_pos gridBound_pos _).le
  push_cast
  calc 1 / 4 * (1 / (2 * ((m : ℝ) + 2))) ^ m * √β ^ (m + 2)
        = β / 2 / 2 * (√β / (m + 2) / 2) ^ m := by
        rw [show √β / ((m : ℝ) + 2) / 2 = 1 / (2 * ((m : ℝ) + 2)) * √β by field_simp, mul_pow, pow_add, hb2]
        ring
    _ ≤ _ := mul_le_mul (half_le_floor hβ2) (pow_le_pow_left₀ (by positivity) (half_le_floor hb1) m)
      (by positivity) (by positivity)

/-- The lower bound for `R_sep` in Step 7, with `d = m + 2`. For small `β` it follows from the head with one key. -/
theorem exists_separateLimit_ge_of_pos (m : ℕ) : ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 0 < β →
    a * √β ^ (m + 2) ≤ separateLimit (m + 2) β := by
  obtain ⟨a, ha, h⟩ := exists_separateLimit_ge m
  have hm : (0 : ℝ) < ((m : ℝ) + 2) ^ (m + 2) := by positivity
  refine ⟨min a (1 / ((m : ℝ) + 2) ^ (m + 2)), by positivity, fun β hβ => ?_⟩
  rcases le_total ((m : ℝ) + 2) √β with h1 | h1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h β hβ h1)
  · have h2 : 1 ∈ headLengths False (m + 2) β 1 := by
      rw [headLengths_false, separateLengths_one (by omega), Set.mem_Iic]
    have h3 := le_headLimit (by omega) hβ one_pos h2
    rw [headLimit_false, Nat.cast_one, one_mul] at h3
    refine le_trans ?_ h3
    calc _ ≤ 1 / ((m : ℝ) + 2) ^ (m + 2) * ((m : ℝ) + 2) ^ (m + 2) :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _) (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel hm.ne'

end CausalMaskSeparateQueriesBeatSharedOnes
