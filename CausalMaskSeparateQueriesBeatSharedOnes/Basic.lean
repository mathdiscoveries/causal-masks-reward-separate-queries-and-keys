/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# First facts about the definitions

The uniform measure on the unit sphere of `ℝ^d` is a probability measure for `d ≥ 1`, and rotations preserve it. For
`d ≥ 1` and `β ≥ 0` the average of `e^{β⟨x, y⟩}` lies in `[e^{-β}, e^β]` for unit vectors `x`, and so does `Φ_d(β)`.
At `β = 0` the correct-key weight of the position with index `i`, counted from `0`, is `1/(i+1)` under a causal mask
and `1/n` without a mask. For `d ≥ 1`, `β = 0` and `τ > 0` the largest number of reliable lookups is therefore
`⌊1/τ⌋` in all three cases, and both limits are `1`. For `d ≥ 1` and `τ = 1` a causal head has at most one lookup,
for every `β`. The file ends with the `1`-chains on the unit sphere of `ℝ^1` and with values of `κ_m`, `a_2` and `K_2`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-! ## The uniform measure -/

theorem uniformSphere_univ {d : ℕ} (hd : 1 ≤ d) : uniformSphere d Set.univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : (volume : Measure (Vec d)).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem isProbabilityMeasure_uniformSphere {d : ℕ} (hd : 1 ≤ d) : IsProbabilityMeasure (uniformSphere d) :=
  ⟨uniformSphere_univ hd⟩

/-- Identifies `uniformSphere d` as the rotation-invariant measure `σ` of the written proof. -/
theorem uniformSphere_rotation {d : ℕ} (L : Vec d ≃ₗᵢ[ℝ] Vec d) {s : Set (Vec d)} (hs : MeasurableSet s) :
    uniformSphere d {x | L (x : Vec d) ∈ s} = uniformSphere d {x | (x : Vec d) ∈ s} := by
  have hL : Measurable (L : Vec d → Vec d) := L.continuous.measurable
  have h1 : MeasurableSet {x : Metric.sphere (0 : Vec d) 1 | L (x : Vec d) ∈ s} :=
    (hL.comp measurable_subtype_coe) hs
  have h2 : MeasurableSet {x : Metric.sphere (0 : Vec d) 1 | (x : Vec d) ∈ s} := measurable_subtype_coe hs
  rw [uniformSphere, Measure.smul_apply, Measure.smul_apply, Measure.toSphere_apply' _ h1,
    Measure.toSphere_apply' _ h2]
  congr 2
  refine Eq.trans ?_ (L.measurePreserving.measure_preimage_equiv (f := L.toHomeomorph.toMeasurableEquiv) _)
  congr 1
  ext y
  simp only [Set.mem_smul, Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, L x, ⟨⟨L x, by simp⟩, hx, rfl⟩, (L.map_smul r _).symm⟩
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, h⟩
    refine ⟨r, hr, L.symm x, ⟨⟨L.symm x, by simp⟩, by simpa using hx, rfl⟩, ?_⟩
    apply L.injective
    rw [L.map_smul, L.apply_symm_apply]
    exact h

theorem integrable_of_continuous {d : ℕ} (hd : 1 ≤ d) {f : Metric.sphere (0 : Vec d) 1 → ℝ}
    (hf : Continuous f) : Integrable f (uniformSphere d) := by
  have := isProbabilityMeasure_uniformSphere hd
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem abs_inner_le_one {d : ℕ} {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |inner ℝ x y| ≤ 1 := by
  simpa [hx, hy] using abs_real_inner_le_norm x y

/-- Used to bound `Φ_d` from both sides, for `β ≥ 0`. -/
theorem sphereMean_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) {x : Vec d} (hx : ‖x‖ = 1) :
    Real.exp (-β) ≤ sphereMean β x ∧ sphereMean β x ≤ Real.exp β := by
  have := isProbabilityMeasure_uniformSphere hd
  have hi : Integrable (fun y : Metric.sphere (0 : Vec d) 1 => Real.exp (β * inner ℝ x (y : Vec d)))
      (uniformSphere d) := integrable_of_continuous hd (by fun_prop)
  have hb : ∀ y : Metric.sphere (0 : Vec d) 1, |inner ℝ x (y : Vec d)| ≤ 1 := fun y =>
    abs_inner_le_one hx (by simp)
  constructor
  · have := integral_mono (integrable_const (Real.exp (-β))) hi fun y =>
      Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hb y)).1] : -β ≤ β * inner ℝ x (y : Vec d))
    simpa [sphereMean] using this
  · have := integral_mono hi (integrable_const (Real.exp β)) fun y =>
      Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hb y)).2] : β * inner ℝ x (y : Vec d) ≤ β)
    simpa [sphereMean] using this

theorem continuous_sphereMean {d : ℕ} (hd : 1 ≤ d) (β : ℝ) :
    Continuous fun x : Metric.sphere (0 : Vec d) 1 => sphereMean β (x : Vec d) := by
  have := isProbabilityMeasure_uniformSphere hd
  refine continuous_of_dominated (bound := fun _ => Real.exp |β|) (fun x => ?_) (fun x => ?_)
    (integrable_const _) ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    nlinarith [abs_inner_le_one (x := (x : Vec d)) (y := (y : Vec d)) (by simp) (by simp), abs_nonneg β]
  · exact Eventually.of_forall fun y => by fun_prop

theorem Phi_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β) ≤ Phi d β ∧ Phi d β ≤ Real.exp β := by
  have := isProbabilityMeasure_uniformSphere hd
  have hi := integrable_of_continuous hd (continuous_sphereMean hd β)
  constructor
  · have := integral_mono (integrable_const (Real.exp (-β))) hi fun x =>
      (sphereMean_mem hd hβ (x := (x : Vec d)) (by simp)).1
    simpa [Phi] using this
  · have := integral_mono hi (integrable_const (Real.exp β)) fun x =>
      (sphereMean_mem hd hβ (x := (x : Vec d)) (by simp)).2
    simpa [Phi] using this

theorem Phi_zero {d : ℕ} (hd : 1 ≤ d) : Phi d 0 = 1 := by
  have h := Phi_mem hd le_rfl
  simp only [neg_zero, Real.exp_zero] at h
  exact le_antisymm h.2 h.1

theorem capacityConst_zero {d : ℕ} (hd : 1 ≤ d) : capacityConst d 0 = 1 := by
  simp [capacityConst, Phi_zero hd]

theorem one_le_capacityConst {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) : 1 ≤ capacityConst d β := by
  have h := Phi_mem hd hβ
  rw [capacityConst, le_div_iff₀ ((Real.exp_pos _).trans_le h.1), one_mul]
  exact h.2

/-! ## The case `β = 0` -/

theorem causalWeight_zero {d n : ℕ} (q k : Fin n → Vec d) (i : Fin n) :
    causalWeight 0 q k i = 1 / ((i : ℕ) + 1 : ℝ) := by
  simp [causalWeight, Fin.card_Iic]

theorem unmaskedWeight_zero {d n : ℕ} (q k : Fin n → Vec d) (i : Fin n) :
    unmaskedWeight 0 q k i = 1 / (n : ℝ) := by
  simp [unmaskedWeight]

theorem exists_unit {d : ℕ} (hd : 1 ≤ d) : ∃ x : Vec d, ‖x‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

theorem forall_le_one_div {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (∀ i : Fin n, τ ≤ 1 / ((i : ℕ) + 1 : ℝ)) ↔ n ≤ ⌊1 / τ⌋₊ := by
  rw [Nat.le_floor_iff (by positivity)]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero]
      positivity
    · have h1 := h ⟨n - 1, by omega⟩
      have h2 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
      simp only [h2] at h1
      rwa [le_div_iff₀ (Nat.cast_pos.2 hn), mul_comm, ← le_div_iff₀ hτ] at h1
  · intro h i
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hτ]
    exact h1.trans h

theorem forall_le_one_div_card {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (∀ _ : Fin n, τ ≤ 1 / (n : ℝ)) ↔ n ≤ ⌊1 / τ⌋₊ := by
  rw [Nat.le_floor_iff (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [IsEmpty.forall_iff, Nat.cast_zero, true_iff]
    positivity
  · have h0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hτ, mul_comm, ← le_div_iff₀ h0]
    exact ⟨fun h => h ⟨0, hn⟩, fun h _ => h⟩

theorem separateLengths_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    separateLengths d 0 τ = Set.Iic ⌊1 / τ⌋₊ := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext n
  rw [Set.mem_Iic, ← forall_le_one_div hτ]
  constructor
  · rintro ⟨q, k, _, _, h⟩ i
    exact (h i).trans_eq (causalWeight_zero q k i)
  · exact fun h => ⟨fun _ => x, fun _ => x, fun _ => hx, fun _ => hx, fun i =>
      (h i).trans_eq (causalWeight_zero _ _ i).symm⟩

theorem sharedLengths_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    sharedLengths d 0 τ = Set.Iic ⌊1 / τ⌋₊ := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext n
  rw [Set.mem_Iic, ← forall_le_one_div hτ]
  constructor
  · rintro ⟨k, _, h⟩ i
    exact (h i).trans_eq (causalWeight_zero k k i)
  · exact fun h => ⟨fun _ => x, fun _ => hx, fun i => (h i).trans_eq (causalWeight_zero _ _ i).symm⟩

theorem unmaskedLengths_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    unmaskedLengths d 0 τ = Set.Iic ⌊1 / τ⌋₊ := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext n
  rw [Set.mem_Iic, ← forall_le_one_div_card hτ]
  constructor
  · rintro ⟨k, _, h⟩ i
    exact (h i).trans_eq (unmaskedWeight_zero k k i)
  · exact fun h => ⟨fun _ => x, fun _ => hx, fun i => (h i).trans_eq (unmaskedWeight_zero _ _ i).symm⟩

theorem separateMax_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) : separateMax d 0 τ = ⌊1 / τ⌋₊ := by
  rw [separateMax, separateLengths_zero hd hτ, csSup_Iic]

theorem sharedMax_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) : sharedMax d 0 τ = ⌊1 / τ⌋₊ := by
  rw [sharedMax, sharedLengths_zero hd hτ, csSup_Iic]

theorem unmaskedMax_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) : unmaskedMax d 0 τ = ⌊1 / τ⌋₊ := by
  rw [unmaskedMax, unmaskedLengths_zero hd hτ, csSup_Iic]

theorem tendsto_mul_floor : Tendsto (fun τ : ℝ => τ * (⌊1 / τ⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp tendsto_inv_nhdsGT_zero
  refine h.congr fun τ => ?_
  simp only [Function.comp_apply, one_div, div_inv_eq_mul]
  ring

theorem separateLimit_zero {d : ℕ} (hd : 1 ≤ d) : separateLimit d 0 = 1 := by
  refine (tendsto_mul_floor.congr' ?_).limsup_eq
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [separateMax_zero hd hτ]

theorem sharedLimit_zero {d : ℕ} (hd : 1 ≤ d) : sharedLimit d 0 = 1 := by
  refine (tendsto_mul_floor.congr' ?_).limsup_eq
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [sharedMax_zero hd hτ]

/-! ## The case `τ = 1` -/

/-- A second visible key always takes some weight. -/
theorem causalWeight_lt_one {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) {i j : Fin n} (h : j < i) :
    causalWeight β q k i < 1 := by
  rw [causalWeight, div_lt_one (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.2 le_rfl⟩)]
  exact Finset.single_lt_sum (f := fun j => Real.exp (β * inner ℝ (q i) (k j))) h.ne
    (Finset.mem_Iic.2 le_rfl) (Finset.mem_Iic.2 h.le) (Real.exp_pos _) fun _ _ _ => (Real.exp_pos _).le

theorem causalWeight_bot {d n : ℕ} (β : ℝ) (q k : Fin (n + 1) → Vec d) : causalWeight β q k 0 = 1 := by
  have h0 : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext j
    simp
  rw [causalWeight, h0, Finset.sum_singleton, div_self (Real.exp_pos _).ne']

theorem separateLengths_one {d : ℕ} (hd : 1 ≤ d) (β : ℝ) : separateLengths d β 1 = Set.Iic 1 := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext n
  rw [Set.mem_Iic]
  constructor
  · rintro ⟨q, k, _, _, h⟩
    by_contra hn
    exact (h ⟨1, by omega⟩).not_gt
      (causalWeight_lt_one β q k (j := ⟨0, by omega⟩) (Fin.mk_lt_mk.2 one_pos))
  · intro hn
    refine ⟨fun _ => x, fun _ => x, fun _ => hx, fun _ => hx, fun i => ?_⟩
    interval_cases n
    · exact i.elim0
    · rw [Fin.fin_one_eq_zero i, causalWeight_bot]

theorem sharedLengths_one {d : ℕ} (hd : 1 ≤ d) (β : ℝ) : sharedLengths d β 1 = Set.Iic 1 := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext n
  rw [Set.mem_Iic]
  constructor
  · rintro ⟨k, hk, h⟩
    have h1 : n ∈ separateLengths d β 1 := ⟨k, k, hk, hk, h⟩
    rwa [separateLengths_one hd] at h1
  · intro hn
    refine ⟨fun _ => x, fun _ => hx, fun i => ?_⟩
    interval_cases n
    · exact i.elim0
    · rw [Fin.fin_one_eq_zero i, causalWeight_bot]

/-! ## Chains in dimension one -/

/-- The unit sphere of `ℝ^1` has two points, and the points of a chain are distinct. -/
theorem chainLengths_one : chainLengths 1 1 = Set.Iic 2 := by
  have hcoord : ∀ x : Vec 1, ‖x‖ = 1 → x 0 = 1 ∨ x 0 = -1 := fun x hx => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hx
    exact eq_or_eq_neg_of_abs_eq hx
  ext m
  rw [Set.mem_Iic]
  constructor
  · rintro ⟨x, hx, p, _, h⟩
    have hlt : ∀ i j, j < i → x i ≠ x j := fun i j hij he => by
      have := h i j hij
      rw [he, sub_self, inner_zero_right] at this
      linarith
    have hinj : Function.Injective fun i => decide (x i 0 = 1) := fun i j hij => by
      have hxx : x i = x j := by
        ext l
        rw [Fin.fin_one_eq_zero l]
        have h1 : (x i 0 = 1) ↔ (x j 0 = 1) := by simpa using hij
        rcases hcoord _ (hx i) with h2 | h2 <;> rcases hcoord _ (hx j) with h3 | h3
        · rw [h2, h3]
        · rw [h2, h1.1 h2]
        · rw [h3, h1.2 h3]
        · rw [h2, h3]
      rcases lt_trichotomy i j with h4 | h4 | h4
      · exact absurd hxx.symm (hlt j i h4)
      · exact h4
      · exact absurd hxx (hlt i j h4)
    simpa using Fintype.card_le_of_injective _ hinj
  · intro hm
    have he : ‖(EuclideanSpace.single 0 1 : Vec 1)‖ = 1 := by simp
    refine ⟨fun i => if (i : ℕ) = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1,
      fun i => ?_, fun _ => -EuclideanSpace.single 0 1, fun _ => ?_, fun i j hij => ?_⟩
    · dsimp only
      split_ifs
      · exact he
      · rw [norm_neg, he]
    · rw [norm_neg, he]
    · have h1 : (j : ℕ) = 0 := by have := i.2; have := Fin.lt_def.1 hij; omega
      have h2 : (i : ℕ) ≠ 0 := by have := Fin.lt_def.1 hij; omega
      simp only [h1, h2, ite_true, ite_false]
      rw [inner_sub_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, inner_neg_left,
        real_inner_self_eq_norm_sq, he]
      norm_num

/-! ## The constants of the chain bound -/

theorem ballVolume_one : ballVolume 1 = 2 := by
  have h : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  have h1 : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = √Real.pi := by
    rw [Real.sqrt_eq_rpow, Nat.cast_one]
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [ballVolume, h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, h1]
  field_simp

theorem ballVolume_two : ballVolume 2 = Real.pi := by
  have h : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [ballVolume, h, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

theorem volume_unitBall {m : ℕ} (hm : 1 ≤ m) :
    (volume (Metric.ball (0 : Vec m) 1)).toReal = ballVolume m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le),
    ballVolume, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 2
  ring

theorem chainA_two : chainA 2 = 1 / 256 := by
  norm_num [chainA, ballVolume_one]

theorem chainConst_two : chainConst 2 = 48 * √2 * Real.pi := by
  have h : ((2 : ℕ) : ℝ) / (1 / 256) = 16 ^ 2 * 2 := by norm_num
  rw [chainConst, chainA_two, ballVolume_two, h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

end CausalMaskSeparateQueriesBeatSharedOnes
