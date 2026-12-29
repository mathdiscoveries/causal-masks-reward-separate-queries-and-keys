/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sanity tests

1. For each compared theorem, objects that satisfy its hypotheses.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

Most tests use the plane, `d = 2`. The weights are evaluated at `β = log 2` for the two orthogonal unit vectors `e₁`
and `e₂`. At `β = 0` and `τ = 1/3` the largest numbers of lookups are `3`, with and without a mask. At `β = 1` and
`τ = 1` they are `1` under a causal mask, for separate and for shared queries. The limits are evaluated at `β = 0`,
where they are `1`. The largest length of a `1`-chain is evaluated on the unit sphere of `ℝ^1`, which has two
points.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem causal_lookup_main_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d), True := ⟨2, le_rfl, trivial⟩

theorem limits_are_suprema_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β), True :=
  ⟨2, le_rfl, 1, one_pos, trivial⟩

theorem unmasked_limit_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β), True :=
  ⟨2, le_rfl, 1, one_pos, trivial⟩

theorem shared_doubling_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d), True := ⟨2, le_rfl, trivial⟩

theorem separate_gain_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d), True := ⟨2, le_rfl, trivial⟩

theorem separate_order_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d), True := ⟨2, le_rfl, trivial⟩

theorem chain_order_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d), True := ⟨2, le_rfl, trivial⟩

/-! ## The sphere and the constant -/

theorem Vec_holds : Nontrivial (Vec 1) := inferInstance

/-- The space `ℝ^0` has one point. -/
theorem Vec_fails : ¬ Nontrivial (Vec 0) := not_nontrivial _

/-- The total mass is `1`. -/
theorem uniformSphere_holds : uniformSphere 2 Set.univ = 1 := uniformSphere_univ (by norm_num)

/-- A rotation or reflection `L` of the plane does not change the measure of a Borel set. -/
theorem uniformSphere_invariant (L : Vec 2 ≃ₗᵢ[ℝ] Vec 2) (s : Set (Vec 2)) (hs : MeasurableSet s) :
    uniformSphere 2 {x | L (x : Vec 2) ∈ s} = uniformSphere 2 {x | (x : Vec 2) ∈ s} :=
  uniformSphere_rotation L hs

theorem uniformSphere_fails : ¬ uniformSphere 2 Set.univ = 0 := by
  rw [uniformSphere_holds]
  exact one_ne_zero

theorem sphereMean_holds :
    Real.exp (-1) ≤ sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ∧
      sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ≤ Real.exp 1 :=
  sphereMean_mem (by norm_num) zero_le_one (by simp)

theorem sphereMean_fails : ¬ sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ≤ 0 :=
  not_le.2 ((Real.exp_pos _).trans_le sphereMean_holds.1)

theorem Phi_holds : Phi 2 0 = 1 := Phi_zero (by norm_num)

theorem Phi_fails : ¬ Real.exp 1 < Phi 2 1 := not_lt.2 (Phi_mem (by norm_num) zero_le_one).2

theorem capacityConst_holds : capacityConst 2 0 = 1 := capacityConst_zero (by norm_num)

theorem capacityConst_fails : ¬ capacityConst 2 1 < 1 :=
  not_lt.2 (one_le_capacityConst (by norm_num) zero_le_one)

/-! ## The weights -/

/-- The unit vectors `e₁` and `e₂` of the plane. -/
theorem norm_orthogonalPair (i : Fin 2) :
    ‖(![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2) i‖ = 1 := by
  fin_cases i <;> simp

theorem inner_orthogonalPair :
    inner ℝ (EuclideanSpace.single 0 1 : Vec 2) (EuclideanSpace.single 1 1) = 0 ∧
      inner ℝ (EuclideanSpace.single 1 1 : Vec 2) (EuclideanSpace.single 0 1) = 0 := by
  constructor <;> simp [EuclideanSpace.inner_single_left]

/-- Queries and keys `e₁, e₂` with `β = log 2`. Under the mask the first query sees its own key only, and the second
one sees both. -/
theorem causalWeight_holds :
    causalWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 0 = 1 ∧
      causalWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 1 = 2 / 3 := by
  have h1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
  refine ⟨causalWeight_bot _ _ _, ?_⟩
  norm_num [causalWeight, h1, Fin.sum_univ_two, Real.exp_log, inner_orthogonalPair]

/-- Queries `e₁, e₁` and keys `e₁, e₂` with `β = log 2`. The second query scores the first key higher than its own. -/
theorem causalWeight_separate :
    causalWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 1 = 1 / 3 := by
  have h1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
  norm_num [causalWeight, h1, Fin.sum_univ_two, Real.exp_log, inner_orthogonalPair]

/-- The first weight is `1` under the mask, not the value `2/3` that it has without a mask. -/
theorem causalWeight_fails :
    ¬ causalWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 0 = 2 / 3 := by
  rw [causalWeight_holds.1]
  norm_num

/-- Queries and keys `e₁, e₂` with `β = log 2`. Without a mask both queries see both keys. -/
theorem unmaskedWeight_holds (i : Fin 2) :
    unmaskedWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] i = 2 / 3 := by
  fin_cases i <;> norm_num [unmaskedWeight, Fin.sum_univ_two, Real.exp_log, inner_orthogonalPair]

theorem unmaskedWeight_fails :
    ¬ unmaskedWeight (Real.log 2) (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Vec 2)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 0 = 1 := by
  rw [unmaskedWeight_holds]
  norm_num

/-! ## The numbers of reliable lookups -/

/-- The keys `e₁, e₂`, each equal to its query, with `β = log 2` and `τ = 2/3`. -/
theorem sharedLengths_holds : 2 ∈ sharedLengths 2 (Real.log 2) (2 / 3) := by
  refine ⟨![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], norm_orthogonalPair, fun i => ?_⟩
  fin_cases i
  · exact (by norm_num : (2 / 3 : ℝ) ≤ 1).trans_eq causalWeight_holds.1.symm
  · exact causalWeight_holds.2.ge

theorem sharedLengths_fails : ¬ 2 ∈ sharedLengths 2 (Real.log 2) 1 := by
  rw [sharedLengths_one (by norm_num)]
  norm_num

/-- A shared head is one of the heads that `separateLengths` allows. -/
theorem separateLengths_holds : 2 ∈ separateLengths 2 (Real.log 2) (2 / 3) := by
  obtain ⟨k, hk, h⟩ := sharedLengths_holds
  exact ⟨k, k, hk, hk, h⟩

theorem separateLengths_fails : ¬ 2 ∈ separateLengths 2 (Real.log 2) 1 := by
  rw [separateLengths_one (by norm_num)]
  norm_num

/-- The keys `e₁, e₂`, each equal to its query, with `β = log 2` and `τ = 2/3`. -/
theorem unmaskedLengths_holds : 2 ∈ unmaskedLengths 2 (Real.log 2) (2 / 3) :=
  ⟨![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], norm_orthogonalPair, fun i =>
    (unmaskedWeight_holds i).ge⟩

/-- With `β = 0` and four keys every weight is `1/4`, below `τ = 1/3`. -/
theorem unmaskedLengths_fails : ¬ 4 ∈ unmaskedLengths 2 0 (1 / 3) := by
  rw [unmaskedLengths_zero (by norm_num) (by norm_num)]
  norm_num

theorem separateMax_holds : separateMax 2 0 (1 / 3) = 3 := by
  rw [separateMax_zero (by norm_num) (by norm_num)]
  norm_num

/-- With `β = 1` and `τ = 1` one lookup can succeed, but not two. -/
theorem separateMax_one : separateMax 2 1 1 = 1 := by
  rw [separateMax, separateLengths_one (by norm_num), csSup_Iic]

theorem separateMax_fails : ¬ separateMax 2 1 1 = 2 := by
  rw [separateMax_one]
  norm_num

theorem sharedMax_holds : sharedMax 2 0 (1 / 3) = 3 := by
  rw [sharedMax_zero (by norm_num) (by norm_num)]
  norm_num

/-- With `β = 1` and `τ = 1` one lookup can succeed, but not two. -/
theorem sharedMax_one : sharedMax 2 1 1 = 1 := by
  rw [sharedMax, sharedLengths_one (by norm_num), csSup_Iic]

theorem sharedMax_fails : ¬ sharedMax 2 1 1 = 2 := by
  rw [sharedMax_one]
  norm_num

theorem unmaskedMax_holds : unmaskedMax 2 0 (1 / 3) = 3 := by
  rw [unmaskedMax_zero (by norm_num) (by norm_num)]
  norm_num

theorem unmaskedMax_fails : ¬ unmaskedMax 2 0 (1 / 3) = 4 := by
  rw [unmaskedMax_holds]
  norm_num

theorem separateLimit_holds : separateLimit 2 0 = 1 := separateLimit_zero (by norm_num)

theorem separateLimit_fails : ¬ separateLimit 2 0 = 2 := by
  rw [separateLimit_holds]
  norm_num

theorem sharedLimit_holds : sharedLimit 2 0 = 1 := sharedLimit_zero (by norm_num)

theorem sharedLimit_fails : ¬ sharedLimit 2 0 = 2 := by
  rw [sharedLimit_holds]
  norm_num

/-! ## Chains -/

/-- Two opposite unit vectors of the plane form a `1`-chain. -/
theorem IsWChain_holds :
    IsWChain 1 (![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1] : Fin 2 → Vec 2) := by
  refine ⟨fun i => by fin_cases i <;> simp, fun _ => -EuclideanSpace.single 0 1, fun _ => by simp, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  norm_num [inner_sub_right]

/-- A repeated vector is not allowed in a `w`-chain with `w > 0`. -/
theorem IsWChain_fails :
    ¬ IsWChain 1 (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] : Fin 2 → Vec 2) := by
  rintro ⟨_, p, _, h⟩
  have := h 1 0 (by decide)
  norm_num at this

theorem chainLengths_holds : 2 ∈ chainLengths 2 1 := ⟨_, IsWChain_holds⟩

/-- The unit sphere of `ℝ^1` has only two points. -/
theorem chainLengths_fails : ¬ 3 ∈ chainLengths 1 1 := by
  rw [chainLengths_one]
  norm_num

theorem chainMax_holds : chainMax 1 1 = 2 := by
  rw [chainMax, chainLengths_one, csSup_Iic]

theorem chainMax_fails : ¬ chainMax 1 1 = 3 := by
  rw [chainMax_holds]
  norm_num

/-- `κ_1 = 2` is the length of `(-1, 1)`, `κ_2 = π` is the area of the unit disc, and in every dimension `m ≥ 1` the
number `κ_m` is the volume of the unit ball. -/
theorem ballVolume_holds : ballVolume 1 = 2 ∧ ballVolume 2 = Real.pi ∧
    ∀ m : ℕ, 1 ≤ m → (volume (Metric.ball (0 : Vec m) 1)).toReal = ballVolume m :=
  ⟨ballVolume_one, ballVolume_two, fun _ hm => volume_unitBall hm⟩

theorem ballVolume_fails : ¬ ballVolume 1 = 1 := by
  rw [ballVolume_one]
  norm_num

/-- `a_2 = 64⁻¹ · 2⁻⁴ · 2² · 1`. -/
theorem chainA_holds : chainA 2 = 1 / 256 := chainA_two

theorem chainA_fails : ¬ chainA 2 = 0 := by
  rw [chainA_two]
  norm_num

/-- `K_2 = 3 π √512`. -/
theorem chainConst_holds : chainConst 2 = 48 * √2 * Real.pi := chainConst_two

theorem chainConst_fails : ¬ chainConst 2 ≤ 0 := by
  rw [chainConst_two, not_le]
  positivity

end Sanity

end CausalMaskSeparateQueriesBeatSharedOnes
