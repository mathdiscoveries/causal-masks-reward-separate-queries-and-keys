/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Chain
public import CausalMaskSeparateQueriesBeatSharedOnes.Colouring
public import CausalMaskSeparateQueriesBeatSharedOnes.Heads

/-!
# From heads to chains

Step 9 of the written proof, for `d ≥ 2` and `β > 0`: `τ N_sep(τ) ≤ e L_d(1/β)` for every `τ > 0`. In a `τ`-reliable
head call `j < i` a neighbour of `i` if `⟨q_i, k_i - k_j⟩ < 1/β`. Every position has fewer than `⌊e/τ⌋` neighbours, and
the keys of positions no two of which are neighbours form a `1/β`-chain. For `β ≥ 4` the bound for `L_d` gives
`τ N_sep(τ) ≤ e K_d β^{d/2}`.
-/

@[expose] public section

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d n : ℕ} {β τ : ℝ}

/-- The colouring argument of Step 9. -/
theorem length_le_chainMax (hd : 2 ≤ d) (hβ : 0 < β) (hτ : 0 < τ) (hn : n ∈ separateLengths d β τ) :
    τ * n ≤ Real.exp 1 * chainMax d (1 / β) := by
  classical
  obtain ⟨q, k, hq, hk, hw⟩ := hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, mul_zero]
    positivity
  let R : Fin n → Fin n → Prop := fun i j => inner ℝ (q i) (k i - k j) < 1 / β
  set D := ⌊Real.exp 1 / τ⌋₊ with hDdef
  have hR : ∀ i, (Finset.univ.filter fun j => j < i ∧ R i j).card < D := fun i => by
    set F := Finset.univ.filter fun j => j < i ∧ R i j
    have h1 := (le_causalWeight_iff hτ q k i).1 (hw i)
    have h2 : (F.card : ℝ) * Real.exp (-1) + 1 ≤ rowSum β q k i := by
      have hi : i ∉ F := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.1
      have h3 : ∑ j ∈ insert i F, Real.exp (β * inner ℝ (q i) (k j - k i)) ≤ rowSum β q k i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => (Real.exp_pos _).le
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact Finset.mem_Iic.2 le_rfl
        · exact Finset.mem_Iic.2 (Finset.mem_filter.1 hj).2.1.le
      rw [Finset.sum_insert hi, sub_self, inner_zero_right, mul_zero, Real.exp_zero] at h3
      have h4 : (F.card : ℝ) * Real.exp (-1) ≤ ∑ j ∈ F, Real.exp (β * inner ℝ (q i) (k j - k i)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Real.exp_le_exp]
        have h5 : inner ℝ (q i) (k i - k j) < 1 / β := (Finset.mem_filter.1 hj).2.2
        rw [lt_div_iff₀ hβ, ← neg_sub, inner_neg_right] at h5
        linarith
      linarith
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h6 : (F.card : ℝ) + 1 ≤ Real.exp 1 / τ := by
      have h7 := mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos 1).le
      have h8 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (F.card : ℝ) + 1 ≤ F.card * (Real.exp 1 * Real.exp (-1)) + Real.exp 1 := by rw [h8]; linarith
        _ = Real.exp 1 * (F.card * Real.exp (-1) + 1) := by ring
        _ ≤ Real.exp 1 * (1 / τ) := h7
        _ = _ := by ring
    exact Nat.le_floor (by exact_mod_cast h6)
  have hD : 0 < D := (Nat.zero_le _).trans_lt (hR ⟨0, hn0⟩)
  clear_value D
  set m := (n + D - 1) / D with hm
  have hm1 : D * m < n + D := (Nat.mul_div_le _ _).trans_lt (by omega)
  have hm2 : n ≤ D * m := by
    have := Nat.lt_mul_div_succ (n + D - 1) hD
    rw [Nat.mul_add, mul_one, ← hm] at this
    omega
  obtain ⟨f, -, hf⟩ := exists_independent hm1 R fun i => by convert hR i
  have h1 : m ≤ chainMax d (1 / β) := (isGreatest_chainLengths hd (one_div_pos.2 hβ)).2
    ⟨fun i => k (f i), fun i => hk _, fun i => q (f i), fun i => (hq _).le, fun i j hij => not_lt.1 (hf i j hij)⟩
  have h2 : (n : ℝ) ≤ D * chainMax d (1 / β) := by exact_mod_cast hm2.trans (Nat.mul_le_mul_left D h1)
  have h3 : τ * D ≤ Real.exp 1 := by
    have := Nat.floor_le (show 0 ≤ Real.exp 1 / τ by positivity)
    rw [← hDdef, le_div_iff₀ hτ] at this
    linarith
  calc τ * n ≤ τ * (D * chainMax d (1 / β)) := mul_le_mul_of_nonneg_left h2 hτ.le
    _ = τ * D * chainMax d (1 / β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)

theorem chainMax_le (hd : 2 ≤ d) {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    (chainMax d w : ℝ) ≤ chainConst d * w ^ (-((d : ℝ) / 2)) :=
  chain_length_le hd hw hw4 (isGreatest_chainLengths hd hw).1

theorem inv_rpow_neg_half (hβ : 0 < β) (d : ℕ) : (1 / β) ^ (-((d : ℝ) / 2)) = β ^ ((d : ℝ) / 2) := by
  rw [one_div, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv]

/-- The two inequalities of (9.1) joined, without the summand `1` and without the middle term `e L_d(1/β)`. -/
theorem separate_length_le (hd : 2 ≤ d) (hβ : 4 ≤ β) (hτ : 0 < τ) (hn : n ∈ separateLengths d β τ) :
    τ * n ≤ Real.exp 1 * (chainConst d * β ^ ((d : ℝ) / 2)) := by
  have hβ0 : 0 < β := by linarith
  refine (length_le_chainMax hd hβ0 hτ hn).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
  rw [← inv_rpow_neg_half hβ0]
  exact chainMax_le hd (one_div_pos.2 hβ0) (one_div_le_one_div_of_le (by norm_num) hβ)

theorem separateLimit_le_chainMax (hd : 2 ≤ d) (hβ : 0 < β) :
    separateLimit d β ≤ Real.exp 1 * chainMax d (1 / β) := by
  rw [← headLimit_false]
  exact headLimit_le (by omega) hβ fun τ hτ n hn => length_le_chainMax hd hβ hτ (by rwa [headLengths_false] at hn)

theorem separateLimit_le (hd : 2 ≤ d) (hβ : 4 ≤ β) :
    separateLimit d β ≤ Real.exp 1 * chainConst d * β ^ ((d : ℝ) / 2) := by
  rw [← headLimit_false, mul_assoc]
  exact headLimit_le (by omega) (by linarith) fun τ hτ n hn =>
    separate_length_le hd hβ hτ (by rwa [headLengths_false] at hn)

end CausalMaskSeparateQueriesBeatSharedOnes
