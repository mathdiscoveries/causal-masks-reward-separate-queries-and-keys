/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Heads

/-!
# Shared heads without a mask

For `d ≥ 1` and `β > 0`, `τ N_un(τ) ≤ C` for all `τ > 0` by the minimum-energy inequality, and `τ N_un(τ)` tends to
`C`. For the lower bound take `n` unit keys with the least sum `∑_{i,j} K(k_i, k_j)`. Moving one key does not lower
the sum, so every row sum is at most `1 + (n - 1)/C`, and the head without a mask has all weights at least `1 / (1 +
(n - 1)/C)`. The written proof puts keys into small cells instead.
-/

@[expose] public section

open Filter Topology MeasureTheory

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d n : ℕ} {β τ : ℝ}

theorem unmaskedWeight_eq {k : Fin n → Vec d} (hk : ∀ i, ‖k i‖ = 1) (i : Fin n) :
    unmaskedWeight β k k i = 1 / ∑ j, kern β (k i) (k j) := by
  have h : ∑ j, Real.exp (β * inner ℝ (k i) (k j))
      = Real.exp (β * inner ℝ (k i) (k i)) * ∑ j, kern β (k i) (k j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kern, ← Real.exp_add, real_inner_self_eq_norm_sq, hk]
    ring_nf
  rw [unmaskedWeight, h, div_mul_eq_div_div, div_self (Real.exp_pos _).ne']

theorem sum_kern_pos (β : ℝ) (k : Fin n → Vec d) (i : Fin n) : 0 < ∑ j, kern β (k i) (k j) :=
  Finset.sum_pos (fun _ _ => kern_pos _ _ _) ⟨i, Finset.mem_univ i⟩

theorem le_unmaskedWeight_iff (hτ : 0 < τ) {k : Fin n → Vec d} (hk : ∀ i, ‖k i‖ = 1) (i : Fin n) :
    τ ≤ unmaskedWeight β k k i ↔ ∑ j, kern β (k i) (k j) ≤ 1 / τ := by
  rw [unmaskedWeight_eq hk, le_one_div hτ (sum_kern_pos _ _ _)]

/-- The upper bound of part (U). -/
theorem unmasked_length_le (hd : 1 ≤ d) (hβ : 0 < β) (hτ : 0 < τ) (hn : n ∈ unmaskedLengths d β τ) :
    τ * n ≤ capacityConst d β := by
  obtain ⟨k, hk, hw⟩ := hn
  have hC := capacityConst_pos hd hβ.le
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, mul_zero]
    exact hC.le
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 := sum_kern_ge hd hβ hk
  rw [Fintype.card_fin] at h1
  have h5 : ∑ i, ∑ j, kern β (k i) (k j) ≤ n * (1 / τ) := by
    refine (Finset.sum_le_sum fun i _ => (le_unmaskedWeight_iff hτ hk i).1 (hw i)).trans_eq ?_
    simp
  have h6 := h1.trans h5
  rw [div_le_iff₀ hC] at h6
  have h7 : (n : ℝ) * (τ * n) ≤ n * capacityConst d β := by
    calc (n : ℝ) * (τ * n) = τ * (n : ℝ) ^ 2 := by ring
      _ ≤ τ * (n * (1 / τ) * capacityConst d β) := mul_le_mul_of_nonneg_left h6 hτ.le
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h7 hn1

theorem unmasked_replicates (hd : 1 ≤ d) (hβ : 0 < β) :
    Replicates (unmaskedLengths d β) (capacityConst d β) := by
  refine ⟨fun τ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun τ τ' _ h n hn => ?_,
    fun τ hτ n hn r hr => ?_, fun τ hτ n hn => unmasked_length_le hd hβ hτ hn⟩
  · obtain ⟨k, hk, hw⟩ := hn
    exact ⟨k, hk, fun i => h.trans (hw i)⟩
  · obtain ⟨k, hk, hw⟩ := hn
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    let e : Fin (r * n) ≃ Fin r × Fin n := finProdFinEquiv.symm
    refine ⟨fun i => k (e i).2, fun i => hk _, fun i => ?_⟩
    rw [le_unmaskedWeight_iff (div_pos hτ hr0) fun i => hk _]
    rw [Equiv.sum_comp e fun p => kern β (k (e i).2) (k p.2), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div_div]
    calc _ ≤ (r : ℝ) * (1 / τ) := mul_le_mul_of_nonneg_left ((le_unmaskedWeight_iff hτ hk _).1 (hw _)) hr0.le
      _ = _ := by ring

/-- Moving one key `k_i` to `y` changes row `i` and column `i` of the kernel matrix. By symmetry both have the same
entries, so the entries off the diagonal count twice. The proof of `exists_small_rows` needs this. -/
theorem energy_update [DecidableEq (Fin n)] (β : ℝ) (k : Fin n → Vec d) (i : Fin n) (y : Vec d) :
    ∑ a, ∑ b, kern β (Function.update k i y a) (Function.update k i y b)
      = kern β y y + 2 * ∑ b ∈ Finset.univ.erase i, kern β y (k b)
        + ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, kern β (k a) (k b) := by
  have h1 : ∀ f : Fin n → ℝ, ∑ a, f a = f i + ∑ a ∈ Finset.univ.erase i, f a := fun f =>
    (Finset.add_sum_erase _ f (Finset.mem_univ i)).symm
  have h2 : ∀ a ∈ Finset.univ.erase i, Function.update k i y a = k a := fun a ha =>
    Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _
  have h3 : ∀ z : Vec d, ∑ b, kern β z (Function.update k i y b)
      = kern β z y + ∑ b ∈ Finset.univ.erase i, kern β z (k b) := fun z => by
    rw [h1, Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun b hb => by rw [h2 b hb])
  have h4 : ∑ a ∈ Finset.univ.erase i, (kern β (Function.update k i y a) y
      + ∑ b ∈ Finset.univ.erase i, kern β (Function.update k i y a) (k b))
      = ∑ a ∈ Finset.univ.erase i, (kern β y (k a) + ∑ b ∈ Finset.univ.erase i, kern β (k a) (k b)) :=
    Finset.sum_congr rfl fun a ha => by rw [h2 a ha, kern_comm β y]
  simp_rw [h3]
  rw [h1, Function.update_self, h4, Finset.sum_add_distrib]
  ring

/-- Replaces the cells in the lower bound of part (U). -/
theorem exists_small_rows (hd : 1 ≤ d) (β : ℝ) (n : ℕ) :
    ∃ k : Fin (n + 1) → Vec d, (∀ i, ‖k i‖ = 1) ∧ ∀ i, ∑ j, kern β (k i) (k j) ≤ 1 + n / capacityConst d β := by
  classical
  have := isProbabilityMeasure_uniformSphere hd
  obtain ⟨x, hx⟩ := exists_unit hd
  have : Nonempty (Sph d) := ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩⟩
  have hc : Continuous fun k : Fin (n + 1) → Sph d => ∑ a, ∑ b, kern β (k a : Vec d) (k b) := by
    unfold kern
    fun_prop
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨fun i => k i, fun i => norm_sph _, fun i => ?_⟩
  have h1 : ∀ y : Sph d, ∑ b ∈ Finset.univ.erase i, kern β (k i : Vec d) (k b)
      ≤ ∑ b ∈ Finset.univ.erase i, kern β (k b : Vec d) y := fun y => by
    have h2 := hk (Set.mem_univ (Function.update k i y))
    simp only [Set.mem_ofPred_eq] at h2
    have h3 : ∀ a, ((Function.update k i y a : Sph d) : Vec d) = Function.update (fun a => (k a : Vec d)) i y a :=
      fun a => by
        by_cases h : a = i
        · subst h
          simp
        · simp [h]
    simp_rw [h3] at h2
    have h4 := energy_update β (fun a => (k a : Vec d)) i (k i)
    rw [Function.update_eq_self] at h4
    rw [h4, energy_update, kern_self β (norm_sph _), kern_self β (norm_sph _)] at h2
    simp_rw [kern_comm β _ (y : Vec d)]
    linarith
  have h5 := integral_mono (μ := uniformSphere d) (integrable_const _)
    (integrable_finsetSum _ fun b _ => integrable_of_continuous hd (continuous_kern_sph β (k b : Vec d))) h1
  rw [integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun b _ => integrable_of_continuous hd (continuous_kern_sph β (k b : Vec d))] at h5
  simp only [integral_kern hd β (norm_sph _), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel] at h5
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), kern_self β (norm_sph _)]
  rw [mul_one_div] at h5
  linarith

theorem tendsto_unmasked (hd : 1 ≤ d) (hβ : 0 < β) :
    Tendsto (fun τ : ℝ => τ * unmaskedMax d β τ) (𝓝[>] 0) (𝓝 (capacityConst d β)) := by
  have hC := capacityConst_pos hd hβ.le
  obtain ⟨h1, h2, h3⟩ := (unmasked_replicates hd hβ).tendsto
  set l := limsup (fun τ : ℝ => τ * (sSup (unmaskedLengths d β τ) : ℕ)) (𝓝[>] 0)
  have h4 : l = capacityConst d β := by
    refine le_antisymm (h3 _ fun τ hτ n hn => unmasked_length_le hd hβ hτ hn) ?_
    set C := capacityConst d β
    have h5 : ∀ n : ℕ, C * ((n : ℝ) + 1) ≤ l * (n + C) := fun n => by
      obtain ⟨k, hk, hr⟩ := exists_small_rows hd β n
      have h6 : (0 : ℝ) < 1 + n / C := by positivity
      have h7 := h2 _ (one_div_pos.2 h6) (n + 1) ⟨k, hk, fun i => by
        rw [le_unmaskedWeight_iff (one_div_pos.2 h6) hk, one_div_one_div]
        exact hr i⟩
      push_cast at h7
      rw [one_div_mul_eq_div, div_le_iff₀ h6] at h7
      have h8 := mul_le_mul_of_nonneg_left h7 hC.le
      calc _ ≤ _ := h8
        _ = _ := by field_simp; ring
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := exists_nat_gt ((l * C - C) / (C - l))
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith [h5 n]
  rw [h4] at h1
  exact h1

end CausalMaskSeparateQueriesBeatSharedOnes
