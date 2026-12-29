/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Cover
public import CausalMaskSeparateQueriesBeatSharedOnes.Energy
public import CausalMaskSeparateQueriesBeatSharedOnes.LimitLemma
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Causal heads: row sums, finite families and the limits

The weight `t_i` is `1` divided by the row sum `∑_{j ≤ i} e^{β⟨q_i, k_j - k_i⟩}`. A finite family of unit keys with
unit queries and a real height for each key gives a head: list the keys by increasing height. Repeating every key of
a head `r` times multiplies the row sums by at most `r`, and for `d ≥ 1`, `β > 0` and `τ > 0` the lengths of
`τ`-reliable heads are at most `M e / τ`, where `M` cells of diameter at most `1/β` cover the sphere. So, for `d ≥
1` and `β > 0`, `τ N_sep(τ)` and `τ N_sh(τ)` tend to `R_sep` and `R_sh`, and these are least upper bounds. For
shared heads the minimum-energy inequality gives `τ n ≤ 2 C`.

`headLengths S` treats both kinds of heads at once: the statement `S` is `False` for separate queries and `True` for
shared ones.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d n : ℕ} {β τ : ℝ}

/-- The row sum `1 / t_i = ∑_{j ≤ i} e^{β⟨q_i, k_j - k_i⟩}`. -/
def rowSum (β : ℝ) (q k : Fin n → Vec d) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j - k i))

theorem rowSum_pos (β : ℝ) (q k : Fin n → Vec d) (i : Fin n) : 0 < rowSum β q k i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.2 le_rfl⟩

theorem causalWeight_eq (β : ℝ) (q k : Fin n → Vec d) (i : Fin n) : causalWeight β q k i = 1 / rowSum β q k i := by
  have h : ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j))
      = Real.exp (β * inner ℝ (q i) (k i)) * rowSum β q k i := by
    rw [rowSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add, inner_sub_right]
    ring_nf
  rw [causalWeight, h, div_mul_eq_div_div, div_self (Real.exp_pos _).ne']

theorem le_causalWeight_iff (hτ : 0 < τ) (q k : Fin n → Vec d) (i : Fin n) :
    τ ≤ causalWeight β q k i ↔ rowSum β q k i ≤ 1 / τ := by
  rw [causalWeight_eq, le_one_div hτ (rowSum_pos _ _ _ _)]

theorem rowSum_shared {k : Fin n → Vec d} (hk : ∀ i, ‖k i‖ = 1) (i : Fin n) :
    rowSum β k k i = ∑ j ∈ Finset.Iic i, kern β (k i) (k j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kern, inner_sub_right, real_inner_self_eq_norm_sq, hk, one_pow]

/-- The lengths of the `τ`-reliable causal heads, with queries equal to the keys if `S` holds. -/
def headLengths (S : Prop) (d : ℕ) (β τ : ℝ) : Set ℕ :=
  {n | ∃ q k : Fin n → Vec d,
    (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ (S → q = k) ∧ ∀ i, τ ≤ causalWeight β q k i}

theorem headLengths_false (d : ℕ) (β τ : ℝ) : headLengths False d β τ = separateLengths d β τ := by
  ext n
  simp [headLengths, separateLengths]

theorem headLengths_true (d : ℕ) (β τ : ℝ) : headLengths True d β τ = sharedLengths d β τ := by
  ext n
  constructor
  · rintro ⟨q, k, _, hk, h, hw⟩
    obtain rfl := h trivial
    exact ⟨q, hk, hw⟩
  · rintro ⟨k, hk, hw⟩
    exact ⟨k, k, hk, hk, fun _ => rfl, hw⟩

theorem headLengths_subset (S : Prop) (d : ℕ) (β τ : ℝ) : headLengths S d β τ ⊆ separateLengths d β τ := by
  rintro n ⟨q, k, hq, hk, _, hw⟩
  exact ⟨q, k, hq, hk, hw⟩

/-- Lists a finite family of keys by increasing height, as in the proof of Lemma 1 of the written proof. -/
theorem card_mem_headLengths {S : Prop} (hτ : 0 < τ) {ι : Type*} [Fintype ι] (q k : ι → Vec d) (s : ι → ℝ)
    (hq : ∀ i, ‖q i‖ = 1) (hk : ∀ i, ‖k i‖ = 1) (hS : S → q = k)
    (h : ∀ i, ∑ j with s j ≤ s i, Real.exp (β * inner ℝ (q i) (k j - k i)) ≤ 1 / τ) :
    Fintype.card ι ∈ headLengths S d β τ := by
  classical
  let e := (Fintype.equivFin ι).symm
  let σ := (Tuple.sort (s ∘ e)).trans e
  have hmono : Monotone (s ∘ σ) := Tuple.monotone_sort (s ∘ e)
  refine ⟨q ∘ σ, k ∘ σ, fun i => hq _, fun i => hk _, fun hs => by rw [hS hs], fun i => ?_⟩
  rw [le_causalWeight_iff hτ]
  refine le_trans ?_ (h (σ i))
  refine (Finset.sum_map (Finset.Iic i) σ.toEmbedding
    fun j => Real.exp (β * inner ℝ (q (σ i)) (k j - k (σ i)))).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => (Real.exp_pos _).le
  obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_Iic.1 hj')⟩

/-- The replication argument of Step 1. -/
theorem replicate_mem {S : Prop} (hτ : 0 < τ) (hn : n ∈ headLengths S d β τ) {r : ℕ} (hr : 1 ≤ r) :
    r * n ∈ headLengths S d β (τ / r) := by
  obtain ⟨q, k, hq, hk, hS, hw⟩ := hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h := card_mem_headLengths (S := S) (β := β) (div_pos hτ hr0) (ι := Fin r × Fin n) (fun p => q p.2)
    (fun p => k p.2) (fun p => ((p.2 : ℕ) : ℝ)) (fun p => hq _) (fun p => hk _) (fun hs => by rw [hS hs]) fun p => by
      have h1 : (Finset.univ.filter fun p' : Fin r × Fin n => ((p'.2 : ℕ) : ℝ) ≤ ((p.2 : ℕ) : ℝ))
          = Finset.univ ×ˢ Finset.Iic p.2 := by
        ext p'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Iic, Nat.cast_le,
          Fin.le_def]
      rw [h1, Finset.sum_product]
      have h2 := (le_causalWeight_iff hτ q k p.2).1 (hw p.2)
      rw [rowSum] at h2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [one_div_div]
      calc _ ≤ (r : ℝ) * (1 / τ) := mul_le_mul_of_nonneg_left h2 hr0.le
        _ = _ := by ring
  simpa using h

/-- The finiteness argument of Step 1. -/
theorem exists_length_bound (hd : 1 ≤ d) (hβ : 0 < β) :
    ∃ B : ℝ, ∀ τ, 0 < τ → ∀ n ∈ separateLengths d β τ, τ * n ≤ B := by
  classical
  obtain ⟨M, l, hl⟩ := exists_cells hd (one_div_pos.2 hβ)
  refine ⟨M * Real.exp 1, fun τ hτ n hn => ?_⟩
  obtain ⟨q, k, hq, hk, hw⟩ := hn
  let l' : Fin n → Fin M := fun i => l ⟨k i, mem_sphere_zero_iff_norm.2 (hk i)⟩
  have h1 : ∀ c : Fin M, ((Finset.univ.filter fun i => l' i = c).card : ℝ) ≤ Real.exp 1 / τ := fun c => by
    rcases (Finset.univ.filter fun i => l' i = c).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    · set F := Finset.univ.filter fun i => l' i = c
      have hi := F.max'_mem h0
      set i := F.max' h0
      have h2 := (le_causalWeight_iff hτ q k i).1 (hw i)
      have h3 : (F.card : ℝ) * Real.exp (-1) ≤ rowSum β q k i := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_Iic.2 (F.le_max' j hj)) fun j _ _ => (Real.exp_pos _).le)
        rw [Real.exp_le_exp]
        have h4 := hl _ _ ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hi).2.symm)
        have h8 : |inner ℝ (q i) (k j - k i)| ≤ 1 / β := by
          refine (abs_real_inner_le_norm (q i) (k j - k i)).trans ?_
          rw [hq, one_mul]
          exact h4
        have h5 := (abs_le.1 h8).1
        have h6 := mul_le_mul_of_nonneg_left h5 hβ.le
        rwa [mul_neg, mul_one_div_cancel hβ.ne'] at h6
      have h7 := h3.trans h2
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h7
      refine h7.trans_eq ?_
      ring
  have h2 : (n : ℝ) ≤ M * (Real.exp 1 / τ) := by
    have h3 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (f := l')
      (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    rw [h3]
    push_cast
    refine (Finset.sum_le_sum fun c _ => h1 c).trans_eq ?_
    simp
  calc τ * n ≤ τ * (M * (Real.exp 1 / τ)) := mul_le_mul_of_nonneg_left h2 hτ.le
    _ = _ := by field_simp

theorem headLengths_replicates (S : Prop) (hd : 1 ≤ d) (hβ : 0 < β) :
    ∃ B, Replicates (headLengths S d β) B := by
  obtain ⟨B, hB⟩ := exists_length_bound hd hβ
  refine ⟨B, fun τ _ => ?_, fun τ τ' _ h n hn => ?_, fun τ hτ n hn r hr => replicate_mem hτ hn hr,
    fun τ hτ n hn => hB τ hτ n (headLengths_subset _ _ _ _ hn)⟩
  · exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun i => i.elim0⟩
  · obtain ⟨q, k, hq, hk, hS, hw⟩ := hn
    exact ⟨q, k, hq, hk, hS, fun i => h.trans (hw i)⟩

/-- `limsup τ N(τ)` for both kinds of heads. -/
def headLimit (S : Prop) (d : ℕ) (β : ℝ) : ℝ :=
  limsup (fun τ : ℝ => τ * (sSup (headLengths S d β τ) : ℕ)) (𝓝[>] 0)

theorem headLimit_false (d : ℕ) (β : ℝ) : headLimit False d β = separateLimit d β := by
  simp only [headLimit, headLengths_false, separateLimit, separateMax]

theorem headLimit_true (d : ℕ) (β : ℝ) : headLimit True d β = sharedLimit d β := by
  simp only [headLimit, headLengths_true, sharedLimit, sharedMax]

theorem isGreatest_headLengths (S : Prop) (hd : 1 ≤ d) (hβ : 0 < β) (hτ : 0 < τ) :
    IsGreatest (headLengths S d β τ) (sSup (headLengths S d β τ)) := by
  obtain ⟨B, h⟩ := headLengths_replicates S hd hβ
  exact h.isGreatest hτ

theorem tendsto_headLimit (S : Prop) (hd : 1 ≤ d) (hβ : 0 < β) :
    Tendsto (fun τ : ℝ => τ * (sSup (headLengths S d β τ) : ℕ)) (𝓝[>] 0) (𝓝 (headLimit S d β)) := by
  obtain ⟨B, h⟩ := headLengths_replicates S hd hβ
  exact h.tendsto.1

theorem le_headLimit {S : Prop} (hd : 1 ≤ d) (hβ : 0 < β) (hτ : 0 < τ) (hn : n ∈ headLengths S d β τ) :
    τ * n ≤ headLimit S d β := by
  obtain ⟨B, h⟩ := headLengths_replicates S hd hβ
  exact h.tendsto.2.1 τ hτ n hn

theorem headLimit_le {S : Prop} (hd : 1 ≤ d) (hβ : 0 < β) {b : ℝ}
    (hb : ∀ τ, 0 < τ → ∀ n ∈ headLengths S d β τ, τ * n ≤ b) : headLimit S d β ≤ b := by
  obtain ⟨B, h⟩ := headLengths_replicates S hd hβ
  exact h.tendsto.2.2 b hb

/-- The supremum in part (0), for both kinds of heads. -/
theorem isLUB_headLimit (S : Prop) (hd : 1 ≤ d) (hβ : 0 < β) :
    IsLUB {r : ℝ | ∃ (n : ℕ) (q k : Fin n → Vec d), 1 ≤ n ∧ (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ (S → q = k) ∧
      r = n * ⨅ i, causalWeight β q k i} (headLimit S d β) := by
  constructor
  · rintro _ ⟨n, q, k, hn, hq, hk, hS, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => causalWeight β q k i)
    have h0 : 0 < ⨅ i, causalWeight β q k i := by
      rw [← hi, causalWeight_eq]
      exact one_div_pos.2 (rowSum_pos _ _ _ _)
    rw [mul_comm]
    exact le_headLimit hd hβ h0 ⟨q, k, hq, hk, hS, fun i => ciInf_le (Set.finite_range _).bddBelow i⟩
  · intro b hb
    refine headLimit_le hd hβ fun τ hτ n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · obtain ⟨x, hx⟩ := exists_unit hd
      have h1 := hb ⟨1, fun _ => x, fun _ => x, le_rfl, fun _ => hx, fun _ => hx, fun _ => rfl, rfl⟩
      have h2 : (0 : ℝ) ≤ ⨅ i, causalWeight β (fun _ : Fin 1 => x) (fun _ => x) i := Real.iInf_nonneg fun i => by
        rw [causalWeight_eq]
        exact (one_div_pos.2 (rowSum_pos _ _ _ _)).le
      push_cast at h1 ⊢
      linarith
    · obtain ⟨q, k, hq, hk, hS, hw⟩ := hn
      have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      refine le_trans ?_ (hb ⟨n, q, k, hn0, hq, hk, hS, rfl⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_ciInf hw) (Nat.cast_nonneg n)

/-- The upper bound for shared heads in Step 2, with `2 C` in place of `(2 - τ) C`. -/
theorem shared_length_le (hd : 1 ≤ d) (hβ : 0 < β) (hτ : 0 < τ) (hn : n ∈ sharedLengths d β τ) :
    τ * n ≤ 2 * capacityConst d β := by
  obtain ⟨k, hk, hw⟩ := hn
  have hC := capacityConst_pos hd hβ.le
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, mul_zero]
    positivity
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 := sum_kern_ge hd hβ hk
  rw [Fintype.card_fin] at h1
  have h2 : ∑ i, ∑ j, kern β (k i) (k j) ≤ 2 * ∑ i, rowSum β k k i := by
    have h3 : ∑ i, ∑ j ∈ Finset.Ici i, kern β (k i) (k j) = ∑ i, rowSum β k k i := by
      simp_rw [rowSum_shared hk]
      refine (Finset.sum_comm' (s := Finset.univ) (t := fun i => Finset.Ici i) (t' := Finset.univ)
        (s' := fun j => Finset.Iic j) (by simp)).trans ?_
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => kern_comm _ _ _
    rw [two_mul]
    nth_rw 1 [← h3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 : (Finset.univ : Finset (Fin n)) = Finset.Ici i ∪ Finset.Iic i := by
      ext j
      simp [le_total]
    rw [rowSum_shared hk, h4, ← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (kern_pos _ _ _).le)
  have h5 : ∑ i, rowSum β k k i ≤ n * (1 / τ) := by
    refine (Finset.sum_le_sum fun i _ => (le_causalWeight_iff hτ k k i).1 (hw i)).trans_eq ?_
    simp
  have h6 : (n : ℝ) ^ 2 / capacityConst d β ≤ 2 * (n * (1 / τ)) := by linarith
  rw [div_le_iff₀ hC] at h6
  have h7 : (n : ℝ) * (τ * n) ≤ n * (2 * capacityConst d β) := by
    calc (n : ℝ) * (τ * n) = τ * (n : ℝ) ^ 2 := by ring
      _ ≤ τ * (2 * (n * (1 / τ)) * capacityConst d β) := mul_le_mul_of_nonneg_left h6 hτ.le
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h7 hn1

theorem sharedLimit_le (hd : 1 ≤ d) (hβ : 0 < β) : sharedLimit d β ≤ 2 * capacityConst d β := by
  rw [← headLimit_true]
  exact headLimit_le hd hβ fun τ hτ n hn => shared_length_le hd hβ hτ (by rwa [headLengths_true] at hn)

end CausalMaskSeparateQueriesBeatSharedOnes
