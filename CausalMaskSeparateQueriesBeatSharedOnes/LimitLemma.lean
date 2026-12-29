/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Limits that are suprema

Let `L τ` be a set of natural numbers for each real `τ`. For `τ > 0` suppose that `0 ∈ L τ`, that `L` only grows when
`τ` decreases, that `n ∈ L τ` implies `r n ∈ L (τ/r)` for every natural number `r ≥ 1`, and that `τ n ≤ B` for all
`n ∈ L τ`. Then for `τ > 0` the largest element of `L τ` exists, and `τ · max L τ` tends as `τ → 0+` to the supremum of
all products `τ n` with `τ > 0` and `n ∈ L τ`. This is the argument of Step 1 of the written proof without the heads.
-/

@[expose] public section

open Filter Topology

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-- The hypotheses of this file on the family `L`, with the bound `B`. -/
structure Replicates (L : ℝ → Set ℕ) (B : ℝ) : Prop where
  zero_mem : ∀ τ, 0 < τ → 0 ∈ L τ
  anti : ∀ τ τ', 0 < τ' → τ' ≤ τ → L τ ⊆ L τ'
  replicate : ∀ τ, 0 < τ → ∀ n ∈ L τ, ∀ r : ℕ, 1 ≤ r → r * n ∈ L (τ / r)
  bound : ∀ τ, 0 < τ → ∀ n ∈ L τ, τ * n ≤ B

variable {L : ℝ → Set ℕ} {B : ℝ}

theorem Replicates.isGreatest (h : Replicates L B) {τ : ℝ} (hτ : 0 < τ) : IsGreatest (L τ) (sSup (L τ)) := by
  have hb : BddAbove (L τ) := ⟨⌊B / τ⌋₊, fun n hn => Nat.le_floor (by
    rw [le_div_iff₀ hτ, mul_comm]
    exact h.bound τ hτ n hn)⟩
  exact ⟨Nat.sSup_mem ⟨0, h.zero_mem τ hτ⟩ hb, fun n hn => le_csSup hb hn⟩

theorem Replicates.tendsto (h : Replicates L B) :
    Tendsto (fun τ : ℝ => τ * (sSup (L τ) : ℕ)) (𝓝[>] 0)
        (𝓝 (limsup (fun τ : ℝ => τ * (sSup (L τ) : ℕ)) (𝓝[>] 0))) ∧
      (∀ τ, 0 < τ → ∀ n ∈ L τ, τ * n ≤ limsup (fun τ : ℝ => τ * (sSup (L τ) : ℕ)) (𝓝[>] 0)) ∧
      ∀ b, (∀ τ, 0 < τ → ∀ n ∈ L τ, τ * n ≤ b) → limsup (fun τ : ℝ => τ * (sSup (L τ) : ℕ)) (𝓝[>] 0) ≤ b := by
  let A : Set ℝ := {t | ∃ τ, 0 < τ ∧ ∃ n ∈ L τ, t = τ * n}
  have hA0 : A.Nonempty := ⟨_, 1, one_pos, 0, h.zero_mem 1 one_pos, rfl⟩
  have hAb : BddAbove A := ⟨B, by
    rintro _ ⟨τ, hτ, n, hn, rfl⟩
    exact h.bound τ hτ n hn⟩
  have hle : ∀ τ, 0 < τ → ∀ n ∈ L τ, τ * n ≤ sSup A := fun τ hτ n hn => le_csSup hAb ⟨τ, hτ, n, hn, rfl⟩
  have hlim : Tendsto (fun τ : ℝ => τ * (sSup (L τ) : ℕ)) (𝓝[>] 0) (𝓝 (sSup A)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨τ, hτ, n, hn, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hA0 ha
      have hc : Tendsto (fun τ' : ℝ => (τ - τ') * n) (𝓝[>] 0) (𝓝 (τ * n)) := by
        have : Tendsto (fun τ' : ℝ => (τ - τ') * n) (𝓝 0) (𝓝 ((τ - 0) * n)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (lt_mem_nhds hlt), Ioc_mem_nhdsGT hτ] with τ' h1 h2
      refine h1.trans_le ?_
      have h3 : 1 ≤ τ / τ' := (one_le_div h2.1).2 h2.2
      have h4 : 1 ≤ ⌊τ / τ'⌋₊ := (Nat.one_le_floor_iff _).2 h3
      have h5 : (0 : ℝ) < ⌊τ / τ'⌋₊ := by exact_mod_cast h4
      have h6 : (⌊τ / τ'⌋₊ : ℝ) ≤ τ / τ' := Nat.floor_le (by positivity)
      have h7 : τ' ≤ τ / ⌊τ / τ'⌋₊ := by
        rw [le_div_iff₀ h5]
        rw [le_div_iff₀ h2.1] at h6
        linarith
      have h8 := (h.isGreatest h2.1).2 (h.anti _ _ h2.1 h7 (h.replicate τ hτ n hn _ h4))
      have h9 : ((⌊τ / τ'⌋₊ * n : ℕ) : ℝ) ≤ (sSup (L τ') : ℕ) := by exact_mod_cast h8
      push_cast at h9
      have h10 : τ - τ' ≤ τ' * ⌊τ / τ'⌋₊ := by
        have h11 := (Nat.sub_one_lt_floor (τ / τ')).le
        have h12 := mul_le_mul_of_nonneg_left h11 h2.1.le
        rwa [mul_sub, mul_div_cancel₀ _ h2.1.ne', mul_one] at h12
      calc (τ - τ') * n ≤ τ' * ⌊τ / τ'⌋₊ * n := mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg n)
        _ = τ' * (⌊τ / τ'⌋₊ * n) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 h2.1.le
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hle τ hτ _ (h.isGreatest hτ).1).trans_lt ha
  rw [hlim.limsup_eq]
  refine ⟨hlim, hle, fun b hb => csSup_le hA0 ?_⟩
  rintro _ ⟨τ, hτ, n, hn, rfl⟩
  exact hb τ hτ n hn

end CausalMaskSeparateQueriesBeatSharedOnes
