/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Module

/-!
# The volume of a difference body

`|D| ≤ 4^n |L|` for compact convex `L` in `ℝ^n` of positive volume and `D = L - L`. This is the inequality of Rogers
and Shephard with `4^n` in place of the binomial coefficient, which is all that Step 8 (e) of the written proof
uses. The proof is short: the integral of `|L ∩ (x + L)|` over all `x` in `ℝ^n` is `|L|²`, and for `x ∈ D/2` that
set contains a translate of `L/2`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {n : ℕ}

theorem lintegral_inter_translate {L : Set (EuclideanSpace ℝ (Fin n))} (hL : MeasurableSet L) :
    ∫⁻ x, volume {y | y ∈ L ∧ y - x ∈ L} = volume L * volume L := by
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.2 ∈ L ∧ p.2 - p.1 ∈ L} :=
    (measurable_snd hL).inter ((measurable_snd.sub measurable_fst) hL)
  have h1 := Measure.prod_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := volume) hm
  have h2 := Measure.prod_apply_symm (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := volume) hm
  have h3 : ∀ y, volume ((fun x => (x, y)) ⁻¹'
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.2 ∈ L ∧ p.2 - p.1 ∈ L})
      = L.indicator (fun _ => volume L) y := fun y => by
    by_cases hy : y ∈ L
    · rw [Set.indicator_of_mem hy]
      have : (fun x => (x, y)) ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.2 ∈ L ∧ p.2 - p.1 ∈ L} = (fun x => y - x) ⁻¹' L := by
        ext x
        simp [hy]
      rw [this]
      exact (Measure.measurePreserving_sub_left volume y).measure_preimage hL.nullMeasurableSet
    · rw [Set.indicator_of_notMem hy]
      have : (fun x => (x, y)) ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.2 ∈ L ∧ p.2 - p.1 ∈ L} = ∅ := by
        ext x
        simp [hy]
      rw [this, measure_empty]
  simp only [h3] at h2
  rw [lintegral_indicator hL, setLIntegral_const] at h2
  exact h1.symm.trans h2

theorem volume_difference_le {L : Set (EuclideanSpace ℝ (Fin n))} (hc : Convex ℝ L) (hk : IsCompact L)
    (h0 : volume L ≠ 0) :
    volume {x | ∃ a ∈ L, ∃ b ∈ L, x = a - b} ≤ 4 ^ n * volume L := by
  set D := {x | ∃ a ∈ L, ∃ b ∈ L, x = a - b} with hD
  have hDc : IsCompact D := by
    have : D = (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 - p.2) '' (L ×ˢ L) := by
      ext x
      simp only [hD, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [this]
    exact (hk.prod hk).image (by fun_prop)
  have hfin : volume L ≠ ∞ := hk.measure_lt_top.ne
  have hhalf : ∀ S : Set (EuclideanSpace ℝ (Fin n)), volume ((2⁻¹ : ℝ) • S) = (2 ^ n)⁻¹ * volume S := fun S => by
    rw [Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin, abs_of_nonneg (by positivity), inv_pow,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h1 : ∀ x ∈ (2⁻¹ : ℝ) • D, volume ((2⁻¹ : ℝ) • L) ≤ volume {y | y ∈ L ∧ y - x ∈ L} := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [← measure_preimage_add_right volume (-((2⁻¹ : ℝ) • a)) ((2⁻¹ : ℝ) • L)]
    refine measure_mono ?_
    rintro y ⟨l, hl, hly⟩
    have hy : y = (2⁻¹ : ℝ) • l + (2⁻¹ : ℝ) • a := by
      simp only at hly
      rw [hly]
      abel
    refine ⟨hy ▸ hc hl ha (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have h2 : y - (2⁻¹ : ℝ) • (a - b) = (2⁻¹ : ℝ) • l + (2⁻¹ : ℝ) • b := by
      rw [hy]
      module
    simp only [h2]
    exact hc hl hb (by norm_num) (by norm_num) (by norm_num)
  have h2 : volume ((2⁻¹ : ℝ) • D) * volume ((2⁻¹ : ℝ) • L) ≤ volume L * volume L := by
    rw [← lintegral_inter_translate hk.measurableSet, mul_comm, ← setLIntegral_const]
    exact (setLIntegral_mono' (hDc.smul _).measurableSet h1).trans (setLIntegral_le_lintegral _ _)
  rw [hhalf, hhalf] at h2
  have h3 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h4 : (2 ^ n : ℝ≥0∞) ≠ ∞ := by finiteness
  have h5 : volume D * volume L ≤ 4 ^ n * volume L * volume L := by
    have h6 := mul_le_mul_right h2 (2 ^ n * 2 ^ n)
    have h7 : (2 ^ n * 2 ^ n : ℝ≥0∞) * ((2 ^ n)⁻¹ * volume D * ((2 ^ n)⁻¹ * volume L))
        = ((2 ^ n) * (2 ^ n)⁻¹) * ((2 ^ n) * (2 ^ n)⁻¹) * (volume D * volume L) := by ring
    rw [h7, ENNReal.mul_inv_cancel h3 h4, one_mul, one_mul, ← mul_pow] at h6
    refine h6.trans_eq ?_
    norm_num
    ring
  exact (ENNReal.mul_le_mul_iff_left h0 hfin).1 h5

end CausalMaskSeparateQueriesBeatSharedOnes
