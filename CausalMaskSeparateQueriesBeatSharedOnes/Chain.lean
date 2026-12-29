/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Slices
public import Mathlib.Analysis.MeanInequalities

/-!
# The length of a chain on the sphere

For `d ≥ 2` and `0 < w ≤ 1/4`, every `w`-chain on the unit sphere of `ℝ^d` has length at most `K_d w^{-d/2}` with
`K_d = chainConst d`. This is the upper bound in Step 8 of the written proof: the areas of the sets `R_i` add up to at
most the area of the sphere, the volumes of the sets `V_i` add up to at most `9 κ_d / w`, and each product of an area and
a volume is at least `a_d w^{d-1}`. The first vector of the chain is counted too, so the summand `1` of the written proof
is not needed. For `0 < w ≤ 1` the lengths of the `w`-chains are bounded, so a longest one exists.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d m n : ℕ} {w : ℝ}

theorem ballVolume_pos (hm : 1 ≤ m) : 0 < ballVolume m := by
  rw [← volume_unitBall hm]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem chainA_pos (hd : 2 ≤ d) : 0 < chainA d := by
  have h1 := ballVolume_pos (m := d - 1) (by omega)
  have h2 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  unfold chainA
  positivity

theorem chainConst_pos (hd : 2 ≤ d) : 0 < chainConst d := by
  have h1 := ballVolume_pos (m := d) (by omega)
  have h2 := chainA_pos hd
  have h3 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold chainConst
  positivity

theorem freeSet_anti (w : ℝ) {S S' : Set (Vec d)} (h : S ⊆ S') : freeSet w S' ⊆ freeSet w S := by
  rintro ζ ⟨p, hp, hS⟩
  exact ⟨p, hp, fun y hy => hS y (h hy)⟩

/-- The count behind (8.2): a vector `p` lies in at most `9 / w` of the sets `V_i`. -/
theorem card_slices_le (hw : 0 < w) (hw1 : w ≤ 1) {x : Fin m → Vec d} (hx : ∀ i, ‖x i‖ = 1) {p : Vec d}
    (hp : ‖p‖ ≤ 1) (I : Finset (Fin m)) (hI : ∀ i ∈ I, p ∈ slice (w / 4) (x '' Set.Iio i) (x i)) :
    (I.card : ℝ) ≤ 9 / w := by
  let f : Fin m → ℝ := fun i => (inner ℝ p (x i) + 1) * (4 / w)
  have hb : ∀ i, |inner ℝ p (x i)| ≤ 1 := fun i => (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact hp)
  have hf0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (by linarith [(abs_le.1 (hb i)).1]) (by positivity)
  have hf8 : ∀ i, f i ≤ 8 / w := fun i => by
    have h1 : f i ≤ 2 * (4 / w) := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hb i)).2]) (by positivity)
    refine h1.trans_eq ?_
    ring
  have hstep : ∀ i ∈ I, ∀ j < i, ⌊f j⌋₊ < ⌊f i⌋₊ := fun i hi j hj => by
    have h1 := (hI i hi).2 (x j) ⟨j, hj, rfl⟩
    rw [inner_sub_right] at h1
    have h2 : f j + 1 ≤ f i := by
      have h3 : w / 4 * (4 / w) = 1 := by field_simp
      have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 / w by positivity)
      rw [h3] at h4
      simp only [f]
      linarith
    have h5 := Nat.floor_le_floor h2
    rw [Nat.floor_add_one (hf0 j)] at h5
    exact h5
  have h1 : I.card ≤ (Finset.range (⌊8 / w⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⌊f i⌋₊) (fun i _ => ?_) fun i hi j hj hij => ?_
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (hf8 i))))
    · rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hstep j hj i h).ne
      · exact h
      · exact absurd hij (hstep i hi j h).ne'
  rw [Finset.card_range] at h1
  have h2 : (I.card : ℝ) ≤ ⌊8 / w⌋₊ + 1 := by exact_mod_cast h1
  have h3 := Nat.floor_le (show 0 ≤ 8 / w by positivity)
  have h4 : 1 ≤ 1 / w := (one_le_div hw).2 hw1
  have h5 : 9 / w = 8 / w + 1 / w := by ring
  linarith

/-- The budget (8.2). -/
theorem sum_volume_slices_le (hw : 0 < w) (hw1 : w ≤ 1) {x : Fin m → Vec d} (hx : ∀ i, ‖x i‖ = 1) :
    ∑ i, volume (slice (w / 4) (x '' Set.Iio i) (x i))
      ≤ ENNReal.ofReal (9 / w) * volume (Metric.closedBall (0 : Vec d) 1) := by
  classical
  have hm : ∀ i, MeasurableSet (slice (w / 4) (x '' Set.Iio i) (x i)) := fun i =>
    (isCompact_slice _ _ _).measurableSet
  have h1 : ∀ i, volume (slice (w / 4) (x '' Set.Iio i) (x i))
      = ∫⁻ p, (slice (w / 4) (x '' Set.Iio i) (x i)).indicator 1 p := fun i => (lintegral_indicator_one (hm i)).symm
  simp_rw [h1]
  rw [← lintegral_finsetSum _ fun i _ => measurable_one.indicator (hm i),
    ← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ Metric.closedBall (0 : Vec d) 1
  · rw [Set.indicator_of_mem hp]
    have h2 := card_slices_le hw hw1 hx (mem_closedBall_zero_iff.1 hp)
      (Finset.univ.filter fun i => p ∈ slice (w / 4) (x '' Set.Iio i) (x i)) fun i hi => (Finset.mem_filter.1 hi).2
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h2
  · rw [Set.indicator_of_notMem hp]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hp ?_) _)
    exact mem_closedBall_zero_iff.2 h.1

/-- The budget (8.1). -/
theorem sum_area_le (w : ℝ) (x : Fin m → Vec d) :
    ∑ i, (volume : Measure (Vec d)).toSphere
        (freeSet w (x '' Set.Iio i) \ freeSet w (insert (x i) (x '' Set.Iio i)))
      ≤ (volume : Measure (Vec d)).toSphere Set.univ := by
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion]
  · exact measure_mono (Set.subset_univ _)
  · have h : ∀ i j : Fin m, i < j → Disjoint (freeSet w (x '' Set.Iio i) \ freeSet w (insert (x i) (x '' Set.Iio i)))
        (freeSet w (x '' Set.Iio j) \ freeSet w (insert (x j) (x '' Set.Iio j))) := fun i j hij => by
      refine Set.disjoint_left.2 fun ζ h1 h2 => h1.2 (freeSet_anti w ?_ h2.1)
      refine Set.insert_subset ⟨i, hij, rfl⟩ ?_
      exact Set.image_mono fun k hk => lt_trans hk hij
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact h i j h1
    · exact (h j i h1).symm
  · exact fun i => (isClosed_freeSet _ _).measurableSet.diff (isClosed_freeSet _ _).measurableSet

/-- The upper bound of Step 8, without the summand `1`. -/
theorem chain_length_le (hd : 2 ≤ d) (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hm : m ∈ chainLengths d w) :
    (m : ℝ) ≤ chainConst d * w ^ (-((d : ℝ) / 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨x, hx, p, hp, h⟩ := hm
  set μ := (volume : Measure (Vec (n + 1))).toSphere
  let A : Fin m → ℝ := fun i => (μ (freeSet w (x '' Set.Iio i) \ freeSet w (insert (x i) (x '' Set.Iio i)))).toReal
  let V : Fin m → ℝ := fun i => (volume (slice (w / 4) (x '' Set.Iio i) (x i))).toReal
  have hAfin : ∀ i, μ (freeSet w (x '' Set.Iio i) \ freeSet w (insert (x i) (x '' Set.Iio i))) ≠ ∞ := fun i =>
    measure_ne_top _ _
  have hVfin : ∀ i, volume (slice (w / 4) (x '' Set.Iio i) (x i)) ≠ ∞ := fun i =>
    (isCompact_slice _ _ _).measure_lt_top.ne
  have hκ := ballVolume_pos (m := n + 1) (by omega)
  have ha := chainA_pos hd
  have hball : (volume (Metric.closedBall (0 : Vec (n + 1)) 1)).toReal = ballVolume (n + 1) := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_unitBall (by omega)]
  have h1 : ∀ i, chainA (n + 1) * w ^ n ≤ A i * V i := fun i => by
    have h2 := area_mul_volume_ge hn hw hw4 (S := x '' Set.Iio i) (x := x i) (q := p i)
      (by rintro _ ⟨j, _, rfl⟩; exact hx j) (hx i) (hp i) (by rintro _ ⟨j, hj, rfl⟩; exact h i j hj)
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (hAfin i) (hVfin i)), ENNReal.toReal_mul] at h2
    exact h2
  have h2 : ∑ i, A i ≤ ((n + 1 : ℕ) : ℝ) * ballVolume (n + 1) := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (sum_area_le w x)
    rw [ENNReal.toReal_sum fun i _ => hAfin i, Measure.toSphere_apply_univ, ENNReal.toReal_mul,
      volume_unitBall (by omega), finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_natCast] at h3
    exact h3
  have h3 : ∑ i, V i ≤ 9 / w * ballVolume (n + 1) := by
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_lt_top.ne)
      (sum_volume_slices_le hw (by linarith) hx)
    rw [ENNReal.toReal_sum fun i _ => hVfin i, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hball] at h4
    exact h4
  have hA0 : ∀ i, 0 ≤ A i := fun i => ENNReal.toReal_nonneg
  have hV0 : ∀ i, 0 ≤ V i := fun i => ENNReal.toReal_nonneg
  have h4 : m * √(chainA (n + 1) * w ^ n)
      ≤ √(((n + 1 : ℕ) : ℝ) * ballVolume (n + 1)) * √(9 / w * ballVolume (n + 1)) := by
    calc m * √(chainA (n + 1) * w ^ n) = ∑ _i : Fin m, √(chainA (n + 1) * w ^ n) := by simp
      _ ≤ ∑ i, √(A i) * √(V i) := Finset.sum_le_sum fun i _ => by
          rw [← Real.sqrt_mul (hA0 i)]
          exact Real.sqrt_le_sqrt (h1 i)
      _ ≤ √(∑ i, A i) * √(∑ i, V i) := Real.sum_sqrt_mul_sqrt_le _ hA0 hV0
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h5 : 0 < √(chainA (n + 1) * w ^ n) := Real.sqrt_pos.2 (by positivity)
  refine le_of_mul_le_mul_right (h4.trans (le_of_eq ?_)) h5
  have hw2 : w ^ (-(((n + 1 : ℕ) : ℝ) / 2)) = √((w ^ (n + 1))⁻¹) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hw.le, ← Real.rpow_mul hw.le]
    congr 1
    ring
  rw [hw2, chainConst]
  have h6 : 3 * ballVolume (n + 1) = √(9 * ballVolume (n + 1) ^ 2) := by
    rw [show 9 * ballVolume (n + 1) ^ 2 = (3 * ballVolume (n + 1)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h6, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem chainLengths_anti {w w' : ℝ} (h : w' ≤ w) : chainLengths d w ⊆ chainLengths d w' := by
  rintro m ⟨x, hx, p, hp, h1⟩
  exact ⟨x, hx, p, hp, fun i j hij => h.trans (h1 i j hij)⟩

theorem isGreatest_chainLengths (hd : 2 ≤ d) (hw : 0 < w) :
    IsGreatest (chainLengths d w) (chainMax d w) := by
  have h0 : 0 < min w (1 / 4) := by positivity
  have hb : BddAbove (chainLengths d w) := ⟨⌊chainConst d * min w (1 / 4) ^ (-((d : ℝ) / 2))⌋₊, fun m hm =>
    Nat.le_floor (chain_length_le hd h0 (min_le_right _ _) (chainLengths_anti (min_le_left _ _) hm))⟩
  have hne : (chainLengths d w).Nonempty :=
    ⟨0, Fin.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact ⟨Nat.sSup_mem hne hb, fun m hm => le_csSup hb hm⟩

end CausalMaskSeparateQueriesBeatSharedOnes
