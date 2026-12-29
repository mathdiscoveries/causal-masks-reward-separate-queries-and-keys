/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Greedy colouring

The colouring of Step 9 of the written proof. If each of the positions `0, …, n-1` has fewer than `D` earlier neighbours,
then `D` colours suffice to give neighbours different colours. So if `n + D > m D` there are `m` positions, in increasing
order, no two of which are neighbours.
-/

@[expose] public section

namespace CausalMaskSeparateQueriesBeatSharedOnes

open scoped Classical in
theorem exists_colouring (R : ℕ → ℕ → Prop) (D : ℕ) (n : ℕ)
    (h : ∀ i < n, ((Finset.range i).filter fun j => R i j).card < D) :
    ∃ c : ℕ → ℕ, (∀ i < n, c i < D) ∧ ∀ i < n, ∀ j < i, R i j → c i ≠ c j := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨c, hc1, hc2⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h1 : (((Finset.range n).filter fun j => R n j).image c).card < (Finset.range D).card := by
      rw [Finset.card_range]
      exact Finset.card_image_le.trans_lt (h n (Nat.lt_succ_self n))
    obtain ⟨a, ha1, ha2⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    have hne : ∀ i < n, Function.update c n a i = c i := fun i hi => Function.update_of_ne hi.ne _ _
    refine ⟨Function.update c n a, fun i hi => ?_, fun i hi j hj hR => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hne i hi]
        exact hc1 i hi
      · rw [Function.update_self]
        exact Finset.mem_range.1 ha1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hne i hi, hne j (hj.trans hi)]
        exact hc2 i hi j hj hR
      · rw [Function.update_self, hne j hj]
        rintro rfl
        exact ha2 (Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hR⟩))

open scoped Classical in
theorem exists_independent {n D m : ℕ} (hm : D * m < n + D) (R : Fin n → Fin n → Prop)
    (h : ∀ i, (Finset.univ.filter fun j => j < i ∧ R i j).card < D) :
    ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j, j < i → ¬ R (f i) (f j) := by
  let R' : ℕ → ℕ → Prop := fun i j => ∃ (hi : i < n) (hj : j < n), R ⟨i, hi⟩ ⟨j, hj⟩
  have hR' : ∀ i < n, ((Finset.range i).filter fun j => R' i j).card < D := fun i hi => by
    refine lt_of_le_of_lt ?_ (h ⟨i, hi⟩)
    refine (Finset.card_le_card fun j hj => ?_).trans
      (Finset.card_image_le (f := Fin.val) (s := Finset.univ.filter fun j => j < ⟨i, hi⟩ ∧ R ⟨i, hi⟩ j))
    obtain ⟨hj1, _, hj2, hR⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_image.2 ⟨⟨j, hj2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj1, hR⟩, rfl⟩
  obtain ⟨c, hc1, hc2⟩ := exists_colouring R' D n fun i hi => by convert hR' i hi
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hm1 : D * (m - 1) < n := by
    have h1 : D * m = D * (m - 1) + D := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    omega
  obtain ⟨a, ha'⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := m - 1)
    (fun i : Fin n => (⟨c i, hc1 i i.2⟩ : Fin D)) (by simpa using hm1)
  have ha := Nat.le_of_pred_lt ha'
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq ha
  refine ⟨S.orderEmbOfFin hcard, (S.orderEmbOfFin hcard).strictMono, fun i j hij hR => ?_⟩
  have h1 : ∀ i, c (S.orderEmbOfFin hcard i) = a := fun i =>
    congrArg Fin.val (Finset.mem_filter.1 (hS (S.orderEmbOfFin_mem hcard i))).2
  refine hc2 _ (S.orderEmbOfFin hcard i).2 _ ((S.orderEmbOfFin hcard).strictMono hij) ⟨Fin.is_lt _, Fin.is_lt _, hR⟩ ?_
  rw [h1, h1]

end CausalMaskSeparateQueriesBeatSharedOnes
