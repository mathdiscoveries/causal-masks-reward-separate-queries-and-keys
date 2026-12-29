/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Area
public import CausalMaskSeparateQueriesBeatSharedOnes.John
public import CausalMaskSeparateQueriesBeatSharedOnes.RogersShephard

/-!
# The product of an area and a volume along a chain

The claim in Step 8 of the written proof, in `ℝ^d` with `d = n + 1` and `n ≥ 1`. Let `0 < w ≤ 1/4`, let `S` be a set of
unit vectors and `x` a unit vector, and let `q` with `|q| ≤ 1` satisfy `⟨q, x - y⟩ ≥ w` for all `y ∈ S`. Let `Free S` be
the set of unit vectors `ζ` for which some `p` with `|p| ≤ 1` has `⟨p, ζ - y⟩ ≥ w/2` for all `y ∈ S`. Then the surface
area of `Free S ∖ Free (S ∪ {x})`, times the volume of the set of all `p` with `|p| ≤ 1` and `⟨p, x - y⟩ ≥ w/4` for all
`y ∈ S`, is at least `a_d w^{d-1}`.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise ENNReal

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

variable {d n : ℕ} {w : ℝ}

/-- `Free_i` of Step 8, for the set `S = {x_1, …, x_i}`. -/
def freeSet (w : ℝ) (S : Set (Vec d)) : Set (Sph d) :=
  {ζ | ∃ p : Vec d, ‖p‖ ≤ 1 ∧ ∀ y ∈ S, w / 2 ≤ inner ℝ p ((ζ : Vec d) - y)}

/-- `V_i` of Step 8, for `x = x_i` and `S = {x_1, …, x_{i-1}}`. With `w/2` in place of `w/4` it is the set `W` there. -/
def slice (a : ℝ) (S : Set (Vec d)) (x : Vec d) : Set (Vec d) :=
  {p | ‖p‖ ≤ 1 ∧ ∀ y ∈ S, a ≤ inner ℝ p (x - y)}

theorem isClosed_freeSet (w : ℝ) (S : Set (Vec d)) : IsClosed (freeSet w S) := by
  let Z : Set (Vec d × Sph d) := (Metric.closedBall 0 1 ×ˢ Set.univ) ∩
    ⋂ y ∈ S, {z | w / 2 ≤ inner ℝ z.1 ((z.2 : Vec d) - y)}
  have hZ : IsCompact Z := ((isCompact_closedBall 0 1).prod isCompact_univ).inter_right
    (isClosed_biInter fun y _ => isClosed_le continuous_const (by fun_prop))
  have h : freeSet w S = Prod.snd '' Z := by
    ext ζ
    simp only [freeSet, Z, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, mem_closedBall_zero_iff,
      Set.mem_univ, and_true, Set.mem_iInter, Prod.exists]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, ζ, ⟨hp, h⟩, rfl⟩
    · rintro ⟨p, ζ', ⟨hp, h⟩, rfl⟩
      exact ⟨p, hp, h⟩
  rw [h]
  exact (hZ.image continuous_snd).isClosed

theorem isCompact_slice (a : ℝ) (S : Set (Vec d)) (x : Vec d) : IsCompact (slice a S x) := by
  have h : slice a S x = Metric.closedBall 0 1 ∩ ⋂ y ∈ S, {p | a ≤ inner ℝ p (x - y)} := by
    ext p
    simp [slice]
  rw [h]
  exact (isCompact_closedBall 0 1).inter_right
    (isClosed_biInter fun y _ => isClosed_le continuous_const (by fun_prop))

theorem convex_slice (a : ℝ) (S : Set (Vec d)) (x : Vec d) : Convex ℝ (slice a S x) := by
  rintro p ⟨hp, hp'⟩ p' ⟨hq, hq'⟩ s t hs ht hst
  refine ⟨?_, fun y hy => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hp' y hy) hs) (mul_le_mul_of_nonneg_left (hq' y hy) ht)

/-- The identity (0.1) of the written proof. -/
theorem inner_self_sub {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : inner ℝ x (x - y) = ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hx, hy]
  ring

/-- Step 8 (a). -/
theorem closedBall_subset_slice (hw : 0 < w) (hw4 : w ≤ 1 / 4) {S : Set (Vec d)} (hS : ∀ y ∈ S, ‖y‖ = 1)
    {x q : Vec d} (hx : ‖x‖ = 1) (hq : ‖q‖ ≤ 1) (hqS : ∀ y ∈ S, w ≤ inner ℝ q (x - y)) {v : Vec d}
    (hv : ‖v‖ ≤ √w / 4) : (3 / 4 : ℝ) • q + (1 / 8 : ℝ) • x + v ∈ slice (w / 2) S x := by
  have hsw := Real.sq_sqrt hw.le
  have hsw0 := Real.sqrt_nonneg w
  have hsw1 : √w ≤ 1 / 2 := by nlinarith
  refine ⟨?_, fun y hy => ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul, hx, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    linarith
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_sub hx (hS y hy)]
    have h1 := hqS y hy
    have h2 := (abs_le.1 (abs_real_inner_le_norm v (x - y))).1
    have h3 := mul_le_mul_of_nonneg_right hv (norm_nonneg (x - y))
    nlinarith [sq_nonneg (‖x - y‖ / 4 - √w / 2)]

/-- Step 8 (b), the capture. -/
theorem capture (hw : 0 < w) {S : Set (Vec d)} {x q : Vec d} (hq : ‖q‖ ≤ 1)
    (hqS : ∀ y ∈ S, w ≤ inner ℝ q (x - y)) {ζ : Sph d}
    (h : ∀ p ∈ slice (w / 2) S x, |inner ℝ p ((ζ : Vec d) - x)| < w / 8) :
    ζ ∈ freeSet w S \ freeSet w (insert x S) := by
  have hqW : q ∈ slice (w / 2) S x := ⟨hq, fun y hy => by linarith [hqS y hy]⟩
  have hq8 := abs_lt.1 (h q hqW)
  have hsplit : ∀ p y : Vec d, inner ℝ p ((ζ : Vec d) - y) = inner ℝ p (x - y) + inner ℝ p ((ζ : Vec d) - x) :=
    fun p y => by
      rw [← inner_add_right]
      congr 1
      abel
  refine ⟨⟨q, hq, fun y hy => ?_⟩, ?_⟩
  · rw [hsplit]
    linarith [hqS y hy]
  · rintro ⟨p', hp', hpS⟩
    set M := inner ℝ p' ((ζ : Vec d) - x) with hM
    have hM2 : w / 2 ≤ M := hpS x (Set.mem_insert _ _)
    have hM0 : 0 < M := by linarith
    set l := w / (4 * M) with hl
    have hlM : l * M = w / 4 := by
      rw [hl]
      field_simp
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 / 2 := by
      rw [hl, div_le_iff₀ (by positivity)]
      linarith
    have hmem : (1 - l) • q + l • p' ∈ slice (w / 2) S x := by
      refine ⟨?_, fun y hy => ?_⟩
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hl0.le]
        nlinarith
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1 := hpS y (Set.mem_insert_of_mem _ hy)
        rw [hsplit, ← hM] at h1
        have h2 := mul_le_mul_of_nonneg_left (hqS y hy) (show 0 ≤ 1 - l by linarith)
        have h3 := mul_le_mul_of_nonneg_left (show w / 2 - M ≤ inner ℝ p' (x - y) by linarith) hl0.le
        nlinarith
    have h4 := (abs_lt.1 (h _ hmem)).2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hM, hlM] at h4
    have h5 : -(w / 8) < (1 - l) * inner ℝ q ((ζ : Vec d) - x) := by nlinarith [hq8.1]
    linarith

/-- The body `L = ⋃_{0 ≤ t ≤ 1} t W'` of Step 8 (c). -/
def coneHull (W' : Set (Vec n)) : Set (Vec n) := (fun p : ℝ × Vec n => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ W')

theorem isCompact_coneHull {W' : Set (Vec n)} (h : IsCompact W') : IsCompact (coneHull W') :=
  (isCompact_Icc.prod h).image (by fun_prop)

theorem subset_coneHull (W' : Set (Vec n)) : W' ⊆ coneHull W' := fun u hu =>
  ⟨(1, u), ⟨⟨zero_le_one, le_rfl⟩, hu⟩, one_smul _ _⟩

theorem zero_mem_coneHull {W' : Set (Vec n)} (h : W'.Nonempty) : (0 : Vec n) ∈ coneHull W' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨(0, u), ⟨⟨le_rfl, zero_le_one⟩, hu⟩, zero_smul _ _⟩

theorem convex_coneHull {W' : Set (Vec n)} (h : Convex ℝ W') (h0 : W'.Nonempty) : Convex ℝ (coneHull W') := by
  rintro _ ⟨⟨s, u⟩, ⟨⟨hs0, hs1⟩, hu⟩, rfl⟩ _ ⟨⟨t, v⟩, ⟨⟨ht0, ht1⟩, hv⟩, rfl⟩ a b ha hb hab
  simp only at hs0 hs1 hu ht0 ht1 hv ⊢
  have has := mul_nonneg ha hs0
  have hbt := mul_nonneg hb ht0
  rcases (add_nonneg has hbt).eq_or_lt with h1 | h1
  · have h2 : a * s = 0 := by linarith
    have h3 : b * t = 0 := by linarith
    rw [smul_smul, smul_smul, h2, h3, zero_smul, zero_smul, add_zero]
    exact zero_mem_coneHull h0
  · refine ⟨(a * s + b * t, (a * s / (a * s + b * t)) • u + (b * t / (a * s + b * t)) • v),
      ⟨⟨h1.le, by nlinarith⟩, h hu hv (by positivity) (by positivity) (by field_simp)⟩, ?_⟩
    simp only [smul_add, smul_smul]
    rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h1.ne']

/-- Step 8 (d), the volume of `⋃_{1/2 ≤ t ≤ 3/4} t W'`. -/
theorem volume_shell_ge (hn : 1 ≤ n) {W' : Set (Vec n)} (h : IsCompact W') :
    ENNReal.ofReal ((2 ^ (n + 1))⁻¹) * volume (coneHull W')
      ≤ volume ((fun p : ℝ × Vec n => p.1 • p.2) '' (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ W')) := by
  set K := coneHull W'
  have hK : IsCompact K := isCompact_coneHull h
  have h1 : ((3 / 4 : ℝ) • K) \ ((1 / 2 : ℝ) • K)
      ⊆ (fun p : ℝ × Vec n => p.1 • p.2) '' (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ W') := by
    rintro _ ⟨⟨_, ⟨⟨t, u⟩, ⟨⟨ht0, ht1⟩, hu⟩, rfl⟩, rfl⟩, h2⟩
    simp only at ht0 ht1 hu h2 ⊢
    refine ⟨(3 / 4 * t, u), ⟨⟨?_, by linarith⟩, hu⟩, by simp only [smul_smul]⟩
    by_contra h3
    push Not at h3
    refine h2 ⟨(3 / 2 * t) • u, ⟨(3 / 2 * t, u), ⟨⟨by positivity, by linarith⟩, hu⟩, rfl⟩, ?_⟩
    simp only [smul_smul]
    congr 1
    ring
  refine le_trans ?_ ((le_measure_sdiff).trans (measure_mono h1))
  have hfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  rw [Measure.addHaar_smul, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h4 : (1 : ℝ) + n * (1 / 2) ≤ (1 + 1 / 2) ^ n := one_add_mul_le_pow (by norm_num) n
  have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 : (3 / 4 : ℝ) ^ n = (1 + 1 / 2) ^ n * (1 / 2) ^ n := by
    rw [← mul_pow]
    norm_num
  have h7 : ((2 : ℝ) ^ (n + 1))⁻¹ = (1 / 2) * (1 / 2) ^ n := by
    rw [pow_succ, one_div, inv_pow, mul_inv]
    ring
  rw [h6, h7]
  have h8 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

/-- Step 8 (d): the volume of `V_i`. -/
theorem volume_slice_ge (hn : 1 ≤ n) (hw : 0 < w) {S : Set (Vec (n + 1))} (hS : ∀ y ∈ S, ‖y‖ = 1)
    {x : Vec (n + 1)} (hx : ‖x‖ = 1) {L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)}
    (hL : L (EuclideanSpace.single 0 1) = x) :
    ENNReal.ofReal ((2 ^ (n + 3))⁻¹) * volume (coneHull (coords L '' slice (w / 2) S x))
      ≤ volume (slice (w / 4) S x) := by
  set W' := coords L '' slice (w / 2) S x
  have hW' : IsCompact W' := (isCompact_slice _ _ _).image (continuous_coords L)
  set Z := (fun p : ℝ × Vec n => p.1 • p.2) '' (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ W')
  have hZ : MeasurableSet Z := ((isCompact_Icc.prod hW').image (by fun_prop)).measurableSet
  have hV : MeasurableSet (slice (w / 4) S x) := (isCompact_slice _ _ _).measurableSet
  have hV' : MeasurableSet {p : ℝ × Vec n | emb L p.1 p.2 ∈ slice (w / 4) S x} :=
    (measurePreserving_emb L).measurable hV
  have h1 : ENNReal.ofReal (1 / 4) * volume Z ≤ volume (slice (w / 4) S x) := by
    rw [volume_eq_emb L hV, Measure.prod_apply_symm hV', ← lintegral_indicator_const hZ]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Z
    swap
    · rw [Set.indicator_of_notMem hu]
      exact zero_le
    rw [Set.indicator_of_mem hu]
    obtain ⟨⟨t, _⟩, ⟨⟨ht0, ht1⟩, p, hp, rfl⟩, rfl⟩ := hu
    simp only at ht0 ht1 ⊢
    have h2 : Set.Icc (t * inner ℝ x p) (t * inner ℝ x p + 1 / 4)
        ⊆ (fun h => (h, t • coords L p)) ⁻¹' {p : ℝ × Vec n | emb L p.1 p.2 ∈ slice (w / 4) S x} := by
      rintro h ⟨h3, h4⟩
      have h5 : emb L h (t • coords L p) = t • p + (h - t * inner ℝ x p) • x := by
        have h6 := emb_add_smul L t (h - t * inner ℝ x p) (inner ℝ x p) 1 (coords L p) 0
        rw [emb_coords hL, emb_one_zero hL, smul_zero, add_zero, mul_one, add_sub_cancel] at h6
        exact h6.symm
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [h5]
      refine ⟨?_, fun y hy => ?_⟩
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, hx, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
        nlinarith [hp.1, norm_nonneg p]
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_sub hx (hS y hy)]
        have h7 := hp.2 y hy
        have h8 : 0 ≤ (h - t * inner ℝ x p) * (‖x - y‖ ^ 2 / 2) := mul_nonneg (by linarith) (by positivity)
        nlinarith
    refine le_trans (le_of_eq ?_) (measure_mono h2)
    rw [Real.volume_Icc]
    congr 1
    ring
  refine le_trans ?_ ((mul_le_mul_right (volume_shell_ge hn hW') _).trans h1)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq ?_
  congr 2
  rw [pow_add, pow_add, mul_inv, mul_inv]
  ring

/-- Step 8 (c): the area of `R_i`. -/
theorem area_ge (hw : 0 < w) (hw4 : w ≤ 1 / 4) {S : Set (Vec (n + 1))}
    {x q : Vec (n + 1)} (hx : ‖x‖ = 1) (hq : ‖q‖ ≤ 1) (hqS : ∀ y ∈ S, w ≤ inner ℝ q (x - y))
    {L : Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)} (hL : L (EuclideanSpace.single 0 1) = x) {K : Set (Vec n)}
    (hK : ∀ u ∈ coords L '' slice (w / 2) S x, u ∈ K ∧ -u ∈ K) (hKb : Metric.closedBall 0 (√w / 4) ⊆ K) :
    ENNReal.ofReal ((w / 16) ^ n) * volume {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1}
      ≤ (volume : Measure (Vec (n + 1))).toSphere (freeSet w S \ freeSet w (insert x S)) := by
  have hsw := Real.sq_sqrt hw.le
  have hsw0 : 0 < √w := Real.sqrt_pos.2 hw
  set U : Set (Vec n) := (fun v => (16 / w) • v) ⁻¹' {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1} with hU
  have hUk : ∀ v ∈ U, ∀ k ∈ K, inner ℝ k v ≤ w / 16 := fun v hv k hk => by
    have h1 : inner ℝ k ((16 / w) • v) ≤ 1 := hv k hk
    rw [real_inner_smul_right, div_mul_eq_mul_div, div_le_one hw] at h1
    linarith
  have hUn : ∀ v ∈ U, ‖v‖ ≤ √w / 4 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · rw [norm_zero]
      positivity
    have h0' : 0 < ‖v‖ := norm_pos_iff.2 h0
    have h1 := hUk v hv ((√w / 4 * ‖v‖⁻¹) • v) (hKb (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine le_of_eq ?_
      field_simp))
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 : √w / 4 * ‖v‖⁻¹ * ‖v‖ ^ 2 = √w / 4 * ‖v‖ := by field_simp
    rw [h2] at h1
    nlinarith
  have hUc : MeasurableSet U := by
    have h1 : IsClosed {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1} := by
      have : {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1} = ⋂ k ∈ K, {v | inner ℝ k v ≤ 1} := by
        ext v
        simp
      rw [this]
      exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const
    exact (h1.preimage (continuous_const_smul _)).measurableSet
  have hvol : volume U = ENNReal.ofReal ((w / 16) ^ n) * volume {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1} := by
    rw [hU, Measure.addHaar_preimage_smul _ (by positivity), finrank_euclideanSpace, Fintype.card_fin,
      abs_of_nonneg (by positivity), ← inv_pow, inv_div]
  rw [← hvol]
  have hU1 : ∀ v ∈ U, ‖v‖ < 1 := fun v hv => by
    have := hUn v hv
    have h2 : √w ≤ 1 := by nlinarith
    linarith
  refine volume_le_toSphere L hUc hU1 ((isClosed_freeSet w S).measurableSet.diff (isClosed_freeSet w _).measurableSet)
    fun v hv => ?_
  have hv2 : ‖v‖ ^ 2 ≤ w / 16 := by nlinarith [hUn v hv, norm_nonneg v]
  have h1 : 0 < 1 - ‖v‖ ^ 2 := by linarith
  have h2 := Real.sq_sqrt h1.le
  have hζ : ‖emb L √(1 - ‖v‖ ^ 2) v‖ = 1 := by
    have h3 := norm_emb_sq L √(1 - ‖v‖ ^ 2) v
    rw [h2, sub_add_cancel] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hζ⟩, capture hw hq hqS fun p hp => ?_, rfl⟩
  have h3 : inner ℝ p (emb L √(1 - ‖v‖ ^ 2) v - x)
      = inner ℝ (coords L p) v + inner ℝ x p * (√(1 - ‖v‖ ^ 2) - 1) := by
    nth_rw 1 [← emb_coords hL p]
    nth_rw 2 [← emb_one_zero hL]
    rw [inner_sub_right, inner_emb, inner_emb, inner_zero_right]
    ring
  have h4 : |inner ℝ (coords L p) v| ≤ w / 16 := by
    obtain ⟨h5, h6⟩ := hK _ ⟨p, hp, rfl⟩
    have h7 := hUk v hv _ h6
    rw [inner_neg_left] at h7
    exact abs_le.2 ⟨by linarith, hUk v hv _ h5⟩
  have h5 : |inner ℝ x p| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [hx, one_mul]; exact hp.1)
  have hs0 := Real.sqrt_nonneg (1 - ‖v‖ ^ 2)
  have hs1 : √(1 - ‖v‖ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    nlinarith [sq_nonneg ‖v‖]
  have h6 : |inner ℝ x p * (√(1 - ‖v‖ ^ 2) - 1)| ≤ 1 - √(1 - ‖v‖ ^ 2) := by
    rw [abs_mul, abs_of_nonpos (show √(1 - ‖v‖ ^ 2) - 1 ≤ 0 by linarith)]
    nlinarith
  have h7 : 1 - √(1 - ‖v‖ ^ 2) < w / 16 := by
    by_cases h8 : ‖v‖ ^ 2 = 0
    · rw [h8, sub_zero, Real.sqrt_one, sub_self]
      positivity
    · have h9 : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h8)
      have h10 : 1 - ‖v‖ ^ 2 < √(1 - ‖v‖ ^ 2) := by nlinarith
      linarith
  change |inner ℝ p (emb L √(1 - ‖v‖ ^ 2) v - x)| < w / 8
  rw [h3]
  refine (abs_add_le _ _).trans_lt ?_
  linarith

/-- The claim in Step 8 of the written proof. -/
theorem area_mul_volume_ge (hn : 1 ≤ n) (hw : 0 < w) (hw4 : w ≤ 1 / 4) {S : Set (Vec (n + 1))}
    (hS : ∀ y ∈ S, ‖y‖ = 1) {x q : Vec (n + 1)} (hx : ‖x‖ = 1) (hq : ‖q‖ ≤ 1)
    (hqS : ∀ y ∈ S, w ≤ inner ℝ q (x - y)) :
    ENNReal.ofReal (chainA (n + 1) * w ^ n)
      ≤ (volume : Measure (Vec (n + 1))).toSphere (freeSet w S \ freeSet w (insert x S))
        * volume (slice (w / 4) S x) := by
  obtain ⟨L, hL⟩ := exists_isometry (d := n + 1) (x := EuclideanSpace.single 0 1) (x' := x) (by simp [hx])
  have hsw0 : 0 < √w := Real.sqrt_pos.2 hw
  set W' := coords L '' slice (w / 2) S x
  have hW'c : IsCompact W' := (isCompact_slice _ _ _).image (continuous_coords L)
  have hW'x : Convex ℝ W' := (convex_slice _ _ _).linear_image _
  set u₀ := coords L ((3 / 4 : ℝ) • q + (1 / 8 : ℝ) • x)
  have hball : ∀ u : Vec n, ‖u‖ ≤ √w / 4 → u₀ + u ∈ W' := fun u hu => by
    have h1 : ‖emb L 0 u‖ = ‖u‖ := by
      have := norm_emb_sq L 0 u
      rw [zero_pow two_ne_zero, zero_add] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    exact ⟨_, closedBall_subset_slice hw hw4 hS hx hq hqS (h1.trans_le hu), by rw [map_add, coords_emb]⟩
  have hu₀ : u₀ ∈ W' := by simpa using hball 0 (by rw [norm_zero]; positivity)
  have h0 : W'.Nonempty := ⟨_, hu₀⟩
  set B := coneHull W'
  have hBc : IsCompact B := isCompact_coneHull hW'c
  have hBx : Convex ℝ B := convex_coneHull hW'x h0
  have h0B : (0 : Vec n) ∈ B := zero_mem_coneHull h0
  have hB0 : volume B ≠ 0 := by
    have h1 : Metric.ball u₀ (√w / 4) ⊆ B := fun u hu => by
      refine subset_coneHull W' ?_
      have := hball (u - u₀) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hu).le)
      rwa [add_sub_cancel] at this
    exact ((Metric.measure_ball_pos volume u₀ (by positivity)).trans_le (measure_mono h1)).ne'
  set K := {z | ∃ a ∈ B, ∃ b ∈ B, z = a - b}
  have hRS := volume_difference_le hBx hBc hB0
  have hKc : IsCompact K := by
    have : K = (fun p : Vec n × Vec n => p.1 - p.2) '' (B ×ˢ B) := by
      ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [this]
    exact (hBc.prod hBc).image (by fun_prop)
  have hKx : Convex ℝ K := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ s t hs ht hst
    refine ⟨s • a + t • a', hBx ha ha' hs ht hst, s • b + t • b', hBx hb hb' hs ht hst, ?_⟩
    module
  have hKs : ∀ z ∈ K, -z ∈ K := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, neg_sub _ _⟩
  have hKb : Metric.closedBall 0 (√w / 4) ⊆ K := fun u hu =>
    ⟨u₀ + u, subset_coneHull _ (hball u (mem_closedBall_zero_iff.1 hu)), u₀, subset_coneHull _ hu₀,
      (add_sub_cancel_left _ _).symm⟩
  have hJ := volume_mul_polar hn hKx hKc hKs (show 0 < √w / 4 by positivity) hKb
  have hA := area_ge hw hw4 hx hq hqS hL (K := K) (fun u hu => by
    have h1 : u ∈ K := ⟨u, subset_coneHull _ hu, 0, h0B, (sub_zero u).symm⟩
    exact ⟨h1, hKs u h1⟩) hKb
  have hV := volume_slice_ge hn hw hS hx hL
  set P := {v : Vec n | ∀ k ∈ K, inner ℝ k v ≤ 1}
  have hκ : volume (Metric.ball (0 : Vec n) 1) = ENNReal.ofReal (ballVolume n) := by
    rw [← volume_unitBall hn, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hκ0 : 0 ≤ ballVolume n := by
    rw [← volume_unitBall hn]
    exact ENNReal.toReal_nonneg
  have h4 : ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹) * 4 ^ n = 1 := by
    have : (4 : ℝ≥0∞) ^ n = ENNReal.ofReal ((4 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [this, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have h5 : chainA (n + 1) * w ^ n = (w / 16) ^ n * (2 ^ (n + 3))⁻¹ * ((4 : ℝ) ^ n)⁻¹
      * ((n : ℝ) ^ (-((n : ℝ) / 2)) * ballVolume n ^ 2) := by
    have h6 : ((64 : ℝ) ^ n)⁻¹ = ((16 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
      norm_num
    simp only [chainA, Nat.add_sub_cancel]
    rw [h6, div_pow]
    ring
  rw [h5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hκ0, ← hκ]
  calc _ ≤ ENNReal.ofReal ((w / 16) ^ n) * ENNReal.ofReal ((2 ^ (n + 3))⁻¹) * ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹)
        * (4 ^ n * volume B * volume P) :=
        mul_le_mul_right (hJ.trans (mul_le_mul_left hRS _)) _
    _ = (ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹) * 4 ^ n) * ((ENNReal.ofReal ((w / 16) ^ n) * volume P)
        * (ENNReal.ofReal ((2 ^ (n + 3))⁻¹) * volume B)) := by ring
    _ ≤ _ := by
      rw [h4, one_mul]
      exact mul_le_mul' hA hV

end CausalMaskSeparateQueriesBeatSharedOnes
