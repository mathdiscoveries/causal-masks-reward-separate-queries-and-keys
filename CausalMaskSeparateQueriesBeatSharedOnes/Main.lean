/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalMaskSeparateQueriesBeatSharedOnes.Grid
public import CausalMaskSeparateQueriesBeatSharedOnes.Sharp
public import CausalMaskSeparateQueriesBeatSharedOnes.Strict
public import CausalMaskSeparateQueriesBeatSharedOnes.Unmasked
public import CausalMaskSeparateQueriesBeatSharedOnes.Upper

/-!
# Under a causal mask, separate queries beat shared ones

The seven theorems of the package, all for `d ≥ 2`. `causal_lookup_main` states the main result in full, and the other
six state its parts, with explicit bounds and with the chain lengths `L_d(w)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-! ## Orders of growth -/

theorem sqrt_pow_eq {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : √β ^ k = β ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ]
  congr 1
  ring

/-- Two bounds that hold together force the order `c ≤ K` of the constants. -/
theorem exists_ordered_bounds {f g : ℝ → ℝ} {c K β₀ : ℝ} (hc : 0 < c) (hβ₀ : 0 < β₀) (hg : ∀ β, β₀ ≤ β → 0 < g β)
    (h : ∀ β, β₀ ≤ β → c * g β ≤ f β ∧ f β ≤ K * g β) :
    ∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → c * g β ≤ f β ∧ f β ≤ K * g β :=
  ⟨c, K, β₀, hc, le_of_mul_le_mul_right ((h β₀ le_rfl).1.trans (h β₀ le_rfl).2) (hg β₀ le_rfl), hβ₀, h⟩

theorem separateLimit_bounds {d : ℕ} (hd : 2 ≤ d) : ∃ c K β₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    c * β ^ ((d : ℝ) / 2) ≤ separateLimit d β ∧ separateLimit d β ≤ K * β ^ ((d : ℝ) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨a, ha, h⟩ := exists_separateLimit_ge m
  refine ⟨a, _, max 4 (((m : ℝ) + 2) ^ 2), ha, mul_pos (Real.exp_pos 1) (chainConst_pos hd), by positivity,
    fun β hβ => ⟨?_, separateLimit_le hd ((le_max_left _ _).trans hβ)⟩⟩
  have hβ0 : 0 < β := by linarith [(le_max_left _ _).trans hβ]
  rw [← sqrt_pow_eq hβ0.le]
  exact h β hβ0 (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hβ))

/-- The order of `R_sh` at the end of the written proof. -/
theorem sharedLimit_bounds {d : ℕ} (hd : 2 ≤ d) : ∃ c K β₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    c * β ^ (((d : ℝ) - 1) / 2) ≤ sharedLimit d β ∧ sharedLimit d β ≤ K * β ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨a, ha, h⟩ := exists_capacityConst_ge m
  obtain ⟨A, hA, h'⟩ := exists_capacityConst_le m
  refine ⟨a, 2 * A, max 1 (((m : ℝ) + 2) ^ 2), ha, by positivity, by positivity, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have h1 : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
    push_cast
    ring
  rw [h1, ← sqrt_pow_eq hβ0.le]
  have h2 := h β hβ0 (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hβ))
  have h3 := h' β hβ1
  have h4 := lt_sharedLimit hd hβ0
  have h5 := sharedLimit_le (by omega : 1 ≤ m + 1) hβ0
  constructor <;> linarith

/-! ## The limits -/

/-- Part (0), for `d ≥ 2` and `β > 0`. For `0 < τ < 1` the largest lengths `N_sep(τ)` and `N_sh(τ)` exist. As
`τ → 0+`, `τ N_sep(τ)` and `τ N_sh(τ)` tend to `R_sep` and `R_sh`. The number `R_sep` is the least upper bound of
`n min_i t_i` over all causal heads of all lengths `n ≥ 1` with unit queries and unit keys, and `R_sh` is the
least upper bound over the shared ones. The infimum `⨅ i` of the finitely many weights is their minimum. -/
theorem limits_are_suprema (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (∀ τ : ℝ, 0 < τ → τ < 1 →
      IsGreatest (separateLengths d β τ) (separateMax d β τ) ∧
      IsGreatest (sharedLengths d β τ) (sharedMax d β τ)) ∧
    Tendsto (fun τ : ℝ => τ * separateMax d β τ) (𝓝[>] 0) (𝓝 (separateLimit d β)) ∧
    Tendsto (fun τ : ℝ => τ * sharedMax d β τ) (𝓝[>] 0) (𝓝 (sharedLimit d β)) ∧
    IsLUB {r : ℝ | ∃ (n : ℕ) (q k : Fin n → Vec d), 1 ≤ n ∧ (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧
      r = n * ⨅ i, causalWeight β q k i} (separateLimit d β) ∧
    IsLUB {r : ℝ | ∃ (n : ℕ) (k : Fin n → Vec d), 1 ≤ n ∧ (∀ i, ‖k i‖ = 1) ∧
      r = n * ⨅ i, causalWeight β k k i} (sharedLimit d β) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := tendsto_headLimit False hd1 hβ
  have h2 := tendsto_headLimit True hd1 hβ
  have h3 := isLUB_headLimit False hd1 hβ
  have h4 := isLUB_headLimit True hd1 hβ
  simp only [headLengths_false, headLimit_false] at h1
  simp only [headLengths_true, headLimit_true] at h2
  rw [headLimit_false] at h3
  rw [headLimit_true] at h4
  refine ⟨fun τ hτ _ => ⟨?_, ?_⟩, h1, h2, ?_, ?_⟩
  · have := isGreatest_headLengths False hd1 hβ hτ
    rwa [headLengths_false] at this
  · have := isGreatest_headLengths True hd1 hβ hτ
    rwa [headLengths_true] at this
  · convert h3 using 1
    ext r
    simp only [Set.mem_ofPred_eq, false_imp_iff, true_and]
  · convert h4 using 1
    ext r
    constructor
    · rintro ⟨n, k, hn, hk, rfl⟩
      exact ⟨n, k, k, hn, hk, hk, fun _ => rfl, rfl⟩
    · rintro ⟨n, q, k, hn, _, hk, hqk, rfl⟩
      obtain rfl := hqk trivial
      exact ⟨n, q, hn, hk, rfl⟩

/-- The limit without a mask, for shared queries, `d ≥ 2` and `β > 0`. The average of `e^{β⟨x, y⟩}` over a uniform
unit vector `y` is `Φ_d(β)` for every unit vector `x`. For `0 < τ < 1` the largest length `N_un(τ)` exists and
`τ N_un(τ) ≤ C`. As `τ → 0+`, `τ N_un(τ)` tends to `C`. -/
theorem unmasked_limit (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (∀ x : Vec d, ‖x‖ = 1 → sphereMean β x = Phi d β) ∧
    (∀ τ : ℝ, 0 < τ → τ < 1 →
      IsGreatest (unmaskedLengths d β τ) (unmaskedMax d β τ) ∧
      τ * unmaskedMax d β τ ≤ capacityConst d β) ∧
    Tendsto (fun τ : ℝ => τ * unmaskedMax d β τ) (𝓝[>] 0) (𝓝 (capacityConst d β)) := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun x hx => sphereMean_eq_Phi hd1 β hx, fun τ hτ _ => ?_, tendsto_unmasked hd1 hβ⟩
  have h := (unmasked_replicates hd1 hβ).isGreatest hτ
  exact ⟨h, unmasked_length_le hd1 hβ hτ h.1⟩

/-! ## Shared queries -/

/-- Part (1), for fixed `d ≥ 2`: `C < R_sh ≤ 2 C` for every `β > 0`, and `R_sh / C` tends to `2` as `β → ∞`. -/
theorem shared_doubling (d : ℕ) (hd : 2 ≤ d) :
    (∀ β : ℝ, 0 < β →
      capacityConst d β < sharedLimit d β ∧ sharedLimit d β ≤ 2 * capacityConst d β) ∧
    Tendsto (fun β : ℝ => sharedLimit d β / capacityConst d β) atTop (𝓝 2) := by
  exact ⟨fun β hβ => ⟨lt_sharedLimit hd hβ, sharedLimit_le (by omega) hβ⟩, tendsto_sharedLimit_div hd⟩

/-! ## Separate queries -/

/-- Part (2), for fixed `d ≥ 2`. There are constants `0 < c ≤ K` and `β₀ > 0`, which may depend on `d` only, such
that `c √β ≤ R_sep / R_sh ≤ K √β` for all `β ≥ β₀`. In particular `R_sep / R_sh` tends to infinity as `β → ∞`. -/
theorem separate_gain (d : ℕ) (hd : 2 ≤ d) :
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * √β ≤ separateLimit d β / sharedLimit d β ∧
      separateLimit d β / sharedLimit d β ≤ K * √β) ∧
    Tendsto (fun β : ℝ => separateLimit d β / sharedLimit d β) atTop atTop := by
  obtain ⟨a, b, β₁, ha, hb, hβ₁, h1⟩ := separateLimit_bounds hd
  obtain ⟨a', b', β₂, ha', hb', hβ₂, h2⟩ := sharedLimit_bounds hd
  have hx : ∀ β : ℝ, 0 < β → β ^ ((d : ℝ) / 2) = β ^ (((d : ℝ) - 1) / 2) * √β := fun β hβ => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ]
    congr 1
    ring
  have h : ∀ β : ℝ, max β₁ β₂ ≤ β → a / b' * √β ≤ separateLimit d β / sharedLimit d β ∧
      separateLimit d β / sharedLimit d β ≤ b / a' * √β := fun β hβ => by
    have hβ0 : 0 < β := hβ₁.trans_le ((le_max_left _ _).trans hβ)
    obtain ⟨h3, h4⟩ := h1 β ((le_max_left _ _).trans hβ)
    obtain ⟨h5, h6⟩ := h2 β ((le_max_right _ _).trans hβ)
    rw [hx β hβ0] at h3 h4
    set X := β ^ (((d : ℝ) - 1) / 2)
    have hX : 0 < X := Real.rpow_pos_of_pos hβ0 _
    have hs := Real.sqrt_pos.2 hβ0
    have hR : 0 < sharedLimit d β := (mul_pos ha' hX).trans_le h5
    constructor
    · rw [le_div_iff₀ hR]
      calc a / b' * √β * sharedLimit d β ≤ a / b' * √β * (b' * X) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = a * (X * √β) := by field_simp
        _ ≤ _ := h3
    · rw [div_le_iff₀ hR]
      calc separateLimit d β ≤ b * (X * √β) := h4
        _ = b / a' * √β * (a' * X) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h0 : 0 < max β₁ β₂ := hβ₁.trans_le (le_max_left _ _)
  refine ⟨exists_ordered_bounds (div_pos ha hb') h0 (fun β hβ => Real.sqrt_pos.2 (h0.trans_le hβ)) h, ?_⟩
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.const_mul_atTop (div_pos ha hb'))
  filter_upwards [eventually_ge_atTop (max β₁ β₂)] with β hβ
  exact (h β hβ).1

/-- Part (3), for fixed `d ≥ 2`. There are constants `0 < c ≤ K` and `β₀ > 0`, which may depend on `d` only, such
that `c β^{d/2} ≤ R_sep ≤ K β^{d/2}` for all `β ≥ β₀`. For every `0 < τ < 1` and every `β ≥ 4`,
`τ N_sep(τ) ≤ e (1 + K_d β^{d/2})` with the explicit constant `K_d = chainConst d`. -/
theorem separate_order (d : ℕ) (hd : 2 ≤ d) :
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * β ^ ((d : ℝ) / 2) ≤ separateLimit d β ∧ separateLimit d β ≤ K * β ^ ((d : ℝ) / 2)) ∧
    ∀ β τ : ℝ, 4 ≤ β → 0 < τ → τ < 1 →
      τ * separateMax d β τ ≤ Real.exp 1 * (1 + chainConst d * β ^ ((d : ℝ) / 2)) := by
  obtain ⟨a, b, β₁, ha, hb, hβ₁, h1⟩ := separateLimit_bounds hd
  refine ⟨exists_ordered_bounds ha hβ₁ (fun β hβ => Real.rpow_pos_of_pos (hβ₁.trans_le hβ) _) h1,
    fun β τ hβ hτ hτ1 => ?_⟩
  have h2 := ((limits_are_suprema d hd β (by linarith)).1 τ hτ hτ1).1.1
  refine (separate_length_le hd hβ hτ h2).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
  linarith

/-! ## Chains on the sphere -/

/-- Part (4), for fixed `d ≥ 2`. For `0 < w ≤ 1` the largest length `L_d(w)` of a `w`-chain exists. For
`0 < w ≤ 1/4`, `L_d(w) ≤ 1 + K_d w^{-d/2}` with the same explicit `K_d = chainConst d` as in `separate_order`.
There are constants `0 < c ≤ K` and `w₀ > 0`, which may depend on `d` only, such that
`c w^{-d/2} ≤ L_d(w) ≤ K w^{-d/2}` for all `0 < w ≤ w₀`. The number `κ_m = ballVolume m` in `K_d` is the volume of
the unit ball of `ℝ^m`, for every `m ≥ 1`. -/
theorem chain_order (d : ℕ) (hd : 2 ≤ d) :
    (∀ w : ℝ, 0 < w → w ≤ 1 → IsGreatest (chainLengths d w) (chainMax d w)) ∧
    (∀ w : ℝ, 0 < w → w ≤ 1 / 4 → (chainMax d w : ℝ) ≤ 1 + chainConst d * w ^ (-((d : ℝ) / 2))) ∧
    (∃ c K w₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      c * w ^ (-((d : ℝ) / 2)) ≤ chainMax d w ∧ (chainMax d w : ℝ) ≤ K * w ^ (-((d : ℝ) / 2))) ∧
    ∀ m : ℕ, 1 ≤ m → (volume (Metric.ball (0 : Vec m) 1)).toReal = ballVolume m := by
  obtain ⟨a, b, β₁, ha, hb, hβ₁, h1⟩ := separateLimit_bounds hd
  refine ⟨fun w hw _ => isGreatest_chainLengths hd hw,
    fun w hw hw4 => (chainMax_le hd hw hw4).trans (by linarith), ?_, fun m hm => volume_unitBall hm⟩
  set w₀ := min (1 / β₁) (1 / 4)
  have hw₀ : 0 < w₀ := by positivity
  have h : ∀ w : ℝ, 0 < w → w ≤ w₀ → a / Real.exp 1 * w ^ (-((d : ℝ) / 2)) ≤ chainMax d w ∧
      (chainMax d w : ℝ) ≤ chainConst d * w ^ (-((d : ℝ) / 2)) := fun w hw hww => by
    refine ⟨?_, chainMax_le hd hw (hww.trans (min_le_right _ _))⟩
    have h2 := (h1 (1 / w) ((le_one_div hw hβ₁).1 (hww.trans (min_le_left _ _)))).1.trans
      (separateLimit_le_chainMax hd (one_div_pos.2 hw))
    rw [← inv_rpow_neg_half (one_div_pos.2 hw), one_div_one_div] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
    linarith
  refine ⟨_, _, w₀, div_pos ha (Real.exp_pos 1), ?_, hw₀, h⟩
  obtain ⟨h3, h4⟩ := h w₀ hw₀ le_rfl
  exact le_of_mul_le_mul_right (h3.trans h4) (Real.rpow_pos_of_pos hw₀ _)

/-! ## The main result -/

/-- The main result, for fixed `d ≥ 2`.

1. For every `β > 0`:
   * `C = e^β / Φ_d(β)`, where the average `Φ_d(β)` may be taken from any unit vector `x`;
   * for `0 < τ < 1` the largest numbers of reliable lookups `N_sep(τ)`, `N_sh(τ)` and, for shared queries
     without a mask, `N_un(τ)` exist;
   * as `τ → 0+`, `τ N_sep(τ)` tends to `R_sep`, `τ N_sh(τ)` tends to `R_sh`, and `τ N_un(τ)` tends to `C`;
   * `C < R_sh ≤ 2 C`: for shared queries the mask raises the limit, and at most doubles it.
2. `R_sh / C` tends to `2` as `β → ∞`, so the factor `2` is sharp.
3. For all large `β`, `R_sep` lies between two positive multiples of `β^{d/2}`.
4. For all large `β`, `R_sh` lies between two positive multiples of `β^{(d-1)/2}`.
5. For all large `β`, `R_sep / R_sh` lies between two positive multiples of `√β`.
6. `R_sep / R_sh` tends to infinity as `β → ∞`.

The multiples in 3, 4 and 5 may depend on `d` but not on `β`. -/
theorem causal_lookup_main (d : ℕ) (hd : 2 ≤ d) :
    (∀ β : ℝ, 0 < β →
      (∀ x : Vec d, ‖x‖ = 1 → capacityConst d β = Real.exp β / sphereMean β x) ∧
      (∀ τ : ℝ, 0 < τ → τ < 1 →
        IsGreatest (separateLengths d β τ) (separateMax d β τ) ∧
        IsGreatest (sharedLengths d β τ) (sharedMax d β τ) ∧
        IsGreatest (unmaskedLengths d β τ) (unmaskedMax d β τ)) ∧
      Tendsto (fun τ : ℝ => τ * separateMax d β τ) (𝓝[>] 0) (𝓝 (separateLimit d β)) ∧
      Tendsto (fun τ : ℝ => τ * sharedMax d β τ) (𝓝[>] 0) (𝓝 (sharedLimit d β)) ∧
      Tendsto (fun τ : ℝ => τ * unmaskedMax d β τ) (𝓝[>] 0) (𝓝 (capacityConst d β)) ∧
      capacityConst d β < sharedLimit d β ∧
      sharedLimit d β ≤ 2 * capacityConst d β) ∧
    Tendsto (fun β : ℝ => sharedLimit d β / capacityConst d β) atTop (𝓝 2) ∧
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * β ^ ((d : ℝ) / 2) ≤ separateLimit d β ∧ separateLimit d β ≤ K * β ^ ((d : ℝ) / 2)) ∧
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * β ^ (((d : ℝ) - 1) / 2) ≤ sharedLimit d β ∧
      sharedLimit d β ≤ K * β ^ (((d : ℝ) - 1) / 2)) ∧
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * √β ≤ separateLimit d β / sharedLimit d β ∧
      separateLimit d β / sharedLimit d β ≤ K * √β) ∧
    Tendsto (fun β : ℝ => separateLimit d β / sharedLimit d β) atTop atTop := by
  refine ⟨fun β hβ => ?_, (shared_doubling d hd).2, (separate_order d hd).1, ?_, separate_gain d hd⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := limits_are_suprema d hd β hβ
    obtain ⟨h4, h5, h6⟩ := unmasked_limit d hd β hβ
    refine ⟨fun x hx => by rw [h4 x hx, capacityConst], fun τ hτ hτ1 => ?_, h2, h3, h6, (shared_doubling d hd).1 β hβ⟩
    exact ⟨(h1 τ hτ hτ1).1, (h1 τ hτ hτ1).2, (h5 τ hτ hτ1).1⟩
  · obtain ⟨a, b, β₁, ha, hb, hβ₁, h1⟩ := sharedLimit_bounds hd
    exact exists_ordered_bounds ha hβ₁ (fun β hβ => Real.rpow_pos_of_pos (hβ₁.trans_le hβ) _) h1

end CausalMaskSeparateQueriesBeatSharedOnes
