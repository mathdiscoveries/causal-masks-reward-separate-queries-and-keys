/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Under a causal mask, separate queries beat shared ones by a factor of exact order `√β`

A softmax attention head has unit queries `q_1, …, q_n` and unit keys `k_1, …, k_n` in `ℝ^d`, with `d ≥ 2`, and
an inverse temperature `β > 0`. Query `i` looks up key `i`. Under a causal mask it sees the keys `1, …, i` only.
A head is `τ`-reliable if every query puts weight at least `τ` on its own key. The largest length of such a head
is `N_sep(τ)`, and `N_sh(τ)` if every query has to equal its key. The limits of `τ N_sep(τ)` and `τ N_sh(τ)` as
`τ → 0+` are `R_sep` and `R_sh`. The constant is `C = C_d(β) = e^β / Φ_d(β)`, where `Φ_d(β)` is the average of
`e^{β⟨x, y⟩}` over a uniform unit vector `y`, for any unit vector `x`.

* `causal_lookup_main`: the main result, in one statement.
* `limits_are_suprema`: part (0). The maxima `N_sep(τ)` and `N_sh(τ)` exist for `0 < τ < 1`. The limits as
  `τ → 0+` exist, and they are the suprema of `n min_i t_i` over the heads of length `n ≥ 1`.
* `unmasked_limit`: without a mask, the same limit for shared queries is `C`.
* `shared_doubling`: part (1). `C < R_sh ≤ 2 C`, and `R_sh / C → 2` as `β → ∞`.
* `separate_gain`: part (2). `R_sep / R_sh` has exact order `√β` as `β → ∞`.
* `separate_order`: part (3). `R_sep` has exact order `β^{d/2}` as `β → ∞`, with an explicit upper bound for
  every `0 < τ < 1` and `β ≥ 4`.
* `chain_order`: part (4). The largest length of a `w`-chain on the sphere has exact order `w^{-d/2}` as
  `w → 0+`, with an explicit upper bound for `0 < w ≤ 1/4`.

In the parts about growth, `d ≥ 2` is fixed and the constants may depend on `d`. In the comments positions are
counted from `1`. In Lean they are elements of `Fin n`, counted from `0`.

The proofs in this file are placeholders.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalMaskSeparateQueriesBeatSharedOnes

/-! ## The sphere and the constant `C` -/

/-- The space `ℝ^d` with the Euclidean norm `‖·‖` and the inner product `inner ℝ x y = ⟨x, y⟩`. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `σ`, the uniform probability measure on the unit sphere of `ℝ^d`, for `d ≥ 1`: the surface measure that
comes from Lebesgue measure, divided by its total mass. -/
def uniformSphere (d : ℕ) : Measure (Metric.sphere (0 : Vec d) 1) :=
  ((volume : Measure (Vec d)).toSphere Set.univ)⁻¹ • (volume : Measure (Vec d)).toSphere

/-- The average of `e^{β⟨x, y⟩}` over a uniform unit vector `y`, for a fixed vector `x`. -/
def sphereMean {d : ℕ} (β : ℝ) (x : Vec d) : ℝ :=
  ∫ y, Real.exp (β * inner ℝ x (y : Vec d)) ∂(uniformSphere d)

/-- `Φ_d(β)`, the average of `e^{β⟨x, y⟩}` over unit vectors. For `d ≥ 2` and `β > 0` the average over `y`
alone is the same for every unit vector `x`, which `unmasked_limit` states. Averaging over `x` too only avoids
the choice of an `x`. -/
def Phi (d : ℕ) (β : ℝ) : ℝ := ∫ x, sphereMean β (x : Vec d) ∂(uniformSphere d)

/-- The constant `C = C_d(β) = e^β / Φ_d(β)`. -/
def capacityConst (d : ℕ) (β : ℝ) : ℝ := Real.exp β / Phi d β

/-! ## Heads and the weight on the correct key -/

/-- The correct-key weight `t_i = e^{β⟨q_i, k_i⟩} / ∑_{j ≤ i} e^{β⟨q_i, k_j⟩}` of position `i` under a causal
mask. Query `i` sees the keys up to and including its own, and no later key. -/
def causalWeight {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) (i : Fin n) : ℝ :=
  Real.exp (β * inner ℝ (q i) (k i)) / ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j))

/-- The correct-key weight of position `i` without a mask: query `i` sees all `n` keys. -/
def unmaskedWeight {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) (i : Fin n) : ℝ :=
  Real.exp (β * inner ℝ (q i) (k i)) / ∑ j, Real.exp (β * inner ℝ (q i) (k j))

/-- The lengths `n` of the `τ`-reliable causal heads: there are `n` unit queries and `n` unit keys for which
every one of the `n` weights `t_i` is at least `τ`. No relation between queries and keys is assumed, and
vectors may repeat. -/
def separateLengths (d : ℕ) (β τ : ℝ) : Set ℕ :=
  {n | ∃ q k : Fin n → Vec d,
    (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ ∀ i, τ ≤ causalWeight β q k i}

/-- The lengths `n` of the `τ`-reliable causal heads that are shared: every query equals its key. -/
def sharedLengths (d : ℕ) (β τ : ℝ) : Set ℕ :=
  {n | ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧ ∀ i, τ ≤ causalWeight β k k i}

/-- The lengths `n` of the shared heads without a mask in which every one of the `n` correct-key weights is at
least `τ`. -/
def unmaskedLengths (d : ℕ) (β τ : ℝ) : Set ℕ :=
  {n | ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧ ∀ i, τ ≤ unmaskedWeight β k k i}

/-- `N_sep(τ)`, the largest number of lookups of a `τ`-reliable causal head. It is written as a supremum of
natural numbers. For `d ≥ 2`, `β > 0` and `0 < τ < 1` it is a maximum, which `limits_are_suprema` states. -/
def separateMax (d : ℕ) (β τ : ℝ) : ℕ := sSup (separateLengths d β τ)

/-- `N_sh(τ)`, the largest number of lookups of a `τ`-reliable shared causal head. It is written as a supremum
of natural numbers. For `d ≥ 2`, `β > 0` and `0 < τ < 1` it is a maximum, which `limits_are_suprema` states. -/
def sharedMax (d : ℕ) (β τ : ℝ) : ℕ := sSup (sharedLengths d β τ)

/-- `N_un(τ)`, the largest number of lookups of a shared head without a mask in which every weight is at least
`τ`. It is written as a supremum of natural numbers. For `d ≥ 2`, `β > 0` and `0 < τ < 1` it is a maximum,
which `unmasked_limit` states. -/
def unmaskedMax (d : ℕ) (β τ : ℝ) : ℕ := sSup (unmaskedLengths d β τ)

/-- `R_sep(d, β) = limsup_{τ → 0+} τ N_sep(τ)`. For `d ≥ 2` and `β > 0` it is a finite limit, which
`limits_are_suprema` states. -/
def separateLimit (d : ℕ) (β : ℝ) : ℝ := limsup (fun τ : ℝ => τ * separateMax d β τ) (𝓝[>] 0)

/-- `R_sh(d, β) = limsup_{τ → 0+} τ N_sh(τ)`. For `d ≥ 2` and `β > 0` it is a finite limit, which
`limits_are_suprema` states. -/
def sharedLimit (d : ℕ) (β : ℝ) : ℝ := limsup (fun τ : ℝ => τ * sharedMax d β τ) (𝓝[>] 0)

/-! ## Chains on the sphere -/

/-- `x_1, …, x_m` is a `w`-chain on the unit sphere of `ℝ^d`: the `x_i` are unit vectors, and there are vectors
`p_1, …, p_m` in `ℝ^d` with `|p_i| ≤ 1` and `⟨p_i, x_i - x_j⟩ ≥ w` for all `j < i`. -/
def IsWChain {d m : ℕ} (w : ℝ) (x : Fin m → Vec d) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧
    ∃ p : Fin m → Vec d, (∀ i, ‖p i‖ ≤ 1) ∧ ∀ i j, j < i → w ≤ inner ℝ (p i) (x i - x j)

/-- The lengths of the `w`-chains on the unit sphere of `ℝ^d`. -/
def chainLengths (d : ℕ) (w : ℝ) : Set ℕ := {m | ∃ x : Fin m → Vec d, IsWChain w x}

/-- `L_d(w)`, the largest length of a `w`-chain on the unit sphere of `ℝ^d`. It is written as a supremum of
natural numbers. For `d ≥ 2` and `0 < w ≤ 1` it is a maximum, which `chain_order` states. -/
def chainMax (d : ℕ) (w : ℝ) : ℕ := sSup (chainLengths d w)

/-- `κ_m = π^{m/2} / Γ(m/2 + 1)`, the volume of the unit ball of `ℝ^m`. -/
def ballVolume (m : ℕ) : ℝ := Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)

/-- `a_d = 64^{-(d-1)} 2^{-(d+2)} κ_{d-1}² (d-1)^{-(d-1)/2}`, for `d ≥ 2`. -/
def chainA (d : ℕ) : ℝ :=
  ((64 : ℝ) ^ (d - 1))⁻¹ * ((2 : ℝ) ^ (d + 2))⁻¹ * ballVolume (d - 1) ^ 2 *
    ((d - 1 : ℕ) : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) / 2))

/-- `K_d = 3 κ_d (d / a_d)^{1/2}`, for `d ≥ 2`. -/
def chainConst (d : ℕ) : ℝ := 3 * ballVolume d * √((d : ℝ) / chainA d)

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
  sorry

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
  sorry

/-- The limit without a mask, for shared queries, `d ≥ 2` and `β > 0`. The average of `e^{β⟨x, y⟩}` over a uniform
unit vector `y` is `Φ_d(β)` for every unit vector `x`. For `0 < τ < 1` the largest length `N_un(τ)` exists and
`τ N_un(τ) ≤ C`. As `τ → 0+`, `τ N_un(τ)` tends to `C`. -/
theorem unmasked_limit (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (∀ x : Vec d, ‖x‖ = 1 → sphereMean β x = Phi d β) ∧
    (∀ τ : ℝ, 0 < τ → τ < 1 →
      IsGreatest (unmaskedLengths d β τ) (unmaskedMax d β τ) ∧
      τ * unmaskedMax d β τ ≤ capacityConst d β) ∧
    Tendsto (fun τ : ℝ => τ * unmaskedMax d β τ) (𝓝[>] 0) (𝓝 (capacityConst d β)) := by
  sorry

/-! ## Shared queries -/

/-- Part (1), for fixed `d ≥ 2`: `C < R_sh ≤ 2 C` for every `β > 0`, and `R_sh / C` tends to `2` as `β → ∞`. -/
theorem shared_doubling (d : ℕ) (hd : 2 ≤ d) :
    (∀ β : ℝ, 0 < β →
      capacityConst d β < sharedLimit d β ∧ sharedLimit d β ≤ 2 * capacityConst d β) ∧
    Tendsto (fun β : ℝ => sharedLimit d β / capacityConst d β) atTop (𝓝 2) := by
  sorry

/-! ## Separate queries -/

/-- Part (2), for fixed `d ≥ 2`. There are constants `0 < c ≤ K` and `β₀ > 0`, which may depend on `d` only, such
that `c √β ≤ R_sep / R_sh ≤ K √β` for all `β ≥ β₀`. In particular `R_sep / R_sh` tends to infinity as `β → ∞`. -/
theorem separate_gain (d : ℕ) (hd : 2 ≤ d) :
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * √β ≤ separateLimit d β / sharedLimit d β ∧
      separateLimit d β / sharedLimit d β ≤ K * √β) ∧
    Tendsto (fun β : ℝ => separateLimit d β / sharedLimit d β) atTop atTop := by
  sorry

/-- Part (3), for fixed `d ≥ 2`. There are constants `0 < c ≤ K` and `β₀ > 0`, which may depend on `d` only, such
that `c β^{d/2} ≤ R_sep ≤ K β^{d/2}` for all `β ≥ β₀`. For every `0 < τ < 1` and every `β ≥ 4`,
`τ N_sep(τ) ≤ e (1 + K_d β^{d/2})` with the explicit constant `K_d = chainConst d`. -/
theorem separate_order (d : ℕ) (hd : 2 ≤ d) :
    (∃ c K β₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      c * β ^ ((d : ℝ) / 2) ≤ separateLimit d β ∧ separateLimit d β ≤ K * β ^ ((d : ℝ) / 2)) ∧
    ∀ β τ : ℝ, 4 ≤ β → 0 < τ → τ < 1 →
      τ * separateMax d β τ ≤ Real.exp 1 * (1 + chainConst d * β ^ ((d : ℝ) / 2)) := by
  sorry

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
  sorry

end CausalMaskSeparateQueriesBeatSharedOnes
