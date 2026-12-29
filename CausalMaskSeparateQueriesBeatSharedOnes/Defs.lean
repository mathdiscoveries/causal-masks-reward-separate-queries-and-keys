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
# Definitions

The uniform measure on the unit sphere and the constant `C_d(β)`, the correct-key weights of an attention head with
and without a causal mask, the largest numbers of reliable lookups and their limits `R_sep` and `R_sh`, and the
chains on the sphere with the explicit constant `K_d`. `Challenge.lean` has the same definitions.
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

end CausalMaskSeparateQueriesBeatSharedOnes
