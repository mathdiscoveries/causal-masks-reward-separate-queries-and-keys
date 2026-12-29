# The Lean proof beside the written proof

This file goes through `proof.md` in order. For each lemma or separate argument it names the Lean theorem that proves it, or the
one that replaces it. "Replaced" means that Lean proves something else that is enough for the same purpose, and the entry says
what. All names are in the namespace `CausalMaskSeparateQueriesBeatSharedOnes`. The last column gives the file in the folder of
the same name.

**Notation.** `Vec d` is `ℝ^d` and `Sph d` is its unit sphere as a type. `uniformSphere d` is `σ`, `capacityConst d β` is `C`, and
`kern β x y` is `K(x,y) = e^{β(⟨x,y⟩ - 1)}`. `rowSum β q k i` is `∑_{j ≤ i} e^{β⟨q_i, k_j - k_i⟩}`. `cut β φ e t x` is the integral of
`φ(y) K(x,y)` over the unit vectors `y` with `⟨e,y⟩ ≤ t`, so `cut β 1 e ⟨e,x⟩ x` is `H(x)`. `headLengths S d β τ` is
`separateLengths d β τ` if the proposition `S` is `False` and `sharedLengths d β τ` if `S` is `True`, and `headLimit S d β` is
`R_sep` or `R_sh`. Positions are counted from `1` here and from `0` in Lean. In this file `β > 0` and `τ > 0`, and entries about the
sphere hold for every `d ≥ 1`, unless they say otherwise.

## Notation and Step 1

| Written proof | Lean | Status | File |
|---|---|---|---|
| The integral of `K(x,·)` is `1/C` for every unit `x` | `integral_kern`, for every real `β`. The average that defines `Φ` does not depend on the unit vector by `sphereMean_eq_Phi` | proved | `SphereLaw.lean` |
| (0.1) | `inner_self_sub`, for unit `x` and `y` | proved | `Slices.lean` |
| `1/t_i = ∑_{j ≤ i} e^{β⟨q_i, k_j - k_i⟩}` | `causalWeight_eq`, and `rowSum_shared` for shared heads | proved | `Heads.lean` |
| Cover of the sphere by finitely many sets of small diameter | `exists_cells` | proved | `Cover.lean` |
| Finiteness, `n ≤ M e/τ` | `exists_length_bound`: one number `B` with `τ n ≤ B` for all `τ > 0` and all lengths `n` of `τ`-reliable heads. In the proof `B = M e` | proved | `Heads.lean` |
| A one-key head has `t_1 = 1` | `causalWeight_bot` | proved | `Basic.lean` |
| Replication | `replicate_mem`: a `τ`-reliable head of length `n` gives a `τ/r`-reliable one of length `r n`, for `r ≥ 1` | proved | `Heads.lean` |
| The limit exists and equals the supremum of `τ N(τ)` | `Replicates.tendsto`, for any family of sets of lengths with these properties, then `tendsto_headLimit`, `le_headLimit` and `headLimit_le` | proved | `LimitLemma.lean`, `Heads.lean` |
| The supremum of `τ N(τ)` is the supremum of `n min_i t_i` | `isLUB_headLimit` | proved | `Heads.lean` |

## Step 2

| Written proof | Lean | Status | File |
|---|---|---|---|
| `K` is positive definite, from the power series | `integral_bump_mul`: for unit `x`, `y`, `K(x,y)` is a constant times `∫ e^{-β|z-x|²} e^{-β|z-y|²} dz` | replaced | `Energy.lean` |
| `∑_{i,j} K(k_i,k_j) ≥ n²/C` | `sum_kern_ge`, for unit vectors | proved | `Energy.lean` |
| `n ≤ C(2/τ - 1)` for shared heads | `shared_length_le`: `τ n ≤ 2C`, which drops the term `-1` | replaced | `Heads.lean` |
| `R_sh ≤ 2C` | `sharedLimit_le` | proved | `Heads.lean` |

## Step 3

Here `d ≥ 2`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| `s(δ) → 0` | `exists_band`, uniformly in the level and in the direction `e`. The level sets have measure `0` by `uniformSphere_level` | proved | `Levels.lean`, `SphereLaw.lean` |
| The partition into small Borel cells | `exists_simpleFunc_close` | proved | `Density.lean` |
| The heads from the cells, listed by latitude | `card_mem_headLengths`: a finite family of unit keys with unit queries, where each query equals its key if `S` is `True`, and with a real height for each key. If for each key the sum of `e^{β⟨q, k' - k⟩}` over all keys `k'` of at most its height is at most `1/τ`, then the size of the family is in `headLengths S d β τ`. The proof lists the keys by height. `density_step` is the estimate for one partition, after `N → ∞` | proved | `Heads.lean`, `Density.lean` |
| Lemma 1 | `density_lower_bound`, with `g = f 1_Ω` measurable, `0 ≤ g ≤ F` and `∫ g dσ > 0`: every `D ≥ 0` that bounds `D(x)` on `Ω` is positive, and `∫ g dσ / D ≤ R`. `density_to_heads` is the same as a product, also when `∫ g dσ = 0`. The function `Q` need not be measurable | proved | `Density.lean` |

## Step 4

Here `d ≥ 2`, and `e` is any unit vector.

| Written proof | Lean | Status | File |
|---|---|---|---|
| `H(x) < 1/C` for `x ≠ e` | `cut_one_lt` | proved | `Strict.lean` |
| `H(e) = 1/C` | `cut_top` with `integral_kern` | proved | `Strict.lean`, `SphereLaw.lean` |
| `0 < I_- < I_+` and the choice of `λ` | `sq_lt_integral_kern_sq`: `(1/C)² < ∫ K(e,y)² dσ(y)`. It gives a number `a` with `1/C < a` and `a/C < ∫ K(e,y)² dσ(y)` | replaced | `Strict.lean` |
| The density `f_ε` with two values, of mass above `1` | The density `1 + ε(a - K(e,·))`, of mass `1 + ε(a - 1/C)`, inside `lt_sharedLimit` | replaced | `Strict.lean` |
| `H` and `G` are continuous | `continuous_cut`, for `β ≥ 0` and bounded measurable `φ` | proved | `Levels.lean` |
| `G(e) < 0`, the compact set and the choice of `ε` | Steps inside `lt_sharedLimit`. The compact set is `{G ≥ 0}` | proved another way | `Strict.lean` |
| `R_sh > C` | `lt_sharedLimit` | proved | `Strict.lean` |

## Step 5

Here `d = m + 1`, and `β^{(d-1)/2}` is written `√β ^ m`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| The integral over `θ` for `1/C` | Not used. The two bounds below come from cells and from a grid | replaced | `Cover.lean`, `Grid.lean` |
| `C ≤ c' β^{(d-1)/2}` for `β ≥ 1` | `exists_capacityConst_le`, from `capacityConst_le_of_cells` with cells of side `β^{-1/2}` | proved another way | `Cover.lean` |
| `C ≥ c β^{(d-1)/2}` for `β ≥ 1` | `exists_capacityConst_ge_of_one_le`, from `capacityConst_grid_ge`: the minimum-energy inequality for a grid of keys with bounded row sums | proved another way | `Grid.lean` |

## Step 6

Here `d ≥ 2`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| `y'` has the law of `y` and `K(x,y') = K(x,y)`, and `H(x) ≤ 1/(2C) + ½ ∫ K 1[y and y' both visible]` | `cut_le_half`, for `d ≥ 1`. `BothLow e x y` says that `y` and `y'` are both visible, and `lowKern` is `K` on these pairs and `0` elsewhere | proved | `Sharp.lean` |
| Both visible means `|⟨v,e⟩| ≤ z tan(θ/2)`, and the case `z ≤ 0` | Not used in this form. `exists_few_directions`: for every `η > 0` there is `ρ` in `(0,1]` such that, for unit `x`, `y` with `1 - ρ < ⟨x,y⟩ < 1`, the unit vectors `e` with `BothLow e x y` have measure at most `η` | replaced | `Sharp.lean` |
| `P(s) → 0` as `s → 0` | `exists_band` | replaced | `Levels.lean` |
| `C H(x) ≤ 1/2 + …` uniformly on `{z ≤ 1 - η}` | `lintegral_lowKern_le`: with these `η` and `ρ`, the average over `e` and `x` of the integral of `lowKern` is at most `e^{-βρ} + η/C`. So for some `e` the bound `H(x) ≤ (1+ε)/(2C)` holds outside a set of `x` of small measure | replaced | `Sharp.lean` |
| Lemma 1 on `Ω = {z ≤ 1 - η}` | `sharedLimit_ge`, with `Ω = {H ≤ (1+ε)/(2C)}`: for every `η > 0` there is `ρ > 0` such that for all `β > 0` and `ε > 0`, `2(1 - (C e^{-βρ} + η)/ε)/(1+ε) ≤ R_sh/C` | replaced | `Sharp.lean` |
| `R_sh/C → 2` | `tendsto_sharedLimit_div` | proved | `Sharp.lean` |

## Step 7

Here `d = m + 2`, and `β^{d/2}` is written `√β ^ (m + 2)`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| The tilted query `Q(x)` and `⟨Q(x), y - x⟩ ≤ -(|x-y|²/2 + h)/√2` on the band `-1/2 ≤ z ≤ 0` | `exists_query`: for unit vectors `e` and `z` with `⟨e,z⟩ ≥ 0` there is a unit query `q` such that `⟨q, z' - z⟩ ≤ -(|z-z'|²/2 + ⟨e,z⟩ - ⟨e,z'⟩)/2` for every unit vector `z'` with `⟨e,z'⟩ ≤ ⟨e,z⟩`. In the proof `q` is the normalised `z + e` | replaced | `Grid.lean` |
| The integrals over the height and over `S^{d-2}` | `sum_geom_dist_le` and `sum_prod_dist_le`: geometric sums over a grid | replaced | `Grid.lean` |
| `D* ≤ const β^{-d/2}` | `grid_mem_separateLengths`: a grid with `A ≤ β/2` heights and `B ≤ √β/(m+2)` values of each of `m` coordinates is a head of length `A B^m` whose weights are all at least a positive number that depends on `d` only | replaced | `Grid.lean` |
| `R_sep ≥ c_d β^{d/2}` for all `β > 0` | `exists_separateLimit_ge_of_pos` | proved another way | `Grid.lean` |

## Step 8

Here `d = n + 1` with `n ≥ 1`, and `0 < w ≤ 1/4` unless an entry gives a wider range. `freeSet w S` is `Free` for the set `S` of vectors, and `slice a S x` is the set of all `p` with `|p| ≤ 1` and
`⟨p, x - y⟩ ≥ a` for all `y ∈ S`. So `V_i` is a slice with `a = w/4`, and `W` one with `a = w/2`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| `Free_i` is closed, and `Free_i ⊂ Free_{i-1}` | `isClosed_freeSet`, `freeSet_anti` | proved | `Slices.lean`, `Chain.lean` |
| (8.1) | `sum_area_le`. The area `d κ_d` of the sphere is used in `chain_length_le` | proved | `Chain.lean` |
| (8.2) | `card_slices_le` for the count `r ≤ 9/w`, for `w ≤ 1`, and `sum_volume_slices_le` | proved | `Chain.lean` |
| `W` is compact and convex | `isCompact_slice`, `convex_slice`. The function `g` is not named | proved | `Slices.lean` |
| (a) | `closedBall_subset_slice` | proved | `Slices.lean` |
| (b) | `capture` | proved | `Slices.lean` |
| (c) `L`, `K_0` and the polar body | `coneHull` is `L`. It is compact and convex by `isCompact_coneHull` and `convex_coneHull`. `K_0 = L - L` is formed in `area_mul_volume_ge` | proved | `Slices.lean` |
| (c) the projection does not increase area | `volume_le_toSphere`: if a measurable set `A` on the sphere contains `v + √(1-|v|²) x` for all `v` in a measurable set `U` in the open unit ball of `x^⊥`, then the area of `A` is at least the volume of `U`. The proof compares cones | replaced | `Area.lean` |
| (c) `area(R_i) ≥ (w/16)^n |K_0°|` | `area_ge` | proved | `Slices.lean` |
| (d) `|T| ≥ 2^{-n-1} |L|`, in polar coordinates | `volume_shell_ge`. The proof uses that `T` contains `(3/4)L` without `(1/2)L` | proved another way | `Slices.lean` |
| (d) `|V_i| ≥ 2^{-(d+2)} |L|` | `volume_slice_ge` | proved | `Slices.lean` |
| (e) Rogers–Shephard | `volume_difference_le`: `|L - L| ≤ 4^n |L|` for compact convex `L` of positive volume. The binomial coefficient is replaced by `4^n`, which is what (e) uses | replaced | `RogersShephard.lean` |
| (e) John's theorem | `exists_john`, for a compact convex symmetric set that contains a ball about `0` | proved | `John.lean` |
| (e) `|K_0| |K_0°| ≥ n^{-n/2} κ_n²` | `volume_mul_polar` | proved | `John.lean` |
| The claim | `area_mul_volume_ge`. It also covers the first vector of a chain, where `S` is empty | proved | `Slices.lean` |
| `m - 1 ≤ K_d w^{-d/2}` | `chain_length_le`: `m ≤ K_d w^{-d/2}`, because the sum starts with the first vector | proved, slightly stronger | `Chain.lean` |

## Step 9

Here `d ≥ 2`.

| Written proof | Lean | Status | File |
|---|---|---|---|
| Fewer neighbours than colours | A step inside `length_le_chainMax`, with `⌊e/τ⌋` colours | proved | `Upper.lean` |
| The greedy colouring | `exists_colouring`, and `exists_independent` for a large colour class | proved | `Colouring.lean` |
| `n τ/e ≤ L_d(1/β)` | `length_le_chainMax`, for every `β > 0` | proved | `Upper.lean` |
| (9.1), `τ N_sep(τ) ≤ e L_d(1/β) ≤ e(1 + K_d β^{d/2})` | First inequality: `length_le_chainMax`, for the length `n` of every `τ`-reliable head. Second inequality, for `β ≥ 4`: `chainMax_le` with `inv_rpow_neg_half`, without the summand `1`. `separate_length_le` joins the two: `τ n ≤ e K_d β^{d/2}`. `separate_order` states `τ N_sep(τ) ≤ e(1 + K_d β^{d/2})` for `β ≥ 4` and `0 < τ < 1`, without the middle term | proved | `Upper.lean`, `Main.lean` |
| (3), the order of `R_sep` | `separateLimit_le` for `β ≥ 4`, `separateLimit_bounds` and `separate_order` | proved | `Upper.lean`, `Main.lean` |
| The lower bound in (4) | `separateLimit_le_chainMax`, then `chain_order` | proved | `Upper.lean`, `Main.lean` |
| Part (2) | `separate_gain` | proved | `Main.lean` |

## The limit without a mask, part (U)

| Written proof | Lean | Status | File |
|---|---|---|---|
| Upper bound `τ n ≤ C` | `unmasked_length_le` | proved | `Unmasked.lean` |
| Keys in small cells | `exists_small_rows`: for every `n ≥ 0`, some `n + 1` unit keys have all row sums at most `1 + n/C`. They have the least energy, and `energy_update` gives the change of the energy when one key moves | replaced | `Unmasked.lean` |
| Repeating each key `r` times divides the weights by `r` | `unmasked_replicates`: if some `n` keys have all weights at least `τ`, then some `r n` keys have all weights at least `τ/r`, for `r ≥ 1`. Lean does not state the new weights exactly | replaced | `Unmasked.lean` |
| `τ N_un(τ) → C` | `tendsto_unmasked` | proved | `Unmasked.lean` |
| The order of `R_sh` | `sharedLimit_bounds`, for fixed `d ≥ 2` and all large `β` | proved | `Main.lean` |

## The compared theorems

All 7 theorems of `Challenge.lean` are in `Main.lean`: `causal_lookup_main`, `limits_are_suprema`, `unmasked_limit`,
`shared_doubling`, `separate_gain`, `separate_order` and `chain_order`.
`Cover.lean`, `Energy.lean` and `Grid.lean` are adapted from the package "Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys" (not published) by the same
author.
