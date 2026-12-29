# Limits of this formalization

Notation is that of `README.md`: fixed dimension `d ≥ 2`, inverse temperature `β > 0`, the limits `R_sep` for separate queries and `R_sh`
for shared ones, the constant `C`, and the largest length `L_d(w)` of a `w`-chain on the unit sphere.

## Nothing is assumed

No theorem in the library has a cited result as a hypothesis, and no claim of the finding was left out. John's theorem for symmetric
convex bodies and the Rogers–Shephard inequality, which the written proof cites, are proved in the library, the second with `4^n` in
place of the binomial coefficient. The library has no `sorry` and no `native_decide`. The proofs in `Challenge.lean` are placeholders by
design. The proofs are in the library, which `Solution.lean` imports.

## Earlier results and reused proofs

Some of the results were known in part, and some proof material is reused. These works are sources and not hypotheses: everything that
is used from them is proved again in the library. `README.md` describes them in full.

- *Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys*, by Tyler B. Hughes, not
  public when this was written. The modules `Cover`, `Energy` and `Grid` are adapted from its Lean package. For fixed `d` and large `β` it
  also gives the lower bounds of order `β^(d/2)` for `R_sep` and `√β` for `R_sep / R_sh`, the lower bound of order `w^(-d/2)` for `L_d(w)`,
  and `R_sh ≤ 2C`. It has neither the matching upper bounds nor the sharpness of the factor `2`.
- *The log n law for causal attention lookup holds at low temperature exactly when the scores are balanced*, by Tyler B. Hughes, not
  public when this was written. It has the least energy `1/C` on the sphere, which gives `R_sh ≤ 2C` in a few lines.
- *A causal mask raises the lookup capacity of a normalized attention head by a factor log n*, by Tyler B. Hughes
  (doi:10.5281/zenodo.25667925). It bounds the sum of the weights, by `C` without a mask and by `C log n + 1 + C(2β + d/4)` with one.
  The bounds `τ N_un(τ) ≤ C` and `R_sh ≤ 2C` follow from it in a few lines.
- *Sharp Support and Memory Bounds for Weighted Softmax Attention*, anonymous (doi:10.5281/zenodo.25131000), Section 3.1. It has the least
  energy `1/C` on the sphere and the bound `C` for the sum of the weights without a mask, for unit keys.
- *Maximizing Diversity in Biology and Beyond*, by Tom Leinster and Mark W. Meckes (arXiv:1512.06314), Theorem 6.1. It is about finite
  symmetric similarity matrices. For a head without a mask whose queries equal its keys, it bounds the sum of the weights by the
  reciprocal of the least energy on these keys. For unit keys that is at most `C`, which gives `τ N_un(τ) ≤ C`.
- *The maximum entropy of a metric space*, by Tom Leinster and Emily Roff (arXiv:1908.11184), Theorem 7.1. On a nonempty compact
  Hausdorff space with a continuous symmetric nonnegative similarity kernel positive on the diagonal, the maximum diversity over
  probability measures is the same for all orders in `[0, ∞]`. For the sphere kernel, the maxima at orders `∞` and `2` thus agree.
  For shared unit queries and keys without a mask, `unmasked_limit` independently proves `τ N_un(τ) → C` as `τ → 0+`.
- *On convexified packing and entropy duality*, by Shiri Artstein, Vitali Milman, Stanislaw Szarek and Nicole Tomczak-Jaegermann
  (arXiv:math/0407238), Section 2. It defines the sequences called `w`-chains here, for general sets, as convexified packings.
- *Adapting to Low-Dimensional Opponent Behavior in Vector-Payoff Games*, by Aleksandr E. Lyakh and Yuriy Dorn
  (doi:10.5281/zenodo.25628080), Theorem 8. After a lift to the sphere its construction gives the lower bounds for `R_sep`,
  `R_sep / R_sh` and `L_d(w)`. It has no upper bound of order `w^(-d/2)` on the sphere. The Lean proofs do not use it.
- *How Reusable Are Benchmarks with Richer Feedback?*, by Youssef Allouah and John Duchi (arXiv:2609.32109).
  For `d ≥ 3`, the proof of Lemma 3.3 gives a quadratic gap. Adding layers and lifting the points to the sphere gives
  the same three lower bounds. The Lean proofs use a separate construction.
- *Retrieval Capacity of Softmax Attention*, by Kunal Tyagi (doi:10.5281/zenodo.25639005), Theorem 2.3. It has the lower bound for the limit
  `C` without a mask. The lemma `exists_small_rows` uses the same construction, keys of least energy.

## What the theorems leave open

- **Constants.** The orders `β^(d/2)`, `β^((d-1)/2)`, `√β` and `w^(-d/2)` hold up to constants that depend on `d`. The best constants are
  not determined, and the explicit `K_d` is not optimised.
- **The factor for shared queries.** `R_sh / C` is above `1` and at most `2` for every `β > 0`, and tends to `2` as `β → ∞`. Its value at a
  given `β` is not determined.
- **Growing dimension.** The dimension is fixed while `β → ∞`. Nothing is said about `d` and `β` that grow together.
- **Unit vectors and no biases.** All queries and keys have norm `1`, and the scores are `β⟨q_i,k_j⟩` without a term for the position.
- **Every lookup counts.** The numbers of lookups require `t_i ≥ τ` for every `i`. Heads in which a few lookups fail are not treated.
- **Attention in practice.** The theorems are about the best choice of queries and keys in one head. They say nothing about whether
  training finds it, or about the accuracy of a full model.

## Where Lean takes another route

- The minimum-energy inequality comes from Gaussian integrals instead of the power series of the exponential function.
- For `C < R_sh` the density on the sphere is a multiple of a constant minus the kernel, instead of a function with two values.
- For `R_sh / C → 2` the direction that orders the keys is chosen by an average over all directions, instead of a bound for one direction.
- The lower bounds for `C` and `R_sep` come from explicit grids of keys instead of integrals over the sphere.
- The limit without a mask uses keys of least energy instead of small cells.
- The area of a piece of the sphere is compared with a volume through cones instead of a projection.

The details are in `sources/lean-proof.md`.
