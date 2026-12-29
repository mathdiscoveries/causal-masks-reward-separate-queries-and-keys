# Causal masks reward separate queries and keys (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A causally masked softmax attention head looks up stored unit vectors, the keys `k_1, …, k_n` in `ℝ^d`. Query `i` sees only
the keys `1, …, i`. With the bias-free scores `β⟨q_i,k_j⟩`, where `β > 0` is the inverse temperature, its weight on the correct key is

`t_i = e^{β⟨q_i,k_i⟩} / Σ_(j ≤ i) e^{β⟨q_i,k_j⟩}`.

How many lookups can all have `t_i ≥ τ`, for a small `τ > 0`? Queries and keys are unit vectors. The queries are *shared* if
`q_i = k_i` for every `i`, and *separate* if they are chosen freely.

- `N_sep(τ)` and `N_sh(τ)` are the largest numbers `n` of lookups with `t_i ≥ τ` for all `i`, for separate and for shared queries.
- `R_sep` and `R_sh` are the limits of `τ N_sep(τ)` and `τ N_sh(τ)` as `τ → 0+`.
- `N_un(τ)` is the largest number of lookups for shared queries without the mask, where every query sees all `n` keys.
- `C = e^β / Φ`, where `Φ` is the average of `e^{β⟨x,y⟩}` over a uniform unit vector `y`. It does not depend on the unit vector `x`.

## Results

Throughout this list `d ≥ 2` is a fixed integer. All 7 theorems are proved in Lean without `sorry`, without `native_decide` and
without a cited result as a hypothesis. They are the theorems listed in `comparator.json`, in the namespace
`CausalMaskSeparateQueriesBeatSharedOnes`.

1. `causal_lookup_main`. The main statement.
   - For every `β > 0`: `C` is `e^β` divided by the average of `e^{β⟨x,y⟩}` over `y`, for every unit vector `x`. The numbers
     `N_sep(τ)`, `N_sh(τ)` and `N_un(τ)` exist for `0 < τ < 1`. As `τ → 0+`, `τ` times these numbers tends to `R_sep`, `R_sh` and `C`.
   - `C < R_sh ≤ 2C` for every `β > 0`: with shared queries the mask raises the limit, and at most doubles it.
   - `R_sh / C → 2` as `β → ∞`, so the factor `2` is sharp.
   - For all large `β`, `R_sep` lies between two positive multiples of `β^(d/2)`, `R_sh` between two positive multiples of
     `β^((d-1)/2)`, and `R_sep / R_sh` between two positive multiples of `√β`. The multiples may depend on `d` but not on `β`.
     So `R_sep / R_sh → ∞` as `β → ∞`.
2. `limits_are_suprema`. For `β > 0`, `R_sep` is the least upper bound of `n · min_i t_i` over all heads with `n ≥ 1` unit queries
   and `n` unit keys, and `R_sh` is the least upper bound over the shared ones. The largest numbers `N_sep(τ)` and `N_sh(τ)` exist
   for `0 < τ < 1`, and `τ N_sep(τ)` and `τ N_sh(τ)` converge.
3. `unmasked_limit`. For `β > 0`, `Φ` is the same for every unit vector `x`. For `0 < τ < 1`, `N_un(τ)` exists and
   `τ N_un(τ) ≤ C`. As `τ → 0+`, `τ N_un(τ) → C`.
4. `shared_doubling`. `C < R_sh ≤ 2C` for every `β > 0`, and `R_sh / C → 2` as `β → ∞`.
5. `separate_gain`. `R_sep / R_sh` has the exact order `√β` for all large `β`, and tends to infinity as `β → ∞`.
6. `separate_order`. `R_sep` has the exact order `β^(d/2)` for all large `β`. For all `β ≥ 4` and `0 < τ < 1`,
   `τ N_sep(τ) ≤ e (1 + K_d β^(d/2))` with the explicit constant `K_d` below.
7. `chain_order`. A `w`-chain is a sequence of unit vectors `x_1, …, x_m` in `ℝ^d` for which there are vectors `p_i` with
   `|p_i| ≤ 1` and `⟨p_i, x_i - x_j⟩ ≥ w` for all `j < i`. The largest length `L_d(w)` exists for `0 < w ≤ 1`. It is at most
   `1 + K_d w^(-d/2)` for `0 < w ≤ 1/4`, and it has the exact order `w^(-d/2)` for all small `w`.

Here `K_d = 3 κ_d √(d/a_d)` and `a_d = 64^(-(d-1)) 2^(-(d+2)) κ_(d-1)² (d-1)^(-(d-1)/2)`, where `κ_m = π^(m/2) / Γ(m/2+1)` is the volume
of the unit ball of `ℝ^m`. That it is this volume, for every `m ≥ 1`, is part of `chain_order`.

## What is not shown

The orders of growth hold for a fixed `d`, and their constants depend on `d`. The leading constant of `R_sep` is not determined, and
neither is the exact value of `R_sh / C` at a given `β`. The theorems are about the best choice of unit queries and unit keys, without
key biases. They do not say that training finds such a choice. See `BARRIERS.md`.

## Files

- `Challenge.lean`: the definitions and the 7 statements, with placeholder proofs. `Solution.lean` imports the library, which
  proves them.
- `CausalMaskSeparateQueriesBeatSharedOnes/Defs.lean`: the same definitions for the library. `Basic.lean`: first facts about them.
- `SphereLaw.lean`, `Levels.lean`, `Cover.lean`: the uniform measure on the sphere, the part of the sphere below a level, and small
  cells.
- `Energy.lean`: the minimum-energy inequality. `LimitLemma.lean`, `Heads.lean`: the limits, and `R_sh ≤ 2C`.
- `Unmasked.lean`: the limit without a mask.
- `Density.lean`: heads from densities on the sphere. `Strict.lean`: `C < R_sh`. `Sharp.lean`: `R_sh / C → 2`.
- `Grid.lean`: the lower bounds for `C` and `R_sep`.
- `John.lean`, `RogersShephard.lean`, `Area.lean`, `Slices.lean`, `Chain.lean`: the upper bound for chains.
- `Colouring.lean`, `Upper.lean`: from heads to chains, and the upper bound for `R_sep`.
- `Main.lean`: the 7 compared theorems.
- `Sanity.lean`: 55 theorems, which give data that meet the hypotheses of each compared theorem and, for every definition in
  `Challenge.lean`, a statement that holds and one that fails.
- `Verify.lean`: prints the axioms of all 275 public theorems of the library, `Sanity.lean` included. Only `propext`,
  `Classical.choice` and `Quot.sound` occur.
- `sources/`: the statement in words, the written proof, the search log for earlier work, and `sources/lean-proof.md`, which
  matches the written proof with the Lean proof.

## Prior Work and Antecedents

Three earlier results of ours overlap with this one. The bound `R_sh ≤ 2C` follows from each of them, which are the first three
entries of this list. The lower bounds for `R_sep`, for `R_sep / R_sh` and for `L_d(w)` follow for large `β` and small `w` from
the third. They also follow from a construction of Lyakh and Dorn. For d >= 3 another construction uses the quadratic identity of Allouah and Duchi. Both are listed below.
The bound `τ N_un(τ) ≤ C` follows from the first entry, and from the fourth and the fifth.
The matching lower bound, and so the limit `C` without a mask, follows from Theorem 2.3 of the last entry. The other
parts, which are `C < R_sh`, the limit `R_sh / C → 2`, and the upper bounds for `R_sep`, `R_sep / R_sh` and `L_d(w)`, were not found in
the searches logged in `sources/litsearch.md`. No theorem in this package assumes a result from any of these works.
Where an entry says that a work has no result of some kind, this describes what was read of it. It is not a proof that the work has none.

- **Tyler B. Hughes**, *"A causal mask raises the lookup capacity of a normalized attention head by a factor log n"* (`https://github.com/mathdiscoveries/causal-lookup-capacity-is-c-log-n-o-1`), Theorem unmasked_capacity of its Lean package. Earlier work of ours on the sum of the weights, not on the smallest one. The theorem unmasked_capacity bounds the total of a head without a mask by C, for unit queries and unit keys. This gives R_sh <= 2C in a few lines, and tau N_un(tau) <= C at once. Both are proved here again through the minimum-energy inequality, in `shared_doubling` and `unmasked_limit`. Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- **Tyler B. Hughes**, *"The log n law for causal attention lookup holds at low temperature exactly when the scores are balanced"* (not published). Earlier work of ours. It identifies the least energy on the sphere as 1/C, which gives R_sh <= 2C in the same way. That bound is proved here again in `shared_doubling`. The identifier is its name in the author's archive. It was not yet public when this was written. Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- **Tyler B. Hughes**, *"Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys"* (`https://github.com/mathdiscoveries/qk-normalized-attention-lookup-capacity-prove`). Earlier work of ours on the sum of the weights. For fixed d and large beta, it gives the lower bounds of order beta^(d/2) for R_sep and of order sqrt(beta) for R_sep/R_sh, and with them the lower bound of order w^(-d/2) for chains. These are the lower bounds in `separate_order`, `separate_gain` and `chain_order`. The grid of keys, the queries, the cells on the sphere and the Gaussian integrals of its Lean package are adapted here. It also gives R_sh <= 2C. It has neither the matching upper bounds nor the sharpness of the factor 2. The address is the one set for its Lean package, which was not yet public when this was written. Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- *"Sharp Support and Memory Bounds for Weighted Softmax Attention"* (`https://doi.org/10.5281/zenodo.25131000`), Version 1.1, Section 3.1 and Proposition 4. A head without a mask. Section 3.1 bounds the total correct weight by C for unit keys. If each of n weights is at least tau, the total is at least n tau, so this gives the bound tau N_un(tau) <= C of `unmasked_limit`, which is proved here through the minimum-energy inequality. It has no causal mask. This is version 1.1. Version 1.0 is doi:10.5281/zenodo.25112268. The record gives the author only as Anonymous.
- **Tom Leinster, Mark W. Meckes**, *"Maximizing Diversity in Biology and Beyond"* (`https://arxiv.org/abs/1512.06314`), Theorem 6.1. Symmetric similarity matrices. For a head without a mask on finitely many keys, with every query equal to its key, it bounds the total weight by the reciprocal of the least energy on these keys. For unit keys that is at most C, which gives the bound tau N_un(tau) <= C of `unmasked_limit`. That bound is proved here through the minimum-energy inequality.
- **Tom Leinster, Emily Roff**, *"The maximum entropy of a metric space"* (`https://arxiv.org/abs/1908.11184`), Theorem 7.1. On a nonempty compact Hausdorff space with a continuous symmetric nonnegative similarity kernel positive on the diagonal, Theorem 7.1 gives the same maximum diversity over probability measures for every order in [0, ∞]. For the unit sphere with kernel K(x,y) = exp(β(⟨x,y⟩ − 1)), this equates the maxima at orders ∞ and 2. For d ≥ 2 and β > 0, `unmasked_limit` independently proves the corresponding limit τ N_un(τ) → C as τ → 0+ for shared unit queries and keys without a mask, using finite sums of kernel values.
- **Fritz John**, *"Extremum Problems with Inequalities as Subsidiary Conditions"* (`https://doi.org/10.1007/978-3-0348-0439-4_9`), Traces and Emergence of Nonlinear Programming (2014), 197-215, a reprint of an article of 1948. John's theorem on ellipsoids and convex bodies. The written proof uses the case of a symmetric body, K between an ellipsoid and sqrt(n) times it. Lean proves this case in the lemma `exists_john`, for an ellipsoid with centre 0, and `chain_order` uses it. The proof takes a linear map T with the largest value of |det T| among those that send the unit ball into K. The article was not opened.
- **C. A. Rogers, G. C. Shephard**, *"The difference body of a convex body"* (`https://doi.org/10.1007/BF01899997`), Archiv der Mathematik 8 (1957), 220-233. The written proof starts from `|L-L| <= binom(2n,n) |L|` for convex bodies `L in R^n`. The original article was not opened. We read the estimate `|L-L| <= 4^n |L|` in Lemma 2.1 of Economical Convex Coverings and Applications by Arya, da Fonseca and Mount. This is the bound needed in Step 8(e) for the upper bound in `chain_order`. Lean proves it in `volume_difference_le` for compact convex L of positive volume.
- **Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet**, *"Clustering in Causal Attention Masking"* (`https://arxiv.org/abs/2411.04990`), arXiv:2411.04990. Token dynamics under causal attention with queries equal to keys. The points of an infinite sequence of independent uniform points on the sphere of R^d that are farther than delta from all earlier ones have an expected number of order beta^((d-1)/2) for delta of order beta^(-1/2). It has no count of reliable lookups.
- **Niles Yang**, *"Gaussian Self-Attention at Long Contexts: Sharp Rates, Score Rank, and Causal Masks"* (`https://arxiv.org/abs/2611.40895`), arXiv:2611.40895. Average risk for random Gaussian tokens under full and causal masks. No largest number of lookups over all choices of keys.
- **Theodore Maselko**, *"Separate, Project, and Amplify: Attention's Geometry of Retrieval"* (`https://doi.org/10.5281/zenodo.18706368`), Zenodo record. Retrieval capacity by spherical codes in a transformer without a causal mask. The capacity grows with the size of the scores, not at a fixed beta.
- **Ali Kayyam, Anusha Madan Gopal, M Anthony Lewis**, *"Do Transformers Need Three Projections? Systematic Study of QKV Variants"* (`https://arxiv.org/abs/2606.04032`), arXiv:2606.04032. Experiments that compare shared with separate projections for queries and keys. No capacity theorem.
- **Maggie Chlon, Leon Chlon**, *"Symmetry Breaking Is the Price of Finite Capacity"* (`https://arxiv.org/abs/2610.36138`), arXiv:2610.36138. Bilinear heads of limited rank under squared error. No causal mask and no count of lookups.
- **Hao Guo, Sudhaunshu Hardikar, Simon Dennis, Rivaan Patil, Kevin Shabahang**, *"Linear Attention Has Superlinear Capacity"* (`https://arxiv.org/abs/2612.03155`), arXiv:2612.03155. Retrieval with exact cues in linear attention. No causal softmax.
- **Ayoub Ghriss, Sourav Chakraborty**, *"Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones"* (`https://arxiv.org/abs/2607.17419`), arXiv:2607.17419. Recall in linear attention as a packing problem on the sphere. The capacity theorem is for linear attention. Causal softmax attention appears as the model that is approximated and as a baseline in the experiments.
- **Jerry Yao-Chieh Hu, Dennis Wu, Han Liu**, *"Provably Optimal Memory Capacity for Modern Hopfield Models: Transformer-Compatible Dense Associative Memories as Spherical Codes"* (`https://arxiv.org/abs/2410.23126`), arXiv:2410.23126. Optimal capacity of kernelized Hopfield models by spherical codes. No causal mask.
- *"The Memory Cost of Reliable Multi-Query Recall"* (`https://doi.org/10.5281/zenodo.25261502`), Zenodo record. Message bits that reliable recall needs over several queries. No causal softmax. The record gives the author only as Anonymous.
- **Dmitriy Bilyk, Michelle Mastrianni, Ryan W. Matzke, Stefan Steinerberger**, *"Polarization and Greedy Energy on the Sphere"* (`https://arxiv.org/abs/2302.13067`), arXiv:2302.13067. Sequences of points on the sphere, each chosen to minimise an energy. Known here from its abstract only.
- **Oleg R. Musin**, *"The one-sided kissing number in four dimensions"* (`https://arxiv.org/abs/math/0511071`), arXiv:math/0511071. Unit spheres that do not overlap, lie in a closed half-space and touch a fixed unit sphere, which itself touches the boundary of the half-space. The largest number of them is studied. Known here from its abstract only, which mentions no order on the spheres.
- **Justin Y. Chen, Ying Feng, Piotr Indyk, Michael Kapralov, Ekaterina Kochetkova, Boris Prokhorov**, *"Attention under Bounded Key-Query Similarity: Space Complexity and Transformer Anisotropy"* (`https://arxiv.org/abs/2610.35020`), arXiv:2610.35020. Memory in bits for approximating attention. No count of reliable lookups.
- **Jun He, Deying Yu**, *"Finite-Horizon Observability and Streaming Complexity of Softmax Attention"* (`https://arxiv.org/abs/2612.10650`), arXiv:2612.10650. How many bits a streaming algorithm must keep to answer softmax attention queries. Known here from its abstract only, which does not mention a comparison of separate and shared queries.
- **Lukas Haverbeck, Carmen Amo Alonso, Andres Felipe Posada-Moreno, Sebastian Trimpe, Marco Pavone**, *"The risk of KV cache compression"* (`https://arxiv.org/abs/2607.01520`), arXiv:2607.01520. The least risk of compressing the cache of keys and values. Known here from its abstract only.
- **Justin Y. Chen, Ying Feng, Piotr Indyk, Michael Kapralov, Ekaterina Kochetkova, Boris Prokhorov**, *"Towards Tight Bounds for Streaming Attention"* (`https://arxiv.org/abs/2606.07205`), arXiv:2606.07205. Bounds on the space needed to approximate attention over a stream. No count of reliable lookups.
- **Micah Adler**, *"A Capacity-Based Rationale for Multi-Head Attention"* (`https://arxiv.org/abs/2509.22840`), arXiv:2509.22840. How many relations between tokens one layer can recover with a given number of parameters. No causal mask and no count of lookups on the sphere.
- **Gábor Hegedüs**, *"Non-uniform skew versions of Bollobás' Theorem"* (`https://arxiv.org/abs/2305.14191`), arXiv:2305.14191. By its title, ordered versions of a theorem of Bollobás on pairs of sets. Known here from its title only, so nothing is said about its content.
- **Alex Henry, Prudhvi Raj Dachapally, Shubham Pawar, Yuxuan Chen**, *"Query-Key Normalization for Transformers"* (`https://arxiv.org/abs/2010.04245`), arXiv:2010.04245. Transformers in which queries and keys are normalized before the softmax. This is the setting of unit queries and unit keys. It has no capacity theorem.
- **Gene Li, Pritish Kamath, Dylan J. Foster, Nathan Srebro**, *"Understanding the Eluder Dimension"* (`https://arxiv.org/abs/2104.06970`), Definitions 1 and 2. The eluder dimension is a largest length of a sequence in which each new point has a condition on the earlier ones. The star number is the same without the order. The condition there is another one than for a w-chain.
- **Sunil Arya, Guilherme D. da Fonseca, David M. Mount**, *"Economical Convex Coverings and Applications"* (`https://arxiv.org/abs/2303.08349`), Lemma 2.1 quotes the Rogers–Shephard bound `|L-L| <= 4^n |L|` for convex bodies `L in R^n`. In Step 8(e), L is the convex hull of the projected slice and the origin. Lean proves the estimate in `volume_difference_le` and uses it for the upper bound in `chain_order`.
- **Sunil Arya, David M. Mount**, *"Optimal Volume-Sensitive Bounds for Polytope Approximation"* (`https://arxiv.org/abs/2303.09586`), arXiv:2303.09586. Number of facets of a polytope that approximates a convex body, in terms of the volume of the body. Known here from its abstract only, which mentions no ordered sequences of points.
- **Sunil Arya, Guilherme D. da Fonseca, David M. Mount**, *"Optimal Area-Sensitive Bounds for Polytope Approximation"* (`https://arxiv.org/abs/2306.15648`), Lemmas 3.4, 3.7 and 4.2. The authors bound the number of facets needed to approximate a convex body in terms of its surface area. In Lemma 4.2 they combine the lower bound for Mahler volume (Lemma 3.4) with polarity between the projected dual base and the projected cap of the conjugate function, up to translation and scaling (Lemma 3.7). Step 8 adapts this method for the upper bound in `chain_order`. For `0 < w <= 1/4`, Step 8(e) uses John’s theorem to bound the volume product of the difference body and its polar from below. This gives `area(R_i) |V_i| >= a_d w^(d-1)`. Cauchy–Schwarz then bounds the chain length using the total area of the disjoint spherical regions (8.1) and the sum of the slice volumes (8.2).
- **Yuhe Sui, Jianing Zhang, Yingzhi Tang**, *"Intrinsic Interaction Geometry Controls the Low-Rank Complexity of Softmax Attention"* (`https://arxiv.org/abs/2608.28150`), Section I.1. For points on the sphere, queries equal to keys and no mask, it finds the order min(n, (1+beta)^((d-1)/2)) of the largest rank needed to approximate the attention matrix up to a fixed error 0 < eps < 1 in the l1 norm of every row, for fixed d. The power of beta is the one of R_sh. It has no count of lookups.
- **Samuel Korsky**, *"Sharp Antipode-Neighbor Bounds in Every Dimension"* (`https://arxiv.org/abs/2610.14037`), arXiv:2610.14037. Compares the number of close pairs in a finite set with the number of pairs at nearly the largest distance. Known here from its abstract only.
- **Meiying Xue, Yu Wang, Bing Zhou**, *"Attention Regulates Resolution, Not Sharpness: A Diffraction Limit for the Softmax Scale"* (`https://arxiv.org/abs/2612.29209`), arXiv:2612.29209. Experiments with normalized queries and keys. Without a learned gain, 16 generally minimizes text loss on the grid at head dimensions 64 and 128 for contexts of 512 to 8K tokens. Three sweeps at dimension 128 favor another scale within the noise (reference seed 1 and middle shape seeds 0 and 2). The single-document 8K averages are inconclusive. For RNA at head dimension 64, Table 11 gives 16 for single nucleotides, 11.3 for 3-mers and 13.45 for 5-mers. For packed text at 32K tokens it is about 22.6 at both dimensions. It has no count of lookups.
- **Sunil Arya, David M. Mount**, *"Duality Bounds for Convexified Packing in Hilbert Geometry"* (`https://arxiv.org/abs/2608.05533`), arXiv:2608.05533. Points in a convex body inside a larger one are measured in the Hilbert metric of the larger body. The upper bound for convexified packing involves packings of the reversed polar pair. Our chain bound concerns Euclidean distance on a sphere.
- **Youssef Allouah, John Duchi**, *"How Reusable Are Benchmarks with Richer Feedback?"* (`https://arxiv.org/abs/2609.32109`), arXiv:2609.32109. Frontier capacity counts successive improvements of profiles in the unit cube. The weights range over a nonempty compact subset of the probability simplex. Reflecting each coordinate around its midpoint gives the sign of our margin condition, with a restriction on the directions. The proof of Lemma 3.3 gives an exact quadratic gap on the whole parameter cube. For d >= 3, Section 9 of our paper adds ordered layers to the profiles of Allouah and Duchi and lifts them to the sphere to obtain the lower bounds in `chain_order`, `separate_order` and `separate_gain`. The Lean proofs do not use this construction.
- **Shiri Artstein, Vitali Milman, Stanislaw Szarek, Nicole Tomczak-Jaegermann**, *"On convexified packing and entropy duality"* (`https://arxiv.org/abs/math/0407238`), Section 2. The sequences of `chain_order` under another name. Section 2 defines the convexified packing number for a set K and a symmetric convex body B as the supremum of finite lengths of sequences in K for which each translate x + int B misses the convex hull of the points before x. For the unit sphere and the ball of radius w this is L_d(w). The duality theorem assumes symmetric convex bodies. Ordinary separation already gives the upper order on the circle by counting arcs. We found no sharp spherical upper order there for general d >= 3.
- **Aleksandr E. Lyakh, Yuriy Dorn**, *"Adapting to Low-Dimensional Opponent Behavior in Vector-Payoff Games"* (`https://doi.org/10.5281/zenodo.25628080`), Theorems 5 and 8. Theorem 5 bounds a sum of powers of the distances of points in R^q from the convex hull of the earlier points. With q = d it gives an upper bound of order w^(-(d+1)/2) for L_d(w), weaker than `chain_order`. The construction in the proof of Theorem 8, with q = d - 1 and after a lift to the sphere, gives the lower bounds of `separate_order`, `separate_gain` and `chain_order`. It is not used in the Lean proofs. It was read after they were written.
- **Kunal Tyagi**, *"Retrieval Capacity of Softmax Attention"* (`https://doi.org/10.5281/zenodo.25639005`), Theorems 2.3 and 2.7. For d ≥ 1, β > 0 and 0 < τ < 1, Theorem 2.3 gives at least floor(1 + (1/τ − 1) C) reliable lookups without a mask using unit keys of equal mass, each queried by itself. The lemma `exists_small_rows` adapts this construction for the lower bound in `unmasked_limit`. It minimizes the total kernel energy of n + 1 unit keys and averages over uniform replacements of one key at a time to bound every row sum by 1 + n/C. The written proof in `sources/proof.md` uses small cells. Theorem 2.7 is about the largest number of records that a head without a mask can retrieve with weight at least a fixed threshold, for queries and keys in the unit ball and keys with positive base weights that can be chosen freely. In dimensions 1, 2, 8 and 24 it finds the leading term, which has the order of the score scale to the power d/2. It has no causal mask. The title page gives the name as Kunal Tyagi.

## Remarks on the search logs

The search logs are dated records and stay as they were written. Five passages need a remark.

- `sources/litsearch.md`, "Search outcomes", row B (December 25, 2026). The sentence "These are greedy sequences that minimise partial potentials
  for Riesz-type kernels" does not hold for all of the 10 CORE and 3 zbMATH results. It is meant for the ones on greedy energy: "Polarization
  and Greedy Energy on the Sphere", which CORE returned twice, and the two zbMATH records "Energy, Polarization, and Separation of Greedy Sequences
  for Riesz and Green Kernels" and "Asymptotics of greedy energy sequences on the unit circle and the sphere". The CORE result "Asymptotics of
  Greedy Energy Points" treats greedy points for general symmetric kernels. The other seven CORE results are about kernel learning for protein
  function prediction, kernel methods for partial differential equations, and holomorphic semigroups. The third zbMATH record is a volume of conference
  proceedings.
- Log of the later searches of December 27, 2026, "Depth of reading". The sentence "How far each candidate was read is in the table of candidates"
  is wrong. The table gives passages and topics, not the depth. For C11 (arXiv:2610.14037), C13 (arXiv:2303.09586), C14 (Economic cap
  coverings for log-concave measures) and C15 (on the capacity of the LSE Dense Associative Memory) only the abstract was read. The texts of C8 (arXiv:2607.17419), C12
  (arXiv:2303.08349) and C16 (arXiv:2611.40895) were searched and not read in full, and Lemma 2.1 of C12 was read. For the other candidates the full
  text was opened and the parts that matter here were read. This log is a record of the author and is not part of this package.
- The same log, "Not searched", entry on OpenAlex. The sentence "The query on sequences of halfspaces was not repeated" is wrong. There
  were two attempts. The search tool blocked the one at 20:17:32 UTC locally and sent nothing. At 20:31:23 UTC the connection was refused.
  Neither attempt returned results, and there was no successful retry. The correction of December 28, 2026 at the end of that log says that the
  query "was sent at 20:17:32". That is wrong too, because nothing was sent then.
- The same log, "Not searched", entry "Citing works of the preprints on Zenodo: not indexed by the engines above". This is wrong for OpenAlex. It
  lists the preprint "Sharp Support and Memory Bounds for Weighted Softmax Attention" (W7250730610) with one citing work, and it also returned "The Memory
  Cost of Reliable Multi-Query Recall" (W7252471559), which cites that preprint. What is true is that the lists of works citing the
  Zenodo preprints were not searched. The list of references of W7252471559 names version 1.0 of that preprint, doi:10.5281/zenodo.25112268.
- The same log, table of candidates. The engine "datacite" is wrong for C1, C2 and C3, which are not hits of the DataCite searches of December 27.
  C1 (doi:10.5281/zenodo.25131000) was a hit of December 25. C2 (doi:10.5281/zenodo.25667925) is a paper of the author, and C3
  (doi:10.5281/zenodo.25639005) was known from other papers of the author. Their records on Zenodo were opened. The engine "arxiv" is wrong for C4, C9 and C10 (arXiv:2608.28150, 2606.04032 and 2610.35020). They were
  known from the log of December 25, and their texts were opened on arXiv. It is also wrong for C16 (arXiv:2611.40895), which none of the arXiv
  searches of December 27 returned. C16 was the only hit of the arXiv search of December 25 at 15:31:43 UTC and is candidate C4 of that day.

## Verification

```sh
lake build CausalMaskSeparateQueriesBeatSharedOnes Solution
lake env lean CausalMaskSeparateQueriesBeatSharedOnes/Verify.lean
```

The seven compared statements in `Challenge.lean`, proved in `Main.lean`, formalize the
[companion paper](https://mathdiscoveries.org/results/causal-masks-reward-separate-queries-and-keys)'s
lookup limits, sharp doubling bound, gain from separate queries and spherical chain bound.
The [list above](#results) pairs each result with its theorem.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
