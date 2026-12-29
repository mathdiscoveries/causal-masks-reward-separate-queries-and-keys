# Search log

> This package omits the external script described here.

Claim: Under a causal mask, do separate queries and keys beat shared ones by an unbounded factor?
Written with the external script (the literature-search skill).

## Restatements

Original terms: d >= 2, beta > 0, unit q_i, k_i in R^d, t_i = exp(beta<q_i,k_i>) / sum_{j<=i} exp(beta<q_i,k_j>) >= tau for EVERY i. N_sep, N_sh = largest n (free q_i; q_i = k_i). R = limsup_{tau->0} tau N(tau). C_d(beta) = e^beta/Phi_d(beta).

**A. Discrete geometry (ordered cap packing with bounded one-sided overlap).** Key k_i = point x_i on S^{d-1}; query q_i = pole of a cap whose boundary passes through x_i; 1/tau = allowed soft depth. Shared case: every point x_i has at most 1/tau earlier points in its soft cap of radius about beta^{-1/2} centred at x_i (one-sided degree / one-sided kissing condition, sum over j <= i). Separate case: the cap may be any cap with x_i on its boundary, so the condition is an ordered (skew) point-cap incidence condition of Bollobas set-pair type, "for all i, cap_i contains few x_j with j < i". Quantifiers: for all i; sup over n, points and caps; then limsup tau->0 at fixed beta, then beta->infinity at fixed d. The hard-cap replacement of the exponential weight is a search lead, not an equivalence.

**B. Potential theory (sequentially constrained kernel energy on the sphere).** Kernel K(x,y) = e^{beta<x,y>} on S^{d-1}, equivalent to a Gaussian kernel on the sphere. Shared case: ordered points with partial potentials U_i(x_i) = sum_{j<=i} K(x_i,x_j) <= e^beta/tau for all i; maximise n. Energy sum >= n^2 Phi_d(beta) gives the factor 2. This is the opposite of a greedy (Leja) sequence, which minimises each partial potential. Continuum form: a density filled in time order, with the potential of the already filled part bounded at each new point. Separate case: the potential is evaluated at q_i and compared with e^{beta<q_i,k_i>}. Same quantifiers and normalisation as above. The continuum form is a search lead.

**Search outcomes.**

- A: Google Scholar, query `ordered point-cap incidence packing sphere "one-sided" caps each containing few earlier points skew Bollobas`: 0 results. Scholar retry `one-sided kissing number spherical caps ordered points at most k earlier points packing sphere`: 10 results on kissing numbers, contact numbers and codes in caps, no ordered soft-depth count. zbMATH `one-sided kissing number` (5) and `skew Bollobas theorem` (12 total, 10 returned): relatives only. No broader theorem was found that specialises to the claim.
- B: CORE, query `sequential points sphere partial potential Gaussian kernel bounded maximal number greedy energy ordering`: 10 results; zbMATH `greedy energy sequences sphere`: 3 results. These are greedy sequences that minimise partial potentials for Riesz-type kernels. None maximises the count under a bound on every partial potential.
- Limitation: titles and search records were screened for most hits; abstracts or texts were read only for the logged candidates as stated in their rows.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T15:29:40Z | arxiv |  |  | all:"softmax attention" AND all:"causal mask" AND all:capacity | 0 | 0 | records/20261225T152940Z-arxiv-all-softmax-attention-and-all-causal-mas.json |
| 2026-12-25T15:29:54Z | arxiv |  |  | all:"attention" AND all:"spherical codes" AND all:"queries and keys" | 0 | 0 | records/20261225T152954Z-arxiv-all-attention-and-all-spherical-codes-an.json |
| 2026-12-25T15:30:12Z | hexagon |  |  | causal mask softmax attention number of reliable lookups separate queries keys | 0 | 0 | records/20261225T153012Z-hexagon-causal-mask-softmax-attention-number-of.json |
| 2026-12-25T15:30:22Z | datacite |  |  | attention AND reliable AND (recall OR lookup OR retrieval) AND keys AND sphere | 6 | 6 | records/20261225T153022Z-datacite-attention-and-reliable-and-recall-or-loo.json |
| 2026-12-25T15:30:29Z | datacite |  |  | 10.5281/zenodo.25112268 | 2 | 2 | records/20261225T153029Z-datacite-10-5281-zenodo-25112268.json |
| 2026-12-25T15:30:42Z | oeis |  |  | causal attention softmax | 0 | 0 | records/20261225T153042Z-oeis-causal-attention-softmax.json |
| 2026-12-25T15:30:43Z | zbmath |  |  | softmax attention capacity sphere keys |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T15:31:15Z | openalex |  |  | causal mask softmax attention separate queries keys capacity sphere | 344 | 10 | records/20261225T153115Z-openalex-causal-mask-softmax-attention-separate-q.json |
| 2026-12-25T15:31:16Z | hexagon |  |  | softmax attention capacity spherical keys causal | 0 | 0 | records/20261225T153116Z-hexagon-softmax-attention-capacity-spherical-key.json |
| 2026-12-25T15:31:15Z | zbmath |  |  | one-sided kissing number | 5 | 5 | records/20261225T153115Z-zbmath-one-sided-kissing-number.json |
| 2026-12-25T15:31:16Z | scholar |  |  | ordered point-cap incidence packing sphere "one-sided" caps each containing few earlier points skew Bollobas |  | 0 | records/20261225T153115Z-scholar-ordered-point-cap-incidence-packing-sphe.json |
| 2026-12-25T15:31:17Z | openalex |  |  | reliable retrieval softmax attention number of keys upper bound sphere dimension | 434 | 10 | records/20261225T153117Z-openalex-reliable-retrieval-softmax-attention-num.json |
| 2026-12-25T15:31:17Z | zbmath |  |  | greedy energy sequences sphere | 3 | 3 | records/20261225T153117Z-zbmath-greedy-energy-sequences-sphere.json |
| 2026-12-25T15:31:18Z | core |  |  | sequential points sphere partial potential Gaussian kernel bounded maximal number greedy energy ordering | 31850199 | 10 | records/20261225T153117Z-core-sequential-points-sphere-partial-potenti.json |
| 2026-12-25T15:31:15Z | arxiv |  |  | all:attention AND all:causal AND all:"unit sphere" AND all:softmax AND all:keys | 0 | 0 | records/20261225T153115Z-arxiv-all-attention-and-all-causal-and-all-uni.json |
| 2026-12-25T15:31:24Z | scholar |  |  | softmax attention causal mask separate queries keys retrieval capacity unit sphere bound |  | 10 | records/20261225T153124Z-scholar-softmax-attention-causal-mask-separate-q.json |
| 2026-12-25T15:31:17Z | hexagon |  |  | greedy energy sequences sphere partial potential Gaussian kernel | 0 | 0 | records/20261225T153117Z-hexagon-greedy-energy-sequences-sphere-partial-p.json |
| 2026-12-25T15:31:16Z | datacite |  |  | softmax AND attention AND (causal OR mask) AND (queries OR keys) AND bounds | 18 | 10 | records/20261225T153116Z-datacite-softmax-and-attention-and-causal-or-mask.json |
| 2026-12-25T15:31:24Z | arxiv |  |  | all:"one-sided kissing number" | 6 | 6 | records/20261225T153124Z-arxiv-all-one-sided-kissing-number.json |
| 2026-12-25T15:31:36Z | datacite |  |  | "Sharp Support and Memory Bounds" OR "Memory Cost of Reliable Multi-Query Recall" OR "separate queries" | 37 | 10 | records/20261225T153136Z-datacite-sharp-support-and-memory-bounds-or-memor.json |
| 2026-12-25T15:31:43Z | arxiv |  |  | all:"Gaussian self-attention" AND all:causal | 1 | 1 | records/20261225T153143Z-arxiv-all-gaussian-self-attention-and-all-caus.json |
| 2026-12-25T15:35:28Z | openalex |  |  | "separate queries and keys" attention sphere convex sets | 1 | 1 | records/20261225T153528Z-openalex-separate-queries-and-keys-attention-sphe.json |
| 2026-12-25T15:35:29Z | se/math |  |  | ordered points on sphere caps few earlier points packing | 0 | 0 | records/20261225T153529Z-se/math-ordered-points-on-sphere-caps-few-earlie.json |
| 2026-12-25T15:35:30Z | openalex |  |  | query key asymmetry causal attention retrieval capacity theorem | 609 | 10 | records/20261225T153530Z-openalex-query-key-asymmetry-causal-attention-ret.json |
| 2026-12-25T15:35:29Z | datacite |  |  | attention AND "separate queries and keys" | 1 | 1 | records/20261225T153529Z-datacite-attention-and-separate-queries-and-keys.json |
| 2026-12-25T15:35:49Z | datacite |  |  | (softmax OR attention) AND (sphere OR spherical) AND (retrieval OR lookup) AND (causal OR ordered) | 50 | 10 | records/20261225T153549Z-datacite-softmax-or-attention-and-sphere-or-spher.json |
| 2026-12-25T15:36:55Z | openalex |  |  | attention head "distinct queries" keys causal mask number of retrievable tokens temperature sphere | 2 | 2 | records/20261225T153655Z-openalex-attention-head-distinct-queries-keys-cau.json |
| 2026-12-25T15:36:57Z | openalex |  |  | half-space covering ordered points sphere sweep Gaussian interference sequential retrieval | 27 | 10 | records/20261225T153657Z-openalex-half-space-covering-ordered-points-spher.json |
| 2026-12-25T15:40:38Z | scholar |  |  | one-sided kissing number spherical caps ordered points at most k earlier points packing sphere |  | 10 | records/20261225T154038Z-scholar-one-sided-kissing-number-spherical-caps.json |
| 2026-12-25T15:40:38Z | openalex |  |  | streaming attention space complexity bounded key-query similarity | 30854 | 10 | records/20261225T154038Z-openalex-streaming-attention-space-complexity-bou.json |
| 2026-12-25T15:40:38Z | zbmath |  |  | skew Bollobas theorem | 12 | 10 | records/20261225T154038Z-zbmath-skew-bollobas-theorem.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | datacite | doi:10.5281/zenodo.25131000 | Sharp Support and Memory Bounds for Weighted Softmax Attention | relative | Read: main text of the December 12 version, plus keyword scan of the first version (25112268). Theorem 1 with Proposition 4 and (7): 'Use z_i in place of x_i in (6) to conclude S <= C'. The proof pairs i with j and applies the arithmetic-geometric mean inequality 'on the two orders of each pair', so it needs the full unmasked row normalizer. No causal normalizer or q_i = k_i comparison is stated. |
| C2 | openalex | doi:10.5281/zenodo.25261502 | The Memory Cost of Reliable Multi-Query Recall | relative | Only citing work in the reference walk. 'A database D consists of n = floor(e^{ad}) independent records'; it counts message bits for noisy recall sessions. 'Outputs must be causal' refers to the decoder's answers, not to a causal softmax normalizer. |
| C3 | openalex | arXiv:2610.36138 | Symmetry Breaking Is the Price of Finite Capacity | relative | 'the log-loss price of symmetry is exactly (U_k - I_k)/(2 sigma^2)': rank-limited bilinear heads under squared error. Group symmetry of the problem, not tied against separate queries under a mask. |
| C4 | arxiv | arXiv:2611.40895 | Gaussian Self-Attention at Long Contexts: Sharp Rates, Score Rank, and Causal Masks | relative | 'We study one attention head on a shared context of n i.i.d. Gaussian tokens in fixed dimension, under full and causal masks.' Average pooled risk for random tokens; no maximum number of designed keys with every t_i >= tau. |
| C5 | scholar | arXiv:2411.04990 | Clustering in Causal Attention Masking | relative | 'we also fix Q = K = I_d': token dynamics under the causal normalizer Z_k = sum_{j<=k}. It conjectures a count of meta-stable clusters of order beta^{(d_1-1)/2}; it has no lookup reliability count and no gain from separate queries. |
| C6 | openalex | doi:10.5281/zenodo.18706368 | Separate, Project, and Amplify: Attention's Geometry of Retrieval | relative | Capacity of decoder-only heads by spherical codes, but 'single-layer, single-head decoder-only Transformers without causal masking', and capacity grows through unbounded amplification rather than at fixed beta on the unit sphere. |
| C7 | openalex | arXiv:2612.03155 | Linear Attention Has Superlinear Capacity | relative | 'q = k_i for some i. This corresponds to retrieval with exact cues'; 'The remainder of the paper is almost entirely concerned with' Hebbian linear attention. No causal softmax normalizer. |
| C8 | openalex | arXiv:2607.17419 | Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones | relative | 'We formulate attention recall as a spherical-packing problem': linear attention capacity through the Welch interference floor, not a count for causal softmax with tied or separate queries. |
| C9 | websearch | arXiv:2606.04032 | Do Transformers Need Three Projections? Systematic Study of QKV Variants | relative | 'Causal language modeling already enforces asymmetry via the causal mask'. Experimental comparison of Q=K with separate projections; no capacity theorem. |
| C10 | refwalk | arXiv:2410.23126 | Provably Optimal Memory Capacity for Modern Hopfield Models | relative | 'We show that the optimal capacity of KHMs' is attained by spherical codes. Unmasked Hopfield retrieval under a well-separation condition. |
| C11 | scholar | arXiv:2509.22840 | A Capacity-Based Rationale for Multi-Head Attention | relative | Asks how many token-token relations one layer can recover for given parameters; keyword scan finds no causal normalizer and no tied against separate query count on the sphere. |
| C12 | arxiv | arXiv:math/0511071 | The one-sided kissing number in four dimensions | relative | Restatement A lead. One-sided kissing concerns points in one closed hemisphere touching a unit ball: a hard-packing local count, with no order on the points and no soft depth 1/tau. |
| C13 | core | Polarization and Greedy Energy on the Sphere (2023) | Polarization and Greedy Energy on the Sphere | relative | Restatement B lead, abstract read: 'at each step the point that minimizes the Riesz s-energy is added to the existing set of points'; the claim maximises the number of points under an upper bound on every partial potential. |
| C14 | refwalk | arXiv:2610.35020 | Attention under Bounded Key-Query Similarity: Space Complexity and Transformer Anisotropy | relative | Abstract read, full text keyword-scanned: 'we study the space complexity of attention approximation under the assumption that key/query cosine similarities belong to a small interval around zero'. Memory in bits, not a count of reliable lookups. |
| C15 | refwalk | arXiv:2606.07205 | Towards Tight Bounds for Streaming Attention | relative | Abstract read, full text keyword-scanned: 'The problem of implementing a transformer in limited space, known as KV cache compression'. Space bounds for approximation, not a tied against separate query count. |
| C16 | zbmath | arXiv:2305.14191 | Non-uniform skew versions of Bollobas' Theorem | relative | Restatement A lead, judged from the title only. Skew (ordered) set-pair theorems bound exact intersection patterns; no exponential weights, no limit in tau or beta. No specialization to the claim was found. |

## Unavailable

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->
- Print monographs on sphere packing and potential theory, and unindexed seminar or lecture notes: not searched.
- arXiv:2605.05602, 2607.01520, 2609.06327, 2611.38381, 2608.28150, the ISIT top-k paper and the 2021 sensitivity sampling paper: only the opening of each abstract in refwalk.json was read. They concern coresets, compression, rank or truncation.
- The logged arXiv papers were keyword-scanned for causal masks and tied queries, not read line by line; the same holds for the appendices of the source preprint.
- Semantic Scholar: tried twice, both runs timed out (60 s and 50 s) with no result. DBLP and Europe PMC were not searched.
- Stack Exchange comment text: unsearched by keyword (site search and the API index posts only; is:comment is a post search)

## Works read later

| source | title | relation to the claims |
|---|---|---|
| arXiv:2611.38381 | Append-Observational Geometry and Nonlinear Widths of Softmax Attention States | Corollary 11 assumes that every key has a query that selects it, and bounds a nonlinear width from below. It has no count of causal lookups on the sphere. |
| arXiv:2612.10650 | Finite-Horizon Observability and Streaming Complexity of Softmax Attention | Unit keys and queries of small coherence in growing dimension, and the number of bits of a streaming algorithm. No causal mask on lookups and no comparison of separate and shared queries. |
| arXiv:2607.01520 | The risk of KV cache compression | Uses lookups with q_i = k_i and no mask in growing dimension as a hard instance for compression. No growth in beta for fixed d. |
| arXiv:2512.07647 | A Mathematical Theory of Top-k Sparse Attention via Total Variation Distance | Truncation error of the softmax for one query. No count of lookups. |
| Braverman et al., PMLR 157 (2021) | Efficient Coreset Constructions via Sensitivity Sampling | Coresets for clustering and general query spaces. It does not treat softmax attention. |

## Our earlier results that overlap

| result | what it gives |
|---|---|
| A causal mask raises the lookup capacity of a normalized attention head by a factor log n | Bounds the sum of the weights t_i, not the smallest one. Its bound for a head without a mask gives R_sh(d,beta) <= 2 C_d(beta) in a few lines. |
| The log n law for causal attention lookup holds at low temperature exactly when the scores are balanced | Identifies the least energy on the sphere as 1/C_d(beta), which gives R_sh(d,beta) <= 2 C_d(beta) in the same way. |
| Sharp logarithmic law for own-key weight in causally masked attention with unit-norm queries and keys | Its Theorem 3(a) gives, for large beta, the lower bounds of order beta^{d/2} for R_sep(d,beta) and of order beta^{1/2} for R_sep/R_sh, and with them the lower bound of order w^{-d/2} for L_d(w). It gives neither the matching upper bounds nor the sharpness of the factor 2. |
