# Under a causal mask, separate queries beat shared ones by a factor of exact order sqrt(beta)

## Summary

A causal softmax attention head looks up stored unit vectors (keys), each query seeing only keys stored so far. How many lookups can all succeed with a given small probability? If queries equal keys, we prove the mask at most doubles the unmasked limit, and 2 is sharp as the inverse temperature beta grows. With separate queries the count grows like beta^(d/2) in fixed dimension d, not beta^((d-1)/2), so the gain is of exact order sqrt(beta).

In the terms defined below: lookup i succeeds with probability t_i, its correct-key weight. A head is tau-reliable if each of its lookups succeeds with probability at least tau. For small tau the largest number of lookups is R/tau to leading order, where R is R_sep(d,beta) for separate queries and R_sh(d,beta) for shared ones. The limit without the mask, for shared queries, is C_d(beta). As beta -> infinity with d fixed, R_sep(d,beta) has exact order beta^{d/2} and R_sh(d,beta) has exact order beta^{(d-1)/2}. Queries and keys are unit vectors, there are no key biases, and the constants in the orders of growth depend on d.

## Definitions

Let d >= 2 and beta > 0. S^{d-1} is the unit sphere of R^d and sigma its rotation-invariant probability measure.

A *causal head* of length n is a pair of finite sequences q_1,...,q_n (queries) and k_1,...,k_n (keys) in S^{d-1}. Repeated vectors are allowed. Its correct-key weights are

    t_i = exp(beta <q_i,k_i>) / sum_{j=1}^{i} exp(beta <q_i,k_j>),   i = 1,...,n.

The head is *shared* if q_i = k_i for every i. For 0 < tau < 1 it is *tau-reliable* if t_i >= tau for **every** i = 1,...,n.

- N_sep(tau) = largest n for which a tau-reliable causal head of length n exists (d and beta fixed).
- N_sh(tau) = the same maximum over shared heads only.
- R_sep(d,beta) = limsup_{tau -> 0+} tau N_sep(tau), and R_sh(d,beta) = limsup_{tau -> 0+} tau N_sh(tau).
- Phi_d(beta) = integral of e^{beta <x,y>} dsigma(y) (independent of x in S^{d-1}), and C_d(beta) = e^beta / Phi_d(beta).
- N_un(tau) = the largest n for which some keys k_1,...,k_n in S^{d-1} satisfy, with q_i = k_i and *without* a mask,

      u_i = exp(beta <k_i,k_i>) / sum_{j=1}^{n} exp(beta <k_i,k_j>) >= tau    for every i = 1,...,n.

For 0 < w <= 1, a *w-chain* of length m in S^{d-1} is a sequence x_1,...,x_m in S^{d-1} for which there are vectors p_1,...,p_m in R^d with |p_i| <= 1 and

    <p_i, x_i - x_j> >= w    for all 1 <= j < i <= m.

Let L_d(w) be the largest length of a w-chain in S^{d-1}.

## Theorem

**(0) Limits exist.** For all d >= 2 and beta > 0, both limsups are finite limits, and

    R_sep(d,beta) = sup of n * min_i t_i over all causal heads (all n >= 1),
    R_sh(d,beta)  = the same supremum over all shared heads.

**(U) The limit without a mask.** For all d >= 2, beta > 0 and 0 < tau < 1, tau N_un(tau) <= C_d(beta), and

    tau N_un(tau) -> C_d(beta)   as tau -> 0+.

**(1) Shared queries and keys.** For all d >= 2 and beta > 0,

    C_d(beta) < R_sh(d,beta) <= 2 C_d(beta),

and for each fixed d >= 2, R_sh(d,beta) / C_d(beta) -> 2 as beta -> infinity.

**(2) Unbounded advantage of separate queries.** For each fixed d >= 2 there are constants 0 < c_d <= c'_d and beta_d, depending only on d, such that for all beta >= beta_d

    c_d beta^{1/2} <= R_sep(d,beta) / R_sh(d,beta) <= c'_d beta^{1/2}.

In particular the ratio tends to infinity.

**(3) Order of growth.** For each fixed d >= 2, R_sep(d,beta) = Theta(beta^{d/2}) as beta -> infinity. The upper bound holds for every tau: there is a constant K_d depending only on d with

    tau N_sep(tau) <= e (1 + K_d beta^{d/2})    for all beta >= 4 and all 0 < tau < 1.

Also R_sh(d,beta) = Theta(beta^{(d-1)/2}) as beta -> infinity, for each fixed d >= 2.

**(4) Chains on the sphere.** For each fixed d >= 2, L_d(w) = Theta(w^{-d/2}) as w -> 0+. More precisely, L_d(w) <= 1 + K_d w^{-d/2} for 0 < w <= 1/4, with the same K_d as in (3). One may take

    K_d = 3 kappa_d (d / a_d)^{1/2},
    a_d = 64^{-(d-1)} 2^{-(d+2)} kappa_{d-1}^2 (d-1)^{-(d-1)/2},

where kappa_m = pi^{m/2} / Gamma(m/2 + 1) is the volume of the unit ball of R^m.
