# Proof

Notation is that of `target.md`. Write e for a fixed unit vector, z(y) = <y,e> for the *latitude* of y, and

    K(x,y) = e^{beta(<x,y> - 1)},   so   integral K(x,y) dsigma(y) = 1/C_d(beta) for every x in S^{d-1}.

|.| is Euclidean norm or Lebesgue volume, kappa_m is the volume of the unit ball of R^m, and B is the closed unit ball of R^d. For unit vectors x, y we use repeatedly

    <x, x - y> = |x - y|^2 / 2 = 1 - <x,y>.                                                    (0.1)

Always 1/t_i = sum_{j<=i} e^{beta <q_i, k_j - k_i>}, in which the term j = i equals 1.

**What is standard.** The minimum-energy inequality (Step 2) is well known, and the upper bound in (1) is a short corollary of it. The other external facts used are John's theorem for symmetric convex bodies and the Rogers–Shephard inequality |L - L| <= binom(2n,n) |L| for convex bodies L in R^n.

## Step 1. The limits exist and equal suprema (part (0))

*Finiteness.* Cover S^{d-1} by M sets of diameter <= 1/beta. If one set contains r of the keys of a tau-reliable head and i is the last index among them, then each of these r keys has <q_i, k_j - k_i> >= -1/beta, so 1/tau >= 1/t_i >= r/e. Hence n <= M e/tau. So N_sep(tau) and N_sh(tau) are finite, and tau N(tau) <= M e for both. A one-key head has t_1 = 1, so N >= 1.

*Replication.* Let N be N_sep or N_sh. Repeat each query–key pair of a tau-reliable head r times consecutively. The copies of index i have 1/t at most r/t_i <= r/tau, and a shared head stays shared. So N(tau/r) >= r N(tau). For 0 < tau' <= tau put r = floor(tau/tau'). Then tau' <= tau/r, and N is non-increasing in tau, so

    tau' N(tau') >= tau' N(tau/r) >= tau' r N(tau) -> tau N(tau)   as tau' -> 0.

Hence liminf_{tau'->0} tau' N(tau') >= sup_{0<tau<1} tau N(tau), and so the limit exists and equals S := sup_{0<tau<1} tau N(tau).

*S is the supremum of n min_i t_i.* If tau N(tau) is given, an optimal head has n min t_i >= tau N(tau). Conversely take a head with s = min t_i. If s < 1, then s N(s) >= n s. If s = 1, then n = 1, because every extra term in the denominator is positive; and S >= sup_{tau<1} tau N(tau) >= sup_{tau<1} tau = 1. So S = sup n min_i t_i. This proves (0). ∎

Consequently **any single head gives the lower bound R >= n min_i t_i**.

## Step 2. Upper bound R_sh <= 2 C_d(beta)

The kernel K is positive definite on the sphere, since e^{beta<x,y>} = sum_m beta^m <x^{⊗m}, y^{⊗m}>/m!. For a probability measure mu on S^{d-1}, the integral of K against mu ⊗ sigma and against sigma ⊗ sigma is 1/C, where C = C_d(beta). Therefore

    0 <= ∬ K d(mu - sigma) d(mu - sigma) = ∬ K dmu dmu - 1/C.

Taking mu uniform on the keys k_1,...,k_n of a shared head gives sum_{i,j} K(k_i,k_j) >= n^2/C. By symmetry of K and K(k_i,k_i) = 1,

    sum_i 1/t_i = sum_i sum_{j<=i} K(k_i,k_j) = (1/2)(sum_{i,j} K(k_i,k_j) + n) >= (n^2/C + n)/2.

If the head is tau-reliable the left side is at most n/tau. Hence n <= C(2/tau - 1), and R_sh <= 2C. ∎

## Step 3. From densities to heads

**Lemma 1.** Let Omega ⊂ S^{d-1} be Borel, f >= 0 a bounded Borel function on Omega, mu = f sigma|_Omega with mu(Omega) > 0, and Q : Omega -> S^{d-1} any map. Put

    D(x) = integral over {y in Omega : z(y) <= z(x)} of e^{beta <Q(x), y - x>} dmu(y),    D* = sup_{x in Omega} D(x).

Then R_sep(d,beta) >= mu(Omega)/D*. If Q(x) = x for all x, then R_sh(d,beta) >= mu(Omega)/D*.

*Proof.* Let delta > 0. Partition Omega into finitely many nonempty Borel cells A_1,...,A_M of diameter <= delta and choose x_l in A_l. For N >= 1 put N_l = floor(N mu(A_l)) keys at the point x_l, each with query Q(x_l). List the points in non-decreasing order of latitude, the copies of one point consecutively. For any key at x_l, every key at or before it lies at some x_m with z(x_m) <= z(x_l). If y in A_m, then z(y) <= z(x_m) + delta, and <Q(x_l), x_m> <= <Q(x_l), y> + delta. Hence

    1/t_i <= sum_{m : z(x_m) <= z(x_l)} N_m e^{beta <Q(x_l), x_m - x_l>}
          <= N e^{beta delta} * integral over {y in Omega : z(y) <= z(x_l) + delta} of e^{beta <Q(x_l), y - x_l>} dmu(y)
          <= N e^{beta delta} (D* + e^{2 beta} (sup f) s(delta)),

where s(delta) = sup_a sigma{a < z <= a + delta}. The distribution function of z under sigma is continuous on a compact interval, so s(delta) -> 0. The number of keys is at least N mu(Omega) - M. By Step 1,

    R >= (N mu(Omega) - M) / ( N e^{beta delta} (D* + e^{2 beta} (sup f) s(delta)) ).

Let N -> infinity and then delta -> 0. If D* were 0 this would make R infinite, contrary to Step 1; so D* > 0 and the claim follows. If Q(x) = x the heads are shared. ∎

## Step 4. Strict inequality R_sh > C_d(beta)

Write H(x) = integral over {z(y) <= z(x)} of K(x,y) dsigma(y). With f = 1 we have H(x) < 1/C for every x != e, but H(e) = 1/C, so the density must be perturbed.

Let I_- and I_+ be the integrals of K(e,y) dsigma(y) over {z < 0} and {z > 0}. Then I_- + I_+ = 1/C, and 0 < I_- < I_+ because K(e,y) = e^{beta(z(y)-1)} increases in z(y). Put lambda = (1 + I_-/I_+)/2, so that I_-/I_+ < lambda < 1. For 0 < eps < 1 let

    f_eps = 1 + eps on {z < 0},    f_eps = 1 - eps lambda on {z >= 0}.

Then f_eps > 0 and mu_eps(S^{d-1}) = 1 + eps(1 - lambda)/2 > 1. With Q(x) = x and Omega = S^{d-1} the function in Lemma 1 is D(x) = H(x) + eps G(x), where

    G(x) = integral over {z(y) <= z(x)} of K(x,y) (1_{z(y)<0} - lambda 1_{z(y)>=0}) dsigma(y).

H and G are continuous on S^{d-1}. Indeed, if x' -> x, the integrands converge at every y with z(y) != z(x), hence sigma-almost everywhere, and they are bounded by 1. Also G(e) = I_- - lambda I_+ < 0. So there is an open neighbourhood U of e on which G < 0, and there D(x) <= H(x) <= 1/C. On the compact set S^{d-1} \ U the continuous function H is everywhere less than 1/C (the omitted cap {z > z(x)} is open and nonempty). So its maximum there is 1/C - g for some g > 0. Since |G| <= 1, D(x) <= 1/C there as soon as eps <= g. For such eps, D* <= 1/C, and Lemma 1 gives

    R_sh >= C (1 + eps(1 - lambda)/2) > C.  ∎

## Step 5. Growth of C_d(beta)

For fixed d there are constants 0 < c <= c' with c beta^{(d-1)/2} <= C_d(beta) <= c' beta^{(d-1)/2} for beta >= 1. Indeed, with b_d = 1 / ∫_0^π sin^{d-2},

    1/C_d(beta) = b_d ∫_0^π e^{-beta(1 - cos θ)} sin^{d-2}θ dθ.

Since 1 - cos θ >= 2θ²/π² and sin θ <= θ, this is at most b_d ∫_0^∞ e^{-2 beta θ²/π²} θ^{d-2} dθ = const · beta^{-(d-1)/2}. Since 1 - cos θ <= θ²/2, and sin θ >= 2θ/π on [0, π/2], restricting to θ <= beta^{-1/2} <= 1 gives at least b_d e^{-1/2} (2/π)^{d-2} beta^{-(d-1)/2}/(d-1). ∎

## Step 6. Sharpness of the factor 2

Fix d and 0 < eta < 1. Use Lemma 1 with Omega = {z <= 1 - eta}, f = 1 and Q(x) = x. Then D(x) <= H(x).

Let x in Omega, z = z(x). For almost every y write y = cos θ · x + sin θ · v with 0 < θ < π and v a unit vector orthogonal to x. The map y -> y' = cos θ · x - sin θ · v preserves sigma and K(x,.). If z(x) = -1 then H(x) = 0, so let |z| < 1. Call y *visible* if z(y) <= z(x), that is, if sin θ <v,e> <= (1 - cos θ) z, or equivalently

    <v,e> <= z tan(θ/2).

Averaging over the pair y, y',

    H(x) = (1/2) ∫ K(x,y) (1[y visible] + 1[y' visible]) dsigma(y) <= 1/(2C) + (1/2) ∫ K(x,y) 1[y and y' both visible] dsigma(y).

Both are visible iff |<v,e>| <= z tan(θ/2).

- If z <= 0, this happens only on a null set. (For z < 0 it is impossible. For z = 0 it forces <v,e> = 0, that is, z(y) = 0.) So H(x) <= 1/(2C).
- If 0 < z <= 1 - eta, write <v,e> = (1 - z²)^{1/2} <v,u> with u the unit vector orthogonal to x in the direction of e - zx. Then |<v,u>| <= A_eta tan(θ/2), where A_eta = (1-eta)/(1-(1-eta)²)^{1/2}.

Let P(s) be the probability that |<v,u>| <= s for v uniform on the unit sphere of x^⊥ (two points when d = 2). It does not depend on x, and P(s) -> 0 as s -> 0; for d = 2, P(s) = 0 when s < 1. Fix 0 < θ_0 < π. Uniformly in x in Omega,

    C H(x) <= 1/2 + (1/2) P(A_eta tan(θ_0/2)) + (1/2) C e^{-beta(1 - cos θ_0)}.

By Step 5 the last term tends to 0 as beta -> infinity. Then let θ_0 -> 0. This gives limsup_{beta->infinity} C_d(beta) D* <= 1/2, and Lemma 1 gives

    liminf_{beta->infinity} R_sh(d,beta)/C_d(beta) >= 2 sigma{z <= 1 - eta}.

As eta -> 0 the right side tends to 2. With Step 2, R_sh/C -> 2. This completes part (1). ∎

## Step 7. Lower bound R_sep >= const · beta^{d/2}

Use Lemma 1 with Omega = {-1/2 <= z <= 0}, f = 1, and the tilted query

    Q(x) = (x + u(x))/√2,    u(x) = (e - z x)/(1 - z²)^{1/2},   z = z(x).

Here u(x) is a unit vector orthogonal to x, so |Q(x)| = 1. Let y in Omega with h := z(x) - z(y) >= 0. By (0.1), <x, y - x> = -|x-y|²/2, and

    <u(x), y - x> = ( -h + z |x-y|²/2 )/(1 - z²)^{1/2} <= -h,

because z <= 0 and h >= 0. So <Q(x), y - x> <= -(1/√2)(|x-y|²/2 + h).

Write y = z' e + (1 - z'²)^{1/2} φ, with φ in the unit sphere S^{d-2} of e^⊥. Then dsigma = b'_d (1 - z'²)^{(d-3)/2} dz' dν(φ), with ν the uniform probability measure on S^{d-2} (two points when d = 2). On Omega the factor (1 - z'²)^{(d-3)/2} is at most (3/4)^{-1/2} < 2. If x has coordinates (z, φ_0), then |rφ_0 - r'φ|² = (r - r')² + r r' |φ_0 - φ|² gives |x-y|² >= (3/4)|φ_0 - φ|². So

    D(x) <= 2 b'_d ∫_0^∞ e^{-beta h/√2} dh · ∫ e^{-(3 beta/(8√2)) |φ_0 - φ|²} dν(φ).

The first integral is √2/beta. The second is at most 1 if d = 2. If d >= 3, let θ be the angle between φ_0 and φ. Then |φ_0 - φ| >= 2θ/π, and dν has density at most const · θ^{d-3} in θ, so the second integral is at most const_d · beta^{-(d-2)/2}. In all cases D* <= const_d · beta^{-d/2}, and Lemma 1 gives

    R_sep(d,beta) >= c_d beta^{d/2}    for all beta > 0, with c_d > 0 depending only on d.  ∎

## Step 8. Chains on the sphere: the upper bound in (4)

Let 0 < w <= 1/4 and let x_1,...,x_m be a w-chain with vectors p_1,...,p_m. Put P_i = {x_1,...,x_i}. For i >= 1 define

    Free_i = { ζ in S^{d-1} : there is p in B with <p, ζ - y> >= w/2 for all y in P_i }.

Free_i is closed (B is compact) and Free_i ⊂ Free_{i-1}. For 2 <= i <= m define

    R_i = Free_{i-1} \ Free_i,    V_i = { p in B : <p, x_i - x_j> >= w/4 for all j < i }.

**Two budgets.** The sets R_2,...,R_m are disjoint, so their surface areas satisfy

    sum_i area(R_i) <= area(S^{d-1}) = d kappa_d.                                              (8.1)

Fix p in B. If p lies in V_{i_1},...,V_{i_r} with i_1 < ... < i_r, then <p, x_{i_{s+1}}> >= <p, x_{i_s}> + w/4 for each s. All these numbers are in [-1,1], so r <= 1 + 8/w <= 9/w. Integrating over B,

    sum_i |V_i| <= 9 kappa_d / w.                                                              (8.2)

**Claim.** For every i with 2 <= i <= m, area(R_i) · |V_i| >= a_d w^{d-1}, with a_d as in `target.md`.

Given the claim, Cauchy–Schwarz with (8.1) and (8.2) yields

    m - 1 <= sum_{i=2}^m ( area(R_i) |V_i| / (a_d w^{d-1}) )^{1/2}
          <= ( d kappa_d · 9 kappa_d / (a_d w^d) )^{1/2} = K_d w^{-d/2}.

**Proof of the claim.** Fix i and write x = x_i, q = p_i, P = P_{i-1} (nonempty), n = d - 1, and

    g(p) = min_{y in P} <p, x - y>,    W = { p in B : g(p) >= w/2 }.

The function g is concave, positively homogeneous and superadditive. Moreover g(q) >= w, and g(x) >= 0 by (0.1). W is compact and convex, and q is in W.

*(a) W contains a ball of radius √w/4.* Let p_0 = (3/4) q + x/8. For y in P put s = |x - y|. For a unit vector v, by (0.1),

    <p_0 + (√w/4) v, x - y> >= 3w/4 + s²/16 - √w s/4 = 3w/4 + (s/4 - √w/2)² - w/4 >= w/2.

Also |p_0| + √w/4 <= 7/8 + 1/8 = 1, as w <= 1/4. So B(p_0, √w/4) ⊂ W.

*(b) Capture.* **If ζ in S^{d-1} satisfies |<p, ζ - x>| < w/8 for all p in W, then ζ is in R_i.**
First, q is in W, so <q, ζ - y> = <q, x - y> + <q, ζ - x> >= w - w/8 >= w/2 for y in P. So ζ is in Free_{i-1}. Suppose ζ were in Free_i. Then there is p' in B with <p', ζ - y> >= w/2 for y in P, and M := <p', ζ - x> >= w/2. Put λ = w/(4M) <= 1/2 and p'' = (1 - λ) q + λ p' in B. For y in P,

    <p'', x - y> = (1 - λ)<q, x - y> + λ(<p', ζ - y> - M) >= (1 - λ) w + λ w/2 - w/4 = 3w/4 - λ w/2 >= w/2.

So p'' is in W. But <p'', ζ - x> = (1 - λ)<q, ζ - x> + λ M > -w/8 + w/4 = w/8, a contradiction.

*(c) Lower bound for area(R_i).* Let π be the orthogonal projection onto x^⊥ ≅ R^n. Let

    L = conv({0} ∪ πW) = ∪_{0<=t<=1} t πW,    K_0 = L - L,

and let K_0° = {v in x^⊥ : <k,v> <= 1 for all k in K_0} be the polar body. K_0 is symmetric and contains L, because 0 is in L. By (a), πW contains a ball of radius √w/4 of x^⊥, so K_0 contains the ball of that radius about 0.

Let v be in the interior of (w/16) K_0°. Then |<πp, v>| < w/16 for all p in W, and |v| <= (w/16)/(√w/4) = √w/4 < 1. Put ζ(v) = v + (1 - |v|²)^{1/2} x in S^{d-1}. Since 0 <= 1 - (1 - |v|²)^{1/2} <= |v|² <= w/16, for every p in W

    |<p, ζ(v) - x>| <= |<πp, v>| + |v|² < w/16 + w/16 = w/8.

By (b), ζ(v) is in R_i. The projection π is 1-Lipschitz and maps the set of these ζ(v) onto the interior of (w/16)K_0°. So

    area(R_i) >= (w/16)^n |K_0°|.

*(d) Lower bound for |V_i|.* If p is in W, 1/2 <= t <= 3/4 and 0 <= s <= 1/4, then |tp + sx| <= 1 and g(tp + sx) >= t g(p) + s g(x) >= w/4. So tp + sx is in V_i. The projections of these points fill the set T = ∪_{1/2<=t<=3/4} t πW, and over each point of T the fibre of V_i in direction x contains a segment of length 1/4. For a direction θ in x^⊥ that meets πW, let r(θ) be the largest r >= 0 with rθ in πW. Then L meets the ray of direction θ in the segment [0, r(θ)]θ, and T contains [r(θ)/2, 3r(θ)/4]θ. In polar coordinates |T| >= ((3/4)^n - (1/2)^n)|L| >= 2^{-n-1}|L|, where the last inequality is (3/4)^n - (1/2)^n >= (1/4) n (1/2)^{n-1}. Hence

    |V_i| >= 2^{-n-3} |L| = 2^{-(d+2)} |L|.

*(e) Product.* By Rogers–Shephard, |L| >= binom(2n,n)^{-1} |K_0| >= 4^{-n} |K_0|. By John's theorem there is an ellipsoid E centred at 0 with E ⊂ K_0 ⊂ √n E. So K_0° ⊃ n^{-1/2} E°, and |K_0| |K_0°| >= n^{-n/2} |E| |E°| = n^{-n/2} kappa_n². Altogether

    area(R_i) |V_i| >= (w/16)^n 2^{-(d+2)} 4^{-n} n^{-n/2} kappa_n² = a_d w^{d-1}.  ∎

## Step 9. Upper bound for R_sep and the end of the proof

Let beta >= 4, w = 1/beta <= 1/4, and take a tau-reliable head of length n. For j < i call j a *neighbour* of i if <q_i, k_i - k_j> < w. Each neighbour contributes more than e^{-1} to 1/t_i, and the term j = i contributes 1. So i has at most e(1/tau - 1) neighbours j < i. Colour 1,...,n in this order, giving i the least colour not used by its neighbours j < i. This uses at most e(1/tau - 1) + 1 <= e/tau colours. So some colour class has at least n tau/e elements. Within a class, <q_i, k_i - k_j> >= w for all j < i, so its keys form a w-chain. Therefore n tau/e <= L_d(1/beta), and by Step 8

    tau N_sep(tau) <= e L_d(1/beta) <= e(1 + K_d beta^{d/2})    for all 0 < tau < 1, beta >= 4.   (9.1)

With Step 7 this proves (3).

*Lower bound in (4).* Letting tau -> 0 in (9.1), L_d(1/beta) >= R_sep(d,beta)/e >= (c_d/e) beta^{d/2} for beta >= 4. With beta = 1/w and Step 8 this proves (4).

*Part (2).* By part (1), C_d(beta) < R_sh <= 2C_d(beta). By Step 5, C_d(beta) has order beta^{(d-1)/2} for beta >= 1. By part (3), R_sep has order beta^{d/2}. So R_sep/R_sh lies between two positive multiples of beta^{1/2} for all large beta, and in particular tends to infinity. ∎

## The limit without a mask, part (U)

*Upper bound.* Let k_1,...,k_n satisfy u_i >= tau for every i. Then 1/u_i = sum_{j<=n} K(k_i,k_j) <= 1/tau. Step 2 gives sum_{i,j} K(k_i,k_j) >= n^2/C with C = C_d(beta). So n^2/C <= n/tau, that is, tau n <= C. Hence N_un(tau) is finite and tau N_un(tau) <= C.

*Lower bound.* Let delta > 0. Partition S^{d-1} into finitely many nonempty Borel cells A_1,...,A_M of diameter <= delta and choose x_l in A_l. For N >= 1 put floor(N sigma(A_l)) keys at x_l. For y in A_m, <x_l, x_m> <= <x_l, y> + delta, so for every key at x_l

    1/u_i <= sum_m N sigma(A_m) K(x_l,x_m) <= N e^{beta delta} * integral of K(x_l,y) dsigma(y) = N e^{beta delta} / C.

There are n >= N - M keys, so for N > M this head has n min_i u_i >= (1 - M/N) C e^{-beta delta}. Repeating each key of a head r times divides every u_i by r. So a head with s = min_i u_i > 0 gives N_un(tau) >= n floor(s/tau) for 0 < tau <= s, and liminf_{tau->0} tau N_un(tau) >= n s. Let N -> infinity and then delta -> 0 to get liminf_{tau->0} tau N_un(tau) >= C. With the upper bound this proves (U). ∎

*Order of R_sh.* By part (1), C_d(beta) < R_sh(d,beta) <= 2 C_d(beta), and by Step 5 C_d(beta) has order beta^{(d-1)/2} for beta >= 1. So R_sh(d,beta) = Theta(beta^{(d-1)/2}). ∎
