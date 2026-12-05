# Absolute late GPF mass and a feasibility obstruction for growing wheels

This derivation restores the interval primes (cofactor one) temporarily. It calculates the total on each divisor class before this one boundary component is removed. It strengthens the fixed-conductor sign correction in the tower analysis.

For a fixed cutoff 9/8≤β<8/7, put L=N², U=N²+2N, T=N^β. Write F_e for the sum of log q on jq in (L,U], q>T prime, e|j, now **allowing j=1**. Then F₁=T₀+Δ, where Δ=θ(U)−θ(L), and F_e=X_e for e>1. For 1≤e≤N^(1/500) one has, uniformly in e,

    F_e = (2N/e)(2 log N − log e − S(T)) + O_ε(N^(κβ+ε)),
    S(T) = Σ_{p≤T} log p/(p−1),     κβ = (4+7β)/12.

**Derivation.** Take the factorial ratio over L/e < m ≤ U/e. Its log is (2N/e)(2 log N−log e)+O(log N), uniformly, by summing log m at the physical endpoints, including floors. Each large prime q>T occurs exactly once per divisible m since T>√U for all large N. Its total contribution is F_e: writing jq=e m entails j divisible by e, and q is coprime to e. For each p≤T subtract its powers using Legendre's exact factorial valuation. The first-power main term is (2N/e)Σ log p/p. Its difference at the two endpoints from the actual contribution is bounded by O_ε(N^(κβ+ε)). Indeed the sawtooth sum at Z=L/e or U/e has dyadic bound Z^(1/6+ε)D^(7/12) on Z^(6/13)≤D≤Z^(2/3). Sum full dyadic intervals downwards from T and bound the small remainder trivially by O(Z^(6/13)log Z). Converting von Mangoldt weights to prime weights costs O(√T log²T). The conditions hold since Z≥N^(2−1/500), T≤N^(8/7). This analytic input applies to the two uncentered endpoint sums; it is separate from the zero-PNT block track. [Liu, Wu and Yang, Proposition 4.1, equation (4.3)](https://arxiv.org/pdf/2105.10844)

For p≤N^(2/3) the discrepancy from replacing every floor difference of a power p^j, j≥2 and p^j≤U/e, by 2N/(ep^j) is O(N^(2/3)log²N) altogether. For larger p only squares can contribute (up to an O(1) endpoint band of cube roots, or use p>U^(1/3) as the split). Write m=k p². There are O(N^(2/3)) possible k, and the p-window has length (√U−√L)/√(e k)<1. Their entire actual log mass is O(N^(2/3)log N), and their expected square mass is O(N^(1/3)log N). To bound the error from extending expected higher-power terms past U/e, write Z=U/e, separate p≤√Z and p>√Z. For p≤√Z the sum of all p^(−j) with p^j>Z is ≤2/Z per prime. For p>√Z all higher reciprocal powers sum to ≤2/p². Both weighted sums together are O(log Z/√Z). Multiplying by 2N/e gives O(log N/√e). Combining all powers gives the stated S(T). The classical elementary estimate S(T)=log T+O(1) yields

    T₀ + Δ = (4−2β)N log N + O(N).

For the first-power cutoff this uses β fixed strictly below 8/7. The computational check verifies exact factorial valuation against independent physical GPF incidence at all sixteen divisors of 210 on three named shells. The analytic remainder is proved above, not inferred from these checks.

## What a radial profile can decide

Write ρ_g=φ(W/g)/W and let H_g be the **aggregated** logarithmic mass of the proper cofactors in gcd class g. For every squarefree W≤N^(1/500), Möbius inversion of F_{ge} over e|(W/g) gives

    H_g + 1_{g=1} Δ = 2Nρ_g [ 2 log N − S(T) − log g
                         + Σ_{p|W/g} log p/(p−1) ]
                         + O_ε(τ(W)N^(κβ+ε)).

There are no nonradial terms left after summation over a whole gcd class. The only exact deletion from the restored profile is the mass of the j=1 marks in its clear class. For a fixed W this also recovers the fixed radial relations to o(N). At β=9/8, and generally if κβ+1/500<1, the error is o(N/W) after choosing ε sufficiently small, since τ(W)=N^o(1). The brackets are bounded below by (2−β−1/500)log N+O(1) and ρ_g≥1/W. Consequently the full radial profile has strictly positive entries, with its smallest main term of order at least N log N/W, even on the growing schedule. Setting Δ=0 gives an admissible positive **mass model** for the restored radial estimates. For the actual proper clear cell, the known Δ=O(N) also fits inside its leading scale: if k=ω(W), then ρ₁≥1/(k+1) and W≥(k+1)!, so ρ₁ log N tends to infinity even on this schedule. This model does not construct a prime-free shell. It proves that nonnegativity and these radial estimates do not by themselves contradict one. Constraints on the actual physical separation of j=1 from proper clear cofactors can still do so.
