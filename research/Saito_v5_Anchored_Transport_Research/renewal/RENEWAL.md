# Frozen Goldbach reservoirs, shear coverage, and residual-midpoint density

## One-arm reservoir at a physical frame

Write H for the anchor midpoint, Mᵢ=H+i, Eᵢ=2Mᵢ and 0≤i<L. Pin the upper primes in the original half-open interval [H,2H). Intersect with all proper upper banks and with the condition that the moving lower lies in [⌊Mᵢ/4⌋,⌊3Mᵢ/4⌋] at every frame. With m=H+L−1 the resulting integer interval is

    lo = max(H,m+1,2m−⌊3m/4⌋),    hi = min(2H−3,2H−⌊H/4⌋).

The endpoints follow from the monotonicity of the two moving boundaries. Remove every upper except the primes g in this interval. The v4.5 fixed reservoir A retains g when its initial lower x₀=2H−g is prime or is composite with LPF at most 13. Its selection uses only the physical anchor and fixed upper data. Set B=H+L−2, y=⌊3⌊√B⌋/4⌋, and let Dᵢ comprise the addresses g of A where xᵢ=Eᵢ−g has no proper prime strike q≤y. On these horizons (y+1)³>B. Each composite in Dᵢ has exactly two prime factors with multiplicity.

Let l=Eᵢ−hi and u=Eᵢ−lo. The project’s prime-pronic correction has a direct interpretation at this cut. If P<Q are the first two primes exceeding y, the first allowed square is P², and the first allowed distinct product is PQ. At every higher address the exact disjoint semiprime strip is

    p>y prime,   p²≤u,   max(p,⌈l/p⌉)≤q≤⌊u/p⌋,   q prime.

Use the positive prime rail for q, including its p=q diagonal, exactly once per LPF p. For w∈{3,30,210} keep products pq with gcd(Eᵢ−pq,w)=1. Their count Qᵢ,w is an upper bound for the total composite obstructions in Dᵢ because every admitted upper prime exceeds 7. At w=3 this is the v4.5 comparator. At w=210 it retains all upper-unit phases for the four primes through 7. The fully placed debit Qᵢ,A counts just the products with Eᵢ−pq∈A. Their semiprime form already clears the head. Thus the actual witnesses in the bank equal |Dᵢ|−Qᵢ,A. The weaker max(0,|Dᵢ|−Qᵢ,w) uses only the indicated modular upper selection. This gives the exact lower-bound formula as a function of H,L,i with no tests of the target lower survivors. Recomputing the fully placed debit still requires target-specific cofactor incidences; it transfers counting to the cubic/semiprime side of the ledger.

| Initial E | L | Min v4.5 mod-3 floor | Min mod-30 floor | Min mod-210 floor | Min with fully placed debit |
|---:|---:|---:|---:|---:|---:|
|4,194,306|30|3,622|3,700|3,731|3,898|
|4,194,306|120|3,017|3,095|3,138|3,300|
|4,194,306|480|2,612|2,690|2,733|2,903|
|75,562,772|30|49,668|50,587|51,040|52,976|
|75,562,772|120|37,913|38,811|39,264|41,260|
|75,562,772|480|34,317|35,215|35,668|37,736|

The receipt gives every raw post-head count, every cap, disjoint square/semiprime diagnostics, and separate minima for the three E mod 6 phases. The odd-address bitsets are generated from exact upper and lower anchor intervals. At later frames the lower rail is built from proper small strikes and the ordered generator strips. Direct target-prime testing is confined to the separate empirical shear benchmark. The finite floor stays positive on all six sample ladders.

### An unconditional failure family already on step one

Take H→∞ through multiples of 15,015=3·5·7·11·13. Let L≥2 be fixed, or more generally let L≥2 and L=o(H). All upper arms in the common core exceed 13. For every g there, gcd(2H−g,15015)=1, so the initial composite part of the reservoir is **empty**. At i=1 its surviving set D₁ can use only upper primes g, prime old lowers 2H−g, and new lowers 2H+2−g with all factors ≤y excluded. The new lower is in [H/4+O(1),3H/4+o(H)] and y∼3√H/4. Sieve the three linear forms g, g−2H, g−2H−2 to z=√H/log⁶H. All three clear every odd prime up to z, including proper square onset since their absolute values exceed z² in this core for large H. The elementary multi-form upper bound below gives

    |D₁| ≪ H log log H / log³ H.

In contrast Q₁,3 ≫ H/log²H. Take primes p≤q in the same residue class mod 3 in (.78√H,.85√H]. Every pq lies in the actual lower interval and clears the correct y and square onset. Here E₁≡2 mod 3 and pq≡1 mod 3. There are ≫√H/log H primes in this fixed ratio by the fixed-bank prefix bound in DENSITY.md. Keeping unordered pairs within residue classes costs only a constant by Cauchy–Schwarz. The same products can be taken in a single unit class mod 30, where the square of a unit is unequal to 2 mod 3 and mod 5. For mod 210 also exclude residues 3 and 4 mod 7, whose squares equal 2. On this interval their combined prime count is at most (2/3+o(1)) times the interval length divided by log(√H). Indeed the elementary one-class Selberg upper on modulus 7 is (2/6+o(1)) times that quantity by sieving the class parameter to z=(√H)^(1/2)/log⁴H; the dimension-one generic denominator is (6/7+o(1))log z and its integer domain has length (interval width)/7. The total lower prime count from the factorial prefix is at least (1−e(0.78+0.85)/0.07−o(1)) times the same quantity, with e<0.000211. A positive proportion of permitted primes remains. Pair primes from the same good unit class mod 210. This gives Q₁,210 ≫ H/log²H as well.

It follows that **the three unplaced modular floors equal zero on the first step for every sufficiently large member of this family**, already for each of L=30,120,480. Enforce H≡−1 mod 17 and 2H≡1 mod 19 in addition if both H and H+1 are to be residual: H and 2H−3 are composite on the original progression; H+1 and 2H−1 are composite on the refined progression. CRT gives arbitrarily large such H. This obstruction needs no effective starting H. It applies to the chosen bank and unplaced debit. The fully placed debit can be strictly smaller. Uniform positive survival *in this fixed reservoir* on this family would already imply infinitely many twin primes 2H−g,2H+2−g, with the appropriate upper partner. A globally moving prime-pair family is not constrained to those twins. The independent geometric obstruction lo>hi also eventually occurs once L>(2/5+ε)H. Changing the horizon at fixed H can change the head and available semiprimes, so a single monotone finite crossover is not implied.

More generally every fixed finite bank of initial small owners can be eliminated simultaneously by taking H divisible by those odd primes. A proposed uniform owner-correlation input must lower-bound the actually available releases relative to *placed* reflected obstructions or give coverage by a different bank on these frames.

## Two-arm renewal on the forced phase

At E≡2 mod 6 an oriented prime pair with both arms >3 has lower x≡1 mod 6. Every such next-frame lower y at E+2 is 5 mod 6. Permissible transfers have y=x−2+6k and upper shift 4−6k. For each band take the union of its actual landed children on the new physical lower rail. Each child with m parents contributes once to the union and m to the incidence count. The receipt keeps the whole multiplicity distribution, the incidence and first-new counts for each k, and the deduplicated cardinalities.

| Initial E | Eligible next witnesses | Legacy k=0,1 | Symmetric radius 2 | Radius 5 | Radius 10 | First radius reaching 50%, count |
|---:|---:|---:|---:|---:|---:|---:|
|686|16|7|14|16|16|1, 11|
|4,194,308|18,766|971|3,241|7,479|11,372|8, 9,841|
|75,562,772|218,187|11,210|25,488|59,579|102,672|11, 110,206|

Here is a restriction on extrapolating any fixed radius. For a given admissible displacement d=−2+6k, an edge requires four simultaneous primes x,x+d,E−x,E+2−x−d. All four affine forms have distinct integer roots. Modulo p>3 their forbidden residues are 0,−d,E,E+2−d. When all four coincide, p divides both d and 2−d, which is impossible. Thus at least two residues are forbidden at every p>3. Four are forbidden unless p divides

    Δ = d·E·(E+2−d)·(E+d)·(E+2)·(2−d).

Only |d|<H+1 can land on the oriented lower arms (H=E/2). Hence Δ≠0 and |Δ|≪H⁶ uniformly in the useful shear bands. The elementary upper bound below gives

    edges for each k ≪ H (log log H)² / log⁴H.

On any rich successor with at least cH/log²H unit witnesses (fixed c>0), the fraction covered by |k|≤K is therefore O_c((2K+1)(log log H)²/log²H). To cover a fixed positive fraction on such successors requires K ≫ (log H/log log H)². This is a necessary rate. It gives no lower bound for coverage at a proposed growing bandwidth.

There are infinitely many rich residual successors in this very phase, without assuming a prime-pair lower theorem. For the fixed real character modulo 3, L(1,χ)=Σ_{n≥0}(1/(3n+1)−1/(3n+2)) is positive and finite; for s↓1, L(s,χ) tends to this value by bounded character partial sums. Taking Euler-product logs for real s>1 and using ζ(s)∼1/(s−1) by integral comparison gives Σ_{p≡2(3)}p^(−s)=(1/2)log(1/(s−1))+O(1). Partial summation then implies limsup π₂(X)log X/X ≥1/2: an eventual strictly smaller upper bound contradicts the last logarithmic coefficient, since ∫₂^∞ t^(−1−u)/log t dt=log(1/u)+O(1). Select arbitrarily large X with π₂(X)≥X/(3log X). Pairing distinct primes >3 in that rail gives ≫X²/log²X oriented pairs, all at midpoints M′≤X with 2M′≡4 mod 6. The nonresidual M′ are O(X/log X) in number by Chebyshev. The two-form sieve in DENSITY.md gives W(M′)≪X log log X/log²X uniformly for M′≤X. Their contribution is o(X²/log²X). Some residual M′ therefore has W_unit(M′)≫X/log²X≥c M′/log²M′, and such M′ grow arbitrarily large. This proves a genuine obstruction to a fixed-percent uniform fixed-band claim. It does not prevent one of the shears from supplying a single witness.

## Elementary sieve used in both obstructions

For k=3 or 4 ignore p≤3. For p>3 let ν(p) be the number of forbidden classes. The generic value is k. Compare the actual Selberg denominator to the generic denominator as in DENSITY.md by changing one prime at a time. The generic denominator is asymptotic to cₖ(log z)ᵏ, with cₖ>0. One elementary proof convolves the generic coefficients with the inverse of τₖ(n)/n: the resulting local polynomials are (1+gₖ(p)t)(1−t/p)ᵏ where gₖ(p)=k/(p−k) at generic primes and 0 at the ignored primes. Their nonconstant coefficient sums are Oₖ(1/p²) away from the finitely many ignored primes. The correction is absolutely summable. Elementary repeated harmonic summation gives Σ_{n≤z}τₖ(n)/n∼(log z)ᵏ/k!. This supplies a positive asymptotic constant by dominated convergence.

Each bad prime contributes a denominator loss factor (1−ν/p)/(1−k/p). In the three-form case ν≥2 for p>3 since the lower translates differ by two, and all bad primes divide 2H(2H+2). In the four-form case ν≥2 and the displayed Δ collects every exceptional prime. For |Δ|≪H^O(1), the product of losses is O((log log H)^(k−2)). For p≤(log H)² use log loss ≤ (k−2)/p+Oₖ(1/p²) and the elementary upper reciprocal-prime sum log log t+O(1). For larger p the bounded log of |Δ| makes the sum of 1/p over its large divisors o(1). The elementary reciprocal-prime upper follows, for example, from log ζ(1+1/log t) and Σ_{p≤t}log(p)/p≪log t by Chebyshev. The Selberg weights satisfy |λ_d|≤1. Counting congruence classes in the physical interval gives remainder at most (Σ_{d≤z}τₖ(d))² ≪ z²(log z)^(2k−2). Choosing z=√H/log⁶H absorbs it under H/logᵏH. At most O(z) endpoints are lost to the exception that a prime equals its own sieving divisor; the four forms have unit slope. The same argument in dimension 1 on a reduced fixed progression gives the prime-class upper used above.

The finite unions test primality at both old and new endpoints. Their tabulated growth is a diagnostic for those frames. The fixed-band obstruction, vanishing unplaced reservoir floors on the primorial progression, and block-density lower bound are paper derivations. None is a Lean compilation or an all-even Goldbach closure.
