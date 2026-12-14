# More than 2.6% residual midpoints in every sufficiently large short fixed-ratio block

Let λ=1.0005, h=λ−1 and w=2h. For E=2M count physically oriented odd prime pairs x+p=2M with 3<x<M<p. Let e=6573568213/31250000000000 be the independently replayed v4 factorial-bank prefix norm. Its zero-PNT density-two bound gives θ(T)=T+O_*(eT)+o(T), where |O_*(eT)|≤eT. This proof uses that fixed norm, elementary sieving and harmonic sums. Each pin has the original PA–PA interpretation.

## Pin the upper prime before summing lower-window errors

For each prime p in ((1+w)X,2X] form the lower prime interval (2X−p,2X−p+wX]. This interval is contained in [0,X], with both prime endpoints inside one physical pair and with M=(p+x)/2 in (X,λX]. Exclude x≤3, costing o(X²) in total log weight. The ordering p>X≥x makes every physical witness unique. Let V_M count these pairs. For t=p/X and s=1+w, their available lower log mass is at least (g(t)−o(1))X uniformly, with

    g(t)=w(1−e)−2e(2−t),    s≤t≤2.

The uniformity at a possibly small endpoint follows by isolating bounded arguments and then applying the prefix estimate. The lower endpoint of g is positive. Put F(t)=θ(tX)/X. The double log mass divided by X² is at least ∫_(s,2] g dF−o(1). Integration by parts, g′=2e≥0 and the same prefix bounds give the lower estimate

    2(1−e)g(2)−(1+e)[s g(s)+∫_s² t g′(t)dt]−o(1)
    = (1+e)∫_s² g(t)dt −4e g(2)−o(1)
    = (1+e)(1−w)(w−e) −4ew(1−e)−o(1).

Each double log weight is ≤ log X·log(2X). Dividing by the number of midpoints, hX+O(1), therefore proves

    liminf [(log X)²/X] mean V_M ≥ μ,
    μ=[(1+e)(1−w)(w−e)−4ew(1−e)]/h > 1.576361.

The v4 certificate 0.73712 pinned the smaller prime and bounded endpoint errors in the larger reflected interval. Reorienting the summation retains true primes on both arms and improves the coefficient paid for their actual placement error.

## Uniform two-prime upper with an elementary Selberg square

Write A(M)=∏_{p|M,p>2}(p−1)/(p−2) and C₂=∏_{p>2}(1−1/(p−1)²). For x≤X sieve the two classes x≡0,2M mod p against squarefree divisors d≤z. There are ν(p)=1 forbidden class if p|2M and ν(p)=2 otherwise. Put f(p)=ν(p)/p and g(p)=f(p)/(1−f(p)), extended multiplicatively to squarefree support. Let G_M(z)=Σ_{d≤z}g(d) over that support, with g(1)=1. The standard Selberg quadratic optimization gives a main term X/G_M(z). Specifically, with y_r=Σ_{r|d}λ_d f(d), the quadratic form equals Σ y_r²/g(r) using Σ_{r|d}1/g(r)=1/f(d). The choice y_r=μ(r)g(r)/G_M(z), with μ(r) the Möbius function here, inverts to

    λ_d = μ(d)[g(d)/f(d)] G_M^(d)(z/d)/G_M(z),

where the superscript restricts to integers coprime to d. Since g(d)/f(d)=∏_{p|d}(1+g(p)), the numerator's absolute value counts a subset of the denominator: combine each coprime term m≤z/d with all squarefree divisors of d. Thus |λ_d|≤1. By CRT each modulus ℓ contributes at most ν(ℓ) to the interval-count error. With z=⌊√X/log³X⌋ the total remainder is at most (Σ_{d≤z}2^ω(d))²=O(z²log²z)=o(X/log²X). Prime x≤z cost at most z additional pairs. This argument applies uniformly for all M in the block.

Let G_*(z) have ν(2)=1 and generic ν(p)=2 at every odd p. Increasing one local weight transforms a denominator U+g(p)V with 0≤V≤U, hence its ratio is at most (1+g_new)/(1+g_old). Multiplying the changed factors gives G_*(z)≤A(M)G_M(z). There is an elementary evaluation of the generic denominator,

    G_*(z) ∼ [1/(4C₂)] (log z)².

To verify it, write the generic coefficients as the Dirichlet convolution of τ(n)/n with b(n). The local correction polynomials are (1+g_*(p)t)(1−t/p)². Their nonconstant coefficients have total absolute value O(1/p²) away from 2. Thus Σ|b(n)|<∞. The total signed mass ∑b(n)=∏(1+g_*(p))(1−1/p)² equals 1/(2C₂), including the p=2 factor 1/2. Elementary harmonic summation gives Σ_{m≤z}τ(m)/m∼(log z)²/2. Dominated convergence of the convolution gives the assertion. Consequently

    V_M ≤ [16 C₂+o(1)] A(M) X/log²X

uniformly in the block. The error term is uniform relative to A(M), which is at least one. [Standard Selberg upper-square construction, Ford, section 4](https://ford126.web.illinois.edu/sieve2023.pdf#page=43)

## Moment and positive proportion

For any fixed positive integer r, the mean of A(M)^r on this fixed-ratio block tends to the finite constant

    J_r=∏_{p>2}(1+([(p−1)/(p−2)]^r−1)/p).

Expand over squarefree divisors with positive coefficients. The through-X mean tends to the Euler product by dominated convergence since the local increments are O_r(1/p²). Subtract the two endpoints of the fixed-ratio block to obtain the same limit. Let F_X be the fraction with V_M≥0.7M/log²M, and set τ=0.7λ. On the complement the normalized count is ≤τ. On the good set the preceding uniform upper estimate and Hölder apply. At any subsequential limit F of F_X,

    μ ≤ τ(1−F)+16C₂ J_r^(1/r) F^(1−1/r).

This bound holds for the selected oriented pairs. With r=15, the right side is increasing for 0≤F≤1, even with the outward upper bounds in the receipt. The exact integer comparison at F=26066/10⁶ is strict in the opposite direction. Thus the limiting inferior is strictly greater than 0.026066. For the constants, truncate C₂ at 5,001 for an upper bound. Bound J₁₅ using its exact rational local factors through 5,001 and outward fixed-point products. At larger p, (1+1/(p−2))^r−1≤2r/(p−2), so the tail log product is at most 2r times the sum of 1/[n(n−2)] over odd n>5,001, namely r/5,001. Its multiplicative tail is at most 1/(1−r/5,001). The test uses fifteenth powers of rationals throughout. The reported decimal density is a strict eventual lower bound, not an optimized or measured frequency.

At most O(X/log X) midpoints have M prime or 2M−3 prime, by Chebyshev. Removing them preserves the same liminf in the block. Since W_unit(M)≥V_M, **for every sufficiently large X more than 2.6% (indeed more than 2.6066%) of all midpoints in (X,1.0005X] are residual and have W_unit(M)≥0.7M/log²M**. They also constitute more than 2.6% of its residual midpoints. This proves positive density without an effective onset. No all-midpoint lower bound follows.
