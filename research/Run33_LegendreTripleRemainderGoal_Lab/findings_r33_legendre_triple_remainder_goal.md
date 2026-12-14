# Run 33. Legendre triple residual on square shells

**The strongest uniform upper coefficient obtained for Q is 0.500088345055827** (outward upper endpoint). The one-cut singleton and pair certificate improves the three-pair coefficient 0.56644169, the comparison value 0.689 and the earlier bound 16/3. For a simpler Lean statement, the rational cut 189/400 gives 0.500088364646371. The proof starts with six integer witness weights on every physical prime quadruple. The target coefficient below 0.10 remains open.

The main term alone has limiting coefficient at most 0.0211634211124570 at θ=3/8. All 84/84 finite main-plus-grouped bounds fall below 0.10 N/ln(N+1), and 84/84 fit the measured T−D_true. An all-index argument in §2 shows why this finite success can be misleading: above θ=1/4 the normalized grouped absolute bound is unbounded on a subsequence. The one-sided signed remainder can still be smaller.

## Physical carrier and factorial ruler

For each integer N≥2, the shell is (L,U]=(N²,N²+2N]. It has H=2N addresses. The head ends at z=⌊√N⌋. The cutoff y is the first prime reaching (N+1)³ᐟ⁸ through z, with fallback y=z. A is the set of products of three distinct increasing primes from (y,z]. The four disjoint classes record how many exceed N⁷ᐟ¹⁶. At physical hits L<am≤U, B₃ counts y-clear quotients m and Q counts prime quotients m>z. A prime quotient makes the address and its ordered triple unique. A B₃ incidence retains the middle-triple choice. T counts head-clear addresses and D_true is the incoming-source debit from the earlier cofactor pool.

The evaluator recovers N from the two folded summation blocks as upper−fold−fold=N. It uses the mark F=k!≤U<(k+1)!, with U=tF+r. On divisor a the physical quotient is t⌊F/a⌋+⌊(t(F mod a)+r)/a⌋; its remainder selects the physical copy. Multiplication in the exact product ledger represents integer factors. The EFT pulse ⌊m/h⌋−⌊(m−1)/h⌋ tests each union modulus. The receipt retains example four-coordinate grids and full data to reconstruct all the hits. Integer factorial order and within-wave position together locate the endpoints.

For each occupied triple the #026 five registers (k,j,ℓ,s,B) are reconstructed from the exact prime depths of m and again after adjoining the three known factors of a. They give ω=k+j+ℓ−s and Ω=k+2B+3ℓ, with B the total square exponent. The R·S²·C³ product is recovered using the folded summation blocks. The cofactor P_A leaf selects Q independently of the earlier prime lookup. On this carrier a Q address has four distinct singleton contributors. Every remaining y-clear incidence has Ω=5 and multiplicity equal to the number of three-element subsets of its distinct middle contributors. The receipt preserves the disjoint outcomes, lower/high class, species and contributor counts, plus a digest of every physical assignment.

Natural logarithms give the units requested in Q·ln(N+1)/N and exponent-coordinate integrals. For the normalization we intersect a direct rational series with the outward factorial-anchored series ln(F)+ln(x/F) and verify its base-ten conversion from (2!/1!)(5!/4!)=10. The earlier Run 32 shell argument invoked external prime asymptotics for the reciprocal mass and location of y. The valuation argument below supplies those two inputs from factorials. Shell placement uses the exact integer grid throughout.

| N | Q | B₃ | T−D_true | Q·ln(N+1)/N | Headroom·ln(N+1)/N |
|---:|---:|---:|---:|---:|---:|
| 4,000 | 2 | 2 | 319 | 0.004147 | 0.661470 |
| 10,000 | 1 | 1 | 759 | 0.000921 | 0.699072 |
| 14,400 | 9 | 9 | 1124 | 0.005984 | 0.747386 |
| 32,768 | 19 | 23 | 2284 | 0.006029 | 0.724710 |
| 48,925 | 23 | 33 | 3237 | 0.005076 | 0.714427 |
| 50,000 | 42 | 42 | 3265 | 0.009089 | 0.706533 |
| 65,536 | 47 | 47 | 4266 | 0.007954 | 0.721916 |
| 100,000 | 60 | 60 | 6247 | 0.006908 | 0.719213 |
| 161,615 | 105 | 105 | 9738 | 0.007792 | 0.722629 |
| 250,000 | 171 | 171 | 14443 | 0.008502 | 0.718061 |
| 500,000 | 327 | 327 | 27409 | 0.008582 | 0.719342 |
| 1,000,000 | 750 | 764 | 51637 | 0.010362 | 0.713392 |

## WP1. Prime reciprocal mass from factorial valuations

For any real t≥1 let m=⌊t⌋, ψ(m)=Σ_{pʲ≤m} ln p and A(t)=Σ_{pʲ≤t}(ln p)/pʲ. Each prime-power mark in (⌈m/2⌉,m] contributes one carry to its base-prime valuation in the central binomial coefficient. Therefore ψ(m)−ψ(⌈m/2⌉)≤m ln 2. From ψ(j)≤2j for j=1,2,3 and ln 2<3/4, induction gives ψ(m)≤2m for every integer m≥1: the right side of the induction step is at most m+1+3m/4≤2m for m≥4. The logarithm estimates used here follow directly by the positive atanh series, which gives 2/3<ln 2<3/4.

Legendre’s factorial valuation gives ln(m!)=Σ_{pʲ≤m}⌊m/pʲ⌋ ln p. Thus 0≤A(m)−ln(m!)/m≤ψ(m)/m≤2. The integral of ln x from 1 to m is m ln m−m+1; monotonicity bounds that integral by ln(m!)≤m ln m. Since ln(t/m)≤1/m, these give −1≤D(t)=A(t)−ln t≤2 for all real t≥1. This is a factorial floor calculation with explicit constants.

For 1<y≤z, partial summation with 1/ln t gives the prime-power sum Σ_{y<pʲ≤z}1/(jpʲ) exactly as ln(ln z/ln y)+D(z)/ln z−D(y)/ln y+∫ᵧᶻD(t)dt/[t(ln t)²]. The signed error lies between −3/ln y and +3/ln y. The j≥2 terms in A have total mass at most Σ_{m≥2}(ln m)/[m(m−1)]≤2Σ_{m≥2}(ln m)/m²≤1+(3/2)ln 2<17/8, using a decreasing-summand integral from 2. Dividing by ln y bounds the correction to the reciprocal sum. In particular S₁≤ln(ln z/ln y)+3/ln y and S₁≥ln(ln z/ln y)−41/(8 ln y). Both bounds hold on every such interval.

The weighted prime sum A₁(t)=Σ_{p≤t}(ln p)/p has A₁−ln t between −25/8 and 2. Thus A₁(256t)−A₁(t)≥8 ln 2−41/8>0 for t≥1. At X=N+1 and t=X³ᐟ⁸ the first eligible prime is within a factor 256 of t for all sufficiently large N, since z=⌊√N⌋ then exceeds 256t. Consequently ln y / ln X→3/8, ln z / ln X→1/2. Smaller capped shells have y=z and zero triple mass. The exponent limit needs only the displayed elementary prime interval.

On an uncapped shell S₁≤ln(4/3)+8/ln X and on a capped shell S₁=0. Define Uₑ₃=[ln(ln z/ln y)+3/ln y]³/6 on y<z and zero otherwise. Then e₃≤Uₑ₃ and Uₑ₃→[ln(4/3)]³/6. The exact Newton identity 6e₃=S₁³−3S₁S₂+2S₃ gives the same limit for e₃, since S₂≤S₁/y and S₃≤S₁/y². Each row rechecks Newton against the integer cubic coefficient of ∏(p+t), divided by ∏p. The tighter finite Abel bound takes the maximum of D at the actual integer placements and removes the exact j≥2 contributions. All reported upper endpoints are rounded outwards.

For 0<a<b fixed, the reciprocal-prime measure in the coordinate α=ln p/ln X has interval discrepancy ≤41/(8a ln X) from dα/α on every (a,u]⊆(a,b]. One more partial summation bounds the error against any continuous weight f of bounded variation by 41·(|f(b)|+Var f)/(8a ln X). Finite tensor products and boxes follow by iterated summation on compact positive-exponent intervals. Curves of zero limiting measure may be handled by shrinking boundary boxes; this weak convergence does not bound shrinking physical quotient windows.

| N | y | z | S₁ | Elementary S₁ upper | e₃ | Elementary Uₑ₃ | Local Abel upper for e₃ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4000 | 23 | 63 | 0.21490102 | 1.2354528420252906 | 0.0011163797 | 0.3142876154660155 | 0.0018116339303898 |
| 10000 | 37 | 100 | 0.21009334 | 1.0740312965801437 | 0.001185003 | 0.2064902544530226 | 0.0016231737151992 |
| 14400 | 37 | 120 | 0.25707273 | 1.1128583005322551 | 0.0023298364 | 0.2297038942193647 | 0.0029601352208249 |
| 32768 | 53 | 181 | 0.24800142 | 1.0251418757577659 | 0.0022219922 | 0.1795563102587852 | 0.0026455091218205 |
| 48925 | 59 | 221 | 0.25630982 | 1.0163036021195149 | 0.0024941037 | 0.1749520937172559 | 0.0029140083344259 |
| 50000 | 59 | 223 | 0.26079412 | 1.0179711251476030 | 0.0026357763 | 0.1758146772397773 | 0.0030686769222415 |
| 65536 | 67 | 256 | 0.25485679 | 0.9902159696200529 | 0.002492446 | 0.1618223590022099 | 0.0028610791123003 |
| 100000 | 79 | 316 | 0.25329928 | 0.9621469563780591 | 0.0024932456 | 0.1484475316707917 | 0.0028055676110641 |
| 161615 | 97 | 402 | 0.25845309 | 0.9264035863055004 | 0.0026910557 | 0.1325102375440596 | 0.0029728535352158 |
| 250000 | 107 | 500 | 0.26493683 | 0.9271474234009607 | 0.0029340966 | 0.1328296831759471 | 0.0031989569743414 |
| 500000 | 139 | 707 | 0.26853245 | 0.8928691806719701 | 0.0030991526 | 0.1186348396030667 | 0.0033102385600270 |
| 1000000 | 179 | 1000 | 0.27508913 | 0.8647408458273282 | 0.0033662963 | 0.1077721803954250 | 0.0035519606172022 |

The row-level factorial charts retain x=t·k!+r and x/k!, reconstruct ln x by summing ln j on the factorial ladder, then convert with ln 10 from the 2!/1! and 5!/4! unit factors. Both conversions are checked against direct rational logarithm intervals.

| θ | (2/θ) C_elem, lower | Upper |
|---:|---:|---:|
| 1/10 | 0.0793628291717136 | 0.0793628291717137 |
| 1/8 | 0.0634902633373708 | 0.0634902633373710 |
| 1/6 | 0.0476176975030281 | 0.0476176975030282 |
| 1/5 | 0.0396814145858568 | 0.0396814145858569 |
| 1/4 | 0.0317451316686854 | 0.0317451316686855 |
| 5/16 | 0.0253961053349483 | 0.0253961053349484 |
| 3/8 | 0.0211634211124569 | 0.0211634211124570 |

Here C_elem lies in [0.0039681414585856, 0.0039681414585857]. The lower bound G(D)≥ln(D+1) from radical fibers applies because D≤y. At D=⌊X^θ⌋ it gives the displayed coefficient as an unconditional upper bound on the normalized analytic main term; the signed remainder enters the bound for Q separately.

## WP2. Optimal weights at seven growing levels

For each shell L=N², U=N²+2N, generate the ordered triples from the middle source chart. Divide the local factorial anchor by a=p₁p₂p₃ and apply the #013 wave carry to U; its remainder below 2N selects the physical quotient m. For each h, #016 in the form ⌊m/h⌋−⌊(m−1)/h⌋ selects precisely the multiples. In the receipt, each class holds its integer rank-count vector Fⱼ(h) in increasing order of the nonzero union coefficients. The optimal coefficients have common denominator A for λ and A² for c, where A is the chart’s den_lambda. The chart also lists canceled union moduli. All levels use the prescribed D=min(y,⌊(N+1)^θ⌋) without an enumeration cap, so every weight uses primes ≤y.

In the table, S counts supported divisors, H counts distinct unions of support pairs, and H′ counts those with cₕ≠0. Hits counts moduli with positive F after combining the four classes. The four end columns count active union moduli above the respective class caps; dividing by H′ gives the exact requested fractions. JSON also gives fractions with denominator H. All three normalized quantities include the factor log(N+1)/N. Exact rationals are stored before normalization; each normalized field carries a directed interval from the rational log series, independently intersected with the factorial-anchor decomposition log(F)+log((N+1)/F). Rounded values below are for display.

| N | θ | D | S | H | H′ | Hits | Main, normalized | Signed R, normalized | Grouped B, normalized | abs(R)/B | Above caps (LLL / LLH / LHH / HHH) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 4,000 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.009260 | -0.000965 | 0.002896 | 0.33333 | 0 / 0 / 0 / 0 |
| 4,000 | 1/8 | 2 | 2 | 2 | 2 | 2 | 0.009260 | -0.000965 | 0.002896 | 0.33333 | 0 / 0 / 0 / 0 |
| 4,000 | 1/6 | 3 | 3 | 4 | 4 | 4 | 0.007408 | -0.000026 | 0.003915 | 0.00657 | 0 / 0 / 0 / 0 |
| 4,000 | 1/5 | 5 | 4 | 7 | 7 | 4 | 0.006734 | +0.000532 | 0.008142 | 0.06532 | 0 / 0 / 0 / 0 |
| 4,000 | 1/4 | 7 | 6 | 13 | 13 | 6 | 0.005420 | -0.000151 | 0.011322 | 0.01330 | 0 / 0 / 0 / 0 |
| 4,000 | 5/16 | 13 | 9 | 29 | 29 | 11 | 0.004810 | +0.000745 | 0.020064 | 0.03714 | 0 / 0 / 0 / 0 |
| 4,000 | 3/8 | 22 | 15 | 67 | 67 | 14 | 0.004168 | +0.000434 | 0.026382 | 0.01646 | 0 / 0 / 0 / 7 |
| 10,000 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.010914 | +0.001980 | 0.004099 | 0.48315 | 0 / 0 / 0 / 0 |
| 10,000 | 1/8 | 3 | 3 | 4 | 4 | 4 | 0.008732 | -0.000111 | 0.009815 | 0.01126 | 0 / 0 / 0 / 0 |
| 10,000 | 1/6 | 4 | 3 | 4 | 4 | 4 | 0.008732 | -0.000111 | 0.009815 | 0.01126 | 0 / 0 / 0 / 0 |
| 10,000 | 1/5 | 6 | 5 | 8 | 8 | 8 | 0.006717 | -0.000978 | 0.014800 | 0.06606 | 0 / 0 / 0 / 0 |
| 10,000 | 1/4 | 10 | 7 | 14 | 14 | 8 | 0.005953 | -0.000924 | 0.020420 | 0.04524 | 0 / 0 / 0 / 0 |
| 10,000 | 5/16 | 17 | 12 | 46 | 46 | 20 | 0.005192 | -0.001540 | 0.026688 | 0.05770 | 0 / 0 / 0 / 0 |
| 10,000 | 3/8 | 31 | 20 | 127 | 127 | 29 | 0.004580 | -0.001079 | 0.037630 | 0.02869 | 0 / 0 / 0 / 15 |
| 14,400 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.022308 | +0.000299 | 0.002228 | 0.13439 | 0 / 0 / 0 / 0 |
| 14,400 | 1/8 | 3 | 3 | 4 | 4 | 4 | 0.017847 | +0.001383 | 0.006022 | 0.22969 | 0 / 0 / 0 / 0 |
| 14,400 | 1/6 | 4 | 3 | 4 | 4 | 4 | 0.017847 | +0.001383 | 0.006022 | 0.22969 | 0 / 0 / 0 / 0 |
| 14,400 | 1/5 | 6 | 5 | 8 | 8 | 8 | 0.013728 | +0.000767 | 0.010640 | 0.07205 | 0 / 0 / 0 / 0 |
| 14,400 | 1/4 | 10 | 7 | 14 | 14 | 12 | 0.012168 | -0.000588 | 0.016162 | 0.03639 | 0 / 0 / 0 / 0 |
| 14,400 | 5/16 | 19 | 13 | 58 | 58 | 33 | 0.010474 | -0.000773 | 0.025397 | 0.03044 | 0 / 0 / 0 / 0 |
| 14,400 | 3/8 | 36 | 23 | 151 | 151 | 51 | 0.009068 | -0.001044 | 0.039624 | 0.02634 | 0 / 0 / 0 / 20 |
| 32,768 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.023103 | +0.000695 | 0.000815 | 0.85229 | 0 / 0 / 0 / 0 |
| 32,768 | 1/8 | 3 | 3 | 4 | 4 | 4 | 0.018482 | +0.002587 | 0.003476 | 0.74414 | 0 / 0 / 0 / 0 |
| 32,768 | 1/6 | 5 | 4 | 7 | 7 | 7 | 0.016802 | +0.002459 | 0.006081 | 0.40436 | 0 / 0 / 0 / 0 |
| 32,768 | 1/5 | 8 | 6 | 13 | 13 | 13 | 0.013523 | +0.003262 | 0.008648 | 0.37724 | 0 / 0 / 0 / 0 |
| 32,768 | 1/4 | 13 | 9 | 29 | 29 | 28 | 0.012001 | +0.002804 | 0.013054 | 0.21482 | 0 / 0 / 0 / 0 |
| 32,768 | 5/16 | 25 | 16 | 82 | 82 | 60 | 0.010294 | +0.002821 | 0.019849 | 0.14215 | 0 / 0 / 0 / 0 |
| 32,768 | 3/8 | 49 | 31 | 287 | 287 | 101 | 0.008810 | +0.001131 | 0.033755 | 0.03350 | 0 / 0 / 0 / 47 |
| 48,925 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.026931 | +0.003526 | 0.004398 | 0.80169 | 0 / 0 / 0 / 0 |
| 48,925 | 1/8 | 3 | 3 | 4 | 4 | 4 | 0.021545 | +0.003492 | 0.007158 | 0.48784 | 0 / 0 / 0 / 0 |
| 48,925 | 1/6 | 6 | 5 | 8 | 8 | 8 | 0.016573 | +0.003057 | 0.009571 | 0.31935 | 0 / 0 / 0 / 0 |
| 48,925 | 1/5 | 8 | 6 | 13 | 13 | 13 | 0.015765 | +0.003125 | 0.014181 | 0.22038 | 0 / 0 / 0 / 0 |
| 48,925 | 1/4 | 14 | 10 | 31 | 31 | 29 | 0.013410 | +0.002651 | 0.019406 | 0.13658 | 0 / 0 / 0 / 0 |
| 48,925 | 5/16 | 29 | 18 | 104 | 104 | 76 | 0.011690 | +0.001665 | 0.026791 | 0.06214 | 0 / 0 / 0 / 0 |
| 48,925 | 3/8 | 57 | 35 | 359 | 359 | 162 | 0.010072 | +0.001128 | 0.039596 | 0.02849 | 0 / 0 / 0 / 55 |
| 50,000 | 1/10 | 2 | 2 | 2 | 2 | 2 | 0.028519 | +0.001560 | 0.001560 | 1.00000 | 0 / 0 / 0 / 0 |
| 50,000 | 1/8 | 3 | 3 | 4 | 4 | 4 | 0.022815 | +0.001231 | 0.002736 | 0.44988 | 0 / 0 / 0 / 0 |
| 50,000 | 1/6 | 6 | 5 | 8 | 8 | 8 | 0.017550 | +0.000823 | 0.005349 | 0.15392 | 0 / 0 / 0 / 0 |
| 50,000 | 1/5 | 8 | 6 | 13 | 13 | 13 | 0.016694 | +0.001439 | 0.007489 | 0.19220 | 0 / 0 / 0 / 0 |
| 50,000 | 1/4 | 14 | 10 | 31 | 31 | 29 | 0.014200 | +0.000970 | 0.011942 | 0.08122 | 0 / 0 / 0 / 0 |
| 50,000 | 5/16 | 29 | 18 | 104 | 104 | 75 | 0.012379 | +0.000890 | 0.018448 | 0.04825 | 0 / 0 / 0 / 0 |
| 50,000 | 3/8 | 57 | 35 | 359 | 359 | 145 | 0.010666 | +0.001065 | 0.031201 | 0.03412 | 0 / 0 / 0 / 54 |
| 65,536 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.022114 | -0.000703 | 0.004058 | 0.17330 | 0 / 0 / 0 / 0 |
| 65,536 | 1/8 | 4 | 3 | 4 | 4 | 4 | 0.022114 | -0.000703 | 0.004058 | 0.17330 | 0 / 0 / 0 / 0 |
| 65,536 | 1/6 | 6 | 5 | 8 | 8 | 8 | 0.017011 | -0.000836 | 0.007234 | 0.11556 | 0 / 0 / 0 / 0 |
| 65,536 | 1/5 | 9 | 6 | 13 | 13 | 13 | 0.016181 | -0.000745 | 0.009065 | 0.08216 | 0 / 0 / 0 / 0 |
| 65,536 | 1/4 | 16 | 11 | 35 | 35 | 35 | 0.013348 | -0.000825 | 0.015879 | 0.05195 | 0 / 0 / 0 / 0 |
| 65,536 | 5/16 | 32 | 20 | 127 | 127 | 99 | 0.011600 | -0.000524 | 0.024741 | 0.02119 | 0 / 0 / 0 / 0 |
| 65,536 | 3/8 | 64 | 39 | 457 | 457 | 211 | 0.010143 | +0.000062 | 0.037459 | 0.00166 | 0 / 0 / 0 / 79 |
| 100,000 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.022964 | +0.001890 | 0.006708 | 0.28182 | 0 / 0 / 0 / 0 |
| 100,000 | 1/8 | 4 | 3 | 4 | 4 | 4 | 0.022964 | +0.001890 | 0.006708 | 0.28182 | 0 / 0 / 0 / 0 |
| 100,000 | 1/6 | 6 | 5 | 8 | 8 | 8 | 0.017664 | +0.001690 | 0.010960 | 0.15417 | 0 / 0 / 0 / 0 |
| 100,000 | 1/5 | 10 | 7 | 14 | 14 | 14 | 0.015657 | +0.001863 | 0.014002 | 0.13307 | 0 / 0 / 0 / 0 |
| 100,000 | 1/4 | 17 | 12 | 46 | 46 | 46 | 0.013655 | +0.000550 | 0.017097 | 0.03218 | 0 / 0 / 0 / 0 |
| 100,000 | 5/16 | 36 | 23 | 151 | 151 | 124 | 0.011668 | +0.000400 | 0.023536 | 0.01699 | 0 / 0 / 0 / 0 |
| 100,000 | 3/8 | 74 | 47 | 656 | 656 | 285 | 0.010148 | -0.000112 | 0.034963 | 0.00320 | 0 / 0 / 0 / 136 |
| 161,615 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.025819 | -0.000111 | 0.003376 | 0.03280 | 0 / 0 / 0 / 0 |
| 161,615 | 1/8 | 4 | 3 | 4 | 4 | 4 | 0.025819 | -0.000111 | 0.003376 | 0.03280 | 0 / 0 / 0 / 0 |
| 161,615 | 1/6 | 7 | 6 | 13 | 13 | 13 | 0.018892 | -0.000245 | 0.005920 | 0.04137 | 0 / 0 / 0 / 0 |
| 161,615 | 1/5 | 11 | 8 | 21 | 21 | 21 | 0.017137 | -0.000148 | 0.007467 | 0.01988 | 0 / 0 / 0 / 0 |
| 161,615 | 1/4 | 20 | 13 | 58 | 58 | 58 | 0.015153 | -0.000811 | 0.010252 | 0.07907 | 0 / 0 / 0 / 0 |
| 161,615 | 5/16 | 42 | 28 | 221 | 221 | 178 | 0.012525 | -0.000502 | 0.018166 | 0.02764 | 0 / 0 / 0 / 0 |
| 161,615 | 3/8 | 89 | 56 | 930 | 930 | 402 | 0.011064 | -0.000301 | 0.029193 | 0.01032 | 0 / 0 / 0 / 212 |
| 250,000 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.029175 | -0.000273 | 0.007956 | 0.03436 | 0 / 0 / 0 / 0 |
| 250,000 | 1/8 | 4 | 3 | 4 | 4 | 4 | 0.029175 | -0.000273 | 0.007956 | 0.03436 | 0 / 0 / 0 / 0 |
| 250,000 | 1/6 | 7 | 6 | 13 | 13 | 13 | 0.021347 | +0.000078 | 0.010212 | 0.00763 | 0 / 0 / 0 / 0 |
| 250,000 | 1/5 | 12 | 8 | 21 | 21 | 21 | 0.019364 | -0.000202 | 0.011326 | 0.01787 | 0 / 0 / 0 / 0 |
| 250,000 | 1/4 | 22 | 15 | 67 | 67 | 66 | 0.016416 | -0.000135 | 0.014841 | 0.00907 | 0 / 0 / 0 / 0 |
| 250,000 | 5/16 | 48 | 31 | 287 | 287 | 252 | 0.013908 | -0.000137 | 0.021330 | 0.00644 | 0 / 0 / 0 / 0 |
| 250,000 | 3/8 | 105 | 65 | 1251 | 1251 | 624 | 0.012192 | -0.000327 | 0.032026 | 0.01022 | 0 / 0 / 0 / 288 |
| 500,000 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.032535 | +0.000577 | 0.002559 | 0.22544 | 0 / 0 / 0 / 0 |
| 500,000 | 1/8 | 5 | 4 | 7 | 7 | 7 | 0.029577 | +0.000824 | 0.003034 | 0.27160 | 0 / 0 / 0 / 0 |
| 500,000 | 1/6 | 8 | 6 | 13 | 13 | 13 | 0.023806 | +0.000092 | 0.005426 | 0.01703 | 0 / 0 / 0 / 0 |
| 500,000 | 1/5 | 13 | 9 | 29 | 29 | 29 | 0.021126 | -0.000295 | 0.006793 | 0.04339 | 0 / 0 / 0 / 0 |
| 500,000 | 1/4 | 26 | 17 | 87 | 87 | 87 | 0.017791 | -0.000638 | 0.010006 | 0.06379 | 0 / 0 / 0 / 0 |
| 500,000 | 5/16 | 60 | 37 | 407 | 407 | 387 | 0.015061 | -0.000535 | 0.016936 | 0.03159 | 0 / 0 / 0 / 0 |
| 500,000 | 3/8 | 137 | 84 | 2053 | 2053 | 1197 | 0.013026 | -0.000250 | 0.028741 | 0.00868 | 0 / 0 / 0 / 505 |
| 1,000,000 | 1/10 | 3 | 3 | 4 | 4 | 4 | 0.037206 | +0.000181 | 0.003877 | 0.04662 | 0 / 0 / 0 / 0 |
| 1,000,000 | 1/8 | 5 | 4 | 7 | 7 | 7 | 0.033823 | +0.000112 | 0.004330 | 0.02597 | 0 / 0 / 0 / 0 |
| 1,000,000 | 1/6 | 10 | 7 | 14 | 14 | 14 | 0.025368 | -0.000005 | 0.005810 | 0.00084 | 0 / 0 / 0 / 0 |
| 1,000,000 | 1/5 | 15 | 11 | 35 | 35 | 35 | 0.022458 | -0.000281 | 0.006852 | 0.04105 | 0 / 0 / 0 / 0 |
| 1,000,000 | 1/4 | 31 | 20 | 127 | 127 | 127 | 0.019517 | +0.000080 | 0.009665 | 0.00827 | 0 / 0 / 0 / 0 |
| 1,000,000 | 5/16 | 74 | 47 | 656 | 656 | 634 | 0.016442 | +0.000435 | 0.015340 | 0.02836 | 0 / 0 / 0 / 0 |
| 1,000,000 | 3/8 | 177 | 107 | 3289 | 3289 | 2044 | 0.014331 | +0.000441 | 0.025840 | 0.01705 | 0 / 0 / 0 / 836 |

| θ | First / last normalized B | Strict increases / decreases (11 transitions) | Cells with normalized M+B < 0.10 |
|---|---:|---:|---:|
| 1/10 | 0.002896 / 0.003877 | 6 / 5 | 12/12 |
| 1/8 | 0.002896 / 0.004330 | 6 / 5 | 12/12 |
| 1/6 | 0.003915 / 0.005810 | 7 / 4 | 12/12 |
| 1/5 | 0.008142 / 0.006852 | 6 / 5 | 12/12 |
| 1/4 | 0.011322 / 0.009665 | 5 / 6 | 12/12 |
| 5/16 | 0.020064 / 0.015340 | 4 / 7 | 12/12 |
| 3/8 | 0.026382 / 0.025840 | 5 / 6 | 12/12 |

The source replay matched Run 32 on 12 headroom and species ledgers and 6 common level cells. Direct endpoint division also checked 91 modulus cases across six shell/level pairs. Every rung oscillates on this ladder. A change in sampled direction does not determine a critical exponent.

### A dyadic obstruction for the actual grouped absolute bound

**For every fixed 1/4<θ≤3/8, all sufficiently large dyadic blocks contain an N for which B_grouped(N,Dθ) ≥ cθ N with cθ>0.** In particular limsup B_grouped·log(N+1)/N is infinite. The result applies after summing all four classes at each h. The selected high triples contribute negative centering with a positive union coefficient. The proof bounds the absolute majorant; the total signed, weighted discrepancy can receive contributions of either sign from the remaining triples and moduli.

Only elementary prime estimates are needed. For completeness, let ϑ(x)=Σ_{p≤x}log p and ψ(x)=Σ_{pᵏ≤x}log p. The central-binomial upper bound gives ϑ(2m)−ϑ(m)≤2m log 2, hence ϑ(x)≪x by dyadic subdivision and π(x)≪x/log x by splitting at √x. Conversely 4ᵐ/(2m+1)≤binom(2m,m) divides lcm(1,…,2m): the factorial valuation has each floor-difference at most one, so vₚ≤⌊logₚ(2m)⌋. Thus ψ(x)≫x and ψ(x)−ϑ(x)≪√x·log x from the upper bound on ϑ. These give π(x)≫x/log x. Abel summation now gives positive lower and finite upper bounds on Σ1/p over every fixed exponent interval (Xᵃ,Xᵇ] with 0<a<b. The negative endpoint is O(1/log X). This argument uses neither a prime asymptotic nor a short-interval prime estimate.

Fix 1/4<β<γ<θ. Throughout X≤N≤2X take two distinct primes ℓ,t in (Xᵝ,Xᵞ] and h=ℓt. Both primes are supported at D, h>D, and each prime exceeds √D for sufficiently large X. The only pairs forming union h are (ℓ,t) and (t,ℓ), so cₕ=2λℓλₜ>0. Here |λℓ|=[ℓ/(ℓ−1)]G(⌊D/ℓ⌋)/G(D), because every divisor counted in G(D/ℓ) is coprime to ℓ. The radical-fiber identity gives G(x)≥log(⌊x⌋+1). For an elementary upper bound write μ²/φ as the Dirichlet convolution of 1/n with b, where b(p)=1/[p(p−1)], b(p²)=−1/[p(p−1)], and higher local coefficients vanish. Since Σ|b|≤∏ₚ(1+2/[p(p−1)])<∞, G(x)≪log(2x). Thus |cₕ| is bounded below by a fixed positive constant uniformly in N and h in this selected region. The support cut is automatic: y≥(N+1)³ᐟ⁸ eventually, because the elementary π estimates ensure a prime between (N+1)³ᐟ⁸ and (N+1)^0.4; the stage is then uncapped.

Write Δₕ(N)=ΣⱼFⱼ(h)−2N e₃(N)/h. If r is the prime preceding p₁, a triple is admitted exactly when p₃²≤N and (N+1)³≤r⁸. Indeed once p₃≤z, a stage below p₁ exists precisely when r reaches the threshold. Thus its indices in the block are the single interval A=max(X,p₃²), B=min(2X,⌊r⁸ᐟ³⌋−1), or the empty set. All such a are squarefree and a>X⁹ᐟ⁸>2X+1 eventually. Thus a cannot divide any omitted intermediate square n² with n≤2X+1. Summing the floors for the consecutive physical shells telescopes exactly to ⌊(B+1)²/(ah)⌋−⌊A²/(ah)⌋. Its difference from Σ_{A≤N≤B}2N/(ah) has absolute value at most 1+(B−A+1)/(ah). The independent controls tested 216 source-switch addresses and 108 clipped telescopes, including h sharing p₁.

For a≤V=(2X+1)²/h, the sum of these endpoint errors is O(X²/(h log X)+X/h), uniformly in the chosen h. To count such a, fix its two smaller primes; when there is any third, V/(p₁p₂)≥X³ᐟ⁸. The elementary π upper bound gives O(V/[p₁p₂ log X]) choices. All candidate primes are between X³ᐟ⁸ and √(2X), with bounded reciprocal mass, so summing gives O(V/log X) triples. The terms with 1/(ah) contribute O(X/h) by the same reciprocal-mass bound. Every a>V contributes a nonpositive discrepancy. Among these, select three distinct primes in (Xᵇ,Xᶜ], with max(3/8,(2−2β)/3)<b<c<1/2. They are allowed at every N in the block: elementary π bounds place y(2X) below Xᵇ for large X. They satisfy ah>(2X+1)², hence F=0. Their reciprocal triple mass stays bounded below by a positive constant, since the prime reciprocal sum in this fixed band does and repeated-prime diagonals vanish. Their total negative centering is at least a constant times X²/h in magnitude. Combining the two estimates gives Σ_{X≤N≤2X}Δₕ(N) ≤ −c X²/h.

Sum now over the selected h. Their reciprocal mass Σ_{ℓ<t}1/(ℓt) stays bounded below. Uniform |cₕ(N)|≥c′ gives Σ_N B_grouped(N) ≥ c′Σₕ |Σ_N Δₕ(N)| ≫θ X², proving the block assertion. At 0<θ≤1/4 the same telescoping gives the complementary signed estimate |Σ_N Δₕ(N)| ≪ X³ᐟ²/(log X)³+X/h = o(X²/h), uniformly for h≤(2X+1)^(2θ). Here there are O((√X/log X)³) possible triples. This last estimate places the absolute value after summing over N; it supplies no uniform per-shell upper bound. The exact critical exponent for a pointwise grouped bound at or below 1/4 remains open.

Two simpler diagnostics show what the obstruction adds. On the shell itself h≤D², so no union is forced dead in all classes by the stated class caps. At 3/8 some union moduli exceed the HHH cap; for any fixed θ>11/32 primes ℓ,t from a narrower band above exponent 11/32 give an order-N class-separated absolute debit by the same weight lower bound and positive reciprocal HHH mass. This argument alone does not control the sum across classes. Integer rounding by itself yields Σₕ|cₕ|·dist(2N e₃/h,ℤ) ≤ (Σ|λₛ|)²/2 ≤D²/2=o(N/log N) throughout the permitted schedules.


## 3. Which physical phases cancel

For each class and modulus h, assign every prospective product a the rank k=⌊U/(ah)⌋. A physical hit then has m=hk. The dead class h>capⱼ receives its entire negative main term. Otherwise split into rank zero, ranks 1 through ⌊√⌊capⱼ/h⌋⌋, and larger ranks. The two dividing product addresses are U/h and U/[h(1+⌊√⌊capⱼ/h⌋⌋)]. Sorting the physical products gives the exact harmonic baseline of each bin by prefix subtraction. This convention allocates even the main term at ranks with no physical incidence.

For bin b record D_b=Σₕ |cₕ| sgn(Δₕ) Δ_{b,h} and A_b=Σₕ |cₕΔ_{b,h}|. Then ΣD_b=B_grouped. The signed shares allow a negative allocation when a bin cancels another at the same h. The receipt includes both conventions, all 16 class/rank allocations, and the positive and negative totals across h. Each (a,h) has H/(ah)<1 on the tested carriers. Its floor error is 1−H/(ah) on a hit and −H/(ah) on a miss. This gives the absolute sum before the within-h cancellation directly from the harmonic mass of the struck products. The phase table groups cₕΔₕ by parity of its prime support, sign of cₕ, and the carry when the lower h-slot advances by H. The carry is an h-level projection. Every actual (a,h) floor still uses its own modulus ah.

For signed dispersion write wₕ=|cₕ|/h, d=Σcₕ/h=1/G, V=Σwₕ and xₕ=hF(h)−H e₃. Let x̄=Σwₕxₕ/V and Z=Σwₕ(xₕ−x̄)². Subtract the weighted means from both the sign sequence and x. Cauchy–Schwarz gives (R−d x̄)²≤(V−d²/V)Z, at every N and for any finite chart. The producer computes the center and radicand as exact rationals and rounds the square root upward to a multiple of 2⁻⁶⁴. The inequality proves a bound from a measured second moment. Bounding that moment for all shell indices is a separate estimate.

| N | θ | Dead / zero / low / high, % of grouped B | Absolute floor sum before grouping | Grouped B | Signed R | Cauchy absolute bound |
|---:|---:|---|---:|---:|---:|---:|
| 4,000 | 1/10 | 0.00 / 0.00 / 0.00 / 100.00 | 22.936 | 1.397 | -0.466 | 0.466 |
| 4,000 | 1/4 | 0.00 / 0.00 / 0.63 / 99.37 | 37.232 | 5.460 | -0.073 | 8.857 |
| 4,000 | 5/16 | 0.00 / 0.04 / 6.09 / 93.87 | 42.296 | 9.676 | +0.359 | 20.767 |
| 4,000 | 3/8 | 0.05 / 0.93 / 11.48 / 87.54 | 47.052 | 12.723 | +0.209 | 28.087 |
| 48,925 | 1/10 | 0.00 / 0.00 / 0.00 / 100.00 | 692.665 | 19.928 | +15.976 | 15.976 |
| 48,925 | 1/4 | 0.00 / 0.00 / 0.19 / 99.81 | 1307.748 | 87.929 | +12.009 | 136.764 |
| 48,925 | 5/16 | 0.00 / 0.02 / 1.30 / 98.68 | 1480.172 | 121.389 | +7.543 | 201.177 |
| 48,925 | 3/8 | 0.03 / 0.56 / 8.85 / 90.56 | 1701.611 | 179.404 | +5.111 | 338.600 |
| 1,000,000 | 1/10 | 0.00 / 0.00 / 0.00 / 100.00 | 24828.456 | 280.618 | +13.083 | 186.705 |
| 1,000,000 | 1/4 | 0.00 / 0.00 / 0.01 / 99.99 | 41994.485 | 699.542 | +5.786 | 969.447 |
| 1,000,000 | 5/16 | 0.00 / 0.01 / 2.82 / 97.17 | 48917.929 | 1110.350 | +31.489 | 2104.814 |
| 1,000,000 | 3/8 | 0.09 / 0.75 / 13.36 / 85.81 | 55577.291 | 1870.376 | +31.888 | 4451.511 |

The Cauchy bound plus the actual main term clears 0.10 N/ln(N+1) in 84/84 cells, and fits the observed shell headroom in 84/84. The receipt gives every radicand and each signed allocation.

Square completion is an algebraic identity: ΣₕcₕF(h)=Σ_{a,m hit}(Σ_{s∣m}λₛ)². It fixes Σcₕ/h and the weighted row count. The size and sign of their difference also depend on the clipped physical addresses. For a=5·7·11 and level 3 on the head {2,3}, two one-address clips in the same 6! chart ending at 5005 and 5006 give R=1923/1925 and -2/1925. This refutes identical phase cancellation for all translated clips. The fixed sequence of square shells has additional structure, including the dyadic effect in §2.

### Centering at the first reachable quotient

The conventional main term He₃/h assigns positive mass even to a product with ah>U, whose first copy is beyond the physical shell. The FTDM grid identifies these products before constructing the forecast. Define eₕ(N)=Σ_{a∈A, ah≤U}1/a, M*=HΣcₕeₕ/h, Δ*ₕ=F(h)−Heₕ/h and R*=ΣcₕΔ*ₕ. Then M*+R*=M+R exactly. Only products with possible positive quotient k enter the new baseline. M* is a signed sum, so its magnitude and the error require their own estimates.

There is an all-index gain for the dyadically signed discrepancy of this clipped baseline. Uniformly for 1≤h≤(2X+1)³ᐟ⁴, one has |Σ_{X≤N≤2X} Δ*ₕ(N)| ≪ X²/(h ln X)+X/h. Indeed the extra constraint ah≤(N+1)²−1 cuts the admissible N interval for each a by a suffix. All remaining a are at most (2X+1)²/h. The exact square-boundary telescope in §2 now applies to every contributing product. Counting possible triples by fixing p₁,p₂ gives ≪X²/(h ln X) endpoint errors, and their reciprocal mass contributes ≪X/h. Thus the fixed-h dyadic discrepancy is o(X²/h) throughout the requested level range, including above θ=1/4. This repairs the systematic dead-product bias. Pointwise variation within the block and the new signed main term are still needed for an all-shell bound.

On N=1,000,000 at θ=3/8, the reachable main is 1036.271, its signed error is 32.964, and its grouped absolute error is 1857.732. The two exact sums agree with the original weighted physical count on all 84 cells. The reachable main plus its grouped bound clears the tenth on 84/84 cells.

### Actual squares and adversarial translated phases

For each of the twelve original shells, freeze its ordered middle products, source cutoff and Selberg coefficients. Replay the interval (L,L+H] by reading every earlier quotient copy in a common factorial envelope. The reachable main is M*=H·Σₕ[(cₕ/h)·Σ_{a≤(L+H)/h}1/a]. This moving cutoff is recomputed at each upper endpoint. The signed remainder equals the square-weighted physical count minus that main. The tight generic scan uses every nonzero shift from −64 to +64 and additionally ±210 and ±420 with the original width. The shift 30 preserves phases at 2,3,5, while 210 also preserves phase at 7. A second set of 64 signed shifts spans the same two-width displacement as the neighboring squares, avoiding dependence on short plateaus. All three read the same frozen waveform.

The square controls use roots N−2,N−1,N,N+1,N+2. For each neighboring root k we measure both width 2N and the native width 2k. The receipt gives the rebuilt y and z, the exact middle-alphabet and midpoint-partition comparisons, and the specific natural-width rows whose native y, middle alphabet and D all agree with the frozen chart. For periodic phase, let P be the product of the middle primes and the chart primes. For squarefree even P, a pair (L,H) is realized by a square shell modulo P exactly when H is even and 4L≡H² modulo P/2. On each odd prime, k=H/2 supplies the required root; at 2 choose root parity L. For odd P only the odd condition is required. The physical endpoints satisfy L=N² and U=N(N+2), so an odd prime divides U exactly on N≡0 or −2. These are simultaneous restrictions on both edges of the window.

| N | Base R* | Generic translations min / max | Native-width square min / max (frozen chart) | Generic positive / count | Natural square positive / count |
|---:|---:|---:|---:|---:|---:|
| 4,000 | +0.1764 | +0.0725 / +1.1764 | +0.1764 / +4.3490 | 132 / 132 | 5 / 5 |
| 10,000 | -1.1743 | -1.1760 / -1.1743 | -1.7611 / +2.3032 | 0 / 132 | 1 / 5 |
| 14,400 | -1.5878 | -1.5878 / -0.7406 | -1.5878 / +1.1837 | 0 / 132 | 3 / 5 |
| 32,768 | +3.5614 | +3.5614 / +4.5614 | -1.0151 / +6.0021 | 132 / 132 | 4 / 5 |
| 48,925 | +5.1405 | +5.1405 / +5.1814 | -3.7016 / +5.1405 | 132 / 132 | 3 / 5 |
| 50,000 | +4.9468 | +3.9411 / +4.9468 | -5.5600 / +4.9468 | 132 / 132 | 3 / 5 |
| 65,536 | +0.3422 | +0.3422 / +1.3422 | -4.0323 / +3.4841 | 132 / 132 | 3 / 5 |
| 100,000 | -0.9114 | -0.9126 / -0.9114 | -1.4727 / +7.3522 | 0 / 132 | 3 / 5 |
| 161,615 | -3.9737 | -4.9740 / -3.9737 | -3.9737 / +5.6428 | 0 / 132 | 2 / 5 |
| 250,000 | -6.3606 | -6.3609 / -5.4565 | -7.2421 / +12.7686 | 0 / 132 | 2 / 5 |
| 500,000 | -9.0078 | -10.4007 / -9.0078 | -25.0855 / +6.0055 | 0 / 132 | 1 / 5 |
| 1,000,000 | +32.9642 | +32.9257 / +32.9643 | -50.7267 / +32.9642 | 132 / 132 | 3 / 5 |

The next table compares absolute errors using exact rational inequalities. Each cell lists counts in the order smaller / equal / larger. The first column compares the actual square after and before reachable centering. Median comparisons use its 132 tight translates or the 64 wider translates spanning the natural neighbor displacement, as indicated. The last columns compare the two centerings on each translated sample and the natural-width squares. Medians average the two middle absolute values when needed.

| θ | Base recentered vs original | Base vs tight median, recentered | Base vs wider median, recentered | Base vs wider median, original | Tight recentered vs original | Wider recentered vs original | Natural squares recentered vs original |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/10 | 0 / 12 / 0 | 0 / 12 / 0 | 8 / 1 / 3 | 8 / 1 / 3 | 0 / 1584 / 0 | 0 / 768 / 0 | 0 / 60 / 0 |
| 1/8 | 0 / 12 / 0 | 0 / 12 / 0 | 8 / 0 / 4 | 8 / 0 / 4 | 0 / 1584 / 0 | 0 / 768 / 0 | 0 / 60 / 0 |
| 1/6 | 0 / 12 / 0 | 0 / 12 / 0 | 9 / 0 / 3 | 9 / 0 / 3 | 0 / 1584 / 0 | 0 / 768 / 0 | 0 / 60 / 0 |
| 1/5 | 0 / 12 / 0 | 0 / 12 / 0 | 9 / 0 / 3 | 9 / 0 / 3 | 0 / 1584 / 0 | 0 / 768 / 0 | 0 / 60 / 0 |
| 1/4 | 0 / 12 / 0 | 0 / 12 / 0 | 8 / 0 / 4 | 8 / 0 / 4 | 0 / 1584 / 0 | 0 / 768 / 0 | 0 / 60 / 0 |
| 5/16 | 8 / 0 / 4 | 0 / 12 / 0 | 6 / 0 / 6 | 6 / 0 / 6 | 1056 / 0 / 528 | 401 / 0 / 367 | 28 / 0 / 32 |
| 3/8 | 7 / 0 / 5 | 0 / 12 / 0 | 5 / 0 / 7 | 5 / 0 / 7 | 924 / 0 / 660 | 436 / 0 / 332 | 34 / 0 / 26 |

At θ=3/8 reachable centering strictly shrank the absolute base error on 7 of the twelve actual N, left 0 equal and enlarged 5. The actual square beat the tight translated median on 0 and tied on 12. Against the wider median it was strictly smaller on 5 and strictly larger on 7.

A matched control moves the lower endpoint by multiples of the largest head primorial K≤z, rounding each of the 64 wide shifts toward zero to the nearest such multiple. Both endpoints retain the true residues modulo K. At θ=3/8 the actual |R*| falls below / equals / exceeds the median of these matched clips on 5 / 0 / 7 shells. For the signed R* the corresponding counts are 8 / 0 / 4. The receipt stores the signed median and both extremes at all seven levels. For every active prime through z, #013 reconstructs the two edge residues on their factorial tile and independently checks the quadratic laws assigned to #124/#143, L≡s² and U≡s(s+2) for s=N mod p.

At N=4,000, taking the product of the nine middle primes as a common multiple makes all 84 triples hit the same y-clear integer in one fixed-width clip. A stronger CRT construction chooses t=1173 with −t a square modulo every middle prime, then restricts the root modulo every head prime so r²+t clears the head. The resulting lower endpoint is the genuine square r², with r=231144468983788663393090; the width remains 8,000. The common y-clear hit contributes exactly 84 and R* is strictly positive on all seven levels. These very large translated addresses use the frozen small chart and certify no native prime partner there.

The exhaustive control uses N=361, the single middle triple [13, 17, 19], D=3 and common period 25,194. Every lower residue at fixed width and every root residue at natural width is checked. On the latter, advancing the root by P preserves the discrepancy exactly because both endpoints shift by whole periods. A genuine rebuilt shell with k=394 contains 4199×37=155363, its cofactor 37 is prime, and its signed R*=19419/20995 is positive. Direct divisor floors give positive R* at all seven levels of this same native shell, including 6651911/7058519 at the largest.

| Exhaustive chart | Positive | Negative | Zero | Min R* | Max R* |
|---|---:|---:|---:|---:|---:|
| all_fixed_width | 2888 | 22306 | 0 | -76/1105 | 1029/1105 |
| lower_square_fixed_width | 2540 | 22654 | 0 | -76/1105 | 1029/1105 |
| joint_square_natural_width | 12597 | 12595 | 2 | -142746/104975 | 141486/104975 |

**Exact square-shell boundary formula.** Every d=ah is squarefree, because a uses distinct middle primes and h uses distinct head primes. Define T_d(k)=((k mod d)−(k² mod d))/d. The original floor error on the shell at k equals T_d(k+1)−T_d(k) exactly: the omitted square contributes 1{d divides (k+1)²}=1{d divides k+1}, the wrap of the linear residue. For reachable centering the same formula uses T*_d(k)=0 for k<⌊√d⌋ and T_d(k)−T_d(⌊√d⌋) thereafter. Thus consecutive errors for one modulus over any uninterrupted block of admissible indices sum to the difference of two boundary values, with absolute value <2. Once all terms are reachable, every full root period of a frozen chart has exactly zero total signed error. The full-period replay verifies this cancellation along with positive individual roots. Varying the weights or the carrier with k requires accounting for their changes.

Each packed local row contains two little-endian signed integers after base64 decoding and zlib decompression, in the listed field widths and window order. Divide the physical numerator by A_squared and the reachable-main numerator by common. Their difference recovers every signed R*. Positive residuals on true squares exclude a universal nonpositive-sign rule. These controls do not give a normalized upper envelope on the growing native charts.


### Adversarial square lowers with preserved small-prime phases at every scale

The large positive fixed-width residual has an all-index construction. Let K be any squarefree head modulus ≤z, and require the new root R≡N mod K. Choose offsets j≡1−N² mod K in [1,2N]. There are at least ⌊2N/K⌋≥z of them. Modulo any middle prime p the progression cycles through all residues. At least a quarter of its length has −j a quadratic residue: every full cycle contains (p+1)/2 such positions, and ⌊k/p⌋≥k/(2p) for k≥p. Averaging over j supplies one offset admitting square roots for at least one quarter of the middle sources. This uses the finite quadratic residue counts.

For each of the selected primes impose R²≡−j mod p. On the fixed head use R≡N, giving R²+j≡1 mod K. For every other head prime choose R≡0 when p does not divide j and R≡1 otherwise. Combine the residues inside the complete prime-product chart and lift the root by its period. The #013 grid then puts x=R²+j in the translated width 2N; x clears the full head and every triple of selected middle primes fires at x. All their divisor-square amplitudes equal one. Lift far enough that every chart modulus is reachable. For each level, R* is at least binom(number selected,3)−M. Elementary prime-count bounds from the factorial estimates give ≫√N/ln N middle sources, so the forced physical credit grows at least as fast as a positive multiple of N³ᐟ²/(ln N)³. This disproves any O(N/ln N) signed upper bound on all frozen-width square translates, even when the requested small-prime root phases are preserved.

At N=1,000,000 the construction preserves the actual root modulo 210, uses offset 749,721, and forces 83 of the 127 middle primes at one head-clear address. It gives 91,881 distinct triple incidences there. The exact lower bound in the receipt exceeds 90,843 at θ=3/8. The translated square uses width 2N. Its native shell would use width 2R and a new prime alphabet. In the original native shell, x≤N²+2N limits its middle factors to five with multiplicity for large N.

A second finite control fixes R≡N modulo the product of every prime through y. This preserves both edge residues and the entire head-strike sequence at every slot i. Among the offsets of already reconstructed Q witnesses, choose one admitting the most middle quadratic roots. Impose them, then reconstruct all occupied triple offsets of the translated clip on its own factorial grid. Each head divisor d is coprime to its middle triple a. Hence on a physical hit, d divides (R²+i)/a precisely when it divides N²+i. This gives the exact signed R* of the whole translated clip. The seeds exist on each of the twelve measured shells. The construction with arbitrary K≤z above also supplies an asymptotic statement without a seed.

On the N=1,000,000 chart this fixes all 41 head primes and selects 82 middle primes at offset 719,301. They contribute 88,560 triples at that slot. The full signed residual at θ=3/8 is approximately 88089.818990. The receipt retains its exact rational value, every occupied offset and the multiplicity at each one.

| N defining the chart | Head sources fixed | Native candidates | Middle sources forced | Triple credit | Full translated signed R* at θ=3/8 |
|---:|---:|---:|---:|---:|---:|
| 4000 | 9 | 2 | 5 | 10 | 9.41367 |
| 10000 | 12 | 1 | 6 | 20 | 18.17423 |
| 14400 | 12 | 9 | 13 | 286 | 278.79820 |
| 32768 | 16 | 19 | 17 | 680 | 665.17942 |
| 48925 | 17 | 23 | 21 | 1330 | 1306.36522 |
| 50000 | 17 | 42 | 22 | 1540 | 1516.23001 |
| 65536 | 19 | 47 | 25 | 2300 | 2266.53464 |
| 100000 | 22 | 60 | 28 | 3276 | 3235.60008 |
| 161615 | 25 | 105 | 37 | 7770 | 7693.55281 |
| 250000 | 28 | 171 | 43 | 12341 | 12217.38045 |
| 500000 | 34 | 327 | 59 | 32509 | 32301.41439 |
| 1000000 | 41 | 750 | 82 | 88560 | 88089.81899 |

**Every sufficiently large native index admits a large signed residual on a translated square with its entire head fixed.** Fix a chart level 0<θ≤3/8, write H=2N and set Z=⌊N⁷ᐟ¹⁶⌋. There are k≫Z/ln N middle primes p≤Z by the elementary factorial estimates and y=O((N+1)³ᐟ⁸). On the native offsets 1≤j≤H, let Iₚ(j) indicate that −j is a square residue modulo p, including zero. Its complete-period mean is ρₚ=(p+1)/(2p). For distinct p,q the product of the two centered indicators sums to zero in every complete pq period by counting the residue pairs. A partial period has absolute sum at most pq. Summing diagonal and off-diagonal terms gives

    Σⱼ (Σₚ(Iₚ(j)−ρₚ))² ≤ Hk + k(k−1)Z².

Since Σρₚ≥k/2, at most 16(H/k+Z²) slots have fewer than k/4 available middle roots. Call these the deficient offsets. This is O(N⁷ᐟ⁸+N⁹ᐟ¹⁶ ln N).

For the native address N²+j let A_D(j)=Σ_{d|N²+j}λ_d. Its total squared amplitude over all j is H/G(D)+O((Σ|λ_d|)²)=H/G(D)+O(D²). This follows by summing the two endpoint floors at the union of each divisor pair. Also |λ_d|≤1: in G(D), retain all products vt with v≤D/d, (v,d)=1 and t dividing the squarefree d. The weights sum to [d/φ(d)]G_d(D/d), the numerator of |λ_d|. Thus |A_D(j)|≤τ(N²+j). For every fixed ε>0, τ(x)≤Cε xᵋ follows directly from the exact prime depths: e+1≤2ᵉ≤pᵋᵉ for sufficiently large p, and for each of the finitely many smaller p the ratios (e+1)/pᵋᵉ are bounded. Taking ε=1/64 gives |A_D(j)|²≪N¹ᐟ¹⁶ throughout the native shell. The total squared amplitude on deficient offsets is O(N¹⁵ᐟ¹⁶+N⁵ᐟ⁸ ln N)=o(N/ln N). Since D²≤(N+1)³ᐟ⁴ and G(D)≍ln N, some nondeficient native offset has squared amplitude ≫1/ln N.

Preserve R≡N at every head prime and impose R²≡−j at all available middle primes from the band. Lift R through that factorial coset until every ah is reachable. At R²+j the amplitude squared for each of the resulting middle triples equals |A_D(j)|² by coprimality. The other slots have nonnegative weight. Subtracting the native main term H e₃/G(D)=O(N/ln N) gives a translated R*≫N²¹ᐟ¹⁶/(ln N)⁴ at this level. The choice of j may depend on θ. The proof allows a head strike at this offset if its Selberg amplitude is positive. Its control concerns width 2N, with both edges and every head slot at their native residues.

A positive proportion of native indices in each sufficiently large dyadic block admit fully head-clear offsets for this construction. The central-binomial lower bound gives ψ(t)≥(ln 2)t−O(ln t). WP1 gives ϑ(t)≤2t, and higher powers total O(√t ln t). Thus ϑ(4X²)−ϑ(X²)≫X². These primes lie in the X native shells with X≤N<2X and give ≫X²/ln X offsets. Across all these shells the deficient offsets total O(X¹⁵ᐟ⁸+X²⁵ᐟ¹⁶ ln X)=o(X²/ln X). Each shell has O(X/ln X) head-clear slots by its single head divisor-square bound at level ⌊N¹ᐟ⁴⌋. Summing shows that ≫X shells each have ≫X/ln X nondeficient offsets that were native primes. At any one the amplitude is one for every chart. A common CRT lift forces a fully head-clear B₃ contribution ≫N²¹ᐟ¹⁶/(ln N)³ at that slot and the same lower order for the translated R* at all seven levels. The translated root has different native width and cutoffs.

The receipt replays the centered second moment and the good and deficient squared-amplitude masses on all 12 source shells at all seven levels. Both estimates count physical integer slots.

### Holding the entire small-prime phase fixed

Set W₀ to the product of the primes through y and W₁ to the product of the middle primes. Fix a lower endpoint modulo W₀, including the actual residue N² mod W₀. Its H=2N slots contain a fixed set J of R head-clear positions. Run over the W₁ offsets L₀+tW₀. They form one complete set of middle phases inside the factorial grid, since W₀ and W₁ have disjoint prime sources and W₀W₁ divides z!. The test uses the original H, cutoffs, carrier and source roles at every such copy. A generic copy can have a different absolute address from the square shell that supplied the chart.

On each copy count all physical y-clear triple incidences F=Σ_{j∈J} binom(number of middle sources striking L+j,3). At L=N² this is B₃. The conditional mean over the full wave is exactly R e₃ because each triple fires on one copy per period a. At D=min(y,⌊(N+1)³ᐟ⁸⌋) the finite head divisor-square certificate gives R≤H/G(D)+(Σ|λ|)² uniformly in the fixed phase. The second term is ≤D². With c₀=(16/3)ln³(4/3)/6≈0.021163421112457, WP1 gives conditional mean ≤(c₀+o(1))N/ln(N+1) uniformly over every choice of head phase.

There is also a conditional variance bound for every phase of the entire head. Put eₖ=Σ1/(p₁⋯pₖ) over sorted distinct middle primes and T_A=Σ_{k=3}⁶ binom(k,3)binom(3,6−k)eₖ. For a single slot T_A is its exact second moment: a pair of triples fires once per period equal to their union product. For distinct slots i,j, triples a,b can coincide only when their shared prime product g divides i−j. Coprime triples contribute zero covariance. If g has k shared sources, summing the compatible joint probabilities for these sources costs at most e_{3−k}²/g. The absolute difference |i−j| is below H. If k₀ is the most distinct middle sources whose smallest product is below H, there are at most binom(k₀,k) such groups, each of product at least p₁⋯pₖ. Thus, with V₀=Σ_{k=1}^{min(3,k₀)}binom(k₀,k)e_{3−k}²/(p₁⋯pₖ),

    Var(F | head) ≤ R(T_A−e₃²) + R(R−1)V₀.

For sufficiently large N, k₀≤2, V₀=O(1/y), and T_A=O(1). Cantelli’s inequality now bounds the fraction of lifts exceeding any fixed c N/ln(N+1), c>c₀, by O_c(ln N/N+1/y), uniformly in the entire head phase. This is a bound on the number of exceptional physical copies. The one designated square copy has to be located among those copies. The small complete-wave control enumerates every lift and checks the second moment independently from compatible slot pairs.

Fix middle residues in ascending prime order, at each step choosing the actual square phase. After t exposures let Aₖ(t) count intersections of k exposed primes on J and let eⱼ(t) be the reciprocal elementary sums of the remaining primes. The exact conditional expectation after each choice is Eₜ=Σ_{k=0}³ Aₖ(t)e_{3−k}(t). Adding p advances E by Σ_{k=0}²[ΔA_{k+1}−Aₖ(t−1)/p]e_{2−k}(t). The square-grid calculation builds each intersection from its earlier cofactor clip. Grouping these three signed terms separately gives the following exact intermediate values. P₁ counts each single hit at p with the remaining two-prime harmonic mass and P₂ counts a pair ending at q with its remaining one-prime harmonic mass. The last difference B₃−P₂ is the measured placement of the third larger source.

| N | Head-clear slots | Full-wave mean | P₁ | P₂ | Actual B₃ | Conditional upper fraction at 0.10 |
|---:|---:|---:|---:|---:|---:|---:|
| 4000 | 1307 | 1.459 | 1.492 | 1.179 | 2 | 0.0595924 |
| 10000 | 2975 | 3.525 | 3.539 | 3.208 | 1 | 0.0352966 |
| 14400 | 4281 | 9.974 | 9.896 | 9.365 | 9 | 0.0734297 |
| 32768 | 8922 | 19.825 | 19.659 | 19.675 | 23 | 0.0410013 |
| 48925 | 13092 | 32.653 | 32.746 | 31.950 | 33 | 0.0454719 |
| 50000 | 13387 | 35.285 | 35.423 | 35.581 | 42 | 0.0487836 |
| 65536 | 16994 | 42.357 | 41.979 | 43.989 | 47 | 0.0374735 |
| 100000 | 24883 | 62.039 | 62.619 | 67.991 | 60 | 0.0298590 |
| 161615 | 38894 | 104.666 | 105.109 | 104.346 | 105 | 0.0263852 |
| 250000 | 58440 | 171.469 | 171.791 | 171.547 | 171 | 0.0270738 |
| 500000 | 111288 | 344.898 | 343.750 | 343.516 | 327 | 0.0204492 |
| 1000000 | 213296 | 718.018 | 717.957 | 728.268 | 764 | 0.0186135 |

P₁ also has a pointwise all-index upper bound. At each true middle prime p, its head-clear cofactor count is bounded by the singleton Selberg square with Dₚ=⌊√(N/p)/ℓ²⌋ as in WP4, with ℓ the factorial successor rung. Multiplication by the bounded tail e₂ preserves the o(N/ln N) floor error. WP1 bounds that tail uniformly by one half of (ln((1/2)/s)+O(1/ln N))² for s=ln p/ln N. The resulting upper coefficient is 2∫_{3/8}^{1/2}ln²((1/2)/s) ds/[s(1−s)], enclosed here in [0.0266122792544, 0.0266984886033]. The integrand decreases, so left and right endpoint sums on rational cells certify the enclosure. This gives a pointwise target directly on the physical first/second and second/third source increments. A uniform upper bound on B₃−P₁ with coefficient strictly below 0.10 minus this upper endpoint suffices for Q.

### A physical exclusion at the quadratic endpoints

Let b_max be the product of the two largest distinct middle primes and assume there are at least three. If an address x=uv in this shell has b_max<u,v≤y³, it contributes zero to B₃. Indeed a B₃ hit would make x and both arms y-clear. Each arm then has at most two prime factors with multiplicity, because three factors strictly above y would have product above y³. An arm containing two distinct middle primes would equal their product, at most b_max. Together the two arms can therefore contain at most two distinct middle primes. The definition of B₃ requires three. This also covers a prime square on either arm.

In particular b_max<N. Whenever N+2≤y³ the two physical addresses N(N+1) and N(N+2) are excluded. The lower square N² also has no middle triple: a squarefree triple dividing N² must divide N, and every middle triple exceeds N on this stage. On the upper endpoint a prime source strikes exactly when it divides N or N+2. The generator enumerates protected addresses by earlier factors b_max<u≤N with the shared factorial carry, deduplicates their physical products, and joins them to the triple wave. Their weighted amplitudes may be positive. Removing their exact square weights is a pointwise improvement of the B₃ majorant on every shell where they occur.

At N=1,000,000 the two-largest-distinct product is 988,027. This certifies 23,665 addresses; 434 weighted triple incidences there all fail the head test. The θ=3/8 credit is 8.55536, leaving an upper bound of 1060.67953. The receipt gives the credit at every one of the 84 shell-level cells. An all-index positive lower bound of normalized size for that credit is open.

## WP4. Three pair choices per prime quadruple

**Unconditional bound.** For the cardinality Q of prime quadruples in this shell, limsup Q(N)·log(N+1)/N ≤ C, with 0.56644169110320453740803 ≤ C ≤ 0.56644169110320458212554. This gives Q(N)≤(C+o(1)) N/log(N+1). It improves the earlier coefficient 16/3 and clears 0.689. The measured headroom T−D_true is a separate integer on each shell.

Each x=p₁p₂p₃m has exactly three distinct middle primes y<p₁<p₂<p₃≤z and one prime m>z. Each of its three unordered middle pairs b=pᵢpⱼ has complement v=x/b which is y-rough. Unique factorization gives exactly three physical (b,v) witnesses. At level D_b≤y, the optimal divisor square S(v)=(Σ_{d∣v}λ_d)² equals one on those witnesses. Consequently 3Q≤Σ_bΣ_{L/b<v≤U/b}S(v) for every N, including an empty carrier. This division by three applies to Q. A composite fourth factor of B₃ can carry additional middle primes and change its multiplicity.

Choose the factorial rung k!≤N+1<(k+1)! and put ℓ=k+1, D_b=max(1,⌊√(N/b)/ℓ²⌋), with a cap at y if necessary. The sum for each b equals 2N/(bG(D_b)) plus a floor discrepancy of absolute value ≤(Σ|λ_d|)²≤D_b². The harmonic radical grouping gives G(D)≥log(D+1). All chart primes are ≤y because b>N³ᐟ⁴ gives √(N/b)<N¹ᐟ⁸. Summing D_b² gives ≤#pairs+Nℓ⁻⁴Σ_b1/b. Elementary Chebyshev bounds #pairs=O(N/log²N) and the factorial estimate gives Σ_b1/b=O(1). Here log N≤ℓ log ℓ, ℓ→∞ and log ℓ=O(log log N), using k!≥2ᵏ⁻¹. Thus log N/ℓ⁴→0, (log ℓ)²/log N→0, and the accumulated floor errors are o(N/log N). The unthinned choice √(N/b) would only give O(N) by this error estimate.

On the fixed interior s+t≤1−δ, put s=log p/log N and t=log q/log N. Uniformly there, 1/log(D_b+1)≤(2+o(1))/((1−s−t)log N). Enlarge the middle-prime interval to (N³ᐟ⁸,√N]. The factorial estimate in WP1 gives Σ_{Nᵘ<p≤Nᵛ}1/p=log(v/u)+O(1/log N) for fixed 0<u<v from its summation identity and bounded error. A finite rectangular approximation and then refinement therefore replace each reciprocal prime measure by ds/s; boundaries and the diagonal have limiting mass zero. For the ordered pairs s<t the interior limsup is at most (4/3)∫ds dt/[st(1−s−t)].

The corner s+t→1 needs a separate estimate before δ tends to zero. Partition the primes by k=⌊log(√N/p)⌋, l=⌊log(√N/q)⌋. In a nonempty middle-prime bin the elementary prime-count upper bound gives Σ1/p=O(1/log N), uniformly. For k+l≤16 log ℓ use G≥1 in the main term 2N/(bG), and charge its floor discrepancy to the global error already proved. The normalized contribution is O((log ℓ)²/log N)+o(1). For k+l>16 log ℓ one has log(D_b+1)≥(k+l)/2−2 log ℓ≥(k+l)/4. Summing the resulting bound over at most k+l+1 bin pairs per diagonal up to δ log N+2 gives O(δ N/log N) before normalization. Taking N→∞ and then δ↓0 justifies the improper integral and the stated coefficient.

For a directed evaluation write x=4−8s and 4−8t=xw on the ordered triangle. The factors x and the Jacobian cancel at its narrow end. With Iⱼ=∫₀¹ wʲ/(1+w)dw, I₀=log 2 and Iⱼ=1/j−Iⱼ₋₁, the constant equals (2/3)Σ_{k≥0}4⁻ᵏ(I₀+⋯+I_k)/(k+1). After 36 terms the positive tail is at most (8/9)4⁻³⁶. The log of two is enclosed by the earlier rational log series.

For the requested ordered split take α=99/100 and K=⌊Nᵅ⌋. If its two smallest primes have b>K, then p₃>√b, hence a>b√b and m²(K+1)³<U², where U=N²+2N. This gives an exact finite source cutoff and exponent β=2−3α/2=103/200 asymptotically. On the low branch count all pair anchors b≤K, which covers each low witness at least once. On the high branch count prime anchors z<m≤flipcap and sift the earlier cofactor a in (L/m,U/m]. The same log thinning has total floor cost ≤O(Nᵝ+Nℓ⁻⁴ Σ1/m)=o(N/log N). Its high-branch coefficient is 4∫_0.5^β dt/[t(1−t)]=4 log(103/97), bounded above by 0.24007203890501197658. In the ordered low-pair integral omit the corner u+v<1−α, u=1/2−s, v=1/2−t. Its contribution is at least 16∫du dv/(u+v)=8(1−α). Thus the split coefficient is at most 3C−8(1−α)+4 log(103/97) < 1.859397112214625723. The pure source estimate used here on the full m-range up to N⁷ᐟ⁸ gives 4 log 7. The reduction below two uses the ordered split.

The physical experiment computes adaptive divisor squares independently on both branches, including the thinned choices. To read both cutoffs, write N² and N²+2N as wave·F+slot at the shared square-shell factorial anchor F; splitting F by each divisor and carrying the slot reconstructs both quotients and remainders. The #016 difference gives the exact cofactor list. For a pair anchor, every prime v is greater than D_b and has weight one. Its exact local count is a removable debit. A second clip retains a cofactor v only when it has an eligible middle divisor p₃ distinct from both anchored primes and v/p₃>z. Both clips keep every true witness, verified by a separate prime-source lookup. The table gives the measured upper bounds and the thinned triangle estimate. Each rational entry, its normalized value, and the branch ownership counts appear in the receipt.

| N | Q | B₃ | T−D_true | Q high | All-source | Ordered split | Split after prime debit / middle clip | All pairs / 3 | After prime debit / middle clip | Thinned main + error |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4000 | 2 | 2 | 319 | 0 | 1899.18 | 226.07 | 207.07 / 91.07 | 52.67 | 46.33 / 7.67 | 66.30 |
| 10000 | 1 | 1 | 759 | 0 | 4466.16 | 637.23 | 595.23 / 335.23 | 121.67 | 107.67 / 21.00 | 160.97 |
| 14400 | 9 | 9 | 1124 | 0 | 6209.88 | 923.47 | 837.47 / 339.47 | 247.67 | 219.00 / 53.00 | 348.59 |
| 32768 | 19 | 23 | 2284 | 0 | 13134.44 | 1977.87 | 1818.87 / 764.71 | 518.40 | 465.40 / 112.01 | 750.98 |
| 48925 | 23 | 33 | 3237 | 0 | 19317.09 | 3093.18 | 2859.18 / 1328.66 | 753.25 | 675.25 / 165.08 | 1175.46 |
| 50000 | 42 | 42 | 3265 | 0 | 19598.67 | 3229.12 | 2966.12 / 1357.32 | 799.67 | 712.00 / 175.40 | 1246.41 |
| 65536 | 47 | 47 | 4266 | 0 | 25087.03 | 4001.74 | 3669.74 / 1555.86 | 1026.96 | 915.96 / 210.67 | 1570.38 |
| 100000 | 60 | 60 | 6247 | 0 | 37321.78 | 5878.68 | 5370.68 / 2235.92 | 1550.05 | 1380.72 / 332.47 | 2381.80 |
| 161615 | 105 | 105 | 9738 | 0 | 59068.33 | 9660.47 | 8870.47 / 3873.91 | 2484.52 | 2220.52 / 547.00 | 3996.51 |
| 250000 | 171 | 171 | 14443 | 0 | 89506.27 | 14812.43 | 13577.43 / 5740.83 | 3911.97 | 3499.64 / 878.11 | 6480.81 |
| 500000 | 327 | 327 | 27409 | 0 | 173700.23 | 29530.11 | 27149.11 / 11798.39 | 7699.59 | 6904.25 / 1768.35 | 13252.83 |
| 1000000 | 750 | 764 | 51637 | 0 | 336961.60 | 58721.92 | 53949.92 / 23462.57 | 15389.46 | 13793.13 / 3590.35 | 27639.47 |

The 0.99 cut sent 0 true witnesses to the source-only arm on this ladder. The separate 7/8 control sent 402, each below its predicted source cap and measured source bound. The largest normalized middle-divisor-clipped pair upper was 0.0496025 at N=1000000.

To use the prime-debit or middle-divisor clip to reach 0.10, one sufficient bound would give a normalized credit exceeding C−0.10≈0.46644169 after the threefold division. These local credit counts provide no lower bound of that size for every N. The coefficient C bounds Q; an all-index shell-survival consequence also needs a lower bound for T−D_true or a pointwise joint comparison.

### One-dimensional pair integral and exact cube frontier

In C=(4/3)∫_{3/8<s<t<1/2}ds dt/[st(1−s−t)], integrate t first. The primitive is ln(t/(1−s−t))/(1−s); at t=1/2 the factor (1−2s) cancels exactly against 2(1/2−s). Thus C=(4/3)∫₃ᐟ₈¹ᐟ² ln(1/s)ds/[s(1−s)]=(4/3)∫₁⁵ᐟ³ ln(1+u)du/u, using u=1/s−1. An independent rational check puts u=(4+x)/3 and expands ln((7+x)/3)/(4+x) about x=0, integrating only even powers on [−1,1]. Its coefficients satisfy 4a₀=ln(7/3) and 4aⱼ+aⱼ₋₁=(−1)ʲ⁺¹/(j7ʲ). The absolute bound |aⱼ|≤4⁻ʲ follows by convolution with the geometric denominator. Degree 72 gives [0.56644169110320455252207788652188648, 0.56644169110320455252207788652188649] and intersects the earlier directed enclosure.

Let L=N², U=(N+1)²−1, and P be the first prime strictly above y. Whenever two middle primes exist, the stage is uncapped and y≥Y=(N+1)³ᐟ⁸. If b>N⁷ᐟ⁸ then bP³>U: indeed P≥Y+1, Y≤N for N≥2, and (P/Y)³≥(1+1/N)³>(1+1/N)⁷ᐟ⁸. More generally, the exact lower cutoff ensuring the entire upper cofactor range is below P³ is b≥⌊U/P³⌋+1. Equality bP³=U admits the cube at the inclusive endpoint. Replacing P by y gives the stronger, distinct sufficient condition b≥⌊U/y³⌋+1 for a literal bound v<y³; b≥⌈U/y³⌉ alone allows equality.

Even after imposing y-roughness the literal v<y³ implication fails. At N=635,156,196,643,505, y=355,697 and z=25,202,305, b=486,869·18,412,313 exceeds N⁷ᐟ⁸. The physical cofactor 45,002,911,000,193,891 clears every prime through y and exceeds y³ by 18. The receipt checks primality of both anchor factors, the integer eighth-power cut, the endpoint inequalities, and all 30,433 head primes.

For the useful factor-count conclusion, y-roughness and v<P³ give Ω(v)≤2. Prime squares above z remain possible. Since b≤z²≤N and bv>N², one has v>N≥z². Thus at most one middle prime can divide a rough v on this band. If it differs from both anchors, its complement exceeds z and is prime. The high oriented-winner count is exactly the number of y-clear copies less the z-clear copies and those with one middle strike repeating an anchor. This identity retains which pair was chosen; an individual Q may have zero to three high orientations. A known third eligible r extends the test to br>U/P², or to v/r<P² on an individual copy. The ordinary shell product a=br then forces a y-rough m=v/r to be prime, including on some of the historical LLL/LLH bands. Bounding how many physical copies hit those phases at each N is still necessary for an improved all-index coefficient.

| N | b lower cut, exponent / P³ | Raw high copies / Ω≥3 | High rough / z-clear / repeated anchor / wins | Wins at expanded P³ cut | More oriented wins using the third factor | Q certified by product cut in LLL/LLH |
|---:|---|---|---|---:|---:|---:|
| 4,000 | 1419 / 657 | 108 / 70 | 20 / 16 / 1 / 3 | 6 | 0 | 0 |
| 10,000 | 3163 / 1452 | 244 / 167 | 33 / 31 / 0 / 2 | 3 | 0 | 0 |
| 14,400 | 4351 / 3010 | 468 / 311 | 73 / 54 / 3 / 16 | 24 | 3 | 2 |
| 32,768 | 8934 / 5229 | 1086 / 754 | 143 / 106 / 4 / 33 | 51 | 6 | 9 |
| 48,925 | 12687 / 10547 | 1430 / 1004 | 163 / 122 / 2 / 39 | 46 | 17 | 13 |
| 50,000 | 12931 / 11015 | 1522 / 1063 | 213 / 145 / 1 / 67 | 78 | 27 | 15 |
| 65,536 | 16385 / 12001 | 2071 / 1446 | 286 / 201 / 4 / 81 | 104 | 25 | 17 |
| 100,000 | 23714 / 17490 | 3346 / 2426 | 395 / 302 / 4 / 89 | 129 | 39 | 22 |
| 161,615 | 36093 / 25352 | 5403 / 3847 | 650 / 476 / 4 / 170 | 236 | 64 | 37 |
| 250,000 | 52869 / 48262 | 8672 / 6298 | 1020 / 749 / 6 / 265 | 295 | 152 | 56 |
| 500,000 | 96962 / 75576 | 17503 / 12867 | 1923 / 1412 / 10 / 501 | 630 | 270 | 147 |
| 1,000,000 | 177828 / 168642 | 34873 / 25837 | 3760 / 2637 / 13 / 1110 | 1172 | 718 | 267 |

**Five-factor correction.** On a losing y-rough triple hit the quotient m is composite. With X=N+1 the shell product is below X², and each prime factor exceeds X³ᐟ⁸. Six factors are therefore impossible. Dividing the shell product by its four smallest factors puts the greatest factor below √X and hence at most z. Every loss consists of five middle primes counted with multiplicity. The quotient from any selection of three distinct primes exceeds z. If an address has d distinct factors, its fiber therefore contains exactly binom(d,3) triples; d=3,4,5 gives 1,4,10. Each of its pair anchors lies below the P³ cutoff.

Let Z₅ count physical shell addresses with five distinct middle primes. Then B₃−Q=10Z₅+R_rep, with 0≤R_rep≤4Σ_{y<p≤z}(⌊U/p²⌋−⌊L/p²⌋). Each repeated-source address supplies at most four triples and carries at least one middle square. The upper bound is O(N/(y ln y)+z/ln z)=o(N/ln N), by elementary prime counting and partial summation for Σ1/p². An all-shell B₃ upper can subtract the five-distinct physical credit once its pointwise lower bound is available. The separate singleton and pair budgets charge five-factor addresses according to their own weights.

| N | Addresses with 3 / 4 / 5 distinct factors | Five-distinct credit | Repeated credit / square bound |
|---:|---|---:|---|
| 4,000 | 0 / 0 / 0 | 0 | 0 / 172 |
| 10,000 | 0 / 0 / 0 | 0 | 0 / 292 |
| 14,400 | 0 / 0 / 0 | 0 | 0 / 480 |
| 32,768 | 0 / 1 / 0 | 0 | 4 / 692 |
| 48,925 | 0 / 0 / 1 | 10 | 0 / 976 |
| 50,000 | 0 / 0 / 0 | 0 | 0 / 1012 |
| 65,536 | 0 / 0 / 0 | 0 | 0 / 1128 |
| 100,000 | 0 / 0 / 0 | 0 | 0 / 1400 |
| 161,615 | 0 / 0 / 0 | 0 | 0 / 1908 |
| 250,000 | 0 / 0 / 0 | 0 | 0 / 2560 |
| 500,000 | 0 / 0 / 0 | 0 | 0 / 3856 |
| 1,000,000 | 0 / 1 / 1 | 10 | 4 / 6056 |

### An additional singleton anchor changes the pointwise bound

Allow a witness to use one middle prime p as an anchor. The cofactor lies in a physical interval of length 2N/p and is y-rough on every true quadruple. Selberg at Dₚ=max(1,⌊√(N/p)/ℓ²⌋), for the same factorial rung parameter ℓ, has support ≤y eventually, because the largest level exponent is (1−3/8)/2=5/16. At earlier indices one can cap the level at y. The summed floor error is O(π(z)+Nℓ⁻⁴ Σₚ1/p)=o(N/ln N) by WP1 and the elementary Chebyshev bound. The coefficient price per ds is therefore 4/[s(1−s)] on I=[a,b]=[3/8,1/2]. The empty anchor costs at least 4 at any level with subleading trivial floor error, and 16/3 when D≤y is enforced. Adding an empty anchor alone to the pair/source class cannot improve C: its cost exceeds C times its unit coverage.

Assign high status to s=ln p/ln(N+1)>c and let h=1/3 on that band and zero elsewhere. Replace each old pair weight by 1/3−(h(s)+h(t))/2. Summing over the three distinct middle primes and their three pairs gives exactly one on each Q, since each singleton occurs in two pairs. Weights stay nonnegative. Pairs in the low/low, low/high, high/high blocks have weights 1/3, 1/6, 0. In particular the active pair term is now separated from the singular corner s+t=1 by b−c. Source and empty weights are zero. This finite covering identity combined with WP1 and the thinned levels proves an all-index limsup bound for Q.

The old pair charge saved per unit singleton weight at s is half the integral of the pair density over its partner. It equals M₁(s)=2 ln[(b/a)(1−s−a)/(1−s−b)]/[s(1−s)]. Charging the cheaper option gives c=b−(b−a)/[(a/b)exp(2)−1]. Even the rational choice c=189/400 proves limsup Q(N)ln(N+1)/N ≤ the upper endpoint of [0.500088364646370, 0.500088364646371]. The same cubical chord accounting holds when several middle primes lie on a given side of the cut.

| High-singleton choice | Optimal or prescribed cut | Coefficient interval | Improvement over pair-only |
|---|---:|---|---|
| one_third | 0.4724778242 | 0.500088345055826, 0.500088345055827 | 0.066353346047378, 0.066353346047379 |
| two_thirds | 0.4879317078 | 0.504204532967818, 0.504204532967819 | 0.062237158135385, 0.062237158135386 |
| rational_189_over_400 | 0.4725 | 0.500088364646370, 0.500088364646371 | 0.066353326456834, 0.066353326456835 |

To test a larger singleton weight, keep the low/low pair fixed at 1/3. For any common high-band weight h≥0, the componentwise minimal remaining weights are max(0,1/3−h/2) on low/high and max(0,1/3−h) on high/high: check zero to three high primes. The cost is affine between h=0,1/3,2/3 and increases afterward. The h=2/3 cut minimizes its coefficient when (c/a)(1−c−a)/(1−2c)=exp(2). Both stationary points are strict minima by monotonicity of the displayed ratios. The table compares all breakpoints of this one-cut family. It makes no optimality claim over all singleton, pair and source weights.

For directed evaluation put d=b−c, x=(b−s)/d, η=d/(b−a), κ=4d². The saving at h=1/3 is (8d/3) times the integral on [0,1] of [ln(b(b−a)/(ad))−2−ln x+ln(1+ηx)]/(1−κx²). For h=2/3 add the same integral with b replaced by c in the constant and −ln x replaced by −ln(1+x). The geometric and alternating series use rational coefficients and explicit tail bounds. Threshold brackets use outward logarithms.

A limitation survives after adding these two choices. For independent uniform middle exponents, the singleton demand density is 3/(b−a)=24 against a price at least 16. Empty-anchor demand is 1. The earlier uniform-cube comparison therefore still forces normalized unrestricted budget ≥8/27, or ≥4/15 when exact prime v are subtracted on the pair arm. The much smaller logarithmic mean of the actual Q is compatible with this certificate obstruction.

### Physical singleton and pair certificates

At cut 189/400, the native integer comparison p⁴⁰⁰>(N+1)¹⁸⁹ assigns the high band before each cofactor read. The three active owner banks are low/low pairs at weight 2/6, low/high pairs at 1/6 and high singletons at 2/6. The table counts true incidences in those banks: twice the first count plus the second plus twice the third equals 6Q in every shell. The two triangle columns normalize the full main plus the absolute floor bound by N/log(N+1).

| N | High / low | Q | LL / LH / H incidences | Physical upper | Thinned upper | Physical / thinned normalized triangle |
|---:|---:|---:|---|---:|---:|---:|
| 4,000 | 3 / 6 | 2 | 4 / 2 / 1 | 79.031 | 179.667 | 0.22325 / 0.39145 |
| 10,000 | 4 / 9 | 1 | 1 / 2 / 1 | 174.957 | 410.667 | 0.22067 / 0.39794 |
| 14,400 | 6 / 12 | 9 | 16 / 10 / 6 | 323.786 | 779.000 | 0.29764 / 0.54225 |
| 32,768 | 10 / 16 | 19 | 31 / 22 / 15 | 700.799 | 1855.500 | 0.30699 / 0.61134 |
| 48,925 | 9 / 21 | 23 | 38 / 28 / 17 | 946.084 | 2401.667 | 0.29370 / 0.55354 |
| 50,000 | 10 / 21 | 42 | 70 / 52 / 30 | 1010.848 | 2618.667 | 0.30721 / 0.59070 |
| 65,536 | 12 / 23 | 47 | 81 / 52 / 34 | 1313.420 | 3479.333 | 0.30624 / 0.61149 |
| 100,000 | 15 / 28 | 60 | 117 / 56 / 35 | 1983.364 | 5325.333 | 0.30983 / 0.63548 |
| 161,615 | 18 / 36 | 105 | 205 / 104 / 58 | 3116.628 | 8392.167 | 0.31654 / 0.64665 |
| 250,000 | 24 / 43 | 171 | 289 / 194 / 127 | 4899.912 | 13915.833 | 0.33549 / 0.71592 |
| 500,000 | 32 / 60 | 327 | 633 / 320 / 188 | 9494.296 | 27352.500 | 0.34275 / 0.74189 |
| 1,000,000 | 44 / 83 | 750 | 1417 / 734 / 466 | 18575.367 | 55245.500 | 0.35832 / 0.78760 |

### Optimizing the divisor square on the physical shell

Let X have one row per physical triple hit and one column 1{d divides m} for each nonunit supported divisor d. Its exact Gram entries are F([d,e]); put b=Xᵀ1, B=XᵀX. With unit coefficient fixed at 1, the minimum physical square is F(1)−bᵀB⁺b, the squared length of the projection of 1 onto ker(Xᵀ). Equivalently it is the maximum of (1ᵀv)²/‖v‖² over nonzero v in that kernel, with value zero if the kernel is trivial. The estimator majorizes B₃ on every shell because every y-clear row has zero nonunit columns. Coefficients optimized on a shell need not satisfy |λ_d|≤1. The D² triangle for the continuum weights therefore requires a separate coefficient check if transferred.

Fraction-free symmetric Schur elimination computes the minimum exactly, including singular Gram matrices. A zero pivot in a positive-semidefinite Schur complement has a zero remaining column. The widest pooled chart also gives rational weights whose full normal equations and square were independently checked. Each class may choose its own weights, so its combined minimum is at most the pooled minimum. The JSON records 84 exact pooled minima, 336 class minima, and the ranks. The table shows the highest rung.

| N | B₃ | D-clear floor | Pooled minimum | Sum of four class minima |
|---:|---:|---:|---:|---:|
| 4,000 | 2 | 2 | 2.00000 | 2.00000 |
| 10,000 | 1 | 1 | 1.00000 | 1.00000 |
| 14,400 | 9 | 9 | 9.87880 | 9.33333 |
| 32,768 | 23 | 23 | 26.15216 | 23.37602 |
| 48,925 | 33 | 33 | 47.37656 | 41.40308 |
| 50,000 | 42 | 42 | 48.02635 | 44.65083 |
| 65,536 | 47 | 47 | 57.55177 | 52.18525 |
| 100,000 | 60 | 60 | 83.90469 | 76.01836 |
| 161,615 | 105 | 105 | 136.07392 | 124.06407 |
| 250,000 | 171 | 171 | 232.02764 | 218.93299 |
| 500,000 | 327 | 327 | 471.48358 | 453.96820 |
| 1,000,000 | 764 | 768 | 1060.47658 | 1031.43708 |

The pooled optimum beat the continuum choice in 77/84 cells; the class split improved it further in 71/84. The data establish these pointwise comparisons on the twelve listed shells.

Rows clearing all p≤D give the unavoidable lower floor C_D for any such linear chart. Splitting instead by the number k of prime-source hits realizes C_D exactly: use coefficient −1/k on all prime columns in each k>0 stratum and zero elsewhere. At D=⌊(N+1)³ᐟ⁸⌋ the interval (D,y] has at most one prime, y. A D-clear loss must have m=y·t with t prime, since m/y<y². For each x/y there are at most four choices of its three distinct middle prime factors. Thus 0≤C_D−B₃≤4(⌊U/y⌋−⌊L/y⌋)=O(N⁵ᐟ⁸), and the discrepancy is zero in LHH and HHH. The capped stage is empty. This controls the last source pointwise. An all-index upper estimate for C_D itself remains a placement question.


### What an ideal pair/source cover can certify

WP1 also determines the logarithmic average of the actual prime quadruples. Put X≤N≤X² and weight each shell count by 1/N². On each hit n replace 1/N² by 1/n: the change is O(1/N³) per hit and Q(N)≤2N, so the total difference is o(1). Each such n has a single shell and a unique ordered decomposition p₁<p₂<p₃<m, with the first three middle primes and the fourth above z. Conversely a squarefree quadruple satisfying these shell inequalities gives one hit. Endpoints that are perfect squares are automatically excluded.

Use αᵢ=ln pᵢ/ln X and t=(Σαᵢ)/2. The polynomial-sized shell range gives 1≤t≤2 in the limit. The limiting region has 3t/8<α₁<α₂<α₃<t/2 and α₄>t/2. All exponents stay in a fixed compact subset of (0,∞). The estimate y≤256(N+1)³ᐟ⁸, the square cutoff, and the shell width change the limiting hyperplanes by O(1/ln X). By WP1 the reciprocal-prime product measure tends to ∏dαᵢ/αᵢ on every fixed box. Inner and outer box approximations handle the boundary hyperplanes, including all repeated-prime diagonals. This proof does not require primes in short physical intervals.

Write αᵢ=t sᵢ for i≤3 and α₄=t(2−s₁−s₂−s₃). The absolute Jacobian is 2t³. After integrating dt/t and symmetrizing the three ordered middle exponents, the limit of (Σ Q(N)/N²)/ln 2 is C_Q=(1/3)∫_{[3/8,1/2]³} ds₁ds₂ds₃/[s₁s₂s₃(2−s₁−s₂−s₃)]. The two rational series enclose C_Q in [0.0114890031061850789623262849, 0.0114890031061850789623262850]. For the first, expand 1/(2−Σsᵢ) geometrically, convolving H₀=ln(4/3) and Hⱼ=[(1/2)ʲ−(3/8)ʲ]/j twice with binomial coefficients. The maximum geometric ratio is 3/4. Recentring each coordinate at 3/8 gives ratio 3/7 and Hⱼ=(1/8)ʲ/j−(3/8)Hⱼ₋₁. The two tail bounds and their independent enclosures are in the receipt.

Equivalently C_Q is the limiting average of Q(N)ln(N+1)/N under weights 1/[N ln(N+1)] on X≤N≤X². Markov’s inequality bounds the limiting upper fraction of this weight at or above 0.10 by 0.114890031061850789623263. This still permits exceptional shells.

There is a lower bound on the cost of an entire class of positive majorants. Let f(s,u)≥0 pay for each of the three unordered middle pairs, and g(γ)≥0 pay for the prime source, where γ=2−s−u−v. Assume the weights are bounded, fixed functions of the exponents with discontinuity sets of measure zero and that Σ_pairs f+g≥1 on the admissible continuum of triples. The budget here is the sum of the one-dimensional, unrestricted Selberg main terms with o(N/ln N) total error. It includes choosing complementary regions or assigning fractional weights. Signed corrections that exploit additional composite placement are outside this cost comparison.

At the largest pair level √(N/b) the limiting normalized pair-cost density is 4/[su(1−s−u)] with respect to ds du on s<u. The source-cost density is 4/[γ(1−γ)]. These follow from the physical length 2N/b or 2N/m, WP1 reciprocal mass, and G(D)/ln D→1 from the elementary radical-fiber calculation in Run 32. Smaller levels only increase the main charge. On compact interiors the densities follow directly; nonnegativity lets one exhaust the interior for a lower bound, even if the full corner integral is not known.

In the pair-only class (g=0), the WP4 coefficient C≈0.56644169 is exactly optimal. Extend f symmetrically to the square. Fix 0<x<1 and draw three independent exponents from the probability law proportional to x⁻ˢ ds/s. Their summed pair coverage is at least one, so the expectation of each identically distributed pair weight is at least 1/3. Multiply by the squared normalizing mass and integrate over x. Since ∫₀¹ x⁻ˢx⁻ᵘ dx=1/(1−s−u) away from the null corner, Tonelli yields the WP4 pair-cost inequality with equality for f≡1/3. The uncovered corner is integrable as shown in WP4. The same proof works after subtracting the logarithmic mean of all prime v: multiply the x integral by the positive weight 1−x/2. Its kernel is 1/(1−s−u)−1/[2(2−s−u)], matching the exact debit calculated below. Thus the constant one-third pair cover also minimizes this prime-subtracted average; the optimal retained pair-only cost is at least 9C/10.

When a source weight g is available, draw three independent uniform coordinates on [3/8,1/2] of width w=1/8. The combined demand density of the three unordered pairs is 6/w²=384 on the ordered triangle; the source demand density is at most 1/w=8 by convolution. Meanwhile su(1−s−u) is maximized at s=u=3/8, since both partial derivatives are negative on this square. Thus the corresponding pair and source cost densities are at least 1024/9 and 16. Integrating the cover constraint forces ideal normalized budget ≥min((1024/9)/384,16/8)=8/27.

Even exact subtraction of every prime v from the pair sift leaves a barrier. Repeating the logarithmic-shell average for the three primes p,q,v uses α=t(s,u,2−s−u), with absolute Jacobian 2t² and s<u. The normalized prime subtraction density is exactly 2/[su(2−s−u)]. Its ratio to the pair charge is (1−s−u)/[2(2−s−u)]≤1/10. The prime subtraction is integrable up to the boundary. The averaged remaining budget is therefore at least min((9/10)(1024/9)/384,16/8)=4/15.

In fact adding the source arm to these positive, independently priced exponents leaves the optimum unchanged. Here is a dual measure with exactly the requisite pair charges. Set I=[a,b]=[3/8,1/2], w=b−a and Z(r)=∫ᴵ exp(rs)ds/s. Mix triples of independent samples with law exp(rs)ds/[sZ(r)] against the finite measure (2/3)exp(−r)Z(r)² dr on r>0. The total mass is C. For a symmetric pair weight f, summing the three expectations cancels Z(r)²; folding the resulting square onto s<u gives exactly the pair density 4/[su(1−s−u)]. All integrations use nonnegative integrands.

The source marginal at γ=b+d, 0<d<3w, is (2/3)A(d)∫₀^∞ exp(r(1−γ))dr/Z(r). Here A(d)=∫ ds du/[su(2−γ−s−u)] over s,u,2−γ−s−u∈I. The three deficits from b sum to d, so the projected integration region has area at most d²/2 and A(d)≤a⁻³d²/2. Also Z(r)≥exp(rb)(1−exp(−rw))/(br). Expanding the last denominator geometrically and integrating the positive terms r exp(−r(d+jw)) bounds the marginal by (256/81)d² Σ_{j≥0}(d+jw)⁻². The sum is at most d⁻²+1/(wd) by the integral test. Thus the marginal density is at most (256/81)(1+d/w)≤1024/81<16. The endpoints have zero mass. This is below the available source-charge density 4/[γ(1−γ)] everywhere.

Integrating the coverage inequality against this dual gives total pair-plus-source cost ≥C. The choice f=1/3 and g=0 attains equality in the ideal budget. After exact prime subtraction, multiply the mixture measure by 1−exp(−r)/2. This decreases its source marginal and reproduces the prime-subtracted pair density. The optimal resulting averaged cost is exactly C′=C−(1/3)∫_{I²}ds du/[su(2−s−u)]≥9C/10>0.50. Both optima concern fixed exponent weights and the independent, unrestricted pair/source charges above. A physical middle-divisor clip or a new signed estimate can alter these charges. The logarithmic mean of the actual Q is the much smaller constant C_Q computed above.


### One prime source and three middle-coordinate divisor squares

The N=4000 control counted 12 ordered true hits, giving Q=2, and independently expanded the three exact divisor squares on every chart. The physical majorant S=140688743397/11602906250, its volume main lies in [11.71930239330351949381537329, 11.71930239404093293691863385], and R lies in [0.40599969542479897830734671, 0.40599969616221242141060727]. For the finite volume replay at fixed m, a lower-corner product P contributes zero at t≤mP; above it the primitive is (t/m)(1−log(t/(mP))+log²(t/(mP))/2)−P. The eight signed corners give the box primitive, evaluated at both shell endpoints using outward rational log bounds.

The factorial #013 fold reconstructs a true ordered copy with middle arms [29, 41, 43] and prime source m=313, at shell remainder 5249<8000. The ledger contains 71 fibers classified by their three Exact Species and repeated-prime status. In two clipped charts the integer quotient counts give opposite discrepancies: F(3, 6, 30)=1 with Δ≥0.618003061474121597437, and F(2, 6, 30)=0 with Δ≤-0.278372196227134509580.

The main term of a different majorant has coefficient 8C_Q in [0.091912024849480631698610279, 0.09191202484948063169861028]. Its signed remainder has a positive budget of 0.00808797515051936830138972 in units N/log(N+1). This is a sufficient condition for the requested pointwise result. The uniform remainder inequality is open.

Keep m>z as an actual earlier prime. Partition (y,z] into successive multiplicative charts (a,b] with b=min(2a,z). For each arm i use the full earlier-prime Selberg square at Dᵢ=⌊√aᵢ⌋≤y, where the inequality holds for sufficiently large N; one may cap at y at every N. In the ordered cube let F_box(h₁,h₂,h₃) count integer (m,u,v,w) with L<muvw≤U and h₁∣u, h₂∣v, h₃∣w on their actual charts. Let V_box be the sum over the same primes m of the ordinary three-variable Euclidean volume of that region in these charts. Write H=h₁h₂h₃. Put S=(1/6)Σ_box Σ_h (∏c_(i,hᵢ)) F_box(h), M=(1/6)Σ_box V_box/∏G(Dᵢ), and R=S−M. Equivalently use F_box(h)−V_box/H in the sum for R. Each true witness contributes exactly six unit-weight ordered hits, and all other divisor squares are nonnegative, so Q≤S=M+R for every shell.

Here the main coefficient is pointwise in N. For t∈[L,U] integrate du/u and dv/v and sum 1/m over actual source primes, putting w=t/(muv). This is the exact real volume by the substitution t=muvw. In exponent coordinates s=log u/log N and its analogues, G(Dᵢ)/log N→sᵢ/2 uniformly in all nonempty charts, by the elementary radical-fiber convolution. Dyadic chart edges change log u by O(1); their level approximation is uniform. WP1 replaces only the source prime measure by dγ/γ on a compact exponent interval. The remaining domain converges to 3/8<s₁,s₂,s₃<1/2 and γ=2−Σsᵢ>1/2. Its finitely many boundary planes have zero limiting volume, including repeated-coordinate diagonals. With the ordered factor 1/6, thickness 2N, and the three inverse G terms one gets (8/3)∫ds₁ ds₂ ds₃/[s₁s₂s₃γ]=8C_Q. Therefore limsup R·log(N+1)/N strictly below the reported slack suffices. For Dᵢ near aᵢ^κ in fixed power charts the main coefficient is C_Q/κ³. It is below 0.10 at κ=0.49 and above at κ=0.485.

A direct absolute-value proof fails even after summing the prime anchor. For this test take a single fixed exponent box with u,v,w in (N^.410,N^.420], (N^.430,N^.440], (N^.455,N^.465]. The min-to-max source exponent is around .675–.705. Restricting m to a compact interior subband still leaves a positive-area plane section. The unsieved volume is therefore comparable to N(log N)² by WP1. At κ=.49 or 1/2 choose hᵢ as a product of two different primes in the respective exponent bands (.190,.195), (.202,.205), (.214,.218). These primes lie strictly between √Dᵢ and Dᵢ uniformly on all the corresponding dyadic charts, and each hᵢ>Dᵢ. Thus c_(i,hᵢ)=2λₗλᵣ is positive and bounded away from zero by the WP2 coefficient estimate. Each modulus family has positive reciprocal mass by WP1. Every such H≥N^1.212, so V_box/H<1/2 eventually, also on each dyadic subchart. Integrality gives |F_box−V_box/H|≥V_box/H. Summing the absolute contributions over those moduli and all the subcharts proves a pointwise lower bound of order N(log N)². End charts may be intersected with the displayed power box, or discarded: retaining the dyadic charts contained in its interior retains a fixed positive portion of the stated volume. This result concerns absolute Cartesian pooling before any cancellation across modulus tuples.

At the opposite extreme consider designs with at most one true prime anchor, here meaning exactly one exact coordinate and three unrestricted, independent Selberg volume charges. Allow any choice of true coordinate and any exponent levels dᵢ=log Dᵢ/log N with Σdᵢ≤1/2 pointwise, which keeps the upper joint modulus budget at most N. Relative to the four-prime volume density, the cost factor is the product of the three sifted exponents divided by ∏dᵢ. Their product is ≥s₁s₂s₃, and AM–GM gives ∏dᵢ≤1/216. Thus the ideal cost is ≥72∫ds₁ds₂ds₃/γ ≥9/44 by Jensen on the exponent cube. The exact volume optimum lies in [0.20627340846732201994, 0.20627340846732908559]. It is attained at the volume level by anchoring m and taking all dᵢ=1/6. For H(x)=x² log(x)/2−3x²/4 use H‴(x)=1/x and its third forward difference from 1/2 with step 1/8. This optimum concerns unrestricted volume charges, and gives no upper bound on Q without an error estimate.


## Lean promotion and closure condition

The cleanest v2.9.0 package uses the rational 189/400 cut. Split the three distinct middle primes at the integral condition p⁴⁰⁰>(N+1)¹⁸⁹, evaluable by the product recurrence. Give a high singleton two sixths, a low–low pair two sixths, a low–high pair one sixth, and a high–high pair zero. For zero through three high primes the total is six sixths on every witness. The upper bound on each occupied cofactor interval follows from its #013 quotient difference and the square of the #016 divisor pulses. Thin the owner level by the square of the actual factorial successor rung, keep prime support ≤y, and add the absolute per-owner floor errors. This gives an integer/rational finite theorem suitable for independent Lean replay. WP1 then controls the growing sum of these finite bounds. The contributing pairs satisfy s+t<1 with a fixed positive margin, and the elementary integral gives the rational-cut upper coefficient. Optimizing the cut only affects the last digits.

The main coefficient has an actual limit at a fixed positive θ. With the absolutely summable b of §2, G(D)=Σ_{u≤D}b(u)H_{⌊D/u⌋}, where H is the harmonic sum. Divide by ln D and apply dominated convergence, using H_{⌊D/u⌋}≤1+ln D. The product of the local sums of b equals one, so G(D)/ln D→1. Together with §1 this gives lim M·ln(N+1)/N=(2/θ)C_elem.

For the signed route take D=⌊(N+1)³ᐟ⁸⌋ on uncapped shells. It suffices to prove limsup R_rev(N,D)·ln(N+1)/N strictly below 0.10−(16/3)ln³(4/3)/6, approximately 0.07883658. The obstruction proved in §2 starts above θ=1/4. At θ=1/4 the available signed budget is approximately 0.06825487. On any individual shell a sufficient comparison is H e₃/G+R_rev<T−D_true. A universal normalized Q coefficient by itself gives shell survival only with a matching headroom estimate and coverage of the finite initial indices.

## Research gates

| Proposition | Status |
|---|---|
| R33-POS-FACTORIAL-E3-AND-WEAK-PRIME-MEASURE | proved |
| R33-POS-ALL-SEVEN-MAIN-COEFFICIENTS-BELOW-TENTH | proved |
| R33-POS-GROUPED-LIMSUP-ABOVE-QUARTER | proved |
| R33-GUARD-GROUPED-POINTWISE-CRITICAL-EXPONENT-AT-OR-BELOW-QUARTER | open |
| R33-POS-DYADIC-SIGNED-TELESCOPING-THROUGH-QUARTER | proved |
| R33-POS-FIRST-REACHABLE-QUOTIENT-CLIPPED-DYADIC-BOUND-ALL-LEVELS | proved |
| R33-GUARD-MOBIUS-IDENTICAL-CANCELLATION-ON-TRANSLATE | counterexample |
| R33-POS-CAUCHY-ABSOLUTE-PLUS-MAIN-BELOW-TENTH-ON-GRID | passes on ladder |
| R33-POS-CAUCHY-ABSOLUTE-PLUS-MAIN-FITS-HEADROOM-ON-GRID | passes on ladder |
| R33-POS-PAIR-COEFFICIENT-BELOW-POINT-689 | proved |
| R33-POS-SINGLETON-PAIR-FINITE-SIXTHS-BELOW-POINT-501 | proved |
| R33-POS-ROUGH-HIGH-COFACTOR-EXACT-CUBE-FRONTIER | proved |
| R33-GUARD-RAW-Y-CUBE-FROM-EXPONENT-CUT | physical counterexample |
| R33-GUARD-CENTERED-INDIVIDUAL-SQUARE-MAGNITUDE-ALWAYS-SMALLER | finite counterexamples |
| R33-GUARD-ALL-FROZEN-SQUARE-LOWER-SIGNED-UPPER | adversarial counterexample family |
| R33-POS-FULL-HEAD-FIXED-WIDTH-SQUARE-ADVERSARY-AT-EACH-INDEX | proved |
| R33-POS-ALL-HEAD-PHASES-EXCEPTIONAL-FRACTION-VANISHES | proved |
| R33-GUARD-UNIFORM-NATIVE-SQUARE-SIGN-NONPOSITIVE | native counterexample |
| R33-POS-UNIFORM-DIAGONAL-VOID-ON-ROUGH-TRIPLES | proved |
| R33-GUARD-THREE-ARM-CARTESIAN-SIGNED-REMAINDER | open |
| R33-POS-ORDERED-PAIR-SOURCE-SPLIT-BELOW-TWO | proved |
| R33-POS-LOGARITHMIC-SHELL-MEAN-OF-Q | proved |
| R33-GUARD-POSITIVE-PAIR-SOURCE-COVER-BELOW-TENTH | excluded within stated weight class |
| R33-GUARD-SIGNED-UNIFORM-TENTH | open |
| R33-GUARD-UNIFORM-SHELL-HEADROOM | open |

## Reproduction

Tier C paper derivations and computational receipts. Prospective 5b6cf9eafdf3806b3dfe1a2b1df0585d17b24121331f91efe293550256d16dec. Canonical results 3bc552a680ee7adabea6f58aa7d6dc13079ebbf0bf87d6657acd08029f84b257. Full JSON 1fee171847e46539cfbbedeaca75dca854cf0f56d5ae0f48264ecccb9c8dcd11. [Reproduction manifest](MANIFEST_R33.md)
