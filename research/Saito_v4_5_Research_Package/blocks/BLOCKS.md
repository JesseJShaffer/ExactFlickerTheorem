# Ordered species debit, optimal finite balance search, and fixed-ratio block bounds

## Ordered species debit

For a block of shell indices X ≤ N < ⌊cX⌋ put x=X² and λ=c². The audited v3 density-two argument implies that a **fixed**, centered factorial bank of physical error e bounds the limiting lower and upper log-prime mass of this block, in units of x, by

    L = λ−1−(λ+1)e,      U = λ−1+(λ+1)e.

The same U applies uniformly to the last-prime interval (x/a,λx/a] from the native smaller-prime product a. The relevant x/a grows at least as a fixed positive power of x. Following the kernel's exact species multiplicities, the block's signed count is the sum of P_N−R_N−2F_N−Q_N. Repeated noncubes R_N sum to O(X^(5/3))=o(x/log x). Ordered distinct fourth-root-clear triprimes contribute a limsup of at most UI in units of x/log x. The three ordered middle factors of Q_N contribute at most UJ in the same units. The explicit block debit factor is 2I+J, with

    I = ∫₁² (log u)/(1+u) du,
    J = (1/6) ∫_[3/16,1/4]³ dα dβ dγ / [αβγ(1−α−β−γ)].

This distinction matters for HQ's proposed substitution. The broad prefix constants enter the last-prime coefficient U. The integration measures for the smaller primes come from the elementary reciprocal identity Σ_{xᵃ<p≤xᵇ}1/p=log(b/a)+O_{a,b}(1/log x), already with leading coefficient one. Replacing the prefix enclosure improves L and U; multiplying I or J by a putative new-to-old prefix ratio a second time would apply the same saving twice. We can sharpen the actual absolute debit factor by evaluating the native integrals more accurately. [Native ordered-species argument](https://docs.google.com/document/d/18zyo0MxnsUN4mK7S9CZFLMs_moRVudcz/edit) · [Native checker](https://drive.google.com/file/d/1nSoxxAainQY1GohebYhFNyPT58euofZP/view)

For I, substitute v=(u−1)/(u+1). Expand the resulting integrand 2 atanh(v)/(1−v) on [0,1/3]. Retain terms through degree 33. The remaining integral is at most 3(1/3)^35. For J put u=16α−3, v=16β−3, w=16γ−3, each in [0,1]. The reciprocal factor becomes 16/(7−u−v−w). Expand it in (u+v+w)/7 through degree 33. The moments against du/(3+u) satisfy m₀=log(4/3) and m_j=1/j−3m_{j−1}. Each cubic-product moment uses exact multinomial coefficients. The positive tail is at most (16/42)m₀³(3/7)^34/(1−3/7). Using directed rational endpoints yields

    0.3059303570 ≤ 2I+J ≤ 0.3059303571.

Use η=0.3059303571 as an upper coefficient. At the *old* norm alone, this certifies c=1.00189 for strict native surplus. At c=1.00190 it increases the guaranteed strict surplus fraction above 0.0960%. Subsequent gains below use a new norm certificate in addition.

## A Fourier bound on the unswept tail with no prime distribution input

Let b₁=1, Σ b_d/d=0, and b_d=0 outside a finite set of positive divisors. Write w(j)=Σ b_d⌊j/d⌋ and r(j)=1−w(j). The quantity to minimize is

    e = Σ_{j≥1} |r(j)| / [j(j+1)].

Let h=r−mean(r). Centering gives mean(r)=1+Σ b_d/2. If all active divisors are ≤D₀, h is a finite Fourier sum over nonzero rational frequencies with reduced denominators ≤D₀. Distinct frequencies on the circle have separation at least δ=1/D₀². Write σ² for the complete-period variance, or equivalently the sum of the squared moduli of the Fourier coefficients with distinct frequencies.

For every starting integer a and length K, finite duality gives

    Σ_{j=a}^{a+K−1} |h(j)|² ≤ (D₀²+8K) σ².                  (1)

Here is a proof avoiding a computational period sweep. Center the K integer frequencies of a dual trigonometric polynomial P on zero by multiplying by a unit-modulus phase. Absolute values agree before and after centering, and the integral of |P′|² is at most π²(K−1)² times the integral of |P|² by orthogonality. On disjoint circular intervals of length δ about the separated sample points, the value of |P|² at each center is at most the interval average plus the integrated absolute derivative on that interval. Summation and Cauchy–Schwarz give Σ|P(center)|² ≤ (δ⁻¹+2π(K−1))∫|P|². Adjoint matrix duality transfers this inequality to h on a block of K consecutive integers, giving (1).

Let t_j=1/[j(j+1)]. Abel summation of (1) over j≥J produces an upper bound σ²(D₀²/[J(J+1)] + 8/J) for Σ t_j|h(j)|². Indeed Σ_{m≥J}(t_m−t_{m+1})=t_J and Σ_{m≥J}(m−J+1)(t_m−t_{m+1})=1/J. Cauchy–Schwarz and Σ_{j≥J}t_j=1/J give the absolute tail certificate

    Σ_{j≥J} |r(j)|/[j(j+1)] ≤ (|mean(r)| + σ √(8+D₀²/(J+1))) / J.    (2)

We also take the minimum with the pointwise-centered v3 bound and a split version of (2). In the split version the distinct balance sawteeth are bounded by half their absolute coefficient sum, while (2) is applied to the centered head alone with D₀=q−1. This avoids paying for the largest balance denominator in every Fourier mode.

For the truncated Möbius head, the covariance of the centered residue functions j↦{j/d} and j↦{j/e} is (gcd(d,e)²−1)/(12de). To see it, condition on j mod gcd(d,e). The two higher residues are conditionally independent by CRT, and both conditional means are affine in the shared residue with slopes 1/d and 1/e. Its variance is (gcd(d,e)²−1)/12. Using Σ_{f|g} J₂(f)=g² gives

    σ_head² = (1/12) Σ_{2≤f<q} J₂(f) [Σ_{f|d, d<q} μ(d)/d]²
            ≤ (1/12) Σ_{2≤f<q} [Σ_{fk<q} μ(fk)/k]².

The program takes rational upper endpoints of this last finite sum without any 19# or larger primorial sweep. Each balancing term has standard deviation ≤|b_s|/√12. Minkowski supplies a valid full-bank σ upper bound. Formula (1) uses discrete rational frequencies of a finite factorial bank. It calls for neither the prime number theorem nor distributional estimates for primes.

## Bank definition and optimization

Let p be the prime immediately below the chosen prime q. Retain b_d=μ(d) at every d<q. For four even squarefree balancing divisors s_i strictly between q and 2p inclusive, choose nonnegative rational weights t_i with Σt_i=1 and let

    b_(s_i) = −t_i s_i Σ_{d<q} μ(d)/d.

All other coefficients vanish. Every s_i divides p#, because its even cofactor decomposition puts every prime factor at most p. Each support is centered and the initial heights match the exact Möbius pins. A zero t_i removes that balance. The divisors are the first valid indices at or above q+1, ceil(9q/8), ceil(5q/4), ceil(11q/8), taken in strict order. All finite-prime horizons derive from the specified bank; no validation library or fixed highest prime is used.

The physical front is summed at every j from q to J−1. All coefficient approximations use outward integer ticks, independently of j. Dividing each bin's sum by its left or right denominator gives certified upper and lower sums. Lower front bounds also bound the entire nonnegative norm from below. At q=2003 the initial search tests every one of the 35 quarter-simplex choices t_i∈{0,¼,½,¾,1} summing to one. A finer sweep with resolution 8192 and J=32,048,000 resolves the candidates still capable of minimizing the **true infinite norm**. If the best upper endpoint is below the lower endpoint of every other candidate, it is a proved grid minimizer. This search does not optimize over all rational coefficients, over other balancing divisors, or over all possible sparse heads. The larger heads test equal weights on initial supports of size 1, 2, 3, 4.

At q=2003, p=1999 and (s₁,s₂,s₃,s₄)=(2006,2258,2506,2758). The certified grid minimizer is (¼,½,0,¼). Its entire infinite norm is at most **0.003416482187656**, and every other grid point has norm at least **0.003419314031342**. Only five of the 35 candidates needed the fine comparison. Thus a three-balance design beats every single-balance option on this specified grid, even allowing for the unswept infinite tail. The result uses the harmonic weights 1/[j(j+1)] for each physical cell.

At q=1,000,003, p=999,983, front cutoff J=200,000,000, use the balancing divisors 1,000,006, 1,125,006, 1,250,006, 1,375,006. Here are the independently valid bounds for equal shares on the first m divisors.

| m | Upper bound on front | Upper bound on tail | Upper bound on full norm |
|---:|---:|---:|---:|
| 1 | 0.000151443074265 | 0.000063909978646 | 0.000215353052911 |
| 2 | 0.000146444204165 | 0.000063909978651 | **0.000210354182816** |
| 3 | 0.000147059317973 | 0.000063968386041 | 0.000211027704014 |
| 4 | 0.000152718721773 | 0.000064031075011 | 0.000216749796784 |

The earlier pointwise-centered tail upper bound for the two-balance design at J would be 0.001520355000010 by itself. The spectral tail estimate is material. The two-balance upper bound improves the certified record. The tail enclosures at this larger head overlap, so these figures alone do not rank the four true infinite norms there. The p=1999 optimization above has disjoint certificates.

## Consequences for the individual-shell B₆ receiver

For κ=7/10 > log 2 (the first four positive terms for exp(7/10) exceed 2), the fraction of shell indices with θ(I_N)≥κN has limiting inferior at least

    [L−κ(λ−1)/2] / [(8−κ)c(c−1)].

The v3 elementary upper capacity for any shell is (8+o(1))N. The above fraction follows by summing that upper estimate on the qualifying indices, and κN on all others. Since B₆=θ(I_N)+o(N), this supplies the same asymptotic fraction for the exact test P₂P₃²≥2ᴺP₁P₆². The strictly positive native species surplus fraction uses (L−ηU)/(8c(c−1)), with 0 as a trivial lower bound for either statistic. The signs and reported constants are exact rational comparisons. These block theorems permit exceptional individual shells and give no explicit starting X.

With e=0.000210354182816 the direct target already holds at c=1.00022 and the full native surplus at c=1.00040. To compute the limiting threshold of this particular sufficient inequality, take c²>(1+t)/(1−t) with t=e for the direct target and t=e(1+η)/(1−η) for the native target. These thresholds apply to this certificate; they do not bound the best achievable ratio over all banks.

| c | Direct mass lower bound | Native net lower bound | Fraction passing B₆≥N log 2 | Fraction with strict native surplus |
|---:|---:|---:|---:|---:|
| 1.00022 | >0.00001924 | — | — | — |
| 1.00040 | >0.00037928 | >0.00000573 | >3.3968% | >0.1790% |
| 1.00080 | >0.00117959 | >0.00056110 | >10.5971% | >8.7601% |
| 1.00190 | >0.00338210 | >0.00208950 | >14.7581% | >13.7207% |

All table inequalities are rounded down. The cells marked with a dash do not obtain a positive bound by the displayed inequalities. The record concerns fixed-ratio blocks and does not settle the all-shell prime problem.

The finite error improvement comes from explicit fixed banks and a certified tail. It is compatible with the Diamond–Erdős limitation in v3: asymptotic convergence of this physical norm to zero along a bank sequence would imply the prime number theorem by the prefix estimate. No such convergence is used in the finite certificates. [Diamond and Erdős, truncated Möbius method](https://combinatorica.hu/~p_erdos/1981-11.pdf)
