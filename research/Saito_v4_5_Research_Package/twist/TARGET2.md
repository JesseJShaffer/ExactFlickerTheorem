# Short cofactors, oriented semiprimes and the exceptional-zero scale

Write \(Y=D^2,\ Z=D^8,\ V=D^{11/8}\) in the numerical tests, and \(\chi=\chi_{-D}\) for a negative fundamental discriminant. Each comparison keeps the same harmonic projection as v3. In particular the factor is \(\chi(j)\chi(p)\log(p)/(jp)\) on \(j\ge2,\ p>V,\ Y<jp\le Z\). “Split” means \(\chi(p)=1\).

## Exact finite receipts for the short-cofactor experiment

We chose \(\kappa=1/16\), giving \(J=\lfloor D^{5/16}\rfloor\). Define a finite normalized divisor bank by \(b_1=1\), \(b_d=t\mu(d)\) for \(2\le d\le J\), and zero outside that head. All its support divides the primorial through \(J\). The preselected strengths are \(t=0,1/2,1\). Möbius inversion shows that \(a_j=1-t\) for every \(2\le j\le J\). Thus the full pin really cancels the entire chosen short band. We bounded the entire remaining cofactor range at each conductor.

| D | J | v3 lower margin | Unweighted, joint calculation | Half pins | Full pins |
|---:|---:|---:|---:|---:|---:|
| 163 | 4 | 0.68902 | 1.72377 | 2.28933 | 2.83125 |
| 427 | 6 | 1.29129 | 1.91467 | 2.92267 | 3.90174 |
| 907 | 8 | 1.84846 | 1.87438 | 3.00571 | 4.09085 |
| 1483 | 9 | 3.21576 | 3.25449 | 4.84406 | 4.47020 |
| 2683 | 11 | 1.72081 | 1.74061 | 2.71960 | 3.66807 |
| 5923 | 15 | 1.61171 | 1.65536 | 2.91712 | 4.13750 |

The table gives downward-rounded **lower certificates for \(6-T_\chi/\log D\)**. A change in an upper envelope does not order the unknown exact signed sums. The unweighted column uses the same measurement procedure as both pinned columns. It shows how much improvement comes from taking the joint signed cofactor envelope before the absolute value. These finite harmonic banks are explicitly experimental. For all six conductors the growth-restricted maximum wheel \(D^{1/500}\) is below 2, so none of the nontrivial periods is a finite instance of that growing policy.

For every \(2\le j\le A=\max(2D,3310)\), we form both true endpoint events, \(\max(\lfloor V\rfloor,\lfloor Y/j\rfloor)\) and \(\lfloor Z/j\rfloor\). For primes between adjacent events the full signed cofactor coefficient is constant. The untwisted prime log-harmonic estimate in Rosser–Schoenfeld Theorem 6 integrates the joint absolute envelope via summation by parts, with its error at every event. Flooring each coefficient on a \(10^{-27}\) grid costs less than one tick per cofactor, times the full outer log-prime mass. A common subwindow above \(Y\), clipped at \(Z/A\), supplies a rigorous two-sign correction. The smaller of the measured split and inert log masses times twice the absolute common coefficient may be subtracted. The calculation counts all primes there with an endpoint-derived segmented sieve and downward weights on 64 subintervals.

For \(j>A\) and each divisor coefficient \(b_d\), the physical prime-first cofactor window becomes a consecutive interval of \(v\) after writing \(j=dv\). Its signed harmonic sum has magnitude at most \(\mathrm{span}/(\lfloor A/d\rfloor+1)\) by Abel summation, where span is the exact range of the complete character's ordinary prefix sums. Multiply by \(|b_d|/d\), sum, and use the outer prime log mass on \((V,Z/(A+1)]\). Every displayed value includes that finite tail. [Rosser–Schoenfeld, Theorems 5 and 6](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)

## What a short bank can and cannot remove

Requiring \(a_p=0\) at all prime cofactors \(p\le J\) forces \(b_p=-1\), hence a period divisible by every such prime and coefficient norm \(B=\sum_d |b_d|\ge\pi(J)\) (including the normalization only strengthens the inequality). Neither fits the growing policy at \(J=D^{1/4+\kappa}\). More quantitatively for any \(0<\alpha<\gamma<1/2\),

\[
 \sum_{D^\alpha<j\le D^\gamma,\ j\ {\rm prime}}
 \frac{|a_j-1|}{j}\le B D^{-\alpha}.
\]

This is an unconditional guard for all \(B=D^{o(1)}\). The inner unsigned prime log-harmonic window costs \(O(\log D)\); such banks can change this entire prime-cofactor sub-band by only \(o(1)\) in absolute units.

There is also a quantitative conditional stress test. Assume a sequence of primitive quadratic characters with \(D\to\infty\) and exceptional zeros \(\beta_0=1-1/(\eta_z\log D)\), \(\eta_z\to\infty\). Matomäki–Merikoski Lemma 2.2, at \(z=D^v\) and \(y=D^A\) for any fixed \(0<v<A\), implies that the harmonic mass of split primes on that band is \(o(1)\), because their nonnegative \((1*\chi)(p)=2\) occurs in the rough sum. Ramified primes there give \(o(1)\) as well, since their product divides \(D\). Apply this to both the prime cofactor band and the union of its prime windows. Rosser–Schoenfeld gives total log-prime mass \(6\log D+O(1/\log D)\) uniformly on the inner windows. It follows that

\[
 \frac{1}{\log D}\!
 \sum_{D^\alpha< j\le D^\gamma,\ j\ {\rm prime}}
 \frac{a_j\chi(j)}{j}
 \sum_{Y/j<p\le Z/j}\frac{\chi(p)\log p}{p}
 \longrightarrow 6\log(\gamma/\alpha).
\]

Here \(\gamma<1/2\) keeps the fixed \(V=D^{11/8}\) below every lower prime endpoint. At \((\alpha,\gamma)=(1/16,1/4)\) the sub-band alone exceeds \(6\log D\) by a fixed positive proportion. The v3 projected full sum has \(T_\chi/\log D\to6\) on a genuinely exceptional sequence for banks meeting its projection budgets, since split harmonic mass vanishes. The complementary terms must supply a negative net contribution of \((6-6\log4+o(1))\log D\). Burgess bounds ordinary integer-cofactor sums and leaves this prime-versus-composite compensation in the surviving short band. [Matomäki–Merikoski, Lemma 2.2](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content#page=12)

## Exceptional-zero scaling of the actual Euler product

Along the same hypothetical sequence we obtain the two-sided conditional asymptotic

\[
 \boxed{\quad \eta_z L(1,\chi)\prod_{p\le D^2}(1-\chi(p)/p)\longrightarrow 2e^\gamma.\quad}
\]

In this display \(\gamma\) denotes Euler's constant. The following argument keeps the local split, inert and ramified factors.

1. Put \(r=1*\chi\ge0\), \(G_Y=\prod_{p\le Y}(1-\chi(p)/p)\), and let \(S_Y=\sum_{n\le Y} r(n)/n\). Equation (26) in the proof of Matomäki–Merikoski Lemma 4.1 gives \(S_Y=L(1,\chi)[\log Y+L'(1,\chi)/L(1,\chi)+O(1)]\) at \(Y=D^2\). At the exceptional zero the logarithmic derivative is \(\eta_z\log D+O(\log D)\). Thus \(S_Y\sim L(1,\chi)\eta_z\log D\).
2. The exact mass of the unrestricted \(Y\)-smooth Euler product is \(F_Y=G_Y^{-1}\prod_{p\le Y}(1-1/p)^{-1}\). Give each smooth integer probability \(r(n)/(n F_Y)\). Its local contribution to the expectation of \(\log n\) is \(\log p\,[1/(p-1)+\chi(p)/(p-\chi(p))]\). At an inert prime this equals \(2\log p/(p^2-1)\), summable over all primes.
3. Below \(D^\alpha\) the expectation is at most \(2\sum_{p\le D^\alpha}\log p/(p-1)=2\alpha\log D+O(1)\). Above \(D^\alpha\), split and ramified primes together contribute \(o_\alpha(\log D)\) by the same rough bound. First take the exceptional sequence at fixed \(\alpha>0\), then let \(\alpha\downarrow0\). This gives \(\mathbb E\log n=o(\log D)\). Markov's inequality yields \(\Pr(n>Y)=o(1)\), hence \(S_Y/F_Y\to1\).
4. Mertens' product formula at \(D^2\) gives \(F_Y G_Y\sim 2e^\gamma\log D\). Substitution proves the boxed limit. [Matomäki–Merikoski, equation (26) and following logarithmic derivative](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content#page=29) · [Montgomery–Vaughan, Chapter 11, equation (8)](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=9)

Consequently every genuinely exceptional sequence eventually lies below the v3 sufficient threshold \(8e^\gamma/31\). Solving the leading expression as an equality would give \(\eta_z=31/4\). **No numerical crossing at that value follows**: the limit takes \(\eta_z\to\infty\); \(31/4\) is even outside the \(\eta_z\ge10\) hypothesis. A product upper bound and a zero-location parameter alone cannot determine a finite transition. The suggested approximation \(L(1,\chi)\asymp 1/(\eta_z\log D)\) discards the conductor-dependent size of \(S_Y\). The cancellation in the boxed result involves the full smooth Euler product and its mass distribution.

## Oriented semiprime measurement

We retain precisely \(Y<a<b,\ ab\le Z\), with both endpoints prime, \(\chi(a^2-1)>-1\), and \(\chi(ab)=1\). Put \(A=\sum_{++}1/(ab)\) and \(I=\sum_{--}1/(ab)\). Then \(C=A+I\), \(T_a=A-I\), and the matched PrimeEX mass is exactly \(4A=2(C+T_a)\).

| D | Full split–split pairs | Full inert–inert pairs | C | Tₐ | Tₐ/C |
|---:|---:|---:|---:|---:|---:|
| 7 | 61,836 | 63,216 | 0.12393462461 | −0.00059927428 | −0.00483540644 |
| 11 | 1,592,677 | 1,822,833 | 0.10968969475 | −0.01327598769 | −0.12103222388 |

These rounded figures come from outward rational intervals, width at most \(10^{-14}\) for each entry, over the complete carrier. For each LPF we query the two exact signed prime-reciprocal prefixes at \(a\) and \(\lfloor Z/a\rfloor\). An independent ordered enumeration also checks the two complete counts at 7.

On the six much larger conductors, the measured subcarrier is **all** \(Y<a<b\le2Y\) with the same shifted gate. All these products satisfy the global clip. The table reports ordinary rounded values on that subcarrier and outward-rounded bounds on the **entire** original carrier in the last column.

| D | Subcarrier C | Subcarrier Tₐ | Subcarrier Tₐ/C | Certified full Tₐ/C |
|---:|---:|---:|---:|---:|
| 163 | 0.0005329594 | −0.0000161921 | −0.030382 | [−0.457332, 0.454208] |
| 427 | 0.0005249494 | +0.0000078671 | +0.014986 | [−0.348965, 0.351573] |
| 907 | 0.0003081777 | +0.0000020901 | +0.006782 | [−0.385087, 0.385255] |
| 1483 | 0.0002690008 | −0.0000016947 | −0.006300 | [−0.382063, 0.381157] |
| 2683 | 0.0002309237 | −0.0000004053 | −0.001755 | [−0.399486, 0.399212] |
| 5923 | 0.0001913348 | −0.0000001807 | −0.000945 | [−0.490858, 0.490924] |

The full-carrier certificate gives |Tₐ| < 0.491C simultaneously at these six conductors. The full C and Tₐ intervals and the finite subcarrier measurements are included in the JSON. For example, full C lies in [0.059840, 0.160070] at 163 and [0.055675, 0.163041] at 5923. The sign of the full ratio remains unresolved at the larger six.

For m reduced residue classes, the main term for reciprocal prime mass on (l,u] is (m/φ(D)) log(log u/log l). The calculation bounds the errors in three steps.

- Through 8D², a segmented sieve computes the required signed and shifted-gate prefixes by rounding each prime reciprocal outward.
- For these six moduli, Bennett, Martin, O’Bryant and Rechnitzer give a per-class error on θ(t;D,r) of 2.072√t through t=10¹² (Theorem 1.9), and t/(840 log t) from t=8·10⁹ upward (Theorem 1.2). Partial summation uses the endpoint errors divided by t log t, and integrates the error bound against (log t+1)/(t² log² t). The ranges overlap. The computation takes the minimum of the two applicable bounds on an interval and splits at 10¹² when required.
- Within an LPF panel (l,u], the GPF interval (u,Z/u] is contained in the true interval, which in turn lies in (l,Z/l]. The GPF harmonic weight decreases with the LPF. Enforce this order on the bounding step functions, integrate their successive nonnegative drops against the sign-resolved LPF prefixes, and intersect the result with direct rectangle bounds across seven meshes. The full carrier keeps the shifted gate on the smaller prime. The receipt also preserves the earlier unsigned envelope.

[Bennett, Martin, O'Bryant and Rechnitzer, Theorems 1.2 and 1.9](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf) · [Rosser–Schoenfeld, Theorem 5](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)

## Parity findings and remaining open obligations

In the Liouville control, every rough prime carries sign −1. For any prescribed nonempty gate on ordered prime pairs, \(A=0\), \(T_a/C=-1\) exactly. For genuine exceptional characters, Lemma 2.2 at \(v=2, z=D^2,y=D^8\) yields \(h\ll\eta_z^{-1}+D^{-2}\). Independently of the shifted gate, \(C+T_a=2A\le h^2\), by the ordered distinct-pair square bound. Thus \(C+T_a\ll (\eta_z^{-1}+D^{-2})^2\) on a hypothetical exceptionally close sequence. A separate arithmetic progression argument bounds the denominator and even determines the actual ratio in this limiting regime.

For odd negative fundamental discriminants, the mean of \(\chi(u^2-1)\) on units modulo \(D\) is zero. Its CRT factor at a prime \(p\mid D\) is \(-1-(-1/p)\); at least one factor is zero since \(D\equiv3\bmod4\). Here the complete quadratic shift sum is \(-1\), obtained by counting \((u-v)(u+v)=1\). Negation switches \(\chi(u)\) and preserves its shifted sign. Thus the bad inert residues satisfying \(\chi(u)=-1\) and \(\chi(u^2-1)=-1\) occupy at most \(\varphi(D)/4\) classes. For even negative fundamental discriminants the shifted value at an odd prime is zero, so the same upper bound on bad classes holds.

The Montgomery–Vaughan Brun–Titchmarsh bound at \(t>D\) now gives at most \(t/(2\log(t/D))\) bad inert primes through \(t\), restricted to reduced residues. Partial summation on \((D^2,D^3]\) yields an upper harmonic mass \((\log2)/2+O(1/\log D)\), after dropping the lower endpoint subtraction. Subtract this and the split prime mass from Mertens' total \(\log(3/2)+o(1)\). For the GPF in the disjoint interval \((D^3,D^5]\) there is no shifted gate, so the inert harmonic mass is at least \(\log(5/3)-h-o(1)\). Every product in the rectangle passes the reciprocal clip and has the displayed LPF and GPF. Consequently, unconditionally as the conductor grows,
\[
 I\ \ge\big(\log(3/2)-\tfrac12\log2-h-o(1)\big)_+
                \big(\log(5/3)-h-o(1)\big)_+ .
\]
This is a direct lower bound for the gated inert face whenever split mass is scarce. For any genuine exceptionally close sequence \(h\to0\), so \(\liminf C\ge\liminf I\ge(\log(3/2)-\tfrac12\log2)\log(5/3)>0.03008\). Together with \(A\le h^2/2\), this proves
\[
 0\le 1+T_a/C=2A/C\ll (1/\eta_z+D^{-2})^2 .
\]
The actual oriented ratio therefore tends to −1 in this hypothetical regime. The point of using the joint residues is that bounding the bad shifted gate alone would lose a factor of two. [Brun–Titchmarsh in Montgomery–Vaughan form, Lemma 11.1](https://math.dartmouth.edu/~carlp/aks041411.pdf#page=35) · [Matomäki–Merikoski, Lemma 2.2](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content#page=12)

This gives an unconditional implication for the oriented ratio. Suppose 2A = C + Tₐ ≥ εC eventually for some fixed 0 < ε ≤ 1. Set a₀ = log(3/2) − (log 2)/2 and b₀ = log(5/3). If u = liminf h is below a₀, then u² ≥ ε(a₀−u)(b₀−u). Consequently liminf h is at least the unique positive root in (0,a₀) of the equality. Values u ≥ a₀ also satisfy this lower bound. In particular an eventual bound Tₐ ≥ −C/2 would imply liminf h > 0.0486. The mass form 2A ≥ εC also covers C=0. The code checks the numerical slack using rational bounds. This implication removes the need for a separately assumed denominator floor.

A universal positive lower bound for this gated matched mass would exclude such a sequence. The finite certificates, the zero-product asymptotic and the parity model do not prove that exclusion.

The analytic target remains a character-specific saving on the short cofactor range for every large conductor, or control of the oriented LPF signed mass that survives the physical prime and shifted-character gates. Neither a complete-unit character histogram nor independent marginal counts prove it.
