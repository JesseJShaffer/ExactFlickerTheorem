# T3-B — signed compact Weil pencils

## Tier A — arithmetic and certificate

For a support $H$ and dimension $M$, set $w=\log H/(M+2)$. For bump mean square $b_\phi$, the Gram symbol is $b_\phi w(2\cosh(w/2)-2\cos\theta)^2$. The signed arithmetic sum uses each supported prime power $n=p^e<H$ with weight $2\log p\,\chi(p)^e/\sqrt n$. The local coordinate is $n=27720t+r=pu+\mathrm{rem}$. The character phase retains $t$ on the elementary anchor, or equivalently uses $\operatorname{lcm}(27720,|d|)$. The disjoint odd prime owners, source chirality, signed counts by exponent, physical mod-4 chirality, and Wave-0/tail split are recorded. The even owner supplies its own correction. Prime atoms are self-headers.

For an integer lower endpoint $l/10^{19}$, the certified matrix is the interval Toeplitz pencil $W-(l/10^{19})B$, with $B=I,G,D$. Subtract the maximum entry-radius row sum from its midpoint diagonal. Call the resulting integer matrix $C$, scaled by $10^{45}$. Build an integer lower triangular filter $A$ with diagonal $b=2^{48}$. Every required entry of $AC$ on and below the diagonal is computed exactly as an integer polynomial product. Write $e_i=\max_{j<i}|(AC)_{ij}|$ and $s_i=\sum_j|A_{ij}|$. Then $(ACA^T)_{ii}\ge b(AC)_{ii}-e_i(s_i-b)$, and $|(ACA^T)_{ij}|\le e_i s_j$ for $j<i$. Gershgorin gives a lower bound $m>0$. Every leading Schur pivot of $ACA^T$ is at least $m$ by its constrained quadratic minimum. Leading-block triangular congruence transfers this to a bound $m/(b^2 10^{45})$ on each pivot of the physical pencil. The witness numerator is in the receipt. Integer Rayleigh quotients enclose the upper endpoints. Floating eigensolvers and Levinson recursion provide candidate vectors and triangular filters.

For $\rho=1/4$, use $D=T_M(|1-\rho e^{i\theta}|^{-2s})$ scaled to $D_{00}=G_{00}$, with the historical shape orders $s=2,3,4,2$ for Fejér, Hann, B3 and Sonine. Its condition number is at most $((1+\rho)/(1-\rho))^{2s}$, uniformly in $M$. A common invertible congruence on both forms preserves the Gram quotient. Changing the denominator to $D$ measures a different quotient.

## Tier B — scaling and the guard

GRH52b.1 applied with effective length $L=Mw$ bounds the least Gram eigenvalue below by $b_\phi w^5/16$ and above by $78732b_\phi w(1024M^{-4}+w^4/2)$ for $M\ge6$ and $w\le2$. Thus for fixed $H>1$ it is of order $M^{-5}$. When $H$ varies with $\log H$ bounded below and $w\to0$, the same bounds give order $w^5$. Under that regime fixed $b_\phi>0$ gives largest Gram eigenvalue of order $w$, as seen from the symbol and the diagonal. The condition number therefore grows as $w^{-4}$. An exponential support ladder can maintain positive width; these finite arithmetic data supply no infinite signed spectral gap. The diagonal-normalized inverse-Sobolev metric has least eigenvalue of order $w$ and bounded condition number. Both its absolute scale and the generator width shrink at fixed $H$. The RH-GUARD-30 limit in GRH52b.2 takes a uniformly coercive denominator, a bounded number of atoms and a vanishing remainder. This experiment establishes finite signed enclosures and indicates where those hypotheses would need independent justification.

## Tier C — finite results

Intervals in this table are rounded outwards. Each row uses Fejér and $\chi_{-163}$.

| Support $H$ | $M$ | Least Gram quotient | Least diagonal-normalized inverse-Sobolev quotient |
|---:|---:|---:|---:|
| 27,720 | 256 | [0.3122762, 0.3138456] | [1.5356, 1.5435] × 10⁻⁷ |
| 27,720 | 384 | [0.4636734, 0.4660035] | [3.4481, 3.4657] × 10⁻⁸ |
| 27,720 | 512 | [0.3684406, 0.3702922] | [1.2905, 1.2971] × 10⁻⁸ |
| 360,360 | 384 | [0.0635104, 0.0638296] | [6.890, 6.927] × 10⁻⁸ |
| 12,252,240 | 512 | [0.1021698, 0.1026834] | [3.7487, 3.7678] × 10⁻⁸ |

At fixed support the Gram quotient rises from 256 to 384 and falls from 384 to 512. The inverse-Sobolev quotient decreases across both steps. At each of 384 and 512 the enlarged support lowers this character's Gram quotient relative to the fixed-support value.

The virtual environment's `python3 -B weil22.py` emits the 20 directed 128-bit MPFR tables, checker receipts, and all 60 spectral comparisons. Run `python3 -B weil22_refine.py` for the refined Hann frame. Use `--replay` with each producer to regenerate and compare the bytes. The equivalent staged commands are `python3 -B weil22_columns.py --replay` followed by `python3 -B weil22.py --from-columns --replay` and `python3 -B weil22_refine.py --replay`. The MPFR producer uses rationally isolated eight-node Gauss points and analytic near-zero, bulk and tail bounds. A separately implemented outward-rounded binary64 integrator encloses every Gram and signed-character column lag on a second quadrature grid. There are 32,768 column intersections and 220 certified spectral enclosures. The four fixed-support $M=256$ tables match Batch 21 exactly at scale $10^{26}$. The integer eigenvalue scale is $10^{19}$.

On the fixed-support Fejér frames, the enclosures for the rescaled least Gram eigenvalue `M^5 λ_min(G)` are [5915, 5946], [5992, 6023], [6031, 6062] at dimensions 256, 384, 512. Diagonal-normalized inverse-Sobolev least eigenvalues there are enclosed in [0.0250, 0.0252], [0.0167, 0.0169], [0.0125, 0.0127]. Increasing the support at 512 moves the Fejér Gram eigenvalue from [1.714, 1.723] × 10⁻¹⁰ to [9.797, 9.847] × 10⁻¹⁰.

The first pass certified 59 of the 60 signed pencils positive. At support 12,252,240 and dimension 512, the remaining Hann pencil for χ₋₄ required finer archimedean quadrature. Halving the panel widths, shrinking the near-zero cut and tightening the tail threshold yielded 2,048 additional independent column intersections. The refined Gram-quotient enclosure is [2671499953540, 2684924576422] / 10¹⁹ and the ordinary signed enclosure is [2035, 3823] / 10¹⁹. The integer absolute row-sum bound gives `λ_max(D) ≤ 23188289628891108256478276 / 10²⁶`. Combining it with the ordinary lower bound certifies the inverse-Sobolev interval [8774, 16488] / 10¹⁹. All 60 pencils therefore have positive signed, Gram-quotient and inverse-Sobolev lower endpoints. [Refined intervals and transferred pivot](weil22_refined.json) · [Joint-anchor chiral counts](weil22_grid.json)

Across all 12 shape/character combinations, fixed-support Gram quotients increase for 10 and decrease for 2 on the 256→384 step. The 384→512 step has 7 increases and 5 decreases. Increasing support at the same dimension decreases all 12 Gram quotients at both 384 and 512. Every inverse-Sobolev quotient decreases on each fixed-support dimension step and on the adaptive 384→512 step. Raising support at fixed dimension instead gives 9 increases and 3 decreases at 384, then 5 increases and 7 decreases at 512. Each classification uses strict separation of the two certified intervals.
