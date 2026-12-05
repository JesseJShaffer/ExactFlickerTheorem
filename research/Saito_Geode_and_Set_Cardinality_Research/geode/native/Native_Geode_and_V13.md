# Native Geode declarations and a bilateral V13 face

## What is already in the staged kernel

The staged kernel has a named Lean theorem for Geode collapse. The file hash of **RSCCubicGeodeCollapseAndPillar17BundleBridge.lean** is `4feff5a8b75d3b517665b7395b5eb76303aee6dc29eb3d74c4a1b87ada0457ce`, matching entry 16 of the Stage I Run 36 invariance table. The manifest and research log report a Stage I build/audit pass. We retrieved the Lean source, checked the declarations and matched the hash. This review did not independently replay the complete compiled dependency closure. [Staged Lean source](https://drive.google.com/file/d/1MEI118iC5Z0CnKg1pyiQPeoLK7naiL-8/view) · [Run 36 manifest](https://docs.google.com/document/d/1xrbDK3jWNT-BwrddF2qaYmUsB2Cb0ImV/edit)

For \(1-s\alpha^2\ne0\), `primeEx_geode_collapse_to_fuss_catalan_and_mur_integral` identifies the zero of the rational PrimeEX expression with \(\alpha=1+(s+c)\alpha^3\). It also gives the order-\(k\) Fuss–Catalan binomial and K-orial formulas for \(k\ge2\), and the unweighted MUR identity
\[
 6\sum_{0\le r<M}(M^2-r^2)
   =4\,\mathrm{kFlexp}(M+1,2)+3\,\mathrm{kFlexp}(M+1,1)
   =M(M+1)(4M-1).
\]
The analytic theorem `fussCatalanSolver_root_eq` supplies a convergent real series for \(X=t+cX^3\) under \(27|c|t^2<4\). The companion Run 36 log records 4,300 evaluations and 186 rational brackets for a four-dimensional shifted construction and lists its further formalization as a proposed v3.1 deliverable. Those numerical results and the existing native collapse theorem have different scopes. [Real cubic source](https://drive.google.com/file/d/11dVlRfnox43m3vpieYgqlzQP7WyZfkfQ/view) · [Run 36 research log](https://docs.google.com/document/d/1VvDG12aOz2Dy_0NIPzRVjYgZ72r31yzL/edit)

The same Geode file proves `rsc_characteristic_cubic_roots_and_disc_nonneg`. Given \(R S^2 C^3=N\), \(N\ge1\), \(2\le p\), \(N<p^4\), the characteristic polynomial splits as \((X-R)(X-S^2)(X-C^3)\) with the corresponding discriminant and base-\(p\) digit statements. The RSC coordinates enter its hypotheses. Recovering a missing physical face from a few integer moments would require an additional reconstruction argument. The kernel gives a precise warning and a positive example. In `MURTargetSums.disjoint_same_totals`, \(\{0,4,5\}\) and \(\{1,2,6\}\) both have moments \((3,9,41)\) and are disjoint. In `two_forced_at_740648`, the eight-slot prime tracks with moment triples \((4,12,62)\) and \((4,16,90)\) force at least two common addresses. [MUR target sums](https://drive.google.com/file/d/12OzALvmGkJ6Ak9b6dc4jxFwsfg3MnVii/view)

## The physical and weighted face operations

For \(z\ge2\), \(2M<(z+1)^3\), the native `CubicSpecies.cubicSpeciesCell M z lo hi` is the common \(z\)-rough carrier of ordered species on \(x,2M-x\), \(z<x\le M\). On both legs the possible source labels are \(\mathrm{P\_A},\mathrm{P\_B},\mathrm{SQ\_A}\). The conservation theorem reads
\[
 |(\mathrm{P\_A},\mathrm{P\_A})|+|C_L|+|C_U|=|T|+|C_L\cap C_U|.
\]
The strict Goldbach receiver `goldbachPrimePair_of_cubicSpecies_margin` requires both a valid lower credit on \(|C_L\cap C_U|\) and an independent strict inequality. [CubicSpecies.lean](https://drive.google.com/file/d/1hZvBB_nbjNiIR7O8TTxQQE68kyCZmluZ/view)

The native species weight is \(\chi_4(n)/n^2\) on odd \(n\). `markedCatalanPowerSeriesTrunc` keeps a physical \(X^n\) and one multivariable monomial for each item's six local PrimeEX markers. Sending the six markers to one recovers the unmarked **weighted** series. Its coefficients retain their signs and reciprocals. The reflected theorem keeps the product of the two endpoint characters. This physical weighting and the order-\(k\) Fuss–Catalan tree numbers perform different jobs. [CatalanWeightingFunctions.lean](https://drive.google.com/file/d/1Gy1Y5zFfNtuDl7dnaPfZTYpO6dJQ-hx8/view)

`AdditionalCatalan.exact_species_hadamard_prefix_wave_split` accepts any ring-valued weight \(F\). For prime \(q\nmid W\), the survivor sum on \(qW\) plus the struck sum over \(qa\) equals the replicated-prefix sum. With \(F\) specialized to a face indicator times a species weight, the same face weight is applied to both sides of the partition. `primorial_catalan_weighted_pnPlusOne_recurrence` also requires \(W\ge2\), \(W\bmod4=2\); it encodes the strike polynomial by substitution \(X\mapsto X^q\) times the weight at \(q\). `omc_six_card_lpf_gpf_species_and_primorial_partition` supplies disjoint species and ownership slices in its own OMC carrier. `pulseFloor_le_catalanMass` bounds the positive Goldbach pair mass from below once supplied a valid pulse floor on the clipped frame. A signed sum over composite pairs and this positive witness mass use different physical carriers. [AdditionalCatalan.lean](https://drive.google.com/file/d/1_EH6Kdrr12-wcO_Ume6pFbSDqt2hYFvy/view) · [OMC/Catalan/Flicker bridge](https://drive.google.com/file/d/141RP_M5wXAf_jsbhyVo32DVNdl7Oa0LK/view) · [CatalanCorrelatedOwners.lean](https://drive.google.com/file/d/1ArDpmfz7WCXZswMlbNci_WKTeXpgG8kA/view)

## Concrete V13 subface

Take \(E=2M,\ u=\ell k,\ x=E-u\) on one of the earlier V13 upper-owner rows with **prime** \(k\) and composite low-cleared \(x\). For the native paired cell set take \(z=\lfloor(2M)^{1/3}\rfloor\), ensuring the source's strict upper bound on the whole paired target. This differs from the earlier \(\lfloor(M-1)^{1/3}\rfloor\) lower-only head. Require both endpoints \(z\)-rough. The row has \(\ell,k>z\), so the additional condition selects \(x\) with \(\mathrm{LPF}(x)>z\). Its proper smaller prime \(p\) satisfies \(p^2\le x\), and \(x\) is either \(p q\) with \(q>p\) prime or \(p^2\). The upper species is SQ_A if and only if \(k=\ell\). These give four disjoint physical species cells. We subdivide each by the separate congruences \(x,u\bmod4\).

Every slice computes \((n,\sum k,\sum k^2)\) by clipped CRT intersection and a disjoint first-strike subtraction. For a complete progression \(k=a+dj,\ 0\le j<n\), its first moment is \(na+d\binom n2\) and its second is \(na^2+2ad\binom n2+d^2 n(n-1)(2n-1)/6\). The \(p^2\) onset is imposed before clipping. Each of the lower-square and upper-square diagonals is a singleton congruence, and their possible coincidence is charged once. For \(r=u-M\), the restricted native MUR moment is exactly
\[
 \sum_{\rm face}(M^2-r^2)=\sum_{\rm face}xu
    =E\ell\sum_{\rm face}k-\ell^2\sum_{\rm face}k^2.
\]
The signed Catalan mass on that face is \(\sum_{\rm face}\chi_4(x)\chi_4(u)/(xu)^2\). The endpoint chiral signs are carried separately, and \(xu\) is monotone decreasing in \(k\) on the upper rail. Endpoint extrema give directed rational enclosures from the cardinality of each clipped progression. The independent oracle computes the actual rational mass, tests each enclosure and checks all four integer moments in every populated chiral cell.

| Lower species | Upper species | Count on twelve frozen rows |
|---|---|---:|
| P_B | P_B | 507 |
| SQ_A | P_B | 2 |
| P_B | SQ_A | 1 |
| SQ_A | SQ_A | 0 |
| **All cubic composite cells on these rows** | | **510** |

The exact restricted MUR moment is **3,616,336,068,549,286,918**. The 510 addresses are contained in the previously verified V13 quota of 4,760. The complement has 4,250 earlier selected addresses outside this stricter cubic face. At \(M=85,\ell=11\) the additional diagonal test gives \(49+121=170\), \(z=5,\ r=36\), one SQ_A/SQ_A address and MUR product 5,929. All observations are finite. A one-sided prime surplus would require another comparison with the available PA/PA carrier.

To reproduce the two receipts from this directory, use standard Python.

~~~sh
python -B native_faces.py --midpoint 2097153 --midpoint 2097154 --midpoint 111546646 --midpoint 111546648 --oracle --output native_faces.json
python -B native_faces.py --midpoint 85 --owners 1 --oracle --output square_diagonal.json
~~~

The JSON stores the source hashes separately, the integer cardinality and all three moments, and signed Catalan enclosures at scale \(10^{50}\). The optional independent oracle uses literal finite enumeration. Production counts only prime-owner classes and projected intersections. The reviewed native sources and the new numerical receipts do not provide a theorem assigning all possible prescribed polynomials independent physical V13 faces.
