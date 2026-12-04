# Run 21 · Character horizons, quintic bands and head-aligned square shells

**All three primitive character channels clear the order-one Taylor budget on all six quartic frontiers, including the optional m=96.** The longer horizon and nearest-neighbor matching lower the χ₋₄ bound at m=64 to **0.050098** of target and at m=80 to **0.045676**. Both exceed the proposed 0.04 threshold. The independent polynomial experiment isolates **165 distinct negative real roots** across all 33 requested Jensen quintics. These are finite Taylor and root certificates. The all-frontier bound and the all-degree Jensen condition required for ERH remain open.

**Every one of the 372 Legendre shells has a positive prospective floor with all four cofactor heads.** Full alignment gives a minimum of **6,216** on the 16-shell block beginning at N=100,000. A cheaper hybrid also clears every tested shell: at θ=0.50 and δ=0.35 the wide band can use its worst possible phase on 13#, while the narrow band keeps its exact cofactor boundary phases. Its largest total debit is less than **0.980 T**. This supplies a finite certificate with a phase-free wide band. Its status on arbitrary shells is open.

## Follow-up audit of the three negative gates

The opt-in `--audit-limits` replay extends both original χ₋₄ matching policies through a single block covering the entire finite carrier. At all 12 combinations of frontier, anchor and policy it recovers the published rational endpoints for W=32, 64, 128 and 256. After the whole-carrier merge, a further doubling changes neither endpoint. At m=64 exactly 424 negative addresses remain unpaired, and at m=80 exactly 260 remain. Both schedules have then used every positive address.

| Normalized χ₋₄ upper bound, including the same infinite-tail estimate | m=64 | m=80 |
| --- | ---: | ---: |
| Published nearest matching, A=900, W=256 | 0.050098 | 0.045676 |
| Same commitments, whole carrier, W=4,096 and 8,192 respectively | 0.045397 | 0.044047 |
| Reassign pairs within each original A=900, W=256 block | 0.026386 | 0.023915 |
| Reassign pairs across the whole carrier | 0.021161 | 0.021794 |
| Direct signed KFlexp remainder enclosure | 0.013782 | 0.016616 |
| Contribution of the infinite-tail estimate alone | 0.006193 | 0.003964 |

The reassignment pairs the first positive address with the first negative, the second with the second, and so on, in physical order within each block. Each address retains its Pven/prime owner and wave coordinate. Pairs may cross owners, and the original reflection and owner-priority matches can be reassigned. All three original anchors pass 0.04 with this rule at W=256. The independent signed calculation regenerates the waveform from the additive evaluator. Each comparison with 0.04 uses the exact fourth-power test on the rational bound. The displayed decimals are rounded.

There is a formula for every finite signed block. Order its nonzero addresses physically, with nonincreasing integer weight ticks \(w_i\), signs \(s_i\), prefix sum \(S_i=\sum_{j\le i}s_j\), and \(w_{n+1}=0\). The minimum of pair-distance cost plus unmatched weight is

\[
\sum_{i=1}^{n}(w_i-w_{i+1})\,|S_i|.
\]

At any weight level the sets above the level have positive and negative cardinalities differing by \(|S_i|\). Every pairing pays at least that imbalance across the level. Pairing by rank attains the bound at every level simultaneously, with unmatched weights paired to zero. Summing over the levels gives the identity, which the audit also checks independently in integer ticks on both full carriers. A bound on this weighted prefix imbalance as the frontier grows would generalize the measured cancellation.

For Legendre, 121 of the 372 aligned incidence ratios were below 0.67, seven were above 0.69, and 244 were inside. An independent Python set calculation used the physical addresses in the open shell, removed the head-prime hits, then formed the labelled incidence set \(\{(q,x):x\in T,\ z<q\le N,\ q\text{ prime},\ q\mid x\}\). At N=4,008 it found 662 incidences on 1,053 head survivors, leaving 508 prime addresses after removing the union of strikes. At N=10,078 it found 1,703 incidences on 2,420 head survivors, leaving 1,045 prime addresses. For arbitrary N≥4 a head survivor is composite exactly when it lies in this union, since its least prime divisor is at most N. The band assumption is already refuted by these finite sets. Uniform survival asks whether the union is a proper subset on every shell.

The original driver assumed \(u<3\) in an assertion before testing whether a source could reach 3. We removed that assertion and now test the exact condition \(2N\ge qh^3\) at the least eligible source, where \(u\) is largest. Zero of 1,488 shell/head combinations reach 3. There is also an all-input explanation on this family. For \(N\ge256\), \(q>\lfloor\sqrt N\rfloor\) implies \(q>\sqrt N\). Every tested exponent \(\theta\) is at least \(3/8\), so \(h=\lfloor N^\theta\rfloor\ge N^{3/8}/2\). Thus \(h^3\ge N^{9/8}/8>2\sqrt N>2N/q\), giving \(u<3\) on every eligible source. This argument covers arbitrarily large shells.

Two implementation ceilings also mattered for future sweeps. The phase table stopped at cofactor width 650, and the product used primes only through 400. The published grid reached width 632 and head 316. Both limits are now derived from the input, and the phase calculation splits longer windows into complete 13# periods and a remainder. A fresh shell at N=161,604 exercised width 791 and head 402, including the prime 401. The forecast and physical replay agreed at T=29,977 and D=20,284, with 13,463 prime addresses. This additional shell and the matching alternatives are follow-up measurements, outside the sealed Run 21 grid.

## Character budgets

Each frontier uses k=420m⁴, U=8m³ and V=isqrt(4k−1)+1. The physical interval is (V,U]. Every composite receives its least-prime and cofactor witness from the Exact Species and lemniscate spine. The four unit rails are R1, R5, R7, R11, and the exceptional odd source 3 carries negative χ₋₄. Reflection on the three χ₊₁₂ anchors exchanges R1 with R5 and R7 with R11. The other two characters use anchors divisible by their conductors and reverse character sign under reflection. Cancellation requires opposite signs of the full μχ value.

The primitive χ₋₃ channel has an additional even part. Its squarefree even slots are n=2b for odd squarefree b. Since μ(2)=χ₋₃(2)=−1, the full weight has the same sign as μ(b)χ₋₃(b). The even lift halves the anchor in the b-coordinate, preserving the physical block and reflection in n. It evaluates the cost at 2b. The full certificate adds the two finite budgets and one common tail k/(3U³). The odd projection, full primitive budget, physical LPF 2 and odd-cofactor ownership are separately reported. A prime b in this lift has composite physical address 2b. These three non-principal channels concern the L-factors of the cyclotomic zeta; the principal ζ factor has its own proof obligation.

The arithmetic waveform recovers each address d from the upper and folded sums. Two integer limbs carry the cubic band beyond the old 64-bit limit. The centered ratio is propagated through directed products. The derivative majorant for h=1 uses Q=T(d−1)+T(d−1)+d and Q·Q to generate the integer cost ticks. The probe separately sums the actual signed waveform and signed Taylor remainder over every supported address. Their outward endpoints check the finite budgets. The integral tail remains an unresolved upper debit. Bounds and budgets in the tables use the target k^(−3/4). All pass comparisons use integer or rational arithmetic.

For x=1/d² the magnitude of the order-one physical remainder is g(x)=x[1−(1−x)ᵏ]. On [0,1], 0≤g′(x)≤2kx by the elementary inequality 1−(1−x)ᵏ≤kx. Therefore an opposite-sign pair at a<b costs at most k(a⁻⁴−b⁻⁴), a singleton costs at most k/d⁴, and the unresolved tail costs at most k/(3U³). The rational intervals in the tables enclose this budget. The signed physical remainder itself has a separate interval that can be much smaller.

Mode 1 reflects first. Mode 2 first matches mutually nearest opposite signs within each small first-owner layer and within one physical wave, breaking distance ties by lower address. Both then process same-owner and residual dyadic matches. Every supported address is visited exactly once as a pair endpoint or a singleton. For W=2,4,8,16 both tiers stop at the requested W and release their remaining rows at that cutoff. Merely filtering a deeper matching by edge length changes these budgets. The receipt also carries those retrospective values for diagnosis. The four m=24,32,48,64 baseline bounds at A=900 and W=32 reproduced the sealed Run 20 rational intervals. W=64,128,256 extend the W=32 commitments. A balance crossing compares cumulative paired-distance cost with remaining-singleton cost. The best sampled horizon minimizes their certified total including the tail. Its interpretation depends on the search grid and matching policy. Magnitudes that agree on some levels do not establish scale invariance.

At m=64, nearest matching cuts the W=256 same-owner cost by about 2.13× at A=900, 3.51× at A=3,600 and 5.82× at A=5,040. At m=80 the three factors are approximately 2.33×, 3.59× and 4.76×. The anchor with the smallest total cost can therefore yield the smallest relative same-owner improvement among those anchors. At A=900, W=256 in nearest mode, 653 of 140,281 prime addresses remain unmatched at m=64 and 1,624 of 266,497 at m=80. The per-block ledger counts an endpoint once, hence each PA/PA pair accounts for two prime addresses.

At A=900 and W=32 the four nearest-mode χ₋₄ cumulative paired constants at m=24,32,48,64 are 0.0385, 0.0380, 0.0462 and 0.0421. The corresponding singleton constants are 0.0215, 0.0272, 0.0236 and 0.0202. This specific comparison does not reproduce invariance to two or three significant digits. At m=64 paired cost first exceeds singleton cost at W=64 (L=57,600 versus V=167,887); the lowest tested total is at W=256. At m=80 the first crossing is W=256 (L=230,400 versus V=262,322). No single exact ratio L/V selects both crossings.

## Quintic calculation

The kernel convention used here doubles the ordinary inclusive arithmetic series: sHat(a,b)=(b−a+1)(a+b). Its algebraic extension accepts rational endpoints; on integer endpoints the half-sum is the ordinary series. Starting with B₁=0, the recurrence 2B_next=X(2B+X−1) gives 2B_d+X=Xᵈ by induction. The first proposed quintic band factors as (X+b)(2B₄+X+e), and the second as (cX+d)(2B₂+X). Their sum minus be plus f is exactly the original monic quintic. If c=0, the second contribution is dX². This proves the coefficient identity for arbitrary coefficients in characteristic zero with the stated c=0 convention. It gives a real evaluation and isolation procedure; root counts still depend on the polynomial.

The quartet of optional classical examples uses small rational shifts of products with five separated integer roots. The prescribed X⁵−X−1 has one real root. The prescribed polynomial X⁵−3X⁴−5X³+15X²+4X−12 has the five roots −2,−1,1,2,3. Exact Sturm counts and endpoint signs establish completeness for the real roots. A separate repeated-root control recovered multiplicities three and two. For each Jensen row, opposite directed endpoint signs for the original uncertain coefficient box isolate five distinct negative real roots. Degree five excludes additional roots. The midpoint residual for the input polynomial and its monic version is at most 2⁻³⁰⁰ in every reported interval. Run 16B already contains certified moments through j=42,57,55 for the three families; the new rows use only j=0..15. All 231 historical cubic and quartic brackets also replayed.

## Shell arithmetic and the analytic comparison

The physical shell is (N²,(N+1)²), with upper included integer U=(N+1)²−1. T is the number of odd addresses clearing the head primes through z=⌊√N⌋. Dₕ is the sum of the h-clear cofactor counts in (⌊N²/q⌋,⌊U/q⌋], over prime z<q≤N. The prospective phase calculation uses clipped 13# tiles, carried prime offsets, and earlier cofactor intervals. The first-owner injection guarantees P≥T−Dₕ whenever h≤z. At h=z, every recorded incidence is on a head survivor. Semiprimes contribute one. Three-factor survivors contribute their number of distinct active sources. Four factors exceed U. Thus the exact rowwise formula is P=T−D_z+Excess₃. The independent physical fold cross-checked every per-source aligned count, phase and shell identity after all prospective rows had been hashed.

For each cutoff the probe forms the exact finite Mertens product V(h)=∏(1−1/p). The expected head term is 2N·V(z), and the expected cofactor mass is 2N·V(h)/q. The exact signed and absolute discrepancies can be reconstructed from the stored integer cofactor counts, the source list and these rational products. Directed 2⁻²⁴ enclosures give the aggregate bounds and cancellation ratios. The block telescopes clip each source's birth and head promotion, subtract excluded squares and adjust the cofactor head whenever its cutoff changes. Signed increments are for successive physical shells within the same block.

On these carriers the observed parameter u=log(2N/q)/log h lies between about **0.1204 and 1.5303**. The dimension-one linear-sieve leading factor on 1≤u≤3 is 2exp(γ)/u. At u=3 it is about 1.187. A finite upper bound requires a remainder estimate and a justified distribution level. The tables mark use of the formula at u<1 as extrapolation and compare all model predictions separately. [Rosser–Iwaniec sieve statement and upper function](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3)

Two fully explicit replacements quantify what can be certified here. For a width w=⌈2N/q⌉, finite inclusion–exclusion on each of the small consecutive prime prefixes through 13 rounds positive divisor terms up and negative terms down and takes the least resulting bound. The second upper bound counts the maximum number of unit residues in any cyclic w-slot interval of the 13# period. Both bounds are valid for every cofactor phase, including the clipped endpoints. At δ=0.35 inclusion–exclusion alone puts the **wide contribution** below T on all 372 shells for every θ. It clears the *whole* shell with measured narrow counts on 57/372 cases at θ=0.50. Taking the exact cyclic maximum for the wide band increases that to **372/372**. Giving up the narrow phase as well costs the remaining margin. The linear-sieve leading term by itself certifies no finite inequalities in this experiment.

At full head alignment the general identity can be written with the phase errors on one side:

**T−D_z = 2N·V(z)·(1−Σ 1/q) − (E_D−E_T)**, where z<q≤N ranges over prime sources.

This gives an explicit sufficient condition on every eligible shell: the signed excess E_D−E_T must be smaller than the displayed main-term margin. All 372 main-term margins are positive. On these shells the largest outward upper bound on the fraction of that margin consumed by E_D−E_T is **0.096171**, at N=4,000. This measures the direction that can actually exhaust the head. A uniform result needs this signed comparison, or another survivor argument, throughout the remaining shells.

## Numerical tables

### Three primitive characters

Minimum certified upper endpoint on the tested grid, earliest attainment on a tie. The χ₋₃ rows include even addresses. W counts waves and L is the physical horizon in integer addresses. The crossing column is the first tested W at which the paired lower endpoint exceeds the singleton upper endpoint on the winning chart. A value of “none” means no certified crossing at the sampled horizons.

| m | χ | V | U | A | Mode | Best W | Best L | First crossing W | Upper / target | Exact budget lower | Exact budget upper |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | −4 | 23609 | 110592 | 900 | nearest | 128 | 115200 | 8 | 0.117728 | 645471546314579433785/7031838250536423578029522944 | 40341971649214833605/439489890658526473626845184 |
| 24 | −3 | 23609 | 110592 | 900 | nearest | 128 | 115200 | 8 | 0.134004 | 734707894239808495895/7031838250536423578029522944 | 367353947160892373185/3515919125268211789014761472 |
| 24 | +12 | 23609 | 110592 | 450 | nearest | 256 | 115200 | 32 | 0.089796 | 492326664078781711235/7031838250536423578029522944 | 492326664133429789265/7031838250536423578029522944 |
| 32 | −4 | 41972 | 262144 | 900 | nearest | 128 | 115200 | 32 | 0.089422 | 333609751692325/11341769647562933927936 | 667219503719255/22683539295125867855872 |
| 32 | −3 | 41972 | 262144 | 900 | nearest | 256 | 230400 | 16 | 0.114107 | 212851764487895/5670884823781466963968 | 3405628233312185/90734157180503471423488 |
| 32 | +12 | 41972 | 262144 | 450 | nearest | 256 | 115200 | 256 | 0.073972 | 1103871119801125/45367078590251735711744 | 2207742240606155/90734157180503471423488 |
| 48 | −4 | 94436 | 884736 | 900 | nearest | 256 | 230400 | 32 | 0.068149 | 186822616983518300155/28127353002145694312118091776 | 46705654411371261985/7031838250536423578029522944 |
| 48 | −3 | 94436 | 884736 | 900 | nearest | 256 | 230400 | 32 | 0.082541 | 226276588295488806145/28127353002145694312118091776 | 113138294520086877545/14063676501072847156059045888 |
| 48 | +12 | 94436 | 884736 | 450 | nearest | 256 | 115200 | none | 0.054727 | 18753337191616587875/3515919125268211789014761472 | 150026698029409313875/28127353002145694312118091776 |
| 64 | −4 | 167887 | 2097152 | 900 | nearest | 256 | 230400 | 64 | 0.050098 | 1339700291461660205/650370817019139406079983616 | 1339700312479239725/650370817019139406079983616 |
| 64 | −3 | 167887 | 2097152 | 900 | nearest | 256 | 230400 | 64 | 0.066993 | 1791485585975433005/650370817019139406079983616 | 1791485609620183085/650370817019139406079983616 |
| 64 | +12 | 167887 | 2097152 | 450 | nearest | 256 | 115200 | 256 | 0.036020 | 963221316823758125/650370817019139406079983616 | 963221332587077165/650370817019139406079983616 |
| 80 | −4 | 262322 | 4096000 | 900 | nearest | 256 | 230400 | 256 | 0.045676 | 372750904453223505041/387644842399812685964247040000 | 93187730096281950479/96911210599953171491061760000 |
| 80 | −3 | 262322 | 4096000 | 900 | nearest | 256 | 230400 | 128 | 0.053977 | 880973597668538806957/775289684799625371928494080000 | 13765213023677089513/12113901324994146436382720000 |
| 80 | +12 | 262322 | 4096000 | 450 | nearest | 256 | 115200 | none | 0.039221 | 640134761410632556957/775289684799625371928494080000 | 1280269570616813942039/1550579369599250743856988160000 |
| 96 | −4 | 377744 | 7077888 | 900 | nearest | 256 | 230400 | none | 0.048169 | 66024379665689356415/112509412008582777248472367104 | 66024385277833271765/112509412008582777248472367104 |
| 96 | −3 | 377744 | 7077888 | 900 | nearest | 256 | 230400 | 128 | 0.054928 | 37644300726260741695/56254706004291388624236183552 | 75288607766168404475/112509412008582777248472367104 |
| 96 | +12 | 377744 | 7077888 | 450 | nearest | 256 | 115200 | none | 0.046728 | 64048785671559300815/112509412008582777248472367104 | 16012197470169651065/28127353002145694312118091776 |

### Same-owner budget and prime singletons

Same-owner savings compare baseline cost to nearest-neighbor cost on the same chart and horizon. Each entry is the upper endpoint of their directed ratio. The complete exact interval is in A_odd.same_owner_comparisons.

| m | A | W=1 | W=2 | W=4 | W=8 | W=16 | W=32 | W=64 | W=128 | W=256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | 900 | 1.865110 | 4.822438 | 3.993484 | 2.989583 | 2.737825 | 2.422828 | 2.423835 | 2.420725 | 2.420725 |
| 24 | 3600 | 3.448449 | 9.596898 | 8.435573 | 7.433905 | 6.464535 | 6.115485 | 6.115485 | 6.115485 | 6.115485 |
| 24 | 5040 | 4.644771 | 10.045914 | 7.148322 | 6.961142 | 6.619179 | 6.947305 | 6.947305 | 6.947305 | 6.947305 |
| 32 | 900 | 2.059397 | 5.105038 | 4.185329 | 2.946674 | 2.645180 | 2.355425 | 2.360991 | 2.387702 | 2.387702 |
| 32 | 3600 | 3.701748 | 8.473924 | 7.792394 | 6.828527 | 6.234581 | 5.316694 | 5.354338 | 6.302658 | 6.302658 |
| 32 | 5040 | 4.113282 | 12.760601 | 9.424854 | 6.623004 | 6.408501 | 5.546018 | 5.546018 | 5.546018 | 5.546018 |
| 48 | 900 | 2.070694 | 5.250870 | 4.520230 | 3.656091 | 2.808931 | 2.207178 | 2.203478 | 2.203462 | 2.323298 |
| 48 | 3600 | 4.131336 | 12.183907 | 9.138291 | 5.889472 | 5.465115 | 4.609459 | 4.573333 | 4.573284 | 4.573284 |
| 48 | 5040 | 4.857275 | 12.729340 | 9.843644 | 8.347600 | 4.428762 | 4.340380 | 4.340411 | 4.882882 | 5.051921 |
| 64 | 900 | 2.135730 | 5.139284 | 4.321900 | 3.475777 | 2.383100 | 2.134933 | 2.100443 | 2.100339 | 2.125830 |
| 64 | 3600 | 4.037218 | 10.746456 | 7.336613 | 5.621268 | 4.066439 | 3.520368 | 3.528976 | 3.501308 | 3.509855 |
| 64 | 5040 | 4.694893 | 13.566004 | 8.912446 | 6.965112 | 5.720401 | 4.891555 | 4.891967 | 5.538845 | 5.818037 |
| 80 | 900 | 2.098965 | 5.318261 | 4.069920 | 3.254855 | 2.580913 | 2.087026 | 2.091441 | 2.110454 | 2.327330 |
| 80 | 3600 | 3.942453 | 10.255123 | 7.386982 | 5.507262 | 5.089059 | 3.452847 | 3.586909 | 3.586619 | 3.586619 |
| 80 | 5040 | 4.698791 | 12.600835 | 9.879850 | 7.867389 | 5.734480 | 4.615140 | 4.617756 | 4.774833 | 4.761636 |
| 96 | 900 | 2.138169 | 5.258471 | 4.038762 | 3.169528 | 2.507779 | 2.027372 | 2.030100 | 2.035041 | 2.035185 |
| 96 | 3600 | 3.887587 | 10.359573 | 8.032573 | 5.947202 | 5.041251 | 3.931663 | 3.932551 | 3.925515 | 3.902343 |
| 96 | 5040 | 4.913847 | 12.825302 | 9.630796 | 6.823969 | 5.851944 | 5.201088 | 5.475466 | 5.473701 | 5.767470 |

At W=256 the following cells give pair count and upper paired-distance cost divided by target for each small first-owner class. The machine ledger also includes every intermediate level.

| m | A | Mode | q=3 | q=5 | q=7 | 11≤q≤32 |
| --- | --- | --- | --- | --- | --- | --- |
| 24 | 900 | baseline | 4365 / 0.019420 | 2174 / 0.010974 | 783 / 0.005594 | 1571 / 0.011661 |
| 24 | 900 | nearest | 4362 / 0.004926 | 2169 / 0.003854 | 1299 / 0.003146 | 2756 / 0.007581 |
| 24 | 3600 | baseline | 4358 / 0.071653 | 2203 / 0.038713 | 816 / 0.019578 | 1655 / 0.035059 |
| 24 | 3600 | nearest | 4388 / 0.004707 | 2203 / 0.006250 | 1342 / 0.003115 | 2912 / 0.012497 |
| 24 | 5040 | baseline | 4388 / 0.094454 | 2203 / 0.043743 | 1373 / 0.030587 | 1672 / 0.048260 |
| 24 | 5040 | nearest | 4388 / 0.008593 | 2203 / 0.006001 | 1377 / 0.004204 | 2907 / 0.011217 |
| 32 | 900 | baseline | 11007 / 0.017211 | 5465 / 0.008963 | 1976 / 0.004297 | 3954 / 0.011310 |
| 32 | 900 | nearest | 11011 / 0.005042 | 5460 / 0.003541 | 3255 / 0.001722 | 6902 / 0.006982 |
| 32 | 3600 | baseline | 11062 / 0.070866 | 5554 / 0.044528 | 2030 / 0.023334 | 4094 / 0.041105 |
| 32 | 3600 | nearest | 11100 / 0.006904 | 5554 / 0.006412 | 3386 / 0.002276 | 7348 / 0.011772 |
| 32 | 5040 | baseline | 11115 / 0.074376 | 5558 / 0.037445 | 3483 / 0.026846 | 4078 / 0.040045 |
| 32 | 5040 | nearest | 11115 / 0.007733 | 5558 / 0.004995 | 3483 / 0.007129 | 7351 / 0.011959 |
| 48 | 900 | baseline | 39457 / 0.014864 | 19661 / 0.008776 | 7005 / 0.003617 | 14138 / 0.006956 |
| 48 | 900 | nearest | 39429 / 0.004328 | 19648 / 0.003508 | 11724 / 0.001839 | 24536 / 0.004947 |
| 48 | 3600 | baseline | 39881 / 0.039073 | 19919 / 0.021201 | 7305 / 0.009540 | 14771 / 0.020153 |
| 48 | 3600 | nearest | 39859 / 0.005355 | 19900 / 0.005008 | 12155 / 0.002242 | 26262 / 0.006845 |
| 48 | 5040 | baseline | 39919 / 0.071929 | 19840 / 0.038675 | 12426 / 0.021048 | 14885 / 0.028153 |
| 48 | 5040 | nearest | 39902 / 0.012475 | 19859 / 0.006934 | 12413 / 0.003020 | 26439 / 0.008628 |
| 64 | 900 | baseline | 96254 / 0.009297 | 47865 / 0.004709 | 17316 / 0.002220 | 34725 / 0.006013 |
| 64 | 900 | nearest | 96217 / 0.003308 | 47839 / 0.001910 | 28593 / 0.001379 | 59766 / 0.003774 |
| 64 | 3600 | baseline | 97071 / 0.033644 | 48411 / 0.017277 | 17576 / 0.008000 | 35820 / 0.017750 |
| 64 | 3600 | nearest | 97095 / 0.006020 | 48410 / 0.005106 | 29550 / 0.001988 | 63921 / 0.008595 |
| 64 | 5040 | baseline | 97252 / 0.060274 | 48419 / 0.041810 | 30289 / 0.019392 | 35991 / 0.030431 |
| 64 | 5040 | nearest | 97261 / 0.006739 | 48391 / 0.006573 | 30289 / 0.003811 | 64302 / 0.008891 |
| 80 | 900 | baseline | 191445 / 0.009724 | 95142 / 0.004241 | 34444 / 0.001930 | 68808 / 0.005539 |
| 80 | 900 | nearest | 191330 / 0.002384 | 95099 / 0.002136 | 56726 / 0.000890 | 118446 / 0.003763 |
| 80 | 3600 | baseline | 192944 / 0.029594 | 96074 / 0.014760 | 34958 / 0.007835 | 71221 / 0.015620 |
| 80 | 3600 | nearest | 192887 / 0.004490 | 96036 / 0.004432 | 58791 / 0.002591 | 126472 / 0.007361 |
| 80 | 5040 | baseline | 193291 / 0.039126 | 96142 / 0.019986 | 60166 / 0.011966 | 71161 / 0.017688 |
| 80 | 5040 | nearest | 193205 / 0.005775 | 96163 / 0.003280 | 60114 / 0.002746 | 127402 / 0.006542 |
| 96 | 900 | baseline | 334761 / 0.005497 | 166291 / 0.003084 | 60221 / 0.001644 | 120330 / 0.003999 |
| 96 | 900 | nearest | 334591 / 0.001684 | 166212 / 0.001329 | 99117 / 0.000899 | 206766 / 0.003050 |
| 96 | 3600 | baseline | 337077 / 0.022660 | 168038 / 0.012848 | 61170 / 0.006025 | 124438 / 0.013366 |
| 96 | 3600 | nearest | 336989 / 0.003141 | 167989 / 0.003520 | 102846 / 0.001422 | 220895 / 0.005576 |
| 96 | 5040 | baseline | 337682 / 0.035041 | 168274 / 0.023645 | 104955 / 0.012592 | 123793 / 0.018957 |
| 96 | 5040 | nearest | 337542 / 0.003290 | 168233 / 0.003273 | 104903 / 0.001877 | 222296 / 0.006646 |

Prime cancellation fractions use all supported primes on the physical frontier as the denominator. For the share among canceled primes, divide the PA/PA or mixed count by their sum. Per-block integers include standalone prime χ sum, composite μχ sum and both paired-prime classes, losslessly encoded under PA_blocks in the receipt.

| m | A | Mode | W | Initial primes | PA/PA fraction | E(q)/PA fraction | Prime singletons | Max ∣Σχ(p)∣ | Max scaled |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 64 | 900 | baseline | 1 | 140281 | 38028/140281 | 28409/140281 | 73844 | 22 | 0.733333 |
| 64 | 900 | baseline | 2 | 140281 | 63618/140281 | 69731/140281 | 6932 | 27 | 0.636396 |
| 64 | 900 | baseline | 4 | 140281 | 66206/140281 | 68899/140281 | 5176 | 32 | 0.533333 |
| 64 | 900 | baseline | 8 | 140281 | 68216/140281 | 68300/140281 | 3765 | 38 | 0.447834 |
| 64 | 900 | baseline | 16 | 140281 | 69422/140281 | 68200/140281 | 2659 | 49 | 0.408333 |
| 64 | 900 | baseline | 32 | 140281 | 70332/140281 | 67967/140281 | 1982 | 50 | 0.294628 |
| 64 | 900 | baseline | 64 | 140281 | 70550/140281 | 68256/140281 | 1475 | 66 | 0.275000 |
| 64 | 900 | baseline | 128 | 140281 | 70792/140281 | 68584/140281 | 905 | 64 | 0.188562 |
| 64 | 900 | baseline | 256 | 140281 | 70934/140281 | 68762/140281 | 585 | 70 | 0.145833 |
| 64 | 900 | nearest | 1 | 140281 | 38028/140281 | 9176/140281 | 93077 | 22 | 0.733333 |
| 64 | 900 | nearest | 2 | 140281 | 71122/140281 | 59775/140281 | 9384 | 27 | 0.636396 |
| 64 | 900 | nearest | 4 | 140281 | 74034/140281 | 59785/140281 | 6462 | 32 | 0.533333 |
| 64 | 900 | nearest | 8 | 140281 | 76026/140281 | 59779/140281 | 4476 | 38 | 0.447834 |
| 64 | 900 | nearest | 16 | 140281 | 77748/140281 | 59510/140281 | 3023 | 49 | 0.408333 |
| 64 | 900 | nearest | 32 | 140281 | 79044/140281 | 59030/140281 | 2207 | 50 | 0.294628 |
| 64 | 900 | nearest | 64 | 140281 | 79296/140281 | 59345/140281 | 1640 | 66 | 0.275000 |
| 64 | 900 | nearest | 128 | 140281 | 79570/140281 | 59716/140281 | 995 | 64 | 0.188562 |
| 64 | 900 | nearest | 256 | 140281 | 79718/140281 | 59910/140281 | 653 | 70 | 0.145833 |
| 64 | 3600 | baseline | 1 | 140281 | 38518/140281 | 28329/140281 | 73434 | 32 | 0.533333 |
| 64 | 3600 | baseline | 2 | 140281 | 68680/140281 | 68165/140281 | 3436 | 38 | 0.447834 |
| 64 | 3600 | baseline | 4 | 140281 | 70134/140281 | 67652/140281 | 2495 | 49 | 0.408333 |
| 64 | 3600 | baseline | 8 | 140281 | 71022/140281 | 67391/140281 | 1868 | 50 | 0.294628 |
| 64 | 3600 | baseline | 16 | 140281 | 71782/140281 | 66976/140281 | 1523 | 66 | 0.275000 |
| 64 | 3600 | baseline | 32 | 140281 | 72204/140281 | 67048/140281 | 1029 | 64 | 0.188562 |
| 64 | 3600 | baseline | 64 | 140281 | 72346/140281 | 67235/140281 | 700 | 70 | 0.145833 |
| 64 | 3600 | baseline | 128 | 140281 | 72460/140281 | 67362/140281 | 459 | 56 | 0.082496 |
| 64 | 3600 | baseline | 256 | 140281 | 72462/140281 | 67376/140281 | 443 | 76 | 0.079167 |
| 64 | 3600 | nearest | 1 | 140281 | 38518/140281 | 6367/140281 | 95396 | 32 | 0.533333 |
| 64 | 3600 | nearest | 2 | 140281 | 77010/140281 | 57962/140281 | 5309 | 38 | 0.447834 |
| 64 | 3600 | nearest | 4 | 140281 | 79012/140281 | 57959/140281 | 3310 | 49 | 0.408333 |
| 64 | 3600 | nearest | 8 | 140281 | 80304/140281 | 57588/140281 | 2389 | 50 | 0.294628 |
| 64 | 3600 | nearest | 16 | 140281 | 81110/140281 | 57308/140281 | 1863 | 66 | 0.275000 |
| 64 | 3600 | nearest | 32 | 140281 | 82084/140281 | 57030/140281 | 1167 | 64 | 0.188562 |
| 64 | 3600 | nearest | 64 | 140281 | 82250/140281 | 57232/140281 | 799 | 70 | 0.145833 |
| 64 | 3600 | nearest | 128 | 140281 | 82430/140281 | 57354/140281 | 497 | 56 | 0.082496 |
| 64 | 3600 | nearest | 256 | 140281 | 82452/140281 | 57370/140281 | 459 | 76 | 0.079167 |
| 64 | 5040 | baseline | 1 | 140281 | 44780/140281 | 23477/140281 | 72024 | 31 | 0.436663 |
| 64 | 5040 | baseline | 2 | 140281 | 74846/140281 | 62309/140281 | 3126 | 44 | 0.438250 |
| 64 | 5040 | baseline | 4 | 140281 | 76092/140281 | 61954/140281 | 2235 | 58 | 0.408491 |
| 64 | 5040 | baseline | 8 | 140281 | 77026/140281 | 61691/140281 | 1564 | 57 | 0.283867 |
| 64 | 5040 | baseline | 16 | 140281 | 77624/140281 | 61466/140281 | 1191 | 58 | 0.204246 |
| 64 | 5040 | baseline | 32 | 140281 | 78080/140281 | 61122/140281 | 1079 | 92 | 0.229085 |
| 64 | 5040 | baseline | 64 | 140281 | 78190/140281 | 61260/140281 | 831 | 102 | 0.179595 |
| 64 | 5040 | baseline | 128 | 140281 | 78350/140281 | 61496/140281 | 435 | 81 | 0.100847 |
| 64 | 5040 | baseline | 256 | 140281 | 78448/140281 | 61646/140281 | 187 | 59 | 0.051942 |
| 64 | 5040 | nearest | 1 | 140281 | 44780/140281 | 6432/140281 | 89069 | 31 | 0.436663 |
| 64 | 5040 | nearest | 2 | 140281 | 80982/140281 | 54491/140281 | 4808 | 44 | 0.438250 |
| 64 | 5040 | nearest | 4 | 140281 | 82730/140281 | 54527/140281 | 3024 | 58 | 0.408491 |
| 64 | 5040 | nearest | 8 | 140281 | 83778/140281 | 54581/140281 | 1922 | 57 | 0.283867 |
| 64 | 5040 | nearest | 16 | 140281 | 84640/140281 | 54297/140281 | 1344 | 58 | 0.204246 |
| 64 | 5040 | nearest | 32 | 140281 | 85226/140281 | 53869/140281 | 1186 | 92 | 0.229085 |
| 64 | 5040 | nearest | 64 | 140281 | 85318/140281 | 54040/140281 | 923 | 102 | 0.179595 |
| 64 | 5040 | nearest | 128 | 140281 | 85460/140281 | 54261/140281 | 560 | 81 | 0.100847 |
| 64 | 5040 | nearest | 256 | 140281 | 85602/140281 | 54441/140281 | 238 | 59 | 0.051942 |
| 80 | 900 | baseline | 1 | 266497 | 69310/266497 | 8163/38071 | 140046 | 22 | 0.733333 |
| 80 | 900 | baseline | 2 | 266497 | 115816/266497 | 19647/38071 | 13152 | 27 | 0.636396 |
| 80 | 900 | baseline | 4 | 266497 | 17216/38071 | 136260/266497 | 9725 | 35 | 0.583333 |
| 80 | 900 | baseline | 8 | 266497 | 123898/266497 | 135337/266497 | 7262 | 40 | 0.471405 |
| 80 | 900 | baseline | 16 | 266497 | 125980/266497 | 19271/38071 | 5620 | 50 | 0.416667 |
| 80 | 900 | baseline | 32 | 266497 | 127548/266497 | 134516/266497 | 4433 | 69 | 0.406586 |
| 80 | 900 | baseline | 64 | 266497 | 127962/266497 | 135200/266497 | 3335 | 100 | 0.416667 |
| 80 | 900 | baseline | 128 | 266497 | 128456/266497 | 19412/38071 | 2157 | 118 | 0.347661 |
| 80 | 900 | baseline | 256 | 266497 | 18394/38071 | 19469/38071 | 1456 | 106 | 0.220833 |
| 80 | 900 | nearest | 1 | 266497 | 69310/266497 | 19862/266497 | 177325 | 22 | 0.733333 |
| 80 | 900 | nearest | 2 | 266497 | 130044/266497 | 16953/38071 | 17782 | 27 | 0.636396 |
| 80 | 900 | nearest | 4 | 266497 | 19306/38071 | 119192/266497 | 12163 | 35 | 0.583333 |
| 80 | 900 | nearest | 8 | 266497 | 138898/266497 | 118982/266497 | 8617 | 40 | 0.471405 |
| 80 | 900 | nearest | 16 | 266497 | 141998/266497 | 118133/266497 | 6366 | 50 | 0.416667 |
| 80 | 900 | nearest | 32 | 266497 | 144084/266497 | 117539/266497 | 4874 | 69 | 0.406586 |
| 80 | 900 | nearest | 64 | 266497 | 144554/266497 | 118285/266497 | 3658 | 100 | 0.416667 |
| 80 | 900 | nearest | 128 | 266497 | 145080/266497 | 119038/266497 | 2379 | 118 | 0.347661 |
| 80 | 900 | nearest | 256 | 266497 | 145406/266497 | 119467/266497 | 1624 | 106 | 0.220833 |
| 80 | 3600 | baseline | 1 | 266497 | 69770/266497 | 5174/24227 | 139813 | 35 | 0.583333 |
| 80 | 3600 | baseline | 2 | 266497 | 124688/266497 | 19307/38071 | 6660 | 40 | 0.471405 |
| 80 | 3600 | baseline | 4 | 266497 | 127076/266497 | 19208/38071 | 4965 | 50 | 0.416667 |
| 80 | 3600 | baseline | 8 | 266497 | 128796/266497 | 133785/266497 | 3916 | 69 | 0.406586 |
| 80 | 3600 | baseline | 16 | 266497 | 129952/266497 | 133401/266497 | 3144 | 100 | 0.416667 |
| 80 | 3600 | baseline | 32 | 266497 | 130906/266497 | 12136/24227 | 2095 | 118 | 0.347661 |
| 80 | 3600 | baseline | 64 | 266497 | 11926/24227 | 1739/3461 | 1408 | 106 | 0.220833 |
| 80 | 3600 | baseline | 128 | 266497 | 131412/266497 | 134235/266497 | 850 | 62 | 0.091335 |
| 80 | 3600 | baseline | 256 | 266497 | 131412/266497 | 134235/266497 | 850 | 71 | 0.073958 |
| 80 | 3600 | nearest | 1 | 266497 | 69770/266497 | 14241/266497 | 182486 | 35 | 0.583333 |
| 80 | 3600 | nearest | 2 | 266497 | 140772/266497 | 115498/266497 | 10227 | 40 | 0.471405 |
| 80 | 3600 | nearest | 4 | 266497 | 144028/266497 | 16529/38071 | 6766 | 50 | 0.416667 |
| 80 | 3600 | nearest | 8 | 266497 | 20918/38071 | 114986/266497 | 5085 | 69 | 0.406586 |
| 80 | 3600 | nearest | 16 | 266497 | 147792/266497 | 10435/24227 | 3920 | 100 | 0.416667 |
| 80 | 3600 | nearest | 32 | 266497 | 13588/24227 | 114511/266497 | 2518 | 118 | 0.347661 |
| 80 | 3600 | nearest | 64 | 266497 | 149808/266497 | 114990/266497 | 1699 | 106 | 0.220833 |
| 80 | 3600 | nearest | 128 | 266497 | 150132/266497 | 115365/266497 | 1000 | 62 | 0.091335 |
| 80 | 3600 | nearest | 256 | 266497 | 150132/266497 | 115365/266497 | 1000 | 71 | 0.073958 |
| 80 | 5040 | baseline | 1 | 266497 | 80974/266497 | 48138/266497 | 137385 | 33 | 0.464835 |
| 80 | 5040 | baseline | 2 | 266497 | 19446/38071 | 124561/266497 | 5814 | 44 | 0.438250 |
| 80 | 5040 | baseline | 4 | 266497 | 138192/266497 | 17712/38071 | 4321 | 58 | 0.408491 |
| 80 | 5040 | baseline | 8 | 266497 | 19972/38071 | 123593/266497 | 3100 | 57 | 0.283867 |
| 80 | 5040 | baseline | 16 | 266497 | 12814/24227 | 1600/3461 | 2343 | 78 | 0.274675 |
| 80 | 5040 | baseline | 32 | 266497 | 141692/266497 | 122690/266497 | 2115 | 92 | 0.229085 |
| 80 | 5040 | baseline | 64 | 266497 | 142024/266497 | 123135/266497 | 1338 | 102 | 0.179595 |
| 80 | 5040 | baseline | 128 | 266497 | 20318/38071 | 123391/266497 | 880 | 81 | 0.100847 |
| 80 | 5040 | baseline | 256 | 266497 | 142454/266497 | 17673/38071 | 332 | 45 | 0.039617 |
| 80 | 5040 | nearest | 1 | 266497 | 80974/266497 | 14599/266497 | 170924 | 33 | 0.464835 |
| 80 | 5040 | nearest | 2 | 266497 | 21156/38071 | 109402/266497 | 9003 | 44 | 0.438250 |
| 80 | 5040 | nearest | 4 | 266497 | 150944/266497 | 9943/24227 | 6180 | 58 | 0.408491 |
| 80 | 5040 | nearest | 8 | 266497 | 152980/266497 | 109444/266497 | 4073 | 57 | 0.283867 |
| 80 | 5040 | nearest | 16 | 266497 | 22104/38071 | 108840/266497 | 2929 | 78 | 0.274675 |
| 80 | 5040 | nearest | 32 | 266497 | 155742/266497 | 108279/266497 | 2476 | 92 | 0.229085 |
| 80 | 5040 | nearest | 64 | 266497 | 156098/266497 | 108804/266497 | 1595 | 102 | 0.179595 |
| 80 | 5040 | nearest | 128 | 266497 | 156346/266497 | 109107/266497 | 1044 | 81 | 0.100847 |
| 80 | 5040 | nearest | 256 | 266497 | 156658/266497 | 109481/266497 | 358 | 45 | 0.039617 |

### Quintic root brackets

In the next tables each interval is [a/D,b/D] with D=2³²⁵. The last two columns are certified upper bounds on the monic and original midpoint residual multiplied by 2³⁰⁰. A zero is an exact root at the midpoint. These are brackets in the original polynomial variable.

| Classical case | Coefficients, ascending powers | Distinct real roots |
| --- | --- | --- |
| classical-1 | -1, -1, 0, 0, 0, 1 | 1 |
| classical-2 | 1/2, 4, 0, -5, 0, 1 | 5 |
| classical-3 | -12, 4, 15, -5, -3, 1 | 5 |
| classical-4 | -4, 20, 0, -10, 0, 1 | 5 |
| classical-5 | -239/2, 94, 51, -23, -3, 1 | 5 |
| classical-6 | 287/2, 108, -64, -25, 4, 1 | 5 |
| classical-7 | -1439/3, 104, 140, -30, -5, 1 | 5 |
| classical-8 | 838/3, -54, -187, -43, 3, 1 | 5 |

| Case | Root | a | b | Multiplicity | Monic units | Original units |
| --- | --- | --- | --- | --- | --- | --- |
| classical-1 | 1 | 79787077265449412898509835824663999972953663156812888864296779980872354450153803622769281933914114 | 79787077265449412898509835824663999972953663156812888864296779980872354450153803622769281933914132 | 1 | 1 | 1 |
| classical-2 | 1 | -138069462880332047689160189108709843685653798984717710841430290321882990712118277648712847836073862 | -138069462880332047689160189108709843685653798984717710841430290321882990712118277648712847836073844 | 1 | 1 | 1 |
| classical-2 | 2 | -62147557795152914630535543944701195556188766430009301796046738503599822014260564180954481262015561 | -62147557795152914630535543944701195556188766430009301796046738503599822014260564180954481262015543 | 1 | 1 | 1 |
| classical-2 | 3 | -8720824256206313420109063566660037004167374101374455543324012930837312336647770678332346042773015 | -8720824256206313420109063566660037004167374101374455543324012930837312336647770678332346042772997 | 1 | 1 | 1 |
| classical-2 | 4 | 73725369430870591347556526527262744200785969330391151273936802979394733656790766410376540517694692 | 73725369430870591347556526527262744200785969330391151273936802979394733656790766410376540517694710 | 1 | 1 | 1 |
| classical-2 | 5 | 135212475500820684392248270092808332045223970185710316906864238776925391406235846097623134623167700 | 135212475500820684392248270092808332045223970185710316906864238776925391406235846097623134623167718 | 1 | 1 | 1 |
| classical-3 | 1 | -136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940873 | -136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940855 | 1 | 0 | 0 |
| classical-3 | 2 | -68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970440 | -68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970424 | 1 | 0 | 0 |
| classical-3 | 3 | 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970423 | 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970441 | 1 | 0 | 0 |
| classical-3 | 4 | 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940855 | 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940873 | 1 | 0 | 0 |
| classical-3 | 5 | 205054755448407367909922083792277003001859634146238665914915994350933093674941492802204360345911288 | 205054755448407367909922083792277003001859634146238665914915994350933093674941492802204360345911304 | 1 | 0 | 0 |
| classical-4 | 1 | -179071397488792828643887988603893386232889281381531434063784990380431790781634909112515094612769771 | -179071397488792828643887988603893386232889281381531434063784990380431790781634909112515094612769753 | 1 | 1 | 1 |
| classical-4 | 2 | -124632488086455865175270579516009628970186109244074085091071003862001402552434493050855866206656691 | -124632488086455865175270579516009628970186109244074085091071003862001402552434493050855866206656674 | 1 | 1 | 1 |
| classical-4 | 3 | 13960278025439329545046323816785413797201819872696661543136196638657624087538502413218734762048227 | 13960278025439329545046323816785413797201819872696661543136196638657624087538502413218734762048245 | 1 | 1 | 1 |
| classical-4 | 4 | 102044283748896760768672395295503708721344828926554545420206392710793660241707862308978482249662760 | 102044283748896760768672395295503708721344828926554545420206392710793660241707862308978482249662777 | 1 | 1 | 1 |
| classical-4 | 5 | 187699323800912603505439849007613892684528741826354312191513404892981909004823037441173743807715431 | 187699323800912603505439849007613892684528741826354312191513404892981909004823037441173743807715449 | 1 | 1 | 1 |
| classical-5 | 1 | -273460546868174031634006206729122613101110917381895667339308748186788974903280604981765409577672182 | -273460546868174031634006206729122613101110917381895667339308748186788974903280604981765409577672164 | 1 | 1 | 1 |
| classical-5 | 2 | -136540359921432696196788421235712661408657498521197465958226097029446327421207758765057908394328793 | -136540359921432696196788421235712661408657498521197465958226097029446327421207758765057908394328775 | 1 | 1 | 1 |
| classical-5 | 3 | 68067042498577030483682365827920948824368071249716127739803166581730442056846120791873174078843286 | 68067042498577030483682365827920948824368071249716127739803166581730442056846120791873174078843304 | 1 | 1 | 1 |
| classical-5 | 4 | 205298570754886318336255591753587871513517754899563075867939633987142095673706951002415117448660937 | 205298570754886318336255591753587871513517754899563075867939633987142095673706951002415117448660955 | 1 | 1 | 1 |
| classical-5 | 5 | 341690048984550746920778754175603457173742223900052595604708038998295858268876784754739386790408004 | 341690048984550746920778754175603457173742223900052595604708038998295858268876784754739386790408022 | 1 | 1 | 1 |
| classical-6 | 1 | -410081022066129868104316036397549592557072015506258194197708038843387707778813225223678064640657570 | -410081022066129868104316036397549592557072015506258194197708038843387707778813225223678064640657552 | 1 | 1 | 1 |
| classical-6 | 2 | -205217300439125177705788016798960743261175377739113745622974691392644849178375425296314905544921288 | -205217300439125177705788016798960743261175377739113745622974691392644849178375425296314905544921270 | 1 | 1 | 1 |
| classical-6 | 3 | -68123872447073137710394886729795207290067001764751599708020186553043165138902266445454541812001497 | -68123872447073137710394886729795207290067001764751599708020186553043165138902266445454541812001480 | 1 | 1 | 1 |
| classical-6 | 4 | 136560724039098936134607698488238931642105230610416587483890366530972858757241706242778196951168334 | 136560724039098936134607698488238931642105230610416587483890366530972858757241706242778196951168351 | 1 | 1 | 1 |
| classical-6 | 5 | 273455130315352756839328463048363940797062985538055397491591224456858738438927220319730167918530247 | 273455130315352756839328463048363940797062985538055397491591224456858738438927220319730167918530265 | 1 | 1 | 1 |
| classical-7 | 1 | -341768883604320355683632655126473680384281477907652186461528620424762111919193345619187171020867254 | -341768883604320355683632655126473680384281477907652186461528620424762111919193345619187171020867236 | 1 | 1 | 1 |
| classical-7 | 2 | -136663610212239318668233899569186900567963804872843198466713254554965661898725507034286287468874893 | -136663610212239318668233899569186900567963804872843198466713254554965661898725507034286287468874875 | 1 | 1 | 1 |
| classical-7 | 3 | 136601510600094619022663787719721872973790453182952420034029618361264691589953374513580369825452709 | 136601510600094619022663787719721872973790453182952420034029618361264691589953374513580369825452727 | 1 | 1 | 1 |
| classical-7 | 4 | 273511776319522027781030448525039440475970370346003813510143049998802482784192436944033617054401710 | 273511776319522027781030448525039440475970370346003813510143049998802482784192436944033617054401728 | 1 | 1 | 1 |
| classical-7 | 5 | 410077132644288640731375791438027605838917182828603594575595863871215755568675529199533405519739845 | 410077132644288640731375791438027605838917182828603594575595863871215755568675529199533405519739863 | 1 | 1 | 1 |
| classical-8 | 1 | -341545924330921477930356607696422964047646727649613402347748024281668680389524705702996336592587710 | -341545924330921477930356607696422964047646727649613402347748024281668680389524705702996336592587692 | 1 | 1 | 1 |
| classical-8 | 2 | -273821128531572062470186424568579027691662641215768431381029677825392397680200013699057511342324384 | -273821128531572062470186424568579027691662641215768431381029677825392397680200013699057511342324366 | 1 | 1 | 1 |
| classical-8 | 3 | -136422335986463978867554888725404191600550224244827276881878214406210865133406412742547730073503172 | -136422335986463978867554888725404191600550224244827276881878214406210865133406412742547730073503154 | 1 | 1 | 1 |
| classical-8 | 4 | 68267144846252420740274549803699269985480813414747401334728664274214184244797060025108866629425315 | 68267144846252420740274549803699269985480813414747401334728664274214184244797060025108866629425333 | 1 | 1 | 1 |
| classical-8 | 5 | 478467488554297730617901287394429910352519145549223043361011257888124665283392579317288351033078611 | 478467488554297730617901287394429910352519145549223043361011257888124665283392579317288351033078629 | 1 | 1 | 1 |
| xi/n=0 | 1 | -6079540029144882004820606239425172275200478926988505257030306582364513691740439987566243395522841067 | -6079540029144882004820606239425172275200478926988505257030306582364513691740439987566243395522841049 | 1 | 1 | 1 |
| xi/n=0 | 2 | -4781510816209270838972134420636767929596186858426978770978392079287912248182300738179802198159136364 | -4781510816209270838972134420636767929596186858426978770978392079287912248182300738179802198159136346 | 1 | 1 | 1 |
| xi/n=0 | 3 | -3671748922733529942575740477611115687652778195192857429386439153000189451275589503902285602248067317 | -3671748922733529942575740477611115687652778195192857429386439153000189451275589503902285602248067299 | 1 | 1 | 1 |
| xi/n=0 | 4 | -2630967462555728849334719519673278496435954141016994092079420443079830110715340581747556217057981778 | -2630967462555728849334719519673278496435954141016994092079420443079830110715340581747556217057981760 | 1 | 1 | 1 |
| xi/n=0 | 5 | -1505809406590064615468043245228615651520618799122517715583355161333764707844266355131064223573734887 | -1505809406590064615468043245228615651520618799122517715583355161333764707844266355131064223573734870 | 1 | 1 | 1 |
| xi/n=1 | 1 | -6226203903556039542655996951966018447399880883679492613983962331080306051809139933792133048703603957 | -6226203903556039542655996951966018447399880883679492613983962331080306051809139933792133048703603939 | 1 | 1 | 1 |
| xi/n=1 | 2 | -4932925627509987676068573453049602884952466054707060951095922609583395464784615358050394689265973657 | -4932925627509987676068573453049602884952466054707060951095922609583395464784615358050394689265973639 | 1 | 1 | 1 |
| xi/n=1 | 3 | -3829109104310124098670461682008022769380556076273692155205607721450132554099567783828958667348351323 | -3829109104310124098670461682008022769380556076273692155205607721450132554099567783828958667348351305 | 1 | 1 | 1 |
| xi/n=1 | 4 | -2793023453122392391438777065819683465430651443135641358134725966691003769865702499764865711870201681 | -2793023453122392391438777065819683465430651443135641358134725966691003769865702499764865711870201663 | 1 | 1 | 1 |
| xi/n=1 | 5 | -1695073740354149170247999429462634767655178543729076140901320818036111328900699979509253755983194215 | -1695073740354149170247999429462634767655178543729076140901320818036111328900699979509253755983194197 | 1 | 1 | 1 |
| xi/n=2 | 1 | -6367965489105536113776277701857333934397688864252381289134467997019865094671102174786649061267219218 | -6367965489105536113776277701857333934397688864252381289134467997019865094671102174786649061267219200 | 1 | 1 | 1 |
| xi/n=2 | 2 | -5078668424759154783094047832268815934756631185264322538845022642360308617697874401578002458033642237 | -5078668424759154783094047832268815934756631185264322538845022642360308617697874401578002458033642219 | 1 | 1 | 1 |
| xi/n=2 | 3 | -3979537169984387253298618757067537495704137731555959717412963674390298567979725257543355946264479026 | -3979537169984387253298618757067537495704137731555959717412963674390298567979725257543355946264479008 | 1 | 1 | 1 |
| xi/n=2 | 4 | -2947970175403796960075764338444158303531582012943721390825956556360481918765309861891194152342926751 | -2947970175403796960075764338444158303531582012943721390825956556360481918765309861891194152342926733 | 1 | 1 | 1 |
| xi/n=2 | 5 | -1868493015764540381113545205880373426450649223871354400373678155381209041017952145083965383964463965 | -1868493015764540381113545205880373426450649223871354400373678155381209041017952145083965383964463948 | 1 | 1 | 1 |
| xi/n=3 | 1 | -6505350183482682917727832792810876526416053934275736172142472765335037877076479826889207112515467004 | -6505350183482682917727832792810876526416053934275736172142472765335037877076479826889207112515466986 | 1 | 1 | 1 |
| xi/n=3 | 2 | -5219386501658991717178204774928840359275597797310639642267377462747996744502588010351188408133342430 | -5219386501658991717178204774928840359275597797310639642267377462747996744502588010351188408133342412 | 1 | 1 | 1 |
| xi/n=3 | 3 | -4124003736997371751998989886707197221755362193358422861441773248117846009201306379708838312369295093 | -4124003736997371751998989886707197221755362193358422861441773248117846009201306379708838312369295075 | 1 | 1 | 1 |
| xi/n=3 | 4 | -3096391522294616371211762016209849346576503314413354341321076618265086809763089429256831333157397813 | -3096391522294616371211762016209849346576503314413354341321076618265086809763089429256831333157397795 | 1 | 1 | 1 |
| xi/n=3 | 5 | -2029765097392257482029829463622790985544455847946939951927424050498126593571988692735831762813282967 | -2029765097392257482029829463622790985544455847946939951927424050498126593571988692735831762813282949 | 1 | 1 | 1 |
| xi/n=4 | 1 | -6638797491462552806795340336953144005472066307916579845237651466444532833480183276618969637937531172 | -6638797491462552806795340336953144005472066307916579845237651466444532833480183276618969637937531154 | 1 | 1 | 1 |
| xi/n=4 | 2 | -5355620168897321419735839378034696494782075435655425287104342455330174235509625222169168257698723551 | -5355620168897321419735839378034696494782075435655425287104342455330174235509625222169168257698723533 | 1 | 1 | 1 |
| xi/n=4 | 3 | -4263254148349922897586617620807042556446463977531734548779007177431194000216748439136910010154868956 | -4263254148349922897586617620807042556446463977531734548779007177431194000216748439136910010154868938 | 1 | 1 | 1 |
| xi/n=4 | 4 | -3238940958643771705886067156768473921009147415768201480584344664317309081825502315766834608715437503 | -3238940958643771705886067156768473921009147415768201480584344664317309081825502315766834608715437485 | 1 | 1 | 1 |
| xi/n=4 | 5 | -2181395998115666044297018110086587324247835438489004811110646940252631171770974753016647254084259530 | -2181395998115666044297018110086587324247835438489004811110646940252631171770974753016647254084259512 | 1 | 1 | 1 |
| xi/n=5 | 1 | -6768679040322018891691251009258034039942755007795814347955564006136733096196061167360968288950993639 | -6768679040322018891691251009258034039942755007795814347955564006136733096196061167360968288950993621 | 1 | 1 | 1 |
| xi/n=5 | 2 | -5487823754023577626283387558460623795968028520503242201636635878924161992977114999419126622606630482 | -5487823754023577626283387558460623795968028520503242201636635878924161992977114999419126622606630464 | 1 | 1 | 1 |
| xi/n=5 | 3 | -4397884636970515340784542817418832648032951954400407386122957221482907880658987778626928939957341123 | -4397884636970515340784542817418832648032951954400407386122957221482907880658987778626928939957341105 | 1 | 1 | 1 |
| xi/n=5 | 4 | -3376239225679555887668603650315610866217443461337747630382399514259475420486932946877676219659769792 | -3376239225679555887668603650315610866217443461337747630382399514259475420486932946877676219659769774 | 1 | 1 | 1 |
| xi/n=5 | 5 | -2325156890475150479818724636482116725134267436127337322925465351355460132482869421720694281369564312 | -2325156890475150479818724636482116725134267436127337322925465351355460132482869421720694281369564294 | 1 | 1 | 1 |
| xi/n=6 | 1 | -6895312120969129000723162801595015472431405161707483103450423169651755351011478767248224264323987115 | -6895312120969129000723162801595015472431405161707483103450423169651755351011478767248224264323987097 | 1 | 1 | 1 |
| xi/n=6 | 2 | -5616382449183993840387504986726916352471013225422324351618040265153659998425674050822939479487830868 | -5616382449183993840387504986726916352471013225422324351618040265153659998425674050822939479487830850 | 1 | 1 | 1 |
| xi/n=6 | 3 | -4528384922989236671315872874856358631779936475563414193605400040657531113002607537104584659797500554 | -4528384922989236671315872874856358631779936475563414193605400040657531113002607537104584659797500536 | 1 | 1 | 1 |
| xi/n=6 | 4 | -3508841171954900602754059395719922874660693797965426080848451885440067837308505755654125336600711640 | -3508841171954900602754059395719922874660693797965426080848451885440067837308505755654125336600711622 | 1 | 1 | 1 |
| xi/n=6 | 5 | -2462345530775174908512843313342989916098164705640502226222769109208927330626968366920697985997757200 | -2462345530775174908512843313342989916098164705640502226222769109208927330626968366920697985997757182 | 1 | 1 | 1 |
| xi/n=7 | 1 | -7018970011015606767891767782497965630731234027371349366019246482133082559819678633600791114789698139 | -7018970011015606767891767782497965630731234027371349366019246482133082559819678633600791114789698121 | 1 | 1 | 1 |
| xi/n=7 | 2 | -5741625532167588458507980787136412361117429909736084975373904825270178280191284712705276134143242410 | -5741625532167588458507980787136412361117429909736084975373904825270178280191284712705276134143242392 | 1 | 1 | 1 |
| xi/n=7 | 3 | -4655164594878586621622367711643382393704642078396401497221021318622047735740550814161358416728974185 | -4655164594878586621622367711643382393704642078396401497221021318622047735740550814161358416728974167 | 1 | 1 | 1 |
| xi/n=7 | 4 | -3637230459735144342021151849633192213665964231381355502345826207635085326786266887784194902868344262 | -3637230459735144342021151849633192213665964231381355502345826207635085326786266887784194902868344244 | 1 | 1 | 1 |
| xi/n=7 | 5 | -2593942379096225373931525593960327119705302817211469771781012635032744699705598286952291459482095185 | -2593942379096225373931525593960327119705302817211469771781012635032744699705598286952291459482095167 | 1 | 1 | 1 |
| xi/n=8 | 1 | -7139889949430859672514429146071248617601830980459136005264668546768954592562348070798312584473438382 | -7139889949430859672514429146071248617601830980459136005264668546768954592562348070798312584473438364 | 1 | 1 | 1 |
| xi/n=8 | 2 | -5863836701139794140028414811749083331898312026798969635877706130772362642823117630308163344651344451 | -5863836701139794140028414811749083331898312026798969635877706130772362642823117630308163344651344434 | 1 | 1 | 1 |
| xi/n=8 | 3 | -4778570828482359293557543564086217812248051114649079870162375533421364979302556946785883453480803237 | -4778570828482359293557543564086217812248051114649079870162375533421364979302556946785883453480803219 | 1 | 1 | 1 |
| xi/n=8 | 4 | -3761824705702603090111901855826606565208353930888760079303192532516867336582941744936724664063105588 | -3761824705702603090111901855826606565208353930888760079303192532516867336582941744936724664063105570 | 1 | 1 | 1 |
| xi/n=8 | 5 | -2720707677824759118502176300449998622405332607759790898240081713943137182544952485412022031414836863 | -2720707677824759118502176300449998622405332607759790898240081713943137182544952485412022031414836845 | 1 | 1 | 1 |
| xi/n=9 | 1 | -7258279373190202376764839848021083699583138679022347879911431744016432797912224375616217271502205509 | -7258279373190202376764839848021083699583138679022347879911431744016432797912224375616217271502205491 | 1 | 1 | 1 |
| xi/n=9 | 2 | -5983262183213944406861926895648486221181414539914117723673282267850581312358250910306394631281563689 | -5983262183213944406861926895648486221181414539914117723673282267850581312358250910306394631281563671 | 1 | 1 | 1 |
| xi/n=9 | 3 | -4898901016577097586581777491665635442745561503961007845862905123855896083782690114100904947127927652 | -4898901016577097586581777491665635442745561503961007845862905123855896083782690114100904947127927634 | 1 | 1 | 1 |
| xi/n=9 | 4 | -3882983786731761469501030023482910903543532206699663969322699829915539690204414491387098666959730017 | -3882983786731761469501030023482910903543532206699663969322699829915539690204414491387098666959729999 | 1 | 1 | 1 |
| xi/n=9 | 5 | -2843244087572602895955198976960187440396715312841111486100967823943212101631712987774164128569109253 | -2843244087572602895955198976960187440396715312841111486100967823943212101631712987774164128569109236 | 1 | 1 | 1 |
| xi/n=10 | 1 | -7374320850476448729522796805719323919516833747697425276145967374354317567474476888413400792643633043 | -7374320850476448729522796805719323919516833747697425276145967374354317567474476888413400792643633026 | 1 | 1 | 1 |
| xi/n=10 | 2 | -6100117140529401252981107937498956756899791752724185651024667702086183213347134293171402923782860005 | -6100117140529401252981107937498956756899791752724185651024667702086183213347134293171402923782859987 | 1 | 1 | 1 |
| xi/n=10 | 3 | -5016412154230436349197467219043089760163828260093025188877944282833888960968099125949424980223166871 | -5016412154230436349197467219043089760163828260093025188877944282833888960968099125949424980223166853 | 1 | 1 | 1 |
| xi/n=10 | 4 | -4001018392985773212358803660121616045942276092943645818563186486660638598575699656161688793821495353 | -4001018392985773212358803660121616045942276092943645818563186486660638598575699656161688793821495335 | 1 | 1 | 1 |
| xi/n=10 | 5 | -2962038464661969989763516907855122743382332572267092082547107713808588840121983530275231844630560788 | -2962038464661969989763516907855122743382332572267092082547107713808588840121983530275231844630560770 | 1 | 1 | 1 |
| zeta_Qi/n=0 | 1 | -1501798233436279387863964022797960704429352738694969061216227995096460832744107580163231764758659532 | -1501798233436279387863964022797960704429352738694969061216227995096460832744107580163231764758659514 | 1 | 1 | 1 |
| zeta_Qi/n=0 | 2 | -1175897515291730573658872214727431862650565409615637343447589741591279273177188474887946474833727674 | -1175897515291730573658872214727431862650565409615637343447589741591279273177188474887946474833727656 | 1 | 1 | 1 |
| zeta_Qi/n=0 | 3 | -898108614070119421862046885311282976442564476384446665202106907940235705010161171323928527184185598 | -898108614070119421862046885311282976442564476384446665202106907940235705010161171323928527184185580 | 1 | 1 | 1 |
| zeta_Qi/n=0 | 4 | -635027802450088885314980386365851648228654751680578935771926187867015599657099451097282456448037569 | -635027802450088885314980386365851648228654751680578935771926187867015599657099451097282456448037551 | 1 | 1 | 1 |
| zeta_Qi/n=0 | 5 | -313227529654256537587840018916489650537494683748521486617135118711899839200458557320243807287658915 | -313227529654256537587840018916489650537494683748521486617135118711899839200458557320243807287658897 | 1 | 1 | 1 |
| zeta_Qi/n=1 | 1 | -1539334903805608092588658348500031053428059735075238648412668687561860542968460766174863964396702969 | -1539334903805608092588658348500031053428059735075238648412668687561860542968460766174863964396702951 | 1 | 1 | 1 |
| zeta_Qi/n=1 | 2 | -1214733520116031208982661895628411405568489006225063582778425849326866174659771171870059303989570653 | -1214733520116031208982661895628411405568489006225063582778425849326866174659771171870059303989570635 | 1 | 1 | 1 |
| zeta_Qi/n=1 | 3 | -937936322949830586728673692142016462616043127113798908110295273914500149257098560363834643365660369 | -937936322949830586728673692142016462616043127113798908110295273914500149257098560363834643365660351 | 1 | 1 | 1 |
| zeta_Qi/n=1 | 4 | -676655997679047409694976133960183661619065522080503405035306621096534593750649747239667591949557738 | -676655997679047409694976133960183661619065522080503405035306621096534593750649747239667591949557720 | 1 | 1 | 1 |
| zeta_Qi/n=1 | 5 | -372950127470707103902163410235129241154483125704367365175622667154936080079533240352975740852887429 | -372950127470707103902163410235129241154483125704367365175622667154936080079533240352975740852887411 | 1 | 1 | 1 |
| zeta_Qi/n=2 | 1 | -1575542450067911151233768865847822525421885517137100066026191027446423561779031376792135507755385551 | -1575542450067911151233768865847822525421885517137100066026191027446423561779031376792135507755385533 | 1 | 1 | 1 |
| zeta_Qi/n=2 | 2 | -1252050488044335246918988110044157514045479810859662474006480626433803891536626869300902315709479136 | -1252050488044335246918988110044157514045479810859662474006480626433803891536626869300902315709479119 | 1 | 1 | 1 |
| zeta_Qi/n=2 | 3 | -976224943675750040594635699503217710582785681926030565318097174590484739508390525509363949242902426 | -976224943675750040594635699503217710582785681926030565318097174590484739508390525509363949242902408 | 1 | 1 | 1 |
| zeta_Qi/n=2 | 4 | -716362461902810716472585113881607330523277224470877722313862070582474255966960427617145671494794486 | -716362461902810716472585113881607330523277224470877722313862070582474255966960427617145671494794469 | 1 | 1 | 1 |
| zeta_Qi/n=2 | 5 | -425089159788774331191903303633770439249390185602905486983517718450793308222766311144435185771310911 | -425089159788774331191903303633770439249390185602905486983517718450793308222766311144435185771310893 | 1 | 1 | 1 |
| zeta_Qi/n=3 | 1 | -1610569235237538698383416108385305200983622197431302354352324166140834175599298942567943320225526468 | -1610569235237538698383416108385305200983622197431302354352324166140834175599298942567943320225526450 | 1 | 1 | 1 |
| zeta_Qi/n=3 | 2 | -1288019609960563277711274669904889898837107789657883206637627094128155548708635015816371749534192475 | -1288019609960563277711274669904889898837107789657883206637627094128155548708635015816371749534192458 | 1 | 1 | 1 |
| zeta_Qi/n=3 | 3 | -1013080649377109617991306274141545809486240390152585592398535521032470089429649877128031779015599168 | -1013080649377109617991306274141545809486240390152585592398535521032470089429649877128031779015599150 | 1 | 1 | 1 |
| zeta_Qi/n=3 | 4 | -754376946214790995750456043773827390140723255945878005438068793368440301479034116146426393461982484 | -754376946214790995750456043773827390140723255945878005438068793368440301479034116146426393461982466 | 1 | 1 | 1 |
| zeta_Qi/n=3 | 5 | -471781807784254511688225751819389775597853333413345726722975106459491490980430187758360015981179244 | -471781807784254511688225751819389775597853333413345726722975106459491490980430187758360015981179226 | 1 | 1 | 1 |
| zeta_Qi/n=4 | 1 | -1644538861865137726640277860354443084088925329917800072898289928145671639944988228214743228742950268 | -1644538861865137726640277860354443084088925329917800072898289928145671639944988228214743228742950250 | 1 | 1 | 1 |
| zeta_Qi/n=4 | 2 | -1322786421051718756629725559102943763784587494511698051777389986599606885980946184876999266366815721 | -1322786421051718756629725559102943763784587494511698051777389986599606885980946184876999266366815703 | 1 | 1 | 1 |
| zeta_Qi/n=4 | 3 | -1048625177690191524922611075693249007838150696822722410082062376008558008404243615017034756893119779 | -1048625177690191524922611075693249007838150696822722410082062376008558008404243615017034756893119761 | 1 | 1 | 1 |
| zeta_Qi/n=4 | 4 | -790880610949277995462095477056828875388883196857236829566733419346171589478702244472453814482160431 | -790880610949277995462095477056828875388883196857236829566733419346171589478702244472453814482160413 | 1 | 1 | 1 |
| zeta_Qi/n=4 | 5 | -514426017441342265172176828743634987477272471700473044453330806577470622224969429879982388430952721 | -514426017441342265172176828743634987477272471700473044453330806577470622224969429879982388430952703 | 1 | 1 | 1 |
| zeta_Qi/n=5 | 1 | -1677555343200917527481117584591478861035487180176849112621055395238657302000133696954436310540418416 | -1677555343200917527481117584591478861035487180176849112621055395238657302000133696954436310540418398 | 1 | 1 | 1 |
| zeta_Qi/n=5 | 2 | -1356474611206466242522973481896859646251398352355823999510549531466522566671124334184003646524773313 | -1356474611206466242522973481896859646251398352355823999510549531466522566671124334184003646524773295 | 1 | 1 | 1 |
| zeta_Qi/n=5 | 3 | -1082978517356215111467439198651583390212802159701150020113020701191560396172502827940218250702653770 | -1082978517356215111467439198651583390212802159701150020113020701191560396172502827940218250702653752 | 1 | 1 | 1 |
| zeta_Qi/n=5 | 4 | -826026665620795937681365707296527858018005931591189692987065759848903189252765998574045443159627391 | -826026665620795937681365707296527858018005931591189692987065759848903189252765998574045443159627373 | 1 | 1 | 1 |
| zeta_Qi/n=5 | 5 | -553965940114382959410058505210406075637083454346163147575000458629779561296358943265087538651376420 | -553965940114382959410058505210406075637083454346163147575000458629779561296358943265087538651376403 | 1 | 1 | 1 |
| zeta_Qi/n=6 | 1 | -1709707037006840350719163437596002956019335066177656716481719513574118728632658347057704870295481976 | -1709707037006840350719163437596002956019335066177656716481719513574118728632658347057704870295481958 | 1 | 1 | 1 |
| zeta_Qi/n=6 | 2 | -1389189631778486654905075821941208171191099474204231304625546264871998024756473982612823212191933746 | -1389189631778486654905075821941208171191099474204231304625546264871998024756473982612823212191933728 | 1 | 1 | 1 |
| zeta_Qi/n=6 | 3 | -1116251697089620681569635283685608437427468627628206246474827743813189753756434147486181277322572393 | -1116251697089620681569635283685608437427468627628206246474827743813189753756434147486181277322572375 | 1 | 1 | 1 |
| zeta_Qi/n=6 | 4 | -859948715369525126395306361264041182201230664258980753964386920269570035038033816446064550451271083 | -859948715369525126395306361264041182201230664258980753964386920269570035038033816446064550451271066 | 1 | 1 | 1 |
| zeta_Qi/n=6 | 5 | -591058044137482591259294004457098581548615057497742835996577602232788279606967852641339426606529292 | -591058044137482591259294004457098581548615057497742835996577602232788279606967852641339426606529274 | 1 | 1 | 1 |
| zeta_Qi/n=7 | 1 | -1741069660799793104155814539808796300265087213699864759897786956292993660888141101641648230287067443 | -1741069660799793104155814539808796300265087213699864759897786956292993660888141101641648230287067425 | 1 | 1 | 1 |
| zeta_Qi/n=7 | 2 | -1421021824579669734072565391395100664688826949049876156070746168668527163080979148453134394813672398 | -1421021824579669734072565391395100664688826949049876156070746168668527163080979148453134394813672380 | 1 | 1 | 1 |
| zeta_Qi/n=7 | 3 | -1148544428967410760438883221310767362910913366026392458653454958659646080411306634378584012739969680 | -1148544428967410760438883221310767362910913366026392458653454958659646080411306634378584012739969662 | 1 | 1 | 1 |
| zeta_Qi/n=7 | 4 | -892764427560999172160086939925623757816270161103502363432080002790124803878621324316373473382220823 | -892764427560999172160086939925623757816270161103502363432080002790124803878621324316373473382220805 | 1 | 1 | 1 |
| zeta_Qi/n=7 | 5 | -626171296082476161522550253956257092320461695166311636990268598194560719503488697992281747059923994 | -626171296082476161522550253956257092320461695166311636990268598194560719503488697992281747059923976 | 1 | 1 | 1 |
| zeta_Qi/n=8 | 1 | -1771708624529095415688471789314695453005511214025642487371794535565184540874098547181978081360260305 | -1771708624529095415688471789314695453005511214025642487371794535565184540874098547181978081360260287 | 1 | 1 | 1 |
| zeta_Qi/n=8 | 2 | -1452049029699544184657595140000219572322811525436448517433416860159322312014143917120377111279465486 | -1452049029699544184657595140000219572322811525436448517433416860159322312014143917120377111279465468 | 1 | 1 | 1 |
| zeta_Qi/n=8 | 3 | -1179944989391851328781017179217223968722964286329487905883522280640461251585181650227297906931449643 | -1179944989391851328781017179217223968722964286329487905883522280640461251585181650227297906931449625 | 1 | 1 | 1 |
| zeta_Qi/n=8 | 4 | -924577586777749981450354020706441122875105103833926536469512651296464076987958067418958820788414053 | -924577586777749981450354020706441122875105103833926536469512651296464076987958067418958820788414035 | 1 | 1 | 1 |
| zeta_Qi/n=8 | 5 | -659649332267437239523904450287348211879682599965372500917190678493431036966348631743203368340865566 | -659649332267437239523904450287348211879682599965372500917190678493431036966348631743203368340865548 | 1 | 1 | 1 |
| zeta_Qi/n=9 | 1 | -1801680853059311393501064402455500130305410979401325358175247729089091236857378844271047007383834509 | -1801680853059311393501064402455500130305410979401325358175247729089091236857378844271047007383834491 | 1 | 1 | 1 |
| zeta_Qi/n=9 | 2 | -1482338718836268884462784578324147763556159100383162581967915860844091439923973354219138910274023967 | -1482338718836268884462784578324147763556159100383162581967915860844091439923973354219138910274023950 | 1 | 1 | 1 |
| zeta_Qi/n=9 | 3 | -1210531051257342898279725681144976866747480713483006754490076639207710138393061047578067479167058626 | -1210531051257342898279725681144976866747480713483006754490076639207710138393061047578067479167058608 | 1 | 1 | 1 |
| zeta_Qi/n=9 | 4 | -955479648867125541826916159238625345490491226406960524315343870780685085876928191445131950653599993 | -955479648867125541826916159238625345490491226406960524315343870780685085876928191445131950653599975 | 1 | 1 | 1 |
| zeta_Qi/n=9 | 5 | -691750006285893342352733035492644288957023726728836073088179275704051816627739601829876231373229143 | -691750006285893342352733035492644288957023726728836073088179275704051816627739601829876231373229126 | 1 | 1 | 1 |
| zeta_Qi/n=10 | 1 | -1831036224163344575788739869311815403386853205167419551383449101219603867202034916063069114375246062 | -1831036224163344575788739869311815403386853205167419551383449101219603867202034916063069114375246044 | 1 | 1 | 1 |
| zeta_Qi/n=10 | 2 | -1511949727315525110230764734668002385085069159458868196496183533892080635556237508986697854110315361 | -1511949727315525110230764734668002385085069159458868196496183533892080635556237508986697854110315343 | 1 | 1 | 1 |
| zeta_Qi/n=10 | 3 | -1240370847198757925340212146707292355809904640154974216025270423478108022620722916836490241472664304 | -1240370847198757925340212146707292355809904640154974216025270423478108022620722916836490241472664286 | 1 | 1 | 1 |
| zeta_Qi/n=10 | 4 | -985551134999452903507269316053673600078689461720654733385907025536998112512872793048866952400409068 | -985551134999452903507269316053673600078689461720654733385907025536998112512872793048866952400409051 | 1 | 1 | 1 |
| zeta_Qi/n=10 | 5 | -722671118464478602904565699993050705587200929701839484454068342113888804345108972350126333585213244 | -722671118464478602904565699993050705587200929701839484454068342113888804345108972350126333585213226 | 1 | 1 | 1 |
| zeta_Qw/n=0 | 1 | -1681693200470191787715965125253471519280953125323985553841938380785827057851183928490867015048266988 | -1681693200470191787715965125253471519280953125323985553841938380785827057851183928490867015048266970 | 1 | 1 | 1 |
| zeta_Qw/n=0 | 2 | -1334295274649698305597252810377804873907162526131859398715592380418470778548950127390516505318907621 | -1334295274649698305597252810377804873907162526131859398715592380418470778548950127390516505318907603 | 1 | 1 | 1 |
| zeta_Qw/n=0 | 3 | -1036527463478386234708158941575753509344371396009378340736471987613669352226384973795277547942172948 | -1036527463478386234708158941575753509344371396009378340736471987613669352226384973795277547942172930 | 1 | 1 | 1 |
| zeta_Qw/n=0 | 4 | -752991915930580970684006098810937890825757051033026112879122900877863816957555255718354986422573704 | -752991915930580970684006098810937890825757051033026112879122900877863816957555255718354986422573686 | 1 | 1 | 1 |
| zeta_Qw/n=0 | 5 | -454335637282130051355142681302315900455891474596925572236690418022100614314865205873073823361207681 | -454335637282130051355142681302315900455891474596925572236690418022100614314865205873073823361207664 | 1 | 1 | 1 |
| zeta_Qw/n=1 | 1 | -1719471065206781584684612908520498702887273089502758592322694854858338709790484599381209624673205914 | -1719471065206781584684612908520498702887273089502758592322694854858338709790484599381209624673205896 | 1 | 1 | 1 |
| zeta_Qw/n=1 | 2 | -1373371397434034209142078723299021668114519360882918055083753498428310089394508591126714311154172137 | -1373371397434034209142078723299021668114519360882918055083753498428310089394508591126714311154172119 | 1 | 1 | 1 |
| zeta_Qw/n=1 | 3 | -1077001893543721498560332349536265545964974689085630795341198586584133330030821674938364614661991714 | -1077001893543721498560332349536265545964974689085630795341198586584133330030821674938364614661991696 | 1 | 1 | 1 |
| zeta_Qw/n=1 | 4 | -795974651831791660459992961440065501242892268920814009145596649587293439147049192968438269835536392 | -795974651831791660459992961440065501242892268920814009145596649587293439147049192968438269835536374 | 1 | 1 | 1 |
| zeta_Qw/n=1 | 5 | -501841981404774764951184731313260660235790510379568813504339897094995331707719833606378059283764256 | -501841981404774764951184731313260660235790510379568813504339897094995331707719833606378059283764239 | 1 | 1 | 1 |
| zeta_Qw/n=2 | 1 | -1756049694808891271768165724995398046371821317911846373652819919128756799591767475043770973031025207 | -1756049694808891271768165724995398046371821317911846373652819919128756799591767475043770973031025189 | 1 | 1 | 1 |
| zeta_Qw/n=2 | 2 | -1411050762985999100367603220418584392981391937245852788823705714247877226615259467625286929369083217 | -1411050762985999100367603220418584392981391937245852788823705714247877226615259467625286929369083199 | 1 | 1 | 1 |
| zeta_Qw/n=2 | 3 | -1115879812677267160394833660028693405007875916773951259358277471227018457023079035539662603723599296 | -1115879812677267160394833660028693405007875916773951259358277471227018457023079035539662603723599278 | 1 | 1 | 1 |
| zeta_Qw/n=2 | 4 | -836740502395458035387159757298803521077699013638959679732901737970444782435977007365560404448434485 | -836740502395458035387159757298803521077699013638959679732901737970444782435977007365560404448434467 | 1 | 1 | 1 |
| zeta_Qw/n=2 | 5 | -546070532020028678190166630496824160014967320495784535487345877636742534416850876393388855395593174 | -546070532020028678190166630496824160014967320495784535487345877636742534416850876393388855395593156 | 1 | 1 | 1 |
| zeta_Qw/n=3 | 1 | -1791551536522869246645910456059723808668145719883718670694389581814723719911997541399112131799485475 | -1791551536522869246645910456059723808668145719883718670694389581814723719911997541399112131799485457 | 1 | 1 | 1 |
| zeta_Qw/n=3 | 2 | -1447487987032844246330852923630158115055476620789816774402772577603452890350965949743153965961751206 | -1447487987032844246330852923630158115055476620789816774402772577603452890350965949743153965961751188 | 1 | 1 | 1 |
| zeta_Qw/n=3 | 3 | -1153330641550929694402555071935621382852409448425000675740861254516349190428115730403002860182079201 | -1153330641550929694402555071935621382852409448425000675740861254516349190428115730403002860182079184 | 1 | 1 | 1 |
| zeta_Qw/n=3 | 4 | -875651177357219561526275107741254223026749742745620041813645737847953411204863457266490847686115703 | -875651177357219561526275107741254223026749742745620041813645737847953411204863457266490847686115685 | 1 | 1 | 1 |
| zeta_Qw/n=3 | 5 | -587628346712637199684583206053943890745552878525063030136298169899603856862164027241708691660429480 | -587628346712637199684583206053943890745552878525063030136298169899603856862164027241708691660429462 | 1 | 1 | 1 |
| zeta_Qw/n=4 | 1 | -1826079852098091824689729384033297444620630448767163152398855948177340046694962170033299786371396710 | -1826079852098091824689729384033297444620630448767163152398855948177340046694962170033299786371396692 | 1 | 1 | 1 |
| zeta_Qw/n=4 | 2 | -1482811885550173496365973679359186797239874723809851575705383684930186779922335821483196292187932823 | -1482811885550173496365973679359186797239874723809851575705383684930186779922335821483196292187932805 | 1 | 1 | 1 |
| zeta_Qw/n=4 | 3 | -1189505134776912634484584589839344402162449356339196622377571735608027721847186904798041653808239181 | -1189505134776912634484584589839344402162449356339196622377571735608027721847186904798041653808239163 | 1 | 1 | 1 |
| zeta_Qw/n=4 | 4 | -912972221164323378763585749440211462453430614178999783528094947002432897394488978987387368751343047 | -912972221164323378763585749440211462453430614178999783528094947002432897394488978987387368751343029 | 1 | 1 | 1 |
| zeta_Qw/n=4 | 5 | -626971723201996894927238430210708577882383262770690163730016381815369078445979001142806827597602072 | -626971723201996894927238430210708577882383262770690163730016381815369078445979001142806827597602054 | 1 | 1 | 1 |
| zeta_Qw/n=5 | 1 | -1859722602250938098584297930837223309005290964928606878195759797811243749153910686826541359465619207 | -1859722602250938098584297930837223309005290964928606878195759797811243749153910686826541359465619189 | 1 | 1 | 1 |
| zeta_Qw/n=5 | 2 | -1517131043977244594813269943441585607157971648223264090311159403449089719428186713458222114703342243 | -1517131043977244594813269943441585607157971648223264090311159403449089719428186713458222114703342226 | 1 | 1 | 1 |
| zeta_Qw/n=5 | 3 | -1224534044489214528643051687644824799994814790782213685756386301194093229826029117684285932647468509 | -1224534044489214528643051687644824799994814790782213685756386301194093229826029117684285932647468491 | 1 | 1 | 1 |
| zeta_Qw/n=5 | 4 | -948908188326256105485192514524516456381075478887450180579361570505029560801403749124765683719506333 | -948908188326256105485192514524516456381075478887450180579361570505029560801403749124765683719506315 | 1 | 1 | 1 |
| zeta_Qw/n=5 | 5 | -664449292694380880297720002239240816809770304969632474484182150822221524602486489212472977202907574 | -664449292694380880297720002239240816809770304969632474484182150822221524602486489212472977202907556 | 1 | 1 | 1 |
| zeta_Qw/n=6 | 1 | -1892555390434491207558896576915990009281516814285041796403782518249917056275297789665286927684500697 | -1892555390434491207558896576915990009281516814285041796403782518249917056275297789665286927684500679 | 1 | 1 | 1 |
| zeta_Qw/n=6 | 2 | -1550537918802335301360823518672440718548954893578743846002404141431557719949606456992909416869606332 | -1550537918802335301360823518672440718548954893578743846002404141431557719949606456992909416869606314 | 1 | 1 | 1 |
| zeta_Qw/n=6 | 3 | -1258529832568163505212921183988612797536756016552653845368923014534185598060815746993600408010153580 | -1258529832568163505212921183988612797536756016552653845368923014534185598060815746993600408010153562 | 1 | 1 | 1 |
| zeta_Qw/n=6 | 4 | -983622124187160022612829307351980871567213090972100015639601768840053279510897872554929295321240657 | -983622124187160022612829307351980871567213090972100015639601768840053279510897872554929295321240639 | 1 | 1 | 1 |
| zeta_Qw/n=6 | 5 | -700331975385158675083420148228999768676537812150835340669526262256276190745355985283597158358707414 | -700331975385158675083420148228999768676537812150835340669526262256276190745355985283597158358707396 | 1 | 1 | 1 |
| zeta_Qw/n=7 | 1 | -1924643727510354992695592109758455404064785710251710313210405455955918888636930081810575024003553985 | -1924643727510354992695592109758455404064785710251710313210405455955918888636930081810575024003553967 | 1 | 1 | 1 |
| zeta_Qw/n=7 | 2 | -1583111931778850126296434910227895199528891694220472575117945430548224155801821083914410164788106700 | -1583111931778850126296434910227895199528891694220472575117945430548224155801821083914410164788106683 | 1 | 1 | 1 |
| zeta_Qw/n=7 | 3 | -1291589182018641393930402991556781750925086808836560682095892100894552127975605014995636387681287232 | -1291589182018641393930402991556781750925086808836560682095892100894552127975605014995636387681287214 | 1 | 1 | 1 |
| zeta_Qw/n=7 | 4 | -1017247203655334324882641319178119959290645896147221443888960819152399056795631086951617608211685387 | -1017247203655334324882641319178119959290645896147221443888960819152399056795631086951617608211685370 | 1 | 1 | 1 |
| zeta_Qw/n=7 | 5 | -734833813141249294402085258546569143904857524362631259851728359873472739467453458239192631815713408 | -734833813141249294402085258546569143904857524362631259851728359873472739467453458239192631815713391 | 1 | 1 | 1 |
| zeta_Qw/n=8 | 1 | -1956044797161918356180248328080976436521822719962217489838265483143755767426368886721547910516738360 | -1956044797161918356180248328080976436521822719962217489838265483143755767426368886721547910516738343 | 1 | 1 | 1 |
| zeta_Qw/n=8 | 2 | -1614921848492964756762098272346320917634476492850796968164205002165080439278215145019159455238510214 | -1614921848492964756762098272346320917634476492850796968164205002165080439278215145019159455238510196 | 1 | 1 | 1 |
| zeta_Qw/n=8 | 3 | -1323795475107696217688503353069376336175833933404869625751509881487984560462101375472276520039987059 | -1323795475107696217688503353069376336175833933404869625751509881487984560462101375472276520039987041 | 1 | 1 | 1 |
| zeta_Qw/n=8 | 4 | -1049894186890369208754656314185805235042394647087206465544485490904986812618269753809268119935987979 | -1049894186890369208754656314185805235042394647087206465544485490904986812618269753809268119935987961 | 1 | 1 | 1 |
| zeta_Qw/n=8 | 5 | -768126572023453205254779642900269158711647202541085225119347895654419421733334000902378050087747373 | -768126572023453205254779642900269158711647202541085225119347895654419421733334000902378050087747355 | 1 | 1 | 1 |
| zeta_Qw/n=9 | 1 | -1986808848573998379432599347120423888240571745949906509005506005464937014530432071082150776796569358 | -1986808848573998379432599347120423888240571745949906509005506005464937014530432071082150776796569341 | 1 | 1 | 1 |
| zeta_Qw/n=9 | 2 | -1646027634736450332142017247676795908426435999796451163068395265177181712172904706928525069759248908 | -1646027634736450332142017247676795908426435999796451163068395265177181712172904706928525069759248890 | 1 | 1 | 1 |
| zeta_Qw/n=9 | 3 | -1355220971030319317972782103607031401267491397041394720621110808980759122687937616666635353218561736 | -1355220971030319317972782103607031401267491397041394720621110808980759122687937616666635353218561718 | 1 | 1 | 1 |
| zeta_Qw/n=9 | 4 | -1081656485557571433043528964557298033092085578684165520315474657791790278048033681730552478883592972 | -1081656485557571433043528964557298033092085578684165520315474657791790278048033681730552478883592954 | 1 | 1 | 1 |
| zeta_Qw/n=9 | 5 | -800350099094561072832265086519768592064803139945858154552629748559911431046417321575075993457813869 | -800350099094561072832265086519768592064803139945858154552629748559911431046417321575075993457813851 | 1 | 1 | 1 |
| zeta_Qw/n=10 | 1 | -2016980307042553755210805862188658076974667429028235311092140320592847408050382526951131879762255415 | -2016980307042553755210805862188658076974667429028235311092140320592847408050382526951131879762255397 | 1 | 1 | 1 |
| zeta_Qw/n=10 | 2 | -1676481923824609253147424270168958081504520899551366859323036370999938435624400998200112135450145430 | -1676481923824609253147424270168958081504520899551366859323036370999938435624400998200112135450145412 | 1 | 1 | 1 |
| zeta_Qw/n=10 | 3 | -1385928633393797436185351216391573538573403163420269056840749257390422612184223210700158947179090983 | -1385928633393797436185351216391573538573403163420269056840749257390422612184223210700158947179090965 | 1 | 1 | 1 |
| zeta_Qw/n=10 | 4 | -1112613770863688596224059417475107940203675661343256391474927176541575362115023226691189368624856501 | -1112613770863688596224059417475107940203675661343256391474927176541575362115023226691189368624856483 | 1 | 1 | 1 |
| zeta_Qw/n=10 | 5 | -831619769522141317497709577930758670136917829773920392979826524144942216155696878020361109294398290 | -831619769522141317497709577930758670136917829773920392979826524144942216155696878020361109294398272 | 1 | 1 | 1 |
| multiplicity-control | 1 | -136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940872 | -136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940856 | 3 | 0 | 0 |
| multiplicity-control | 2 | 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970424 | 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970440 | 2 | 0 | 0 |

### Square-shell block sums and signed increments

| Block | Min z | Min .45 | Min .40 | Min .38 | ΣD_z/ΣT | Max D_z/T | At N | Min Δ | Max Δ | Max deficit/√T |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [4000, 4063] | 319 | 238 | 149 | 149 | 44799/67889 | 718/1037 | 4000 | -41 | 47 | 1.297454 |
| [10000, 10099] | 717 | 559 | 314 | 258 | 32599/48366 | 1703/2420 | 10078 | -90 | 97 | 1.450395 |
| [32768, 32831] | 2235 | 1682 | 993 | 710 | 297179/445233 | 1568/2313 | 32800 | -148 | 136 | 0.940494 |
| [50000, 50063] | 3201 | 2357 | 1530 | 1123 | 223472/329575 | 644/935 | 50005 | -138 | 136 | 1.131181 |
| [65536, 65599] | 4142 | 3045 | 1976 | 1395 | 190112/280769 | 8989/13131 | 65557 | -152 | 168 | 0.938532 |
| [100000, 100015] | 6216 | 4554 | 2730 | 2166 | 208621/308972 | 13099/19318 | 100011 | -110 | 136 | 0.402564 |

| Block | θ | Joined | Prebirth | Promotion | Square seams | Head change | Exact shell sum |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [4000, 4063] | 38 | 56407 | 85 | 0 | 3 | 0 | 56319 |
| [4000, 4063] | 40 | 56407 | 85 | 0 | 3 | 0 | 56319 |
| [4000, 4063] | 45 | 49973 | 69 | 0 | 0 | 0 | 49904 |
| [4000, 4063] | 50 | 44865 | 66 | 0 | 0 | 0 | 44799 |
| [10000, 10099] | 38 | 209489 | 191 | 0 | 5 | 0 | 209293 |
| [10000, 10099] | 40 | 203822 | 175 | 0 | 4 | 0 | 203643 |
| [10000, 10099] | 45 | 180025 | 156 | 0 | 3 | 0 | 179866 |
| [10000, 10099] | 50 | 163106 | 111 | 0 | 0 | 0 | 162995 |
| [32768, 32831] | 38 | 393766 | 65 | 0 | 2 | 0 | 393699 |
| [32768, 32831] | 40 | 373694 | 64 | 0 | 1 | 0 | 373629 |
| [32768, 32831] | 45 | 331314 | 56 | 0 | 0 | 0 | 331258 |
| [32768, 32831] | 50 | 297224 | 45 | 0 | 0 | 0 | 297179 |
| [50000, 50063] | 38 | 578443 | 56 | 0 | 2 | 0 | 578385 |
| [50000, 50063] | 40 | 554246 | 56 | 0 | 2 | 0 | 554188 |
| [50000, 50063] | 45 | 499930 | 52 | 0 | 1 | 0 | 499877 |
| [50000, 50063] | 50 | 446986 | 42 | 0 | 0 | 0 | 446944 |
| [65536, 65599] | 38 | 745459 | 83 | 0 | 2 | 0 | 745374 |
| [65536, 65599] | 40 | 707358 | 81 | 0 | 2 | 0 | 707275 |
| [65536, 65599] | 45 | 639857 | 76 | 0 | 1 | 0 | 639780 |
| [65536, 65599] | 50 | 570408 | 72 | 0 | 0 | 0 | 570336 |
| [100000, 100015] | 38 | 272263 | 1 | 0 | 2 | 0 | 272260 |
| [100000, 100015] | 40 | 263298 | 1 | 0 | 1 | 0 | 263296 |
| [100000, 100015] | 45 | 234488 | 1 | 0 | 0 | 0 | 234487 |
| [100000, 100015] | 50 | 208622 | 1 | 0 | 0 | 0 | 208621 |

| Block | Δ(T−D_z) in consecutive shell order |
| --- | --- |
| [4000, 4063] | 28, 38, -3, -41, 25, -23, 13, 35, -22, -22, -19, 47, -1, -25, 24, -25, 3, -17, 15, 1, -5, 7, 0, 23, 12, -11, -5, 14, -36, 1, 7, 30, -24, -20, 41, 2, -37, 14, -25, 1, 14, -9, 44, -39, 24, 8, -25, -4, 28, -36, 0, 34, -21, 23, -22, -10, 40, -15, -10, 12, -14, -7, 9 |
| [10000, 10099] | 32, -34, 14, 7, 54, -23, -46, 23, 7, 1, -8, 9, 33, -35, -23, -9, -14, 80, -32, -11, 10, 18, -28, 24, -40, 23, -7, -11, -31, 37, 19, -12, -36, 67, -34, 3, 32, -43, -5, 17, 23, -21, 8, -52, 61, 10, -31, 6, -1, -17, 32, 2, -18, 29, -57, 19, 24, -1, -70, 97, -53, 56, -63, 24, -10, 50, -59, 16, 4, 39, -53, -19, 9, 1, 7, 37, -9, -90, 94, -1, -23, 13, -20, 9, -4, -17, 35, -27, 23, -36, -1, 52, -35, 32, -32, 8, 27, -19, -20 |
| [32768, 32831] | 5, -22, 67, 14, -63, 136, -113, 117, -148, 36, -59, 107, -47, -38, 35, -5, -48, 67, -27, 22, -32, -13, -1, 66, -8, -50, 12, 117, -111, 50, -20, -95, 107, -24, -71, 91, -8, 54, -81, -2, 12, -11, 85, -52, -20, -8, 34, -78, 15, 19, -19, 21, -5, 10, 40, 0, -18, 3, -75, 12, 120, -99, 70 |
| [50000, 50063] | 69, -47, -4, -2, -80, 100, -19, 89, -68, 5, 33, -2, -69, 108, -47, 1, 47, -101, -33, 100, -93, 58, 84, -111, 24, -22, -57, 122, 40, -60, -47, 31, 6, 5, -65, 26, 100, 2, -138, 136, -72, -25, 20, 74, -112, 8, 14, 115, -88, 31, -30, 49, -112, 113, -92, 74, 49, -101, 37, -72, 101, -112, 72 |
| [65536, 65599] | 24, -52, 111, -87, -8, -33, 12, -12, 19, 53, -62, 14, -68, 67, -13, 39, -50, 126, -8, -129, -67, 96, 3, 32, -128, 146, 40, -8, -93, 39, 49, -113, 74, 38, -32, -101, 168, -152, -1, -35, 100, 10, 68, -45, -78, 124, -129, -24, -31, 79, 1, -11, 60, -55, 61, -13, -19, -64, 10, 8, -22, 21, -4 |
| [100000, 100015] | -10, 136, -93, 24, -77, -1, 100, 42, -110, -27, -12, 111, -103, -11, 66 |

### Phase discrepancy and hybrid bound tests

A hybrid passes when its upper debit is strictly less than the physical T. The pure inclusion–exclusion (IE) and maximum cyclic slot tests are certified integer bounds. The F model column uses the outward upper endpoint of its leading term plus exact narrow counts. The final column gives the highest full certified cyclic-wide/exact-narrow ratio as an exact fraction. All combinations were tested on 372 shells.

| θ×100 | δ | IE wide only | Cyclic wide only | IE + exact | Cyclic + exact | Cyclic + phase-free | F model + exact | Max cyclic + exact |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 50 | .15 | 0 | 0 | 0 | 0 | 0 | 0 | 28913/19240 |
| 50 | .25 | 64 | 372 | 0 | 0 | 0 | 0 | 23339/19308 |
| 50 | .35 | 372 | 372 | 57 | 372 | 0 | 0 | 18899/19308 |
| 45 | .15 | 0 | 0 | 0 | 0 | 0 | 0 | 29373/19240 |
| 45 | .25 | 64 | 372 | 0 | 0 | 0 | 0 | 6040/4827 |
| 45 | .35 | 372 | 372 | 0 | 228 | 0 | 0 | 20041/19308 |
| 40 | .15 | 0 | 0 | 0 | 0 | 0 | 0 | 29889/19240 |
| 40 | .25 | 64 | 372 | 0 | 0 | 0 | 0 | 4163/3218 |
| 40 | .35 | 372 | 372 | 0 | 57 | 0 | 0 | 21211/19308 |
| 38 | .15 | 0 | 0 | 0 | 0 | 0 | 0 | 15019/9620 |
| 38 | .25 | 64 | 372 | 0 | 0 | 0 | 0 | 25207/19308 |
| 38 | .35 | 372 | 372 | 0 | 53 | 0 | 0 | 5389/4827 |

For each block and head the signed and absolute discrepancies are aggregated across the four dyadic source bands and the two chiralities. Each cell gives [lower,upper] in units of 2⁻²⁴. The source-level exact rational expressions and their independent outward rounding are in B_pre.discrepancy.

| Start | θ×100 | q band | Chirality | Total incidences | Signed error ticks | Absolute error ticks |
| --- | --- | --- | --- | --- | --- | --- |
| 4000 | 50 | z–.60 | W+ | 4817 | 536733497, 536733945 | 10240998456, 10240998904 |
| 4000 | 50 | z–.60 | W− | 6542 | 991388578, 991389154 | 12964734826, 12964735402 |
| 4000 | 50 | .60–.75 | W+ | 7124 | 317160657, 317162513 | 29913653477, 29913655333 |
| 4000 | 50 | .60–.75 | W− | 7813 | 942299299, 942301410 | 32780188090, 32780190201 |
| 4000 | 50 | .75–.88 | W+ | 5308 | -1066716790, -1066712268 | 47336997801, 47337002323 |
| 4000 | 50 | .75–.88 | W− | 5083 | -1143682867, -1143678427 | 46122727585, 46122732025 |
| 4000 | 50 | .88–1 | W+ | 4009 | -3389944465, -3389934408 | 81259517164, 81259527221 |
| 4000 | 50 | .88–1 | W− | 4103 | -4600433310, -4600422880 | 84012521943, 84012532373 |
| 4000 | 45 | z–.60 | W+ | 5291 | 249167836, 249168284 | 9801186023, 9801186471 |
| 4000 | 45 | z–.60 | W− | 7171 | 380442288, 380442864 | 11759839974, 11759840550 |
| 4000 | 45 | .60–.75 | W+ | 7854 | 329283371, 329285227 | 28538681363, 28538683219 |
| 4000 | 45 | .60–.75 | W− | 8595 | 704518183, 704520294 | 32123793657, 32123795768 |
| 4000 | 45 | .75–.88 | W+ | 5960 | 621961033, 621965555 | 47426806788, 47426811310 |
| 4000 | 45 | .75–.88 | W− | 5684 | 68915555, 68919995 | 45962356140, 45962360580 |
| 4000 | 45 | .88–1 | W+ | 4608 | -591990933, -591980876 | 84375031180, 84375041237 |
| 4000 | 45 | .88–1 | W− | 4741 | -1434286190, -1434275760 | 87282467884, 87282478314 |
| 4000 | 40 | z–.60 | W+ | 5950 | 22170656, 22171104 | 8689325014, 8689325462 |
| 4000 | 40 | z–.60 | W− | 8054 | -92155043, -92154467 | 10916058988, 10916059564 |
| 4000 | 40 | .60–.75 | W+ | 8822 | -184385047, -184383191 | 27013600334, 27013602190 |
| 4000 | 40 | .60–.75 | W− | 9636 | -121231764, -121229653 | 29975653214, 29975655325 |
| 4000 | 40 | .75–.88 | W+ | 6720 | 706307264, 706311786 | 47501595085, 47501599607 |
| 4000 | 40 | .75–.88 | W− | 6410 | 102575195, 102579635 | 45627472517, 45627476957 |
| 4000 | 40 | .88–1 | W+ | 5282 | 786065086, 786075143 | 86684597449, 86684607506 |
| 4000 | 40 | .88–1 | W− | 5445 | 55298164, 55308594 | 89224925132, 89224935562 |
| 4000 | 38 | z–.60 | W+ | 5950 | 22170656, 22171104 | 8689325014, 8689325462 |
| 4000 | 38 | z–.60 | W− | 8054 | -92155043, -92154467 | 10916058988, 10916059564 |
| 4000 | 38 | .60–.75 | W+ | 8822 | -184385047, -184383191 | 27013600334, 27013602190 |
| 4000 | 38 | .60–.75 | W− | 9636 | -121231764, -121229653 | 29975653214, 29975655325 |
| 4000 | 38 | .75–.88 | W+ | 6720 | 706307264, 706311786 | 47501595085, 47501599607 |
| 4000 | 38 | .75–.88 | W− | 6410 | 102575195, 102579635 | 45627472517, 45627476957 |
| 4000 | 38 | .88–1 | W+ | 5282 | 786065086, 786075143 | 86684597449, 86684607506 |
| 4000 | 38 | .88–1 | W− | 5445 | 55298164, 55308594 | 89224925132, 89224935562 |
| 10000 | 50 | z–.60 | W+ | 20130 | 2296621892, 2296623192 | 36729508195, 36729509495 |
| 10000 | 50 | z–.60 | W− | 23856 | 2041780171, 2041781771 | 43195923064, 43195924664 |
| 10000 | 50 | .60–.75 | W+ | 26155 | 2200188383, 2200193983 | 101547316286, 101547321886 |
| 10000 | 50 | .60–.75 | W− | 26006 | 2894517270, 2894523070 | 102147268816, 102147274616 |
| 10000 | 50 | .75–.88 | W+ | 18962 | -3875632491, -3875617458 | 164947872673, 164947887706 |
| 10000 | 50 | .75–.88 | W− | 18724 | -4778326027, -4778311063 | 164015961973, 164015976937 |
| 10000 | 50 | .88–1 | W+ | 14442 | -13776386660, -13776348562 | 300397755129, 300397793227 |
| 10000 | 50 | .88–1 | W− | 14720 | -14074171040, -14074132586 | 304306418502, 304306456956 |
| 10000 | 45 | z–.60 | W+ | 21881 | 254082566, 254083866 | 34449555776, 34449557076 |
| 10000 | 45 | z–.60 | W− | 25960 | 42267661, 42269261 | 41299804074, 41299805674 |
| 10000 | 45 | .60–.75 | W+ | 28628 | 2793397033, 2793402633 | 98895118041, 98895123641 |
| 10000 | 45 | .60–.75 | W− | 28372 | 1991756862, 1991762662 | 99119430514, 99119436314 |
| 10000 | 45 | .75–.88 | W+ | 21088 | 1630660584, 1630675617 | 166116784341, 166116799374 |
| 10000 | 45 | .75–.88 | W− | 20835 | 765774336, 765789300 | 164530622393, 164530637357 |
| 10000 | 45 | .88–1 | W+ | 16399 | -4929599502, -4929561404 | 313499969854, 313500007952 |
| 10000 | 45 | .88–1 | W− | 16703 | -5255950352, -5255911898 | 317002603849, 317002642303 |
| 10000 | 40 | z–.60 | W+ | 24717 | 67882200, 67883500 | 30410224196, 30410225496 |
| 10000 | 40 | z–.60 | W− | 29312 | -425123665, -425122065 | 36887556776, 36887558376 |
| 10000 | 40 | .60–.75 | W+ | 32156 | -191284008, -191278408 | 93900454560, 93900460160 |
| 10000 | 40 | .60–.75 | W− | 31919 | -219299718, -219293918 | 95505743463, 95505749263 |
| 10000 | 40 | .75–.88 | W+ | 23772 | 805888901, 805903934 | 166530290604, 166530305637 |
| 10000 | 40 | .75–.88 | W− | 23559 | 1052159975, 1052174939 | 164104121409, 164104136373 |
| 10000 | 40 | .88–1 | W+ | 18900 | 564416076, 564454174 | 324666508780, 324666546878 |
| 10000 | 40 | .88–1 | W− | 19308 | 1276308662, 1276347116 | 327571245770, 327571284224 |
| 10000 | 38 | z–.60 | W+ | 25402 | 43203904, 43205204 | 29446996487, 29446997787 |
| 10000 | 38 | z–.60 | W− | 30141 | -189002666, -189001066 | 36342998754, 36343000354 |
| 10000 | 38 | .60–.75 | W+ | 33055 | -99662338, -99656738 | 91558160989, 91558166589 |
| 10000 | 38 | .60–.75 | W− | 32807 | -202555621, -202549821 | 94482681980, 94482687780 |
| 10000 | 38 | .75–.88 | W+ | 24407 | 403252146, 403267179 | 166824556246, 166824571279 |
| 10000 | 38 | .75–.88 | W− | 24187 | 638188751, 638203715 | 163798653610, 163798668574 |
| 10000 | 38 | .88–1 | W+ | 19444 | 898862087, 898900185 | 326160909033, 326160947131 |
| 10000 | 38 | .88–1 | W− | 19850 | 1406832895, 1406871349 | 328516542998, 328516581452 |
| 32768 | 50 | z–.60 | W+ | 36979 | 6260262246, 6260263910 | 57152969664, 57152971328 |
| 32768 | 50 | z–.60 | W− | 40287 | 4104074799, 4104076655 | 63369537783, 63369539639 |
| 32768 | 50 | .60–.75 | W+ | 48832 | 4849356397, 4849364818 | 170594382495, 170594390916 |
| 32768 | 50 | .60–.75 | W− | 48785 | 6066179277, 6066187725 | 176210426450, 176210434898 |
| 32768 | 50 | .75–.88 | W+ | 34466 | -9001579284, -9001553520 | 304491866287, 304491892051 |
| 32768 | 50 | .75–.88 | W− | 34743 | -9916714910, -9916689218 | 305026629575, 305026655267 |
| 32768 | 50 | .88–1 | W+ | 26319 | -28572256041, -28572181253 | 569280428955, 569280503743 |
| 32768 | 50 | .88–1 | W− | 26768 | -30578044335, -30577968586 | 577851771959, 577851847708 |
| 32768 | 45 | z–.60 | W+ | 40431 | 1558843781, 1558845445 | 55136610952, 55136612616 |
| 32768 | 45 | z–.60 | W− | 44136 | 184853652, 184855508 | 60087092988, 60087094844 |
| 32768 | 45 | .60–.75 | W+ | 53827 | 5616111758, 5616120179 | 170686716854, 170686725275 |
| 32768 | 45 | .60–.75 | W− | 53738 | 6332751563, 6332760011 | 172181763871, 172181772319 |
| 32768 | 45 | .75–.88 | W+ | 38755 | 3082107521, 3082133285 | 305760977654, 305761003418 |
| 32768 | 45 | .75–.88 | W− | 39056 | 2002496551, 2002522243 | 305884919135, 305884944827 |
| 32768 | 45 | .88–1 | W+ | 30363 | -8658454921, -8658380133 | 599120682396, 599120757184 |
| 32768 | 45 | .88–1 | W− | 30952 | -9287976761, -9287901012 | 608547350969, 608547426718 |
| 32768 | 40 | z–.60 | W+ | 45376 | -721699105, -721697441 | 51036528727, 51036530391 |
| 32768 | 40 | z–.60 | W− | 49673 | -166180975, -166179119 | 55238483988, 55238485844 |
| 32768 | 40 | .60–.75 | W+ | 60236 | 99558291, 99566712 | 164074314281, 164074322702 |
| 32768 | 40 | .60–.75 | W− | 60097 | 255682138, 255690586 | 166273224856, 166273233304 |
| 32768 | 40 | .75–.88 | W+ | 43582 | 2555505616, 2555531380 | 307487950079, 307487975843 |
| 32768 | 40 | .75–.88 | W− | 44019 | 2985525738, 2985551430 | 308032044733, 308032070425 |
| 32768 | 40 | .88–1 | W+ | 34948 | 3010307328, 3010382116 | 624077017039, 624077091827 |
| 32768 | 40 | .88–1 | W− | 35698 | 3757927768, 3758003517 | 633240299315, 633240375064 |
| 32768 | 38 | z–.60 | W+ | 47845 | -510841238, -510839574 | 49057363084, 49057364748 |
| 32768 | 38 | z–.60 | W− | 52383 | 219039328, 219041184 | 52938578823, 52938580679 |
| 32768 | 38 | .60–.75 | W+ | 63497 | 158792879, 158801300 | 159907248402, 159907256823 |
| 32768 | 38 | .60–.75 | W− | 63320 | -188048508, -188040060 | 160468744373, 160468752821 |
| 32768 | 38 | .75–.88 | W+ | 45843 | 1081777997, 1081803761 | 309074203006, 309074228770 |
| 32768 | 38 | .75–.88 | W− | 46206 | -102981828, -102956136 | 310047451833, 310047477525 |
| 32768 | 38 | .88–1 | W+ | 36910 | 4379067919, 4379142707 | 631219761765, 631219836553 |
| 32768 | 38 | .88–1 | W− | 37695 | 5073793873, 5073869622 | 640279344179, 640279419928 |
| 50000 | 50 | z–.60 | W+ | 60241 | 7497337508, 7497339748 | 86005330218, 86005332458 |
| 50000 | 50 | z–.60 | W− | 60019 | 5425662337, 5425664705 | 87000410164, 87000412532 |
| 50000 | 50 | .60–.75 | W+ | 72526 | 8090887808, 8090899008 | 244961392765, 244961403965 |
| 50000 | 50 | .60–.75 | W− | 71741 | 7396241481, 7396252745 | 240984800530, 240984811794 |
| 50000 | 50 | .75–.88 | W+ | 51278 | -11461013012, -11460976661 | 439887177729, 439887214080 |
| 50000 | 50 | .75–.88 | W− | 52103 | -10876802048, -10876765312 | 442285952626, 442285989362 |
| 50000 | 50 | .88–1 | W+ | 39327 | -41543798425, -41543686339 | 847937051773, 847937163859 |
| 50000 | 50 | .88–1 | W− | 39709 | -42546164573, -42546051222 | 856092897252, 856093010603 |
| 50000 | 45 | z–.60 | W+ | 66219 | 1295782156, 1295784396 | 80918960246, 80918962486 |
| 50000 | 45 | z–.60 | W− | 66008 | -415878148, -415875780 | 81380482413, 81380484781 |
| 50000 | 45 | .60–.75 | W+ | 80127 | 7301682953, 7301694153 | 238782286388, 238782297588 |
| 50000 | 45 | .60–.75 | W− | 79293 | 7109327331, 7109338595 | 237019844991, 237019856255 |
| 50000 | 45 | .75–.88 | W+ | 57741 | 4425262719, 4425299070 | 446394704972, 446394741323 |
| 50000 | 45 | .75–.88 | W− | 58812 | 7729329311, 7729366047 | 446870869208, 446870905944 |
| 50000 | 45 | .88–1 | W+ | 45594 | -10854175686, -10854063600 | 895865437487, 895865549573 |
| 50000 | 45 | .88–1 | W− | 46083 | -10848146364, -10848033013 | 904842198069, 904842311420 |
| 50000 | 40 | z–.60 | W+ | 73208 | -154091395, -154089155 | 74454864150, 74454866390 |
| 50000 | 40 | z–.60 | W− | 72954 | -2391588832, -2391586464 | 76040445065, 76040447433 |
| 50000 | 40 | .60–.75 | W+ | 88228 | 189604524, 189615724 | 233166091529, 233166102729 |
| 50000 | 40 | .60–.75 | W− | 87342 | 601051779, 601063043 | 229781853978, 229781865242 |
| 50000 | 40 | .75–.88 | W+ | 63953 | 5489887529, 5489923880 | 449024252215, 449024288566 |
| 50000 | 40 | .75–.88 | W− | 65049 | 7644688910, 7644725646 | 452208232779, 452208269515 |
| 50000 | 40 | .88–1 | W+ | 51462 | 4605038233, 4605150319 | 928984164965, 928984277051 |
| 50000 | 40 | .88–1 | W− | 51992 | 4421961211, 4422074562 | 938268981104, 938269094455 |
| 50000 | 38 | z–.60 | W+ | 76447 | 194551581, 194553821 | 71641815033, 71641817273 |
| 50000 | 38 | z–.60 | W− | 76205 | -1752659216, -1752656848 | 73119281776, 73119284144 |
| 50000 | 38 | .60–.75 | W+ | 92110 | 264862640, 264873840 | 228251587920, 228251599120 |
| 50000 | 38 | .60–.75 | W− | 91131 | -212520775, -212509511 | 226742867552, 226742878816 |
| 50000 | 38 | .75–.88 | W+ | 66556 | 2241241130, 2241277481 | 449943316395, 449943352746 |
| 50000 | 38 | .75–.88 | W− | 67715 | 4739493778, 4739530514 | 454326676062, 454326712798 |
| 50000 | 38 | .88–1 | W+ | 53861 | 7106222517, 7106334603 | 939614354875, 939614466961 |
| 50000 | 38 | .88–1 | W− | 54360 | 6004165289, 6004278640 | 948203411508, 948203524859 |
| 65536 | 50 | z–.60 | W+ | 77859 | 9067561789, 9067564477 | 105505857160, 105505859848 |
| 65536 | 50 | z–.60 | W− | 74354 | 8378023315, 8378025939 | 103199312622, 103199315246 |
| 65536 | 50 | .60–.75 | W+ | 91095 | 8797571711, 8797585151 | 301977845432, 301977858872 |
| 65536 | 50 | .60–.75 | W− | 94516 | 11895979726, 11895993614 | 314781265247, 314781279135 |
| 65536 | 50 | .75–.88 | W+ | 65399 | -12976777603, -12976732432 | 553449362261, 553449407432 |
| 65536 | 50 | .75–.88 | W− | 66291 | -14985326656, -14985280486 | 565266282867, 565266329037 |
| 65536 | 50 | .88–1 | W+ | 50311 | -58520537202, -58520391464 | 1092550849308, 1092550995046 |
| 65536 | 50 | .88–1 | W− | 50511 | -51940833578, -51940687701 | 1093534976427, 1093535122304 |
| 65536 | 45 | z–.60 | W+ | 85830 | 454545246, 454547934 | 100348304310, 100348306998 |
| 65536 | 45 | z–.60 | W− | 81875 | -1407664635, -1407662011 | 98873966392, 98873969016 |
| 65536 | 45 | .60–.75 | W+ | 100928 | 7026493949, 7026507389 | 296639657899, 296639671339 |
| 65536 | 45 | .60–.75 | W− | 104748 | 10860912203, 10860926091 | 307863542841, 307863556729 |
| 65536 | 45 | .75–.88 | W+ | 73958 | 8795212068, 8795257239 | 559039275189, 559039320360 |
| 65536 | 45 | .75–.88 | W− | 74940 | 6434027855, 6434074025 | 573581790780, 573581836950 |
| 65536 | 45 | .88–1 | W+ | 58643 | -17777449908, -17777304170 | 1156541078302, 1156541224040 |
| 65536 | 45 | .88–1 | W− | 58858 | -10592281368, -10592135491 | 1157725807798, 1157725953675 |
| 65536 | 40 | z–.60 | W+ | 94656 | -1242591925, -1242589237 | 94943997491, 94944000179 |
| 65536 | 40 | z–.60 | W− | 90350 | -2283722815, -2283720191 | 90467344904, 90467347528 |
| 65536 | 40 | .60–.75 | W+ | 110880 | -1449974962, -1449961522 | 288418940542, 288418953982 |
| 65536 | 40 | .60–.75 | W− | 114970 | 645251978, 645265866 | 297465068333, 297465082221 |
| 65536 | 40 | .75–.88 | W+ | 81551 | 8002666280, 8002711451 | 565838425917, 565838471088 |
| 65536 | 40 | .75–.88 | W− | 82672 | 6013725876, 6013772046 | 577752807806, 577752853976 |
| 65536 | 40 | .88–1 | W+ | 65992 | 1304703381, 1304849119 | 1199427167880, 1199427313618 |
| 65536 | 40 | .88–1 | W− | 66204 | 8811811969, 8811957846 | 1201403479654, 1201403625531 |
| 65536 | 38 | z–.60 | W+ | 99816 | -906675522, -906672834 | 91228272855, 91228275543 |
| 65536 | 38 | z–.60 | W− | 95320 | -1272137481, -1272134857 | 85125552802, 85125555426 |
| 65536 | 38 | .60–.75 | W+ | 116827 | -2690647095, -2690633655 | 281093837856, 281093851296 |
| 65536 | 38 | .60–.75 | W− | 121170 | 39698694, 39712582 | 292058743286, 292058757174 |
| 65536 | 38 | .75–.88 | W+ | 85705 | 3892067097, 3892112268 | 567051336853, 567051382024 |
| 65536 | 38 | .75–.88 | W− | 86891 | 1865260661, 1865306831 | 579674088520, 579674134690 |
| 65536 | 38 | .88–1 | W+ | 69750 | 4350547201, 4350692939 | 1216525684708, 1216525830446 |
| 65536 | 38 | .88–1 | W− | 69895 | 10947924319, 10948070196 | 1219184302725, 1219184448602 |
| 100000 | 50 | z–.60 | W+ | 26838 | 3408622893, 3408623693 | 34355386395, 34355387195 |
| 100000 | 50 | z–.60 | W− | 27864 | 4560882708, 4560883556 | 36606539588, 36606540436 |
| 100000 | 50 | .60–.75 | W+ | 34041 | 3929108216, 3929112712 | 106130587989, 106130592485 |
| 100000 | 50 | .60–.75 | W− | 34426 | 3075522138, 3075526778 | 111583442990, 111583447630 |
| 100000 | 50 | .75–.88 | W+ | 24276 | -6511202788, -6511186494 | 204415759207, 204415775501 |
| 100000 | 50 | .75–.88 | W− | 24220 | -5413599650, -5413583410 | 205463528973, 205463545213 |
| 100000 | 50 | .88–1 | W+ | 18424 | -20362589169, -20362534711 | 402436154826, 402436209284 |
| 100000 | 50 | .88–1 | W− | 18532 | -20814888445, -20814833776 | 404693931013, 404693985682 |
| 100000 | 45 | z–.60 | W+ | 29590 | -64631632, -64630832 | 33276055130, 33276055930 |
| 100000 | 45 | z–.60 | W− | 30726 | 1148791478, 1148792326 | 34242556286, 34242557134 |
| 100000 | 45 | .60–.75 | W+ | 37765 | 3395597128, 3395601624 | 104855857900, 104855862396 |
| 100000 | 45 | .60–.75 | W− | 38238 | 3205981868, 3205986508 | 107685402364, 107685407004 |
| 100000 | 45 | .75–.88 | W+ | 27541 | 2295465756, 2295482050 | 207426266413, 207426282707 |
| 100000 | 45 | .75–.88 | W− | 27450 | 3032183110, 3032199350 | 208220257271, 208220273511 |
| 100000 | 45 | .88–1 | W+ | 21528 | -4888451849, -4888397391 | 427101872196, 427101926654 |
| 100000 | 45 | .88–1 | W− | 21649 | -5374195294, -5374140625 | 429384987422, 429385042091 |
| 100000 | 40 | z–.60 | W+ | 33163 | -653254659, -653253859 | 29863523930, 29863524730 |
| 100000 | 40 | z–.60 | W− | 34416 | 347378747, 347379595 | 32399132170, 32399133018 |
| 100000 | 40 | .60–.75 | W+ | 42103 | -658378305, -658373809 | 100460202966, 100460207462 |
| 100000 | 40 | .60–.75 | W− | 42656 | -496445916, -496441276 | 104259438143, 104259442783 |
| 100000 | 40 | .75–.88 | W+ | 30820 | 1253272703, 1253288997 | 210038682353, 210038698647 |
| 100000 | 40 | .75–.88 | W− | 30716 | 2047845504, 2047861744 | 210827010942, 210827027182 |
| 100000 | 40 | .88–1 | W+ | 24621 | 2372399244, 2372453702 | 445844160953, 445844215411 |
| 100000 | 40 | .88–1 | W− | 24801 | 2569786793, 2569841462 | 448413825655, 448413880324 |
| 100000 | 38 | z–.60 | W+ | 34296 | -784903509, -784902709 | 28777808342, 28777809142 |
| 100000 | 38 | z–.60 | W− | 35601 | 400199012, 400199860 | 31740312450, 31740313298 |
| 100000 | 38 | .60–.75 | W+ | 43559 | -524888693, -524884197 | 99668567103, 99668571599 |
| 100000 | 38 | .60–.75 | W− | 44100 | -877511944, -877507304 | 101689632728, 101689637368 |
| 100000 | 38 | .75–.88 | W+ | 31821 | 323232821, 323249115 | 211788598587, 211788614881 |
| 100000 | 38 | .75–.88 | W− | 31698 | 886294689, 886310929 | 211100270180, 211100286420 |
| 100000 | 38 | .88–1 | W+ | 25519 | 3326357116, 3326411574 | 450104892540, 450104946998 |
| 100000 | 38 | .88–1 | W− | 25666 | 2873112681, 2873167350 | 452687782407, 452687837076 |

### Every prescribed shell

Columns .50, .45, .40, .38 give prospective floors. The final four cells give upper cancellation and relative-error ratios in that order: |E_D|/Σ|E_q| and |E_D|/T. Exact ratios E_T and outward interval data are recoverable from the receipt. The excess column reconciles the aligned floor to the post-seal prime count.

| N | T | Floor .50 | Floor .45 | Floor .40 | Floor .38 | P | Excess₃ | E_T | Errors .50 | Errors .45 | Errors .40 | Errors .38 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4000 | 1037 | 319 | 238 | 149 | 149 | 465 | 146 | -15.698815 | 0.053097 / 0.017593 | 0.079886 / 0.026441 | 0.052950 / 0.017425 | 0.052950 / 0.017425 |
| 4001 | 1056 | 347 | 270 | 174 | 174 | 473 | 126 | 3.038010 | 0.027545 / 0.008339 | 0.042479 / 0.013198 | 0.036008 / 0.010914 | 0.036008 / 0.010914 |
| 4002 | 1057 | 385 | 305 | 197 | 197 | 491 | 106 | 3.774836 | 0.090405 / 0.026840 | 0.064179 / 0.019164 | 0.034209 / 0.010116 | 0.034209 / 0.010116 |
| 4003 | 1049 | 382 | 297 | 204 | 204 | 496 | 114 | -4.488339 | 0.109387 / 0.032228 | 0.067786 / 0.019771 | 0.086397 / 0.025012 | 0.086397 / 0.025012 |
| 4004 | 1043 | 341 | 247 | 154 | 154 | 464 | 123 | -10.751514 | 0.003158 / 0.000975 | 0.068103 / 0.022116 | 0.050587 / 0.016821 | 0.050587 / 0.016821 |
| 4005 | 1054 | 366 | 275 | 181 | 181 | 481 | 115 | -0.014688 | 0.040022 / 0.012484 | 0.017945 / 0.005574 | 0.004139 / 0.001259 | 0.004139 / 0.001259 |
| 4006 | 1070 | 343 | 278 | 168 | 168 | 458 | 115 | 15.722137 | 0.083035 / 0.023988 | 0.059167 / 0.017459 | 0.092959 / 0.028140 | 0.092959 / 0.028140 |
| 4007 | 1049 | 356 | 283 | 184 | 184 | 474 | 118 | -5.541038 | 0.027651 / 0.008361 | 0.024831 / 0.007437 | 0.023482 / 0.007088 | 0.023482 / 0.007088 |
| 4008 | 1053 | 391 | 304 | 209 | 209 | 508 | 117 | -1.804212 | 0.128750 / 0.037936 | 0.079046 / 0.023737 | 0.091439 / 0.027211 | 0.091439 / 0.027211 |
| 4009 | 1047 | 369 | 287 | 178 | 178 | 501 | 132 | -8.067387 | 0.073123 / 0.023038 | 0.043098 / 0.013551 | 0.011935 / 0.003697 | 0.011935 / 0.003697 |
| 4010 | 1059 | 347 | 274 | 183 | 183 | 472 | 125 | 3.669438 | 0.030644 / 0.009163 | 0.033953 / 0.010027 | 0.009360 / 0.002749 | 0.009360 / 0.002749 |
| 4011 | 1060 | 328 | 252 | 172 | 172 | 471 | 143 | 4.406263 | 0.090237 / 0.027857 | 0.101161 / 0.031534 | 0.046139 / 0.013862 | 0.046139 / 0.013862 |
| 4012 | 1060 | 375 | 296 | 195 | 195 | 490 | 115 | 4.143089 | 0.055360 / 0.016648 | 0.033751 / 0.010158 | 0.025743 / 0.008041 | 0.025743 / 0.008041 |
| 4013 | 1052 | 374 | 288 | 177 | 177 | 472 | 98 | -4.120086 | 0.080956 / 0.023845 | 0.035235 / 0.010695 | 0.002955 / 0.000885 | 0.002955 / 0.000885 |
| 4014 | 1044 | 349 | 268 | 169 | 169 | 484 | 135 | -12.383261 | 0.027645 / 0.007912 | 0.001779 / 0.000533 | 0.002274 / 0.000683 | 0.002274 / 0.000683 |
| 4015 | 1059 | 373 | 296 | 176 | 176 | 494 | 121 | 2.353565 | 0.056091 / 0.016464 | 0.040994 / 0.011933 | 0.028225 / 0.008022 | 0.028225 / 0.008022 |
| 4016 | 1050 | 348 | 262 | 163 | 163 | 476 | 128 | -6.909610 | 0.004770 / 0.001534 | 0.036002 / 0.011590 | 0.037415 / 0.011693 | 0.037415 / 0.011693 |
| 4017 | 1064 | 351 | 290 | 213 | 213 | 503 | 152 | 6.827215 | 0.027490 / 0.008660 | 0.005969 / 0.001902 | 0.070600 / 0.022500 | 0.070600 / 0.022500 |
| 4018 | 1059 | 334 | 255 | 164 | 164 | 466 | 132 | 1.564041 | 0.066441 / 0.019867 | 0.087054 / 0.026236 | 0.060988 / 0.018737 | 0.060988 / 0.018737 |
| 4019 | 1062 | 349 | 277 | 179 | 179 | 470 | 121 | 4.300866 | 0.025878 / 0.008099 | 0.024694 / 0.007815 | 0.021544 / 0.006871 | 0.021544 / 0.006871 |
| 4020 | 1059 | 350 | 278 | 171 | 171 | 479 | 129 | 1.037691 | 0.013647 / 0.004179 | 0.012472 / 0.003878 | 0.037154 / 0.011406 | 0.037154 / 0.011406 |
| 4021 | 1053 | 345 | 266 | 169 | 169 | 476 | 131 | -5.225484 | 0.009415 / 0.002837 | 0.030536 / 0.009139 | 0.024404 / 0.007155 | 0.024404 / 0.007155 |
| 4022 | 1062 | 352 | 271 | 167 | 167 | 479 | 127 | 3.511342 | 0.015349 / 0.004531 | 0.041631 / 0.012646 | 0.057288 / 0.017247 | 0.057288 / 0.017247 |
| 4023 | 1075 | 352 | 292 | 189 | 189 | 487 | 135 | 16.248167 | 0.053341 / 0.016406 | 0.015784 / 0.004871 | 0.027485 / 0.008463 | 0.027485 / 0.008463 |
| 4024 | 1057 | 375 | 298 | 211 | 211 | 491 | 116 | -2.015008 | 0.073348 / 0.022270 | 0.058446 / 0.017934 | 0.095622 / 0.029442 | 0.095622 / 0.029442 |
| 4025 | 1049 | 387 | 300 | 188 | 188 | 504 | 117 | -10.278182 | 0.138697 / 0.041672 | 0.090890 / 0.027788 | 0.051946 / 0.015575 | 0.051946 / 0.015575 |
| 4026 | 1064 | 376 | 293 | 179 | 179 | 496 | 120 | 4.458643 | 0.055501 / 0.016814 | 0.022109 / 0.006902 | 0.023032 / 0.006997 | 0.023032 / 0.006997 |
| 4027 | 1069 | 371 | 283 | 179 | 179 | 481 | 110 | 9.195468 | 0.025439 / 0.007791 | 0.021134 / 0.006710 | 0.035835 / 0.011131 | 0.035835 / 0.011131 |
| 4028 | 1049 | 385 | 300 | 196 | 196 | 479 | 94 | -11.067707 | 0.134230 / 0.040518 | 0.095329 / 0.028618 | 0.078620 / 0.024136 | 0.078620 / 0.024136 |
| 4029 | 1060 | 349 | 273 | 167 | 167 | 503 | 154 | -0.330881 | 0.014496 / 0.004076 | 0.025323 / 0.007346 | 0.046691 / 0.013644 | 0.046691 / 0.013644 |
| 4030 | 1057 | 350 | 276 | 181 | 181 | 477 | 127 | -3.594056 | 0.000456 / 0.000138 | 0.005142 / 0.001507 | 0.008775 / 0.002606 | 0.008775 / 0.002606 |
| 4031 | 1068 | 357 | 284 | 166 | 166 | 484 | 127 | 7.142769 | 0.011931 / 0.003717 | 0.013410 / 0.004119 | 0.071044 / 0.021561 | 0.071044 / 0.021561 |
| 4032 | 1063 | 387 | 309 | 210 | 210 | 494 | 107 | 1.879595 | 0.099904 / 0.029356 | 0.080927 / 0.024265 | 0.083362 / 0.024639 | 0.083362 / 0.024639 |
| 4033 | 1066 | 363 | 280 | 191 | 191 | 495 | 132 | 4.616420 | 0.013861 / 0.004109 | 0.019056 / 0.005640 | 0.013728 / 0.004136 | 0.013728 / 0.004136 |
| 4034 | 1056 | 343 | 269 | 186 | 186 | 470 | 127 | -5.646755 | 0.017215 / 0.005155 | 0.022177 / 0.006458 | 0.031082 / 0.009117 | 0.031082 / 0.009117 |
| 4035 | 1054 | 384 | 304 | 181 | 181 | 491 | 107 | -7.909929 | 0.117778 / 0.035798 | 0.094996 / 0.028818 | 0.021496 / 0.006495 | 0.021496 / 0.006495 |
| 4036 | 1061 | 386 | 298 | 188 | 188 | 496 | 110 | -1.173104 | 0.101386 / 0.031015 | 0.052509 / 0.016557 | 0.022047 / 0.006657 | 0.022047 / 0.006657 |
| 4037 | 1067 | 349 | 277 | 180 | 180 | 493 | 144 | 4.563721 | 0.029274 / 0.009295 | 0.028174 / 0.008659 | 0.020380 / 0.006297 | 0.020380 / 0.006297 |
| 4038 | 1066 | 363 | 293 | 197 | 197 | 485 | 122 | 3.300546 | 0.016520 / 0.004932 | 0.025121 / 0.007462 | 0.036180 / 0.010787 | 0.036180 / 0.010787 |
| 4039 | 1057 | 338 | 260 | 189 | 189 | 463 | 125 | -5.962628 | 0.033325 / 0.009997 | 0.049791 / 0.014998 | 0.040529 / 0.012032 | 0.040529 / 0.012032 |
| 4040 | 1063 | 339 | 258 | 152 | 152 | 470 | 131 | -0.225803 | 0.050935 / 0.014479 | 0.076351 / 0.022257 | 0.094768 / 0.028283 | 0.094768 / 0.028283 |
| 4041 | 1066 | 353 | 285 | 194 | 194 | 481 | 128 | 2.511022 | 0.013520 / 0.003955 | 0.001703 / 0.000501 | 0.028891 / 0.008587 | 0.028891 / 0.008587 |
| 4042 | 1068 | 344 | 263 | 159 | 159 | 471 | 127 | 4.247848 | 0.046850 / 0.014083 | 0.073463 / 0.021790 | 0.087028 / 0.025869 | 0.087028 / 0.025869 |
| 4043 | 1051 | 388 | 287 | 164 | 164 | 497 | 109 | -13.015327 | 0.147452 / 0.043896 | 0.057950 / 0.017052 | 0.016821 / 0.005148 | 0.016821 / 0.005148 |
| 4044 | 1070 | 349 | 281 | 190 | 190 | 467 | 118 | 5.721498 | 0.035015 / 0.010925 | 0.020865 / 0.006435 | 0.005474 / 0.001690 | 0.005474 / 0.001690 |
| 4045 | 1064 | 373 | 280 | 187 | 187 | 491 | 118 | -0.541676 | 0.059289 / 0.017374 | 0.005213 / 0.001590 | 0.015262 / 0.004724 | 0.015262 / 0.004724 |
| 4046 | 1057 | 381 | 284 | 186 | 186 | 489 | 108 | -7.804851 | 0.101169 / 0.031846 | 0.028961 / 0.008989 | 0.033330 / 0.010638 | 0.033330 / 0.010638 |
| 4047 | 1068 | 356 | 280 | 180 | 180 | 490 | 134 | 2.931974 | 0.006813 / 0.002026 | 0.016530 / 0.004967 | 0.017041 / 0.005185 | 0.017041 / 0.005185 |
| 4048 | 1056 | 352 | 253 | 152 | 152 | 487 | 135 | -9.331201 | 0.018230 / 0.005693 | 0.061203 / 0.019045 | 0.066171 / 0.020189 | 0.066171 / 0.020189 |
| 4049 | 1076 | 380 | 304 | 222 | 222 | 492 | 112 | 10.405625 | 0.045242 / 0.013430 | 0.035038 / 0.010569 | 0.091712 / 0.027161 | 0.091712 / 0.027161 |
| 4050 | 1067 | 344 | 263 | 167 | 167 | 477 | 133 | 1.142450 | 0.037252 / 0.011597 | 0.062203 / 0.019152 | 0.051300 / 0.015517 | 0.051300 / 0.015517 |
| 4051 | 1067 | 344 | 267 | 159 | 159 | 492 | 148 | 0.879275 | 0.037488 / 0.011186 | 0.049772 / 0.014949 | 0.077063 / 0.022504 | 0.077063 / 0.022504 |
| 4052 | 1068 | 378 | 304 | 199 | 199 | 516 | 138 | 1.616101 | 0.067819 / 0.019887 | 0.063919 / 0.018954 | 0.048579 / 0.014239 | 0.048579 / 0.014239 |
| 4053 | 1065 | 357 | 265 | 166 | 166 | 489 | 132 | -1.647074 | 0.010774 / 0.003207 | 0.047557 / 0.014614 | 0.045019 / 0.013685 | 0.045019 / 0.013685 |
| 4054 | 1065 | 380 | 300 | 199 | 199 | 483 | 103 | -1.910249 | 0.080796 / 0.024968 | 0.060470 / 0.018432 | 0.058467 / 0.017505 | 0.058467 / 0.017505 |
| 4055 | 1061 | 358 | 271 | 164 | 164 | 473 | 115 | -6.173424 | 0.026706 / 0.008262 | 0.015318 / 0.004879 | 0.036228 / 0.011441 | 0.036228 / 0.011441 |
| 4056 | 1071 | 348 | 279 | 184 | 184 | 475 | 127 | 3.563402 | 0.033924 / 0.010325 | 0.021416 / 0.006520 | 0.005983 / 0.001793 | 0.005983 / 0.001793 |
| 4057 | 1073 | 388 | 289 | 188 | 188 | 501 | 113 | 5.300227 | 0.084540 / 0.025518 | 0.004591 / 0.001398 | 0.001909 / 0.000583 | 0.001909 / 0.000583 |
| 4058 | 1070 | 373 | 311 | 187 | 187 | 491 | 118 | 2.037052 | 0.049508 / 0.014539 | 0.084552 / 0.024948 | 0.008943 / 0.002657 | 0.008943 / 0.002657 |
| 4059 | 1069 | 363 | 274 | 168 | 168 | 491 | 128 | 0.773878 | 0.020907 / 0.006297 | 0.027255 / 0.008524 | 0.045303 / 0.013974 | 0.045303 / 0.013974 |
| 4060 | 1074 | 375 | 299 | 188 | 188 | 508 | 133 | 5.510703 | 0.041499 / 0.012949 | 0.032764 / 0.010318 | 0.000825 / 0.000261 | 0.000825 / 0.000261 |
| 4061 | 1071 | 361 | 284 | 188 | 188 | 495 | 134 | 2.247528 | 0.009267 / 0.002879 | 0.002121 / 0.000677 | 0.010704 / 0.003266 | 0.010704 / 0.003266 |
| 4062 | 1064 | 354 | 270 | 179 | 179 | 488 | 134 | -5.015646 | 0.010409 / 0.003063 | 0.023737 / 0.007078 | 0.005389 / 0.001613 | 0.005389 / 0.001613 |
| 4063 | 1069 | 363 | 288 | 174 | 174 | 482 | 119 | -0.278821 | 0.022256 / 0.006954 | 0.017012 / 0.005297 | 0.025258 / 0.007545 | 0.025258 / 0.007545 |
| 10000 | 2408 | 759 | 595 | 365 | 299 | 1081 | 322 | 1.654191 | 0.016578 / 0.005025 | 0.031015 / 0.009457 | 0.026837 / 0.008170 | 0.040550 / 0.012238 |
| 10001 | 2414 | 791 | 621 | 399 | 339 | 1093 | 302 | 7.413556 | 0.019731 / 0.005826 | 0.003632 / 0.001075 | 0.011983 / 0.003534 | 0.006604 / 0.001963 |
| 10002 | 2399 | 757 | 602 | 375 | 314 | 1073 | 316 | -7.827079 | 0.006533 / 0.001990 | 0.008759 / 0.002674 | 0.000367 / 0.000112 | 0.006997 / 0.002106 |
| 10003 | 2397 | 771 | 591 | 364 | 308 | 1089 | 318 | -10.067713 | 0.016044 / 0.004752 | 0.021007 / 0.006356 | 0.012793 / 0.003782 | 0.012427 / 0.003690 |
| 10004 | 2408 | 778 | 603 | 391 | 342 | 1075 | 297 | 0.691652 | 0.010520 / 0.003137 | 0.019259 / 0.005838 | 0.009842 / 0.002964 | 0.019461 / 0.005965 |
| 10005 | 2434 | 832 | 663 | 391 | 342 | 1103 | 271 | 26.451018 | 0.049115 / 0.014675 | 0.027216 / 0.008267 | 0.025175 / 0.007667 | 0.015582 / 0.004696 |
| 10006 | 2398 | 809 | 657 | 412 | 361 | 1114 | 305 | -9.789617 | 0.069488 / 0.020384 | 0.070524 / 0.020976 | 0.052963 / 0.016072 | 0.060225 / 0.018257 |
| 10007 | 2407 | 763 | 582 | 359 | 285 | 1084 | 321 | -1.030252 | 0.007985 / 0.002374 | 0.044977 / 0.013817 | 0.030810 / 0.009538 | 0.055599 / 0.016912 |
| 10008 | 2409 | 786 | 612 | 354 | 294 | 1082 | 296 | 0.729114 | 0.021217 / 0.006413 | 0.006897 / 0.002108 | 0.040670 / 0.012352 | 0.045642 / 0.013906 |
| 10009 | 2409 | 793 | 620 | 396 | 338 | 1118 | 325 | 0.488479 | 0.032676 / 0.009487 | 0.004635 / 0.001397 | 0.017407 / 0.005290 | 0.015180 / 0.004572 |
| 10010 | 2403 | 794 | 608 | 376 | 330 | 1085 | 291 | -5.752155 | 0.040649 / 0.012492 | 0.003281 / 0.001022 | 0.001391 / 0.000439 | 0.012358 / 0.003838 |
| 10011 | 2412 | 786 | 603 | 354 | 301 | 1095 | 309 | 3.007210 | 0.017494 / 0.005465 | 0.021353 / 0.006749 | 0.041900 / 0.013205 | 0.038226 / 0.011845 |
| 10012 | 2406 | 795 | 620 | 381 | 321 | 1077 | 282 | -3.233424 | 0.037191 / 0.011781 | 0.008754 / 0.002869 | 0.001741 / 0.000561 | 0.003073 / 0.000982 |
| 10013 | 2394 | 828 | 661 | 423 | 362 | 1089 | 261 | -15.474059 | 0.101426 / 0.030705 | 0.083755 / 0.025096 | 0.075930 / 0.023205 | 0.070599 / 0.021239 |
| 10014 | 2416 | 793 | 621 | 365 | 310 | 1088 | 295 | 6.285306 | 0.023555 / 0.006901 | 0.002388 / 0.000720 | 0.033342 / 0.010035 | 0.031810 / 0.009497 |
| 10015 | 2410 | 770 | 597 | 366 | 318 | 1080 | 310 | 0.044672 | 0.000227 / 0.000068 | 0.026464 / 0.008117 | 0.022902 / 0.007071 | 0.011736 / 0.003626 |
| 10016 | 2416 | 761 | 619 | 374 | 311 | 1075 | 314 | 5.804037 | 0.021121 / 0.006209 | 0.004754 / 0.001400 | 0.020320 / 0.006142 | 0.029286 / 0.008911 |
| 10017 | 2413 | 747 | 576 | 365 | 314 | 1071 | 324 | 2.563403 | 0.035271 / 0.010707 | 0.058783 / 0.017904 | 0.028150 / 0.008552 | 0.020718 / 0.006350 |
| 10018 | 2399 | 827 | 639 | 404 | 335 | 1079 | 252 | -11.677232 | 0.096252 / 0.028482 | 0.048289 / 0.014163 | 0.044940 / 0.013575 | 0.027388 / 0.008290 |
| 10019 | 2411 | 795 | 607 | 377 | 332 | 1080 | 285 | 0.082133 | 0.033944 / 0.010158 | 0.013690 / 0.004083 | 0.008390 / 0.002585 | 0.006860 / 0.002113 |
| 10020 | 2414 | 784 | 598 | 380 | 327 | 1073 | 289 | 2.841499 | 0.014890 / 0.004414 | 0.028989 / 0.008975 | 0.008034 / 0.002498 | 0.003606 / 0.001117 |
| 10021 | 2425 | 794 | 643 | 424 | 365 | 1075 | 281 | 13.600864 | 0.013705 / 0.004049 | 0.017300 / 0.005160 | 0.037050 / 0.011205 | 0.033571 / 0.010107 |
| 10022 | 2400 | 812 | 646 | 396 | 333 | 1104 | 292 | -11.639770 | 0.072911 / 0.022076 | 0.054755 / 0.016955 | 0.033559 / 0.010156 | 0.024438 / 0.007383 |
| 10023 | 2404 | 784 | 596 | 360 | 323 | 1088 | 304 | -7.880405 | 0.029228 / 0.008796 | 0.017898 / 0.005461 | 0.020864 / 0.006415 | 0.005297 / 0.001633 |
| 10024 | 2400 | 808 | 619 | 378 | 321 | 1082 | 274 | -12.121039 | 0.070546 / 0.020546 | 0.019856 / 0.005854 | 0.009206 / 0.002825 | 0.008399 / 0.002556 |
| 10025 | 2419 | 768 | 621 | 393 | 339 | 1102 | 334 | 6.638326 | 0.013186 / 0.003938 | 0.003780 / 0.001145 | 0.004031 / 0.001233 | 0.007233 / 0.002209 |
| 10026 | 2423 | 791 | 630 | 378 | 319 | 1090 | 299 | 10.397691 | 0.013228 / 0.003977 | 0.003182 / 0.000994 | 0.021172 / 0.006527 | 0.024558 / 0.007614 |
| 10027 | 2397 | 784 | 620 | 375 | 312 | 1087 | 303 | -15.842943 | 0.040162 / 0.012015 | 0.025611 / 0.007755 | 0.009985 / 0.003082 | 0.001031 / 0.000317 |
| 10028 | 2415 | 773 | 590 | 352 | 306 | 1074 | 301 | 1.916422 | 0.000049 / 0.000015 | 0.040236 / 0.012105 | 0.045699 / 0.013835 | 0.031412 / 0.009538 |
| 10029 | 2405 | 742 | 568 | 314 | 258 | 1058 | 316 | -8.324212 | 0.029024 / 0.008678 | 0.057035 / 0.017070 | 0.083077 / 0.025451 | 0.081847 / 0.025291 |
| 10030 | 2424 | 779 | 629 | 406 | 367 | 1088 | 309 | 10.435153 | 0.003776 / 0.001117 | 0.001549 / 0.000464 | 0.016142 / 0.004948 | 0.039658 / 0.012122 |
| 10031 | 2422 | 798 | 655 | 413 | 356 | 1089 | 291 | 8.194518 | 0.024824 / 0.007620 | 0.039093 / 0.012099 | 0.028724 / 0.008752 | 0.028102 / 0.008502 |
| 10032 | 2416 | 786 | 617 | 383 | 319 | 1091 | 305 | 1.953884 | 0.017199 / 0.005223 | 0.003345 / 0.001042 | 0.003498 / 0.001077 | 0.013728 / 0.004222 |
| 10033 | 2406 | 750 | 581 | 330 | 265 | 1060 | 310 | -8.286751 | 0.018640 / 0.005493 | 0.038965 / 0.011778 | 0.061747 / 0.018869 | 0.073225 / 0.022441 |
| 10034 | 2430 | 817 | 682 | 457 | 402 | 1113 | 296 | 15.472615 | 0.042048 / 0.012324 | 0.068456 / 0.020099 | 0.078969 / 0.023787 | 0.082214 / 0.024368 |
| 10035 | 2430 | 783 | 622 | 375 | 312 | 1065 | 282 | 15.231980 | 0.005301 / 0.001600 | 0.015122 / 0.004518 | 0.032789 / 0.009874 | 0.042040 / 0.012583 |
| 10036 | 2412 | 786 | 623 | 405 | 344 | 1079 | 293 | -3.008654 | 0.023651 / 0.007162 | 0.011044 / 0.003399 | 0.033002 / 0.010037 | 0.027131 / 0.008139 |
| 10037 | 2418 | 818 | 631 | 357 | 309 | 1119 | 301 | 2.750711 | 0.058176 / 0.018064 | 0.014087 / 0.004401 | 0.038811 / 0.012114 | 0.027534 / 0.008625 |
| 10038 | 2395 | 775 | 590 | 326 | 276 | 1072 | 297 | -20.489924 | 0.033271 / 0.009955 | 0.009864 / 0.002998 | 0.050799 / 0.015486 | 0.042046 / 0.012796 |
| 10039 | 2414 | 770 | 609 | 373 | 313 | 1044 | 274 | -1.730558 | 0.000344 / 0.000102 | 0.009154 / 0.002791 | 0.011453 / 0.003558 | 0.016061 / 0.005026 |
| 10040 | 2423 | 787 | 651 | 438 | 378 | 1086 | 299 | 7.028807 | 0.011748 / 0.003471 | 0.035926 / 0.010913 | 0.064009 / 0.019650 | 0.058794 / 0.018190 |
| 10041 | 2407 | 810 | 644 | 433 | 365 | 1080 | 270 | -9.211827 | 0.065686 / 0.019765 | 0.048448 / 0.014799 | 0.080314 / 0.024435 | 0.064838 / 0.019644 |
| 10042 | 2428 | 789 | 607 | 372 | 327 | 1108 | 319 | 11.547538 | 0.008101 / 0.002364 | 0.030481 / 0.009143 | 0.032220 / 0.009466 | 0.016045 / 0.004740 |
| 10043 | 2407 | 797 | 622 | 356 | 297 | 1084 | 287 | -9.693096 | 0.047619 / 0.014500 | 0.018528 / 0.005808 | 0.023163 / 0.007387 | 0.026294 / 0.008434 |
| 10044 | 2420 | 745 | 604 | 381 | 324 | 1089 | 344 | 3.066269 | 0.041270 / 0.012369 | 0.022703 / 0.006959 | 0.007448 / 0.002305 | 0.008133 / 0.002518 |
| 10045 | 2439 | 806 | 620 | 418 | 357 | 1128 | 322 | 21.825634 | 0.016593 / 0.005014 | 0.025775 / 0.008062 | 0.016618 / 0.005176 | 0.010627 / 0.003327 |
| 10046 | 2388 | 816 | 619 | 354 | 291 | 1098 | 282 | -29.415000 | 0.098707 / 0.030734 | 0.041089 / 0.012779 | 0.000229 / 0.000072 | 0.008900 / 0.002796 |
| 10047 | 2440 | 785 | 639 | 396 | 337 | 1091 | 306 | 22.344365 | 0.012938 / 0.003870 | 0.001782 / 0.000534 | 0.013587 / 0.004086 | 0.017117 / 0.005110 |
| 10048 | 2408 | 791 | 622 | 380 | 332 | 1116 | 325 | -9.896269 | 0.040547 / 0.011927 | 0.019580 / 0.005762 | 0.008764 / 0.002588 | 0.020422 / 0.006121 |
| 10049 | 2427 | 790 | 638 | 408 | 347 | 1084 | 294 | 8.863096 | 0.012440 / 0.003661 | 0.014984 / 0.004555 | 0.020954 / 0.006360 | 0.014910 / 0.004511 |
| 10050 | 2415 | 773 | 596 | 350 | 283 | 1082 | 309 | -3.377539 | 0.005546 / 0.001677 | 0.025885 / 0.007771 | 0.041763 / 0.012573 | 0.056318 / 0.016913 |
| 10051 | 2424 | 805 | 640 | 408 | 351 | 1109 | 304 | 5.381827 | 0.037252 / 0.011226 | 0.021737 / 0.006771 | 0.024909 / 0.007772 | 0.024075 / 0.007576 |
| 10052 | 2412 | 807 | 632 | 385 | 333 | 1114 | 307 | -6.858808 | 0.057333 / 0.017154 | 0.027825 / 0.008537 | 0.010808 / 0.003334 | 0.016876 / 0.005212 |
| 10053 | 2425 | 789 | 622 | 403 | 346 | 1103 | 314 | 5.900558 | 0.014467 / 0.004347 | 0.003055 / 0.000919 | 0.017989 / 0.005462 | 0.017429 / 0.005270 |
| 10054 | 2418 | 818 | 654 | 401 | 359 | 1091 | 273 | -1.340077 | 0.060404 / 0.019315 | 0.047396 / 0.015281 | 0.024371 / 0.007629 | 0.043952 / 0.013642 |
| 10055 | 2427 | 761 | 591 | 346 | 284 | 1092 | 331 | 7.419289 | 0.026244 / 0.007883 | 0.046701 / 0.014368 | 0.059746 / 0.018686 | 0.066643 / 0.020933 |
| 10056 | 2414 | 780 | 613 | 372 | 319 | 1091 | 311 | -5.821346 | 0.017020 / 0.005398 | 0.000397 / 0.000128 | 0.008224 / 0.002547 | 0.003483 / 0.001076 |
| 10057 | 2424 | 804 | 638 | 401 | 340 | 1100 | 296 | 3.938019 | 0.037888 / 0.011219 | 0.020991 / 0.006389 | 0.017718 / 0.005386 | 0.011884 / 0.003553 |
| 10058 | 2412 | 803 | 625 | 388 | 326 | 1064 | 261 | -8.302615 | 0.053618 / 0.015903 | 0.019943 / 0.006081 | 0.016529 / 0.005082 | 0.009220 / 0.002827 |
| 10059 | 2426 | 733 | 565 | 322 | 267 | 1083 | 350 | 5.456750 | 0.060712 / 0.018746 | 0.080256 / 0.024384 | 0.090734 / 0.027840 | 0.088791 / 0.027194 |
| 10060 | 2421 | 830 | 662 | 432 | 371 | 1096 | 266 | 0.216116 | 0.077354 / 0.023415 | 0.057009 / 0.017772 | 0.062504 / 0.019687 | 0.057137 / 0.017859 |
| 10061 | 2421 | 777 | 608 | 381 | 316 | 1082 | 305 | -0.024519 | 0.005726 / 0.001690 | 0.014342 / 0.004351 | 0.003801 / 0.001172 | 0.014996 / 0.004647 |
| 10062 | 2437 | 833 | 708 | 455 | 392 | 1147 | 314 | 15.734846 | 0.061535 / 0.018160 | 0.100616 / 0.030220 | 0.076061 / 0.022718 | 0.067014 / 0.020089 |
| 10063 | 2406 | 770 | 581 | 368 | 317 | 1088 | 318 | -15.505788 | 0.017036 / 0.005162 | 0.030293 / 0.009216 | 0.000599 / 0.000180 | 0.007156 / 0.002147 |
| 10064 | 2432 | 794 | 619 | 386 | 326 | 1077 | 283 | 10.253577 | 0.014318 / 0.004351 | 0.013163 / 0.004110 | 0.011073 / 0.003384 | 0.015734 / 0.004780 |
| 10065 | 2417 | 784 | 619 | 355 | 312 | 1089 | 305 | -4.987057 | 0.020856 / 0.006515 | 0.006848 / 0.002145 | 0.032412 / 0.009941 | 0.014235 / 0.004310 |
| 10066 | 2406 | 834 | 655 | 401 | 340 | 1102 | 268 | -16.227692 | 0.106883 / 0.031966 | 0.070716 / 0.021763 | 0.045543 / 0.013788 | 0.040042 / 0.011966 |
| 10067 | 2424 | 775 | 596 | 338 | 285 | 1094 | 319 | 1.531674 | 0.000442 / 0.000130 | 0.032927 / 0.009981 | 0.063475 / 0.019524 | 0.059448 / 0.018026 |
| 10068 | 2423 | 791 | 639 | 406 | 360 | 1091 | 300 | 0.291039 | 0.024703 / 0.007214 | 0.026711 / 0.008248 | 0.029607 / 0.009029 | 0.044305 / 0.013418 |
| 10069 | 2428 | 795 | 635 | 417 | 368 | 1076 | 281 | 5.050404 | 0.024404 / 0.006953 | 0.016353 / 0.004706 | 0.040584 / 0.011687 | 0.050362 / 0.014838 |
| 10070 | 2419 | 834 | 653 | 406 | 342 | 1123 | 289 | -4.190230 | 0.090947 / 0.026890 | 0.053523 / 0.015959 | 0.036450 / 0.010988 | 0.026475 / 0.007951 |
| 10071 | 2436 | 781 | 611 | 398 | 349 | 1076 | 295 | 12.569135 | 0.006767 / 0.001966 | 0.027841 / 0.008298 | 0.002445 / 0.000731 | 0.012993 / 0.003876 |
| 10072 | 2429 | 762 | 579 | 352 | 304 | 1096 | 334 | 5.328501 | 0.022689 / 0.006845 | 0.060315 / 0.018541 | 0.048906 / 0.015239 | 0.037659 / 0.011671 |
| 10073 | 2420 | 771 | 615 | 373 | 321 | 1110 | 339 | -3.912134 | 0.002172 / 0.000636 | 0.000201 / 0.000059 | 0.009694 / 0.002815 | 0.003026 / 0.000885 |
| 10074 | 2418 | 772 | 605 | 373 | 312 | 1092 | 320 | -6.152768 | 0.006486 / 0.001945 | 0.010606 / 0.003175 | 0.006366 / 0.001907 | 0.012276 / 0.003694 |
| 10075 | 2437 | 779 | 607 | 368 | 329 | 1077 | 298 | 12.606597 | 0.009436 / 0.002927 | 0.032124 / 0.010053 | 0.036878 / 0.011657 | 0.013904 / 0.004401 |
| 10076 | 2421 | 816 | 646 | 398 | 346 | 1112 | 296 | -3.634038 | 0.063555 / 0.019013 | 0.042758 / 0.012673 | 0.024674 / 0.007350 | 0.031170 / 0.009287 |
| 10077 | 2428 | 807 | 642 | 389 | 331 | 1102 | 295 | 3.125328 | 0.041988 / 0.012436 | 0.027623 / 0.008180 | 0.002737 / 0.000822 | 0.000950 / 0.000285 |
| 10078 | 2420 | 717 | 559 | 322 | 262 | 1045 | 328 | -5.115307 | 0.068931 / 0.021340 | 0.071467 / 0.022711 | 0.075258 / 0.023471 | 0.079934 / 0.024835 |
| 10079 | 2420 | 811 | 646 | 405 | 356 | 1092 | 281 | -5.355941 | 0.056731 / 0.017670 | 0.042795 / 0.013422 | 0.034440 / 0.011033 | 0.044040 / 0.014220 |
| 10080 | 2412 | 810 | 642 | 396 | 332 | 1103 | 293 | -13.596576 | 0.070453 / 0.020699 | 0.050294 / 0.015200 | 0.034742 / 0.010739 | 0.025328 / 0.007720 |
| 10081 | 2440 | 787 | 609 | 393 | 332 | 1096 | 309 | 14.162789 | 0.001243 / 0.000373 | 0.032346 / 0.009901 | 0.006502 / 0.002006 | 0.012063 / 0.003758 |
| 10082 | 2418 | 800 | 637 | 389 | 340 | 1080 | 280 | -8.077845 | 0.047340 / 0.014166 | 0.036264 / 0.010761 | 0.018768 / 0.005503 | 0.029492 / 0.008701 |
| 10083 | 2433 | 780 | 632 | 372 | 315 | 1093 | 313 | 6.681520 | 0.000816 / 0.000239 | 0.008629 / 0.002548 | 0.025034 / 0.007600 | 0.025702 / 0.007708 |
| 10084 | 2438 | 789 | 618 | 366 | 311 | 1069 | 280 | 11.440886 | 0.004883 / 0.001469 | 0.017277 / 0.005177 | 0.040142 / 0.012013 | 0.037859 / 0.011298 |
| 10085 | 2433 | 785 | 624 | 381 | 320 | 1092 | 307 | 6.200251 | 0.006538 / 0.001950 | 0.001943 / 0.000593 | 0.012215 / 0.003734 | 0.018045 / 0.005482 |
| 10086 | 2433 | 768 | 596 | 361 | 297 | 1093 | 325 | 5.959617 | 0.016897 / 0.004969 | 0.038877 / 0.012028 | 0.038603 / 0.011871 | 0.048760 / 0.014850 |
| 10087 | 2415 | 803 | 659 | 424 | 358 | 1113 | 310 | -12.281018 | 0.059855 / 0.017008 | 0.074285 / 0.021497 | 0.073280 / 0.021665 | 0.060977 / 0.017838 |
| 10088 | 2425 | 776 | 592 | 347 | 287 | 1066 | 290 | -2.521653 | 0.005776 / 0.001747 | 0.033520 / 0.010270 | 0.045498 / 0.014218 | 0.049545 / 0.015552 |
| 10089 | 2422 | 799 | 627 | 392 | 337 | 1114 | 315 | -5.762287 | 0.042357 / 0.012552 | 0.018481 / 0.005481 | 0.018770 / 0.005667 | 0.021151 / 0.006398 |
| 10090 | 2429 | 763 | 602 | 343 | 288 | 1096 | 333 | 0.997078 | 0.016889 / 0.005119 | 0.025258 / 0.007635 | 0.057928 / 0.017321 | 0.055577 / 0.016590 |
| 10091 | 2429 | 762 | 603 | 370 | 323 | 1057 | 295 | 0.756444 | 0.017057 / 0.005365 | 0.022663 / 0.007042 | 0.019026 / 0.005999 | 0.006263 / 0.001969 |
| 10092 | 2424 | 814 | 616 | 379 | 328 | 1123 | 309 | -4.484191 | 0.060762 / 0.018207 | 0.001463 / 0.000444 | 0.000505 / 0.000153 | 0.007475 / 0.002238 |
| 10093 | 2428 | 779 | 600 | 361 | 296 | 1080 | 301 | -0.724826 | 0.007758 / 0.002281 | 0.025506 / 0.007612 | 0.029908 / 0.009007 | 0.041212 / 0.012381 |
| 10094 | 2424 | 811 | 657 | 432 | 366 | 1132 | 321 | -4.965460 | 0.056413 / 0.017204 | 0.056936 / 0.017614 | 0.070887 / 0.022002 | 0.059242 / 0.018213 |
| 10095 | 2419 | 779 | 576 | 343 | 277 | 1107 | 328 | -10.206095 | 0.020298 / 0.006145 | 0.044486 / 0.013693 | 0.040191 / 0.012594 | 0.051587 / 0.016389 |
| 10096 | 2426 | 787 | 613 | 382 | 328 | 1107 | 320 | -3.446729 | 0.022555 / 0.006607 | 0.004003 / 0.001214 | 0.002324 / 0.000717 | 0.006079 / 0.001881 |
| 10097 | 2435 | 814 | 624 | 391 | 328 | 1112 | 298 | 5.312636 | 0.046413 / 0.014043 | 0.001037 / 0.000314 | 0.002625 / 0.000797 | 0.005732 / 0.001736 |
| 10098 | 2438 | 795 | 649 | 403 | 340 | 1092 | 297 | 8.072002 | 0.016828 / 0.005069 | 0.029263 / 0.008783 | 0.015338 / 0.004571 | 0.006840 / 0.002043 |
| 10099 | 2430 | 775 | 594 | 361 | 310 | 1095 | 320 | -0.168633 | 0.001018 / 0.000314 | 0.033508 / 0.010347 | 0.029841 / 0.009200 | 0.022372 / 0.006792 |
| 32768 | 6948 | 2284 | 1742 | 1095 | 763 | 3115 | 831 | -2.354506 | 0.012806 / 0.003857 | 0.017328 / 0.005317 | 0.015326 / 0.004728 | 0.023301 / 0.007207 |
| 32769 | 6977 | 2289 | 1782 | 1106 | 831 | 3166 | 877 | 26.433386 | 0.001412 / 0.000422 | 0.012167 / 0.003695 | 0.023559 / 0.007263 | 0.005047 / 0.001561 |
| 32770 | 6942 | 2267 | 1737 | 1087 | 762 | 3106 | 839 | -8.778722 | 0.007978 / 0.002317 | 0.017126 / 0.005132 | 0.016459 / 0.004969 | 0.021254 / 0.006439 |
| 32771 | 6949 | 2334 | 1774 | 1073 | 763 | 3127 | 793 | -1.990830 | 0.037030 / 0.011000 | 0.002430 / 0.000753 | 0.025535 / 0.007923 | 0.023127 / 0.007230 |
| 32772 | 6931 | 2348 | 1796 | 1106 | 788 | 3223 | 875 | -20.202938 | 0.053258 / 0.015666 | 0.016673 / 0.005039 | 0.001831 / 0.000560 | 0.003291 / 0.001017 |
| 32773 | 6937 | 2285 | 1759 | 1107 | 815 | 3120 | 835 | -14.415046 | 0.019444 / 0.005727 | 0.003799 / 0.001141 | 0.004105 / 0.001254 | 0.006689 / 0.002038 |
| 32774 | 6972 | 2421 | 1919 | 1238 | 890 | 3234 | 813 | 20.372846 | 0.067495 / 0.020205 | 0.055477 / 0.016816 | 0.041081 / 0.012547 | 0.025338 / 0.007792 |
| 32775 | 6929 | 2308 | 1758 | 1058 | 717 | 3139 | 831 | -22.839262 | 0.034215 / 0.010249 | 0.000282 / 0.000087 | 0.022874 / 0.007122 | 0.035066 / 0.010895 |
| 32776 | 6969 | 2425 | 1892 | 1253 | 928 | 3215 | 790 | 16.948630 | 0.070020 / 0.021259 | 0.043236 / 0.013425 | 0.048279 / 0.015186 | 0.043890 / 0.013732 |
| 32777 | 6956 | 2277 | 1798 | 1147 | 801 | 3150 | 873 | 3.736522 | 0.006524 / 0.001912 | 0.006051 / 0.001828 | 0.006035 / 0.001870 | 0.008332 / 0.002604 |
| 32778 | 6949 | 2313 | 1779 | 1160 | 863 | 3134 | 821 | -3.475586 | 0.027013 / 0.008123 | 0.000410 / 0.000125 | 0.015229 / 0.004776 | 0.023521 / 0.007350 |
| 32779 | 6942 | 2254 | 1740 | 1107 | 786 | 3092 | 838 | -10.687694 | 0.002336 / 0.000691 | 0.014480 / 0.004428 | 0.005753 / 0.001782 | 0.008635 / 0.002660 |
| 32780 | 6982 | 2361 | 1843 | 1199 | 883 | 3181 | 820 | 29.100198 | 0.034447 / 0.010304 | 0.015162 / 0.004643 | 0.018272 / 0.005701 | 0.017720 / 0.005546 |
| 32781 | 6939 | 2314 | 1783 | 1159 | 833 | 3174 | 860 | -14.111910 | 0.032733 / 0.009812 | 0.007267 / 0.002245 | 0.019856 / 0.006194 | 0.014691 / 0.004599 |
| 32782 | 6944 | 2276 | 1739 | 1079 | 771 | 3151 | 875 | -9.324018 | 0.012043 / 0.003633 | 0.015531 / 0.004790 | 0.019190 / 0.006025 | 0.016046 / 0.005026 |
| 32783 | 6960 | 2311 | 1762 | 1127 | 816 | 3132 | 821 | 6.463874 | 0.021637 / 0.006406 | 0.012425 / 0.003717 | 0.004445 / 0.001350 | 0.002577 / 0.000781 |
| 32784 | 6982 | 2306 | 1809 | 1135 | 833 | 3148 | 842 | 28.251766 | 0.008535 / 0.002539 | 0.000334 / 0.000102 | 0.010787 / 0.003326 | 0.004747 / 0.001468 |
| 32785 | 6942 | 2258 | 1722 | 1062 | 760 | 3112 | 854 | -11.960342 | 0.004839 / 0.001422 | 0.022582 / 0.006851 | 0.026121 / 0.008073 | 0.020061 / 0.006203 |
| 32786 | 6974 | 2325 | 1802 | 1172 | 865 | 3161 | 836 | 19.827550 | 0.021423 / 0.006454 | 0.000280 / 0.000086 | 0.010199 / 0.003174 | 0.013751 / 0.004320 |
| 32787 | 6952 | 2298 | 1744 | 1072 | 786 | 3142 | 844 | -2.384558 | 0.019521 / 0.005776 | 0.016765 / 0.005069 | 0.026078 / 0.008010 | 0.012429 / 0.003839 |
| 32788 | 6955 | 2320 | 1780 | 1064 | 745 | 3139 | 819 | 0.403334 | 0.028169 / 0.008526 | 0.000977 / 0.000300 | 0.030959 / 0.009563 | 0.032728 / 0.010137 |
| 32789 | 6958 | 2288 | 1710 | 1088 | 784 | 3148 | 860 | 3.191226 | 0.011777 / 0.003543 | 0.034807 / 0.010735 | 0.020751 / 0.006477 | 0.015610 / 0.004892 |
| 32790 | 6963 | 2275 | 1777 | 1157 | 828 | 3137 | 862 | 7.979118 | 0.003256 / 0.000976 | 0.005839 / 0.001800 | 0.008825 / 0.002744 | 0.002373 / 0.000740 |
| 32791 | 6946 | 2274 | 1744 | 1096 | 773 | 3123 | 849 | -9.232990 | 0.011117 / 0.003303 | 0.013562 / 0.004085 | 0.011475 / 0.003558 | 0.015270 / 0.004702 |
| 32792 | 6929 | 2340 | 1778 | 1097 | 781 | 3171 | 831 | -26.445098 | 0.050702 / 0.015310 | 0.010780 / 0.003288 | 0.003019 / 0.000943 | 0.003441 / 0.001079 |
| 32793 | 6990 | 2332 | 1824 | 1142 | 841 | 3131 | 799 | 34.342794 | 0.017632 / 0.005326 | 0.003704 / 0.001136 | 0.010327 / 0.003199 | 0.003822 / 0.001185 |
| 32794 | 6959 | 2282 | 1789 | 1136 | 819 | 3117 | 835 | 3.130686 | 0.008961 / 0.002640 | 0.001968 / 0.000589 | 0.001317 / 0.000405 | 0.000420 / 0.000129 |
| 32795 | 6945 | 2294 | 1715 | 1040 | 746 | 3145 | 851 | -11.081422 | 0.021558 / 0.006409 | 0.026147 / 0.008027 | 0.036654 / 0.011376 | 0.026881 / 0.008339 |
| 32796 | 6942 | 2411 | 1861 | 1158 | 847 | 3196 | 785 | -14.293530 | 0.079416 / 0.023719 | 0.044247 / 0.013456 | 0.019742 / 0.006075 | 0.021863 / 0.006666 |
| 32797 | 6961 | 2300 | 1768 | 1104 | 799 | 3105 | 805 | 4.494362 | 0.016941 / 0.005030 | 0.008541 / 0.002614 | 0.014070 / 0.004365 | 0.009420 / 0.002910 |
| 32798 | 6965 | 2350 | 1853 | 1183 | 872 | 3161 | 811 | 8.282254 | 0.039431 / 0.011652 | 0.029891 / 0.009040 | 0.021012 / 0.006431 | 0.022771 / 0.007025 |
| 32799 | 6950 | 2330 | 1785 | 1117 | 815 | 3156 | 826 | -6.929854 | 0.036488 / 0.010978 | 0.004702 / 0.001456 | 0.002774 / 0.000868 | 0.003287 / 0.001024 |
| 32800 | 6939 | 2235 | 1697 | 1039 | 738 | 3092 | 857 | -18.141962 | 0.003612 / 0.001089 | 0.031389 / 0.009616 | 0.033528 / 0.010499 | 0.027097 / 0.008459 |
| 32801 | 6953 | 2342 | 1848 | 1149 | 837 | 3178 | 836 | -4.354070 | 0.042092 / 0.012340 | 0.033493 / 0.010164 | 0.010808 / 0.003393 | 0.012279 / 0.003850 |
| 32802 | 6991 | 2318 | 1792 | 1154 | 857 | 3178 | 860 | 33.433822 | 0.011488 / 0.003424 | 0.010688 / 0.003315 | 0.004261 / 0.001321 | 0.004159 / 0.001281 |
| 32803 | 6932 | 2247 | 1713 | 1038 | 742 | 3135 | 888 | -25.778286 | 0.005845 / 0.001774 | 0.019912 / 0.006172 | 0.030098 / 0.009491 | 0.021378 / 0.006720 |
| 32804 | 6949 | 2338 | 1788 | 1109 | 820 | 3168 | 830 | -8.990394 | 0.040876 / 0.012439 | 0.006996 / 0.002213 | 0.005291 / 0.001672 | 0.006709 / 0.002102 |
| 32805 | 6937 | 2330 | 1776 | 1080 | 765 | 3137 | 807 | -21.202502 | 0.044154 / 0.013058 | 0.007484 / 0.002239 | 0.013376 / 0.004099 | 0.013135 / 0.004066 |
| 32806 | 6978 | 2384 | 1855 | 1147 | 818 | 3193 | 809 | 19.585390 | 0.050723 / 0.014865 | 0.025376 / 0.007694 | 0.001047 / 0.000324 | 0.007414 / 0.002296 |
| 32807 | 6956 | 2303 | 1730 | 1062 | 779 | 3125 | 822 | -2.626718 | 0.022245 / 0.006450 | 0.023773 / 0.007066 | 0.030709 / 0.009356 | 0.015485 / 0.004720 |
| 32808 | 6976 | 2301 | 1767 | 1153 | 854 | 3134 | 833 | 17.161174 | 0.011241 / 0.003299 | 0.015210 / 0.004586 | 0.002885 / 0.000874 | 0.010558 / 0.003205 |
| 32809 | 6944 | 2313 | 1810 | 1099 | 796 | 3144 | 831 | -15.050934 | 0.032947 / 0.009671 | 0.020610 / 0.006216 | 0.007283 / 0.002265 | 0.001613 / 0.000498 |
| 32810 | 6936 | 2302 | 1761 | 1119 | 772 | 3172 | 870 | -23.263042 | 0.030861 / 0.009270 | 0.001099 / 0.000335 | 0.005821 / 0.001795 | 0.009106 / 0.002778 |
| 32811 | 6965 | 2387 | 1820 | 1213 | 844 | 3218 | 831 | 5.524850 | 0.058916 / 0.017292 | 0.015377 / 0.004663 | 0.036599 / 0.011146 | 0.011208 / 0.003434 |
| 32812 | 6960 | 2335 | 1831 | 1150 | 856 | 3124 | 789 | 0.312742 | 0.035815 / 0.010572 | 0.023042 / 0.006988 | 0.009250 / 0.002846 | 0.019092 / 0.005906 |
| 32813 | 6975 | 2315 | 1776 | 1142 | 831 | 3179 | 864 | 15.100634 | 0.018472 / 0.005552 | 0.009800 / 0.003040 | 0.001392 / 0.000432 | 0.000593 / 0.000185 |
| 32814 | 6952 | 2307 | 1772 | 1117 | 806 | 3122 | 815 | -8.111474 | 0.025598 / 0.007749 | 0.000961 / 0.000294 | 0.002265 / 0.000696 | 0.000245 / 0.000075 |
| 32815 | 6965 | 2341 | 1824 | 1161 | 816 | 3157 | 816 | 4.676418 | 0.037009 / 0.010770 | 0.017750 / 0.005328 | 0.012479 / 0.003782 | 0.001554 / 0.000479 |
| 32816 | 6959 | 2263 | 1682 | 993 | 712 | 3113 | 850 | -1.535690 | 0.001500 / 0.000454 | 0.045639 / 0.014188 | 0.062113 / 0.019469 | 0.046090 / 0.014535 |
| 32817 | 6959 | 2278 | 1726 | 1052 | 738 | 3157 | 879 | -1.747798 | 0.008821 / 0.002630 | 0.025721 / 0.007842 | 0.035466 / 0.010965 | 0.034581 / 0.010772 |
| 32818 | 6944 | 2297 | 1764 | 1118 | 809 | 3124 | 827 | -16.959906 | 0.025763 / 0.007552 | 0.000676 / 0.000204 | 0.002284 / 0.000702 | 0.005206 / 0.001617 |
| 32819 | 6974 | 2278 | 1786 | 1136 | 786 | 3139 | 861 | 12.827986 | 0.001687 / 0.000514 | 0.004260 / 0.001327 | 0.003186 / 0.000997 | 0.019093 / 0.005963 |
| 32820 | 6967 | 2299 | 1780 | 1149 | 816 | 3159 | 860 | 5.615878 | 0.015257 / 0.004554 | 0.003805 / 0.001163 | 0.006091 / 0.001899 | 0.002011 / 0.000631 |
| 32821 | 6973 | 2294 | 1756 | 1137 | 841 | 3180 | 886 | 11.403770 | 0.010234 / 0.002993 | 0.018242 / 0.005441 | 0.002167 / 0.000659 | 0.006987 / 0.002121 |
| 32822 | 6961 | 2304 | 1760 | 1057 | 737 | 3158 | 854 | -0.808338 | 0.020448 / 0.006180 | 0.010086 / 0.003129 | 0.033299 / 0.010403 | 0.035569 / 0.011065 |
| 32823 | 6968 | 2344 | 1847 | 1159 | 835 | 3144 | 800 | 5.979554 | 0.036747 / 0.010930 | 0.027716 / 0.008377 | 0.010657 / 0.003266 | 0.006628 / 0.002033 |
| 32824 | 6959 | 2344 | 1815 | 1127 | 831 | 3161 | 817 | -3.232554 | 0.042180 / 0.012258 | 0.016966 / 0.005106 | 0.000029 / 0.000009 | 0.009067 / 0.002781 |
| 32825 | 6965 | 2326 | 1779 | 1089 | 784 | 3171 | 845 | 2.555338 | 0.029588 / 0.008822 | 0.002997 / 0.000906 | 0.020508 / 0.006301 | 0.015502 / 0.004804 |
| 32826 | 6963 | 2329 | 1751 | 1100 | 764 | 3123 | 794 | 0.343230 | 0.031540 / 0.009563 | 0.014896 / 0.004618 | 0.013957 / 0.004410 | 0.023185 / 0.007364 |
| 32827 | 6957 | 2254 | 1752 | 1099 | 770 | 3144 | 890 | -5.868878 | 0.001097 / 0.000326 | 0.011890 / 0.003593 | 0.011926 / 0.003670 | 0.018134 / 0.005618 |
| 32828 | 6979 | 2266 | 1724 | 1098 | 787 | 3080 | 814 | 15.919014 | 0.005910 / 0.001737 | 0.036044 / 0.010723 | 0.022757 / 0.006928 | 0.020505 / 0.006290 |
| 32829 | 6932 | 2386 | 1827 | 1174 | 860 | 3203 | 817 | -31.293094 | 0.076347 / 0.022363 | 0.036387 / 0.010866 | 0.035863 / 0.010794 | 0.036590 / 0.011005 |
| 32830 | 6949 | 2287 | 1744 | 1015 | 710 | 3180 | 893 | -14.505202 | 0.018940 / 0.005636 | 0.011515 / 0.003529 | 0.047096 / 0.014534 | 0.042241 / 0.013027 |
| 32831 | 6977 | 2357 | 1858 | 1245 | 919 | 3175 | 818 | 13.282690 | 0.038887 / 0.011684 | 0.028855 / 0.008868 | 0.046435 / 0.014540 | 0.041579 / 0.013034 |
| 50000 | 10269 | 3265 | 2423 | 1558 | 1160 | 4605 | 1340 | -24.856014 | 0.015765 / 0.004598 | 0.014889 / 0.004503 | 0.024602 / 0.007486 | 0.030345 / 0.009287 |
| 50001 | 10297 | 3334 | 2532 | 1738 | 1347 | 4623 | 1289 | 2.938109 | 0.029660 / 0.008581 | 0.011411 / 0.003391 | 0.024208 / 0.007313 | 0.020487 / 0.006198 |
| 50002 | 10305 | 3287 | 2449 | 1630 | 1246 | 4643 | 1356 | 10.732232 | 0.011179 / 0.003251 | 0.017916 / 0.005427 | 0.012837 / 0.003933 | 0.014205 / 0.004367 |
| 50003 | 10328 | 3283 | 2463 | 1667 | 1310 | 4559 | 1276 | 33.526355 | 0.002217 / 0.000643 | 0.020842 / 0.006272 | 0.008339 / 0.002552 | 0.001208 / 0.000370 |
| 50004 | 10283 | 3281 | 2445 | 1608 | 1217 | 4613 | 1332 | -11.679522 | 0.016426 / 0.004841 | 0.011962 / 0.003658 | 0.012673 / 0.003908 | 0.016266 / 0.005022 |
| 50005 | 10285 | 3201 | 2357 | 1578 | 1205 | 4549 | 1348 | -9.885400 | 0.010811 / 0.003119 | 0.042079 / 0.012393 | 0.023188 / 0.007001 | 0.021055 / 0.006365 |
| 50006 | 10299 | 3301 | 2496 | 1669 | 1317 | 4664 | 1363 | 3.908723 | 0.018077 / 0.005249 | 0.000754 / 0.000224 | 0.001669 / 0.000501 | 0.010530 / 0.003177 |
| 50007 | 10281 | 3282 | 2469 | 1574 | 1216 | 4644 | 1362 | -14.297154 | 0.017793 / 0.005175 | 0.003614 / 0.001084 | 0.022846 / 0.006970 | 0.016016 / 0.004873 |
| 50008 | 10300 | 3371 | 2571 | 1724 | 1338 | 4634 | 1263 | 4.496969 | 0.040103 / 0.011975 | 0.022915 / 0.006991 | 0.018797 / 0.005778 | 0.016684 / 0.005153 |
| 50009 | 10298 | 3303 | 2427 | 1592 | 1204 | 4601 | 1298 | 2.291092 | 0.019155 / 0.005582 | 0.022583 / 0.006782 | 0.022440 / 0.006828 | 0.025417 / 0.007646 |
| 50010 | 10341 | 3308 | 2463 | 1620 | 1267 | 4633 | 1325 | 45.085215 | 0.006478 / 0.001898 | 0.024787 / 0.007415 | 0.027144 / 0.008234 | 0.018744 / 0.005663 |
| 50011 | 10300 | 3341 | 2526 | 1683 | 1298 | 4633 | 1292 | 3.879338 | 0.030814 / 0.009104 | 0.008829 / 0.002668 | 0.006077 / 0.001847 | 0.004315 / 0.001322 |
| 50012 | 10276 | 3339 | 2523 | 1648 | 1277 | 4620 | 1281 | -20.326539 | 0.038216 / 0.011279 | 0.015528 / 0.004733 | 0.002590 / 0.000798 | 0.005297 / 0.001635 |
| 50013 | 10297 | 3270 | 2424 | 1565 | 1179 | 4558 | 1288 | 0.467584 | 0.008540 / 0.002530 | 0.022805 / 0.006916 | 0.030150 / 0.009287 | 0.032183 / 0.009908 |
| 50014 | 10301 | 3378 | 2514 | 1637 | 1247 | 4618 | 1240 | 4.261706 | 0.042618 / 0.012639 | 0.004800 / 0.001451 | 0.008758 / 0.002665 | 0.011908 / 0.003673 |
| 50015 | 10264 | 3331 | 2470 | 1642 | 1274 | 4619 | 1288 | -32.944171 | 0.040081 / 0.011724 | 0.002639 / 0.000789 | 0.004697 / 0.001434 | 0.008377 / 0.002566 |
| 50016 | 10289 | 3332 | 2512 | 1597 | 1223 | 4664 | 1332 | -8.150048 | 0.031743 / 0.009376 | 0.007981 / 0.002455 | 0.017232 / 0.005356 | 0.015394 / 0.004809 |
| 50017 | 10296 | 3379 | 2545 | 1667 | 1240 | 4655 | 1276 | -1.355925 | 0.045850 / 0.013269 | 0.016937 / 0.004993 | 0.002576 / 0.000783 | 0.012474 / 0.003817 |
| 50018 | 10270 | 3278 | 2487 | 1651 | 1290 | 4525 | 1247 | -27.561802 | 0.020246 / 0.006013 | 0.006296 / 0.001905 | 0.005826 / 0.001776 | 0.011786 / 0.003591 |
| 50019 | 10303 | 3245 | 2449 | 1645 | 1258 | 4604 | 1359 | 5.232321 | 0.001353 / 0.000398 | 0.016754 / 0.004977 | 0.006649 / 0.001999 | 0.008985 / 0.002712 |
| 50020 | 10277 | 3345 | 2522 | 1666 | 1285 | 4656 | 1311 | -20.973556 | 0.040355 / 0.011875 | 0.015442 / 0.004659 | 0.008409 / 0.002587 | 0.007974 / 0.002456 |
| 50021 | 10305 | 3252 | 2428 | 1604 | 1212 | 4582 | 1330 | 6.820567 | 0.000459 / 0.000134 | 0.023735 / 0.007155 | 0.020055 / 0.006113 | 0.023888 / 0.007309 |
| 50022 | 10315 | 3310 | 2515 | 1725 | 1332 | 4567 | 1257 | 16.614689 | 0.016374 / 0.004801 | 0.001098 / 0.000332 | 0.015272 / 0.004671 | 0.011095 / 0.003380 |
| 50023 | 10308 | 3394 | 2598 | 1751 | 1415 | 4660 | 1266 | 9.408812 | 0.046178 / 0.013666 | 0.030108 / 0.009100 | 0.025919 / 0.007917 | 0.039889 / 0.012156 |
| 50024 | 10271 | 3283 | 2401 | 1530 | 1123 | 4580 | 1297 | -27.797065 | 0.021996 / 0.006524 | 0.021400 / 0.006430 | 0.032511 / 0.009953 | 0.041308 / 0.012609 |
| 50025 | 10343 | 3307 | 2451 | 1647 | 1280 | 4600 | 1293 | 43.997058 | 0.006339 / 0.001852 | 0.028389 / 0.008497 | 0.018156 / 0.005516 | 0.014153 / 0.004286 |
| 50026 | 10322 | 3285 | 2474 | 1571 | 1200 | 4624 | 1339 | 22.791181 | 0.006002 / 0.001772 | 0.013892 / 0.004236 | 0.034795 / 0.010839 | 0.032215 / 0.009993 |
| 50027 | 10271 | 3228 | 2403 | 1560 | 1208 | 4550 | 1322 | -28.414696 | 0.004003 / 0.001211 | 0.019948 / 0.006190 | 0.022219 / 0.006981 | 0.013639 / 0.004281 |
| 50028 | 10313 | 3350 | 2528 | 1676 | 1282 | 4670 | 1320 | 13.379427 | 0.031022 / 0.008977 | 0.006343 / 0.001899 | 0.000791 / 0.000239 | 0.003789 / 0.001143 |
| 50029 | 10305 | 3390 | 2572 | 1668 | 1284 | 4640 | 1250 | 5.173550 | 0.046752 / 0.013655 | 0.023127 / 0.006962 | 0.000839 / 0.000256 | 0.000509 / 0.000156 |
| 50030 | 10268 | 3330 | 2514 | 1629 | 1270 | 4625 | 1295 | -32.032328 | 0.039047 / 0.011478 | 0.016391 / 0.004957 | 0.000256 / 0.000079 | 0.006801 / 0.002101 |
| 50031 | 10321 | 3283 | 2444 | 1605 | 1234 | 4612 | 1329 | 20.761795 | 0.006016 / 0.001744 | 0.023525 / 0.006971 | 0.024491 / 0.007365 | 0.021623 / 0.006516 |
| 50032 | 10308 | 3314 | 2483 | 1661 | 1304 | 4567 | 1253 | 7.555918 | 0.020706 / 0.006028 | 0.006424 / 0.001920 | 0.002177 / 0.000664 | 0.005051 / 0.001546 |
| 50033 | 10281 | 3320 | 2526 | 1700 | 1283 | 4631 | 1311 | -19.649959 | 0.032016 / 0.009288 | 0.016402 / 0.004921 | 0.018939 / 0.005795 | 0.007143 / 0.002176 |
| 50034 | 10295 | 3325 | 2442 | 1601 | 1258 | 4637 | 1312 | -5.855836 | 0.028747 / 0.008415 | 0.015338 / 0.004590 | 0.016913 / 0.005172 | 0.005229 / 0.001597 |
| 50035 | 10287 | 3260 | 2449 | 1592 | 1223 | 4570 | 1310 | -14.061713 | 0.009801 / 0.002894 | 0.010283 / 0.003120 | 0.017177 / 0.005256 | 0.013601 / 0.004206 |
| 50036 | 10301 | 3286 | 2429 | 1595 | 1208 | 4598 | 1312 | -0.267590 | 0.013675 / 0.004069 | 0.021084 / 0.006401 | 0.020491 / 0.006300 | 0.022707 / 0.006998 |
| 50037 | 10314 | 3386 | 2531 | 1676 | 1288 | 4638 | 1252 | 12.526533 | 0.041918 / 0.012512 | 0.007346 / 0.002251 | 0.001024 / 0.000317 | 0.001532 / 0.000475 |
| 50038 | 10290 | 3388 | 2607 | 1716 | 1328 | 4738 | 1350 | -11.679344 | 0.052204 / 0.015082 | 0.040265 / 0.011989 | 0.021582 / 0.006555 | 0.018811 / 0.005761 |
| 50039 | 10292 | 3250 | 2402 | 1580 | 1217 | 4559 | 1309 | -9.885222 | 0.005002 / 0.001490 | 0.026484 / 0.008110 | 0.021958 / 0.006838 | 0.016636 / 0.005202 |
| 50040 | 10328 | 3386 | 2538 | 1727 | 1345 | 4702 | 1316 | 25.908901 | 0.038056 / 0.011181 | 0.005323 / 0.001615 | 0.012773 / 0.003950 | 0.012030 / 0.003741 |
| 50041 | 10308 | 3314 | 2455 | 1582 | 1216 | 4641 | 1327 | 5.703024 | 0.021027 / 0.006171 | 0.014825 / 0.004478 | 0.026556 / 0.008152 | 0.022182 / 0.006809 |
| 50042 | 10308 | 3289 | 2546 | 1716 | 1303 | 4632 | 1343 | 5.497147 | 0.012809 / 0.003760 | 0.014596 / 0.004365 | 0.015818 / 0.004864 | 0.005322 / 0.001649 |
| 50043 | 10296 | 3309 | 2453 | 1580 | 1225 | 4668 | 1359 | -6.708730 | 0.023586 / 0.006886 | 0.011653 / 0.003482 | 0.023737 / 0.007157 | 0.015544 / 0.004742 |
| 50044 | 10342 | 3383 | 2564 | 1730 | 1321 | 4697 | 1314 | 39.085393 | 0.032797 / 0.009576 | 0.009441 / 0.002834 | 0.009803 / 0.002947 | 0.000434 / 0.000131 |
| 50045 | 10298 | 3271 | 2476 | 1637 | 1236 | 4569 | 1298 | -5.120484 | 0.010426 / 0.003028 | 0.004755 / 0.001412 | 0.005880 / 0.001781 | 0.012568 / 0.003832 |
| 50046 | 10295 | 3279 | 2463 | 1537 | 1184 | 4593 | 1314 | -8.326361 | 0.014278 / 0.004111 | 0.008069 / 0.002368 | 0.037105 / 0.011187 | 0.028200 / 0.008575 |
| 50047 | 10314 | 3293 | 2503 | 1692 | 1329 | 4630 | 1337 | 10.467761 | 0.012771 / 0.003652 | 0.000991 / 0.000291 | 0.006886 / 0.002061 | 0.012306 / 0.003700 |
| 50048 | 10337 | 3408 | 2600 | 1712 | 1331 | 4701 | 1293 | 33.261884 | 0.043037 / 0.012558 | 0.023073 / 0.006884 | 0.005832 / 0.001783 | 0.005474 / 0.001678 |
| 50049 | 10282 | 3320 | 2511 | 1625 | 1233 | 4620 | 1300 | -21.943993 | 0.031706 / 0.009429 | 0.011745 / 0.003629 | 0.004150 / 0.001303 | 0.007859 / 0.002478 |
| 50050 | 10293 | 3351 | 2512 | 1730 | 1374 | 4616 | 1265 | -11.149870 | 0.038986 / 0.011376 | 0.008970 / 0.002669 | 0.026109 / 0.007847 | 0.033975 / 0.010172 |
| 50051 | 10256 | 3321 | 2427 | 1573 | 1190 | 4565 | 1244 | -48.355747 | 0.040856 / 0.012133 | 0.006425 / 0.001964 | 0.012188 / 0.003784 | 0.013116 / 0.004081 |
| 50052 | 10317 | 3370 | 2535 | 1672 | 1295 | 4615 | 1245 | 12.438376 | 0.036659 / 0.010912 | 0.008532 / 0.002618 | 0.000195 / 0.000061 | 0.000717 / 0.000226 |
| 50053 | 10285 | 3258 | 2483 | 1597 | 1221 | 4658 | 1400 | -19.767501 | 0.010812 / 0.003201 | 0.002382 / 0.000719 | 0.013935 / 0.004201 | 0.012530 / 0.003814 |
| 50054 | 10318 | 3371 | 2492 | 1666 | 1335 | 4690 | 1319 | 13.026622 | 0.038230 / 0.010958 | 0.005397 / 0.001594 | 0.002261 / 0.000682 | 0.013398 / 0.004066 |
| 50055 | 10297 | 3279 | 2492 | 1602 | 1201 | 4572 | 1293 | -8.179256 | 0.013791 / 0.004099 | 0.001498 / 0.000457 | 0.015728 / 0.004842 | 0.022369 / 0.006883 |
| 50056 | 10281 | 3353 | 2494 | 1637 | 1240 | 4658 | 1305 | -24.385133 | 0.044340 / 0.012873 | 0.007385 / 0.002224 | 0.000417 / 0.000128 | 0.004983 / 0.001526 |
| 50057 | 10299 | 3402 | 2567 | 1704 | 1336 | 4711 | 1309 | -6.591010 | 0.053943 / 0.015874 | 0.024983 / 0.007575 | 0.015943 / 0.004902 | 0.019546 / 0.006068 |
| 50058 | 10346 | 3301 | 2497 | 1648 | 1250 | 4619 | 1318 | 40.203113 | 0.005194 / 0.001511 | 0.012604 / 0.003753 | 0.016590 / 0.005059 | 0.022190 / 0.006798 |
| 50059 | 10268 | 3338 | 2487 | 1619 | 1242 | 4643 | 1305 | -38.002764 | 0.043406 / 0.012736 | 0.009477 / 0.002857 | 0.001011 / 0.000309 | 0.000047 / 0.000014 |
| 50060 | 10310 | 3266 | 2431 | 1596 | 1223 | 4631 | 1365 | 3.791359 | 0.005474 / 0.001640 | 0.021641 / 0.006645 | 0.021278 / 0.006595 | 0.018945 / 0.005913 |
| 50061 | 10295 | 3367 | 2573 | 1682 | 1302 | 4648 | 1281 | -11.414518 | 0.044103 / 0.012924 | 0.028715 / 0.008610 | 0.010584 / 0.003222 | 0.010470 / 0.003226 |
| 50062 | 10308 | 3255 | 2421 | 1562 | 1184 | 4584 | 1329 | 1.379605 | 0.002703 / 0.000795 | 0.024221 / 0.007392 | 0.031432 / 0.009667 | 0.030502 / 0.009469 |
| 50063 | 10300 | 3327 | 2489 | 1690 | 1302 | 4637 | 1310 | -6.826272 | 0.028598 / 0.008576 | 0.000014 / 0.000004 | 0.011497 / 0.003546 | 0.008945 / 0.002774 |
| 65536 | 13187 | 4266 | 3174 | 2196 | 1581 | 5862 | 1596 | 33.492752 | 0.020359 / 0.005947 | 0.006562 / 0.001975 | 0.008763 / 0.002656 | 0.004537 / 0.001387 |
| 65537 | 13156 | 4290 | 3203 | 2157 | 1540 | 5895 | 1605 | 2.292046 | 0.034345 / 0.010168 | 0.008575 / 0.002610 | 0.006820 / 0.002086 | 0.002156 / 0.000664 |
| 65538 | 13113 | 4238 | 3127 | 2175 | 1617 | 5919 | 1681 | -40.908661 | 0.032197 / 0.009525 | 0.000377 / 0.000114 | 0.022063 / 0.006758 | 0.031937 / 0.009831 |
| 65539 | 13164 | 4349 | 3242 | 2201 | 1589 | 5985 | 1636 | 9.890633 | 0.049081 / 0.014072 | 0.016970 / 0.005003 | 0.016267 / 0.004864 | 0.012755 / 0.003824 |
| 65540 | 13171 | 4262 | 3176 | 2065 | 1465 | 5906 | 1644 | 16.689926 | 0.023745 / 0.006938 | 0.001777 / 0.000530 | 0.019686 / 0.005983 | 0.019942 / 0.006110 |
| 65541 | 13199 | 4254 | 3193 | 2165 | 1545 | 5930 | 1676 | 44.489219 | 0.014363 / 0.004206 | 0.004484 / 0.001351 | 0.001623 / 0.000503 | 0.006909 / 0.002144 |
| 65542 | 13150 | 4221 | 3111 | 2109 | 1518 | 5855 | 1634 | -4.711487 | 0.018673 / 0.005449 | 0.012816 / 0.003854 | 0.003305 / 0.001024 | 0.001496 / 0.000466 |
| 65543 | 13121 | 4233 | 3093 | 2020 | 1444 | 5868 | 1635 | -33.912194 | 0.029245 / 0.008612 | 0.009971 / 0.002995 | 0.018511 / 0.005568 | 0.012764 / 0.003863 |
| 65544 | 13180 | 4221 | 3159 | 2104 | 1467 | 5926 | 1705 | 24.887100 | 0.010773 / 0.003197 | 0.008062 / 0.002439 | 0.011928 / 0.003633 | 0.021503 / 0.006564 |
| 65545 | 13157 | 4240 | 3221 | 2145 | 1554 | 5867 | 1627 | 1.686393 | 0.022253 / 0.006405 | 0.013689 / 0.004028 | 0.004165 / 0.001238 | 0.005989 / 0.001799 |
| 65546 | 13164 | 4293 | 3177 | 2124 | 1517 | 5948 | 1655 | 8.485686 | 0.034398 / 0.009906 | 0.000549 / 0.000164 | 0.002890 / 0.000877 | 0.005020 / 0.001531 |
| 65547 | 13149 | 4231 | 3176 | 2085 | 1520 | 5925 | 1694 | -6.715020 | 0.021485 / 0.006354 | 0.004080 / 0.001240 | 0.008641 / 0.002691 | 0.000483 / 0.000150 |
| 65548 | 13167 | 4245 | 3154 | 2101 | 1509 | 5912 | 1667 | 11.084273 | 0.020535 / 0.006051 | 0.005863 / 0.001788 | 0.009176 / 0.002826 | 0.007535 / 0.002339 |
| 65549 | 13167 | 4177 | 3105 | 2018 | 1441 | 5865 | 1688 | 10.883567 | 0.003032 / 0.000897 | 0.018292 / 0.005498 | 0.029882 / 0.009117 | 0.024309 / 0.007490 |
| 65550 | 13159 | 4244 | 3200 | 2136 | 1545 | 5921 | 1677 | 2.682860 | 0.022763 / 0.006608 | 0.007809 / 0.002338 | 0.001524 / 0.000465 | 0.003320 / 0.001030 |
| 65551 | 13127 | 4231 | 3148 | 2096 | 1468 | 5914 | 1683 | -29.517847 | 0.027568 / 0.008097 | 0.002813 / 0.000849 | 0.000367 / 0.000111 | 0.007725 / 0.002362 |
| 65552 | 13131 | 4270 | 3220 | 2143 | 1562 | 5855 | 1585 | -25.718553 | 0.036860 / 0.010771 | 0.020087 / 0.006038 | 0.010425 / 0.003176 | 0.014748 / 0.004506 |
| 65553 | 13182 | 4220 | 3089 | 2034 | 1454 | 5909 | 1689 | 25.080740 | 0.010526 / 0.003077 | 0.025711 / 0.007780 | 0.029069 / 0.008961 | 0.024592 / 0.007560 |
| 65554 | 13167 | 4346 | 3247 | 2232 | 1654 | 5991 | 1645 | 9.880034 | 0.047107 / 0.013800 | 0.017961 / 0.005362 | 0.023742 / 0.007218 | 0.028584 / 0.008774 |
| 65555 | 13157 | 4338 | 3249 | 2206 | 1588 | 5953 | 1615 | -0.320673 | 0.049311 / 0.013973 | 0.021512 / 0.006289 | 0.020078 / 0.006020 | 0.015004 / 0.004538 |
| 65556 | 13131 | 4209 | 3105 | 2106 | 1521 | 5881 | 1672 | -26.521380 | 0.021318 / 0.006167 | 0.008925 / 0.002673 | 0.001358 / 0.000410 | 0.004723 / 0.001438 |
| 65557 | 13131 | 4142 | 3087 | 2032 | 1426 | 5850 | 1708 | -26.722086 | 0.003704 / 0.001090 | 0.013258 / 0.004015 | 0.016747 / 0.005194 | 0.018539 / 0.005764 |
| 65558 | 13164 | 4238 | 3188 | 2130 | 1542 | 5959 | 1721 | 6.077207 | 0.020328 / 0.005884 | 0.003944 / 0.001172 | 0.000750 / 0.000231 | 0.001852 / 0.000569 |
| 65559 | 13182 | 4241 | 3170 | 2081 | 1439 | 5923 | 1682 | 23.876501 | 0.016135 / 0.004748 | 0.005114 / 0.001549 | 0.017149 / 0.005300 | 0.027876 / 0.008597 |
| 65560 | 13209 | 4273 | 3153 | 2129 | 1511 | 5952 | 1679 | 50.675794 | 0.017568 / 0.005127 | 0.016291 / 0.004865 | 0.012282 / 0.003687 | 0.017058 / 0.005160 |
| 65561 | 13128 | 4145 | 3045 | 2005 | 1458 | 5887 | 1742 | -30.524913 | 0.005404 / 0.001589 | 0.022911 / 0.006941 | 0.022758 / 0.006972 | 0.009897 / 0.003045 |
| 65562 | 13155 | 4291 | 3221 | 2152 | 1533 | 5916 | 1625 | -3.725619 | 0.036674 / 0.010643 | 0.014632 / 0.004412 | 0.007091 / 0.002177 | 0.002025 / 0.000624 |
| 65563 | 13153 | 4331 | 3262 | 2119 | 1511 | 5976 | 1645 | -5.926326 | 0.046719 / 0.013863 | 0.025574 / 0.007710 | 0.000480 / 0.000148 | 0.002795 / 0.000864 |
| 65564 | 13224 | 4323 | 3228 | 2159 | 1556 | 5983 | 1660 | 64.872968 | 0.026848 / 0.007825 | 0.000862 / 0.000260 | 0.008119 / 0.002479 | 0.009251 / 0.002812 |
| 65565 | 13168 | 4230 | 3134 | 2048 | 1418 | 5871 | 1641 | 8.672261 | 0.017178 / 0.005059 | 0.010363 / 0.003135 | 0.021856 / 0.006654 | 0.029535 / 0.009038 |
| 65566 | 13134 | 4269 | 3145 | 2026 | 1437 | 5894 | 1625 | -25.528445 | 0.036671 / 0.010641 | 0.000980 / 0.000295 | 0.018945 / 0.005744 | 0.016410 / 0.005012 |
| 65567 | 13179 | 4318 | 3237 | 2222 | 1678 | 5917 | 1599 | 19.270848 | 0.037023 / 0.010918 | 0.012867 / 0.003872 | 0.018841 / 0.005746 | 0.032369 / 0.009891 |
| 65568 | 13146 | 4205 | 3188 | 2174 | 1586 | 5838 | 1633 | -13.929859 | 0.016549 / 0.004871 | 0.008779 / 0.002676 | 0.014969 / 0.004632 | 0.017577 / 0.005441 |
| 65569 | 13131 | 4279 | 3129 | 2059 | 1451 | 5908 | 1629 | -29.130565 | 0.039668 / 0.011664 | 0.002175 / 0.000660 | 0.009676 / 0.002966 | 0.011892 / 0.003678 |
| 65570 | 13191 | 4317 | 3208 | 2097 | 1480 | 6008 | 1691 | 30.668728 | 0.034370 / 0.009954 | 0.002651 / 0.000794 | 0.015061 / 0.004607 | 0.019482 / 0.005998 |
| 65571 | 13163 | 4285 | 3309 | 2258 | 1665 | 5918 | 1633 | 2.468022 | 0.033418 / 0.009682 | 0.035515 / 0.010608 | 0.032314 / 0.009754 | 0.033809 / 0.010185 |
| 65572 | 13139 | 4184 | 3067 | 1976 | 1434 | 5911 | 1727 | -21.732685 | 0.013176 / 0.003849 | 0.019733 / 0.005953 | 0.031931 / 0.009851 | 0.017735 / 0.005538 |
| 65573 | 13148 | 4352 | 3245 | 2179 | 1561 | 5959 | 1607 | -12.933392 | 0.054196 / 0.015950 | 0.023054 / 0.006916 | 0.016222 / 0.004923 | 0.011435 / 0.003454 |
| 65574 | 13151 | 4200 | 3112 | 1991 | 1395 | 5893 | 1693 | -10.134098 | 0.014263 / 0.004171 | 0.011333 / 0.003415 | 0.031412 / 0.009589 | 0.030655 / 0.009384 |
| 65575 | 13124 | 4199 | 3100 | 2052 | 1471 | 5930 | 1731 | -37.334805 | 0.021106 / 0.006171 | 0.007525 / 0.002267 | 0.009484 / 0.002890 | 0.005049 / 0.001542 |
| 65576 | 13148 | 4164 | 3060 | 2070 | 1458 | 5791 | 1627 | -13.535511 | 0.005821 / 0.001683 | 0.023716 / 0.007119 | 0.010881 / 0.003329 | 0.014135 / 0.004339 |
| 65577 | 13144 | 4264 | 3158 | 2117 | 1526 | 5887 | 1623 | -17.736218 | 0.033136 / 0.009606 | 0.002157 / 0.000650 | 0.001835 / 0.000563 | 0.003730 / 0.001151 |
| 65578 | 13183 | 4274 | 3212 | 2182 | 1588 | 5921 | 1647 | 21.063075 | 0.025654 / 0.007388 | 0.006050 / 0.001798 | 0.008391 / 0.002547 | 0.009482 / 0.002905 |
| 65579 | 13141 | 4342 | 3249 | 2141 | 1534 | 5996 | 1654 | -21.137631 | 0.054386 / 0.015809 | 0.026022 / 0.007844 | 0.008675 / 0.002662 | 0.006573 / 0.002035 |
| 65580 | 13207 | 4297 | 3147 | 2096 | 1492 | 5852 | 1555 | 44.661662 | 0.024961 / 0.007335 | 0.016265 / 0.004905 | 0.018705 / 0.005743 | 0.020038 / 0.006140 |
| 65581 | 13133 | 4219 | 3083 | 2017 | 1440 | 5909 | 1690 | -29.539044 | 0.024445 / 0.007098 | 0.013744 / 0.004142 | 0.019878 / 0.006124 | 0.014511 / 0.004466 |
| 65582 | 13190 | 4343 | 3174 | 2133 | 1579 | 5977 | 1634 | 27.260249 | 0.041696 / 0.012157 | 0.005098 / 0.001535 | 0.005259 / 0.001612 | 0.005851 / 0.001784 |
| 65583 | 13183 | 4214 | 3207 | 2140 | 1540 | 5890 | 1676 | 20.059542 | 0.010075 / 0.002920 | 0.005043 / 0.001510 | 0.001777 / 0.000538 | 0.002076 / 0.000629 |
| 65584 | 13145 | 4190 | 3092 | 2038 | 1464 | 5841 | 1651 | -18.141164 | 0.013640 / 0.004004 | 0.014395 / 0.004332 | 0.017592 / 0.005396 | 0.011450 / 0.003508 |
| 65585 | 13170 | 4159 | 3141 | 2061 | 1456 | 5824 | 1665 | 6.658129 | 0.000824 / 0.000246 | 0.008170 / 0.002490 | 0.017924 / 0.005524 | 0.019466 / 0.005994 |
| 65586 | 13156 | 4238 | 3141 | 2081 | 1487 | 5925 | 1687 | -7.542577 | 0.023582 / 0.006834 | 0.004747 / 0.001417 | 0.009672 / 0.002933 | 0.008430 / 0.002566 |
| 65587 | 13159 | 4239 | 3165 | 2077 | 1500 | 5924 | 1685 | -4.743284 | 0.022972 / 0.006706 | 0.000695 / 0.000208 | 0.011311 / 0.003433 | 0.005841 / 0.001773 |
| 65588 | 13191 | 4228 | 3165 | 2165 | 1548 | 5926 | 1698 | 27.056009 | 0.011706 / 0.003440 | 0.007317 / 0.002207 | 0.002730 / 0.000833 | 0.001764 / 0.000542 |
| 65589 | 13154 | 4288 | 3213 | 2128 | 1477 | 5879 | 1591 | -10.144697 | 0.037187 / 0.010834 | 0.014305 / 0.004261 | 0.002801 / 0.000849 | 0.010284 / 0.003115 |
| 65590 | 13171 | 4233 | 3155 | 2119 | 1551 | 5938 | 1705 | 6.654596 | 0.018327 / 0.005364 | 0.004727 / 0.001428 | 0.003663 / 0.001114 | 0.004044 / 0.001231 |
| 65591 | 13197 | 4294 | 3205 | 2200 | 1562 | 5949 | 1655 | 32.453890 | 0.027470 / 0.008016 | 0.001342 / 0.000405 | 0.009998 / 0.003069 | 0.000339 / 0.000105 |
| 65592 | 13164 | 4281 | 3196 | 2129 | 1627 | 5917 | 1636 | -0.746817 | 0.032327 / 0.009566 | 0.007345 / 0.002241 | 0.000657 / 0.000203 | 0.024401 / 0.007563 |
| 65593 | 13169 | 4262 | 3172 | 2102 | 1465 | 5910 | 1648 | 4.052477 | 0.026188 / 0.007750 | 0.000165 / 0.000050 | 0.007176 / 0.002215 | 0.016648 / 0.005108 |
| 65594 | 13154 | 4198 | 3079 | 2000 | 1420 | 5835 | 1637 | -11.148230 | 0.013845 / 0.004045 | 0.019490 / 0.005869 | 0.028735 / 0.008818 | 0.024099 / 0.007381 |
| 65595 | 13175 | 4208 | 3177 | 2137 | 1538 | 5878 | 1670 | 9.651063 | 0.011004 / 0.003214 | 0.000011 / 0.000003 | 0.000043 / 0.000013 | 0.000023 / 0.000007 |
| 65596 | 13158 | 4216 | 3123 | 2105 | 1500 | 5906 | 1690 | -7.549643 | 0.017656 / 0.005128 | 0.009352 / 0.002804 | 0.003677 / 0.001114 | 0.005186 / 0.001575 |
| 65597 | 13163 | 4194 | 3102 | 2056 | 1458 | 5891 | 1697 | -2.750350 | 0.010521 / 0.003085 | 0.015815 / 0.004766 | 0.017141 / 0.005203 | 0.016717 / 0.005132 |
| 65598 | 13216 | 4215 | 3148 | 2066 | 1501 | 5921 | 1706 | 50.048944 | 0.002255 / 0.000662 | 0.017349 / 0.005265 | 0.027555 / 0.008423 | 0.019061 / 0.005855 |
| 65599 | 13117 | 4211 | 3166 | 2165 | 1571 | 5849 | 1638 | -49.151763 | 0.027394 / 0.007935 | 0.012125 / 0.003643 | 0.021584 / 0.006640 | 0.022766 / 0.007019 |
| 100000 | 19273 | 6247 | 4628 | 2859 | 2301 | 8668 | 2421 | -30.877394 | 0.027076 / 0.007975 | 0.000186 / 0.000056 | 0.002568 / 0.000794 | 0.003663 / 0.001133 |
| 100001 | 19306 | 6237 | 4633 | 2871 | 2289 | 8670 | 2433 | 1.929567 | 0.019676 / 0.005741 | 0.005033 / 0.001499 | 0.000945 / 0.000287 | 0.003931 / 0.001191 |
| 100002 | 19326 | 6373 | 4711 | 2868 | 2323 | 8682 | 2309 | 21.736529 | 0.040518 / 0.011744 | 0.005040 / 0.001511 | 0.004800 / 0.001468 | 0.001485 / 0.000457 |
| 100003 | 19337 | 6280 | 4589 | 2845 | 2272 | 8678 | 2398 | 32.543490 | 0.021913 / 0.006376 | 0.017814 / 0.005349 | 0.010486 / 0.003204 | 0.011922 / 0.003641 |
| 100004 | 19240 | 6304 | 4676 | 2787 | 2208 | 8731 | 2427 | -64.649549 | 0.043429 / 0.012704 | 0.013878 / 0.004195 | 0.003850 / 0.001185 | 0.006285 / 0.001936 |
| 100005 | 19341 | 6227 | 4601 | 2802 | 2274 | 8634 | 2407 | 36.157412 | 0.011868 / 0.003441 | 0.016390 / 0.004919 | 0.018307 / 0.005617 | 0.012075 / 0.003726 |
| 100006 | 19301 | 6226 | 4652 | 2859 | 2302 | 8608 | 2382 | -4.035626 | 0.018720 / 0.005476 | 0.000688 / 0.000207 | 0.001953 / 0.000594 | 0.000664 / 0.000202 |
| 100007 | 19286 | 6326 | 4735 | 2913 | 2359 | 8727 | 2401 | -19.228665 | 0.040194 / 0.011450 | 0.016526 / 0.004882 | 0.009909 / 0.002992 | 0.011685 / 0.003540 |
| 100008 | 19322 | 6368 | 4671 | 2900 | 2363 | 8726 | 2358 | 16.578296 | 0.040664 / 0.011746 | 0.000984 / 0.000295 | 0.001517 / 0.000459 | 0.006192 / 0.001886 |
| 100009 | 19326 | 6258 | 4667 | 2893 | 2325 | 8695 | 2437 | 20.385257 | 0.019929 / 0.005851 | 0.002314 / 0.000701 | 0.000331 / 0.000102 | 0.000901 / 0.000279 |
| 100010 | 19290 | 6231 | 4620 | 2791 | 2250 | 8630 | 2399 | -15.807782 | 0.021960 / 0.006336 | 0.004221 / 0.001265 | 0.011544 / 0.003515 | 0.007527 / 0.002292 |
| 100011 | 19318 | 6219 | 4632 | 2800 | 2235 | 8668 | 2449 | 11.999180 | 0.014833 / 0.004263 | 0.007003 / 0.002084 | 0.014741 / 0.004485 | 0.014753 / 0.004506 |
| 100012 | 19367 | 6330 | 4812 | 3068 | 2502 | 8774 | 2444 | 60.806141 | 0.025840 / 0.007460 | 0.015776 / 0.004693 | 0.022620 / 0.006842 | 0.022325 / 0.006770 |
| 100013 | 19333 | 6227 | 4677 | 2884 | 2358 | 8639 | 2412 | 26.613102 | 0.013494 / 0.003911 | 0.001745 / 0.000515 | 0.002948 / 0.000896 | 0.003601 / 0.001101 |
| 100014 | 19308 | 6216 | 4554 | 2730 | 2166 | 8654 | 2438 | 1.420063 | 0.015870 / 0.004648 | 0.018425 / 0.005584 | 0.024537 / 0.007570 | 0.024179 / 0.007538 |
| 100015 | 19298 | 6282 | 4627 | 2806 | 2185 | 8649 | 2367 | -8.772975 | 0.029570 / 0.008595 | 0.004297 / 0.001278 | 0.010237 / 0.003109 | 0.019731 / 0.006030 |

### Linear-sieve model ratios and the finite boundary

Each entry gives the maximum upper ratio across the 372 shells. The F-model ratios are exact rationals formed from outward endpoints of the leading expression. The finite cyclic-wide/exact-narrow column is an arithmetic upper bound on the physical debit. The sample attaining its maximum is recorded explicitly.

| θ | δ | F wide only | F wide + exact narrow | F wide + phase-free narrow | Finite cyclic wide + exact narrow | At N |
| --- | --- | --- | --- | --- | --- | --- |
| 50 | .15 | 424200151580905457/169236829747281920 | 449919927577841649/169236829747281920 | 44374918320566901/13018217672867840 | 28913/19240 | 100004 |
| 50 | .25 | 189602123460091015/115378352172302336 | 55532930343643081/28868777298886656 | 1003278274356674089/338473659494563840 | 23339/19308 | 100014 |
| 50 | .35 | 171439890624732457/180425460071530496 | 62115581225014103/45172335715549184 | 446284581304056559/169236829747281920 | 18899/19308 | 100014 |
| 45 | .15 | 423865325964818737/169236829747281920 | 453631304751970609/169236829747281920 | 576539112551282993/169236829747281920 | 29373/19240 | 100004 |
| 45 | .25 | 69449156108540503/42309207436820480 | 75528375407281929/38491703065182208 | 125354924334438999/42309207436820480 | 6040/4827 | 100014 |
| 45 | .35 | 42678391824996439/45106365017882624 | 8058169532881631/5654238545838080 | 55769839792223173/21154603718410240 | 20041/19308 | 100014 |
| 40 | .15 | 846172029157395509/338473659494563840 | 914781554730617909/338473659494563840 | 1151519602330324021/338473659494563840 | 29889/19240 | 100004 |
| 40 | .25 | 554571746108311933/338473659494563840 | 52031940511687473/26036435345735680 | 1001817891915499901/338473659494563840 | 4163/3218 | 100014 |
| 40 | .35 | 318085532360459791/338473659494563840 | 251168475964133197/169834964072792064 | 891731534896776719/338473659494563840 | 21211/19308 | 100014 |
| 38 | .15 | 207611605939107573/84618414873640960 | 225419296262567669/84618414873640960 | 283948499232339701/84618414873640960 | 15019/9620 | 100004 |
| 38 | .25 | 46425187237125173/28844588043075584 | 228817758807678435/115413536544391168 | 991511505195989873/338473659494563840 | 25207/19308 | 100014 |
| 38 | .35 | 41653542425325133/45106365017882624 | 342561751942649797/231354838670114816 | 885820102625157871/338473659494563840 | 5389/4827 | 100014 |

### Conditional prime cancellation at each physical matching level

For the prime endpoints available immediately before this matching level in its selected schedule, each entry gives the exact share consumed in PA/PA pairs and the share consumed in mixed pairs. Denominator = newly paired prime endpoints plus primes still unpaired at this cutoff. An empty entering pool is denoted by a dash. Cumulative fractions and physical block imbalances appear above.

| m | A | Mode | W=1 | W=2 | W=4 | W=8 | W=16 | W=32 | W=64 | W=128 | W=256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 64 | 900 | baseline | 38028/140281 · 28409/140281 | 12795/36922 · 20661/36922 | 9/85 · 189/935 | 46/513 · 181/1026 | 179/1807 · 597/3614 | 192/2555 · 381/2555 | 109/991 · 289/1982 | 242/1475 · 328/1475 | 142/905 · 178/905 |
| 64 | 900 | nearest | 38028/140281 · 9176/140281 | 33094/93077 · 50599/93077 | 1078/9173 · 1633/9173 | 323/3088 · 527/3088 | 16/137 · 607/4110 | 298/2873 · 368/2873 | 252/2207 · 315/2207 | 137/820 · 371/1640 | 148/995 · 194/995 |
| 64 | 3600 | baseline | 38518/140281 · 28329/140281 | 5027/12239 · 19918/36717 | 200/1849 · 803/3698 | 106/1231 · 191/1231 | 5/89 · 157/1780 | 72/709 · 245/1418 | 142/1029 · 187/1029 | 57/350 · 127/700 | 2/459 · 14/459 |
| 64 | 3600 | nearest | 38518/140281 · 6367/140281 | 9623/23849 · 51595/95396 | 240/1691 · 1043/5073 | 394/3257 · 474/3257 | 140/2187 · 184/2187 | 109/825 · 53/330 | 166/1167 · 202/1167 | 180/799 · 122/799 | 22/497 · 16/497 |
| 64 | 5040 | baseline | 44780/140281 · 23477/140281 | 5011/12004 · 1618/3001 | 152/1619 · 699/3238 | 34/307 · 347/2149 | 18/287 · 22/205 | 14/1109 · 16/1109 | 110/1079 · 138/1079 | 160/831 · 236/831 | 98/435 · 10/29 |
| 64 | 5040 | nearest | 44780/140281 · 6432/140281 | 36202/89069 · 48059/89069 | 666/4585 · 179/917 | 364/2713 · 427/2713 | 188/1721 · 189/1721 | 8/255 · 49/1275 | 46/593 · 171/1186 | 2/13 · 17/71 | 71/280 · 9/28 |
| 80 | 900 | baseline | 69310/266497 · 8163/38071 | 7751/23341 · 13398/23341 | 1408/14175 · 338/1575 | 133/1611 · 803/4833 | 299/3597 · 488/3597 | 186/2735 · 133/1094 | 414/4433 · 684/4433 | 494/3335 · 684/3335 | 302/2157 · 133/719 |
| 80 | 900 | nearest | 69310/266497 · 19862/266497 | 60734/177325 · 98809/177325 | 1936/17401 · 3302/17401 | 543/5767 · 1831/11534 | 371/4063 · 509/4063 | 45/509 · 347/3054 | 235/2437 · 373/2437 | 263/1829 · 753/3658 | 326/2379 · 11/61 |
| 80 | 3600 | baseline | 69770/266497 · 5174/24227 | 54918/139813 · 78235/139813 | 119/1196 · 499/2392 | 28/381 · 673/4953 | 131/1950 · 19/150 | 330/2923 · 498/2923 | 56/419 · 407/2095 | 113/704 · 83/352 | 0 · 0 |
| 80 | 3600 | nearest | 69770/266497 · 14241/266497 | 35501/91243 · 101257/182486 | 303/2453 · 917/4906 | 316/3269 · 821/6538 | 196/2435 · 279/2435 | 79/594 · 13/81 | 170/1259 · 479/2518 | 324/1699 · 375/1699 | 0 · 0 |
| 80 | 5040 | baseline | 80974/266497 · 48138/266497 | 55148/137385 · 76423/137385 | 299/3125 · 1331/6250 | 3/29 · 161/1044 | 232/2997 · 422/2997 | 58/2255 · 2/55 | 332/2115 · 89/423 | 101/669 · 128/669 | 57/220 · 4/11 |
| 80 | 5040 | nearest | 80974/266497 · 14599/266497 | 33559/85462 · 94803/170924 | 514/4361 · 757/4361 | 335/2794 · 845/5588 | 302/3685 · 454/3685 | 100/2697 · 121/2697 | 89/619 · 525/2476 | 248/1595 · 303/1595 | 26/87 · 187/522 |

### All character horizon curves

Each row gives the order-one upper ratio at W=1,2,4,8,16,32,64,128,256. The full conductor-three chart includes the even lift. Its odd-only projection is included for direct comparison. The exact per-cell budget endpoints, common tail, and separate finite costs are stored in A_odd and A_primitive3.

| m | χ | Component | A | Mode | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | −3 | full | 900 | baseline | 1.178259 | 0.230629 | 0.184083 | 0.164964 | 0.161067 | 0.159539 | 0.158842 | 0.158563 | 0.158563 |
| 24 | −3 | full | 900 | nearest | 0.894430 | 0.199239 | 0.163134 | 0.140802 | 0.137608 | 0.134829 | 0.134288 | 0.134004 | 0.134004 |
| 24 | −3 | full | 3600 | baseline | 1.360865 | 0.400574 | 0.391043 | 0.388399 | 0.371756 | 0.375912 | 0.375912 | 0.375912 | 0.375912 |
| 24 | −3 | full | 3600 | nearest | 0.919396 | 0.282908 | 0.278589 | 0.276288 | 0.273647 | 0.274445 | 0.274445 | 0.274445 | 0.274445 |
| 24 | −3 | full | 5040 | baseline | 1.437835 | 0.542030 | 0.488109 | 0.488161 | 0.483181 | 0.483713 | 0.483713 | 0.483713 | 0.483713 |
| 24 | −3 | full | 5040 | nearest | 0.891497 | 0.349271 | 0.324254 | 0.324374 | 0.325607 | 0.331862 | 0.331862 | 0.331862 | 0.331862 |
| 24 | −4 | full | 900 | baseline | 1.060922 | 0.191302 | 0.161665 | 0.151808 | 0.151059 | 0.146357 | 0.146191 | 0.146106 | 0.146106 |
| 24 | −4 | full | 900 | nearest | 0.645524 | 0.159439 | 0.131155 | 0.121371 | 0.121798 | 0.117998 | 0.117815 | 0.117728 | 0.117728 |
| 24 | −4 | full | 3600 | baseline | 1.212734 | 0.357039 | 0.355439 | 0.349586 | 0.344067 | 0.346627 | 0.346627 | 0.346627 | 0.346627 |
| 24 | −4 | full | 3600 | nearest | 0.644638 | 0.218401 | 0.218642 | 0.214789 | 0.215897 | 0.213938 | 0.213938 | 0.213938 | 0.213938 |
| 24 | −4 | full | 5040 | baseline | 1.289365 | 0.489621 | 0.444200 | 0.443736 | 0.438358 | 0.438875 | 0.438875 | 0.438875 | 0.438875 |
| 24 | −4 | full | 5040 | nearest | 0.622711 | 0.256293 | 0.246877 | 0.246546 | 0.246187 | 0.247340 | 0.247340 | 0.247340 | 0.247340 |
| 24 | +12 | full | 450 | baseline | 0.781990 | 0.144565 | 0.112533 | 0.108147 | 0.104641 | 0.102847 | 0.102225 | 0.098885 | 0.098029 |
| 24 | +12 | full | 450 | nearest | 0.622398 | 0.137723 | 0.105911 | 0.100727 | 0.096543 | 0.094567 | 0.093924 | 0.090685 | 0.089796 |
| 24 | +12 | full | 2310 | baseline | 0.830228 | 0.208361 | 0.203044 | 0.193220 | 0.193407 | 0.196056 | 0.194887 | 0.194887 | 0.194887 |
| 24 | +12 | full | 2310 | nearest | 0.553137 | 0.155482 | 0.153336 | 0.145292 | 0.145475 | 0.148739 | 0.147579 | 0.147579 | 0.147579 |
| 24 | +12 | full | 3150 | baseline | 0.922933 | 0.457990 | 0.444851 | 0.447689 | 0.429025 | 0.427266 | 0.426437 | 0.426437 | 0.426437 |
| 24 | +12 | full | 3150 | nearest | 0.599488 | 0.289042 | 0.279582 | 0.281843 | 0.276156 | 0.279256 | 0.278713 | 0.278713 | 0.278713 |
| 32 | −3 | full | 900 | baseline | 1.530071 | 0.243410 | 0.188996 | 0.163724 | 0.156849 | 0.143611 | 0.141953 | 0.133255 | 0.133225 |
| 32 | −3 | full | 900 | nearest | 1.184964 | 0.205775 | 0.161624 | 0.137455 | 0.130495 | 0.124489 | 0.122960 | 0.114122 | 0.114107 |
| 32 | −3 | full | 3600 | baseline | 1.658346 | 0.532711 | 0.517110 | 0.473295 | 0.473733 | 0.460781 | 0.460456 | 0.460275 | 0.460275 |
| 32 | −3 | full | 3600 | nearest | 1.167395 | 0.355041 | 0.345364 | 0.313386 | 0.312363 | 0.306355 | 0.306081 | 0.305965 | 0.305965 |
| 32 | −3 | full | 5040 | baseline | 1.709527 | 0.388200 | 0.383022 | 0.382729 | 0.382434 | 0.379925 | 0.379909 | 0.379909 | 0.379909 |
| 32 | −3 | full | 5040 | nearest | 1.082467 | 0.266658 | 0.249723 | 0.249699 | 0.249628 | 0.252574 | 0.252558 | 0.252558 | 0.252558 |
| 32 | −4 | full | 900 | baseline | 1.353034 | 0.180846 | 0.147994 | 0.134713 | 0.133576 | 0.119063 | 0.117866 | 0.116301 | 0.116301 |
| 32 | −4 | full | 900 | nearest | 0.843561 | 0.140595 | 0.117610 | 0.104603 | 0.102986 | 0.092558 | 0.091123 | 0.089422 | 0.089422 |
| 32 | −4 | full | 3600 | baseline | 1.469628 | 0.474167 | 0.465798 | 0.413226 | 0.413642 | 0.410340 | 0.409957 | 0.409858 | 0.409858 |
| 32 | −4 | full | 3600 | nearest | 0.807651 | 0.243669 | 0.239644 | 0.202855 | 0.202519 | 0.207003 | 0.206898 | 0.206818 | 0.206818 |
| 32 | −4 | full | 5040 | baseline | 1.517408 | 0.359317 | 0.349855 | 0.346079 | 0.344675 | 0.342980 | 0.342980 | 0.342980 | 0.342980 |
| 32 | −4 | full | 5040 | nearest | 0.749838 | 0.201816 | 0.188082 | 0.186756 | 0.185504 | 0.182418 | 0.182418 | 0.182418 | 0.182418 |
| 32 | +12 | full | 450 | baseline | 1.005035 | 0.187663 | 0.133094 | 0.117143 | 0.110075 | 0.112211 | 0.089183 | 0.089144 | 0.081353 |
| 32 | +12 | full | 450 | nearest | 0.804952 | 0.172388 | 0.122288 | 0.105392 | 0.099379 | 0.100634 | 0.082139 | 0.082100 | 0.073972 |
| 32 | +12 | full | 2310 | baseline | 1.068116 | 0.189025 | 0.183675 | 0.164022 | 0.168347 | 0.167892 | 0.158883 | 0.158883 | 0.158883 |
| 32 | +12 | full | 2310 | nearest | 0.701288 | 0.145079 | 0.143273 | 0.125953 | 0.128697 | 0.128291 | 0.119697 | 0.119697 | 0.119697 |
| 32 | +12 | full | 3150 | baseline | 1.085521 | 0.385802 | 0.333046 | 0.331046 | 0.324022 | 0.313017 | 0.312544 | 0.312418 | 0.312418 |
| 32 | +12 | full | 3150 | nearest | 0.733607 | 0.259258 | 0.221838 | 0.220308 | 0.213804 | 0.213839 | 0.213202 | 0.213101 | 0.213101 |
| 48 | −3 | full | 900 | baseline | 2.189253 | 0.305107 | 0.192645 | 0.136715 | 0.128219 | 0.109481 | 0.099398 | 0.095601 | 0.090266 |
| 48 | −3 | full | 900 | nearest | 1.719655 | 0.265037 | 0.173891 | 0.123998 | 0.116190 | 0.101462 | 0.091425 | 0.087629 | 0.082541 |
| 48 | −3 | full | 3600 | baseline | 2.267848 | 0.277517 | 0.254598 | 0.222139 | 0.212827 | 0.209976 | 0.205769 | 0.205638 | 0.205638 |
| 48 | −3 | full | 3600 | nearest | 1.619539 | 0.213364 | 0.195030 | 0.164184 | 0.155425 | 0.152488 | 0.147901 | 0.147771 | 0.147771 |
| 48 | −3 | full | 5040 | baseline | 2.389164 | 0.435803 | 0.424618 | 0.379393 | 0.360273 | 0.359683 | 0.357233 | 0.357219 | 0.357211 |
| 48 | −3 | full | 5040 | nearest | 1.551931 | 0.305851 | 0.295542 | 0.260377 | 0.246580 | 0.246176 | 0.243775 | 0.243762 | 0.243755 |
| 48 | −4 | full | 900 | baseline | 1.938448 | 0.235371 | 0.158415 | 0.133941 | 0.124350 | 0.093898 | 0.092726 | 0.092595 | 0.084842 |
| 48 | −4 | full | 900 | nearest | 1.184714 | 0.184934 | 0.128696 | 0.110415 | 0.101019 | 0.077376 | 0.076202 | 0.076072 | 0.068149 |
| 48 | −4 | full | 3600 | baseline | 2.001555 | 0.237176 | 0.224794 | 0.190352 | 0.190866 | 0.192639 | 0.185843 | 0.185708 | 0.185708 |
| 48 | −4 | full | 3600 | nearest | 1.115834 | 0.156650 | 0.136417 | 0.116003 | 0.115537 | 0.117544 | 0.110993 | 0.110858 | 0.110858 |
| 48 | −4 | full | 5040 | baseline | 2.132618 | 0.406496 | 0.399062 | 0.336253 | 0.319017 | 0.319495 | 0.318299 | 0.318197 | 0.318131 |
| 48 | −4 | full | 5040 | nearest | 1.067243 | 0.226314 | 0.222058 | 0.170174 | 0.170613 | 0.170841 | 0.170009 | 0.169936 | 0.169869 |
| 48 | +12 | full | 450 | baseline | 1.471547 | 0.185161 | 0.120875 | 0.100667 | 0.083823 | 0.065390 | 0.061605 | 0.060676 | 0.058492 |
| 48 | +12 | full | 450 | nearest | 1.178747 | 0.171469 | 0.117993 | 0.096850 | 0.080294 | 0.061672 | 0.057842 | 0.056912 | 0.054727 |
| 48 | +12 | full | 2310 | baseline | 1.535498 | 0.203266 | 0.151719 | 0.130641 | 0.130270 | 0.125241 | 0.124614 | 0.124048 | 0.123966 |
| 48 | +12 | full | 2310 | nearest | 0.993638 | 0.147804 | 0.113112 | 0.094543 | 0.094995 | 0.095566 | 0.094919 | 0.094400 | 0.094317 |
| 48 | +12 | full | 3150 | baseline | 1.470890 | 0.177621 | 0.137818 | 0.133063 | 0.130392 | 0.131920 | 0.131919 | 0.130700 | 0.130594 |
| 48 | +12 | full | 3150 | nearest | 1.012779 | 0.135594 | 0.097097 | 0.094243 | 0.093569 | 0.095637 | 0.093611 | 0.092243 | 0.092141 |
| 64 | −3 | full | 900 | baseline | 2.911331 | 0.313028 | 0.231689 | 0.151162 | 0.130324 | 0.127156 | 0.089271 | 0.076985 | 0.075407 |
| 64 | −3 | full | 900 | nearest | 2.276509 | 0.305154 | 0.222236 | 0.143217 | 0.121463 | 0.118425 | 0.080889 | 0.068594 | 0.066993 |
| 64 | −3 | full | 3600 | baseline | 2.993765 | 0.298261 | 0.263242 | 0.259545 | 0.224034 | 0.196773 | 0.195146 | 0.194109 | 0.194051 |
| 64 | −3 | full | 3600 | nearest | 2.170102 | 0.250589 | 0.222354 | 0.216545 | 0.180853 | 0.157770 | 0.156173 | 0.155144 | 0.155079 |
| 64 | −3 | full | 5040 | baseline | 3.099376 | 0.537222 | 0.470803 | 0.386857 | 0.353386 | 0.348790 | 0.348263 | 0.348107 | 0.348083 |
| 64 | −3 | full | 5040 | nearest | 2.042960 | 0.367167 | 0.314566 | 0.246232 | 0.231194 | 0.234380 | 0.233825 | 0.233664 | 0.233640 |
| 64 | −4 | full | 900 | baseline | 2.583637 | 0.213963 | 0.158243 | 0.110967 | 0.082775 | 0.073976 | 0.065150 | 0.064109 | 0.062240 |
| 64 | −4 | full | 900 | nearest | 1.603998 | 0.194499 | 0.145262 | 0.102578 | 0.074174 | 0.065290 | 0.056454 | 0.051972 | 0.050098 |
| 64 | −4 | full | 3600 | baseline | 2.647884 | 0.240170 | 0.204657 | 0.191158 | 0.184592 | 0.165010 | 0.162453 | 0.156102 | 0.156074 |
| 64 | −4 | full | 3600 | nearest | 1.491421 | 0.174300 | 0.136696 | 0.126452 | 0.120251 | 0.111877 | 0.109246 | 0.102874 | 0.102825 |
| 64 | −4 | full | 5040 | baseline | 2.757861 | 0.452166 | 0.389407 | 0.359434 | 0.335031 | 0.331838 | 0.331677 | 0.330284 | 0.329741 |
| 64 | −4 | full | 5040 | nearest | 1.390526 | 0.265205 | 0.196834 | 0.181046 | 0.164546 | 0.172925 | 0.172758 | 0.171902 | 0.171348 |
| 64 | +12 | full | 450 | baseline | 1.949809 | 0.240942 | 0.155638 | 0.118406 | 0.089423 | 0.072610 | 0.062224 | 0.055176 | 0.038845 |
| 64 | +12 | full | 450 | nearest | 1.564793 | 0.227097 | 0.148627 | 0.113925 | 0.086674 | 0.069868 | 0.059415 | 0.052356 | 0.036020 |
| 64 | +12 | full | 2310 | baseline | 2.000691 | 0.164021 | 0.116331 | 0.091298 | 0.089154 | 0.086965 | 0.085527 | 0.085119 | 0.084179 |
| 64 | +12 | full | 2310 | nearest | 1.311943 | 0.126899 | 0.090028 | 0.070711 | 0.069456 | 0.066222 | 0.064717 | 0.064296 | 0.063346 |
| 64 | +12 | full | 3150 | baseline | 1.947941 | 0.244121 | 0.189785 | 0.182757 | 0.165896 | 0.164960 | 0.164948 | 0.151597 | 0.150641 |
| 64 | +12 | full | 3150 | nearest | 1.356259 | 0.176880 | 0.129578 | 0.123094 | 0.120730 | 0.120227 | 0.120215 | 0.107483 | 0.106513 |
| 80 | −3 | full | 900 | baseline | 3.637405 | 0.373297 | 0.272925 | 0.180352 | 0.141164 | 0.110709 | 0.087256 | 0.063987 | 0.062466 |
| 80 | −3 | full | 900 | nearest | 2.853895 | 0.345799 | 0.256281 | 0.166887 | 0.133896 | 0.102914 | 0.078957 | 0.055573 | 0.053977 |
| 80 | −3 | full | 3600 | baseline | 3.649739 | 0.359259 | 0.272967 | 0.233430 | 0.210958 | 0.175637 | 0.168132 | 0.167272 | 0.167067 |
| 80 | −3 | full | 3600 | nearest | 2.678244 | 0.292601 | 0.216760 | 0.188615 | 0.166882 | 0.139849 | 0.132365 | 0.131499 | 0.131284 |
| 80 | −3 | full | 5040 | baseline | 3.774303 | 0.288012 | 0.226172 | 0.218731 | 0.202324 | 0.189260 | 0.186747 | 0.186261 | 0.186213 |
| 80 | −3 | full | 5040 | nearest | 2.504922 | 0.218133 | 0.167919 | 0.162171 | 0.146508 | 0.133815 | 0.131166 | 0.130665 | 0.130618 |
| 80 | −4 | full | 900 | baseline | 3.236836 | 0.310103 | 0.214076 | 0.142043 | 0.106466 | 0.076940 | 0.071445 | 0.065771 | 0.056845 |
| 80 | −4 | full | 900 | nearest | 2.001846 | 0.266276 | 0.183205 | 0.121677 | 0.092248 | 0.065129 | 0.059613 | 0.054622 | 0.045676 |
| 80 | −4 | full | 3600 | baseline | 3.245102 | 0.292472 | 0.233007 | 0.193385 | 0.188503 | 0.163476 | 0.151269 | 0.149900 | 0.149900 |
| 80 | −4 | full | 3600 | nearest | 1.842104 | 0.204437 | 0.160580 | 0.132341 | 0.127143 | 0.110122 | 0.097563 | 0.096197 | 0.096197 |
| 80 | −4 | full | 5040 | baseline | 3.360176 | 0.242198 | 0.215062 | 0.190272 | 0.174449 | 0.171352 | 0.170561 | 0.167887 | 0.165409 |
| 80 | −4 | full | 5040 | nearest | 1.709648 | 0.169557 | 0.145143 | 0.121306 | 0.105688 | 0.101876 | 0.101058 | 0.098522 | 0.095996 |
| 80 | +12 | full | 450 | baseline | 2.411492 | 0.286080 | 0.176545 | 0.130506 | 0.108358 | 0.066328 | 0.057994 | 0.054419 | 0.041655 |
| 80 | +12 | full | 450 | nearest | 1.944615 | 0.260749 | 0.169176 | 0.126035 | 0.106114 | 0.064146 | 0.055754 | 0.052175 | 0.039221 |
| 80 | +12 | full | 2310 | baseline | 2.520167 | 0.220129 | 0.161994 | 0.120525 | 0.100947 | 0.098251 | 0.092655 | 0.090699 | 0.087921 |
| 80 | +12 | full | 2310 | nearest | 1.644076 | 0.174595 | 0.129842 | 0.089614 | 0.075053 | 0.072352 | 0.066886 | 0.064869 | 0.062668 |
| 80 | +12 | full | 3150 | baseline | 2.448535 | 0.249825 | 0.205232 | 0.175770 | 0.150133 | 0.143080 | 0.127925 | 0.127755 | 0.123899 |
| 80 | +12 | full | 3150 | nearest | 1.684153 | 0.185546 | 0.153509 | 0.127634 | 0.115711 | 0.108720 | 0.093447 | 0.093278 | 0.089812 |
| 96 | −3 | full | 900 | baseline | 4.363850 | 0.413718 | 0.287137 | 0.214304 | 0.151957 | 0.131295 | 0.121115 | 0.064113 | 0.060912 |
| 96 | −3 | full | 900 | nearest | 3.427566 | 0.376906 | 0.272956 | 0.207046 | 0.146063 | 0.125436 | 0.115269 | 0.058139 | 0.054928 |
| 96 | −3 | full | 3600 | baseline | 4.377694 | 0.392972 | 0.284217 | 0.238626 | 0.229592 | 0.173217 | 0.170014 | 0.166918 | 0.165480 |
| 96 | −3 | full | 3600 | nearest | 3.198598 | 0.325174 | 0.233525 | 0.193718 | 0.184413 | 0.133661 | 0.130419 | 0.127302 | 0.125874 |
| 96 | −3 | full | 5040 | baseline | 4.513312 | 0.437568 | 0.375305 | 0.317966 | 0.309876 | 0.250093 | 0.239143 | 0.238379 | 0.237926 |
| 96 | −3 | full | 5040 | nearest | 2.971771 | 0.316367 | 0.268061 | 0.218384 | 0.210016 | 0.163433 | 0.152299 | 0.151521 | 0.151081 |
| 96 | −4 | full | 900 | baseline | 3.859999 | 0.317356 | 0.216644 | 0.151796 | 0.128026 | 0.084471 | 0.078861 | 0.056452 | 0.056046 |
| 96 | −4 | full | 900 | nearest | 2.402559 | 0.287115 | 0.200101 | 0.142021 | 0.119975 | 0.076658 | 0.071111 | 0.048578 | 0.048169 |
| 96 | −4 | full | 3600 | baseline | 3.876247 | 0.310207 | 0.246245 | 0.196073 | 0.191594 | 0.133795 | 0.133421 | 0.128510 | 0.125654 |
| 96 | −4 | full | 3600 | nearest | 2.201574 | 0.229565 | 0.174126 | 0.135807 | 0.129960 | 0.088977 | 0.088585 | 0.083685 | 0.080828 |
| 96 | −4 | full | 5040 | baseline | 4.004363 | 0.355897 | 0.319192 | 0.267478 | 0.266309 | 0.233191 | 0.212491 | 0.211271 | 0.200599 |
| 96 | −4 | full | 5040 | nearest | 2.041429 | 0.226349 | 0.190462 | 0.151156 | 0.150375 | 0.127539 | 0.117713 | 0.116521 | 0.105616 |
| 96 | +12 | full | 450 | baseline | 2.891620 | 0.328495 | 0.204575 | 0.150627 | 0.109270 | 0.089568 | 0.062449 | 0.053427 | 0.048709 |
| 96 | +12 | full | 450 | nearest | 2.331731 | 0.309022 | 0.197493 | 0.145128 | 0.105164 | 0.087601 | 0.060457 | 0.051442 | 0.046728 |
| 96 | +12 | full | 2310 | baseline | 3.008443 | 0.228616 | 0.172694 | 0.141184 | 0.099679 | 0.090362 | 0.089010 | 0.085450 | 0.083217 |
| 96 | +12 | full | 2310 | nearest | 1.968867 | 0.178753 | 0.141154 | 0.111621 | 0.078813 | 0.067336 | 0.065987 | 0.065944 | 0.063721 |
| 96 | +12 | full | 3150 | baseline | 2.916219 | 0.176211 | 0.140967 | 0.125451 | 0.100628 | 0.094537 | 0.094302 | 0.093691 | 0.093499 |
| 96 | +12 | full | 3150 | nearest | 2.005104 | 0.147036 | 0.114751 | 0.102819 | 0.081338 | 0.075324 | 0.075088 | 0.074478 | 0.074285 |
| 24 | −3 | odd | 900 | baseline | 0.810062 | 0.167575 | 0.133038 | 0.116605 | 0.112671 | 0.114191 | 0.113941 | 0.113941 | 0.113941 |
| 24 | −3 | odd | 900 | nearest | 0.610401 | 0.144316 | 0.115624 | 0.099854 | 0.096558 | 0.096677 | 0.096442 | 0.096442 | 0.096442 |
| 24 | −3 | odd | 3600 | baseline | 0.925990 | 0.284398 | 0.276386 | 0.276219 | 0.261364 | 0.264243 | 0.264243 | 0.264243 | 0.264243 |
| 24 | −3 | odd | 3600 | nearest | 0.618209 | 0.201123 | 0.197098 | 0.197692 | 0.194831 | 0.194972 | 0.194972 | 0.194972 | 0.194972 |
| 24 | −3 | odd | 5040 | baseline | 0.983234 | 0.377454 | 0.347636 | 0.348121 | 0.344416 | 0.345037 | 0.345037 | 0.345037 | 0.345037 |
| 24 | −3 | odd | 5040 | nearest | 0.598657 | 0.241441 | 0.232783 | 0.233253 | 0.234810 | 0.238510 | 0.238510 | 0.238510 | 0.238510 |
| 32 | −3 | odd | 900 | baseline | 1.032695 | 0.155405 | 0.119984 | 0.111975 | 0.105674 | 0.098063 | 0.096679 | 0.091710 | 0.091679 |
| 32 | −3 | odd | 900 | nearest | 0.790889 | 0.131314 | 0.100995 | 0.094181 | 0.087935 | 0.084461 | 0.083199 | 0.078205 | 0.078190 |
| 32 | −3 | odd | 3600 | baseline | 1.114430 | 0.360133 | 0.350602 | 0.332287 | 0.332602 | 0.324513 | 0.324422 | 0.324268 | 0.324268 |
| 32 | −3 | odd | 3600 | nearest | 0.778504 | 0.238176 | 0.230112 | 0.223557 | 0.222421 | 0.216408 | 0.216317 | 0.216215 | 0.216215 |
| 32 | −3 | odd | 5040 | baseline | 1.140367 | 0.262862 | 0.260089 | 0.263332 | 0.263073 | 0.260423 | 0.260423 | 0.260423 | 0.260423 |
| 32 | −3 | odd | 5040 | nearest | 0.715359 | 0.178638 | 0.170427 | 0.172325 | 0.172085 | 0.172783 | 0.172783 | 0.172783 | 0.172783 |
| 48 | −3 | odd | 900 | baseline | 1.458665 | 0.210453 | 0.132024 | 0.095042 | 0.092324 | 0.073030 | 0.066079 | 0.063774 | 0.063695 |
| 48 | −3 | odd | 900 | nearest | 1.134506 | 0.174875 | 0.117903 | 0.085620 | 0.084063 | 0.067965 | 0.060938 | 0.058656 | 0.058577 |
| 48 | −3 | odd | 3600 | baseline | 1.510062 | 0.189539 | 0.175984 | 0.148668 | 0.142268 | 0.140165 | 0.140087 | 0.140057 | 0.140057 |
| 48 | −3 | odd | 3600 | nearest | 1.072075 | 0.145259 | 0.136887 | 0.108825 | 0.102704 | 0.100607 | 0.100535 | 0.100506 | 0.100506 |
| 48 | −3 | odd | 5040 | baseline | 1.602661 | 0.297683 | 0.293466 | 0.260718 | 0.250789 | 0.250452 | 0.250290 | 0.250282 | 0.250274 |
| 48 | −3 | odd | 5040 | nearest | 1.039301 | 0.209733 | 0.206774 | 0.178278 | 0.171259 | 0.171045 | 0.170877 | 0.170869 | 0.170862 |
| 64 | −3 | odd | 900 | baseline | 1.944651 | 0.194864 | 0.145478 | 0.096097 | 0.085570 | 0.082180 | 0.057292 | 0.048254 | 0.047656 |
| 64 | −3 | odd | 900 | nearest | 1.495909 | 0.187586 | 0.138904 | 0.090300 | 0.079127 | 0.075667 | 0.050908 | 0.041897 | 0.041300 |
| 64 | −3 | odd | 3600 | baseline | 1.991835 | 0.190101 | 0.170700 | 0.167172 | 0.143617 | 0.123843 | 0.123248 | 0.122975 | 0.122932 |
| 64 | −3 | odd | 3600 | nearest | 1.430017 | 0.157605 | 0.142120 | 0.138107 | 0.114044 | 0.099162 | 0.098615 | 0.098351 | 0.098301 |
| 64 | −3 | odd | 5040 | baseline | 2.073800 | 0.351897 | 0.317087 | 0.261598 | 0.237440 | 0.235490 | 0.235167 | 0.235088 | 0.235068 |
| 64 | −3 | odd | 5040 | nearest | 1.350254 | 0.241226 | 0.212916 | 0.166221 | 0.158000 | 0.159851 | 0.159498 | 0.159417 | 0.159396 |
| 80 | −3 | odd | 900 | baseline | 2.425813 | 0.218784 | 0.164739 | 0.102915 | 0.090470 | 0.063591 | 0.048377 | 0.040608 | 0.040471 |
| 80 | −3 | odd | 900 | nearest | 1.880119 | 0.199384 | 0.153269 | 0.093964 | 0.085327 | 0.057630 | 0.042151 | 0.034434 | 0.034297 |
| 80 | −3 | odd | 3600 | baseline | 2.433868 | 0.223693 | 0.182144 | 0.149429 | 0.134059 | 0.114322 | 0.111499 | 0.110803 | 0.110640 |
| 80 | −3 | odd | 3600 | nearest | 1.768375 | 0.175749 | 0.142604 | 0.117500 | 0.103380 | 0.092659 | 0.089447 | 0.088753 | 0.088581 |
| 80 | −3 | odd | 5040 | baseline | 2.515157 | 0.180557 | 0.137109 | 0.132793 | 0.134263 | 0.127040 | 0.125498 | 0.125120 | 0.125096 |
| 80 | −3 | odd | 5040 | nearest | 1.648777 | 0.131557 | 0.095507 | 0.093538 | 0.095465 | 0.088802 | 0.087121 | 0.086731 | 0.086707 |
| 96 | −3 | odd | 900 | baseline | 2.908500 | 0.243851 | 0.170238 | 0.126361 | 0.093449 | 0.075641 | 0.071478 | 0.040255 | 0.039760 |
| 96 | −3 | odd | 900 | nearest | 2.252017 | 0.221178 | 0.160131 | 0.121056 | 0.089170 | 0.071159 | 0.067005 | 0.036013 | 0.035518 |
| 96 | −3 | odd | 3600 | baseline | 2.911065 | 0.253778 | 0.194010 | 0.159356 | 0.155342 | 0.118230 | 0.117729 | 0.115232 | 0.114070 |
| 96 | −3 | odd | 3600 | nearest | 2.111538 | 0.203254 | 0.158223 | 0.126693 | 0.122264 | 0.090773 | 0.090276 | 0.087785 | 0.086633 |
| 96 | −3 | odd | 5040 | baseline | 2.998697 | 0.271068 | 0.242470 | 0.215171 | 0.207835 | 0.172821 | 0.166312 | 0.165937 | 0.165570 |
| 96 | −3 | odd | 5040 | nearest | 1.958554 | 0.186150 | 0.167066 | 0.144848 | 0.137252 | 0.110402 | 0.103355 | 0.102973 | 0.102600 |

### All full-character pair and singleton budgets

For each physical character chart the following columns give pair-type costs and singleton cost in target units, followed by the two scaling constants calculated from cumulative costs at L. Exact cost fractions and fourth-power bounds are in the receipt. The four pair types for conductor three use physical ownership; its companion lift coordinates are also available.

| m | χ | A | Mode | W | Same E(q) | PA/PA | E(q)/PA | Distinct E(q) | Singles | Pair constant | Singleton constant |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | −3 | 900 | baseline | 1 | 0.012143 | 0.004363 | 0.002480 | 0.006840 | 1.108390 | 0.093532 | 0.306048 |
| 24 | −3 | 900 | baseline | 2 | 0.042749 | 0.009839 | 0.012399 | 0.011972 | 0.109627 | 0.197083 | 0.042808 |
| 24 | −3 | 900 | baseline | 4 | 0.047576 | 0.010987 | 0.012714 | 0.010893 | 0.057870 | 0.148795 | 0.031958 |
| 24 | −3 | 900 | baseline | 8 | 0.053260 | 0.011754 | 0.013799 | 0.010343 | 0.031765 | 0.114159 | 0.024808 |
| 24 | −3 | 900 | baseline | 16 | 0.054658 | 0.012065 | 0.013870 | 0.010483 | 0.025948 | 0.082461 | 0.028659 |
| 24 | −3 | 900 | baseline | 32 | 0.060771 | 0.011936 | 0.014383 | 0.010160 | 0.018248 | 0.062261 | 0.028502 |
| 24 | −3 | 900 | baseline | 64 | 0.060924 | 0.012065 | 0.014567 | 0.010251 | 0.016992 | 0.044277 | 0.037536 |
| 24 | −3 | 900 | baseline | 128 | 0.071845 | 0.012065 | 0.014567 | 0.010251 | 0.005793 | 0.034804 | 0.018097 |
| 24 | −3 | 900 | baseline | 256 | 0.071845 | 0.012065 | 0.014567 | 0.010251 | 0.005793 | 0.024610 | 0.025593 |
| 24 | −3 | 900 | nearest | 1 | 0.009975 | 0.004363 | 0.000688 | 0.001764 | 0.833598 | 0.060806 | 0.230173 |
| 24 | −3 | 900 | nearest | 2 | 0.023502 | 0.010335 | 0.012555 | 0.006777 | 0.102027 | 0.136160 | 0.039841 |
| 24 | −3 | 900 | nearest | 4 | 0.026971 | 0.011096 | 0.013055 | 0.006644 | 0.061325 | 0.104604 | 0.033866 |
| 24 | −3 | 900 | nearest | 8 | 0.032968 | 0.012008 | 0.014038 | 0.006233 | 0.031513 | 0.083544 | 0.024611 |
| 24 | −3 | 900 | nearest | 16 | 0.034941 | 0.012485 | 0.014008 | 0.006554 | 0.025576 | 0.061557 | 0.028248 |
| 24 | −3 | 900 | nearest | 32 | 0.040102 | 0.012635 | 0.013866 | 0.006521 | 0.017663 | 0.046815 | 0.027589 |
| 24 | −3 | 900 | nearest | 64 | 0.040274 | 0.012758 | 0.014102 | 0.006632 | 0.016479 | 0.033394 | 0.036401 |
| 24 | −3 | 900 | nearest | 128 | 0.050870 | 0.012758 | 0.014102 | 0.006632 | 0.005598 | 0.027005 | 0.017489 |
| 24 | −3 | 900 | nearest | 256 | 0.050870 | 0.012758 | 0.014102 | 0.006632 | 0.005598 | 0.019096 | 0.024733 |
| 24 | −3 | 3600 | baseline | 1 | 0.040999 | 0.013616 | 0.010111 | 0.022379 | 1.229718 | 0.157729 | 0.679099 |
| 24 | −3 | 3600 | baseline | 2 | 0.175309 | 0.036917 | 0.047512 | 0.036369 | 0.060425 | 0.379145 | 0.047191 |
| 24 | −3 | 3600 | baseline | 4 | 0.180665 | 0.039073 | 0.046572 | 0.035465 | 0.045226 | 0.273228 | 0.049951 |
| 24 | −3 | 3600 | baseline | 8 | 0.186399 | 0.039010 | 0.047161 | 0.034193 | 0.037594 | 0.196395 | 0.058721 |
| 24 | −3 | 3600 | baseline | 16 | 0.189205 | 0.039548 | 0.047803 | 0.034640 | 0.016517 | 0.140879 | 0.036485 |
| 24 | −3 | 3600 | baseline | 32 | 0.201192 | 0.042935 | 0.051866 | 0.035493 | 0.000384 | 0.106111 | 0.001199 |
| 24 | −3 | 3600 | baseline | 64 | 0.201192 | 0.042935 | 0.051866 | 0.035493 | 0.000384 | 0.075032 | 0.001696 |
| 24 | −3 | 3600 | baseline | 128 | 0.201192 | 0.042935 | 0.051866 | 0.035493 | 0.000384 | 0.053056 | 0.002399 |
| 24 | −3 | 3600 | baseline | 256 | 0.201192 | 0.042935 | 0.051866 | 0.035493 | 0.000384 | 0.037516 | 0.003392 |
| 24 | −3 | 3600 | nearest | 1 | 0.022328 | 0.013616 | 0.001316 | 0.005309 | 0.832783 | 0.077085 | 0.459896 |
| 24 | −3 | 3600 | nearest | 2 | 0.069019 | 0.039861 | 0.041124 | 0.019929 | 0.068932 | 0.217589 | 0.053835 |
| 24 | −3 | 3600 | nearest | 4 | 0.071158 | 0.040655 | 0.042697 | 0.019319 | 0.060718 | 0.157385 | 0.067062 |
| 24 | −3 | 3600 | nearest | 8 | 0.076788 | 0.041653 | 0.040682 | 0.019850 | 0.053273 | 0.114581 | 0.083211 |
| 24 | −3 | 3600 | nearest | 16 | 0.083920 | 0.042557 | 0.047605 | 0.019798 | 0.035725 | 0.087769 | 0.078916 |
| 24 | −3 | 3600 | nearest | 32 | 0.097659 | 0.051244 | 0.055280 | 0.025988 | 0.000229 | 0.073680 | 0.000717 |
| 24 | −3 | 3600 | nearest | 64 | 0.097659 | 0.051244 | 0.055280 | 0.025988 | 0.000229 | 0.052100 | 0.001013 |
| 24 | −3 | 3600 | nearest | 128 | 0.097659 | 0.051244 | 0.055280 | 0.025988 | 0.000229 | 0.036840 | 0.001433 |
| 24 | −3 | 3600 | nearest | 256 | 0.097659 | 0.051244 | 0.055280 | 0.025988 | 0.000229 | 0.026050 | 0.002027 |
| 24 | −3 | 5040 | baseline | 1 | 0.061354 | 0.022796 | 0.006396 | 0.024945 | 1.278302 | 0.176748 | 0.835267 |
| 24 | −3 | 5040 | baseline | 2 | 0.205332 | 0.046754 | 0.047984 | 0.040688 | 0.157230 | 0.368756 | 0.145292 |
| 24 | −3 | 5040 | baseline | 4 | 0.219224 | 0.050708 | 0.044978 | 0.039284 | 0.089873 | 0.271031 | 0.117450 |
| 24 | −3 | 5040 | baseline | 8 | 0.220269 | 0.050801 | 0.044385 | 0.039119 | 0.089543 | 0.191854 | 0.165490 |
| 24 | −3 | 5040 | baseline | 16 | 0.239008 | 0.052569 | 0.047949 | 0.039415 | 0.060198 | 0.144984 | 0.157339 |
| 24 | −3 | 5040 | baseline | 32 | 0.256137 | 0.058825 | 0.053762 | 0.041727 | 0.029219 | 0.111044 | 0.108002 |
| 24 | −3 | 5040 | baseline | 64 | 0.256137 | 0.058825 | 0.053762 | 0.041727 | 0.029219 | 0.078520 | 0.152738 |
| 24 | −3 | 5040 | baseline | 128 | 0.256137 | 0.058825 | 0.053762 | 0.041727 | 0.029219 | 0.055522 | 0.216004 |
| 24 | −3 | 5040 | baseline | 256 | 0.256137 | 0.058825 | 0.053762 | 0.041727 | 0.029219 | 0.039260 | 0.305475 |
| 24 | −3 | 5040 | nearest | 1 | 0.029491 | 0.022796 | 0.001225 | 0.008870 | 0.785073 | 0.095470 | 0.512981 |
| 24 | −3 | 5040 | nearest | 2 | 0.076944 | 0.049072 | 0.041102 | 0.026228 | 0.111882 | 0.209232 | 0.103387 |
| 24 | −3 | 5040 | nearest | 4 | 0.090934 | 0.050976 | 0.046451 | 0.026709 | 0.065140 | 0.164574 | 0.085127 |
| 24 | −3 | 5040 | nearest | 8 | 0.092197 | 0.050968 | 0.046290 | 0.026554 | 0.064321 | 0.116879 | 0.118875 |
| 24 | −3 | 5040 | nearest | 16 | 0.098932 | 0.054479 | 0.047355 | 0.029038 | 0.051760 | 0.087924 | 0.135283 |
| 24 | −3 | 5040 | nearest | 32 | 0.107073 | 0.061222 | 0.056186 | 0.031325 | 0.032014 | 0.069206 | 0.118332 |
| 24 | −3 | 5040 | nearest | 64 | 0.107073 | 0.061222 | 0.056186 | 0.031325 | 0.032014 | 0.048936 | 0.167346 |
| 24 | −3 | 5040 | nearest | 128 | 0.107073 | 0.061222 | 0.056186 | 0.031325 | 0.032014 | 0.034603 | 0.236664 |
| 24 | −3 | 5040 | nearest | 256 | 0.107073 | 0.061222 | 0.056186 | 0.031325 | 0.032014 | 0.024468 | 0.334693 |
| 24 | −4 | 900 | baseline | 1 | 0.008937 | 0.004363 | 0.002480 | 0.006840 | 0.994259 | 0.081922 | 0.274535 |
| 24 | −4 | 900 | baseline | 2 | 0.034578 | 0.009355 | 0.013094 | 0.013218 | 0.077014 | 0.179890 | 0.030073 |
| 24 | −4 | 900 | baseline | 4 | 0.037451 | 0.009827 | 0.014456 | 0.012178 | 0.043710 | 0.133841 | 0.024138 |
| 24 | −4 | 900 | baseline | 8 | 0.041816 | 0.010238 | 0.012982 | 0.011333 | 0.031396 | 0.097785 | 0.024520 |
| 24 | −4 | 900 | baseline | 16 | 0.043605 | 0.010253 | 0.012903 | 0.010903 | 0.029354 | 0.070316 | 0.032421 |
| 24 | −4 | 900 | baseline | 32 | 0.046728 | 0.011736 | 0.016927 | 0.012806 | 0.014117 | 0.056465 | 0.022050 |
| 24 | −4 | 900 | baseline | 64 | 0.046750 | 0.011753 | 0.016944 | 0.012812 | 0.013891 | 0.039955 | 0.030684 |
| 24 | −4 | 900 | baseline | 128 | 0.047757 | 0.014577 | 0.023771 | 0.015875 | 0.000084 | 0.032645 | 0.000261 |
| 24 | −4 | 900 | baseline | 256 | 0.047757 | 0.014577 | 0.023771 | 0.015875 | 0.000084 | 0.023083 | 0.000369 |
| 24 | −4 | 900 | nearest | 1 | 0.004792 | 0.004363 | 0.000643 | 0.002008 | 0.589677 | 0.042754 | 0.162821 |
| 24 | −4 | 900 | nearest | 2 | 0.007170 | 0.010282 | 0.011355 | 0.008304 | 0.078285 | 0.095037 | 0.030570 |
| 24 | −4 | 900 | nearest | 4 | 0.009378 | 0.010879 | 0.013655 | 0.008140 | 0.045060 | 0.076149 | 0.024884 |
| 24 | −4 | 900 | nearest | 8 | 0.013987 | 0.011201 | 0.013147 | 0.007958 | 0.031035 | 0.059276 | 0.024238 |
| 24 | −4 | 900 | nearest | 16 | 0.015927 | 0.011331 | 0.012938 | 0.007632 | 0.029927 | 0.043304 | 0.033053 |
| 24 | −4 | 900 | nearest | 32 | 0.019287 | 0.014050 | 0.016276 | 0.010570 | 0.013772 | 0.038530 | 0.021512 |
| 24 | −4 | 900 | nearest | 64 | 0.019287 | 0.014063 | 0.016295 | 0.010582 | 0.013546 | 0.027264 | 0.029923 |
| 24 | −4 | 900 | nearest | 128 | 0.019729 | 0.016411 | 0.023935 | 0.013525 | 0.000086 | 0.023560 | 0.000268 |
| 24 | −4 | 900 | nearest | 256 | 0.019729 | 0.016411 | 0.023935 | 0.013525 | 0.000086 | 0.016659 | 0.000379 |
| 24 | −4 | 3600 | baseline | 1 | 0.031553 | 0.013616 | 0.010111 | 0.022379 | 1.091032 | 0.140626 | 0.602511 |
| 24 | −4 | 3600 | baseline | 2 | 0.139495 | 0.037856 | 0.046535 | 0.040649 | 0.048461 | 0.338720 | 0.037848 |
| 24 | −4 | 3600 | baseline | 4 | 0.143854 | 0.037920 | 0.046232 | 0.037144 | 0.046246 | 0.240068 | 0.051078 |
| 24 | −4 | 3600 | baseline | 8 | 0.149847 | 0.039600 | 0.052023 | 0.039793 | 0.024281 | 0.180069 | 0.037926 |
| 24 | −4 | 3600 | baseline | 16 | 0.154230 | 0.041876 | 0.051345 | 0.038361 | 0.014212 | 0.129388 | 0.031394 |
| 24 | −4 | 3600 | baseline | 32 | 0.165081 | 0.046395 | 0.053125 | 0.037620 | 0.000363 | 0.096744 | 0.001134 |
| 24 | −4 | 3600 | baseline | 64 | 0.165081 | 0.046395 | 0.053125 | 0.037620 | 0.000363 | 0.068408 | 0.001604 |
| 24 | −4 | 3600 | baseline | 128 | 0.165081 | 0.046395 | 0.053125 | 0.037620 | 0.000363 | 0.048372 | 0.002268 |
| 24 | −4 | 3600 | baseline | 256 | 0.165081 | 0.046395 | 0.053125 | 0.037620 | 0.000363 | 0.034204 | 0.003208 |
| 24 | −4 | 3600 | nearest | 1 | 0.009150 | 0.013616 | 0.001228 | 0.005464 | 0.571138 | 0.053343 | 0.315405 |
| 24 | −4 | 3600 | nearest | 2 | 0.014535 | 0.039042 | 0.038487 | 0.021012 | 0.061283 | 0.144787 | 0.047861 |
| 24 | −4 | 3600 | nearest | 4 | 0.017053 | 0.038846 | 0.039080 | 0.019536 | 0.060083 | 0.103683 | 0.066361 |
| 24 | −4 | 3600 | nearest | 8 | 0.020157 | 0.043464 | 0.043514 | 0.022529 | 0.041083 | 0.083013 | 0.064170 |
| 24 | −4 | 3600 | nearest | 16 | 0.023858 | 0.042420 | 0.047287 | 0.020623 | 0.037667 | 0.060747 | 0.083205 |
| 24 | −4 | 3600 | nearest | 32 | 0.026994 | 0.051950 | 0.065587 | 0.025199 | 0.000166 | 0.054332 | 0.000519 |
| 24 | −4 | 3600 | nearest | 64 | 0.026994 | 0.051950 | 0.065587 | 0.025199 | 0.000166 | 0.038418 | 0.000733 |
| 24 | −4 | 3600 | nearest | 128 | 0.026994 | 0.051950 | 0.065587 | 0.025199 | 0.000166 | 0.027166 | 0.001037 |
| 24 | −4 | 3600 | nearest | 256 | 0.026994 | 0.051950 | 0.065587 | 0.025199 | 0.000166 | 0.019209 | 0.001467 |
| 24 | −4 | 5040 | baseline | 1 | 0.047770 | 0.022796 | 0.006396 | 0.024945 | 1.143415 | 0.155960 | 0.747129 |
| 24 | −4 | 5040 | baseline | 2 | 0.168636 | 0.046891 | 0.047160 | 0.039761 | 0.143131 | 0.327298 | 0.132263 |
| 24 | −4 | 5040 | baseline | 4 | 0.176297 | 0.051203 | 0.044431 | 0.038161 | 0.090065 | 0.237284 | 0.117701 |
| 24 | −4 | 5040 | baseline | 8 | 0.177440 | 0.051429 | 0.044443 | 0.038012 | 0.088370 | 0.168452 | 0.163321 |
| 24 | −4 | 5040 | baseline | 16 | 0.199624 | 0.053086 | 0.048038 | 0.040798 | 0.052770 | 0.130676 | 0.137923 |
| 24 | −4 | 5040 | baseline | 32 | 0.217533 | 0.056312 | 0.055691 | 0.044007 | 0.021288 | 0.101059 | 0.078688 |
| 24 | −4 | 5040 | baseline | 64 | 0.217533 | 0.056312 | 0.055691 | 0.044007 | 0.021288 | 0.071459 | 0.111282 |
| 24 | −4 | 5040 | baseline | 128 | 0.217533 | 0.056312 | 0.055691 | 0.044007 | 0.021288 | 0.050529 | 0.157376 |
| 24 | −4 | 5040 | baseline | 256 | 0.217533 | 0.056312 | 0.055691 | 0.044007 | 0.021288 | 0.035730 | 0.222563 |
| 24 | −4 | 5040 | nearest | 1 | 0.010285 | 0.022796 | 0.000723 | 0.009193 | 0.535672 | 0.065803 | 0.350018 |
| 24 | −4 | 5040 | nearest | 2 | 0.016787 | 0.047719 | 0.041820 | 0.025925 | 0.080001 | 0.143116 | 0.073927 |
| 24 | −4 | 5040 | nearest | 4 | 0.024663 | 0.051814 | 0.044666 | 0.026686 | 0.055006 | 0.113119 | 0.071884 |
| 24 | −4 | 5040 | nearest | 8 | 0.025490 | 0.051912 | 0.044882 | 0.026459 | 0.053760 | 0.080482 | 0.099357 |
| 24 | −4 | 5040 | nearest | 16 | 0.030158 | 0.056186 | 0.050686 | 0.030177 | 0.034937 | 0.063974 | 0.091314 |
| 24 | −4 | 5040 | nearest | 32 | 0.031312 | 0.056876 | 0.052927 | 0.027532 | 0.034650 | 0.045626 | 0.128075 |
| 24 | −4 | 5040 | nearest | 64 | 0.031312 | 0.056876 | 0.052927 | 0.027532 | 0.034650 | 0.032263 | 0.181125 |
| 24 | −4 | 5040 | nearest | 128 | 0.031312 | 0.056876 | 0.052927 | 0.027532 | 0.034650 | 0.022813 | 0.256150 |
| 24 | −4 | 5040 | nearest | 256 | 0.031312 | 0.056876 | 0.052927 | 0.027532 | 0.034650 | 0.016131 | 0.362250 |
| 24 | +12 | 450 | baseline | 1 | 0.001862 | 0.002076 | 0.001386 | 0.003735 | 0.728887 | 0.046401 | 0.142313 |
| 24 | +12 | 450 | baseline | 2 | 0.007928 | 0.004347 | 0.007062 | 0.006665 | 0.074520 | 0.094169 | 0.020577 |
| 24 | +12 | 450 | baseline | 4 | 0.010670 | 0.005150 | 0.007020 | 0.006006 | 0.039643 | 0.073872 | 0.015480 |
| 24 | +12 | 450 | baseline | 8 | 0.011897 | 0.005260 | 0.006694 | 0.005962 | 0.034293 | 0.053984 | 0.018938 |
| 24 | +12 | 450 | baseline | 16 | 0.014558 | 0.005728 | 0.006607 | 0.005799 | 0.027906 | 0.041860 | 0.021794 |
| 24 | +12 | 450 | baseline | 32 | 0.016457 | 0.006288 | 0.006905 | 0.006094 | 0.023061 | 0.032363 | 0.025470 |
| 24 | +12 | 450 | baseline | 64 | 0.016515 | 0.006360 | 0.007013 | 0.006127 | 0.022168 | 0.023057 | 0.034626 |
| 24 | +12 | 450 | baseline | 128 | 0.018751 | 0.010809 | 0.014525 | 0.007863 | 0.002895 | 0.023517 | 0.006396 |
| 24 | +12 | 450 | baseline | 256 | 0.019043 | 0.011157 | 0.015434 | 0.008223 | 0.000130 | 0.017240 | 0.000405 |
| 24 | +12 | 450 | nearest | 1 | 0.002325 | 0.002076 | 0.000410 | 0.001472 | 0.572072 | 0.032179 | 0.111695 |
| 24 | +12 | 450 | nearest | 2 | 0.003517 | 0.005095 | 0.006186 | 0.003959 | 0.074924 | 0.067928 | 0.020688 |
| 24 | +12 | 450 | nearest | 4 | 0.004781 | 0.006001 | 0.006394 | 0.004161 | 0.040532 | 0.054640 | 0.015827 |
| 24 | +12 | 450 | nearest | 8 | 0.006279 | 0.006128 | 0.006301 | 0.003875 | 0.034103 | 0.040892 | 0.018833 |
| 24 | +12 | 450 | nearest | 16 | 0.008541 | 0.006377 | 0.006601 | 0.003728 | 0.027254 | 0.032327 | 0.021285 |
| 24 | +12 | 450 | nearest | 32 | 0.009855 | 0.006948 | 0.007184 | 0.004014 | 0.022523 | 0.025353 | 0.024876 |
| 24 | +12 | 450 | nearest | 64 | 0.009864 | 0.007000 | 0.007372 | 0.004065 | 0.021580 | 0.018119 | 0.033708 |
| 24 | +12 | 450 | nearest | 128 | 0.010586 | 0.011170 | 0.013494 | 0.008471 | 0.002921 | 0.019793 | 0.006453 |
| 24 | +12 | 450 | nearest | 256 | 0.010675 | 0.011653 | 0.014360 | 0.008946 | 0.000120 | 0.014608 | 0.000375 |
| 24 | +12 | 2310 | baseline | 1 | 0.012863 | 0.011933 | 0.002890 | 0.012596 | 0.745904 | 0.091059 | 0.329963 |
| 24 | +12 | 2310 | baseline | 2 | 0.049796 | 0.026323 | 0.029292 | 0.027042 | 0.031866 | 0.211721 | 0.019935 |
| 24 | +12 | 2310 | baseline | 4 | 0.053496 | 0.026428 | 0.029333 | 0.023930 | 0.025814 | 0.150539 | 0.022839 |
| 24 | +12 | 2310 | baseline | 8 | 0.062186 | 0.030221 | 0.027948 | 0.023126 | 0.005696 | 0.114675 | 0.007127 |
| 24 | +12 | 2310 | baseline | 16 | 0.062461 | 0.030251 | 0.027746 | 0.023139 | 0.005768 | 0.081153 | 0.010205 |
| 24 | +12 | 2310 | baseline | 32 | 0.068623 | 0.029500 | 0.027266 | 0.021312 | 0.005313 | 0.058624 | 0.013295 |
| 24 | +12 | 2310 | baseline | 64 | 0.069530 | 0.030346 | 0.029227 | 0.021677 | 0.000064 | 0.042606 | 0.000227 |
| 24 | +12 | 2310 | baseline | 128 | 0.069530 | 0.030346 | 0.029227 | 0.021677 | 0.000064 | 0.030127 | 0.000321 |
| 24 | +12 | 2310 | baseline | 256 | 0.069530 | 0.030346 | 0.029227 | 0.021677 | 0.000064 | 0.021303 | 0.000454 |
| 24 | +12 | 2310 | nearest | 1 | 0.005556 | 0.011933 | 0.000737 | 0.005259 | 0.485610 | 0.053088 | 0.214818 |
| 24 | +12 | 2310 | nearest | 2 | 0.007081 | 0.026734 | 0.028541 | 0.019085 | 0.029999 | 0.130179 | 0.018767 |
| 24 | +12 | 2310 | nearest | 4 | 0.009730 | 0.027322 | 0.028455 | 0.018165 | 0.025621 | 0.094574 | 0.022667 |
| 24 | +12 | 2310 | nearest | 8 | 0.015694 | 0.030534 | 0.032035 | 0.017341 | 0.005646 | 0.076410 | 0.007064 |
| 24 | +12 | 2310 | nearest | 16 | 0.016018 | 0.030592 | 0.031910 | 0.017317 | 0.005596 | 0.054161 | 0.009901 |
| 24 | +12 | 2310 | nearest | 32 | 0.022586 | 0.030957 | 0.028347 | 0.017900 | 0.004907 | 0.039878 | 0.012279 |
| 24 | +12 | 2310 | nearest | 64 | 0.023098 | 0.032143 | 0.029696 | 0.018536 | 0.000063 | 0.029239 | 0.000224 |
| 24 | +12 | 2310 | nearest | 128 | 0.023098 | 0.032143 | 0.029696 | 0.018536 | 0.000063 | 0.020675 | 0.000316 |
| 24 | +12 | 2310 | nearest | 256 | 0.023098 | 0.032143 | 0.029696 | 0.018536 | 0.000063 | 0.014619 | 0.000447 |
| 24 | +12 | 3150 | baseline | 1 | 0.013559 | 0.013527 | 0.005496 | 0.016664 | 0.829644 | 0.095333 | 0.428572 |
| 24 | +12 | 3150 | baseline | 2 | 0.055016 | 0.030510 | 0.032710 | 0.031326 | 0.264385 | 0.204727 | 0.193145 |
| 24 | +12 | 3150 | baseline | 4 | 0.060071 | 0.032284 | 0.031667 | 0.029395 | 0.247392 | 0.148495 | 0.255592 |
| 24 | +12 | 3150 | baseline | 8 | 0.066032 | 0.031344 | 0.033611 | 0.025277 | 0.247383 | 0.106950 | 0.361448 |
| 24 | +12 | 3150 | baseline | 16 | 0.082227 | 0.034385 | 0.031275 | 0.025753 | 0.211343 | 0.084034 | 0.436697 |
| 24 | +12 | 3150 | baseline | 32 | 0.110315 | 0.038291 | 0.038963 | 0.028846 | 0.166809 | 0.074059 | 0.487444 |
| 24 | +12 | 3150 | baseline | 64 | 0.167641 | 0.062799 | 0.100242 | 0.051595 | 0.000117 | 0.092503 | 0.000484 |
| 24 | +12 | 3150 | baseline | 128 | 0.167641 | 0.062799 | 0.100242 | 0.051595 | 0.000117 | 0.065410 | 0.000684 |
| 24 | +12 | 3150 | baseline | 256 | 0.167641 | 0.062799 | 0.100242 | 0.051595 | 0.000117 | 0.046252 | 0.000968 |
| 24 | +12 | 3150 | nearest | 1 | 0.006569 | 0.013527 | 0.000604 | 0.006275 | 0.528470 | 0.052220 | 0.272993 |
| 24 | +12 | 3150 | nearest | 2 | 0.008609 | 0.032110 | 0.032338 | 0.020396 | 0.151547 | 0.127921 | 0.110712 |
| 24 | +12 | 3150 | nearest | 4 | 0.012973 | 0.032300 | 0.034075 | 0.019378 | 0.136815 | 0.095558 | 0.141349 |
| 24 | +12 | 3150 | nearest | 8 | 0.017971 | 0.034399 | 0.030200 | 0.019104 | 0.136127 | 0.069588 | 0.198893 |
| 24 | +12 | 3150 | nearest | 16 | 0.020927 | 0.036019 | 0.035543 | 0.020035 | 0.119589 | 0.054457 | 0.247106 |
| 24 | +12 | 3150 | nearest | 32 | 0.026541 | 0.039538 | 0.040597 | 0.020066 | 0.108471 | 0.043373 | 0.316971 |
| 24 | +12 | 3150 | nearest | 64 | 0.026541 | 0.075128 | 0.090180 | 0.042750 | 0.000072 | 0.056768 | 0.000298 |
| 24 | +12 | 3150 | nearest | 128 | 0.026541 | 0.075128 | 0.090180 | 0.042750 | 0.000072 | 0.040141 | 0.000421 |
| 24 | +12 | 3150 | nearest | 256 | 0.026541 | 0.075128 | 0.090180 | 0.042750 | 0.000072 | 0.028384 | 0.000596 |
| 32 | −3 | 900 | baseline | 1 | 0.009263 | 0.002880 | 0.002339 | 0.005698 | 1.485117 | 0.097445 | 0.307553 |
| 32 | −3 | 900 | baseline | 2 | 0.030765 | 0.006284 | 0.010599 | 0.010191 | 0.160798 | 0.197489 | 0.047093 |
| 32 | −3 | 900 | baseline | 4 | 0.035970 | 0.007056 | 0.010369 | 0.009674 | 0.101152 | 0.152275 | 0.041895 |
| 32 | −3 | 900 | baseline | 8 | 0.041956 | 0.007523 | 0.009783 | 0.009402 | 0.070287 | 0.117225 | 0.041170 |
| 32 | −3 | 900 | baseline | 16 | 0.045434 | 0.008099 | 0.010675 | 0.010209 | 0.057657 | 0.089837 | 0.047761 |
| 32 | −3 | 900 | baseline | 32 | 0.052124 | 0.008099 | 0.011374 | 0.009473 | 0.037765 | 0.069204 | 0.044241 |
| 32 | −3 | 900 | baseline | 64 | 0.052417 | 0.008169 | 0.012432 | 0.009784 | 0.034376 | 0.049980 | 0.056952 |
| 32 | −3 | 900 | baseline | 128 | 0.066643 | 0.009634 | 0.014216 | 0.011460 | 0.006529 | 0.043514 | 0.015297 |
| 32 | −3 | 900 | baseline | 256 | 0.066643 | 0.010023 | 0.014216 | 0.011850 | 0.005720 | 0.031004 | 0.018952 |
| 32 | −3 | 900 | nearest | 1 | 0.007141 | 0.002880 | 0.000610 | 0.001788 | 1.147772 | 0.059968 | 0.237692 |
| 32 | −3 | 900 | nearest | 2 | 0.017035 | 0.007200 | 0.009761 | 0.006543 | 0.140462 | 0.138420 | 0.041137 |
| 32 | −3 | 900 | nearest | 4 | 0.020168 | 0.007626 | 0.010167 | 0.006114 | 0.092774 | 0.106416 | 0.038425 |
| 32 | −3 | 900 | nearest | 8 | 0.024915 | 0.007860 | 0.009912 | 0.005919 | 0.064074 | 0.082983 | 0.037531 |
| 32 | −3 | 900 | nearest | 16 | 0.028704 | 0.008758 | 0.010378 | 0.007520 | 0.050362 | 0.066830 | 0.041718 |
| 32 | −3 | 900 | nearest | 32 | 0.034182 | 0.008862 | 0.012446 | 0.007116 | 0.037110 | 0.053442 | 0.043473 |
| 32 | −3 | 900 | nearest | 64 | 0.034364 | 0.009218 | 0.013175 | 0.007667 | 0.033762 | 0.038887 | 0.055933 |
| 32 | −3 | 900 | nearest | 128 | 0.047520 | 0.010661 | 0.016315 | 0.009049 | 0.005804 | 0.035658 | 0.013598 |
| 32 | −3 | 900 | nearest | 256 | 0.047520 | 0.010661 | 0.016704 | 0.009049 | 0.005399 | 0.025331 | 0.017889 |
| 32 | −3 | 3600 | baseline | 1 | 0.033267 | 0.009466 | 0.009136 | 0.021566 | 1.560136 | 0.177304 | 0.646177 |
| 32 | −3 | 3600 | baseline | 2 | 0.128970 | 0.026511 | 0.037910 | 0.033928 | 0.280618 | 0.388089 | 0.164369 |
| 32 | −3 | 3600 | baseline | 4 | 0.132621 | 0.028702 | 0.040792 | 0.033019 | 0.257202 | 0.283855 | 0.213056 |
| 32 | −3 | 3600 | baseline | 8 | 0.153978 | 0.030176 | 0.040185 | 0.031704 | 0.192478 | 0.218565 | 0.225483 |
| 32 | −3 | 3600 | baseline | 16 | 0.156525 | 0.030610 | 0.041384 | 0.031477 | 0.188963 | 0.156934 | 0.313058 |
| 32 | −3 | 3600 | baseline | 32 | 0.192861 | 0.031709 | 0.041496 | 0.030017 | 0.139924 | 0.126372 | 0.327836 |
| 32 | −3 | 3600 | baseline | 64 | 0.201900 | 0.031709 | 0.043416 | 0.030017 | 0.128640 | 0.092666 | 0.426239 |
| 32 | −3 | 3600 | baseline | 128 | 0.250691 | 0.049213 | 0.084529 | 0.050978 | 0.000090 | 0.092919 | 0.000422 |
| 32 | −3 | 3600 | baseline | 256 | 0.250691 | 0.049213 | 0.084529 | 0.050978 | 0.000090 | 0.065704 | 0.000597 |
| 32 | −3 | 3600 | nearest | 1 | 0.018286 | 0.009466 | 0.000846 | 0.005440 | 1.108583 | 0.082182 | 0.459153 |
| 32 | −3 | 3600 | nearest | 2 | 0.056093 | 0.030762 | 0.036436 | 0.020410 | 0.186566 | 0.245332 | 0.109279 |
| 32 | −3 | 3600 | nearest | 4 | 0.060299 | 0.031576 | 0.041309 | 0.019210 | 0.168196 | 0.183970 | 0.139327 |
| 32 | −3 | 3600 | nearest | 8 | 0.072481 | 0.032561 | 0.040680 | 0.019184 | 0.123706 | 0.140767 | 0.144919 |
| 32 | −3 | 3600 | nearest | 16 | 0.074155 | 0.033001 | 0.041305 | 0.019399 | 0.119729 | 0.101320 | 0.198358 |
| 32 | −3 | 3600 | nearest | 32 | 0.098115 | 0.033684 | 0.042755 | 0.018688 | 0.088340 | 0.082477 | 0.206978 |
| 32 | −3 | 3600 | nearest | 64 | 0.104758 | 0.034068 | 0.044294 | 0.018688 | 0.079499 | 0.060906 | 0.263416 |
| 32 | −3 | 3600 | nearest | 128 | 0.112386 | 0.056719 | 0.076961 | 0.035062 | 0.000063 | 0.059994 | 0.000293 |
| 32 | −3 | 3600 | nearest | 256 | 0.112386 | 0.056719 | 0.076961 | 0.035062 | 0.000063 | 0.042422 | 0.000415 |
| 32 | −3 | 5040 | baseline | 1 | 0.044501 | 0.015115 | 0.006972 | 0.022731 | 1.595433 | 0.182262 | 0.781865 |
| 32 | −3 | 5040 | baseline | 2 | 0.198333 | 0.040877 | 0.048506 | 0.043389 | 0.032320 | 0.477749 | 0.022399 |
| 32 | −3 | 5040 | baseline | 4 | 0.202855 | 0.042670 | 0.044740 | 0.039505 | 0.028478 | 0.336456 | 0.027912 |
| 32 | −3 | 5040 | baseline | 8 | 0.209815 | 0.042075 | 0.045270 | 0.036971 | 0.023824 | 0.241056 | 0.033023 |
| 32 | −3 | 5040 | baseline | 16 | 0.210460 | 0.042069 | 0.045417 | 0.036864 | 0.022850 | 0.170799 | 0.044792 |
| 32 | −3 | 5040 | baseline | 32 | 0.215173 | 0.043946 | 0.046336 | 0.038506 | 0.011190 | 0.124074 | 0.031023 |
| 32 | −3 | 5040 | baseline | 64 | 0.215183 | 0.043946 | 0.046336 | 0.038506 | 0.011164 | 0.087736 | 0.043770 |
| 32 | −3 | 5040 | baseline | 128 | 0.215183 | 0.043946 | 0.046336 | 0.038506 | 0.011164 | 0.062039 | 0.061900 |
| 32 | −3 | 5040 | baseline | 256 | 0.215183 | 0.043946 | 0.046336 | 0.038506 | 0.011164 | 0.043868 | 0.087540 |
| 32 | −3 | 5040 | nearest | 1 | 0.024254 | 0.015115 | 0.000894 | 0.007689 | 1.009741 | 0.097849 | 0.494838 |
| 32 | −3 | 5040 | nearest | 2 | 0.074432 | 0.041977 | 0.047959 | 0.027359 | 0.050158 | 0.276639 | 0.034762 |
| 32 | −3 | 5040 | nearest | 4 | 0.078280 | 0.043297 | 0.049219 | 0.026785 | 0.027368 | 0.201587 | 0.026824 |
| 32 | −3 | 5040 | nearest | 8 | 0.088491 | 0.045129 | 0.045691 | 0.027572 | 0.018042 | 0.149254 | 0.025008 |
| 32 | −3 | 5040 | nearest | 16 | 0.088967 | 0.045171 | 0.045744 | 0.027580 | 0.017393 | 0.105834 | 0.034095 |
| 32 | −3 | 5040 | nearest | 32 | 0.092470 | 0.045500 | 0.049953 | 0.026541 | 0.013337 | 0.077361 | 0.036973 |
| 32 | −3 | 5040 | nearest | 64 | 0.092477 | 0.045500 | 0.049953 | 0.026541 | 0.013314 | 0.054705 | 0.052200 |
| 32 | −3 | 5040 | nearest | 128 | 0.092477 | 0.045500 | 0.049953 | 0.026541 | 0.013314 | 0.038682 | 0.073821 |
| 32 | −3 | 5040 | nearest | 256 | 0.092477 | 0.045500 | 0.049953 | 0.026541 | 0.013314 | 0.027352 | 0.104399 |
| 32 | −4 | 900 | baseline | 1 | 0.007020 | 0.002880 | 0.002339 | 0.005698 | 1.310323 | 0.086614 | 0.271355 |
| 32 | −4 | 900 | baseline | 2 | 0.024062 | 0.006010 | 0.011243 | 0.011841 | 0.102917 | 0.181498 | 0.030141 |
| 32 | −4 | 900 | baseline | 4 | 0.028991 | 0.006803 | 0.010784 | 0.010547 | 0.066095 | 0.137922 | 0.027375 |
| 32 | −4 | 900 | baseline | 8 | 0.032961 | 0.007214 | 0.010899 | 0.009601 | 0.049263 | 0.103589 | 0.028855 |
| 32 | −4 | 900 | baseline | 16 | 0.034984 | 0.007432 | 0.010387 | 0.009275 | 0.046724 | 0.074941 | 0.038704 |
| 32 | −4 | 900 | baseline | 32 | 0.040909 | 0.007948 | 0.011051 | 0.009843 | 0.024538 | 0.059541 | 0.028746 |
| 32 | −4 | 900 | baseline | 64 | 0.041063 | 0.008058 | 0.011295 | 0.009880 | 0.022796 | 0.042431 | 0.037766 |
| 32 | −4 | 900 | baseline | 128 | 0.041879 | 0.009643 | 0.017321 | 0.013059 | 0.009624 | 0.034957 | 0.022549 |
| 32 | −4 | 900 | baseline | 256 | 0.041879 | 0.009643 | 0.017321 | 0.013059 | 0.009624 | 0.024718 | 0.031890 |
| 32 | −4 | 900 | nearest | 1 | 0.003409 | 0.002880 | 0.000509 | 0.001702 | 0.810287 | 0.041042 | 0.167802 |
| 32 | −4 | 900 | nearest | 2 | 0.004713 | 0.007284 | 0.010057 | 0.007413 | 0.086352 | 0.100619 | 0.025290 |
| 32 | −4 | 900 | nearest | 4 | 0.006927 | 0.007643 | 0.010222 | 0.006718 | 0.061326 | 0.076079 | 0.025400 |
| 32 | −4 | 900 | nearest | 8 | 0.011186 | 0.007941 | 0.010148 | 0.005825 | 0.044729 | 0.059925 | 0.026199 |
| 32 | −4 | 900 | nearest | 16 | 0.013225 | 0.008116 | 0.009969 | 0.005849 | 0.041052 | 0.044860 | 0.034006 |
| 32 | −4 | 900 | nearest | 32 | 0.017368 | 0.008511 | 0.011971 | 0.006723 | 0.023211 | 0.038048 | 0.027192 |
| 32 | −4 | 900 | nearest | 64 | 0.017392 | 0.008620 | 0.012113 | 0.006808 | 0.021416 | 0.027122 | 0.035480 |
| 32 | −4 | 900 | nearest | 128 | 0.017539 | 0.010593 | 0.017698 | 0.010317 | 0.008501 | 0.023964 | 0.019918 |
| 32 | −4 | 900 | nearest | 256 | 0.017539 | 0.010593 | 0.017698 | 0.010317 | 0.008501 | 0.016945 | 0.028168 |
| 32 | −4 | 3600 | baseline | 1 | 0.025499 | 0.009466 | 0.009136 | 0.021566 | 1.379187 | 0.158549 | 0.571231 |
| 32 | −4 | 3600 | baseline | 2 | 0.101994 | 0.025909 | 0.038850 | 0.035636 | 0.247004 | 0.345528 | 0.144680 |
| 32 | −4 | 3600 | baseline | 4 | 0.107183 | 0.026297 | 0.039196 | 0.032492 | 0.235857 | 0.247680 | 0.195374 |
| 32 | −4 | 3600 | baseline | 8 | 0.124190 | 0.030796 | 0.043472 | 0.035874 | 0.154120 | 0.200031 | 0.180548 |
| 32 | −4 | 3600 | baseline | 16 | 0.127528 | 0.030952 | 0.042730 | 0.035455 | 0.152202 | 0.142852 | 0.252156 |
| 32 | −4 | 3600 | baseline | 32 | 0.147518 | 0.035329 | 0.049848 | 0.035977 | 0.116895 | 0.114672 | 0.273879 |
| 32 | −4 | 3600 | baseline | 64 | 0.150853 | 0.043999 | 0.068736 | 0.051133 | 0.070462 | 0.094983 | 0.233472 |
| 32 | −4 | 3600 | baseline | 128 | 0.180248 | 0.050647 | 0.092487 | 0.061611 | 0.000090 | 0.082160 | 0.000424 |
| 32 | −4 | 3600 | baseline | 256 | 0.180248 | 0.050647 | 0.092487 | 0.061611 | 0.000090 | 0.058096 | 0.000599 |
| 32 | −4 | 3600 | nearest | 1 | 0.006888 | 0.009466 | 0.000996 | 0.005890 | 0.759636 | 0.056114 | 0.314626 |
| 32 | −4 | 3600 | nearest | 2 | 0.012036 | 0.031218 | 0.035953 | 0.021803 | 0.117885 | 0.172450 | 0.069050 |
| 32 | −4 | 3600 | nearest | 4 | 0.013755 | 0.031116 | 0.036993 | 0.021344 | 0.111663 | 0.124593 | 0.092497 |
| 32 | −4 | 3600 | nearest | 8 | 0.018187 | 0.037855 | 0.051365 | 0.025300 | 0.045374 | 0.113282 | 0.053154 |
| 32 | −4 | 3600 | nearest | 16 | 0.020455 | 0.038208 | 0.051957 | 0.024715 | 0.042410 | 0.081688 | 0.070262 |
| 32 | −4 | 3600 | nearest | 32 | 0.027746 | 0.043070 | 0.062357 | 0.023868 | 0.025188 | 0.067027 | 0.059014 |
| 32 | −4 | 3600 | nearest | 64 | 0.028174 | 0.045619 | 0.065328 | 0.025135 | 0.017867 | 0.049573 | 0.059202 |
| 32 | −4 | 3600 | nearest | 128 | 0.028599 | 0.051517 | 0.073781 | 0.028087 | 0.000059 | 0.038837 | 0.000276 |
| 32 | −4 | 3600 | nearest | 256 | 0.028599 | 0.051517 | 0.073781 | 0.028087 | 0.000059 | 0.027462 | 0.000390 |
| 32 | −4 | 5040 | baseline | 1 | 0.034962 | 0.015115 | 0.006972 | 0.022731 | 1.412853 | 0.162796 | 0.692389 |
| 32 | −4 | 5040 | baseline | 2 | 0.160227 | 0.040311 | 0.046001 | 0.042996 | 0.045007 | 0.417767 | 0.031193 |
| 32 | −4 | 5040 | baseline | 4 | 0.166612 | 0.040851 | 0.045597 | 0.038583 | 0.033439 | 0.297555 | 0.032775 |
| 32 | −4 | 5040 | baseline | 8 | 0.175750 | 0.042368 | 0.045264 | 0.037085 | 0.020839 | 0.216769 | 0.028885 |
| 32 | −4 | 5040 | baseline | 16 | 0.176533 | 0.042507 | 0.045674 | 0.037164 | 0.018022 | 0.154000 | 0.035328 |
| 32 | −4 | 5040 | baseline | 32 | 0.179035 | 0.043453 | 0.043843 | 0.036628 | 0.015247 | 0.109284 | 0.042267 |
| 32 | −4 | 5040 | baseline | 64 | 0.179035 | 0.043453 | 0.043843 | 0.036628 | 0.015247 | 0.077275 | 0.059775 |
| 32 | −4 | 5040 | baseline | 128 | 0.179035 | 0.043453 | 0.043843 | 0.036628 | 0.015247 | 0.054642 | 0.084535 |
| 32 | −4 | 5040 | baseline | 256 | 0.179035 | 0.043453 | 0.043843 | 0.036628 | 0.015247 | 0.038638 | 0.119550 |
| 32 | −4 | 5040 | nearest | 1 | 0.008500 | 0.015115 | 0.000668 | 0.007871 | 0.692910 | 0.065611 | 0.339570 |
| 32 | −4 | 5040 | nearest | 2 | 0.012556 | 0.039031 | 0.048002 | 0.027708 | 0.049745 | 0.183676 | 0.034476 |
| 32 | −4 | 5040 | nearest | 4 | 0.017678 | 0.041601 | 0.044829 | 0.029139 | 0.030062 | 0.135948 | 0.029464 |
| 32 | −4 | 5040 | nearest | 8 | 0.026536 | 0.042738 | 0.045537 | 0.026992 | 0.020179 | 0.102303 | 0.027970 |
| 32 | −4 | 5040 | nearest | 16 | 0.027547 | 0.042884 | 0.045970 | 0.026986 | 0.017343 | 0.073147 | 0.033998 |
| 32 | −4 | 5040 | nearest | 32 | 0.032282 | 0.043717 | 0.044095 | 0.026265 | 0.011286 | 0.052794 | 0.031287 |
| 32 | −4 | 5040 | nearest | 64 | 0.032282 | 0.043717 | 0.044095 | 0.026265 | 0.011286 | 0.037331 | 0.044247 |
| 32 | −4 | 5040 | nearest | 128 | 0.032282 | 0.043717 | 0.044095 | 0.026265 | 0.011286 | 0.026397 | 0.062574 |
| 32 | −4 | 5040 | nearest | 256 | 0.032282 | 0.043717 | 0.044095 | 0.026265 | 0.011286 | 0.018666 | 0.088493 |
| 32 | +12 | 450 | baseline | 1 | 0.001303 | 0.001623 | 0.001116 | 0.002791 | 0.973429 | 0.046662 | 0.142544 |
| 32 | +12 | 450 | baseline | 2 | 0.005794 | 0.003222 | 0.004540 | 0.005349 | 0.143985 | 0.091288 | 0.029818 |
| 32 | +12 | 450 | baseline | 4 | 0.007385 | 0.003416 | 0.004742 | 0.004794 | 0.087983 | 0.069441 | 0.025768 |
| 32 | +12 | 450 | baseline | 8 | 0.008717 | 0.003651 | 0.004793 | 0.004784 | 0.070424 | 0.052984 | 0.029168 |
| 32 | +12 | 450 | baseline | 16 | 0.011047 | 0.003960 | 0.004681 | 0.004602 | 0.061010 | 0.041471 | 0.035736 |
| 32 | +12 | 450 | baseline | 32 | 0.014130 | 0.003918 | 0.004913 | 0.004417 | 0.060059 | 0.033051 | 0.049750 |
| 32 | +12 | 450 | baseline | 64 | 0.016703 | 0.005018 | 0.006703 | 0.005595 | 0.030390 | 0.029039 | 0.035601 |
| 32 | +12 | 450 | baseline | 128 | 0.016705 | 0.005026 | 0.006716 | 0.005604 | 0.030320 | 0.020553 | 0.050231 |
| 32 | +12 | 450 | baseline | 256 | 0.020062 | 0.010721 | 0.015489 | 0.009295 | 0.001012 | 0.023716 | 0.002372 |
| 32 | +12 | 450 | nearest | 1 | 0.001641 | 0.001623 | 0.000347 | 0.001233 | 0.775335 | 0.033076 | 0.113536 |
| 32 | +12 | 450 | nearest | 2 | 0.002285 | 0.003376 | 0.004512 | 0.003702 | 0.133738 | 0.067004 | 0.027696 |
| 32 | +12 | 450 | nearest | 4 | 0.003496 | 0.003861 | 0.004628 | 0.003593 | 0.081936 | 0.053191 | 0.023997 |
| 32 | +12 | 450 | nearest | 8 | 0.004567 | 0.004060 | 0.004869 | 0.003681 | 0.063442 | 0.041470 | 0.026277 |
| 32 | +12 | 450 | nearest | 16 | 0.007084 | 0.004200 | 0.005151 | 0.003426 | 0.054744 | 0.033908 | 0.032066 |
| 32 | +12 | 450 | nearest | 32 | 0.009743 | 0.004265 | 0.005106 | 0.003300 | 0.053446 | 0.027059 | 0.044272 |
| 32 | +12 | 450 | nearest | 64 | 0.010413 | 0.005160 | 0.008380 | 0.004276 | 0.029136 | 0.024097 | 0.034132 |
| 32 | +12 | 450 | nearest | 128 | 0.010415 | 0.005168 | 0.008393 | 0.004283 | 0.029066 | 0.017058 | 0.048154 |
| 32 | +12 | 450 | nearest | 256 | 0.011308 | 0.009718 | 0.019432 | 0.007839 | 0.000901 | 0.020614 | 0.002111 |
| 32 | +12 | 2310 | baseline | 1 | 0.009695 | 0.009193 | 0.002581 | 0.010555 | 1.011319 | 0.096522 | 0.335530 |
| 32 | +12 | 2310 | baseline | 2 | 0.041001 | 0.018427 | 0.021450 | 0.022054 | 0.061319 | 0.219378 | 0.028771 |
| 32 | +12 | 2310 | baseline | 4 | 0.043740 | 0.018941 | 0.019865 | 0.020444 | 0.055910 | 0.155211 | 0.037099 |
| 32 | +12 | 2310 | baseline | 8 | 0.048732 | 0.019064 | 0.020725 | 0.018783 | 0.031944 | 0.114348 | 0.029976 |
| 32 | +12 | 2310 | baseline | 16 | 0.052458 | 0.019322 | 0.020006 | 0.017767 | 0.034021 | 0.082550 | 0.045150 |
| 32 | +12 | 2310 | baseline | 32 | 0.052615 | 0.019349 | 0.020119 | 0.017776 | 0.033258 | 0.058536 | 0.062418 |
| 32 | +12 | 2310 | baseline | 64 | 0.055755 | 0.024523 | 0.028484 | 0.021735 | 0.003611 | 0.049167 | 0.009585 |
| 32 | +12 | 2310 | baseline | 128 | 0.055755 | 0.024523 | 0.028484 | 0.021735 | 0.003611 | 0.034766 | 0.013555 |
| 32 | +12 | 2310 | baseline | 256 | 0.055755 | 0.024523 | 0.028484 | 0.021735 | 0.003611 | 0.024583 | 0.019170 |
| 32 | +12 | 2310 | nearest | 1 | 0.003843 | 0.009193 | 0.000527 | 0.004986 | 0.657965 | 0.055908 | 0.218296 |
| 32 | +12 | 2310 | nearest | 2 | 0.006343 | 0.018126 | 0.022573 | 0.015232 | 0.058030 | 0.132725 | 0.027228 |
| 32 | +12 | 2310 | nearest | 4 | 0.008840 | 0.018183 | 0.022498 | 0.014163 | 0.054815 | 0.095975 | 0.036373 |
| 32 | +12 | 2310 | nearest | 8 | 0.013240 | 0.019929 | 0.022467 | 0.014565 | 0.030979 | 0.074808 | 0.029071 |
| 32 | +12 | 2310 | nearest | 16 | 0.016977 | 0.019367 | 0.023088 | 0.013324 | 0.031168 | 0.054822 | 0.041364 |
| 32 | +12 | 2310 | nearest | 32 | 0.017447 | 0.019452 | 0.023067 | 0.013342 | 0.030209 | 0.039060 | 0.056697 |
| 32 | +12 | 2310 | nearest | 64 | 0.019505 | 0.023725 | 0.030891 | 0.017329 | 0.003473 | 0.034455 | 0.009219 |
| 32 | +12 | 2310 | nearest | 128 | 0.019505 | 0.023725 | 0.030891 | 0.017329 | 0.003473 | 0.024363 | 0.013038 |
| 32 | +12 | 2310 | nearest | 256 | 0.019505 | 0.023725 | 0.030891 | 0.017329 | 0.003473 | 0.017227 | 0.018438 |
| 32 | +12 | 3150 | baseline | 1 | 0.011322 | 0.010565 | 0.005219 | 0.014477 | 1.019164 | 0.107331 | 0.394854 |
| 32 | +12 | 3150 | baseline | 2 | 0.046527 | 0.021513 | 0.028454 | 0.024170 | 0.240364 | 0.220226 | 0.131697 |
| 32 | +12 | 3150 | baseline | 4 | 0.056554 | 0.024316 | 0.026999 | 0.022724 | 0.177680 | 0.168537 | 0.137677 |
| 32 | +12 | 3150 | baseline | 8 | 0.057906 | 0.024069 | 0.027613 | 0.022210 | 0.174475 | 0.120273 | 0.191192 |
| 32 | +12 | 3150 | baseline | 16 | 0.061441 | 0.026426 | 0.031322 | 0.023828 | 0.156231 | 0.092286 | 0.242114 |
| 32 | +12 | 3150 | baseline | 32 | 0.074556 | 0.028096 | 0.033796 | 0.025132 | 0.126663 | 0.073726 | 0.277599 |
| 32 | +12 | 3150 | baseline | 64 | 0.077089 | 0.031403 | 0.045260 | 0.030729 | 0.103290 | 0.059520 | 0.320142 |
| 32 | +12 | 3150 | baseline | 128 | 0.089359 | 0.045102 | 0.067640 | 0.044775 | 0.040770 | 0.056322 | 0.178704 |
| 32 | +12 | 3150 | baseline | 256 | 0.089359 | 0.045102 | 0.067640 | 0.044775 | 0.040770 | 0.039826 | 0.252726 |
| 32 | +12 | 3150 | nearest | 1 | 0.004493 | 0.010565 | 0.000831 | 0.006258 | 0.686687 | 0.057162 | 0.266043 |
| 32 | +12 | 3150 | nearest | 2 | 0.007279 | 0.024631 | 0.025259 | 0.017473 | 0.159841 | 0.136233 | 0.087578 |
| 32 | +12 | 3150 | nearest | 4 | 0.010523 | 0.025588 | 0.028700 | 0.017741 | 0.114512 | 0.106538 | 0.088731 |
| 32 | +12 | 3150 | nearest | 8 | 0.011818 | 0.025724 | 0.028869 | 0.017664 | 0.111459 | 0.076724 | 0.122138 |
| 32 | +12 | 3150 | nearest | 16 | 0.015749 | 0.027938 | 0.032361 | 0.018762 | 0.094221 | 0.061179 | 0.146016 |
| 32 | +12 | 3150 | nearest | 32 | 0.017641 | 0.031919 | 0.036388 | 0.021097 | 0.082019 | 0.048843 | 0.179757 |
| 32 | +12 | 3150 | nearest | 64 | 0.017641 | 0.036448 | 0.049527 | 0.026688 | 0.058124 | 0.042041 | 0.180152 |
| 32 | +12 | 3150 | nearest | 128 | 0.020130 | 0.047508 | 0.069441 | 0.033459 | 0.017788 | 0.038907 | 0.077969 |
| 32 | +12 | 3150 | nearest | 256 | 0.020130 | 0.047508 | 0.069441 | 0.033459 | 0.017788 | 0.027511 | 0.110264 |
| 48 | −3 | 900 | baseline | 1 | 0.006388 | 0.001748 | 0.001783 | 0.004128 | 2.164196 | 0.101739 | 0.298789 |
| 48 | −3 | 900 | baseline | 2 | 0.021335 | 0.003745 | 0.006558 | 0.007143 | 0.255315 | 0.198624 | 0.049849 |
| 48 | −3 | 900 | baseline | 4 | 0.024343 | 0.004164 | 0.006791 | 0.006782 | 0.139554 | 0.152397 | 0.038534 |
| 48 | −3 | 900 | baseline | 8 | 0.027721 | 0.004592 | 0.007550 | 0.006876 | 0.078965 | 0.119692 | 0.030835 |
| 48 | −3 | 900 | baseline | 16 | 0.031070 | 0.004641 | 0.007517 | 0.006699 | 0.067280 | 0.090410 | 0.037155 |
| 48 | −3 | 900 | baseline | 32 | 0.036467 | 0.006074 | 0.009915 | 0.008430 | 0.037583 | 0.077963 | 0.029352 |
| 48 | −3 | 900 | baseline | 64 | 0.038382 | 0.006519 | 0.010976 | 0.008715 | 0.023795 | 0.058482 | 0.026281 |
| 48 | −3 | 900 | baseline | 128 | 0.040288 | 0.007792 | 0.012879 | 0.009313 | 0.014317 | 0.044990 | 0.022362 |
| 48 | −3 | 900 | baseline | 256 | 0.041277 | 0.007870 | 0.013008 | 0.009393 | 0.007708 | 0.032390 | 0.017027 |
| 48 | −3 | 900 | nearest | 1 | 0.004797 | 0.001748 | 0.000491 | 0.001621 | 1.699988 | 0.062699 | 0.234700 |
| 48 | −3 | 900 | nearest | 2 | 0.012033 | 0.004426 | 0.006236 | 0.004788 | 0.226543 | 0.140760 | 0.044232 |
| 48 | −3 | 900 | nearest | 4 | 0.014139 | 0.004768 | 0.006809 | 0.004679 | 0.132485 | 0.110079 | 0.036582 |
| 48 | −3 | 900 | nearest | 8 | 0.017574 | 0.005456 | 0.007504 | 0.004918 | 0.077536 | 0.090788 | 0.030277 |
| 48 | −3 | 900 | nearest | 16 | 0.020642 | 0.005612 | 0.007394 | 0.004861 | 0.066670 | 0.069733 | 0.036818 |
| 48 | −3 | 900 | nearest | 32 | 0.026693 | 0.007168 | 0.010718 | 0.006516 | 0.039355 | 0.065424 | 0.030736 |
| 48 | −3 | 900 | nearest | 64 | 0.028585 | 0.007562 | 0.011795 | 0.006846 | 0.025626 | 0.049605 | 0.028304 |
| 48 | −3 | 900 | nearest | 128 | 0.030300 | 0.008617 | 0.014161 | 0.007306 | 0.016233 | 0.038659 | 0.025356 |
| 48 | −3 | 900 | nearest | 256 | 0.031499 | 0.008687 | 0.014336 | 0.007345 | 0.009664 | 0.028007 | 0.021347 |
| 48 | −3 | 3600 | baseline | 1 | 0.023891 | 0.006730 | 0.006222 | 0.015582 | 2.204414 | 0.189859 | 0.608682 |
| 48 | −3 | 3600 | baseline | 2 | 0.092945 | 0.017070 | 0.025679 | 0.026371 | 0.104441 | 0.415028 | 0.040783 |
| 48 | −3 | 3600 | baseline | 4 | 0.095807 | 0.017284 | 0.025481 | 0.025409 | 0.079607 | 0.296936 | 0.043962 |
| 48 | −3 | 3600 | baseline | 8 | 0.102060 | 0.018111 | 0.027242 | 0.025080 | 0.038635 | 0.220867 | 0.030173 |
| 48 | −3 | 3600 | baseline | 16 | 0.106374 | 0.018492 | 0.027353 | 0.025093 | 0.024505 | 0.160538 | 0.027066 |
| 48 | −3 | 3600 | baseline | 32 | 0.109029 | 0.019647 | 0.029732 | 0.025810 | 0.014747 | 0.117940 | 0.023034 |
| 48 | −3 | 3600 | baseline | 64 | 0.110486 | 0.019688 | 0.029878 | 0.025905 | 0.008801 | 0.084183 | 0.019441 |
| 48 | −3 | 3600 | baseline | 128 | 0.111677 | 0.020078 | 0.031193 | 0.026296 | 0.005384 | 0.060578 | 0.016819 |
| 48 | −3 | 3600 | baseline | 256 | 0.111677 | 0.020078 | 0.031193 | 0.026296 | 0.005384 | 0.042835 | 0.023786 |
| 48 | −3 | 3600 | nearest | 1 | 0.013310 | 0.006730 | 0.000972 | 0.004702 | 1.582814 | 0.093126 | 0.437046 |
| 48 | −3 | 3600 | nearest | 2 | 0.041082 | 0.019627 | 0.025920 | 0.016026 | 0.099698 | 0.262888 | 0.038931 |
| 48 | −3 | 3600 | nearest | 4 | 0.043483 | 0.019848 | 0.026403 | 0.015842 | 0.078443 | 0.191180 | 0.043319 |
| 48 | −3 | 3600 | nearest | 8 | 0.049405 | 0.021651 | 0.026889 | 0.017140 | 0.038089 | 0.147358 | 0.029747 |
| 48 | −3 | 3600 | nearest | 16 | 0.053906 | 0.021833 | 0.027659 | 0.017105 | 0.023912 | 0.109103 | 0.026410 |
| 48 | −3 | 3600 | nearest | 32 | 0.056785 | 0.022811 | 0.028741 | 0.017724 | 0.015416 | 0.080707 | 0.024079 |
| 48 | −3 | 3600 | nearest | 64 | 0.058430 | 0.022868 | 0.028860 | 0.017803 | 0.008929 | 0.057928 | 0.019725 |
| 48 | −3 | 3600 | nearest | 128 | 0.059737 | 0.023000 | 0.030082 | 0.018545 | 0.005397 | 0.042051 | 0.016860 |
| 48 | −3 | 3600 | nearest | 256 | 0.059737 | 0.023000 | 0.030082 | 0.018545 | 0.005397 | 0.029734 | 0.023844 |
| 48 | −3 | 5040 | baseline | 1 | 0.036244 | 0.011136 | 0.006683 | 0.018038 | 2.306053 | 0.220686 | 0.753409 |
| 48 | −3 | 5040 | baseline | 2 | 0.127917 | 0.023586 | 0.031458 | 0.031239 | 0.210593 | 0.463599 | 0.097302 |
| 48 | −3 | 5040 | baseline | 4 | 0.133194 | 0.024035 | 0.030099 | 0.029063 | 0.197217 | 0.331167 | 0.128865 |
| 48 | −3 | 5040 | baseline | 8 | 0.145849 | 0.025901 | 0.032077 | 0.028891 | 0.135664 | 0.251839 | 0.125364 |
| 48 | −3 | 5040 | baseline | 16 | 0.160883 | 0.027014 | 0.033462 | 0.030620 | 0.097284 | 0.192816 | 0.127134 |
| 48 | −3 | 5040 | baseline | 32 | 0.161669 | 0.027093 | 0.033452 | 0.030620 | 0.095839 | 0.136804 | 0.177125 |
| 48 | −3 | 5040 | baseline | 64 | 0.171649 | 0.027762 | 0.036341 | 0.031952 | 0.078518 | 0.102424 | 0.205222 |
| 48 | −3 | 5040 | baseline | 128 | 0.176005 | 0.028694 | 0.039596 | 0.033348 | 0.068565 | 0.075114 | 0.253435 |
| 48 | −3 | 5040 | baseline | 256 | 0.177428 | 0.028929 | 0.043869 | 0.034297 | 0.061677 | 0.054430 | 0.322410 |
| 48 | −3 | 5040 | nearest | 1 | 0.018352 | 0.011136 | 0.001054 | 0.007094 | 1.503286 | 0.115192 | 0.491138 |
| 48 | −3 | 5040 | nearest | 2 | 0.050964 | 0.025418 | 0.029929 | 0.021292 | 0.167238 | 0.276174 | 0.077270 |
| 48 | −3 | 5040 | nearest | 4 | 0.054326 | 0.025201 | 0.030489 | 0.020645 | 0.153870 | 0.199965 | 0.100542 |
| 48 | −3 | 5040 | nearest | 8 | 0.063182 | 0.028206 | 0.032940 | 0.021277 | 0.103762 | 0.157569 | 0.095883 |
| 48 | −3 | 5040 | nearest | 16 | 0.072915 | 0.029468 | 0.034285 | 0.022697 | 0.076205 | 0.121947 | 0.099587 |
| 48 | −3 | 5040 | nearest | 32 | 0.073936 | 0.029553 | 0.034291 | 0.022674 | 0.074711 | 0.086819 | 0.138076 |
| 48 | −3 | 5040 | nearest | 64 | 0.083642 | 0.030890 | 0.036741 | 0.024011 | 0.057480 | 0.067064 | 0.150235 |
| 48 | −3 | 5040 | nearest | 128 | 0.086807 | 0.032068 | 0.040036 | 0.025185 | 0.048656 | 0.049805 | 0.179848 |
| 48 | −3 | 5040 | nearest | 256 | 0.087058 | 0.034245 | 0.042689 | 0.027113 | 0.041640 | 0.036559 | 0.217665 |
| 48 | −4 | 900 | baseline | 1 | 0.004877 | 0.001748 | 0.001783 | 0.004128 | 1.914902 | 0.090794 | 0.264371 |
| 48 | −4 | 900 | baseline | 2 | 0.016744 | 0.003585 | 0.007075 | 0.007833 | 0.189125 | 0.180468 | 0.036926 |
| 48 | −4 | 900 | baseline | 4 | 0.019054 | 0.004064 | 0.006937 | 0.007247 | 0.110102 | 0.135095 | 0.030401 |
| 48 | −4 | 900 | baseline | 8 | 0.021021 | 0.004240 | 0.007237 | 0.006956 | 0.083477 | 0.101036 | 0.032597 |
| 48 | −4 | 900 | baseline | 16 | 0.022841 | 0.004472 | 0.007413 | 0.006860 | 0.071753 | 0.075304 | 0.039625 |
| 48 | −4 | 900 | baseline | 32 | 0.029524 | 0.006040 | 0.009279 | 0.008015 | 0.030029 | 0.067682 | 0.023452 |
| 48 | −4 | 900 | baseline | 64 | 0.029525 | 0.006173 | 0.009527 | 0.008174 | 0.028316 | 0.048348 | 0.031275 |
| 48 | −4 | 900 | baseline | 128 | 0.029527 | 0.006176 | 0.009538 | 0.008181 | 0.028163 | 0.034202 | 0.043989 |
| 48 | −4 | 900 | baseline | 256 | 0.034326 | 0.009012 | 0.016023 | 0.013951 | 0.000519 | 0.033189 | 0.001147 |
| 48 | −4 | 900 | nearest | 1 | 0.002355 | 0.001748 | 0.000472 | 0.001659 | 1.167469 | 0.045152 | 0.161181 |
| 48 | −4 | 900 | nearest | 2 | 0.003189 | 0.004284 | 0.006501 | 0.005148 | 0.154801 | 0.097937 | 0.030224 |
| 48 | −4 | 900 | nearest | 4 | 0.004215 | 0.004692 | 0.006838 | 0.005054 | 0.096886 | 0.075326 | 0.026752 |
| 48 | −4 | 900 | nearest | 8 | 0.005750 | 0.004879 | 0.007160 | 0.004728 | 0.076887 | 0.057663 | 0.030024 |
| 48 | −4 | 900 | nearest | 16 | 0.008132 | 0.005176 | 0.007228 | 0.004660 | 0.064814 | 0.045624 | 0.035793 |
| 48 | −4 | 900 | nearest | 32 | 0.013376 | 0.006730 | 0.010080 | 0.005913 | 0.030266 | 0.046223 | 0.023637 |
| 48 | −4 | 900 | nearest | 64 | 0.013399 | 0.006860 | 0.010372 | 0.006014 | 0.028545 | 0.033180 | 0.031528 |
| 48 | −4 | 900 | nearest | 128 | 0.013400 | 0.006865 | 0.010384 | 0.006021 | 0.028392 | 0.023476 | 0.044348 |
| 48 | −4 | 900 | nearest | 256 | 0.014775 | 0.010321 | 0.020770 | 0.010744 | 0.000529 | 0.025627 | 0.001169 |
| 48 | −4 | 3600 | baseline | 1 | 0.018734 | 0.006730 | 0.006222 | 0.015582 | 1.943277 | 0.171184 | 0.536577 |
| 48 | −4 | 3600 | baseline | 2 | 0.074755 | 0.016246 | 0.026774 | 0.027109 | 0.081281 | 0.371029 | 0.031740 |
| 48 | −4 | 3600 | baseline | 4 | 0.077548 | 0.016722 | 0.026044 | 0.025563 | 0.067906 | 0.264156 | 0.037500 |
| 48 | −4 | 3600 | baseline | 8 | 0.083096 | 0.018153 | 0.026437 | 0.025012 | 0.026644 | 0.195519 | 0.020809 |
| 48 | −4 | 3600 | baseline | 16 | 0.085308 | 0.018506 | 0.026376 | 0.024846 | 0.024820 | 0.140369 | 0.027414 |
| 48 | −4 | 3600 | baseline | 32 | 0.088990 | 0.018361 | 0.025933 | 0.023997 | 0.024347 | 0.100694 | 0.038029 |
| 48 | −4 | 3600 | baseline | 64 | 0.090567 | 0.020298 | 0.035220 | 0.028219 | 0.000529 | 0.078907 | 0.001168 |
| 48 | −4 | 3600 | baseline | 128 | 0.090572 | 0.020304 | 0.035231 | 0.028226 | 0.000364 | 0.055806 | 0.001136 |
| 48 | −4 | 3600 | baseline | 256 | 0.090572 | 0.020304 | 0.035231 | 0.028226 | 0.000364 | 0.039461 | 0.001607 |
| 48 | −4 | 3600 | nearest | 1 | 0.004535 | 0.006730 | 0.001001 | 0.004765 | 1.087793 | 0.061677 | 0.300361 |
| 48 | −4 | 3600 | nearest | 2 | 0.006136 | 0.018940 | 0.025796 | 0.017402 | 0.077366 | 0.174840 | 0.030211 |
| 48 | −4 | 3600 | nearest | 4 | 0.008486 | 0.019625 | 0.025470 | 0.017148 | 0.054677 | 0.128078 | 0.030195 |
| 48 | −4 | 3600 | nearest | 8 | 0.014109 | 0.020744 | 0.026640 | 0.016603 | 0.026896 | 0.099997 | 0.021005 |
| 48 | −4 | 3600 | nearest | 16 | 0.015610 | 0.020652 | 0.026811 | 0.016261 | 0.025193 | 0.071829 | 0.027825 |
| 48 | −4 | 3600 | nearest | 32 | 0.019306 | 0.020831 | 0.025867 | 0.016152 | 0.024377 | 0.052598 | 0.038076 |
| 48 | −4 | 3600 | nearest | 64 | 0.019803 | 0.025334 | 0.034563 | 0.019752 | 0.000531 | 0.045022 | 0.001173 |
| 48 | −4 | 3600 | nearest | 128 | 0.019805 | 0.025340 | 0.034579 | 0.019758 | 0.000365 | 0.031845 | 0.001142 |
| 48 | −4 | 3600 | nearest | 256 | 0.019805 | 0.025340 | 0.034579 | 0.019758 | 0.000365 | 0.022518 | 0.001614 |
| 48 | −4 | 5040 | baseline | 1 | 0.027541 | 0.011136 | 0.006683 | 0.018038 | 2.058210 | 0.194049 | 0.672437 |
| 48 | −4 | 5040 | baseline | 2 | 0.100703 | 0.022319 | 0.031918 | 0.031794 | 0.208752 | 0.404153 | 0.096451 |
| 48 | −4 | 5040 | baseline | 4 | 0.105000 | 0.023050 | 0.030400 | 0.028918 | 0.200683 | 0.286751 | 0.131130 |
| 48 | −4 | 5040 | baseline | 8 | 0.114337 | 0.024997 | 0.034259 | 0.030686 | 0.120964 | 0.221063 | 0.111779 |
| 48 | −4 | 5040 | baseline | 16 | 0.135268 | 0.026795 | 0.038222 | 0.032105 | 0.075618 | 0.177825 | 0.098821 |
| 48 | −4 | 5040 | baseline | 32 | 0.136477 | 0.026791 | 0.038033 | 0.031734 | 0.075449 | 0.126091 | 0.139441 |
| 48 | −4 | 5040 | baseline | 64 | 0.136479 | 0.030485 | 0.046565 | 0.038884 | 0.054875 | 0.096574 | 0.143425 |
| 48 | −4 | 5040 | baseline | 128 | 0.154748 | 0.035563 | 0.057660 | 0.045904 | 0.013311 | 0.079505 | 0.049201 |
| 48 | −4 | 5040 | baseline | 256 | 0.160116 | 0.037535 | 0.061098 | 0.048360 | 0.000011 | 0.058750 | 0.000059 |
| 48 | −4 | 5040 | nearest | 1 | 0.005670 | 0.011136 | 0.000872 | 0.007101 | 1.031454 | 0.075843 | 0.336986 |
| 48 | −4 | 5040 | nearest | 2 | 0.007911 | 0.024223 | 0.029449 | 0.021660 | 0.132060 | 0.180165 | 0.061017 |
| 48 | −4 | 5040 | nearest | 4 | 0.010667 | 0.024982 | 0.028487 | 0.021207 | 0.125705 | 0.130609 | 0.082138 |
| 48 | −4 | 5040 | nearest | 8 | 0.013697 | 0.027272 | 0.034068 | 0.022223 | 0.061904 | 0.105250 | 0.057204 |
| 48 | −4 | 5040 | nearest | 16 | 0.030543 | 0.030948 | 0.038188 | 0.024042 | 0.035882 | 0.094672 | 0.046892 |
| 48 | −4 | 5040 | nearest | 32 | 0.031444 | 0.030903 | 0.037870 | 0.023926 | 0.035687 | 0.067172 | 0.065955 |
| 48 | −4 | 5040 | nearest | 64 | 0.031444 | 0.034437 | 0.044259 | 0.026988 | 0.021871 | 0.052465 | 0.057163 |
| 48 | −4 | 5040 | nearest | 128 | 0.031692 | 0.038326 | 0.055496 | 0.033301 | 0.000109 | 0.042966 | 0.000405 |
| 48 | −4 | 5040 | nearest | 256 | 0.031694 | 0.038332 | 0.055513 | 0.033308 | 0.000012 | 0.030388 | 0.000061 |
| 48 | +12 | 450 | baseline | 1 | 0.000877 | 0.000870 | 0.000845 | 0.002016 | 1.455928 | 0.047202 | 0.142132 |
| 48 | +12 | 450 | baseline | 2 | 0.003874 | 0.001772 | 0.003641 | 0.003872 | 0.160990 | 0.095319 | 0.022226 |
| 48 | +12 | 450 | baseline | 4 | 0.005012 | 0.001936 | 0.003624 | 0.003585 | 0.095708 | 0.072504 | 0.018687 |
| 48 | +12 | 450 | baseline | 8 | 0.006164 | 0.002093 | 0.003650 | 0.003456 | 0.074293 | 0.055643 | 0.020514 |
| 48 | +12 | 450 | baseline | 16 | 0.008193 | 0.002221 | 0.003701 | 0.003344 | 0.055353 | 0.044711 | 0.021615 |
| 48 | +12 | 450 | baseline | 32 | 0.009266 | 0.002786 | 0.004501 | 0.003919 | 0.033907 | 0.037072 | 0.018725 |
| 48 | +12 | 450 | baseline | 64 | 0.009297 | 0.003209 | 0.004841 | 0.004193 | 0.029054 | 0.027581 | 0.022691 |
| 48 | +12 | 450 | baseline | 128 | 0.009352 | 0.003342 | 0.005083 | 0.004358 | 0.027529 | 0.020042 | 0.030406 |
| 48 | +12 | 450 | baseline | 256 | 0.009473 | 0.004156 | 0.006180 | 0.004607 | 0.023065 | 0.015631 | 0.036027 |
| 48 | +12 | 450 | nearest | 1 | 0.001142 | 0.000870 | 0.000272 | 0.000899 | 1.164553 | 0.032603 | 0.113687 |
| 48 | +12 | 450 | nearest | 2 | 0.001620 | 0.002137 | 0.003251 | 0.002699 | 0.150751 | 0.070310 | 0.020813 |
| 48 | +12 | 450 | nearest | 4 | 0.002277 | 0.002221 | 0.003514 | 0.002509 | 0.096461 | 0.053886 | 0.018834 |
| 48 | +12 | 450 | nearest | 8 | 0.003190 | 0.002381 | 0.003523 | 0.002483 | 0.074262 | 0.041928 | 0.020505 |
| 48 | +12 | 450 | nearest | 16 | 0.005233 | 0.002517 | 0.003762 | 0.002387 | 0.055384 | 0.035594 | 0.021627 |
| 48 | +12 | 450 | nearest | 32 | 0.006290 | 0.003081 | 0.004485 | 0.002807 | 0.033999 | 0.030173 | 0.018775 |
| 48 | +12 | 450 | nearest | 64 | 0.006292 | 0.003355 | 0.005003 | 0.003042 | 0.029139 | 0.022654 | 0.022757 |
| 48 | +12 | 450 | nearest | 128 | 0.006333 | 0.003508 | 0.005260 | 0.003176 | 0.027625 | 0.016547 | 0.030512 |
| 48 | +12 | 450 | nearest | 256 | 0.006390 | 0.004013 | 0.006473 | 0.003627 | 0.023213 | 0.013126 | 0.036259 |
| 48 | +12 | 2310 | baseline | 1 | 0.006811 | 0.006027 | 0.002314 | 0.007673 | 1.501662 | 0.103197 | 0.332143 |
| 48 | +12 | 2310 | baseline | 2 | 0.027284 | 0.011023 | 0.015484 | 0.015738 | 0.122726 | 0.222282 | 0.038389 |
| 48 | +12 | 2310 | baseline | 4 | 0.030659 | 0.011855 | 0.015425 | 0.014533 | 0.068237 | 0.163828 | 0.030186 |
| 48 | +12 | 2310 | baseline | 8 | 0.035874 | 0.013195 | 0.015617 | 0.014855 | 0.040089 | 0.127144 | 0.025080 |
| 48 | +12 | 2310 | baseline | 16 | 0.037045 | 0.013230 | 0.015746 | 0.014631 | 0.038607 | 0.091159 | 0.034157 |
| 48 | +12 | 2310 | baseline | 32 | 0.041402 | 0.013853 | 0.018501 | 0.015317 | 0.025157 | 0.071190 | 0.031477 |
| 48 | +12 | 2310 | baseline | 64 | 0.041402 | 0.014031 | 0.018832 | 0.015549 | 0.023789 | 0.050758 | 0.042093 |
| 48 | +12 | 2310 | baseline | 128 | 0.044373 | 0.016224 | 0.024281 | 0.018537 | 0.009622 | 0.041326 | 0.024079 |
| 48 | +12 | 2310 | baseline | 256 | 0.044695 | 0.017365 | 0.029552 | 0.021296 | 0.000048 | 0.031904 | 0.000169 |
| 48 | +12 | 2310 | nearest | 1 | 0.002715 | 0.006027 | 0.000713 | 0.004208 | 0.968964 | 0.061776 | 0.214319 |
| 48 | +12 | 2310 | nearest | 2 | 0.004096 | 0.011758 | 0.014921 | 0.011911 | 0.094107 | 0.136465 | 0.029437 |
| 48 | +12 | 2310 | nearest | 4 | 0.006087 | 0.012553 | 0.015812 | 0.011543 | 0.056108 | 0.103973 | 0.024820 |
| 48 | +12 | 2310 | nearest | 8 | 0.008634 | 0.013786 | 0.017729 | 0.012344 | 0.031039 | 0.083909 | 0.019418 |
| 48 | +12 | 2310 | nearest | 16 | 0.010379 | 0.013810 | 0.017818 | 0.012236 | 0.029742 | 0.061309 | 0.026313 |
| 48 | +12 | 2310 | nearest | 32 | 0.014101 | 0.015193 | 0.019476 | 0.013038 | 0.022747 | 0.049399 | 0.028462 |
| 48 | +12 | 2310 | nearest | 64 | 0.014103 | 0.015393 | 0.020029 | 0.013300 | 0.021083 | 0.035505 | 0.037306 |
| 48 | +12 | 2310 | nearest | 128 | 0.014106 | 0.018127 | 0.027095 | 0.015742 | 0.008319 | 0.029999 | 0.020818 |
| 48 | +12 | 2310 | nearest | 256 | 0.014129 | 0.020639 | 0.031301 | 0.017189 | 0.000049 | 0.023526 | 0.000172 |
| 48 | +12 | 3150 | baseline | 1 | 0.008711 | 0.007005 | 0.004973 | 0.012495 | 1.426695 | 0.128478 | 0.368496 |
| 48 | +12 | 3150 | baseline | 2 | 0.036991 | 0.015466 | 0.023415 | 0.022467 | 0.068271 | 0.269222 | 0.024937 |
| 48 | +12 | 3150 | baseline | 4 | 0.040083 | 0.016595 | 0.023216 | 0.021518 | 0.025395 | 0.196318 | 0.013118 |
| 48 | +12 | 3150 | baseline | 8 | 0.041767 | 0.016797 | 0.023314 | 0.021265 | 0.018909 | 0.141187 | 0.013814 |
| 48 | +12 | 3150 | baseline | 16 | 0.045310 | 0.017546 | 0.022841 | 0.020696 | 0.012988 | 0.102980 | 0.013419 |
| 48 | +12 | 3150 | baseline | 32 | 0.049042 | 0.017575 | 0.023591 | 0.020116 | 0.010584 | 0.075509 | 0.015464 |
| 48 | +12 | 3150 | baseline | 64 | 0.049043 | 0.017575 | 0.023591 | 0.020116 | 0.010584 | 0.053393 | 0.021869 |
| 48 | +12 | 3150 | baseline | 128 | 0.051561 | 0.018363 | 0.027736 | 0.021524 | 0.000506 | 0.040786 | 0.001479 |
| 48 | +12 | 3150 | baseline | 256 | 0.051592 | 0.018440 | 0.027893 | 0.021599 | 0.000058 | 0.028923 | 0.000241 |
| 48 | +12 | 3150 | nearest | 1 | 0.003336 | 0.007005 | 0.001019 | 0.005472 | 0.984936 | 0.065169 | 0.254396 |
| 48 | +12 | 3150 | nearest | 2 | 0.005058 | 0.017722 | 0.021482 | 0.016106 | 0.064215 | 0.165270 | 0.023456 |
| 48 | +12 | 3150 | nearest | 4 | 0.007054 | 0.018301 | 0.023014 | 0.016007 | 0.021710 | 0.124622 | 0.011215 |
| 48 | +12 | 3150 | nearest | 8 | 0.008795 | 0.018489 | 0.023546 | 0.015642 | 0.016760 | 0.090990 | 0.012244 |
| 48 | +12 | 3150 | nearest | 16 | 0.011158 | 0.018649 | 0.022814 | 0.015374 | 0.014563 | 0.065813 | 0.015046 |
| 48 | +12 | 3150 | nearest | 32 | 0.013374 | 0.018912 | 0.022352 | 0.015299 | 0.014690 | 0.047866 | 0.021463 |
| 48 | +12 | 3150 | nearest | 64 | 0.013375 | 0.018965 | 0.022511 | 0.015406 | 0.012344 | 0.034001 | 0.025506 |
| 48 | +12 | 3150 | nearest | 128 | 0.013375 | 0.020943 | 0.028036 | 0.018371 | 0.000509 | 0.027625 | 0.001487 |
| 48 | +12 | 3150 | nearest | 256 | 0.013382 | 0.021005 | 0.028239 | 0.018447 | 0.000057 | 0.019618 | 0.000236 |
| 64 | −3 | 900 | baseline | 1 | 0.004808 | 0.001181 | 0.001366 | 0.003048 | 2.894736 | 0.100460 | 0.299735 |
| 64 | −3 | 900 | baseline | 2 | 0.016127 | 0.002527 | 0.005382 | 0.005637 | 0.277163 | 0.202627 | 0.040586 |
| 64 | −3 | 900 | baseline | 4 | 0.017969 | 0.002751 | 0.005292 | 0.005194 | 0.194290 | 0.150688 | 0.040235 |
| 64 | −3 | 900 | baseline | 8 | 0.020823 | 0.003027 | 0.005547 | 0.005130 | 0.110440 | 0.117896 | 0.032345 |
| 64 | −3 | 900 | baseline | 16 | 0.024562 | 0.003182 | 0.005614 | 0.005030 | 0.085743 | 0.092683 | 0.035513 |
| 64 | −3 | 900 | baseline | 32 | 0.027485 | 0.003199 | 0.005623 | 0.005015 | 0.079641 | 0.070545 | 0.046649 |
| 64 | −3 | 900 | baseline | 64 | 0.033815 | 0.004256 | 0.008448 | 0.006577 | 0.029982 | 0.064098 | 0.024836 |
| 64 | −3 | 900 | baseline | 128 | 0.034909 | 0.004468 | 0.008899 | 0.006968 | 0.015548 | 0.047157 | 0.018214 |
| 64 | −3 | 900 | baseline | 256 | 0.036929 | 0.005057 | 0.009861 | 0.007562 | 0.009804 | 0.035860 | 0.016243 |
| 64 | −3 | 900 | nearest | 1 | 0.003671 | 0.001181 | 0.000416 | 0.001203 | 2.263845 | 0.062492 | 0.234410 |
| 64 | −3 | 900 | nearest | 2 | 0.008874 | 0.002936 | 0.005034 | 0.003806 | 0.278311 | 0.141013 | 0.040754 |
| 64 | −3 | 900 | nearest | 4 | 0.010316 | 0.003122 | 0.005212 | 0.003607 | 0.193786 | 0.107472 | 0.040131 |
| 64 | −3 | 900 | nearest | 8 | 0.013019 | 0.003509 | 0.005692 | 0.003766 | 0.111037 | 0.088730 | 0.032519 |
| 64 | −3 | 900 | nearest | 16 | 0.016518 | 0.003601 | 0.005659 | 0.003650 | 0.085841 | 0.071052 | 0.035554 |
| 64 | −3 | 900 | nearest | 32 | 0.019773 | 0.003636 | 0.005706 | 0.003504 | 0.079614 | 0.055687 | 0.046633 |
| 64 | −3 | 900 | nearest | 64 | 0.025588 | 0.004744 | 0.009145 | 0.005116 | 0.030102 | 0.053833 | 0.024936 |
| 64 | −3 | 900 | nearest | 128 | 0.026592 | 0.004954 | 0.009831 | 0.005412 | 0.015611 | 0.039941 | 0.018288 |
| 64 | −3 | 900 | nearest | 256 | 0.028669 | 0.005482 | 0.011135 | 0.005702 | 0.009810 | 0.030777 | 0.016253 |
| 64 | −3 | 3600 | baseline | 1 | 0.018794 | 0.004854 | 0.005388 | 0.011791 | 2.946745 | 0.197147 | 0.610241 |
| 64 | −3 | 3600 | baseline | 2 | 0.069735 | 0.011119 | 0.020978 | 0.020566 | 0.169669 | 0.417928 | 0.049691 |
| 64 | −3 | 3600 | baseline | 4 | 0.073588 | 0.011786 | 0.020137 | 0.019460 | 0.132077 | 0.301733 | 0.054704 |
| 64 | −3 | 3600 | baseline | 8 | 0.077477 | 0.012183 | 0.019310 | 0.018810 | 0.125571 | 0.218152 | 0.073552 |
| 64 | −3 | 3600 | baseline | 16 | 0.088330 | 0.012853 | 0.021616 | 0.019529 | 0.075512 | 0.171820 | 0.062551 |
| 64 | −3 | 3600 | baseline | 32 | 0.094792 | 0.013522 | 0.021944 | 0.019866 | 0.040455 | 0.128150 | 0.047392 |
| 64 | −3 | 3600 | baseline | 64 | 0.096712 | 0.013834 | 0.023042 | 0.020576 | 0.034788 | 0.093054 | 0.057634 |
| 64 | −3 | 3600 | baseline | 128 | 0.097632 | 0.014242 | 0.025213 | 0.020815 | 0.030014 | 0.067394 | 0.070321 |
| 64 | −3 | 3600 | baseline | 256 | 0.100384 | 0.014441 | 0.027187 | 0.021999 | 0.023848 | 0.049498 | 0.079018 |
| 64 | −3 | 3600 | nearest | 1 | 0.009753 | 0.004854 | 0.001035 | 0.003601 | 2.144667 | 0.092915 | 0.444139 |
| 64 | −3 | 3600 | nearest | 2 | 0.030172 | 0.013326 | 0.019792 | 0.013575 | 0.167531 | 0.262451 | 0.049065 |
| 64 | −3 | 3600 | nearest | 4 | 0.033652 | 0.013717 | 0.019548 | 0.013121 | 0.136122 | 0.193246 | 0.056379 |
| 64 | −3 | 3600 | nearest | 8 | 0.037130 | 0.013841 | 0.019589 | 0.012608 | 0.127184 | 0.141988 | 0.074497 |
| 64 | −3 | 3600 | nearest | 16 | 0.048468 | 0.014970 | 0.020873 | 0.013136 | 0.077212 | 0.117638 | 0.063960 |
| 64 | −3 | 3600 | nearest | 32 | 0.053221 | 0.015588 | 0.022413 | 0.013320 | 0.047035 | 0.089239 | 0.055100 |
| 64 | −3 | 3600 | nearest | 64 | 0.055149 | 0.016016 | 0.023307 | 0.013909 | 0.041598 | 0.065419 | 0.068916 |
| 64 | −3 | 3600 | nearest | 128 | 0.056073 | 0.016236 | 0.024919 | 0.014906 | 0.036817 | 0.047860 | 0.086261 |
| 64 | −3 | 3600 | nearest | 256 | 0.058840 | 0.018017 | 0.027496 | 0.016887 | 0.027646 | 0.036590 | 0.091603 |
| 64 | −3 | 5040 | baseline | 1 | 0.027050 | 0.007326 | 0.005419 | 0.013705 | 3.039683 | 0.218340 | 0.744820 |
| 64 | −3 | 5040 | baseline | 2 | 0.100890 | 0.016412 | 0.024517 | 0.025002 | 0.364209 | 0.481405 | 0.126208 |
| 64 | −3 | 5040 | baseline | 4 | 0.106624 | 0.016706 | 0.024732 | 0.023508 | 0.293039 | 0.350099 | 0.143608 |
| 64 | −3 | 5040 | baseline | 8 | 0.123598 | 0.018855 | 0.028038 | 0.024371 | 0.185802 | 0.281164 | 0.128771 |
| 64 | −3 | 5040 | baseline | 16 | 0.144760 | 0.023085 | 0.033158 | 0.027627 | 0.118564 | 0.233264 | 0.116208 |
| 64 | −3 | 5040 | baseline | 32 | 0.159266 | 0.025676 | 0.035722 | 0.028855 | 0.093077 | 0.180014 | 0.129015 |
| 64 | −3 | 5040 | baseline | 64 | 0.159406 | 0.025729 | 0.035839 | 0.028934 | 0.092160 | 0.127488 | 0.180658 |
| 64 | −3 | 5040 | baseline | 128 | 0.164111 | 0.026753 | 0.038297 | 0.030367 | 0.082385 | 0.093617 | 0.228390 |
| 64 | −3 | 5040 | baseline | 256 | 0.169866 | 0.027788 | 0.041404 | 0.031611 | 0.071220 | 0.069039 | 0.279221 |
| 64 | −3 | 5040 | nearest | 1 | 0.013385 | 0.007326 | 0.000977 | 0.005681 | 2.009397 | 0.111696 | 0.492367 |
| 64 | −3 | 5040 | nearest | 2 | 0.039449 | 0.018320 | 0.024128 | 0.018370 | 0.260705 | 0.289350 | 0.090342 |
| 64 | −3 | 5040 | nearest | 4 | 0.042463 | 0.018476 | 0.024955 | 0.017639 | 0.204839 | 0.211264 | 0.100384 |
| 64 | −3 | 5040 | nearest | 8 | 0.052128 | 0.022934 | 0.029999 | 0.021606 | 0.113372 | 0.182765 | 0.078573 |
| 64 | −3 | 5040 | nearest | 16 | 0.065832 | 0.026756 | 0.036674 | 0.022531 | 0.073207 | 0.154871 | 0.071752 |
| 64 | −3 | 5040 | nearest | 32 | 0.072225 | 0.028437 | 0.042080 | 0.023597 | 0.061848 | 0.120004 | 0.085728 |
| 64 | −3 | 5040 | nearest | 64 | 0.072352 | 0.028497 | 0.042191 | 0.023666 | 0.060926 | 0.085042 | 0.119431 |
| 64 | −3 | 5040 | nearest | 128 | 0.077189 | 0.029728 | 0.045070 | 0.024489 | 0.050995 | 0.063659 | 0.141368 |
| 64 | −3 | 5040 | nearest | 256 | 0.082127 | 0.030779 | 0.048017 | 0.026807 | 0.039716 | 0.047884 | 0.155706 |
| 64 | −4 | 900 | baseline | 1 | 0.003665 | 0.001181 | 0.001366 | 0.003048 | 2.568184 | 0.089420 | 0.265923 |
| 64 | −4 | 900 | baseline | 2 | 0.012577 | 0.002534 | 0.005567 | 0.006571 | 0.180520 | 0.186088 | 0.026434 |
| 64 | −4 | 900 | baseline | 4 | 0.014200 | 0.002712 | 0.005440 | 0.005848 | 0.123850 | 0.136168 | 0.025648 |
| 64 | −4 | 900 | baseline | 8 | 0.016123 | 0.002906 | 0.005539 | 0.005731 | 0.074474 | 0.103458 | 0.021811 |
| 64 | −4 | 900 | baseline | 16 | 0.018888 | 0.003272 | 0.005915 | 0.005676 | 0.042831 | 0.081489 | 0.017740 |
| 64 | −4 | 900 | baseline | 32 | 0.021856 | 0.003415 | 0.006457 | 0.005471 | 0.030584 | 0.063506 | 0.017914 |
| 64 | −4 | 900 | baseline | 64 | 0.021865 | 0.004411 | 0.008312 | 0.006662 | 0.017707 | 0.049797 | 0.014668 |
| 64 | −4 | 900 | baseline | 128 | 0.021879 | 0.004436 | 0.008399 | 0.006714 | 0.016489 | 0.035363 | 0.019316 |
| 64 | −4 | 900 | baseline | 256 | 0.022316 | 0.004857 | 0.009149 | 0.007331 | 0.012394 | 0.026349 | 0.020533 |
| 64 | −4 | 900 | nearest | 1 | 0.001716 | 0.001181 | 0.000389 | 0.001154 | 1.593365 | 0.042875 | 0.164985 |
| 64 | −4 | 900 | nearest | 2 | 0.002447 | 0.003034 | 0.005117 | 0.004255 | 0.173452 | 0.101433 | 0.025399 |
| 64 | −4 | 900 | nearest | 4 | 0.003286 | 0.003213 | 0.005071 | 0.004106 | 0.123392 | 0.075695 | 0.025553 |
| 64 | −4 | 900 | nearest | 8 | 0.004639 | 0.003355 | 0.005451 | 0.004104 | 0.078835 | 0.059922 | 0.023088 |
| 64 | −4 | 900 | nearest | 16 | 0.007926 | 0.003680 | 0.005904 | 0.004017 | 0.046454 | 0.051975 | 0.019240 |
| 64 | −4 | 900 | nearest | 32 | 0.010237 | 0.004016 | 0.006113 | 0.004297 | 0.034434 | 0.042105 | 0.020169 |
| 64 | −4 | 900 | nearest | 64 | 0.010410 | 0.004995 | 0.008303 | 0.005055 | 0.021498 | 0.034722 | 0.017808 |
| 64 | −4 | 900 | nearest | 128 | 0.010417 | 0.005141 | 0.008411 | 0.005138 | 0.016671 | 0.024847 | 0.019530 |
| 64 | −4 | 900 | nearest | 256 | 0.010498 | 0.005606 | 0.009353 | 0.005823 | 0.012625 | 0.018880 | 0.020917 |
| 64 | −4 | 3600 | baseline | 1 | 0.014515 | 0.004854 | 0.005388 | 0.011791 | 2.605142 | 0.176483 | 0.539499 |
| 64 | −4 | 3600 | baseline | 2 | 0.054973 | 0.011036 | 0.021067 | 0.022715 | 0.124185 | 0.374882 | 0.036370 |
| 64 | −4 | 3600 | baseline | 4 | 0.058895 | 0.011429 | 0.021209 | 0.020662 | 0.086268 | 0.270885 | 0.035731 |
| 64 | −4 | 3600 | baseline | 8 | 0.062534 | 0.011959 | 0.020929 | 0.019981 | 0.069561 | 0.197023 | 0.040744 |
| 64 | −4 | 3600 | baseline | 16 | 0.067414 | 0.012640 | 0.021339 | 0.019395 | 0.057610 | 0.145816 | 0.047722 |
| 64 | −4 | 3600 | baseline | 32 | 0.074712 | 0.012855 | 0.021997 | 0.019152 | 0.030102 | 0.109874 | 0.035264 |
| 64 | −4 | 3600 | baseline | 64 | 0.074916 | 0.013208 | 0.023517 | 0.020415 | 0.024203 | 0.079710 | 0.040097 |
| 64 | −4 | 3600 | baseline | 128 | 0.075362 | 0.015005 | 0.026468 | 0.022514 | 0.010561 | 0.059475 | 0.024743 |
| 64 | −4 | 3600 | baseline | 256 | 0.076936 | 0.015202 | 0.029217 | 0.022907 | 0.005618 | 0.043538 | 0.018616 |
| 64 | −4 | 3600 | nearest | 1 | 0.003595 | 0.004854 | 0.001046 | 0.003625 | 1.472107 | 0.063354 | 0.304859 |
| 64 | −4 | 3600 | nearest | 2 | 0.005115 | 0.012926 | 0.019691 | 0.014476 | 0.115897 | 0.178268 | 0.033943 |
| 64 | −4 | 3600 | nearest | 4 | 0.008028 | 0.013691 | 0.020308 | 0.014120 | 0.074356 | 0.135561 | 0.030797 |
| 64 | −4 | 3600 | nearest | 8 | 0.011125 | 0.014310 | 0.020213 | 0.013552 | 0.061060 | 0.101067 | 0.035765 |
| 64 | −4 | 3600 | nearest | 16 | 0.016578 | 0.014780 | 0.020320 | 0.013460 | 0.048919 | 0.078635 | 0.040522 |
| 64 | −4 | 3600 | nearest | 32 | 0.021223 | 0.014711 | 0.020136 | 0.013065 | 0.036549 | 0.059016 | 0.042816 |
| 64 | −4 | 3600 | nearest | 64 | 0.021229 | 0.015320 | 0.021389 | 0.014100 | 0.031015 | 0.043482 | 0.051382 |
| 64 | −4 | 3600 | nearest | 128 | 0.021524 | 0.017971 | 0.023914 | 0.015920 | 0.017351 | 0.033858 | 0.040653 |
| 64 | −4 | 3600 | nearest | 256 | 0.021920 | 0.020149 | 0.027081 | 0.018488 | 0.008994 | 0.026449 | 0.029800 |
| 64 | −4 | 5040 | baseline | 1 | 0.020688 | 0.007326 | 0.005419 | 0.013705 | 2.704529 | 0.192376 | 0.662697 |
| 64 | −4 | 5040 | baseline | 2 | 0.081177 | 0.016334 | 0.025464 | 0.027213 | 0.295783 | 0.433411 | 0.102497 |
| 64 | −4 | 5040 | baseline | 4 | 0.087802 | 0.016945 | 0.025637 | 0.023962 | 0.228868 | 0.314950 | 0.112160 |
| 64 | −4 | 5040 | baseline | 8 | 0.094250 | 0.017979 | 0.026359 | 0.024589 | 0.190064 | 0.235445 | 0.131725 |
| 64 | −4 | 5040 | baseline | 16 | 0.109538 | 0.020154 | 0.029503 | 0.025823 | 0.143820 | 0.188768 | 0.140962 |
| 64 | −4 | 5040 | baseline | 32 | 0.121894 | 0.021189 | 0.029953 | 0.025273 | 0.127335 | 0.143069 | 0.176500 |
| 64 | −4 | 5040 | baseline | 64 | 0.121905 | 0.021229 | 0.029976 | 0.025328 | 0.127045 | 0.101231 | 0.249041 |
| 64 | −4 | 5040 | baseline | 128 | 0.138033 | 0.029866 | 0.055558 | 0.044837 | 0.055797 | 0.096779 | 0.154680 |
| 64 | −4 | 5040 | baseline | 256 | 0.152408 | 0.034646 | 0.076463 | 0.059980 | 0.000049 | 0.082514 | 0.000193 |
| 64 | −4 | 5040 | nearest | 1 | 0.004406 | 0.007326 | 0.001182 | 0.005823 | 1.365595 | 0.076472 | 0.334615 |
| 64 | −4 | 5040 | nearest | 2 | 0.005984 | 0.017497 | 0.024878 | 0.018311 | 0.192341 | 0.192396 | 0.066651 |
| 64 | −4 | 5040 | nearest | 4 | 0.009852 | 0.019005 | 0.026500 | 0.018941 | 0.116344 | 0.151607 | 0.057016 |
| 64 | −4 | 5040 | nearest | 8 | 0.013532 | 0.020527 | 0.027432 | 0.019527 | 0.093834 | 0.116900 | 0.065032 |
| 64 | −4 | 5040 | nearest | 16 | 0.019149 | 0.025110 | 0.034641 | 0.022918 | 0.056535 | 0.103882 | 0.055412 |
| 64 | −4 | 5040 | nearest | 32 | 0.024919 | 0.024434 | 0.036211 | 0.021670 | 0.059497 | 0.077364 | 0.082469 |
| 64 | −4 | 5040 | nearest | 64 | 0.024919 | 0.024465 | 0.036266 | 0.021699 | 0.059216 | 0.054763 | 0.116078 |
| 64 | −4 | 5040 | nearest | 128 | 0.024921 | 0.030652 | 0.056464 | 0.031643 | 0.022028 | 0.051829 | 0.061066 |
| 64 | −4 | 5040 | nearest | 256 | 0.026196 | 0.034878 | 0.066252 | 0.037778 | 0.000051 | 0.042113 | 0.000199 |
| 64 | +12 | 450 | baseline | 1 | 0.000668 | 0.000587 | 0.000679 | 0.001503 | 1.940179 | 0.046945 | 0.142055 |
| 64 | +12 | 450 | baseline | 2 | 0.002936 | 0.001210 | 0.002612 | 0.003023 | 0.224968 | 0.094457 | 0.023294 |
| 64 | +12 | 450 | baseline | 4 | 0.003867 | 0.001343 | 0.002620 | 0.002800 | 0.138815 | 0.072591 | 0.020327 |
| 64 | +12 | 450 | baseline | 8 | 0.004702 | 0.001435 | 0.002661 | 0.002741 | 0.100674 | 0.055720 | 0.020849 |
| 64 | +12 | 450 | baseline | 16 | 0.006012 | 0.001616 | 0.002866 | 0.002757 | 0.069978 | 0.045248 | 0.020494 |
| 64 | +12 | 450 | baseline | 32 | 0.007176 | 0.001890 | 0.003151 | 0.003064 | 0.051136 | 0.036893 | 0.021179 |
| 64 | +12 | 450 | baseline | 64 | 0.007263 | 0.002242 | 0.003912 | 0.003529 | 0.039085 | 0.028930 | 0.022894 |
| 64 | +12 | 450 | baseline | 128 | 0.007674 | 0.003242 | 0.005728 | 0.004768 | 0.027571 | 0.025848 | 0.022839 |
| 64 | +12 | 450 | baseline | 256 | 0.007708 | 0.003413 | 0.006206 | 0.004940 | 0.010385 | 0.019008 | 0.012165 |
| 64 | +12 | 450 | nearest | 1 | 0.000825 | 0.000587 | 0.000248 | 0.000716 | 1.556222 | 0.032463 | 0.113942 |
| 64 | +12 | 450 | nearest | 2 | 0.001199 | 0.001420 | 0.002491 | 0.002164 | 0.213630 | 0.070246 | 0.022120 |
| 64 | +12 | 450 | nearest | 4 | 0.001735 | 0.001556 | 0.002599 | 0.002151 | 0.134392 | 0.054911 | 0.019680 |
| 64 | +12 | 450 | nearest | 8 | 0.002389 | 0.001655 | 0.002662 | 0.002150 | 0.098875 | 0.042769 | 0.020476 |
| 64 | +12 | 450 | nearest | 16 | 0.003693 | 0.001827 | 0.002799 | 0.002179 | 0.069983 | 0.035843 | 0.020496 |
| 64 | +12 | 450 | nearest | 32 | 0.005310 | 0.001953 | 0.003182 | 0.002259 | 0.050970 | 0.030673 | 0.021111 |
| 64 | +12 | 450 | nearest | 64 | 0.005328 | 0.002280 | 0.003912 | 0.002744 | 0.038956 | 0.024354 | 0.022818 |
| 64 | +12 | 450 | nearest | 128 | 0.005630 | 0.003422 | 0.005837 | 0.003749 | 0.027525 | 0.022500 | 0.022800 |
| 64 | +12 | 450 | nearest | 256 | 0.005633 | 0.003644 | 0.006246 | 0.003919 | 0.010384 | 0.016596 | 0.012165 |
| 64 | +12 | 2310 | baseline | 1 | 0.005207 | 0.003987 | 0.002189 | 0.006155 | 1.976959 | 0.105724 | 0.327953 |
| 64 | +12 | 2310 | baseline | 2 | 0.020854 | 0.007740 | 0.012230 | 0.012771 | 0.104232 | 0.228452 | 0.024453 |
| 64 | +12 | 2310 | baseline | 4 | 0.023041 | 0.008343 | 0.011809 | 0.012015 | 0.054930 | 0.166400 | 0.018224 |
| 64 | +12 | 2310 | baseline | 8 | 0.025936 | 0.008868 | 0.011942 | 0.011844 | 0.026515 | 0.124871 | 0.012441 |
| 64 | +12 | 2310 | baseline | 16 | 0.028304 | 0.008783 | 0.012009 | 0.011192 | 0.022673 | 0.090856 | 0.015045 |
| 64 | +12 | 2310 | baseline | 32 | 0.035722 | 0.009955 | 0.013323 | 0.011729 | 0.010043 | 0.075371 | 0.009424 |
| 64 | +12 | 2310 | baseline | 64 | 0.035727 | 0.010158 | 0.013642 | 0.011974 | 0.007832 | 0.053878 | 0.010394 |
| 64 | +12 | 2310 | baseline | 128 | 0.035727 | 0.010337 | 0.014011 | 0.012184 | 0.006666 | 0.038501 | 0.012510 |
| 64 | +12 | 2310 | baseline | 256 | 0.036362 | 0.011204 | 0.016548 | 0.013707 | 0.000164 | 0.029320 | 0.000436 |
| 64 | +12 | 2310 | nearest | 1 | 0.002158 | 0.003987 | 0.000581 | 0.003333 | 1.295691 | 0.060636 | 0.214939 |
| 64 | +12 | 2310 | nearest | 2 | 0.003253 | 0.008596 | 0.011741 | 0.009409 | 0.087707 | 0.140660 | 0.020576 |
| 64 | +12 | 2310 | nearest | 4 | 0.004519 | 0.009016 | 0.012136 | 0.009316 | 0.048849 | 0.105451 | 0.016207 |
| 64 | +12 | 2310 | nearest | 8 | 0.006313 | 0.009442 | 0.012476 | 0.009589 | 0.026698 | 0.080605 | 0.012527 |
| 64 | +12 | 2310 | nearest | 16 | 0.009041 | 0.009364 | 0.012483 | 0.009253 | 0.023122 | 0.060494 | 0.015343 |
| 64 | +12 | 2310 | nearest | 32 | 0.015400 | 0.010483 | 0.014420 | 0.009456 | 0.010270 | 0.053025 | 0.009637 |
| 64 | +12 | 2310 | nearest | 64 | 0.015414 | 0.010692 | 0.014572 | 0.009865 | 0.007981 | 0.038085 | 0.010592 |
| 64 | +12 | 2310 | nearest | 128 | 0.015437 | 0.010916 | 0.014895 | 0.010062 | 0.006793 | 0.027339 | 0.012750 |
| 64 | +12 | 2310 | nearest | 256 | 0.015723 | 0.011836 | 0.017766 | 0.011662 | 0.000165 | 0.021471 | 0.000438 |
| 64 | +12 | 3150 | baseline | 1 | 0.006832 | 0.004826 | 0.003657 | 0.008828 | 1.917604 | 0.124633 | 0.371468 |
| 64 | +12 | 3150 | baseline | 2 | 0.026686 | 0.010252 | 0.017058 | 0.017169 | 0.166762 | 0.259772 | 0.045685 |
| 64 | +12 | 3150 | baseline | 4 | 0.029253 | 0.011214 | 0.016731 | 0.016335 | 0.110057 | 0.189801 | 0.042639 |
| 64 | +12 | 3150 | baseline | 8 | 0.031193 | 0.011472 | 0.016778 | 0.016259 | 0.100861 | 0.138166 | 0.055263 |
| 64 | +12 | 3150 | baseline | 16 | 0.039774 | 0.011585 | 0.016811 | 0.015017 | 0.076517 | 0.107355 | 0.059290 |
| 64 | +12 | 3150 | baseline | 32 | 0.042675 | 0.011840 | 0.017100 | 0.014957 | 0.072195 | 0.079002 | 0.079113 |
| 64 | +12 | 3150 | baseline | 64 | 0.042675 | 0.011840 | 0.017100 | 0.014957 | 0.072182 | 0.055863 | 0.111862 |
| 64 | +12 | 3150 | baseline | 128 | 0.043317 | 0.016446 | 0.030995 | 0.024144 | 0.030501 | 0.052428 | 0.066846 |
| 64 | +12 | 3150 | baseline | 256 | 0.050011 | 0.021821 | 0.041555 | 0.030592 | 0.000468 | 0.046453 | 0.001451 |
| 64 | +12 | 3150 | nearest | 1 | 0.002508 | 0.004826 | 0.000808 | 0.003841 | 1.338083 | 0.061858 | 0.259207 |
| 64 | +12 | 3150 | nearest | 2 | 0.003629 | 0.011695 | 0.016561 | 0.012337 | 0.126465 | 0.161420 | 0.034646 |
| 64 | +12 | 3150 | nearest | 4 | 0.005023 | 0.012425 | 0.017245 | 0.012318 | 0.076374 | 0.121340 | 0.029589 |
| 64 | +12 | 3150 | nearest | 8 | 0.006211 | 0.012929 | 0.017568 | 0.012653 | 0.067539 | 0.090091 | 0.037005 |
| 64 | +12 | 3150 | nearest | 16 | 0.012739 | 0.013371 | 0.017201 | 0.012291 | 0.058934 | 0.071759 | 0.045665 |
| 64 | +12 | 3150 | nearest | 32 | 0.015605 | 0.013644 | 0.017194 | 0.012338 | 0.055252 | 0.053641 | 0.060546 |
| 64 | +12 | 3150 | nearest | 64 | 0.015605 | 0.013644 | 0.017195 | 0.012339 | 0.055239 | 0.037931 | 0.085605 |
| 64 | +12 | 3150 | nearest | 128 | 0.015892 | 0.018562 | 0.027329 | 0.016873 | 0.022633 | 0.035890 | 0.049602 |
| 64 | +12 | 3150 | nearest | 256 | 0.016156 | 0.021771 | 0.038242 | 0.023703 | 0.000447 | 0.032223 | 0.001385 |
| 80 | −3 | 900 | baseline | 1 | 0.003864 | 0.000854 | 0.001102 | 0.002556 | 3.625065 | 0.101114 | 0.300286 |
| 80 | −3 | 900 | baseline | 2 | 0.012945 | 0.001916 | 0.004279 | 0.004952 | 0.345241 | 0.205657 | 0.040444 |
| 80 | −3 | 900 | baseline | 4 | 0.014549 | 0.002080 | 0.004193 | 0.004525 | 0.243614 | 0.152998 | 0.040360 |
| 80 | −3 | 900 | baseline | 8 | 0.016598 | 0.002240 | 0.004398 | 0.004450 | 0.148703 | 0.118165 | 0.034840 |
| 80 | −3 | 900 | baseline | 16 | 0.019455 | 0.002320 | 0.004329 | 0.004356 | 0.106740 | 0.091929 | 0.035368 |
| 80 | −3 | 900 | baseline | 32 | 0.023092 | 0.002802 | 0.005373 | 0.004878 | 0.070601 | 0.077134 | 0.033083 |
| 80 | −3 | 900 | baseline | 64 | 0.025077 | 0.003436 | 0.006845 | 0.005863 | 0.042071 | 0.062203 | 0.027880 |
| 80 | −3 | 900 | baseline | 128 | 0.029273 | 0.003772 | 0.007579 | 0.006342 | 0.013058 | 0.050114 | 0.012238 |
| 80 | −3 | 900 | baseline | 256 | 0.030359 | 0.003775 | 0.007587 | 0.006348 | 0.010434 | 0.036268 | 0.013828 |
| 80 | −3 | 900 | nearest | 1 | 0.002997 | 0.000854 | 0.000332 | 0.001018 | 2.844730 | 0.062785 | 0.235646 |
| 80 | −3 | 900 | nearest | 2 | 0.007214 | 0.002306 | 0.004161 | 0.003354 | 0.324800 | 0.145411 | 0.038050 |
| 80 | −3 | 900 | nearest | 4 | 0.008340 | 0.002432 | 0.004174 | 0.003250 | 0.234121 | 0.109832 | 0.038787 |
| 80 | −3 | 900 | nearest | 8 | 0.010308 | 0.002695 | 0.004366 | 0.003315 | 0.142240 | 0.088280 | 0.033326 |
| 80 | −3 | 900 | nearest | 16 | 0.012980 | 0.002701 | 0.004367 | 0.003212 | 0.106672 | 0.070201 | 0.035345 |
| 80 | −3 | 900 | nearest | 32 | 0.016063 | 0.003144 | 0.005586 | 0.003567 | 0.070589 | 0.060523 | 0.033078 |
| 80 | −3 | 900 | nearest | 64 | 0.017798 | 0.003937 | 0.006750 | 0.004466 | 0.042042 | 0.049725 | 0.027860 |
| 80 | −3 | 900 | nearest | 128 | 0.021740 | 0.004360 | 0.007534 | 0.004893 | 0.013082 | 0.041109 | 0.012260 |
| 80 | −3 | 900 | nearest | 256 | 0.022781 | 0.004363 | 0.007543 | 0.004899 | 0.010426 | 0.029868 | 0.013819 |
| 80 | −3 | 3600 | baseline | 1 | 0.015656 | 0.003542 | 0.004525 | 0.010010 | 3.612041 | 0.203618 | 0.598414 |
| 80 | −3 | 3600 | baseline | 2 | 0.055623 | 0.008618 | 0.016579 | 0.017396 | 0.257079 | 0.419197 | 0.060232 |
| 80 | −3 | 3600 | baseline | 4 | 0.059396 | 0.009113 | 0.016084 | 0.016521 | 0.167889 | 0.305165 | 0.055629 |
| 80 | −3 | 3600 | baseline | 8 | 0.063987 | 0.009416 | 0.016886 | 0.016619 | 0.122558 | 0.228147 | 0.057430 |
| 80 | −3 | 3600 | baseline | 16 | 0.068964 | 0.009904 | 0.017671 | 0.017223 | 0.093232 | 0.171668 | 0.061783 |
| 80 | −3 | 3600 | baseline | 32 | 0.080301 | 0.010900 | 0.019210 | 0.017293 | 0.043969 | 0.136264 | 0.041207 |
| 80 | −3 | 3600 | baseline | 64 | 0.086450 | 0.012179 | 0.022051 | 0.020021 | 0.023467 | 0.106160 | 0.031103 |
| 80 | −3 | 3600 | baseline | 128 | 0.087064 | 0.012297 | 0.022372 | 0.020249 | 0.021328 | 0.075749 | 0.039976 |
| 80 | −3 | 3600 | baseline | 256 | 0.087113 | 0.012305 | 0.022401 | 0.020269 | 0.021015 | 0.053603 | 0.055705 |
| 80 | −3 | 3600 | nearest | 1 | 0.008097 | 0.003542 | 0.000858 | 0.003481 | 2.658301 | 0.096449 | 0.440406 |
| 80 | −3 | 3600 | nearest | 2 | 0.024353 | 0.010404 | 0.015821 | 0.011541 | 0.226518 | 0.265134 | 0.053072 |
| 80 | −3 | 3600 | nearest | 4 | 0.027141 | 0.010789 | 0.015869 | 0.011557 | 0.147440 | 0.197246 | 0.048853 |
| 80 | −3 | 3600 | nearest | 8 | 0.030075 | 0.011400 | 0.017088 | 0.011825 | 0.114263 | 0.150212 | 0.053543 |
| 80 | −3 | 3600 | nearest | 16 | 0.034310 | 0.011879 | 0.018356 | 0.012665 | 0.085708 | 0.116510 | 0.056798 |
| 80 | −3 | 3600 | nearest | 32 | 0.043008 | 0.012476 | 0.019195 | 0.013030 | 0.048176 | 0.093588 | 0.045150 |
| 80 | −3 | 3600 | nearest | 64 | 0.047790 | 0.014764 | 0.023936 | 0.015629 | 0.026281 | 0.077050 | 0.034833 |
| 80 | −3 | 3600 | nearest | 128 | 0.048423 | 0.014901 | 0.024305 | 0.015812 | 0.024093 | 0.055187 | 0.045160 |
| 80 | −3 | 3600 | nearest | 256 | 0.048467 | 0.015080 | 0.024667 | 0.016000 | 0.023105 | 0.039315 | 0.061247 |
| 80 | −3 | 5040 | baseline | 1 | 0.022507 | 0.005686 | 0.004849 | 0.011857 | 3.725440 | 0.229044 | 0.730282 |
| 80 | −3 | 5040 | baseline | 2 | 0.085962 | 0.012825 | 0.022737 | 0.022479 | 0.140045 | 0.519450 | 0.038824 |
| 80 | −3 | 5040 | baseline | 4 | 0.089928 | 0.013687 | 0.023246 | 0.021813 | 0.073534 | 0.379222 | 0.028829 |
| 80 | −3 | 5040 | baseline | 8 | 0.093299 | 0.013861 | 0.022626 | 0.020904 | 0.064078 | 0.271785 | 0.035528 |
| 80 | −3 | 5040 | baseline | 16 | 0.101974 | 0.013986 | 0.022085 | 0.019839 | 0.040477 | 0.201356 | 0.031738 |
| 80 | −3 | 5040 | baseline | 32 | 0.106782 | 0.014613 | 0.022828 | 0.020121 | 0.020953 | 0.148206 | 0.023234 |
| 80 | −3 | 5040 | baseline | 64 | 0.107448 | 0.014867 | 0.023388 | 0.020497 | 0.016583 | 0.105982 | 0.026005 |
| 80 | −3 | 5040 | baseline | 128 | 0.107522 | 0.015619 | 0.024254 | 0.021164 | 0.013738 | 0.076003 | 0.030468 |
| 80 | −3 | 5040 | baseline | 256 | 0.107727 | 0.015619 | 0.024255 | 0.021165 | 0.013483 | 0.053809 | 0.042289 |
| 80 | −3 | 5040 | nearest | 1 | 0.011222 | 0.005686 | 0.001132 | 0.005104 | 2.477815 | 0.118063 | 0.485715 |
| 80 | −3 | 5040 | nearest | 2 | 0.034237 | 0.015248 | 0.021650 | 0.016476 | 0.126559 | 0.316030 | 0.035085 |
| 80 | −3 | 5040 | nearest | 4 | 0.036995 | 0.015850 | 0.022884 | 0.016698 | 0.071527 | 0.235755 | 0.028042 |
| 80 | −3 | 5040 | nearest | 8 | 0.039325 | 0.016042 | 0.022685 | 0.016404 | 0.063751 | 0.170361 | 0.035347 |
| 80 | −3 | 5040 | nearest | 16 | 0.047556 | 0.016228 | 0.022281 | 0.016008 | 0.040471 | 0.130178 | 0.031734 |
| 80 | −3 | 5040 | nearest | 32 | 0.051959 | 0.016767 | 0.023209 | 0.016486 | 0.021429 | 0.097775 | 0.023763 |
| 80 | −3 | 5040 | nearest | 64 | 0.052566 | 0.017053 | 0.023737 | 0.016814 | 0.017032 | 0.070252 | 0.026710 |
| 80 | −3 | 5040 | nearest | 128 | 0.052638 | 0.017622 | 0.024879 | 0.017386 | 0.014177 | 0.050738 | 0.031440 |
| 80 | −3 | 5040 | nearest | 256 | 0.052848 | 0.017622 | 0.024880 | 0.017388 | 0.013916 | 0.035945 | 0.043648 |
| 80 | −4 | 900 | baseline | 1 | 0.002904 | 0.000854 | 0.001102 | 0.002556 | 3.225457 | 0.089516 | 0.267184 |
| 80 | −4 | 900 | baseline | 2 | 0.010108 | 0.001847 | 0.004300 | 0.005264 | 0.284621 | 0.183685 | 0.033343 |
| 80 | −4 | 900 | baseline | 4 | 0.011447 | 0.001986 | 0.004323 | 0.004793 | 0.187563 | 0.136109 | 0.031074 |
| 80 | −4 | 900 | baseline | 8 | 0.012954 | 0.002176 | 0.004558 | 0.004951 | 0.113440 | 0.105165 | 0.026578 |
| 80 | −4 | 900 | baseline | 16 | 0.015269 | 0.002471 | 0.005194 | 0.004937 | 0.074631 | 0.084117 | 0.024728 |
| 80 | −4 | 900 | baseline | 32 | 0.018377 | 0.002755 | 0.005741 | 0.005188 | 0.040915 | 0.068420 | 0.019172 |
| 80 | −4 | 900 | baseline | 64 | 0.018419 | 0.002940 | 0.006101 | 0.005393 | 0.034628 | 0.049575 | 0.022948 |
| 80 | −4 | 900 | baseline | 128 | 0.018658 | 0.003058 | 0.006598 | 0.005727 | 0.027765 | 0.036323 | 0.026021 |
| 80 | −4 | 900 | baseline | 256 | 0.021473 | 0.004334 | 0.010788 | 0.008269 | 0.008018 | 0.033850 | 0.010627 |
| 80 | −4 | 900 | nearest | 1 | 0.001383 | 0.000854 | 0.000342 | 0.001030 | 1.994273 | 0.043563 | 0.165198 |
| 80 | −4 | 900 | nearest | 2 | 0.001901 | 0.002234 | 0.003984 | 0.003578 | 0.250616 | 0.099842 | 0.029359 |
| 80 | −4 | 900 | nearest | 4 | 0.002813 | 0.002441 | 0.004057 | 0.003444 | 0.166486 | 0.076991 | 0.027582 |
| 80 | −4 | 900 | nearest | 8 | 0.003980 | 0.002598 | 0.004545 | 0.003641 | 0.102950 | 0.063010 | 0.024121 |
| 80 | −4 | 900 | nearest | 16 | 0.005916 | 0.002940 | 0.005075 | 0.003785 | 0.070569 | 0.053463 | 0.023383 |
| 80 | −4 | 900 | nearest | 32 | 0.008805 | 0.003326 | 0.005491 | 0.004265 | 0.039278 | 0.046709 | 0.018405 |
| 80 | −4 | 900 | nearest | 64 | 0.008807 | 0.003508 | 0.005900 | 0.004461 | 0.032973 | 0.034217 | 0.021851 |
| 80 | −4 | 900 | nearest | 128 | 0.008841 | 0.003658 | 0.006335 | 0.004690 | 0.027134 | 0.025101 | 0.025429 |
| 80 | −4 | 900 | nearest | 256 | 0.009226 | 0.005942 | 0.010597 | 0.007927 | 0.008021 | 0.025420 | 0.010631 |
| 80 | −4 | 3600 | baseline | 1 | 0.011864 | 0.003542 | 0.004525 | 0.010010 | 3.211197 | 0.180728 | 0.532005 |
| 80 | −4 | 3600 | baseline | 2 | 0.044073 | 0.008400 | 0.016758 | 0.018869 | 0.200408 | 0.376022 | 0.046955 |
| 80 | −4 | 3600 | baseline | 4 | 0.047491 | 0.008938 | 0.016388 | 0.017220 | 0.139007 | 0.271731 | 0.046059 |
| 80 | −4 | 3600 | baseline | 8 | 0.051035 | 0.009636 | 0.016589 | 0.017290 | 0.094870 | 0.201777 | 0.044455 |
| 80 | −4 | 3600 | baseline | 16 | 0.052875 | 0.009707 | 0.016706 | 0.017020 | 0.088230 | 0.145331 | 0.058469 |
| 80 | −4 | 3600 | baseline | 32 | 0.063926 | 0.012411 | 0.021753 | 0.018815 | 0.042606 | 0.124742 | 0.039930 |
| 80 | −4 | 3600 | baseline | 64 | 0.068218 | 0.015297 | 0.030014 | 0.025854 | 0.007921 | 0.105165 | 0.010499 |
| 80 | −4 | 3600 | baseline | 128 | 0.068438 | 0.015472 | 0.030441 | 0.026102 | 0.005484 | 0.074933 | 0.010278 |
| 80 | −4 | 3600 | baseline | 256 | 0.068438 | 0.015472 | 0.030441 | 0.026102 | 0.005484 | 0.052986 | 0.014536 |
| 80 | −4 | 3600 | nearest | 1 | 0.003009 | 0.003542 | 0.000878 | 0.003427 | 1.827285 | 0.065526 | 0.302730 |
| 80 | −4 | 3600 | nearest | 2 | 0.004298 | 0.010132 | 0.015882 | 0.012066 | 0.158095 | 0.180873 | 0.037041 |
| 80 | −4 | 3600 | nearest | 4 | 0.006429 | 0.010583 | 0.016106 | 0.011965 | 0.111532 | 0.136064 | 0.036955 |
| 80 | −4 | 3600 | nearest | 8 | 0.009267 | 0.011173 | 0.016368 | 0.012009 | 0.079561 | 0.104177 | 0.037282 |
| 80 | −4 | 3600 | nearest | 16 | 0.010390 | 0.011317 | 0.016829 | 0.012081 | 0.072562 | 0.076381 | 0.048086 |
| 80 | −4 | 3600 | nearest | 32 | 0.018514 | 0.014370 | 0.021457 | 0.013737 | 0.038081 | 0.072641 | 0.035688 |
| 80 | −4 | 3600 | nearest | 64 | 0.019019 | 0.018065 | 0.030269 | 0.018318 | 0.007928 | 0.064639 | 0.010508 |
| 80 | −4 | 3600 | nearest | 128 | 0.019081 | 0.018352 | 0.030697 | 0.018625 | 0.005478 | 0.046285 | 0.010267 |
| 80 | −4 | 3600 | nearest | 256 | 0.019081 | 0.018352 | 0.030697 | 0.018625 | 0.005478 | 0.032729 | 0.014520 |
| 80 | −4 | 5040 | baseline | 1 | 0.017442 | 0.005686 | 0.004849 | 0.011857 | 3.316378 | 0.203209 | 0.650095 |
| 80 | −4 | 5040 | baseline | 2 | 0.069746 | 0.012870 | 0.022375 | 0.023836 | 0.109407 | 0.464708 | 0.030330 |
| 80 | −4 | 5040 | baseline | 4 | 0.074066 | 0.013255 | 0.021744 | 0.021489 | 0.080545 | 0.333002 | 0.031578 |
| 80 | −4 | 5040 | baseline | 8 | 0.076476 | 0.014009 | 0.022500 | 0.021860 | 0.051463 | 0.243207 | 0.028533 |
| 80 | −4 | 5040 | baseline | 16 | 0.080678 | 0.014495 | 0.022803 | 0.021779 | 0.030731 | 0.178235 | 0.024096 |
| 80 | −4 | 5040 | baseline | 32 | 0.085903 | 0.014889 | 0.023202 | 0.021692 | 0.021703 | 0.131379 | 0.024066 |
| 80 | −4 | 5040 | baseline | 64 | 0.085953 | 0.015079 | 0.023312 | 0.021955 | 0.020298 | 0.093291 | 0.031831 |
| 80 | −4 | 5040 | baseline | 128 | 0.088913 | 0.018899 | 0.026969 | 0.025001 | 0.004140 | 0.072047 | 0.009181 |
| 80 | −4 | 5040 | baseline | 256 | 0.089114 | 0.019115 | 0.027528 | 0.025432 | 0.000257 | 0.051393 | 0.000805 |
| 80 | −4 | 5040 | nearest | 1 | 0.003712 | 0.005686 | 0.001102 | 0.005170 | 1.690015 | 0.079938 | 0.331286 |
| 80 | −4 | 5040 | nearest | 2 | 0.005535 | 0.014521 | 0.021686 | 0.016595 | 0.107256 | 0.210434 | 0.029734 |
| 80 | −4 | 5040 | nearest | 4 | 0.007497 | 0.014845 | 0.021965 | 0.016242 | 0.080631 | 0.154441 | 0.031611 |
| 80 | −4 | 5040 | nearest | 8 | 0.009721 | 0.015595 | 0.023494 | 0.016921 | 0.051613 | 0.118551 | 0.028616 |
| 80 | −4 | 5040 | nearest | 16 | 0.014069 | 0.016275 | 0.023449 | 0.016938 | 0.030993 | 0.090206 | 0.024302 |
| 80 | −4 | 5040 | nearest | 32 | 0.018613 | 0.016795 | 0.023791 | 0.017177 | 0.021536 | 0.068876 | 0.023881 |
| 80 | −4 | 5040 | nearest | 64 | 0.018614 | 0.016942 | 0.024052 | 0.017317 | 0.020170 | 0.049052 | 0.031631 |
| 80 | −4 | 5040 | nearest | 128 | 0.018621 | 0.020065 | 0.029492 | 0.022306 | 0.004075 | 0.040799 | 0.009037 |
| 80 | −4 | 5040 | nearest | 256 | 0.018715 | 0.020326 | 0.030050 | 0.022677 | 0.000264 | 0.029259 | 0.000826 |
| 80 | +12 | 450 | baseline | 1 | 0.000547 | 0.000443 | 0.000560 | 0.001249 | 2.404730 | 0.047776 | 0.140854 |
| 80 | +12 | 450 | baseline | 2 | 0.002303 | 0.000904 | 0.002095 | 0.002524 | 0.274291 | 0.094472 | 0.022721 |
| 80 | +12 | 450 | baseline | 4 | 0.003002 | 0.001029 | 0.002119 | 0.002377 | 0.164053 | 0.072796 | 0.019218 |
| 80 | +12 | 450 | baseline | 8 | 0.003847 | 0.001102 | 0.002168 | 0.002264 | 0.117162 | 0.056620 | 0.019410 |
| 80 | +12 | 450 | baseline | 16 | 0.004634 | 0.001179 | 0.002252 | 0.002250 | 0.094079 | 0.044026 | 0.022042 |
| 80 | +12 | 450 | baseline | 32 | 0.006182 | 0.001381 | 0.003014 | 0.002658 | 0.049130 | 0.039942 | 0.016279 |
| 80 | +12 | 450 | baseline | 64 | 0.006186 | 0.001496 | 0.003229 | 0.002843 | 0.040276 | 0.029352 | 0.018873 |
| 80 | +12 | 450 | baseline | 128 | 0.006209 | 0.001548 | 0.003410 | 0.002916 | 0.036372 | 0.021251 | 0.024103 |
| 80 | +12 | 450 | baseline | 256 | 0.006541 | 0.001820 | 0.004027 | 0.003196 | 0.022106 | 0.016629 | 0.020718 |
| 80 | +12 | 450 | nearest | 1 | 0.000664 | 0.000443 | 0.000208 | 0.000581 | 1.938755 | 0.032368 | 0.113560 |
| 80 | +12 | 450 | nearest | 2 | 0.000911 | 0.001090 | 0.001992 | 0.001821 | 0.250972 | 0.070176 | 0.020790 |
| 80 | +12 | 450 | nearest | 4 | 0.001312 | 0.001157 | 0.002102 | 0.001767 | 0.158874 | 0.054102 | 0.018612 |
| 80 | +12 | 450 | nearest | 8 | 0.002057 | 0.001280 | 0.002134 | 0.001725 | 0.114875 | 0.043438 | 0.019031 |
| 80 | +12 | 450 | nearest | 16 | 0.002791 | 0.001332 | 0.002274 | 0.001696 | 0.094057 | 0.034541 | 0.022037 |
| 80 | +12 | 450 | nearest | 32 | 0.004285 | 0.001657 | 0.002839 | 0.002130 | 0.049272 | 0.032928 | 0.016326 |
| 80 | +12 | 450 | nearest | 64 | 0.004288 | 0.001742 | 0.003063 | 0.002327 | 0.040371 | 0.024369 | 0.018918 |
| 80 | +12 | 450 | nearest | 128 | 0.004292 | 0.001800 | 0.003205 | 0.002447 | 0.036466 | 0.017723 | 0.024166 |
| 80 | +12 | 450 | nearest | 256 | 0.004304 | 0.002090 | 0.003978 | 0.002846 | 0.022040 | 0.014103 | 0.020655 |
| 80 | +12 | 2310 | baseline | 1 | 0.004110 | 0.003037 | 0.001761 | 0.004852 | 2.502443 | 0.103682 | 0.332099 |
| 80 | +12 | 2310 | baseline | 2 | 0.016995 | 0.005996 | 0.009605 | 0.010455 | 0.173115 | 0.229380 | 0.032490 |
| 80 | +12 | 2310 | baseline | 4 | 0.019008 | 0.006413 | 0.009408 | 0.009575 | 0.113627 | 0.167296 | 0.030159 |
| 80 | +12 | 2310 | baseline | 8 | 0.020849 | 0.006636 | 0.010216 | 0.009682 | 0.069179 | 0.126233 | 0.025967 |
| 80 | +12 | 2310 | baseline | 16 | 0.024348 | 0.007009 | 0.011068 | 0.009803 | 0.044756 | 0.098386 | 0.023758 |
| 80 | +12 | 2310 | baseline | 32 | 0.026563 | 0.007197 | 0.011357 | 0.009770 | 0.039399 | 0.073114 | 0.029578 |
| 80 | +12 | 2310 | baseline | 64 | 0.026585 | 0.007406 | 0.012118 | 0.010178 | 0.032404 | 0.053018 | 0.034403 |
| 80 | +12 | 2310 | baseline | 128 | 0.026585 | 0.008262 | 0.013875 | 0.011183 | 0.026829 | 0.039899 | 0.040283 |
| 80 | +12 | 2310 | baseline | 256 | 0.030377 | 0.010699 | 0.019110 | 0.013703 | 0.010069 | 0.034798 | 0.021379 |
| 80 | +12 | 2310 | nearest | 1 | 0.001726 | 0.003037 | 0.000561 | 0.002706 | 1.632081 | 0.060512 | 0.216594 |
| 80 | +12 | 2310 | nearest | 2 | 0.002438 | 0.006503 | 0.009488 | 0.007881 | 0.144322 | 0.140183 | 0.027086 |
| 80 | +12 | 2310 | nearest | 4 | 0.003741 | 0.006829 | 0.009573 | 0.007737 | 0.097999 | 0.105040 | 0.026011 |
| 80 | +12 | 2310 | nearest | 8 | 0.004768 | 0.007398 | 0.010509 | 0.008241 | 0.054735 | 0.082362 | 0.020545 |
| 80 | +12 | 2310 | nearest | 16 | 0.007605 | 0.008106 | 0.012148 | 0.008729 | 0.034500 | 0.068926 | 0.018314 |
| 80 | +12 | 2310 | nearest | 32 | 0.009544 | 0.008315 | 0.012299 | 0.008839 | 0.029391 | 0.051945 | 0.022065 |
| 80 | +12 | 2310 | nearest | 64 | 0.009609 | 0.008627 | 0.013023 | 0.009413 | 0.022251 | 0.038309 | 0.023623 |
| 80 | +12 | 2310 | nearest | 128 | 0.009721 | 0.009694 | 0.014563 | 0.010353 | 0.016574 | 0.029526 | 0.024885 |
| 80 | +12 | 2310 | nearest | 256 | 0.009890 | 0.012303 | 0.018260 | 0.013017 | 0.005235 | 0.025182 | 0.011115 |
| 80 | +12 | 3150 | baseline | 1 | 0.005308 | 0.003520 | 0.002979 | 0.007368 | 2.425396 | 0.123734 | 0.375868 |
| 80 | +12 | 3150 | baseline | 2 | 0.021888 | 0.007784 | 0.013647 | 0.014164 | 0.188377 | 0.262289 | 0.041285 |
| 80 | +12 | 3150 | baseline | 4 | 0.023693 | 0.008276 | 0.013339 | 0.013601 | 0.142361 | 0.190060 | 0.044124 |
| 80 | +12 | 3150 | baseline | 8 | 0.025707 | 0.008571 | 0.013194 | 0.013150 | 0.111185 | 0.138302 | 0.048735 |
| 80 | +12 | 3150 | baseline | 16 | 0.032165 | 0.008891 | 0.013842 | 0.013378 | 0.077894 | 0.110141 | 0.048286 |
| 80 | +12 | 3150 | baseline | 32 | 0.034356 | 0.009413 | 0.014795 | 0.013694 | 0.066859 | 0.082424 | 0.058612 |
| 80 | +12 | 3150 | baseline | 64 | 0.034581 | 0.010807 | 0.017798 | 0.015331 | 0.045444 | 0.063332 | 0.056340 |
| 80 | +12 | 3150 | baseline | 128 | 0.034582 | 0.010811 | 0.017812 | 0.015341 | 0.045244 | 0.044799 | 0.079327 |
| 80 | +12 | 3150 | baseline | 256 | 0.039324 | 0.014189 | 0.027365 | 0.019704 | 0.019354 | 0.040564 | 0.047989 |
| 80 | +12 | 3150 | nearest | 1 | 0.002191 | 0.003520 | 0.000732 | 0.003322 | 1.670424 | 0.063016 | 0.258869 |
| 80 | +12 | 3150 | nearest | 2 | 0.002909 | 0.009035 | 0.013067 | 0.010671 | 0.145899 | 0.162816 | 0.031976 |
| 80 | +12 | 3150 | nearest | 4 | 0.004241 | 0.009249 | 0.013500 | 0.010241 | 0.112313 | 0.120124 | 0.034811 |
| 80 | +12 | 3150 | nearest | 8 | 0.005281 | 0.009493 | 0.014056 | 0.010221 | 0.084620 | 0.089090 | 0.037091 |
| 80 | +12 | 3150 | nearest | 16 | 0.008215 | 0.009791 | 0.014465 | 0.010307 | 0.068969 | 0.069009 | 0.042753 |
| 80 | +12 | 3150 | nearest | 32 | 0.009699 | 0.010307 | 0.016082 | 0.010630 | 0.058038 | 0.053292 | 0.050879 |
| 80 | +12 | 3150 | nearest | 64 | 0.009844 | 0.011378 | 0.019932 | 0.011794 | 0.036536 | 0.042707 | 0.045296 |
| 80 | +12 | 3150 | nearest | 128 | 0.009844 | 0.011384 | 0.019946 | 0.011803 | 0.036337 | 0.030216 | 0.063709 |
| 80 | +12 | 3150 | nearest | 256 | 0.010475 | 0.015557 | 0.028602 | 0.016172 | 0.015043 | 0.028556 | 0.037299 |
| 96 | −3 | 900 | baseline | 1 | 0.003198 | 0.000676 | 0.000935 | 0.002142 | 4.354147 | 0.100693 | 0.300567 |
| 96 | −3 | 900 | baseline | 2 | 0.010859 | 0.001539 | 0.003630 | 0.004175 | 0.390763 | 0.206946 | 0.038147 |
| 96 | −3 | 900 | baseline | 4 | 0.012207 | 0.001699 | 0.003558 | 0.003860 | 0.263061 | 0.154452 | 0.036318 |
| 96 | −3 | 900 | baseline | 8 | 0.013724 | 0.001805 | 0.003581 | 0.003725 | 0.188716 | 0.116955 | 0.036846 |
| 96 | −3 | 900 | baseline | 16 | 0.015853 | 0.001902 | 0.003842 | 0.003800 | 0.123807 | 0.091979 | 0.034185 |
| 96 | −3 | 900 | baseline | 32 | 0.018289 | 0.002131 | 0.004207 | 0.003898 | 0.100017 | 0.073048 | 0.039056 |
| 96 | −3 | 900 | baseline | 64 | 0.018679 | 0.002163 | 0.004307 | 0.003955 | 0.089259 | 0.052701 | 0.049292 |
| 96 | −3 | 900 | baseline | 128 | 0.026598 | 0.003553 | 0.007497 | 0.005951 | 0.017761 | 0.055826 | 0.013871 |
| 96 | −3 | 900 | baseline | 256 | 0.027294 | 0.003562 | 0.007528 | 0.005971 | 0.013805 | 0.040159 | 0.015247 |
| 96 | −3 | 900 | nearest | 1 | 0.002427 | 0.000676 | 0.000304 | 0.000882 | 3.420524 | 0.062134 | 0.236119 |
| 96 | −3 | 900 | nearest | 2 | 0.006135 | 0.001847 | 0.003503 | 0.002921 | 0.359748 | 0.147568 | 0.035120 |
| 96 | −3 | 900 | nearest | 4 | 0.007018 | 0.001935 | 0.003598 | 0.002789 | 0.254864 | 0.111109 | 0.035186 |
| 96 | −3 | 900 | nearest | 8 | 0.008336 | 0.002099 | 0.003558 | 0.002762 | 0.187538 | 0.085817 | 0.036616 |
| 96 | −3 | 900 | nearest | 16 | 0.010625 | 0.002215 | 0.003759 | 0.002870 | 0.123842 | 0.070506 | 0.034195 |
| 96 | −3 | 900 | nearest | 32 | 0.013448 | 0.002485 | 0.004159 | 0.002967 | 0.099624 | 0.059051 | 0.038902 |
| 96 | −3 | 900 | nearest | 64 | 0.013864 | 0.002519 | 0.004268 | 0.003024 | 0.088842 | 0.042870 | 0.049062 |
| 96 | −3 | 900 | nearest | 128 | 0.021212 | 0.004322 | 0.007422 | 0.004751 | 0.017680 | 0.048280 | 0.013808 |
| 96 | −3 | 900 | nearest | 256 | 0.021876 | 0.004333 | 0.007453 | 0.004773 | 0.013741 | 0.034798 | 0.015177 |
| 96 | −3 | 3600 | baseline | 1 | 0.012833 | 0.002841 | 0.003776 | 0.008522 | 4.346970 | 0.202605 | 0.600142 |
| 96 | −3 | 3600 | baseline | 2 | 0.046677 | 0.006774 | 0.013623 | 0.015252 | 0.307893 | 0.421653 | 0.060115 |
| 96 | −3 | 3600 | baseline | 4 | 0.050351 | 0.007086 | 0.013701 | 0.014392 | 0.195933 | 0.309761 | 0.054101 |
| 96 | −3 | 3600 | baseline | 8 | 0.054150 | 0.007443 | 0.013944 | 0.014221 | 0.146116 | 0.229859 | 0.057057 |
| 96 | −3 | 3600 | baseline | 16 | 0.056862 | 0.007516 | 0.013927 | 0.014037 | 0.134497 | 0.167214 | 0.074274 |
| 96 | −3 | 3600 | baseline | 32 | 0.069548 | 0.008558 | 0.017128 | 0.015866 | 0.059365 | 0.142256 | 0.046363 |
| 96 | −3 | 3600 | baseline | 64 | 0.070103 | 0.008563 | 0.017147 | 0.015877 | 0.055571 | 0.101125 | 0.061377 |
| 96 | −3 | 3600 | baseline | 128 | 0.072301 | 0.008984 | 0.018296 | 0.016694 | 0.047890 | 0.074441 | 0.074803 |
| 96 | −3 | 3600 | baseline | 256 | 0.074789 | 0.010520 | 0.022909 | 0.019085 | 0.035425 | 0.057630 | 0.078253 |
| 96 | −3 | 3600 | nearest | 1 | 0.006687 | 0.002841 | 0.000797 | 0.002856 | 3.182664 | 0.095477 | 0.439398 |
| 96 | −3 | 3600 | nearest | 2 | 0.020406 | 0.008061 | 0.013230 | 0.010139 | 0.270584 | 0.265497 | 0.052831 |
| 96 | −3 | 3600 | nearest | 4 | 0.022927 | 0.008397 | 0.013504 | 0.010077 | 0.175868 | 0.198843 | 0.048561 |
| 96 | −3 | 3600 | nearest | 8 | 0.025964 | 0.008751 | 0.014633 | 0.010153 | 0.131465 | 0.152371 | 0.051336 |
| 96 | −3 | 3600 | nearest | 16 | 0.028553 | 0.008822 | 0.014610 | 0.010058 | 0.119616 | 0.112350 | 0.066057 |
| 96 | −3 | 3600 | nearest | 32 | 0.039654 | 0.010486 | 0.018054 | 0.012135 | 0.050579 | 0.102856 | 0.039501 |
| 96 | −3 | 3600 | nearest | 64 | 0.040159 | 0.010494 | 0.018082 | 0.012160 | 0.046771 | 0.073243 | 0.051657 |
| 96 | −3 | 3600 | nearest | 128 | 0.042428 | 0.010986 | 0.019403 | 0.012816 | 0.038916 | 0.054824 | 0.060786 |
| 96 | −3 | 3600 | nearest | 256 | 0.044505 | 0.013367 | 0.024301 | 0.014535 | 0.026414 | 0.043780 | 0.058347 |
| 96 | −3 | 5040 | baseline | 1 | 0.018808 | 0.004645 | 0.004213 | 0.010139 | 4.472755 | 0.231427 | 0.730646 |
| 96 | −3 | 5040 | baseline | 2 | 0.068435 | 0.009937 | 0.018395 | 0.019654 | 0.318395 | 0.503944 | 0.073555 |
| 96 | −3 | 5040 | baseline | 4 | 0.072579 | 0.010450 | 0.017924 | 0.018382 | 0.253218 | 0.365263 | 0.082729 |
| 96 | −3 | 5040 | baseline | 8 | 0.077086 | 0.010941 | 0.017445 | 0.017794 | 0.191947 | 0.266790 | 0.088686 |
| 96 | −3 | 5040 | baseline | 16 | 0.080266 | 0.011097 | 0.017470 | 0.017442 | 0.180848 | 0.193254 | 0.118169 |
| 96 | −3 | 5040 | baseline | 32 | 0.104198 | 0.012415 | 0.018925 | 0.018168 | 0.093635 | 0.166335 | 0.086526 |
| 96 | −3 | 5040 | baseline | 64 | 0.113597 | 0.014691 | 0.023878 | 0.021689 | 0.062535 | 0.133035 | 0.081723 |
| 96 | −3 | 5040 | baseline | 128 | 0.113861 | 0.014744 | 0.024011 | 0.021768 | 0.061244 | 0.094355 | 0.113187 |
| 96 | −3 | 5040 | baseline | 256 | 0.117932 | 0.015148 | 0.026027 | 0.022711 | 0.053356 | 0.069564 | 0.139455 |
| 96 | −3 | 5040 | nearest | 1 | 0.009278 | 0.004645 | 0.001010 | 0.004342 | 2.949744 | 0.117988 | 0.481855 |
| 96 | −3 | 5040 | nearest | 2 | 0.026568 | 0.011542 | 0.017698 | 0.014065 | 0.243741 | 0.302457 | 0.056309 |
| 96 | −3 | 5040 | nearest | 4 | 0.029148 | 0.011945 | 0.017325 | 0.013604 | 0.193286 | 0.220447 | 0.063148 |
| 96 | −3 | 5040 | nearest | 8 | 0.032713 | 0.012032 | 0.018016 | 0.013412 | 0.139458 | 0.164865 | 0.064435 |
| 96 | −3 | 5040 | nearest | 16 | 0.035822 | 0.012410 | 0.017712 | 0.013527 | 0.127792 | 0.121624 | 0.083501 |
| 96 | −3 | 5040 | nearest | 32 | 0.050247 | 0.014994 | 0.023124 | 0.015835 | 0.056479 | 0.112762 | 0.052191 |
| 96 | −3 | 5040 | nearest | 64 | 0.057616 | 0.018105 | 0.027788 | 0.019708 | 0.026329 | 0.094286 | 0.034408 |
| 96 | −3 | 5040 | nearest | 128 | 0.057873 | 0.018159 | 0.027913 | 0.019778 | 0.025045 | 0.066944 | 0.046287 |
| 96 | −3 | 5040 | nearest | 256 | 0.059196 | 0.018707 | 0.030372 | 0.020875 | 0.019178 | 0.049413 | 0.050126 |
| 96 | −4 | 900 | baseline | 1 | 0.002488 | 0.000676 | 0.000935 | 0.002142 | 3.851005 | 0.090414 | 0.265835 |
| 96 | −4 | 900 | baseline | 2 | 0.008425 | 0.001484 | 0.003675 | 0.004604 | 0.296416 | 0.186299 | 0.028937 |
| 96 | −4 | 900 | baseline | 4 | 0.009567 | 0.001604 | 0.003683 | 0.004101 | 0.194936 | 0.137296 | 0.026913 |
| 96 | −4 | 900 | baseline | 8 | 0.010688 | 0.001754 | 0.003737 | 0.004021 | 0.128843 | 0.103460 | 0.025156 |
| 96 | −4 | 900 | baseline | 16 | 0.012012 | 0.001833 | 0.003747 | 0.003827 | 0.103855 | 0.077571 | 0.028676 |
| 96 | −4 | 900 | baseline | 32 | 0.013960 | 0.002060 | 0.004519 | 0.004109 | 0.057070 | 0.063120 | 0.022285 |
| 96 | −4 | 900 | baseline | 64 | 0.013990 | 0.002183 | 0.004731 | 0.004246 | 0.050959 | 0.045542 | 0.028141 |
| 96 | −4 | 900 | baseline | 128 | 0.014273 | 0.002607 | 0.006209 | 0.005150 | 0.025461 | 0.036158 | 0.019884 |
| 96 | −4 | 900 | baseline | 256 | 0.014277 | 0.002621 | 0.006247 | 0.005170 | 0.024979 | 0.025636 | 0.027588 |
| 96 | −4 | 900 | nearest | 1 | 0.001164 | 0.000676 | 0.000297 | 0.000880 | 2.396790 | 0.043699 | 0.165450 |
| 96 | −4 | 900 | nearest | 2 | 0.001602 | 0.001797 | 0.003428 | 0.003119 | 0.274417 | 0.101879 | 0.026789 |
| 96 | −4 | 900 | nearest | 4 | 0.002369 | 0.001932 | 0.003441 | 0.002990 | 0.186616 | 0.077738 | 0.025764 |
| 96 | −4 | 900 | nearest | 8 | 0.003372 | 0.002048 | 0.003652 | 0.002944 | 0.127252 | 0.061546 | 0.024845 |
| 96 | −4 | 900 | nearest | 16 | 0.004790 | 0.002153 | 0.003685 | 0.002857 | 0.103738 | 0.048835 | 0.028644 |
| 96 | −4 | 900 | nearest | 32 | 0.006886 | 0.002454 | 0.004293 | 0.003123 | 0.057149 | 0.042909 | 0.022316 |
| 96 | −4 | 900 | nearest | 64 | 0.006891 | 0.002570 | 0.004570 | 0.003266 | 0.051062 | 0.031321 | 0.028198 |
| 96 | −4 | 900 | nearest | 128 | 0.007014 | 0.003110 | 0.006135 | 0.004096 | 0.025471 | 0.026062 | 0.019893 |
| 96 | −4 | 900 | nearest | 256 | 0.007015 | 0.003124 | 0.006174 | 0.004115 | 0.024989 | 0.018495 | 0.027600 |
| 96 | −4 | 3600 | baseline | 1 | 0.009844 | 0.002841 | 0.003776 | 0.008522 | 3.848512 | 0.180954 | 0.531325 |
| 96 | −4 | 3600 | baseline | 2 | 0.036922 | 0.006654 | 0.014054 | 0.016417 | 0.233408 | 0.379249 | 0.045572 |
| 96 | −4 | 3600 | baseline | 4 | 0.040215 | 0.007076 | 0.013584 | 0.014891 | 0.167726 | 0.274397 | 0.046312 |
| 96 | −4 | 3600 | baseline | 8 | 0.043802 | 0.007241 | 0.014291 | 0.014702 | 0.113284 | 0.204963 | 0.044236 |
| 96 | −4 | 3600 | baseline | 16 | 0.045633 | 0.007414 | 0.014239 | 0.014569 | 0.106987 | 0.148222 | 0.059082 |
| 96 | −4 | 3600 | baseline | 32 | 0.053694 | 0.008309 | 0.019046 | 0.017527 | 0.032467 | 0.126219 | 0.025356 |
| 96 | −4 | 3600 | baseline | 64 | 0.053708 | 0.008321 | 0.019082 | 0.017550 | 0.032007 | 0.089328 | 0.035351 |
| 96 | −4 | 3600 | baseline | 128 | 0.054495 | 0.008947 | 0.020611 | 0.018438 | 0.023266 | 0.065617 | 0.036341 |
| 96 | −4 | 3600 | baseline | 256 | 0.055213 | 0.011506 | 0.029883 | 0.024997 | 0.001302 | 0.055048 | 0.002876 |
| 96 | −4 | 3600 | nearest | 1 | 0.002532 | 0.002841 | 0.000810 | 0.002885 | 2.189754 | 0.065682 | 0.302317 |
| 96 | −4 | 3600 | nearest | 2 | 0.003564 | 0.007812 | 0.013646 | 0.010796 | 0.190995 | 0.183449 | 0.037291 |
| 96 | −4 | 3600 | nearest | 4 | 0.005006 | 0.008343 | 0.013742 | 0.010622 | 0.133660 | 0.136585 | 0.036906 |
| 96 | −4 | 3600 | nearest | 8 | 0.007365 | 0.008862 | 0.014490 | 0.010893 | 0.091445 | 0.106555 | 0.035709 |
| 96 | −4 | 3600 | nearest | 16 | 0.009052 | 0.008953 | 0.014836 | 0.010873 | 0.083494 | 0.079157 | 0.046109 |
| 96 | −4 | 3600 | nearest | 32 | 0.013657 | 0.011022 | 0.018427 | 0.012352 | 0.030767 | 0.071010 | 0.024029 |
| 96 | −4 | 3600 | nearest | 64 | 0.013657 | 0.011038 | 0.018468 | 0.012376 | 0.030293 | 0.050285 | 0.033459 |
| 96 | −4 | 3600 | nearest | 128 | 0.013882 | 0.012067 | 0.020001 | 0.013475 | 0.021507 | 0.038045 | 0.033593 |
| 96 | −4 | 3600 | nearest | 256 | 0.014149 | 0.015948 | 0.028962 | 0.017721 | 0.001295 | 0.034758 | 0.002861 |
| 96 | −4 | 5040 | baseline | 1 | 0.014717 | 0.004645 | 0.004213 | 0.010139 | 3.967897 | 0.206384 | 0.648175 |
| 96 | −4 | 5040 | baseline | 2 | 0.055800 | 0.009910 | 0.018456 | 0.020655 | 0.248322 | 0.453737 | 0.057367 |
| 96 | −4 | 5040 | baseline | 4 | 0.059019 | 0.010405 | 0.017860 | 0.018920 | 0.210237 | 0.325069 | 0.068686 |
| 96 | −4 | 5040 | baseline | 8 | 0.062780 | 0.010793 | 0.018300 | 0.018150 | 0.154703 | 0.238126 | 0.071478 |
| 96 | −4 | 5040 | baseline | 16 | 0.064319 | 0.010978 | 0.018167 | 0.017980 | 0.152114 | 0.170554 | 0.099394 |
| 96 | −4 | 5040 | baseline | 32 | 0.077261 | 0.011526 | 0.018266 | 0.017419 | 0.105967 | 0.134699 | 0.097921 |
| 96 | −4 | 5040 | baseline | 64 | 0.083034 | 0.015616 | 0.026949 | 0.026308 | 0.057831 | 0.116240 | 0.075576 |
| 96 | −4 | 5040 | baseline | 128 | 0.083158 | 0.015801 | 0.027383 | 0.026530 | 0.055647 | 0.082716 | 0.102845 |
| 96 | −4 | 5040 | baseline | 256 | 0.090590 | 0.019016 | 0.038775 | 0.036824 | 0.012642 | 0.070860 | 0.033041 |
| 96 | −4 | 5040 | nearest | 1 | 0.002995 | 0.004645 | 0.001045 | 0.004372 | 2.025620 | 0.079926 | 0.330895 |
| 96 | −4 | 5040 | nearest | 2 | 0.004351 | 0.011172 | 0.017608 | 0.014324 | 0.176141 | 0.205417 | 0.040692 |
| 96 | −4 | 5040 | nearest | 4 | 0.006128 | 0.011632 | 0.017579 | 0.014066 | 0.138304 | 0.151221 | 0.045185 |
| 96 | −4 | 5040 | nearest | 8 | 0.009200 | 0.012077 | 0.018512 | 0.014093 | 0.094521 | 0.116619 | 0.043672 |
| 96 | −4 | 5040 | nearest | 16 | 0.010991 | 0.012364 | 0.018513 | 0.014055 | 0.091699 | 0.085586 | 0.059918 |
| 96 | −4 | 5040 | nearest | 32 | 0.014855 | 0.013258 | 0.020053 | 0.014607 | 0.062013 | 0.067932 | 0.057304 |
| 96 | −4 | 5040 | nearest | 64 | 0.015165 | 0.015855 | 0.025435 | 0.017503 | 0.041003 | 0.056593 | 0.053584 |
| 96 | −4 | 5040 | nearest | 128 | 0.015192 | 0.016051 | 0.025947 | 0.017760 | 0.038818 | 0.040554 | 0.071742 |
| 96 | −4 | 5040 | nearest | 256 | 0.015707 | 0.018854 | 0.033519 | 0.022174 | 0.012610 | 0.034531 | 0.032958 |
| 96 | +12 | 450 | baseline | 1 | 0.000444 | 0.000359 | 0.000465 | 0.001071 | 2.886528 | 0.047921 | 0.140896 |
| 96 | +12 | 450 | baseline | 2 | 0.001926 | 0.000724 | 0.001748 | 0.002162 | 0.319181 | 0.095044 | 0.022033 |
| 96 | +12 | 450 | baseline | 4 | 0.002519 | 0.000806 | 0.001812 | 0.002025 | 0.194661 | 0.073363 | 0.019003 |
| 96 | +12 | 450 | baseline | 8 | 0.003044 | 0.000890 | 0.001820 | 0.001973 | 0.140147 | 0.055968 | 0.019349 |
| 96 | +12 | 450 | baseline | 16 | 0.003868 | 0.000993 | 0.001952 | 0.002011 | 0.097693 | 0.045198 | 0.019074 |
| 96 | +12 | 450 | baseline | 32 | 0.005067 | 0.001051 | 0.002064 | 0.002024 | 0.076609 | 0.036964 | 0.021153 |
| 96 | +12 | 450 | baseline | 64 | 0.005082 | 0.001336 | 0.002834 | 0.002626 | 0.047819 | 0.030418 | 0.018673 |
| 96 | +12 | 450 | baseline | 128 | 0.005110 | 0.001487 | 0.003346 | 0.002777 | 0.037953 | 0.023035 | 0.020959 |
| 96 | +12 | 450 | baseline | 256 | 0.005161 | 0.001526 | 0.003740 | 0.002987 | 0.032543 | 0.017175 | 0.025415 |
| 96 | +12 | 450 | nearest | 1 | 0.000548 | 0.000359 | 0.000180 | 0.000518 | 2.327373 | 0.032895 | 0.113603 |
| 96 | +12 | 450 | nearest | 2 | 0.000778 | 0.000880 | 0.001635 | 0.001571 | 0.301405 | 0.070457 | 0.020806 |
| 96 | +12 | 450 | nearest | 4 | 0.001122 | 0.000943 | 0.001753 | 0.001538 | 0.189383 | 0.054878 | 0.018488 |
| 96 | +12 | 450 | nearest | 8 | 0.001593 | 0.001011 | 0.001820 | 0.001491 | 0.136460 | 0.042840 | 0.018840 |
| 96 | +12 | 450 | nearest | 16 | 0.002284 | 0.001134 | 0.001971 | 0.001584 | 0.095437 | 0.035717 | 0.018634 |
| 96 | +12 | 450 | nearest | 32 | 0.003380 | 0.001174 | 0.002073 | 0.001586 | 0.076635 | 0.029746 | 0.021161 |
| 96 | +12 | 450 | nearest | 64 | 0.003393 | 0.001436 | 0.002876 | 0.002174 | 0.047826 | 0.025297 | 0.018676 |
| 96 | +12 | 450 | nearest | 128 | 0.003408 | 0.001578 | 0.003309 | 0.002432 | 0.037962 | 0.019426 | 0.020964 |
| 96 | +12 | 450 | nearest | 256 | 0.003450 | 0.001650 | 0.003685 | 0.002634 | 0.032555 | 0.014622 | 0.025425 |
| 96 | +12 | 2310 | baseline | 1 | 0.003390 | 0.002338 | 0.001562 | 0.004139 | 2.994260 | 0.103351 | 0.331140 |
| 96 | +12 | 2310 | baseline | 2 | 0.014154 | 0.004593 | 0.008236 | 0.009032 | 0.189849 | 0.230275 | 0.029692 |
| 96 | +12 | 2310 | baseline | 4 | 0.015641 | 0.004860 | 0.008201 | 0.008517 | 0.132723 | 0.168272 | 0.029356 |
| 96 | +12 | 2310 | baseline | 8 | 0.017172 | 0.005015 | 0.008333 | 0.008217 | 0.099694 | 0.123839 | 0.031184 |
| 96 | +12 | 2310 | baseline | 16 | 0.019768 | 0.005583 | 0.009197 | 0.008706 | 0.053671 | 0.097780 | 0.023742 |
| 96 | +12 | 2310 | baseline | 32 | 0.023017 | 0.006147 | 0.010577 | 0.009088 | 0.038780 | 0.078052 | 0.024261 |
| 96 | +12 | 2310 | baseline | 64 | 0.023019 | 0.006160 | 0.010617 | 0.009113 | 0.037348 | 0.055281 | 0.033043 |
| 96 | +12 | 2310 | baseline | 128 | 0.023797 | 0.006759 | 0.011136 | 0.009628 | 0.031378 | 0.041016 | 0.039260 |
| 96 | +12 | 2310 | baseline | 256 | 0.023987 | 0.007047 | 0.011856 | 0.010204 | 0.027369 | 0.030006 | 0.048429 |
| 96 | +12 | 2310 | nearest | 1 | 0.001489 | 0.002338 | 0.000502 | 0.002284 | 1.959500 | 0.059803 | 0.216704 |
| 96 | +12 | 2310 | nearest | 2 | 0.002119 | 0.005163 | 0.007938 | 0.007007 | 0.153774 | 0.142115 | 0.024050 |
| 96 | +12 | 2310 | nearest | 4 | 0.002961 | 0.005329 | 0.008013 | 0.006938 | 0.115160 | 0.105078 | 0.025471 |
| 96 | +12 | 2310 | nearest | 8 | 0.004119 | 0.005516 | 0.008315 | 0.006882 | 0.084036 | 0.079387 | 0.026286 |
| 96 | +12 | 2310 | nearest | 16 | 0.006091 | 0.005945 | 0.008998 | 0.007308 | 0.047719 | 0.064069 | 0.021109 |
| 96 | +12 | 2310 | nearest | 32 | 0.009136 | 0.006743 | 0.010116 | 0.007884 | 0.030705 | 0.054153 | 0.019209 |
| 96 | +12 | 2310 | nearest | 64 | 0.009136 | 0.006757 | 0.010164 | 0.007907 | 0.029270 | 0.038390 | 0.025896 |
| 96 | +12 | 2310 | nearest | 128 | 0.009136 | 0.006758 | 0.010167 | 0.007908 | 0.029222 | 0.027149 | 0.036563 |
| 96 | +12 | 2310 | nearest | 256 | 0.009181 | 0.007108 | 0.011028 | 0.008457 | 0.025194 | 0.020218 | 0.044579 |
| 96 | +12 | 3150 | baseline | 1 | 0.004458 | 0.002847 | 0.002595 | 0.006349 | 2.897218 | 0.125817 | 0.374156 |
| 96 | +12 | 3150 | baseline | 2 | 0.018824 | 0.006277 | 0.011956 | 0.012801 | 0.123600 | 0.272992 | 0.022574 |
| 96 | +12 | 3150 | baseline | 4 | 0.020605 | 0.006567 | 0.011731 | 0.012001 | 0.087310 | 0.197088 | 0.022551 |
| 96 | +12 | 3150 | baseline | 8 | 0.021975 | 0.006670 | 0.011835 | 0.011549 | 0.070670 | 0.142439 | 0.025814 |
| 96 | +12 | 3150 | baseline | 16 | 0.024325 | 0.007030 | 0.011931 | 0.011693 | 0.042898 | 0.106427 | 0.022160 |
| 96 | +12 | 3150 | baseline | 32 | 0.025803 | 0.007233 | 0.012258 | 0.011730 | 0.034761 | 0.078056 | 0.025394 |
| 96 | +12 | 3150 | baseline | 64 | 0.025810 | 0.007235 | 0.012268 | 0.011734 | 0.034502 | 0.055217 | 0.035646 |
| 96 | +12 | 3150 | baseline | 128 | 0.025815 | 0.007252 | 0.012318 | 0.011770 | 0.033784 | 0.039118 | 0.049362 |
| 96 | +12 | 3150 | baseline | 256 | 0.025834 | 0.007268 | 0.012385 | 0.011809 | 0.033451 | 0.027728 | 0.069119 |
| 96 | +12 | 3150 | nearest | 1 | 0.001839 | 0.002847 | 0.000698 | 0.002903 | 1.994064 | 0.064174 | 0.257520 |
| 96 | +12 | 3150 | nearest | 2 | 0.002459 | 0.007188 | 0.011683 | 0.009298 | 0.113656 | 0.167699 | 0.020758 |
| 96 | +12 | 3150 | nearest | 4 | 0.003549 | 0.007532 | 0.011527 | 0.009182 | 0.080209 | 0.123081 | 0.020717 |
| 96 | +12 | 3150 | nearest | 8 | 0.004836 | 0.007620 | 0.011673 | 0.008983 | 0.066955 | 0.090648 | 0.024457 |
| 96 | +12 | 3150 | nearest | 16 | 0.006807 | 0.008061 | 0.012065 | 0.009174 | 0.042479 | 0.069896 | 0.021943 |
| 96 | +12 | 3150 | nearest | 32 | 0.008128 | 0.008272 | 0.012452 | 0.009340 | 0.034378 | 0.052280 | 0.025115 |
| 96 | +12 | 3150 | nearest | 64 | 0.008133 | 0.008275 | 0.012464 | 0.009346 | 0.034119 | 0.036991 | 0.035250 |
| 96 | +12 | 3150 | nearest | 128 | 0.008134 | 0.008296 | 0.012515 | 0.009379 | 0.033402 | 0.026230 | 0.048803 |
| 96 | +12 | 3150 | nearest | 256 | 0.008139 | 0.008321 | 0.012579 | 0.009426 | 0.033068 | 0.018616 | 0.068327 |

### Result identifiers

| Gate | Value |
| --- | --- |
| R21-GUARD-A-SUB004-BOTH | false |
| R21-GUARD-B-ALL-RATIOS-IN-BAND | false |
| R21-GUARD-B-WIDE-U-THREE | false |
| R21-POS-A-CYCLOTOMIC-H1 | true |
| R21-POS-A-QUINTIC-165 | true |
| R21-POS-B-FOUR-HEADS | true |

The positive and guard identifiers refer to the exact statements named by each gate. A false scientific gate records a failed hypothesis. The execution and soundness checks appear separately in all_checks_ok and native_operator_receipts.

### Reproduction

Use the following commands from the ExactFlickerTheorem directory. The [manifest](MANIFEST_R21.md) records the two observed runtimes, both SHA-256 digests and how to decode the receipt.

```sh
lab=research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B "$lab/probe_r21_rh_horizon_legendre_head_aligned.py"
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

Canonical results SHA-256: `1c3397ce5796939a960a59b4c26cd77dc2895b9698d4b2508e9177d1e57a1eaf`. Full-file SHA-256: `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e`.


Observed fresh-process wall times were **79.04 s** and **78.09 s**. The EFT audit reported zero violations.
