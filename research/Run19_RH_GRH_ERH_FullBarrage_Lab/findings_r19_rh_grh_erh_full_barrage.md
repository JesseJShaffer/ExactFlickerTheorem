# Run 19 · Reflected squarefree tails, Gaussian owners and Jensen root bands

**Cross-wave pairing brought the order-one Taylor error below target on all six specified μχ₋₄ frontiers.** Intra-wave reflection alone missed on all six. Equal-owner pairing cleared four. Pooling remaining opposite-sign rows across the 32-wave blocks cleared quartic-48 and quartic-64 as well. All three comparisons use the same physical support and the same unresolved infinite tail for each frontier.

At the largest frontier, quartic-64, the best certified upper bound was **0.0695704** times the target. The raw prime-frontier wave had magnitude between **0.01276293 and 0.01276321** in native units. These measure different quantities. The first is a Taylor remainder allowance. The second measures the actual finite reciprocal-square sum.

## A1 · What makes the bound cross

On n in (V,U], let s(n)=μ(n)χ(n). For h=1 or 2, a physical pair with a < b with opposite coefficients costs at most C(k,h)[1/a^(2h+2)−1/b^(2h+2)]. Unmatched rows cost C(k,h)/n^(2h+2). Every configuration pays C(k,h)/[(2h+1)U^(2h+1)] beyond the resolved clip. The signed Taylor remainder has fixed sign before the coefficient s is applied. Its derivative bound supplies the paired cost. The receipt stores directed rational endpoints. Every threshold decision uses the fourth power of the rational bounds against 1/k³.

Stage 1 pairs within the anchor wave. The equal-LPF experiment then pairs within complete q-wave blocks at a fixed surviving owner. The global experiment instead compares neighboring halves of successively wider dyadic blocks. It matches opposite signs across their shared boundary, starting from the nearest available rows on each side, and carries unmatched rows into the next width. Each pair retains its two physical addresses. A signed cancellation in this table pays for their distance.

| target | anchor at global minimum | best stage 1 over anchors | best equal LPF over anchors | global W=32 | paired distance | unmatched | unresolved infinite |
|---|---|---|---|---|---|---|---|
| quartic-24 | 720 | 1.0609219 | 0.59860872 | 0.12718975 | 0.076864269 | 0.0062829242 | 0.04404256 |
| quartic-32 | 120 | 1.3530338 | 0.72486773 | 0.094933515 | 0.010020027 | 0.060139547 | 0.02477394 |
| quartic-48 | 900 | 1.9384481 | 1.0215509 | 0.094675805 | 0.050058638 | 0.033606527 | 0.01101064 |
| quartic-64 | 900 | 2.5836366 | 1.2909207 | 0.069570397 | 0.032797673 | 0.030579239 | 0.0061934851 |
| factorial-40320 | 720 | 1.318144 | 0.72457501 | 0.091764682 | 0.056058527 | 0.0099175325 | 0.025788623 |
| primorial-30030 | 120 | 1.1728203 | 0.64219803 | 0.091015675 | 0.011280836 | 0.045109903 | 0.034624936 |

At quartic-64 the initial reflection completed 185,769 pairs. The five cross-wave stages added 202,577 distinct pairs and left 5,212 singletons. The finite paired-distance and singleton costs were each larger than the remaining infinite-tail allowance. A proof along this route needs upper bounds on both weighted costs as the factorial frontier grows. The six successful certificates establish them on the listed frontiers.

The owner ledger preserves both square-hole and clipping mechanisms. A row with μ=0 contributes zero. An active neighbor whose reflected partner has μ=0 can survive. Mixed prime–composite pairs with the same Möbius parity can cancel. On the χ₋₄ channel the residues 3 and 9 modulo 12 also carry mass, recorded in the physical nonunit bank. The prime source q=3 belongs to the 3 modulo 4 owner group. For q coprime to A, adding one physical wave advances the phase by A mod q. The explicit q-step cycles visit all q residues; sources dividing A keep their phase.

## A2 · Prime-frontier stability and both cutoff conventions


| m | V | T | raw μχ₋₄ abs k^(3/4) | prime-admitted μχ₋₄ abs k^(3/4) | discrepancy μχ₋₄ abs k^(3/4) | signed discrepancy ×10⁶m³ |
|---|---|---|---|---|---|---|
| 24 | 23609 | 110592 | 0.010684248 | 0.01571003 | 7.2800879e-05 | -0.78469278 |
| 32 | 41972 | 262144 | 0.01338309 | 0.020346617 | 0.0017393125 | -18.747382 |
| 40 | 65581 | 512000 | 0.0036197238 | 0.011958119 | 0.001268332 | 13.670865 |
| 48 | 94436 | 884736 | 0.0034538362 | 0.0090700367 | 0.0014943882 | 16.107437 |
| 64 | 167887 | 2097152 | 0.01276307 | 0.0054751785 | 0.00019686289 | 2.1219096 |

At m=64 the two inequalities bracketing 4k give differences 13,884 above 167,886² and 321,889 below 167,887². The upper endpoint is prime and owns twelve rows cp inside T. The μχ₋₄ descendant support comprises 41,144 rows at 3p, 20,014 at 5p, 10,636 at 7p, and 1,886 at 11p. The nonsquarefree Catalan control also admits 5,345 at 9p. The four previously measured milestones reproduced all raw, admitted, completed and discrepancy tick intervals and each cofactor/owner-rail split.

| cut P | signed raw ×k^(3/4) | signed discrepancy ×k^(3/4) |
|---|---|---|
| 167886 | -0.01351892 … -0.013518648 | 0.00028057325 … 0.00028057748 |
| 167887 | -0.012763205 … -0.012762934 | 0.00019686077 … 0.00019686501 |

At the winning anchor for each quartic track, the next table retains the odd/even Ω populations after Stage 1. In each signed remainder column both integer endpoints have the common denominator 2 raised to the displayed bit count. Individual wave contributions are available in the lossless tables.

| track | A | odd Ω survivors | even Ω survivors | odd signed h=1 ticks | even signed h=1 ticks | denominator bits |
|---|---|---|---|---|---|---|
| quartic-8 | 24 | 178 | 178 | -12609468426052 … -12609468422638 | -3688767428932 … -3688767425517 | 68 |
| quartic-12 | 120 | 916 | 913 | 17361828317068 … 17361828340618 | 27926717520044 … 27926717543530 | 69 |
| quartic-16 | 120 | 2564 | 2608 | -24039962179734 … -24039962081224 | -19944049205211 … -19944049105106 | 70 |
| quartic-24 | 720 | 9549 | 9568 | 7230476493815 … 7230476986777 | 7954086555337 … 7954087048677 | 71 |
| quartic-32 | 120 | 25974 | 25982 | 12312804791842 … 12312806773420 | 12151539999177 … 12151541985898 | 72 |
| quartic-40 | 120 | 52524 | 52549 | 2530500688922 … 2530507080941 | -1548944187214 … -1548937816907 | 73 |
| quartic-48 | 900 | 83860 | 83697 | -10938817417540 … -10938808860820 | -10925912680059 … -10925904131191 | 73 |
| quartic-64 | 900 | 205312 | 205054 | 3393192657071 … 3393223840673 | 2471061032580 … 2471092214529 | 74 |

## Native ExactSpecies, ExactFlicker and the lemniscate spine

The kernel’s source-exponent registers form the indexed RSC tuple. Its Fine-14 classifier selects the squarefree support, and distinct-source parity gives its Möbius sign. The pulse-driven LPF and cofactor recurrence is compared with a second positional generation by greatest prime p, exact depth e and strict shell precursor c. Each of the 2,097,151 nonunit addresses occurred exactly once in that generation, reproducing all five registers and the signed Möbius coefficient at its factorial wave and slot. This specializes the sealed positional ExactFlicker identity to W=1. The regenerated GPF array drives the prime-frontier calculations. The physical source cutoff is the square root throughout. The Gaussian cube boundary only partitions directions.

For n=q u, the rational coordinates of the unit-radius inverse chart are (X,Y)=(q/D,u/D), D=q²+u². The signed chart changes X to −X. Their common squared radius is 1/D. Comparing this with the trivial factor pair uses (1+n²)−D=(q²−1)(u²−1). The physical first source at each composite therefore supplies the outer-lobe witness in 15-M5. The resulting outer/inner test supplies the actual Stage 2 owner label, with the unit endpoint representing the prime sentinel. The return map and quartic identity were separately checked with Fraction at 661 positions. Mod-4 relative phases and ordered rails accompany the Fine-14 counts. This is a change of coordinates on the physical ledger. An all-scale signed cancellation estimate remains a separate obligation.

## B1 · Weighted squarefree floor

Q counts the weighted squarefree population, including the unit. O counts the odd number of distinct sources. The source defines F=Q−2O. The requested signed target is −F=ΣK(q)−K(1). The wave comparison coalesces the two signed arms before taking absolute values. The scale −A²/(2 log²A) is descriptive; the receipt contains both exact arms.

| m | A | Q | O | K(1) | ΣK(q) | F | 2O−Q | (2O−Q)/A^(3/2) |
|---|---|---|---|---|---|---|---|---|
| 1 | 420 | 53957 | 27345 | 685 | 1418 | -733 | 733 | 0.085158899 |
| 2 | 6720 | 13731980 | 6873739 | -216301 | -200803 | -15498 | 15498 | 0.028133369 |
| 3 | 34020 | 351831784 | 175910997 | -5616439 | -5626229 | 9790 | -9790 | -0.0015602034 |
| 4 | 107520 | 3514075244 | 1757388000 | -51674805 | -50974049 | -700756 | 700756 | 0.019876181 |
| 5 | 262500 | 20945104593 | 10473421796 | -276736609 | -274997610 | -1738999 | 1738999 | 0.012930204 |
| 6 | 544320 | 90059717079 | 45030319306 | -1086521875 | -1085600342 | -921533 | 921533 | 0.0022947187 |

At A=34,020 the historical +9,790 belongs to F. At A=544,320 the two arms are both below −1.08 billion and their difference is +921,533. The S1 theorem asks for a one-sided lower bound with a scale allowance. Requiring every finite target to be positive is a stricter diagnostic and already fails at m=3.

## B2 · Gaussian direction mass after LPF grouping

The Gaussian cofactor content sum and its split/ramified multiplicities reconstruct the six earlier signed large bands. Stage 1 cancels the smaller absolute weight at an opposite pair and assigns any excess to the stronger original endpoint. Stage 2 groups by actual least prime, including q=2 and the actual q=n for prime norms. Each signed group sum is taken before its absolute value. These L1 reductions preserve the original signed band.

| X | large band | abs(large)/√X | M | before | after reflection | LPF W2 | LPF W4 | LPF W8 | LPF W=q |
|---|---|---|---|---|---|---|---|---|---|
| 5040 | -12 | 0.16903085 | 30 | 1708 | 1524 | 1232 | 1060 | 944 | 1136 |
| 5040 | -12 | 0.16903085 | 210 | 1708 | 1492 | 852 | 812 | 764 | 812 |
| 5040 | -12 | 0.16903085 | 450 | 1708 | 1504 | 848 | 816 | 816 | 828 |
| 5040 | -12 | 0.16903085 | 2310 | 1708 | 1460 | 764 | 740 | 740 | 764 |
| 10000 | -32 | 0.32 | 30 | 3408 | 3024 | 2428 | 2060 | 1900 | 2172 |
| 10000 | -32 | 0.32 | 210 | 3408 | 2964 | 1720 | 1592 | 1492 | 1640 |
| 10000 | -32 | 0.32 | 450 | 3408 | 2996 | 1592 | 1520 | 1480 | 1528 |
| 10000 | -32 | 0.32 | 2310 | 3408 | 3040 | 1452 | 1436 | 1436 | 1452 |
| 27000 | -16 | 0.097372899 | 30 | 9268 | 8204 | 6628 | 5760 | 5096 | 5880 |
| 27000 | -16 | 0.097372899 | 210 | 9268 | 8060 | 4600 | 4120 | 3892 | 4268 |
| 27000 | -16 | 0.097372899 | 450 | 9268 | 8088 | 4100 | 3868 | 3756 | 3936 |
| 27000 | -16 | 0.097372899 | 2310 | 9268 | 8124 | 3636 | 3508 | 3452 | 3516 |
| 40320 | -24 | 0.11952286 | 30 | 13832 | 12280 | 10008 | 8644 | 7468 | 8844 |
| 40320 | -24 | 0.11952286 | 210 | 13832 | 12032 | 6696 | 6064 | 5656 | 6024 |
| 40320 | -24 | 0.11952286 | 450 | 13832 | 12164 | 5972 | 5596 | 5380 | 5604 |
| 40320 | -24 | 0.11952286 | 2310 | 13832 | 12200 | 5252 | 4996 | 4944 | 5072 |
| 100000 | -60 | 0.18973666 | 30 | 34364 | 30516 | 24976 | 22060 | 19080 | 22032 |
| 100000 | -60 | 0.18973666 | 210 | 34364 | 29924 | 16776 | 14976 | 13540 | 14620 |
| 100000 | -60 | 0.18973666 | 450 | 34364 | 30484 | 15268 | 14084 | 13392 | 13820 |
| 100000 | -60 | 0.18973666 | 2310 | 34364 | 29628 | 12120 | 11644 | 11264 | 11596 |
| 518400 | -144 | 0.2 | 30 | 178184 | 159260 | 132156 | 115748 | 99460 | 115248 |
| 518400 | -144 | 0.2 | 210 | 178184 | 155668 | 86668 | 75828 | 67904 | 72856 |
| 518400 | -144 | 0.2 | 450 | 178184 | 157636 | 77284 | 69040 | 63924 | 66504 |
| 518400 | -144 | 0.2 | 2310 | 178184 | 153680 | 58620 | 55368 | 52696 | 53380 |

All 96 groupings reduced the remaining absolute mass on these anchors. At X=518,400, M=2310 and W=8, the signed total remains −144 while the successive absolute masses are 178,184, 153,680 and 52,696. A uniform large-band estimate would have to bound the signed contributions of the surviving owner groups.

## C · Operational cubic and quartic bands

The exact polynomial continuation of twice the oriented interval sum is sHat(a,b)=(b−a+1)(a+b). Only when the endpoints are ordered integers is this also a literal finite sum. For cubic coefficients (b,c,d), choose s=(c−b+1)/2. The root condition is sHat(H+s,H+s+X+b−1)=bc−d. For even b+c an integer shift (c−b)/2 moves one X outside the band. For quartic coefficients (b,c,d,e), set y₁=(1−b)/2, k₁=d/2. One cubic-end band contributes (X+b)(X³+d), and the peeled square band supplies cX². The constant correction is e−bd. The four-factor integer check uses 8 times the difference between the inclusive 0..H sum and H. All search signs use homogeneous integer lifts of these bands on the original variable.

The Run 16B moment intervals give the coefficient intervals at each shift. A derivative-turn search isolates roots. Opposite strict interval signs at bracket endpoints certify a root of the original polynomial for all admitted coefficients; disjoint degree-many intervals exhaust its roots. A Sturm count independently checks the exact classical cases. A separate fractional Horner evaluation reproduced all 462 Jensen endpoint signs. The 99 cubic root brackets overlapped the prior Fuss–Catalan brackets; all 132 quartic brackets were disjoint and negative within their cells. Independent upper bounds on original midpoint residuals were 7.105×10⁻⁷⁹ for cubics and 4.156×10⁻⁷⁹ for quartics. The published outer bounds are ≤10⁻⁶³. This certifies degrees three and four at the eleven shifts for each of the three input families.

| set | polynomials | certified real roots |
|---|---|---|
| classical_cubics | 12 | 24 |
| classical_quartics | 10 | 30 |
| jensen_cubics | 33 | 99 |
| jensen_quartics | 33 | 132 |

Two trinomial series passed the coefficient majorant test. A third had ratio 256/27, so its real roots use the band solver. The real-coefficient calculation tests the three specified Jensen families. All-degree hyperbolicity and ERH for the cyclotomic field remain open.

## Independent checks and reproduction

A second team checked the flagship with an independently ordered physical matching and a 62-bit rational majorant, including all six passing targets. It checked every archived wave/parity count and owner-block count on the 144 quartic charts, and compared four signed blocks at both orders with a separate 132-bit calculation. A separate 63-bit, three-limb waveform replay enclosed all eight high-m raw/discrepancy results. The species review independently classified 544,320 addresses, matched all 96 Gaussian owner-block tables, and reconstructed both B1 arms at all six anchors. The root reviewer regenerated the coefficient boxes from the sealed moments and checked all 231 Jensen midpoint and bracket certificates. These checks used independent computations; they add finite evidence, with no new Lean declarations.

The final sequential runs took 28.778 and 28.880 seconds. The full 168685222-byte receipts compared equal. Canonical results SHA-256 is 16b84c56f99a5bdd5a337ba0bf4ade670fd21352b61ab7eadb5735a59b4a97a7. Full receipt SHA-256 is af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b. The manifest includes exact reproduction commands, versions, input fingerprints, and the final EFT audit.

## Scientific gates

- R19-GUARD-A1_fixed_owner_alone_all_six — failed
- R19-GUARD-A1_stage1_alone_all_six — failed
- R19-GUARD-A2_m64_invchi4_discrepancy_below_one_historical — failed
- R19-GUARD-A2_m64_raw_invchi4_below_one_hundredth — failed
- R19-GUARD-B1_all_six_target_nonnegative — failed
- R19-GUARD-C2_series_covers_all_trinomials — failed
- R19-POS-A1_h1_all_six — passed
- R19-POS-A1_h1_factorial-40320 — passed
- R19-POS-A1_h1_primorial-30030 — passed
- R19-POS-A1_h1_quartic-24 — passed
- R19-POS-A1_h1_quartic-32 — passed
- R19-POS-A1_h1_quartic-48 — passed
- R19-POS-A1_h1_quartic-64 — passed
- R19-POS-A2_m64_invchi4_discrepancy_below_one_native — passed
- R19-POS-A2_m64_raw_invchi4_below_one — passed
- R19-POS-B2_all_widths_gain_beyond_reflection — passed
- R19-POS-C1_Jensen_all — passed
- R19-POS-C1_classical — passed
- R19-POS-C2_Jensen_all — passed
- R19-POS-C2_classical — passed
- R19-POS-C2_series_all_applicable — passed

## Complete numerical tables and replay

The appendices include the exact rational reflection certificates and root brackets. The indexed physical wave, owner, and cofactor streams reside in the receipt as losslessly compressed integer tables. The probe displays every row on demand. In the following commands the chart index is zero based; chart order and table paths appear below. Each physical line gives n, factorial rung and anchor, chart wave and slot, owner and cofactor, distinct-source count, total exponent depth, Fine-14 ID, residue, sign and reflected address.

~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
probe=research/Run19_RH_GRH_ERH_FullBarrage_Lab/probe_r19_rh_grh_erh_full_barrage.py
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
OPENBLAS_NUM_THREADS=1 "$py" -B "$probe"
"$py" -B "$probe" --table physical.0
"$py" -B "$probe" --table blocks.0.32
"$py" -B "$probe" --table A1.rows.0.owners.block_table
"$py" -B "$probe" --table B.S1.rows.5.waves.0.cells
"$py" -B "$probe" --table B.S4.rows.5.tiles.3.post_owner.widths.2.blocks
~~~

<details><summary>All Stage 1, same-owner and adjacent-wave fractional certificates</summary>

Each interval encloses the bound itself; it is scaled by k^(3/4) to compare with one. Stage 1 was run on the bare and both twisted channels. For χ₊₁₂ the five multiples of 12 are sign-preserving controls. The 30, 210 and 450 anchors exchange character signs.

| chart | track | channel | A | method | h | exact bound | ratio (upper) | strict pass |
|---|---|---|---|---|---|---|---|---|
| 0 | quartic-8 | invL_chi_neg4 | 12 | unsigned | 1 | 708975928023830285/39730251509504250216448 … 708975928023893075/39730251509504250216448 | 0.84765105 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | unsigned | 2 | 181895299946920050729/162735110182929408886571008 … 3728853648912519691347/3336069758750052882174705664 | 0.053094208 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | reflection | 1 | 282319856565340405/19865125754752125108224 … 35289982070671475/2483140719344015638528 | 0.67508279 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | reflection | 2 | 10586749059149011669053/13344279035000211528698822656 … 10586749059151646274663/13344279035000211528698822656 | 0.037685513 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | same q | 1 | 506781049128147605/39730251509504250216448 … 506781049128210395/39730251509504250216448 | 0.60590702 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | same q | 2 | 1104929582752064649111/1668034879375026441087352832 … 4419718331009575899249/6672139517500105764349411328 | 0.031465628 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 2 | 1 | 223314143387262655/19865125754752125108224 … 111657071693647025/9932562877376062554112 | 0.53398842 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 2 | 2 | 6957997439218726357233/13344279035000211528698822656 … 6957997439221360962843/13344279035000211528698822656 | 0.024768293 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 4 | 1 | 418291088321253245/39730251509504250216448 … 418291088321316035/39730251509504250216448 | 0.50010849 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 4 | 2 | 3087556337322917317179/6672139517500105764349411328 … 192972271082764663749/417008719843756610271838208 | 0.021981468 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 8 | 1 | 392203486091075015/39730251509504250216448 … 392203486091137805/39730251509504250216448 | 0.46891817 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 8 | 2 | 2672101198434272604279/6672139517500105764349411328 … 668025299608897476771/1668034879375026441087352832 | 0.019023688 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 16 | 1 | 379094190795342365/39730251509504250216448 … 379094190795405155/39730251509504250216448 | 0.45324471 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 16 | 2 | 155980271249265590589/417008719843756610271838208 … 2495684339989566752229/6672139517500105764349411328 | 0.01776771 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 32 | 1 | 181456148696673235/19865125754752125108224 … 90728074348352315/9932562877376062554112 | 0.43389765 | True |
| 0 | quartic-8 | invL_chi_neg4 | 12 | 32 | 2 | 4549092772348652615703/13344279035000211528698822656 … 4549092772351287221313/13344279035000211528698822656 | 0.016193346 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | unsigned | 1 | 708975928023830285/39730251509504250216448 … 708975928023893075/39730251509504250216448 | 0.84765105 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | unsigned | 2 | 181895299946920050729/162735110182929408886571008 … 3728853648912519691347/3336069758750052882174705664 | 0.053094208 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | reflection | 1 | 69167698880598745/4966281438688031277056 … 276670795522426375/19865125754752125108224 | 0.66157476 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | reflection | 2 | 10101419831761553169063/13344279035000211528698822656 … 10101419831764187774673/13344279035000211528698822656 | 0.035957893 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | same q | 1 | 30717528418216745/2483140719344015638528 … 245740227345765355/19865125754752125108224 | 0.58761364 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | same q | 2 | 8421507033328391222703/13344279035000211528698822656 … 8421507033331025828313/13344279035000211528698822656 | 0.029977929 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 2 | 1 | 213090569499573115/19865125754752125108224 … 106545284749802255/9932562877376062554112 | 0.50954183 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 2 | 2 | 6449027666842620677433/13344279035000211528698822656 … 6449027666845255283043/13344279035000211528698822656 | 0.02295652 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 4 | 1 | 6161865782073995/620785179836003909632 … 197179705026399235/19865125754752125108224 | 0.47149579 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 4 | 2 | 5422529134725389967903/13344279035000211528698822656 … 5422529134728024573513/13344279035000211528698822656 | 0.019302507 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 8 | 1 | 380327279738401835/39730251509504250216448 … 380327279738464625/39730251509504250216448 | 0.45471899 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 8 | 2 | 2524380938635032963339/6672139517500105764349411328 … 78886904332385945817/208504359921878305135919104 | 0.017972012 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 16 | 1 | 91040324769687545/9932562877376062554112 … 182080649539406485/19865125754752125108224 | 0.43539096 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 16 | 2 | 4607204510905869666843/13344279035000211528698822656 … 4607204510908504272453/13344279035000211528698822656 | 0.016400206 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 32 | 1 | 345751407298705625/39730251509504250216448 … 345751407298768415/39730251509504250216448 | 0.4133801 | True |
| 1 | quartic-8 | invL_chi_neg4 | 24 | 32 | 2 | 246367324719973747983/834017439687513220543676416 … 1970938597761107286669/6672139517500105764349411328 | 0.014031849 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | unsigned | 1 | 708975928023830285/39730251509504250216448 … 708975928023893075/39730251509504250216448 | 0.84765105 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | unsigned | 2 | 181895299946920050729/162735110182929408886571008 … 3728853648912519691347/3336069758750052882174705664 | 0.053094208 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | reflection | 1 | 547618796192271125/39730251509504250216448 … 547618796192333915/39730251509504250216448 | 0.65473259 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | reflection | 2 | 315016703931595009029/417008719843756610271838208 … 5040267262906837447269/6672139517500105764349411328 | 0.035883548 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | same q | 1 | 513253288993348085/39730251509504250216448 … 513253288993410875/39730251509504250216448 | 0.61364522 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | same q | 2 | 1153092250339716933351/1668034879375026441087352832 … 4612369001360185036209/6672139517500105764349411328 | 0.03283718 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 2 | 1 | 388888353436111865/39730251509504250216448 … 388888353436174655/39730251509504250216448 | 0.4649546 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 2 | 2 | 2725554497750814081849/6672139517500105764349411328 … 1362777248876065692327/3336069758750052882174705664 | 0.019404242 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 4 | 1 | 91976012354072315/9932562877376062554112 … 183952024708176025/19865125754752125108224 | 0.43986579 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 4 | 2 | 4880467209919731811983/13344279035000211528698822656 … 4880467209922366417593/13344279035000211528698822656 | 0.017372936 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 8 | 1 | 182254531162603375/19865125754752125108224 … 91127265581317385/9932562877376062554112 | 0.43580674 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 8 | 2 | 4803177466639545823473/13344279035000211528698822656 … 4803177466642180429083/13344279035000211528698822656 | 0.017097808 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 16 | 1 | 363633669715566425/39730251509504250216448 … 363633669715629215/39730251509504250216448 | 0.43476012 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 16 | 2 | 2391469518059485929219/6672139517500105764349411328 … 298933689757600404003/834017439687513220543676416 | 0.017025766 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 32 | 1 | 363633669715566425/39730251509504250216448 … 363633669715629215/39730251509504250216448 | 0.43476012 | True |
| 2 | quartic-8 | invL_chi_neg4 | 120 | 32 | 2 | 2391469518059485929219/6672139517500105764349411328 … 298933689757600404003/834017439687513220543676416 | 0.017025766 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | unsigned | 1 | 708975928023830285/39730251509504250216448 … 708975928023893075/39730251509504250216448 | 0.84765105 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | unsigned | 2 | 181895299946920050729/162735110182929408886571008 … 3728853648912519691347/3336069758750052882174705664 | 0.053094208 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | reflection | 1 | 627951676084833695/39730251509504250216448 … 627951676084896485/39730251509504250216448 | 0.75077852 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | reflection | 2 | 6483745448901272075349/6672139517500105764349411328 … 3241872724451294689077/3336069758750052882174705664 | 0.046160209 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | same q | 1 | 627951676084833695/39730251509504250216448 … 627951676084896485/39730251509504250216448 | 0.75077852 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | same q | 2 | 6483745448901272075349/6672139517500105764349411328 … 3241872724451294689077/3336069758750052882174705664 | 0.046160209 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 2 | 1 | 526575588917972615/39730251509504250216448 … 526575588918035405/39730251509504250216448 | 0.62957335 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 2 | 2 | 5460131044008370422819/6672139517500105764349411328 … 682516380501210965703/834017439687513220543676416 | 0.038872715 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 4 | 1 | 526575588917972615/39730251509504250216448 … 526575588918035405/39730251509504250216448 | 0.62957335 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 4 | 2 | 5460131044008370422819/6672139517500105764349411328 … 682516380501210965703/834017439687513220543676416 | 0.038872715 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 8 | 1 | 521144882139644525/39730251509504250216448 … 521144882139707315/39730251509504250216448 | 0.6230804 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 8 | 2 | 1349120359641847225671/1668034879375026441087352832 … 5396481438568706205489/6672139517500105764349411328 | 0.03841957 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 16 | 1 | 521144882139644525/39730251509504250216448 … 521144882139707315/39730251509504250216448 | 0.6230804 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 16 | 2 | 1349120359641847225671/1668034879375026441087352832 … 5396481438568706205489/6672139517500105764349411328 | 0.03841957 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 32 | 1 | 521144882139644525/39730251509504250216448 … 521144882139707315/39730251509504250216448 | 0.6230804 | True |
| 3 | quartic-8 | invL_chi_neg4 | 720 | 32 | 2 | 1349120359641847225671/1668034879375026441087352832 … 5396481438568706205489/6672139517500105764349411328 | 0.03841957 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | unsigned | 1 | 708975928023830285/39730251509504250216448 … 708975928023893075/39730251509504250216448 | 0.84765105 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | unsigned | 2 | 181895299946920050729/162735110182929408886571008 … 3728853648912519691347/3336069758750052882174705664 | 0.053094208 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | reflection | 1 | 74108094667162465/4966281438688031277056 … 296432378668681255/19865125754752125108224 | 0.70882863 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | reflection | 2 | 11966680679732936811213/13344279035000211528698822656 … 11966680679735571416823/13344279035000211528698822656 | 0.042597638 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | same q | 1 | 74108094667162465/4966281438688031277056 … 296432378668681255/19865125754752125108224 | 0.70882863 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | same q | 2 | 11966680679732936811213/13344279035000211528698822656 … 11966680679735571416823/13344279035000211528698822656 | 0.042597638 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 2 | 1 | 261728862911998825/19865125754752125108224 … 65432215728007555/4966281438688031277056 | 0.62584564 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 2 | 2 | 9354658047367835973813/13344279035000211528698822656 … 9354658047370470579423/13344279035000211528698822656 | 0.033299655 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 4 | 1 | 261728862911998825/19865125754752125108224 … 65432215728007555/4966281438688031277056 | 0.62584564 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 4 | 2 | 9354658047367835973813/13344279035000211528698822656 … 9354658047370470579423/13344279035000211528698822656 | 0.033299655 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 8 | 1 | 431084675732624165/39730251509504250216448 … 431084675732686955/39730251509504250216448 | 0.51540449 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 8 | 2 | 116547404525277966387/208504359921878305135919104 … 3729516944810212227189/6672139517500105764349411328 | 0.026551826 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 16 | 1 | 431084675732624165/39730251509504250216448 … 431084675732686955/39730251509504250216448 | 0.51540449 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 16 | 2 | 116547404525277966387/208504359921878305135919104 … 3729516944810212227189/6672139517500105764349411328 | 0.026551826 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 32 | 1 | 431084675732624165/39730251509504250216448 … 431084675732686955/39730251509504250216448 | 0.51540449 | True |
| 4 | quartic-8 | invL_chi_neg4 | 900 | 32 | 2 | 116547404525277966387/208504359921878305135919104 … 3729516944810212227189/6672139517500105764349411328 | 0.026551826 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | reflection | 1 | 483138255449555405/39730251509504250216448 … 483138255449602235/39730251509504250216448 | 0.57763971 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | reflection | 2 | 4020416555728722696939/6672139517500105764349411328 … 1005104138932426291731/1668034879375026441087352832 | 0.028622849 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | same q | 1 | 116099915649697595/9932562877376062554112 … 232199831299418605/19865125754752125108224 | 0.55523586 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | same q | 2 | 183453839703164547573/325470220365858817773142016 … 7521607427831711390463/13344279035000211528698822656 | 0.026774568 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 2 | 1 | 439266886141250195/39730251509504250216448 … 439266886141297025/39730251509504250216448 | 0.52518714 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 2 | 2 | 3415976506965712635939/6672139517500105764349411328 … 853994126741673776481/1668034879375026441087352832 | 0.024319614 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 4 | 1 | 197652110566829695/19865125754752125108224 … 98826055283426555/9932562877376062554112 | 0.47262541 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 4 | 2 | 5414153170896410227413/13344279035000211528698822656 … 5414153170898375167383/13344279035000211528698822656 | 0.019272691 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 8 | 1 | 385286445806573045/39730251509504250216448 … 385286445806619875/39730251509504250216448 | 0.46064816 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 8 | 2 | 647854374841557025821/1668034879375026441087352832 … 2591417499367210573269/6672139517500105764349411328 | 0.01844927 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 16 | 1 | 381946096068174575/39730251509504250216448 … 381946096068221405/39730251509504250216448 | 0.45665445 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 16 | 2 | 2553701210303561616039/6672139517500105764349411328 … 319212651288068010753/834017439687513220543676416 | 0.018180754 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 32 | 1 | 178348647305201905/19865125754752125108224 … 543745875930565/60564407788878430208 | 0.426467 | True |
| 5 | quartic-8 | invL_chi_pos12 | 12 | 32 | 2 | 4316093502241157001393/13344279035000211528698822656 … 4316093502243121941363/13344279035000211528698822656 | 0.015363942 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | reflection | 1 | 493102927788689015/39730251509504250216448 … 12026900677774045/969030524622054883328 | 0.58955346 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | reflection | 2 | 4240536542384934903699/6672139517500105764349411328 … 25856930136499496181/40683777545732352221642752 | 0.030189966 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | same q | 1 | 234176699061767035/19865125754752125108224 … 117088349530895225/9932562877376062554112 | 0.55996295 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | same q | 2 | 7763553342999851143593/13344279035000211528698822656 … 7763553343001816083563/13344279035000211528698822656 | 0.02763582 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 2 | 1 | 412279622147771315/39730251509504250216448 … 412279622147818145/39730251509504250216448 | 0.49292118 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 2 | 2 | 2983751106441113847909/6672139517500105764349411328 … 1491875553221048158947/3336069758750052882174705664 | 0.02124244 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 4 | 1 | 96721864172968265/9932562877376062554112 … 193443728345959945/19865125754752125108224 | 0.46256233 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 4 | 2 | 5244418243117560470313/13344279035000211528698822656 … 5244418243119525410283/13344279035000211528698822656 | 0.018668488 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 8 | 1 | 47942911113460195/4966281438688031277056 … 191771644453864195/19865125754752125108224 | 0.45856405 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 8 | 2 | 5168855231814174201903/13344279035000211528698822656 … 5168855231816139141873/13344279035000211528698822656 | 0.018399507 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 16 | 1 | 89428981164066635/9932562877376062554112 … 178857962328156685/19865125754752125108224 | 0.42768487 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 16 | 2 | 4364223781952379915633/13344279035000211528698822656 … 4364223781954344855603/13344279035000211528698822656 | 0.015535271 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 32 | 1 | 352906950938866625/39730251509504250216448 … 352906950938913455/39730251509504250216448 | 0.42193527 | True |
| 6 | quartic-8 | invL_chi_pos12 | 24 | 32 | 2 | 2121880352824362458769/6672139517500105764349411328 … 1060940176412672464377/3336069758750052882174705664 | 0.01510646 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | reflection | 1 | 500346618224201945/39730251509504250216448 … 500346618224248775/39730251509504250216448 | 0.59821401 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | reflection | 2 | 2179358129997952082697/3336069758750052882174705664 … 4358716259996886635379/6672139517500105764349411328 | 0.031031331 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | same q | 1 | 243374058274060945/19865125754752125108224 … 30421757284260545/2483140719344015638528 | 0.58195566 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | same q | 2 | 8394934590372117522903/13344279035000211528698822656 … 8394934590374082462873/13344279035000211528698822656 | 0.02988334 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 2 | 1 | 4851282677553095/484515262311027441664 … 99451294889850155/9932562877376062554112 | 0.47561555 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 2 | 2 | 5714925278161214844813/13344279035000211528698822656 … 5714925278163179784783/13344279035000211528698822656 | 0.020343345 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 4 | 1 | 389208167458041995/39730251509504250216448 … 389208167458088825/39730251509504250216448 | 0.46533697 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 4 | 2 | 2744548517758094458089/6672139517500105764349411328 … 1372274258879538464037/3336069758750052882174705664 | 0.019539467 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 8 | 1 | 385070337661170455/39730251509504250216448 … 385070337661217285/39730251509504250216448 | 0.46038979 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 8 | 2 | 1346275913672123731437/3336069758750052882174705664 … 2692551827345229932859/6672139517500105764349411328 | 0.019169284 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 16 | 1 | 356918539226678765/39730251509504250216448 … 356918539226725595/39730251509504250216448 | 0.42673152 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 16 | 2 | 1127244920398598277927/3336069758750052882174705664 … 2254489840798179025839/6672139517500105764349411328 | 0.016050556 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 32 | 1 | 356918539226678765/39730251509504250216448 … 356918539226725595/39730251509504250216448 | 0.42673152 | True |
| 7 | quartic-8 | invL_chi_pos12 | 120 | 32 | 2 | 1127244920398598277927/3336069758750052882174705664 … 2254489840798179025839/6672139517500105764349411328 | 0.016050556 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | reflection | 1 | 34972316549291765/2483140719344015638528 … 279778532394357535/19865125754752125108224 | 0.66900598 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | reflection | 2 | 10739066567638741968573/13344279035000211528698822656 … 10739066567640706908543/13344279035000211528698822656 | 0.038227716 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | same q | 1 | 34972316549291765/2483140719344015638528 … 279778532394357535/19865125754752125108224 | 0.66900598 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | same q | 2 | 10739066567638741968573/13344279035000211528698822656 … 10739066567640706908543/13344279035000211528698822656 | 0.038227716 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 2 | 1 | 487657970003881355/39730251509504250216448 … 487657970003928185/39730251509504250216448 | 0.58304348 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 2 | 2 | 1160650951648009882641/1668034879375026441087352832 … 4642603806593022000549/6672139517500105764349411328 | 0.033052433 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 4 | 1 | 487657970003881355/39730251509504250216448 … 487657970003928185/39730251509504250216448 | 0.58304348 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 4 | 2 | 1160650951648009882641/1668034879375026441087352832 … 4642603806593022000549/6672139517500105764349411328 | 0.033052433 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 8 | 1 | 440149120052425175/39730251509504250216448 … 440149120052472005/39730251509504250216448 | 0.52624193 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 8 | 2 | 240512248891922367129/417008719843756610271838208 … 3848195982271740344049/6672139517500105764349411328 | 0.027396747 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 16 | 1 | 440149120052425175/39730251509504250216448 … 440149120052472005/39730251509504250216448 | 0.52624193 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 16 | 2 | 240512248891922367129/417008719843756610271838208 … 3848195982271740344049/6672139517500105764349411328 | 0.027396747 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 32 | 1 | 440149120052425175/39730251509504250216448 … 440149120052472005/39730251509504250216448 | 0.52624193 | True |
| 8 | quartic-8 | invL_chi_pos12 | 720 | 32 | 2 | 240512248891922367129/417008719843756610271838208 … 3848195982271740344049/6672139517500105764349411328 | 0.027396747 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | reflection | 1 | 68851178337005785/4966281438688031277056 … 275404713348046555/19865125754752125108224 | 0.65854731 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | reflection | 2 | 10419539454857202486453/13344279035000211528698822656 … 10419539454859167426423/13344279035000211528698822656 | 0.037090299 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | same q | 1 | 68851178337005785/4966281438688031277056 … 275404713348046555/19865125754752125108224 | 0.65854731 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | same q | 2 | 10419539454857202486453/13344279035000211528698822656 … 10419539454859167426423/13344279035000211528698822656 | 0.037090299 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 2 | 1 | 62643502046107675/4966281438688031277056 … 250574008184454115/19865125754752125108224 | 0.59917217 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 2 | 2 | 8568970354122137153523/13344279035000211528698822656 … 8568970354124102093493/13344279035000211528698822656 | 0.030502852 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 4 | 1 | 62643502046107675/4966281438688031277056 … 250574008184454115/19865125754752125108224 | 0.59917217 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 4 | 2 | 8568970354122137153523/13344279035000211528698822656 … 8568970354124102093493/13344279035000211528698822656 | 0.030502852 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 8 | 1 | 206739676557753115/19865125754752125108224 … 103369838278888265/9932562877376062554112 | 0.49435558 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 8 | 2 | 6816871757663463763743/13344279035000211528698822656 … 6816871757665428703713/13344279035000211528698822656 | 0.02426593 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 16 | 1 | 206739676557753115/19865125754752125108224 … 103369838278888265/9932562877376062554112 | 0.49435558 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 16 | 2 | 6816871757663463763743/13344279035000211528698822656 … 6816871757665428703713/13344279035000211528698822656 | 0.02426593 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 32 | 1 | 206739676557753115/19865125754752125108224 … 103369838278888265/9932562877376062554112 | 0.49435558 | True |
| 9 | quartic-8 | invL_chi_pos12 | 900 | 32 | 2 | 6816871757663463763743/13344279035000211528698822656 … 6816871757665428703713/13344279035000211528698822656 | 0.02426593 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | reflection | 1 | 60060850289952925/4966281438688031277056 … 240243401159835115/19865125754752125108224 | 0.57446963 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | reflection | 2 | 8048493511796617040343/13344279035000211528698822656 … 8048493511798581980313/13344279035000211528698822656 | 0.028650118 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | same q | 1 | 112887113243202305/9932562877376062554112 … 225774226486428025/19865125754752125108224 | 0.53987097 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | same q | 2 | 7172240108833005392613/13344279035000211528698822656 … 7172240108834970332583/13344279035000211528698822656 | 0.02553093 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 2 | 1 | 202716308342943535/19865125754752125108224 … 101358154171483475/9932562877376062554112 | 0.48473491 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 2 | 2 | 5804699551958472546003/13344279035000211528698822656 … 5804699551960437485973/13344279035000211528698822656 | 0.020662914 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 4 | 1 | 193427172790303165/19865125754752125108224 … 48356793197581645/4966281438688031277056 | 0.46252274 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 4 | 2 | 5291790539092688705823/13344279035000211528698822656 … 5291790539094653645793/13344279035000211528698822656 | 0.018837118 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 8 | 1 | 384358220193275195/39730251509504250216448 … 384358220193322025/39730251509504250216448 | 0.45953838 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 8 | 2 | 2617761439509408915009/6672139517500105764349411328 … 1308880719755195692497/3336069758750052882174705664 | 0.018636823 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 16 | 1 | 47454079971449515/4966281438688031277056 … 189816319885821475/19865125754752125108224 | 0.45388848 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 16 | 2 | 5087898803820887791863/13344279035000211528698822656 … 5087898803822852731833/13344279035000211528698822656 | 0.018111327 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 32 | 1 | 9200623207939345/969030524622054883328 … 377225551525559975/39730251509504250216448 | 0.45101057 | True |
| 10 | quartic-8 | invL_chi_pos12 | 30 | 32 | 2 | 2517307279357569732159/6672139517500105764349411328 … 78665852479954756317/208504359921878305135919104 | 0.017921652 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | reflection | 1 | 493514301361029935/39730251509504250216448 … 493514301361076765/39730251509504250216448 | 0.5900453 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | reflection | 2 | 4314026355876097207809/6672139517500105764349411328 … 2157013177938539838897/3336069758750052882174705664 | 0.030713167 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | same q | 1 | 493514301361029935/39730251509504250216448 … 493514301361076765/39730251509504250216448 | 0.5900453 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | same q | 2 | 4314026355876097207809/6672139517500105764349411328 … 2157013177938539838897/3336069758750052882174705664 | 0.030713167 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 2 | 1 | 191957544763007485/19865125754752125108224 … 47989386190757725/4966281438688031277056 | 0.45900857 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 2 | 2 | 5375136897326302808583/13344279035000211528698822656 … 5375136897328267748553/13344279035000211528698822656 | 0.019133805 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 4 | 1 | 4453048509150395/484515262311027441664 … 91287494437594805/9932562877376062554112 | 0.43657302 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 4 | 2 | 4818651985692084020733/13344279035000211528698822656 … 4818651985694048960703/13344279035000211528698822656 | 0.017152893 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 8 | 1 | 4453048509150395/484515262311027441664 … 91287494437594805/9932562877376062554112 | 0.43657302 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 8 | 2 | 4818651985692084020733/13344279035000211528698822656 … 4818651985694048960703/13344279035000211528698822656 | 0.017152893 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 16 | 1 | 4453048509150395/484515262311027441664 … 91287494437594805/9932562877376062554112 | 0.43657302 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 16 | 2 | 4818651985692084020733/13344279035000211528698822656 … 4818651985694048960703/13344279035000211528698822656 | 0.017152893 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 32 | 1 | 180249440054356645/19865125754752125108224 … 45062360013595015/4966281438688031277056 | 0.43101217 | True |
| 11 | quartic-8 | invL_chi_pos12 | 210 | 32 | 2 | 4715073532649155189773/13344279035000211528698822656 … 4715073532651120129743/13344279035000211528698822656 | 0.016784186 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | unsigned | 1 | 613340987314130915/39730251509504250216448 … 613340987314177745/39730251509504250216448 | 0.73330999 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | unsigned | 2 | 3001804246740578685987/3336069758750052882174705664 … 6003608493482139841959/6672139517500105764349411328 | 0.042741934 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | reflection | 1 | 513189470887659125/39730251509504250216448 … 513189470887705955/39730251509504250216448 | 0.61356892 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | reflection | 2 | 2327815001895890705037/3336069758750052882174705664 … 4655630003792763880059/6672139517500105764349411328 | 0.033145171 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | same q | 1 | 513189470887659125/39730251509504250216448 … 513189470887705955/39730251509504250216448 | 0.61356892 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | same q | 2 | 2327815001895890705037/3336069758750052882174705664 … 4655630003792763880059/6672139517500105764349411328 | 0.033145171 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 2 | 1 | 432216303401735825/39730251509504250216448 … 432216303401782655/39730251509504250216448 | 0.51675746 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 2 | 2 | 909069114700305157641/1668034879375026441087352832 … 3636276458802203100549/6672139517500105764349411328 | 0.025888012 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 4 | 1 | 52250173997424025/4966281438688031277056 … 209000695989719515/19865125754752125108224 | 0.49976213 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 4 | 2 | 6788214494798695645953/13344279035000211528698822656 … 6788214494800660585923/13344279035000211528698822656 | 0.024163919 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 8 | 1 | 52250173997424025/4966281438688031277056 … 209000695989719515/19865125754752125108224 | 0.49976213 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 8 | 2 | 6788214494798695645953/13344279035000211528698822656 … 6788214494800660585923/13344279035000211528698822656 | 0.024163919 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 16 | 1 | 407782592195045585/39730251509504250216448 … 407782592195092415/39730251509504250216448 | 0.48754454 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 16 | 2 | 410268123156464440623/834017439687513220543676416 … 3282144985252697994969/6672139517500105764349411328 | 0.023366818 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 32 | 1 | 407782592195045585/39730251509504250216448 … 407782592195092415/39730251509504250216448 | 0.48754454 | True |
| 12 | quartic-8 | invL_chi_pos12 | 450 | 32 | 2 | 410268123156464440623/834017439687513220543676416 … 3282144985252697994969/6672139517500105764349411328 | 0.023366818 | True |
| 13 | quartic-8 | mobius_zeta | 12 | unsigned | 1 | 447874879234719895/19865125754752125108224 … 223937439617383415/9932562877376062554112 | 1.0709577 | False |
| 13 | quartic-8 | mobius_zeta | 12 | unsigned | 2 | 20603326012120404796803/13344279035000211528698822656 … 20603326012124343488133/13344279035000211528698822656 | 0.073341392 | True |
| 13 | quartic-8 | mobius_zeta | 12 | reflection | 1 | 689601101669015795/39730251509504250216448 … 689601101669109665/39730251509504250216448 | 0.82448652 | True |
| 13 | quartic-8 | mobius_zeta | 12 | reflection | 2 | 3588567135531146095467/3336069758750052882174705664 … 7177134271064261536599/6672139517500105764349411328 | 0.051096703 | True |
| 13 | quartic-8 | mobius_zeta | 12 | same q | 1 | 605423716634430575/39730251509504250216448 … 605423716634524445/39730251509504250216448 | 0.72384411 | True |
| 13 | quartic-8 | mobius_zeta | 12 | same q | 2 | 1471552041615655920711/1668034879375026441087352832 … 5886208166464593028509/6672139517500105764349411328 | 0.041906118 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 2 | 1 | 475422815975212595/39730251509504250216448 … 475422815975306465/39730251509504250216448 | 0.56841514 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 2 | 2 | 2003930729028953369127/3336069758750052882174705664 … 4007861458059876083919/6672139517500105764349411328 | 0.028533465 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 4 | 1 | 423900760390647365/39730251509504250216448 … 423900760390741235/39730251509504250216448 | 0.50681541 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 4 | 2 | 3236161849554514689249/6672139517500105764349411328 … 1618080924778242017457/3336069758750052882174705664 | 0.023039447 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 8 | 1 | 413964738322366385/39730251509504250216448 … 413964738322460255/39730251509504250216448 | 0.49493591 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 8 | 2 | 774936811255332607791/1668034879375026441087352832 … 3099747245023299776829/6672139517500105764349411328 | 0.02206826 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 16 | 1 | 412605901512388745/39730251509504250216448 … 412605901512482615/39730251509504250216448 | 0.49331128 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 16 | 2 | 771476655488910193641/1668034879375026441087352832 … 3085906621957610120229/6672139517500105764349411328 | 0.021969723 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 32 | 1 | 382023374751693185/39730251509504250216448 … 382023374751787055/39730251509504250216448 | 0.45674684 | True |
| 13 | quartic-8 | mobius_zeta | 12 | 32 | 2 | 80972626802140543197/208504359921878305135919104 … 2591124057670466727969/6672139517500105764349411328 | 0.018447181 | True |
| 14 | quartic-8 | mobius_zeta | 24 | unsigned | 1 | 447874879234719895/19865125754752125108224 … 223937439617383415/9932562877376062554112 | 1.0709577 | False |
| 14 | quartic-8 | mobius_zeta | 24 | unsigned | 2 | 20603326012120404796803/13344279035000211528698822656 … 20603326012124343488133/13344279035000211528698822656 | 0.073341392 | True |
| 14 | quartic-8 | mobius_zeta | 24 | reflection | 1 | 660377170756365755/39730251509504250216448 … 660377170756459625/39730251509504250216448 | 0.78954641 | True |
| 14 | quartic-8 | mobius_zeta | 24 | reflection | 2 | 6849972595591650904869/6672139517500105764349411328 … 3424986297796810125267/3336069758750052882174705664 | 0.048767517 | True |
| 14 | quartic-8 | mobius_zeta | 24 | same q | 1 | 570310429610077625/39730251509504250216448 … 570310429610171495/39730251509504250216448 | 0.68186269 | True |
| 14 | quartic-8 | mobius_zeta | 24 | same q | 2 | 5506483247348316711429/6672139517500105764349411328 … 2753241623675143028547/3336069758750052882174705664 | 0.039202714 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 2 | 1 | 228119540912921665/19865125754752125108224 … 28514942614121075/2483140719344015638528 | 0.54547908 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 2 | 2 | 7544680185034577579883/13344279035000211528698822656 … 7544680185038516271213/13344279035000211528698822656 | 0.0268567 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 4 | 1 | 423520314691040105/39730251509504250216448 … 423520314691133975/39730251509504250216448 | 0.50636055 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 4 | 2 | 3263958547486504937349/6672139517500105764349411328 … 1631979273744237141507/3336069758750052882174705664 | 0.023237342 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 8 | 1 | 416546286413217485/39730251509504250216448 … 416546286413311355/39730251509504250216448 | 0.49802241 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 8 | 2 | 3161456288263902648999/6672139517500105764349411328 … 395182036033233999333/834017439687513220543676416 | 0.02250759 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 16 | 1 | 384336436308098435/39730251509504250216448 … 384336436308192305/39730251509504250216448 | 0.45951233 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 16 | 2 | 2647295436852413611299/6672139517500105764349411328 … 661823859213595739241/1668034879375026441087352832 | 0.018847086 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 32 | 1 | 368833306108581125/39730251509504250216448 … 368833306108674995/39730251509504250216448 | 0.4409768 | True |
| 14 | quartic-8 | mobius_zeta | 24 | 32 | 2 | 9645960309725752719/26063044990234788141989888 … 60228435104677122969/162735110182929408886571008 | 0.017580339 | True |
| 15 | quartic-8 | mobius_zeta | 120 | unsigned | 1 | 447874879234719895/19865125754752125108224 … 223937439617383415/9932562877376062554112 | 1.0709577 | False |
| 15 | quartic-8 | mobius_zeta | 120 | unsigned | 2 | 20603326012120404796803/13344279035000211528698822656 … 20603326012124343488133/13344279035000211528698822656 | 0.073341392 | True |
| 15 | quartic-8 | mobius_zeta | 120 | reflection | 1 | 4090106751251395/242257631155513720832 … 335388753602661325/19865125754752125108224 | 0.80198105 | True |
| 15 | quartic-8 | mobius_zeta | 120 | reflection | 2 | 13943670036591008038983/13344279035000211528698822656 … 13943670036594946730313/13344279035000211528698822656 | 0.049635101 | True |
| 15 | quartic-8 | mobius_zeta | 120 | same q | 1 | 583923312589979285/39730251509504250216448 … 583923312590073155/39730251509504250216448 | 0.69813824 | True |
| 15 | quartic-8 | mobius_zeta | 120 | same q | 2 | 1456333193030814281421/1668034879375026441087352832 … 5825332772125226471349/6672139517500105764349411328 | 0.041472723 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 2 | 1 | 447636346939766915/39730251509504250216448 … 447636346939860785/39730251509504250216448 | 0.53519366 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 2 | 2 | 3812016164041279221909/6672139517500105764349411328 … 1906008082021624283787/3336069758750052882174705664 | 0.027139169 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 4 | 1 | 434377377166137335/39730251509504250216448 … 434377377166231205/39730251509504250216448 | 0.51934124 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 4 | 2 | 3565622823218856600249/6672139517500105764349411328 … 1782811411610412972957/3336069758750052882174705664 | 0.025385003 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 8 | 1 | 206194232326609765/19865125754752125108224 … 51548558081664175/4966281438688031277056 | 0.49305132 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 8 | 2 | 6595894286604829319253/13344279035000211528698822656 … 6595894286608768010583/13344279035000211528698822656 | 0.023479319 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 16 | 1 | 387579075492344015/39730251509504250216448 … 387579075492437885/39730251509504250216448 | 0.46338923 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 16 | 2 | 1437218010416217054627/3336069758750052882174705664 … 2874436020834403454919/6672139517500105764349411328 | 0.020464185 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 32 | 1 | 387579075492344015/39730251509504250216448 … 387579075492437885/39730251509504250216448 | 0.46338923 | True |
| 15 | quartic-8 | mobius_zeta | 120 | 32 | 2 | 1437218010416217054627/3336069758750052882174705664 … 2874436020834403454919/6672139517500105764349411328 | 0.020464185 | True |
| 16 | quartic-8 | mobius_zeta | 720 | unsigned | 1 | 447874879234719895/19865125754752125108224 … 223937439617383415/9932562877376062554112 | 1.0709577 | False |
| 16 | quartic-8 | mobius_zeta | 720 | unsigned | 2 | 20603326012120404796803/13344279035000211528698822656 … 20603326012124343488133/13344279035000211528698822656 | 0.073341392 | True |
| 16 | quartic-8 | mobius_zeta | 720 | reflection | 1 | 774745010860485875/39730251509504250216448 … 774745010860579745/39730251509504250216448 | 0.92628451 | True |
| 16 | quartic-8 | mobius_zeta | 720 | reflection | 2 | 8873131724358171440289/6672139517500105764349411328 … 4436565862180070392977/3336069758750052882174705664 | 0.063171144 | True |
| 16 | quartic-8 | mobius_zeta | 720 | same q | 1 | 774745010860485875/39730251509504250216448 … 774745010860579745/39730251509504250216448 | 0.92628451 | True |
| 16 | quartic-8 | mobius_zeta | 720 | same q | 2 | 8873131724358171440289/6672139517500105764349411328 … 4436565862180070392977/3336069758750052882174705664 | 0.063171144 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 2 | 1 | 158532781710934505/9932562877376062554112 … 317065563421915945/19865125754752125108224 | 0.75816667 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 2 | 2 | 14902318440521595547233/13344279035000211528698822656 … 14902318440525534238563/13344279035000211528698822656 | 0.053047589 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 4 | 1 | 158532781710934505/9932562877376062554112 … 317065563421915945/19865125754752125108224 | 0.75816667 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 4 | 2 | 14902318440521595547233/13344279035000211528698822656 … 14902318440525534238563/13344279035000211528698822656 | 0.053047589 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 8 | 1 | 572515806663449285/39730251509504250216448 … 572515806663543155/39730251509504250216448 | 0.68449944 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 8 | 2 | 801287849279947228563/834017439687513220543676416 … 6410302794241547174169/6672139517500105764349411328 | 0.045637343 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 16 | 1 | 572515806663449285/39730251509504250216448 … 572515806663543155/39730251509504250216448 | 0.68449944 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 16 | 2 | 801287849279947228563/834017439687513220543676416 … 6410302794241547174169/6672139517500105764349411328 | 0.045637343 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 32 | 1 | 572515806663449285/39730251509504250216448 … 572515806663543155/39730251509504250216448 | 0.68449944 | True |
| 16 | quartic-8 | mobius_zeta | 720 | 32 | 2 | 801287849279947228563/834017439687513220543676416 … 6410302794241547174169/6672139517500105764349411328 | 0.045637343 | True |
| 17 | quartic-8 | mobius_zeta | 900 | unsigned | 1 | 447874879234719895/19865125754752125108224 … 223937439617383415/9932562877376062554112 | 1.0709577 | False |
| 17 | quartic-8 | mobius_zeta | 900 | unsigned | 2 | 20603326012120404796803/13344279035000211528698822656 … 20603326012124343488133/13344279035000211528698822656 | 0.073341392 | True |
| 17 | quartic-8 | mobius_zeta | 900 | reflection | 1 | 773287092263833805/39730251509504250216448 … 773287092263927675/39730251509504250216448 | 0.92454143 | True |
| 17 | quartic-8 | mobius_zeta | 900 | reflection | 2 | 8742887011044918754029/6672139517500105764349411328 … 4371443505523444049847/3336069758750052882174705664 | 0.062243883 | True |
| 17 | quartic-8 | mobius_zeta | 900 | same q | 1 | 773287092263833805/39730251509504250216448 … 773287092263927675/39730251509504250216448 | 0.92454143 | True |
| 17 | quartic-8 | mobius_zeta | 900 | same q | 2 | 8742887011044918754029/6672139517500105764349411328 … 4371443505523444049847/3336069758750052882174705664 | 0.062243883 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 2 | 1 | 167708632379805755/9932562877376062554112 … 335417264759658445/19865125754752125108224 | 0.80204922 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 2 | 2 | 13651932968090466333753/13344279035000211528698822656 … 13651932968094405025083/13344279035000211528698822656 | 0.048596608 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 4 | 1 | 167708632379805755/9932562877376062554112 … 335417264759658445/19865125754752125108224 | 0.80204922 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 4 | 2 | 13651932968090466333753/13344279035000211528698822656 … 13651932968094405025083/13344279035000211528698822656 | 0.048596608 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 8 | 1 | 497315083037324405/39730251509504250216448 … 497315083037418275/39730251509504250216448 | 0.59458951 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 8 | 2 | 2546087006780292076437/3336069758750052882174705664 … 5092174013562553498539/6672139517500105764349411328 | 0.036253091 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 16 | 1 | 497315083037324405/39730251509504250216448 … 497315083037418275/39730251509504250216448 | 0.59458951 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 16 | 2 | 2546087006780292076437/3336069758750052882174705664 … 5092174013562553498539/6672139517500105764349411328 | 0.036253091 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 32 | 1 | 497315083037324405/39730251509504250216448 … 497315083037418275/39730251509504250216448 | 0.59458951 | True |
| 17 | quartic-8 | mobius_zeta | 900 | 32 | 2 | 2546087006780292076437/3336069758750052882174705664 … 5092174013562553498539/6672139517500105764349411328 | 0.036253091 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | unsigned | 1 | 2800761044039624623405/439657450133801650133925888 … 11203044176165134715485/1758629800535206600535703552 | 1.0212741 | False |
| 18 | quartic-12 | invL_chi_neg4 | 12 | unsigned | 2 | 3255731811833485263791176111699/7445541223527379686762694438721421312 … 13022927247347985397126347372001/29782164894109518747050777754885685248 | 0.070102427 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | reflection | 1 | 1926320848951087294195/439657450133801650133925888 … 7705283395810985398645/1758629800535206600535703552 | 0.70241681 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | reflection | 2 | 4164267650165924639967775461413/14891082447054759373525388877442842624 … 8328535300345893621897193848031/29782164894109518747050777754885685248 | 0.044832512 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | same q | 1 | 6251197363444117608055/1758629800535206600535703552 … 195349917607836057185/54957181266725206266740736 | 0.56986173 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | same q | 2 | 6382750550013961152337209192151/29782164894109518747050777754885685248 … 1595687637507001373574713029339/7445541223527379686762694438721421312 | 0.034358351 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 2 | 1 | 1189712150740541407315/439657450133801650133925888 … 4758848602968801851125/1758629800535206600535703552 | 0.4338186 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 2 | 2 | 269773593154356251360373729091/1861385305881844921690673609680355328 … 4316377490483744363727622590661/29782164894109518747050777754885685248 | 0.023235063 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 4 | 1 | 3809043890650411393435/1758629800535206600535703552 … 952260972664261903825/439657450133801650133925888 | 0.34723401 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 4 | 2 | 2983148002461554722143297934321/29782164894109518747050777754885685248 … 1491574001237799532052470429763/14891082447054759373525388877442842624 | 0.016058288 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 8 | 1 | 3140430908656176272725/1758629800535206600535703552 … 1570215454331406247295/879314900267603300267851776 | 0.28628297 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 8 | 2 | 2101383689274395958306177247441/29782164894109518747050777754885685248 … 1050691844644220150133910086323/14891082447054759373525388877442842624 | 0.01131175 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 16 | 1 | 2939843524221090507265/1758629800535206600535703552 … 1469921762113863364565/879314900267603300267851776 | 0.26799735 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 16 | 2 | 1843812223906953037908373762531/29782164894109518747050777754885685248 … 230476527990124672483752085967/3722770611763689843381347219360710656 | 0.0099252426 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 32 | 1 | 669015929727938711065/439657450133801650133925888 … 2676063718918391066125/1758629800535206600535703552 | 0.24395107 | True |
| 18 | quartic-12 | invL_chi_neg4 | 12 | 32 | 2 | 197479081792243629869432816147/3722770611763689843381347219360710656 … 1579832654351993380917105454381/29782164894109518747050777754885685248 | 0.0085042404 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | unsigned | 1 | 2800761044039624623405/439657450133801650133925888 … 11203044176165134715485/1758629800535206600535703552 | 1.0212741 | False |
| 19 | quartic-12 | invL_chi_neg4 | 24 | unsigned | 2 | 3255731811833485263791176111699/7445541223527379686762694438721421312 … 13022927247347985397126347372001/29782164894109518747050777754885685248 | 0.070102427 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | reflection | 1 | 912382973148296673695/219828725066900825066962944 … 7299063785193009611425/1758629800535206600535703552 | 0.66538566 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | reflection | 2 | 3853416310838342186314220513543/14891082447054759373525388877442842624 … 7706832621690728714590083952291/29782164894109518747050777754885685248 | 0.041485886 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | same q | 1 | 2875668505858254338855/879314900267603300267851776 … 5751337011723144899575/1758629800535206600535703552 | 0.52429425 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | same q | 2 | 1433637529069307531227792919119/7445541223527379686762694438721421312 … 5734550116291274466872814601681/29782164894109518747050777754885685248 | 0.030869088 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 2 | 1 | 2034726489944589120155/879314900267603300267851776 … 4069452979895814462175/1758629800535206600535703552 | 0.37097301 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 2 | 2 | 1675349210980595100960175013183/14891082447054759373525388877442842624 … 3350698421975234543881992951571/29782164894109518747050777754885685248 | 0.018036812 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 4 | 1 | 1614951827551780076555/879314900267603300267851776 … 3229903655110196374975/1758629800535206600535703552 | 0.29443935 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 4 | 2 | 560667817372876874303524033159/7445541223527379686762694438721421312 … 2242671269505551839175739057841/29782164894109518747050777754885685248 | 0.012072301 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 8 | 1 | 1481955522340016544065/879314900267603300267851776 … 2963911044686669309995/1758629800535206600535703552 | 0.27019135 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 8 | 2 | 236137208508745052778630796757/3722770611763689843381347219360710656 … 1889097668084004764190689299261/29782164894109518747050777754885685248 | 0.010169014 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 16 | 1 | 336739348444092943475/219828725066900825066962944 … 2693914787559379769665/1758629800535206600535703552 | 0.24557838 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 16 | 2 | 809103153547682801408059617683/14891082447054759373525388877442842624 … 1618206307109409944777762160571/29782164894109518747050777754885685248 | 0.0087108058 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 32 | 1 | 2618135906691223165975/1758629800535206600535703552 … 40908373542154052935/27478590633362603133370368 | 0.23867035 | True |
| 19 | quartic-12 | invL_chi_neg4 | 24 | 32 | 2 | 1519275830656102298818928005081/29782164894109518747050777754885685248 … 759637915335073320390285465143/14891082447054759373525388877442842624 | 0.008178263 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | unsigned | 1 | 2800761044039624623405/439657450133801650133925888 … 11203044176165134715485/1758629800535206600535703552 | 1.0212741 | False |
| 20 | quartic-12 | invL_chi_neg4 | 120 | unsigned | 2 | 3255731811833485263791176111699/7445541223527379686762694438721421312 … 13022927247347985397126347372001/29782164894109518747050777754885685248 | 0.070102427 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | reflection | 1 | 7184900750202615119155/1758629800535206600535703552 … 1796225187552312835255/439657450133801650133925888 | 0.65497851 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | reflection | 2 | 7583427226077149312502083106961/29782164894109518747050777754885685248 … 3791713613045596827231863016083/14891082447054759373525388877442842624 | 0.040821595 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | same q | 1 | 5327593468535427240445/1758629800535206600535703552 … 2663796734271031731155/879314900267603300267851776 | 0.48566561 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | same q | 2 | 5443160904819024937903229799181/29782164894109518747050777754885685248 … 2721580452416534639932436362193/14891082447054759373525388877442842624 | 0.029300539 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 2 | 1 | 1645404129296353751885/879314900267603300267851776 … 3290808258599343725635/1758629800535206600535703552 | 0.29999144 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 2 | 2 | 1266531047944998440889527097743/14891082447054759373525388877442842624 … 2533062095904041223740697120691/29782164894109518747050777754885685248 | 0.013635475 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 4 | 1 | 2889864254238696295855/1758629800535206600535703552 … 361233031780666564715/219828725066900825066962944 | 0.26344122 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 4 | 2 | 2000056424458125413170435564381/29782164894109518747050777754885685248 … 1000028212236084877566039244793/14891082447054759373525388877442842624 | 0.010766305 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 8 | 1 | 637602719978992642105/439657450133801650133925888 … 2550410879922606790285/1758629800535206600535703552 | 0.23249651 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 8 | 2 | 716587862224564242999627613373/14891082447054759373525388877442842624 … 1433175724463172827960898151951/29782164894109518747050777754885685248 | 0.007714786 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 16 | 1 | 2491671317876587834855/1758629800535206600535703552 … 155729457367701503545/109914362533450412533481472 | 0.22714178 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 16 | 2 | 1380278538404373947369278929961/29782164894109518747050777754885685248 … 690139269209209144665460927583/14891082447054759373525388877442842624 | 0.0074300404 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 32 | 1 | 610229011235580530185/439657450133801650133925888 … 2440916044948958342605/1758629800535206600535703552 | 0.22251491 | True |
| 20 | quartic-12 | invL_chi_neg4 | 120 | 32 | 2 | 84029139297753819668723793751/1861385305881844921690673609680355328 … 1344466228778105456661223625221/29782164894109518747050777754885685248 | 0.0072372627 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | unsigned | 1 | 2800761044039624623405/439657450133801650133925888 … 11203044176165134715485/1758629800535206600535703552 | 1.0212741 | False |
| 21 | quartic-12 | invL_chi_neg4 | 720 | unsigned | 2 | 3255731811833485263791176111699/7445541223527379686762694438721421312 … 13022927247347985397126347372001/29782164894109518747050777754885685248 | 0.070102427 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | reflection | 1 | 3810229578363844313405/879314900267603300267851776 … 7620459156734324848675/1758629800535206600535703552 | 0.69468419 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | reflection | 2 | 1067146783249323994572375370427/3722770611763689843381347219360710656 … 8537174266008636298540645888621/29782164894109518747050777754885685248 | 0.045955616 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | same q | 1 | 3566319286847014603745/879314900267603300267851776 … 7132638573700665429355/1758629800535206600535703552 | 0.65021427 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | same q | 2 | 2030679540215377990628554841599/7445541223527379686762694438721421312 … 8122718160875556304475862291601/29782164894109518747050777754885685248 | 0.043724598 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 2 | 1 | 3709752264171888316585/1758629800535206600535703552 … 1854876132089262269225/879314900267603300267851776 | 0.33818254 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 2 | 2 | 3706775420429748925010821148311/29782164894109518747050777754885685248 … 926693855110948316743116018379/7445541223527379686762694438721421312 | 0.019953575 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 4 | 1 | 3551111975684584053295/1758629800535206600535703552 … 443888996961402534395/219828725066900825066962944 | 0.32372083 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 4 | 2 | 3519706773536657584921051165651/29782164894109518747050777754885685248 … 439963346693837740860336761357/3722770611763689843381347219360710656 | 0.018946584 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 8 | 1 | 3369538197759989473225/1758629800535206600535703552 … 1684769098883312847545/879314900267603300267851776 | 0.30716849 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 8 | 2 | 3374336065420892555414514085261/29782164894109518747050777754885685248 … 1687168032717468448688078505233/14891082447054759373525388877442842624 | 0.018164054 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 16 | 1 | 3369538197759989473225/1758629800535206600535703552 … 1684769098883312847545/879314900267603300267851776 | 0.30716849 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 16 | 2 | 3374336065420892555414514085261/29782164894109518747050777754885685248 … 1687168032717468448688078505233/14891082447054759373525388877442842624 | 0.018164054 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 32 | 1 | 3358860703726918935265/1758629800535206600535703552 … 1679430351866777578565/879314900267603300267851776 | 0.30619512 | True |
| 21 | quartic-12 | invL_chi_neg4 | 720 | 32 | 2 | 3369687177304336179033149896111/29782164894109518747050777754885685248 … 842421794329595130248698205329/7445541223527379686762694438721421312 | 0.018139029 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | unsigned | 1 | 2800761044039624623405/439657450133801650133925888 … 11203044176165134715485/1758629800535206600535703552 | 1.0212741 | False |
| 22 | quartic-12 | invL_chi_neg4 | 900 | unsigned | 2 | 3255731811833485263791176111699/7445541223527379686762694438721421312 … 13022927247347985397126347372001/29782164894109518747050777754885685248 | 0.070102427 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | reflection | 1 | 8085614322791736052945/1758629800535206600535703552 … 4042807161399186137405/879314900267603300267851776 | 0.73708793 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | reflection | 2 | 9576656118251920186939726209031/29782164894109518747050777754885685248 … 2394164029566491132225342283559/7445541223527379686762694438721421312 | 0.051551147 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | same q | 1 | 7758514167145880948215/1758629800535206600535703552 … 242453567723516161565/54957181266725206266740736 | 0.70726935 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | same q | 2 | 9383877322715651631436068058201/29782164894109518747050777754885685248 … 4691938661364847986698855491703/14891082447054759373525388877442842624 | 0.050513419 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 2 | 1 | 939782867808598504285/439657450133801650133925888 … 3759131471241030239005/1758629800535206600535703552 | 0.34268397 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 2 | 2 | 1914698235030250679632978810553/14891082447054759373525388877442842624 … 3829396470074545701227600546311/29782164894109518747050777754885685248 | 0.020613644 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 4 | 1 | 3614691108576298950745/1758629800535206600535703552 … 1807345554291467586305/879314900267603300267851776 | 0.32951673 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 4 | 2 | 3713091540851825305940140725001/29782164894109518747050777754885685248 … 1856545770432934823950891825103/14891082447054759373525388877442842624 | 0.019987575 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 8 | 1 | 3602915762754968726605/1758629800535206600535703552 … 1801457881380802474235/879314900267603300267851776 | 0.32844328 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 8 | 2 | 3707707360122628015872793170271/29782164894109518747050777754885685248 … 926926840034168089458609023869/7445541223527379686762694438721421312 | 0.019958592 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 16 | 1 | 27868152373266325085/13739295316681301566685184 … 3567123503784725832745/1758629800535206600535703552 | 0.32518045 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 16 | 2 | 1845749813913738971576739723413/14891082447054759373525388877442842624 … 3691499627841522285115122372031/29782164894109518747050777754885685248 | 0.019871345 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 32 | 1 | 27868152373266325085/13739295316681301566685184 … 3567123503784725832745/1758629800535206600535703552 | 0.32518045 | True |
| 22 | quartic-12 | invL_chi_neg4 | 900 | 32 | 2 | 1845749813913738971576739723413/14891082447054759373525388877442842624 … 3691499627841522285115122372031/29782164894109518747050777754885685248 | 0.019871345 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | reflection | 1 | 2793196152576405725345/879314900267603300267851776 … 2793196152578894050205/879314900267603300267851776 | 0.50925782 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | reflection | 2 | 2693182348300481824141444344563/14891082447054759373525388877442842624 … 2693182348305747905649329141183/14891082447054759373525388877442842624 | 0.028994805 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | same q | 1 | 5005100771965351937635/1758629800535206600535703552 … 5005100771970328587355/1758629800535206600535703552 | 0.45626705 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | same q | 2 | 4605180262860064612108377385651/29782164894109518747050777754885685248 … 4605180262870596775124146978891/29782164894109518747050777754885685248 | 0.024789689 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 2 | 1 | 4259714555474745937675/1758629800535206600535703552 … 4259714555479722587395/1758629800535206600535703552 | 0.38831733 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 2 | 2 | 3632351982246761376544577800591/29782164894109518747050777754885685248 … 3632351982257293539560347393831/29782164894109518747050777754885685248 | 0.019552954 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 4 | 1 | 1753311883142976070355/879314900267603300267851776 … 1753311883145464395215/879314900267603300267851776 | 0.31966527 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 4 | 2 | 648027404115958762444571516389/7445541223527379686762694438721421312 … 648027404118591803198513914699/7445541223527379686762694438721421312 | 0.013953328 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 8 | 1 | 744112346617566273235/439657450133801650133925888 … 744112346618810435665/439657450133801650133925888 | 0.27133435 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 8 | 2 | 465022889998405235478464541499/7445541223527379686762694438721421312 … 465022890001038276232406939809/7445541223527379686762694438721421312 | 0.010012874 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 16 | 1 | 1346390615921031283715/879314900267603300267851776 … 1346390615923519608575/879314900267603300267851776 | 0.24547505 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 16 | 2 | 736910882607289733156813772773/14891082447054759373525388877442842624 … 736910882612555814664698569393/14891082447054759373525388877442842624 | 0.0079335837 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 32 | 1 | 1310776483087577497355/879314900267603300267851776 … 1310776483090065822215/879314900267603300267851776 | 0.23898185 | True |
| 23 | quartic-12 | invL_chi_pos12 | 12 | 32 | 2 | 704729837175816851123824302203/14891082447054759373525388877442842624 … 704729837181082932631709098823/14891082447054759373525388877442842624 | 0.0075871225 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | reflection | 1 | 1437877092406944718795/439657450133801650133925888 … 1437877092408188881225/439657450133801650133925888 | 0.52430987 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | reflection | 2 | 2827841938910735617872059013263/14891082447054759373525388877442842624 … 2827841938916001699379943809883/14891082447054759373525388877442842624 | 0.030444551 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | same q | 1 | 4912028131452279371485/1758629800535206600535703552 … 4912028131457256021205/1758629800535206600535703552 | 0.44778251 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | same q | 2 | 4629804091664074120918345791181/29782164894109518747050777754885685248 … 4629804091674606283934115384421/29782164894109518747050777754885685248 | 0.024922239 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 2 | 1 | 114692782125842440205/54957181266725206266740736 … 458771128503991842035/219828725066900825066962944 | 0.33457412 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 2 | 2 | 1395898962009428509683928668623/14891082447054759373525388877442842624 … 1395898962014694591191813465243/14891082447054759373525388877442842624 | 0.01502825 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 4 | 1 | 754167878852438358175/439657450133801650133925888 … 754167878853682520605/439657450133801650133925888 | 0.27500102 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 4 | 2 | 59713748583385311880278213113/930692652940922460845336804840177664 … 238854994334857767898084051607/3722770611763689843381347219360710656 | 0.010286053 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 8 | 1 | 675935622450053503195/439657450133801650133925888 … 675935622451297665625/439657450133801650133925888 | 0.24647428 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 8 | 2 | 373205017312935714317761366429/7445541223527379686762694438721421312 … 373205017315568755071703764739/7445541223527379686762694438721421312 | 0.0080358516 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 16 | 1 | 1315138736562930306125/879314900267603300267851776 … 1315138736565418630985/879314900267603300267851776 | 0.23977718 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 16 | 2 | 89221972588958267106511551361/1861385305881844921690673609680355328 … 178443945179233054589994301877/3722770611763689843381347219360710656 | 0.0076845112 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 32 | 1 | 2431450609145121313645/1758629800535206600535703552 … 2431450609150097963365/1758629800535206600535703552 | 0.22165204 | True |
| 24 | quartic-12 | invL_chi_pos12 | 24 | 32 | 2 | 1134377195091308148633455221951/29782164894109518747050777754885685248 … 1134377195101840311649224815191/29782164894109518747050777754885685248 | 0.0061063533 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | reflection | 1 | 6020986833686308544305/1758629800535206600535703552 … 6020986833691285194025/1758629800535206600535703552 | 0.54887564 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | reflection | 2 | 6120070273328553330511824851701/29782164894109518747050777754885685248 … 6120070273339085493527594444941/29782164894109518747050777754885685248 | 0.032944343 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | same q | 1 | 5071739972908873613965/1758629800535206600535703552 … 5071739972913850263685/1758629800535206600535703552 | 0.4623419 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | same q | 2 | 5074327941167623742340280997341/29782164894109518747050777754885685248 … 5074327941178155905356050590581/29782164894109518747050777754885685248 | 0.027315111 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 2 | 1 | 3163198737496891859395/1758629800535206600535703552 … 3163198737501868509115/1758629800535206600535703552 | 0.2883585 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 2 | 2 | 2365952128262401412544562181731/29782164894109518747050777754885685248 … 2365952128272933575560331774971/29782164894109518747050777754885685248 | 0.012735922 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 4 | 1 | 2755839394522115316205/1758629800535206600535703552 … 2755839394527091965925/1758629800535206600535703552 | 0.25122345 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 4 | 2 | 1750642131149486716509207198751/29782164894109518747050777754885685248 … 1750642131160018879524976791991/29782164894109518747050777754885685248 | 0.0094237079 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 8 | 1 | 2662718027468996159845/1758629800535206600535703552 … 2662718027473972809565/1758629800535206600535703552 | 0.24273447 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 8 | 2 | 1655859173848924289133032663071/29782164894109518747050777754885685248 … 1655859173859456452148802256311/29782164894109518747050777754885685248 | 0.0089134912 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 16 | 1 | 1223897724971831728385/879314900267603300267851776 … 1223897724974320053245/879314900267603300267851776 | 0.22314204 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 16 | 2 | 686178485813440782340094089523/14891082447054759373525388877442842624 … 686178485818706863847978886143/14891082447054759373525388877442842624 | 0.0073873986 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 32 | 1 | 1214983632575264900705/879314900267603300267851776 … 1214983632577753225565/879314900267603300267851776 | 0.22151682 | True |
| 25 | quartic-12 | invL_chi_pos12 | 120 | 32 | 2 | 339883879453382106886988743309/7445541223527379686762694438721421312 … 339883879456015147640931141619/7445541223527379686762694438721421312 | 0.0073183807 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | reflection | 1 | 6086207966476962700285/1758629800535206600535703552 … 6086207966481939350005/1758629800535206600535703552 | 0.55482122 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | reflection | 2 | 6282269672224674705464830642231/29782164894109518747050777754885685248 … 6282269672235206868480600235471/29782164894109518747050777754885685248 | 0.033817462 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | same q | 1 | 1485590202717490306885/439657450133801650133925888 … 1485590202718734469315/439657450133801650133925888 | 0.54170806 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | same q | 2 | 385943061204190437449911591021/1861385305881844921690673609680355328 … 771886122409697395276794381197/3722770611763689843381347219360710656 | 0.033240509 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 2 | 1 | 97517258970116290655/54957181266725206266740736 … 390069035881087243835/219828725066900825066962944 | 0.28447083 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 2 | 2 | 641129533930508530589788728349/7445541223527379686762694438721421312 … 641129533933141571343731126659/7445541223527379686762694438721421312 | 0.013804803 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 4 | 1 | 1499734598805340644005/879314900267603300267851776 … 1499734598807828968865/879314900267603300267851776 | 0.27343285 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 4 | 2 | 304198540741744911548657044457/3722770611763689843381347219360710656 … 76049635185765357981407060903/930692652940922460845336804840177664 | 0.013100008 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 8 | 1 | 1499734598805340644005/879314900267603300267851776 … 1499734598807828968865/879314900267603300267851776 | 0.27343285 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 8 | 2 | 304198540741744911548657044457/3722770611763689843381347219360710656 … 76049635185765357981407060903/930692652940922460845336804840177664 | 0.013100008 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 16 | 1 | 1499734598805340644005/879314900267603300267851776 … 1499734598807828968865/879314900267603300267851776 | 0.27343285 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 16 | 2 | 304198540741744911548657044457/3722770611763689843381347219360710656 … 76049635185765357981407060903/930692652940922460845336804840177664 | 0.013100008 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 32 | 1 | 1483079756442110327375/879314900267603300267851776 … 1483079756444598652235/879314900267603300267851776 | 0.27039632 | True |
| 26 | quartic-12 | invL_chi_pos12 | 720 | 32 | 2 | 1209846686849073673723160497793/14891082447054759373525388877442842624 … 1209846686854339755231045294413/14891082447054759373525388877442842624 | 0.013025211 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | reflection | 1 | 3259397237990857558595/879314900267603300267851776 … 3259397237993345883455/879314900267603300267851776 | 0.59425599 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | reflection | 2 | 3594797583842257287056615015543/14891082447054759373525388877442842624 … 3594797583847523368564499812163/14891082447054759373525388877442842624 | 0.038701596 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | same q | 1 | 6371665504841289403555/1758629800535206600535703552 … 6371665504846266053275/1758629800535206600535703552 | 0.58084365 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | same q | 2 | 7105433086377264819335898683101/29782164894109518747050777754885685248 … 7105433086387796982351668276341/29782164894109518747050777754885685248 | 0.038248552 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 2 | 1 | 3239129405683674020455/1758629800535206600535703552 … 3239129405688650670175/1758629800535206600535703552 | 0.29528037 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 2 | 2 | 2953692010702028196618545117191/29782164894109518747050777754885685248 … 2953692010712560359634314710431/29782164894109518747050777754885685248 | 0.015899726 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 4 | 1 | 3229464980464489380355/1758629800535206600535703552 … 3229464980469466030075/1758629800535206600535703552 | 0.29439936 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 4 | 2 | 2949216320458536781324607983201/29782164894109518747050777754885685248 … 2949216320469068944340377576441/29782164894109518747050777754885685248 | 0.015875634 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 8 | 1 | 1601465563916749679435/879314900267603300267851776 … 1601465563919238004295/879314900267603300267851776 | 0.29198052 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 8 | 2 | 734301516373605560060329413079/7445541223527379686762694438721421312 … 734301516376238600814271811389/7445541223527379686762694438721421312 | 0.015810983 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 16 | 1 | 1601465563916749679435/879314900267603300267851776 … 1601465563919238004295/879314900267603300267851776 | 0.29198052 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 16 | 2 | 734301516373605560060329413079/7445541223527379686762694438721421312 … 734301516376238600814271811389/7445541223527379686762694438721421312 | 0.015810983 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 32 | 1 | 1601465563916749679435/879314900267603300267851776 … 1601465563919238004295/879314900267603300267851776 | 0.29198052 | True |
| 27 | quartic-12 | invL_chi_pos12 | 900 | 32 | 2 | 734301516373605560060329413079/7445541223527379686762694438721421312 … 734301516376238600814271811389/7445541223527379686762694438721421312 | 0.015810983 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | reflection | 1 | 2838649962531329097515/879314900267603300267851776 … 2838649962533817422375/879314900267603300267851776 | 0.517545 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | reflection | 2 | 2756678954085188559790867863443/14891082447054759373525388877442842624 … 2756678954090454641298752660063/14891082447054759373525388877442842624 | 0.02967841 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | same q | 1 | 4790638974751979027875/1758629800535206600535703552 … 4790638974756955677595/1758629800535206600535703552 | 0.43671662 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | same q | 2 | 4478906107148277284735481608431/29782164894109518747050777754885685248 … 4478906107158809447751251201671/29782164894109518747050777754885685248 | 0.024109955 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 2 | 1 | 3441860463650068446595/1758629800535206600535703552 … 3441860463655045096315/1758629800535206600535703552 | 0.31376142 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 2 | 2 | 2533807365523926816135358292431/29782164894109518747050777754885685248 … 2533807365534458979151127885671/29782164894109518747050777754885685248 | 0.013639487 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 4 | 1 | 2932926446918421485665/1758629800535206600535703552 … 2932926446923398135385/1758629800535206600535703552 | 0.26736678 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 4 | 2 | 1842157146033290683207884194131/29782164894109518747050777754885685248 … 1842157146043822846223653787371/29782164894109518747050777754885685248 | 0.0099163333 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 8 | 1 | 1347408408750222267575/879314900267603300267851776 … 1347408408752710592435/879314900267603300267851776 | 0.24566061 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 8 | 2 | 46423533721381669681570532483/930692652940922460845336804840177664 … 185694134886843199103253329087/3722770611763689843381347219360710656 | 0.0079967334 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 16 | 1 | 2491248755930162751565/1758629800535206600535703552 … 2491248755935139401285/1758629800535206600535703552 | 0.22710326 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 16 | 2 | 1210603859042779693458917363371/29782164894109518747050777754885685248 … 1210603859053311856474686956611/29782164894109518747050777754885685248 | 0.0065166815 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 32 | 1 | 2405503102688060306785/1758629800535206600535703552 … 2405503102693036956505/1758629800535206600535703552 | 0.21928665 | True |
| 28 | quartic-12 | invL_chi_pos12 | 30 | 32 | 2 | 1120581983744552691841568604151/29782164894109518747050777754885685248 … 1120581983755084854857338197391/29782164894109518747050777754885685248 | 0.0060320937 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | reflection | 1 | 6042020785791901864765/1758629800535206600535703552 … 6042020785796878514485/1758629800535206600535703552 | 0.5507931 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | reflection | 2 | 6179120219752693813593468247801/29782164894109518747050777754885685248 … 6179120219763225976609237841041/29782164894109518747050777754885685248 | 0.033262209 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | same q | 1 | 2685147133916546412785/879314900267603300267851776 … 2685147133919034737645/879314900267603300267851776 | 0.48955824 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | same q | 2 | 2767914476170990560890806371293/14891082447054759373525388877442842624 … 2767914476176256642398691167913/14891082447054759373525388877442842624 | 0.029799372 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 2 | 1 | 698355045151368216115/439657450133801650133925888 … 698355045152612378545/439657450133801650133925888 | 0.25464933 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 2 | 2 | 878395490117049586543709282813/14891082447054759373525388877442842624 … 878395490122315668051594079433/14891082447054759373525388877442842624 | 0.0094568072 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 4 | 1 | 2653044103131759122065/1758629800535206600535703552 … 2653044103136735771785/1758629800535206600535703552 | 0.24185259 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 4 | 2 | 1603807777085104415246436928921/29782164894109518747050777754885685248 … 1603807777095636578262206522161/29782164894109518747050777754885685248 | 0.0086332985 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 8 | 1 | 327614624202175168565/219828725066900825066962944 … 81903656050699312445/54957181266725206266740736 | 0.23892387 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 8 | 2 | 396619232451673015504484533279/7445541223527379686762694438721421312 … 396619232454306056258426931589/7445541223527379686762694438721421312 | 0.0085400065 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 16 | 1 | 1257215063971768609715/879314900267603300267851776 … 1257215063974256934575/879314900267603300267851776 | 0.22921649 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 16 | 2 | 370515438102463490847237894289/7445541223527379686762694438721421312 … 370515438105096531601180292599/7445541223527379686762694438721421312 | 0.0079779396 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 32 | 1 | 1257215063971768609715/879314900267603300267851776 … 1257215063974256934575/879314900267603300267851776 | 0.22921649 | True |
| 29 | quartic-12 | invL_chi_pos12 | 210 | 32 | 2 | 370515438102463490847237894289/7445541223527379686762694438721421312 … 370515438105096531601180292599/7445541223527379686762694438721421312 | 0.0079779396 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | unsigned | 1 | 8898377233180481462185/1758629800535206600535703552 … 8898377233185458111905/1758629800535206600535703552 | 0.81117973 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | unsigned | 2 | 9907690008897118420916387573371/29782164894109518747050777754885685248 … 9907690008907650583932157166611/29782164894109518747050777754885685248 | 0.053333103 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | reflection | 1 | 5781158123961707339965/1758629800535206600535703552 … 5781158123966683989685/1758629800535206600535703552 | 0.52701275 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | reflection | 2 | 5764659996499112960800707039511/29782164894109518747050777754885685248 … 5764659996509645123816476632751/29782164894109518747050777754885685248 | 0.031031169 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | same q | 1 | 5421288263410425527485/1758629800535206600535703552 … 5421288263415402177205/1758629800535206600535703552 | 0.49420687 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | same q | 2 | 5459673849121047105710267978731/29782164894109518747050777754885685248 … 5459673849131579268726037571971/29782164894109518747050777754885685248 | 0.029389429 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 2 | 1 | 3435453052029448228555/1758629800535206600535703552 … 3435453052034424878275/1758629800535206600535703552 | 0.31317731 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 2 | 2 | 3144231764450925158219284404931/29782164894109518747050777754885685248 … 3144231764461457321235053998171/29782164894109518747050777754885685248 | 0.016925402 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 4 | 1 | 96712349010109801745/54957181266725206266740736 … 386849396041061288195/219828725066900825066962944 | 0.2821228 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 4 | 2 | 331033958542838455307442054617/3722770611763689843381347219360710656 … 82758489636038743921103313443/930692652940922460845336804840177664 | 0.014255648 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 8 | 1 | 1543759800345119193515/879314900267603300267851776 … 1543759800347607518375/879314900267603300267851776 | 0.28145956 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 8 | 2 | 82667132235250878992025519233/930692652940922460845336804840177664 … 330668528942320036345073276087/3722770611763689843381347219360710656 | 0.014239912 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 16 | 1 | 3060282670313054285995/1758629800535206600535703552 … 3060282670318030935715/1758629800535206600535703552 | 0.27897663 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 16 | 2 | 2634588660380836894146251159341/29782164894109518747050777754885685248 … 2634588660391369057162020752581/29782164894109518747050777754885685248 | 0.014181993 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 32 | 1 | 1483710457857669743975/879314900267603300267851776 … 1483710457860158068835/879314900267603300267851776 | 0.27051131 | True |
| 30 | quartic-12 | invL_chi_pos12 | 450 | 32 | 2 | 629816864852399236623197625619/7445541223527379686762694438721421312 … 629816864855032277377140023929/7445541223527379686762694438721421312 | 0.013561219 | True |
| 31 | quartic-12 | mobius_zeta | 12 | unsigned | 1 | 7931822421002579297135/879314900267603300267851776 … 15863644842015105693565/1758629800535206600535703552 | 1.4461364 | False |
| 31 | quartic-12 | mobius_zeta | 12 | unsigned | 2 | 9683741122798048405518210350573/14891082447054759373525388877442842624 … 19367482245617148015602408679661/29782164894109518747050777754885685248 | 0.10425517 | True |
| 31 | quartic-12 | mobius_zeta | 12 | reflection | 1 | 2610228489964309705855/439657450133801650133925888 … 10440913959867185922715/1758629800535206600535703552 | 0.95179801 | True |
| 31 | quartic-12 | mobius_zeta | 12 | reflection | 2 | 3012500611957012032870264593629/7445541223527379686762694438721421312 … 12050002447849099336047046353031/29782164894109518747050777754885685248 | 0.064865172 | True |
| 31 | quartic-12 | mobius_zeta | 12 | same q | 1 | 8220802294703773416985/1758629800535206600535703552 … 1027600286839215064535/219828725066900825066962944 | 0.74941172 | True |
| 31 | quartic-12 | mobius_zeta | 12 | same q | 2 | 9080123333981209028483831907691/29782164894109518747050777754885685248 … 4540061667001130116524909943103/14891082447054759373525388877442842624 | 0.048878311 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 2 | 1 | 679390019137436299175/219828725066900825066962944 … 5435120153109437492695/1758629800535206600535703552 | 0.49546779 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 2 | 2 | 2644341480446831209616222059283/14891082447054759373525388877442842624 … 5288682960914713623798432097081/29782164894109518747050777754885685248 | 0.028468984 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 4 | 1 | 1083309665249771968225/439657450133801650133925888 … 4333238661009034972195/1758629800535206600535703552 | 0.39501982 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 4 | 2 | 1903256712656153107029764002253/14891082447054759373525388877442842624 … 3806513425333357418625515983021/29782164894109518747050777754885685248 | 0.020490465 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 8 | 1 | 116957296046012343215/54957181266725206266740736 … 3742633473482342082175/1758629800535206600535703552 | 0.34118001 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 8 | 2 | 1467028622500383678363459565013/14891082447054759373525388877442842624 … 2934057245021818561292907108541/29782164894109518747050777754885685248 | 0.015794032 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 16 | 1 | 749422497684213468535/439657450133801650133925888 … 2997689990746800973435/1758629800535206600535703552 | 0.27327065 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 16 | 2 | 989756148398847958217930402513/14891082447054759373525388877442842624 … 1979512296818747121001848783541/29782164894109518747050777754885685248 | 0.010655716 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 32 | 1 | 657061911193536179275/439657450133801650133925888 … 2628247644784091816395/1758629800535206600535703552 | 0.23959214 | True |
| 31 | quartic-12 | mobius_zeta | 12 | 32 | 2 | 356999376656684310066533959489/7445541223527379686762694438721421312 … 1427997506647788444832123816471/29782164894109518747050777754885685248 | 0.0076869117 | True |
| 32 | quartic-12 | mobius_zeta | 24 | unsigned | 1 | 7931822421002579297135/879314900267603300267851776 … 15863644842015105693565/1758629800535206600535703552 | 1.4461364 | False |
| 32 | quartic-12 | mobius_zeta | 24 | unsigned | 2 | 9683741122798048405518210350573/14891082447054759373525388877442842624 … 19367482245617148015602408679661/29782164894109518747050777754885685248 | 0.10425517 | True |
| 32 | quartic-12 | mobius_zeta | 24 | reflection | 1 | 5024629269080027221265/879314900267603300267851776 … 10049258538170001541825/1758629800535206600535703552 | 0.91609455 | True |
| 32 | quartic-12 | mobius_zeta | 24 | reflection | 2 | 5767222319511487609891053245483/14891082447054759373525388877442842624 … 11534444639044026424348094469481/29782164894109518747050777754885685248 | 0.062089924 | True |
| 32 | quartic-12 | mobius_zeta | 24 | same q | 1 | 114795690408319266115/27478590633362603133370368 … 7346924186142380130655/1758629800535206600535703552 | 0.66974863 | True |
| 32 | quartic-12 | mobius_zeta | 24 | same q | 2 | 498033091723115006359046130301/1861385305881844921690673609680355328 … 7968529467590891306310726063331/29782164894109518747050777754885685248 | 0.0428946 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 2 | 1 | 4492983852395023666975/1758629800535206600535703552 … 2246491926202485383135/879314900267603300267851776 | 0.40958226 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 2 | 2 | 3992657283894493885694571001741/29782164894109518747050777754885685248 … 124770540122360784070642468133/930692652940922460845336804840177664 | 0.021492477 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 4 | 1 | 3764870170634467166965/1758629800535206600535703552 … 941217542661103566565/439657450133801650133925888 | 0.34320711 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 4 | 2 | 2978025776734820682763200108451/29782164894109518747050777754885685248 … 1489012888377935943664594043483/14891082447054759373525388877442842624 | 0.016030715 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 8 | 1 | 1509070835052198062225/879314900267603300267851776 … 3018141670114343223745/1758629800535206600535703552 | 0.27513504 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 8 | 2 | 1011686846125913505937467989813/14891082447054759373525388877442842624 … 2023373692272878216440923958141/29782164894109518747050777754885685248 | 0.010891822 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 16 | 1 | 1325216595122166755015/879314900267603300267851776 … 2650433190254280609325/1758629800535206600535703552 | 0.24161458 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 16 | 2 | 738253309518680211976361253563/14891082447054759373525388877442842624 … 1476506619058411628518710485641/29782164894109518747050777754885685248 | 0.0079480363 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 32 | 1 | 1292579656572195301625/879314900267603300267851776 … 2585159313154337702545/1758629800535206600535703552 | 0.23566419 | True |
| 32 | quartic-12 | mobius_zeta | 24 | 32 | 2 | 699604695902449497410763185603/14891082447054759373525388877442842624 … 1399209391825950199387514349721/29782164894109518747050777754885685248 | 0.0075319452 | True |
| 33 | quartic-12 | mobius_zeta | 120 | unsigned | 1 | 7931822421002579297135/879314900267603300267851776 … 15863644842015105693565/1758629800535206600535703552 | 1.4461364 | False |
| 33 | quartic-12 | mobius_zeta | 120 | unsigned | 2 | 9683741122798048405518210350573/14891082447054759373525388877442842624 … 19367482245617148015602408679661/29782164894109518747050777754885685248 | 0.10425517 | True |
| 33 | quartic-12 | mobius_zeta | 120 | reflection | 1 | 10481267217007013120575/1758629800535206600535703552 … 5240633608508480109935/879314900267603300267851776 | 0.95547663 | True |
| 33 | quartic-12 | mobius_zeta | 120 | reflection | 2 | 12255318889063614743434498111711/29782164894109518747050777754885685248 … 6127659444542332974000243045113/14891082447054759373525388877442842624 | 0.065970391 | True |
| 33 | quartic-12 | mobius_zeta | 120 | same q | 1 | 3409699410771580289195/879314900267603300267851776 … 6819398821553107677685/1758629800535206600535703552 | 0.6216592 | True |
| 33 | quartic-12 | mobius_zeta | 120 | same q | 2 | 239812519077316589406819363953/930692652940922460845336804840177664 … 7674000610495182065584207625011/29782164894109518747050777754885685248 | 0.041309151 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 2 | 1 | 3949204420789274715145/1758629800535206600535703552 … 493650552599902726805/219828725066900825066962944 | 0.3600111 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 2 | 2 | 3750039345395650267125950747431/29782164894109518747050777754885685248 … 1875019672708350735845969362973/14891082447054759373525388877442842624 | 0.020186465 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 4 | 1 | 3059185442076820397005/1758629800535206600535703552 … 764796360521691874075/439657450133801650133925888 | 0.2788766 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 4 | 2 | 2405289272371522518274030841341/29782164894109518747050777754885685248 … 150330579524535857677501176241/1861385305881844921690673609680355328 | 0.012947674 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 8 | 1 | 1453174332194763425555/879314900267603300267851776 … 2906348664399473950405/1758629800535206600535703552 | 0.26494394 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 8 | 2 | 1077438216980816213590379875493/14891082447054759373525388877442842624 … 2154876433982683631746747729501/29782164894109518747050777754885685248 | 0.011599702 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 16 | 1 | 648057137548506882385/439657450133801650133925888 … 2592228550203974628835/1758629800535206600535703552 | 0.23630862 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 16 | 2 | 54623672714212344721827279053/930692652940922460845336804840177664 … 1747957526875846235664460908211/29782164894109518747050777754885685248 | 0.0094092567 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 32 | 1 | 634913186708958667825/439657450133801650133925888 … 2539652746845781770595/1758629800535206600535703552 | 0.23151579 | True |
| 33 | quartic-12 | mobius_zeta | 120 | 32 | 2 | 859001629913812431721582036283/14891082447054759373525388877442842624 … 1718003259848676068009152051081/29782164894109518747050777754885685248 | 0.0092480129 | True |
| 34 | quartic-12 | mobius_zeta | 720 | unsigned | 1 | 7931822421002579297135/879314900267603300267851776 … 15863644842015105693565/1758629800535206600535703552 | 1.4461364 | False |
| 34 | quartic-12 | mobius_zeta | 720 | unsigned | 2 | 9683741122798048405518210350573/14891082447054759373525388877442842624 … 19367482245617148015602408679661/29782164894109518747050777754885685248 | 0.10425517 | True |
| 34 | quartic-12 | mobius_zeta | 720 | reflection | 1 | 327668309533421941595/54957181266725206266740736 … 10485385905079449230335/1758629800535206600535703552 | 0.9558521 | True |
| 34 | quartic-12 | mobius_zeta | 720 | reflection | 2 | 6289838757997520277816045862913/14891082447054759373525388877442842624 … 12579677516016091760198079704341/29782164894109518747050777754885685248 | 0.067716414 | True |
| 34 | quartic-12 | mobius_zeta | 720 | same q | 1 | 4439801126416483364075/879314900267603300267851776 … 8879602252842913827445/1758629800535206600535703552 | 0.8094682 | True |
| 34 | quartic-12 | mobius_zeta | 720 | same q | 2 | 174585064108426072638251098279/465346326470461230422668402420088832 … 11173444102960319853414058268371/29782164894109518747050777754885685248 | 0.060146658 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 2 | 1 | 4126980743754071781445/1758629800535206600535703552 … 1031745185941004720185/439657450133801650133925888 | 0.37621726 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 2 | 2 | 4583423015465869224345471958021/29782164894109518747050777754885685248 … 572927876935865053613932492067/3722770611763689843381347219360710656 | 0.02467257 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 4 | 1 | 3980779902724250548825/1758629800535206600535703552 … 497597487841774706015/219828725066900825066962944 | 0.36288953 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 4 | 2 | 4464185334513703340694793488211/29782164894109518747050777754885685248 … 2232092667267377272630390733363/14891082447054759373525388877442842624 | 0.024030713 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 8 | 1 | 3914009608086718331695/1758629800535206600535703552 … 1957004804048332715495/879314900267603300267851776 | 0.35680273 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 8 | 2 | 4401662300996744049201726510811/29782164894109518747050777754885685248 … 2200831150508897626883857244663/14891082447054759373525388877442842624 | 0.023694152 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 16 | 1 | 3914009608086718331695/1758629800535206600535703552 … 1957004804048332715495/879314900267603300267851776 | 0.35680273 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 16 | 2 | 4401662300996744049201726510811/29782164894109518747050777754885685248 … 2200831150508897626883857244663/14891082447054759373525388877442842624 | 0.023694152 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 32 | 1 | 3890613100171241168935/1758629800535206600535703552 … 1945306550090594134115/879314900267603300267851776 | 0.35466989 | True |
| 34 | quartic-12 | mobius_zeta | 720 | 32 | 2 | 4391495746144335745834929814831/29782164894109518747050777754885685248 … 2195747873082693475200458896673/14891082447054759373525388877442842624 | 0.023639425 | True |
| 35 | quartic-12 | mobius_zeta | 900 | unsigned | 1 | 7931822421002579297135/879314900267603300267851776 … 15863644842015105693565/1758629800535206600535703552 | 1.4461364 | False |
| 35 | quartic-12 | mobius_zeta | 900 | unsigned | 2 | 9683741122798048405518210350573/14891082447054759373525388877442842624 … 19367482245617148015602408679661/29782164894109518747050777754885685248 | 0.10425517 | True |
| 35 | quartic-12 | mobius_zeta | 900 | reflection | 1 | 5517213959310888606695/879314900267603300267851776 … 11034427918631724312685/1758629800535206600535703552 | 1.005903 | False |
| 35 | quartic-12 | mobius_zeta | 900 | reflection | 2 | 865952911707879168693326192281/1861385305881844921690673609680355328 … 13855246587347117903659207055011/29782164894109518747050777754885685248 | 0.074582803 | True |
| 35 | quartic-12 | mobius_zeta | 900 | same q | 1 | 9844655695402433524045/1758629800535206600535703552 … 2461163923853095155835/439657450133801650133925888 | 0.89744287 | True |
| 35 | quartic-12 | mobius_zeta | 900 | same q | 2 | 12923063068170580579003300112191/29782164894109518747050777754885685248 … 6461531534095815891784644045353/14891082447054759373525388877442842624 | 0.069564858 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 2 | 1 | 548278955023298305835/219828725066900825066962944 … 4386231640196333545975/1758629800535206600535703552 | 0.39985068 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 2 | 2 | 2621098401192962747947139818583/14891082447054759373525388877442842624 … 5242196802406976700460267615681/29782164894109518747050777754885685248 | 0.028218749 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 4 | 1 | 4322962692890513576485/1758629800535206600535703552 … 1080740673225115168945/439657450133801650133925888 | 0.39408306 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 4 | 2 | 5197753584242722223137335449461/29782164894109518747050777754885685248 … 649719198032971678462915428497/3722770611763689843381347219360710656 | 0.027979512 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 8 | 1 | 2150150743247021980955/879314900267603300267851776 … 4300301486503991061205/1758629800535206600535703552 | 0.39201725 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 8 | 2 | 1296831395642964657761967597559/7445541223527379686762694438721421312 … 5187325582592909835613858368751/29782164894109518747050777754885685248 | 0.027923378 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 16 | 1 | 533528873996294561105/219828725066900825066962944 … 4268230991980303588135/1758629800535206600535703552 | 0.38909369 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 16 | 2 | 2586431422795653783365826962333/14891082447054759373525388877442842624 … 5172862845612358771297641903181/29782164894109518747050777754885685248 | 0.027845525 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 32 | 1 | 533528873996294561105/219828725066900825066962944 … 4268230991980303588135/1758629800535206600535703552 | 0.38909369 | True |
| 35 | quartic-12 | mobius_zeta | 900 | 32 | 2 | 2586431422795653783365826962333/14891082447054759373525388877442842624 … 5172862845612358771297641903181/29782164894109518747050777754885685248 | 0.027845525 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | unsigned | 1 | 38194469311209245/11341769647562933927936 … 38194469311276925/11341769647562933927936 | 1.2797248 | False |
| 36 | quartic-16 | invL_chi_neg4 | 12 | unsigned | 2 | 1266477785032280274475086474201/5237693404423743371377586478730182656 … 1266477785036187059048964910041/5237693404423743371377586478730182656 | 0.091887073 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | reflection | 1 | 6016995333020465/2835442411890733481984 … 6016995333037385/2835442411890733481984 | 0.80640973 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | reflection | 2 | 108034307263454456264861449503/748241914917677624482512354104311808 … 756240150848087978427908582361/5237693404423743371377586478730182656 | 0.054867677 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | same q | 1 | 18473559274679885/11341769647562933927936 … 18473559274747565/11341769647562933927936 | 0.61896583 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | same q | 2 | 563237101464844780802654039001/5237693404423743371377586478730182656 … 80462443066964509339504639263/748241914917677624482512354104311808 | 0.04086468 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 2 | 1 | 26278654642998505/22683539295125867855872 … 3754093520447695/3240505613589409693696 | 0.44023972 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 2 | 2 | 372321772372631164672728591321/5237693404423743371377586478730182656 … 372321772376537949246607027161/5237693404423743371377586478730182656 | 0.027013153 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 4 | 1 | 19077619890623215/22683539295125867855872 … 19077619890758575/22683539295125867855872 | 0.31960259 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 4 | 2 | 243800142552880734287869209561/5237693404423743371377586478730182656 … 243800142556787518861747645401/5237693404423743371377586478730182656 | 0.017688492 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 8 | 1 | 14613135878373415/22683539295125867855872 … 14613135878508775/22683539295125867855872 | 0.24481021 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 8 | 2 | 166412374944418478536963353561/5237693404423743371377586478730182656 … 166412374948325263110841789401/5237693404423743371377586478730182656 | 0.012073758 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 16 | 1 | 12807009003543025/22683539295125867855872 … 12807009003678385/22683539295125867855872 | 0.21455262 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 16 | 2 | 20056249650028119882262936863/748241914917677624482512354104311808 … 140393747554103623749718993881/5237693404423743371377586478730182656 | 0.010186022 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 32 | 1 | 10200921988303915/22683539295125867855872 … 10200921988439275/22683539295125867855872 | 0.17089349 | True |
| 36 | quartic-16 | invL_chi_neg4 | 12 | 32 | 2 | 89496490924804723040383626201/5237693404423743371377586478730182656 … 89496490928711507614262062041/5237693404423743371377586478730182656 | 0.0064932609 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | unsigned | 1 | 38194469311209245/11341769647562933927936 … 38194469311276925/11341769647562933927936 | 1.2797248 | False |
| 37 | quartic-16 | invL_chi_neg4 | 24 | unsigned | 2 | 1266477785032280274475086474201/5237693404423743371377586478730182656 … 1266477785036187059048964910041/5237693404423743371377586478730182656 | 0.091887073 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | reflection | 1 | 46713830210782135/22683539295125867855872 … 46713830210917495/22683539295125867855872 | 0.7825851 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | reflection | 2 | 739621417879493117926828108761/5237693404423743371377586478730182656 … 739621417883399902500706544601/5237693404423743371377586478730182656 | 0.053661934 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | same q | 1 | 4231698288556205/2835442411890733481984 … 4231698288573125/2835442411890733481984 | 0.56714066 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | same q | 2 | 74087073760251013590870424863/748241914917677624482512354104311808 … 518609516325663879709971409881/5237693404423743371377586478730182656 | 0.037626803 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 2 | 1 | 1547810443585115/1620252806794704846848 … 10834673105163485/11341769647562933927936 | 0.36302113 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 2 | 2 | 292703813048305909201606241241/5237693404423743371377586478730182656 … 41814830436030384825069239583/748241914917677624482512354104311808 | 0.021236612 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 4 | 1 | 1863490470964385/2835442411890733481984 … 1863490470981305/2835442411890733481984 | 0.24974871 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 4 | 2 | 171512361534708065346030627801/5237693404423743371377586478730182656 … 171512361538614849919909063641/5237693404423743371377586478730182656 | 0.012443778 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 8 | 1 | 6439600610545955/11341769647562933927936 … 6439600610613635/11341769647562933927936 | 0.21576203 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 8 | 2 | 142301972139426680509273697241/5237693404423743371377586478730182656 … 142301972143333465083152133081/5237693404423743371377586478730182656 | 0.01032447 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 16 | 1 | 10260837365118535/22683539295125867855872 … 209404844188855/462929373369915670528 | 0.17189724 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 16 | 2 | 91222445605610726824848092121/5237693404423743371377586478730182656 … 91222445609517511398726527961/5237693404423743371377586478730182656 | 0.0066184845 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 32 | 1 | 9666484750020445/22683539295125867855872 … 9666484750155805/22683539295125867855872 | 0.1619402 | True |
| 37 | quartic-16 | invL_chi_neg4 | 24 | 32 | 2 | 85032280267799355204440386521/5237693404423743371377586478730182656 … 85032280271706139778318822361/5237693404423743371377586478730182656 | 0.0061693679 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | unsigned | 1 | 38194469311209245/11341769647562933927936 … 38194469311276925/11341769647562933927936 | 1.2797248 | False |
| 38 | quartic-16 | invL_chi_neg4 | 120 | unsigned | 2 | 1266477785032280274475086474201/5237693404423743371377586478730182656 … 1266477785036187059048964910041/5237693404423743371377586478730182656 | 0.091887073 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | reflection | 1 | 119528151938375/57866171671239458816 … 5856879444997295/2835442411890733481984 | 0.78495068 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | reflection | 2 | 751569903629221140560320097241/5237693404423743371377586478730182656 … 107367129090446846447742647583/748241914917677624482512354104311808 | 0.054528836 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | same q | 1 | 2143059913727555/1620252806794704846848 … 15001419396160565/11341769647562933927936 | 0.50263005 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | same q | 2 | 483578418278573470518664719321/5237693404423743371377586478730182656 … 483578418282480255092543155161/5237693404423743371377586478730182656 | 0.035085184 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 2 | 1 | 15903426569212045/22683539295125867855872 … 15903426569347405/22683539295125867855872 | 0.26642612 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 2 | 2 | 30342451890978987806699846943/748241914917677624482512354104311808 … 212397163240759699220777364441/5237693404423743371377586478730182656 | 0.015410103 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 4 | 1 | 6077147809791425/11341769647562933927936 … 868163972837015/1620252806794704846848 | 0.20361787 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 4 | 2 | 147457076108612913660306877401/5237693404423743371377586478730182656 … 147457076112519698234185313241/5237693404423743371377586478730182656 | 0.010698489 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 8 | 1 | 1647390014465455/3240505613589409693696 … 11531730101393545/22683539295125867855872 | 0.19318819 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 8 | 2 | 19655858107060188593915985183/748241914917677624482512354104311808 … 137591006753328104731290332121/5237693404423743371377586478730182656 | 0.0099826741 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 16 | 1 | 1256162467448045/2835442411890733481984 … 1256162467464965/2835442411890733481984 | 0.1683534 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 16 | 2 | 101431920282995155564719467481/5237693404423743371377586478730182656 … 101431920286901940138597903321/5237693404423743371377586478730182656 | 0.007359215 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 32 | 1 | 661420557409415/1620252806794704846848 … 4629943901933585/11341769647562933927936 | 0.15512858 | True |
| 38 | quartic-16 | invL_chi_neg4 | 120 | 32 | 2 | 90725459961582868586167495641/5237693404423743371377586478730182656 … 90725459965489653160045931481/5237693404423743371377586478730182656 | 0.0065824265 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | unsigned | 1 | 38194469311209245/11341769647562933927936 … 38194469311276925/11341769647562933927936 | 1.2797248 | False |
| 39 | quartic-16 | invL_chi_neg4 | 720 | unsigned | 2 | 1266477785032280274475086474201/5237693404423743371377586478730182656 … 1266477785036187059048964910041/5237693404423743371377586478730182656 | 0.091887073 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | reflection | 1 | 12183836643158155/5670884823781466963968 … 12183836643191995/5670884823781466963968 | 0.81645106 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | reflection | 2 | 817544493296108449549447818201/5237693404423743371377586478730182656 … 817544493300015234123326254041/5237693404423743371377586478730182656 | 0.059315506 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | same q | 1 | 4970625271599215/2835442411890733481984 … 4970625271616135/2835442411890733481984 | 0.66617312 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | same q | 2 | 701261061541805655627896417241/5237693404423743371377586478730182656 … 100180151649387491457396407583/748241914917677624482512354104311808 | 0.050878766 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 2 | 1 | 2133524162689225/3240505613589409693696 … 14934669138959935/22683539295125867855872 | 0.25019677 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 2 | 2 | 32231646209335343549563043103/748241914917677624482512354104311808 … 225621523469254189420819737561/5237693404423743371377586478730182656 | 0.016369574 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 4 | 1 | 13932669956499205/22683539295125867855872 … 13932669956634565/22683539295125867855872 | 0.23341053 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 4 | 2 | 211249037467613986365845498841/5237693404423743371377586478730182656 … 211249037471520770939723934681/5237693404423743371377586478730182656 | 0.015326803 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 8 | 1 | 13444960546364785/22683539295125867855872 … 13444960546500145/22683539295125867855872 | 0.22524006 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 8 | 2 | 205593383102904629612070005721/5237693404423743371377586478730182656 … 205593383106811414185948441561/5237693404423743371377586478730182656 | 0.014916467 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 16 | 1 | 13173459625625365/22683539295125867855872 … 13173459625760725/22683539295125867855872 | 0.22069167 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 16 | 2 | 203185587801361402790264663001/5237693404423743371377586478730182656 … 203185587805268187364143098841/5237693404423743371377586478730182656 | 0.014741774 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 32 | 1 | 3225970498086565/5670884823781466963968 … 460852928302915/810126403397352423424 | 0.2161755 | True |
| 39 | quartic-16 | invL_chi_neg4 | 720 | 32 | 2 | 200986992444376471711519042521/5237693404423743371377586478730182656 … 28712427492611893755056782623/748241914917677624482512354104311808 | 0.014582259 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | unsigned | 1 | 38194469311209245/11341769647562933927936 … 38194469311276925/11341769647562933927936 | 1.2797248 | False |
| 40 | quartic-16 | invL_chi_neg4 | 900 | unsigned | 2 | 1266477785032280274475086474201/5237693404423743371377586478730182656 … 1266477785036187059048964910041/5237693404423743371377586478730182656 | 0.091887073 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | reflection | 1 | 11933880955703395/5670884823781466963968 … 11933880955737235/5670884823781466963968 | 0.79970128 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | reflection | 2 | 800972293373731747497555225561/5237693404423743371377586478730182656 … 114424613339662647438776237343/748241914917677624482512354104311808 | 0.058113139 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | same q | 1 | 5883106392037615/3240505613589409693696 … 41181744744398665/22683539295125867855872 | 0.68990746 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | same q | 2 | 724004381472696180615329049561/5237693404423743371377586478730182656 … 724004381476602965189207485401/5237693404423743371377586478730182656 | 0.052528867 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 2 | 1 | 9705280411799705/11341769647562933927936 … 9705280411867385/11341769647562933927936 | 0.32518027 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 2 | 2 | 362073409270916953070742236121/5237693404423743371377586478730182656 … 362073409274823737644620671961/5237693404423743371377586478730182656 | 0.026269601 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 4 | 1 | 19024790749595245/22683539295125867855872 … 2717827249961515/3240505613589409693696 | 0.31871756 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 4 | 2 | 357413905195625916891386833881/5237693404423743371377586478730182656 … 357413905199532701465265269721/5237693404423743371377586478730182656 | 0.025931539 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 8 | 1 | 18165454590067555/22683539295125867855872 … 18165454590202915/22683539295125867855872 | 0.30432131 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 8 | 2 | 49023228262273003679369952543/748241914917677624482512354104311808 … 343162597839817810329468103641/5237693404423743371377586478730182656 | 0.02489756 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 16 | 1 | 2264260006706225/2835442411890733481984 … 2264260006723145/2835442411890733481984 | 0.30346065 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 16 | 2 | 342813541399719909729421716441/5237693404423743371377586478730182656 … 342813541403626694303300152281/5237693404423743371377586478730182656 | 0.024872235 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 32 | 1 | 1280346966345485/1620252806794704846848 … 8962428764486075/11341769647562933927936 | 0.30029065 | True |
| 40 | quartic-16 | invL_chi_neg4 | 900 | 32 | 2 | 341714746621290056724045327321/5237693404423743371377586478730182656 … 341714746625196841297923763161/5237693404423743371377586478730182656 | 0.024792514 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | reflection | 1 | 34737954219620485/22683539295125867855872 … 34737954219721975/22683539295125867855872 | 0.58195625 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | reflection | 2 | 75861493225383877551128083743/748241914917677624482512354104311808 … 531030452580616365422929996761/5237693404423743371377586478730182656 | 0.038527983 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | same q | 1 | 30203069466449965/22683539295125867855872 … 30203069466551455/22683539295125867855872 | 0.50598446 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | same q | 2 | 447977279692782213749532748761/5237693404423743371377586478730182656 … 63996754242244490902080879903/748241914917677624482512354104311808 | 0.032502205 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 2 | 1 | 5918905592543695/5670884823781466963968 … 11837811185138135/11341769647562933927936 | 0.39663177 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 2 | 2 | 330245019547731168979194178521/5237693404423743371377586478730182656 … 330245019550660391544227589081/5237693404423743371377586478730182656 | 0.023960348 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 4 | 1 | 9280945525431455/11341769647562933927936 … 1160118190685275/1417721205945366740992 | 0.31096271 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 4 | 2 | 35052407587383765897657220383/748241914917677624482512354104311808 … 245366853114615583848633953241/5237693404423743371377586478730182656 | 0.017802161 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 8 | 1 | 14463376472249815/22683539295125867855872 … 14463376472351305/22683539295125867855872 | 0.24230132 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 8 | 2 | 169966697362513873940276014041/5237693404423743371377586478730182656 … 169966697365443096505309424601/5237693404423743371377586478730182656 | 0.012331635 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 16 | 1 | 11844627629989825/22683539295125867855872 … 11844627630091315/22683539295125867855872 | 0.19843008 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 16 | 2 | 114954485211392714984940334041/5237693404423743371377586478730182656 … 114954485214321937549973744601/5237693404423743371377586478730182656 | 0.008340321 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 32 | 1 | 5108021634185195/11341769647562933927936 … 182429344079855/405063201698676211712 | 0.17114681 | True |
| 41 | quartic-16 | invL_chi_pos12 | 12 | 32 | 2 | 86176871176262175798989122521/5237693404423743371377586478730182656 … 86176871179191398364022533081/5237693404423743371377586478730182656 | 0.0062524117 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | reflection | 1 | 312214071425995/202531600849338105856 … 17483987999906465/11341769647562933927936 | 0.58580975 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | reflection | 2 | 532671558960260414913452927961/5237693404423743371377586478730182656 … 76095936994741376782640905503/748241914917677624482512354104311808 | 0.03864705 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | same q | 1 | 14001288034687715/11341769647562933927936 … 3500322008684615/2835442411890733481984 | 0.46912015 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | same q | 2 | 413636999387775367210859719641/5237693404423743371377586478730182656 … 413636999390704589775893130201/5237693404423743371377586478730182656 | 0.030010707 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 2 | 1 | 20367318861878785/22683539295125867855872 … 20367318861980275/22683539295125867855872 | 0.34120859 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 2 | 2 | 277863963541634400769995402201/5237693404423743371377586478730182656 … 277863963544563623335028812761/5237693404423743371377586478730182656 | 0.020159932 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 4 | 1 | 14814965333790805/22683539295125867855872 … 14814965333892295/22683539295125867855872 | 0.2481914 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 4 | 2 | 176924238751535837405641927641/5237693404423743371377586478730182656 … 176924238754465059970675338201/5237693404423743371377586478730182656 | 0.012836428 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 8 | 1 | 5992058599182905/11341769647562933927936 … 2996029299616825/5670884823781466963968 | 0.20076691 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 8 | 2 | 16868614140578630666013408543/748241914917677624482512354104311808 … 118080298986979637227127270361/5237693404423743371377586478730182656 | 0.0085671089 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 16 | 1 | 1282485791719625/2835442411890733481984 … 732849023847035/1620252806794704846848 | 0.17188131 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 16 | 2 | 87444412341915516252988861401/5237693404423743371377586478730182656 … 12492058906406391259717467423/748241914917677624482512354104311808 | 0.0063443759 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 32 | 1 | 8733047210563135/22683539295125867855872 … 8733047210664625/22683539295125867855872 | 0.14630255 | True |
| 42 | quartic-16 | invL_chi_pos12 | 24 | 32 | 2 | 9062782947359805975834950943/748241914917677624482512354104311808 … 63439480634447864395878067161/5237693404423743371377586478730182656 | 0.0046027402 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | reflection | 1 | 2234529455920075/1417721205945366740992 … 17876235647411345/11341769647562933927936 | 0.5989522 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | reflection | 2 | 548221880887379799822365322201/5237693404423743371377586478730182656 … 548221880890309022387398732761/5237693404423743371377586478730182656 | 0.039775277 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | same q | 1 | 3250047923124545/2835442411890733481984 … 13000191692548925/11341769647562933927936 | 0.43557791 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | same q | 2 | 397154510393771503711492991961/5237693404423743371377586478730182656 … 397154510396700726276526402521/5237693404423743371377586478730182656 | 0.028814849 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 2 | 1 | 6779901322402805/11341769647562933927936 … 3389950661226775/5670884823781466963968 | 0.22716398 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 2 | 2 | 158664012594633045813042047961/5237693404423743371377586478730182656 … 158664012597562268378075458521/5237693404423743371377586478730182656 | 0.011511589 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 4 | 1 | 356752967506265/708860602972683370496 … 5708047480150985/11341769647562933927936 | 0.19125098 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 4 | 2 | 17897133476433512433038949663/748241914917677624482512354104311808 … 125279934337963809596306058201/5237693404423743371377586478730182656 | 0.0090894658 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 8 | 1 | 9143431938189445/22683539295125867855872 … 9143431938290935/22683539295125867855872 | 0.15317763 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 8 | 2 | 12517927045239676619395726623/748241914917677624482512354104311808 … 87625489319606958900803496921/5237693404423743371377586478730182656 | 0.0063575136 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 16 | 1 | 7743603032435125/22683539295125867855872 … 7743603032536615/22683539295125867855872 | 0.12972664 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 16 | 2 | 55999973611297432846932863961/5237693404423743371377586478730182656 … 55999973614226655411966274521/5237693404423743371377586478730182656 | 0.0040629798 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 32 | 1 | 1924253409030445/5670884823781466963968 … 3848506818111635/11341769647562933927936 | 0.12894614 | True |
| 43 | quartic-16 | invL_chi_pos12 | 120 | 32 | 2 | 7932514345338280334953839903/748241914917677624482512354104311808 … 55527600420297184909710289881/5237693404423743371377586478730182656 | 0.0040287076 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | reflection | 1 | 5343003576661585/3240505613589409693696 … 37401025036732585/22683539295125867855872 | 0.62657001 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | reflection | 2 | 601236678592769941515150781401/5237693404423743371377586478730182656 … 601236678595699164080184191961/5237693404423743371377586478730182656 | 0.043621672 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | same q | 1 | 2410449771199415/1620252806794704846848 … 8436574199223325/5670884823781466963968 | 0.56534326 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | same q | 2 | 559700405215263605420467645401/5237693404423743371377586478730182656 … 559700405218192827985501055961/5237693404423743371377586478730182656 | 0.040608081 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 2 | 1 | 2917021634413645/5670884823781466963968 … 5834043268878035/11341769647562933927936 | 0.19547253 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 2 | 2 | 149830970082840492572377574361/5237693404423743371377586478730182656 … 149830970085769715137410984921/5237693404423743371377586478730182656 | 0.010870723 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 4 | 1 | 2659380261814915/5670884823781466963968 … 5318760523680575/11341769647562933927936 | 0.17820773 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 4 | 2 | 134394880713380884421268433881/5237693404423743371377586478730182656 … 134394880716310106986301844441/5237693404423743371377586478730182656 | 0.0097507847 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 8 | 1 | 10461917948759065/22683539295125867855872 … 10461917948860555/22683539295125867855872 | 0.17526589 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 8 | 2 | 132519905792159804934485928921/5237693404423743371377586478730182656 … 132519905795089027499519339481/5237693404423743371377586478730182656 | 0.0096147492 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 16 | 1 | 10461917948759065/22683539295125867855872 … 10461917948860555/22683539295125867855872 | 0.17526589 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 16 | 2 | 132519905792159804934485928921/5237693404423743371377586478730182656 … 132519905795089027499519339481/5237693404423743371377586478730182656 | 0.0096147492 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 32 | 1 | 10461917948759065/22683539295125867855872 … 10461917948860555/22683539295125867855872 | 0.17526589 | True |
| 44 | quartic-16 | invL_chi_pos12 | 720 | 32 | 2 | 132519905792159804934485928921/5237693404423743371377586478730182656 … 132519905795089027499519339481/5237693404423743371377586478730182656 | 0.0096147492 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | reflection | 1 | 36858720171422515/22683539295125867855872 … 36858720171524005/22683539295125867855872 | 0.61748491 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | reflection | 2 | 85761691842500351245934427423/748241914917677624482512354104311808 … 600331842900431681286574402521/5237693404423743371377586478730182656 | 0.043556023 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | same q | 1 | 4925070979212085/3240505613589409693696 … 34475496854586085/22683539295125867855872 | 0.57755937 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | same q | 2 | 580304138029563362987301104601/5237693404423743371377586478730182656 … 82900591147498940793190645023/748241914917677624482512354104311808 | 0.042102948 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 2 | 1 | 1125089772631715/1620252806794704846848 … 3937814204236375/5670884823781466963968 | 0.26387686 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 2 | 2 | 38638651563981699258837400863/748241914917677624482512354104311808 … 270470560950801117376895216601/5237693404423743371377586478730182656 | 0.019623517 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 4 | 1 | 15525533470218475/22683539295125867855872 … 15525533470319965/22683539295125867855872 | 0.26009537 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 4 | 2 | 268850846747296247552592276441/5237693404423743371377586478730182656 … 38407263821460781445375098143/748241914917677624482512354104311808 | 0.019506001 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 8 | 1 | 3660472788270595/5670884823781466963968 … 7320945576591935/11341769647562933927936 | 0.24529194 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 8 | 2 | 251250086820952081133447900121/5237693404423743371377586478730182656 … 251250086823881303698481310681/5237693404423743371377586478730182656 | 0.018229009 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 16 | 1 | 3660472788270595/5670884823781466963968 … 7320945576591935/11341769647562933927936 | 0.24529194 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 16 | 2 | 251250086820952081133447900121/5237693404423743371377586478730182656 … 251250086823881303698481310681/5237693404423743371377586478730182656 | 0.018229009 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 32 | 1 | 257176884062705/405063201698676211712 … 7200952753806485/11341769647562933927936 | 0.24127152 | True |
| 45 | quartic-16 | invL_chi_pos12 | 900 | 32 | 2 | 248782349881565071370207063001/5237693404423743371377586478730182656 … 248782349884494293935240473561/5237693404423743371377586478730182656 | 0.018049967 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | reflection | 1 | 33820760733088015/22683539295125867855872 … 33820760733189505/22683539295125867855872 | 0.56659074 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | reflection | 2 | 505058837051093683299453987801/5237693404423743371377586478730182656 … 505058837054022905864487398361/5237693404423743371377586478730182656 | 0.036643658 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | same q | 1 | 12913835540624915/11341769647562933927936 … 3228458885168915/2835442411890733481984 | 0.43268451 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | same q | 2 | 53262392161474990354839141663/748241914917677624482512354104311808 … 372836745133254155048907402201/5237693404423743371377586478730182656 | 0.027050516 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 2 | 1 | 4280548499504785/5670884823781466963968 … 8561096999060315/11341769647562933927936 | 0.28684383 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 2 | 2 | 210349535520327887150738795481/5237693404423743371377586478730182656 … 210349535523257109715772206041/5237693404423743371377586478730182656 | 0.015261541 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 4 | 1 | 12914457388084975/22683539295125867855872 … 12914457388186465/22683539295125867855872 | 0.21635267 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 4 | 2 | 134273133988994464373281090521/5237693404423743371377586478730182656 … 134273133991923686938314501081/5237693404423743371377586478730182656 | 0.0097419516 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 8 | 1 | 1406700576303635/2835442411890733481984 … 5626802305265285/11341769647562933927936 | 0.18852882 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 8 | 2 | 105346528967719724020430760921/5237693404423743371377586478730182656 … 105346528970648946585464171481/5237693404423743371377586478730182656 | 0.0076432326 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 16 | 1 | 1468574514284845/3240505613589409693696 … 10280021600095405/22683539295125867855872 | 0.17221863 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 16 | 2 | 94014771614048506190217047001/5237693404423743371377586478730182656 … 94014771616977728755250457561/5237693404423743371377586478730182656 | 0.0068210768 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 32 | 1 | 2000415433010065/5670884823781466963968 … 4000830866070875/11341769647562933927936 | 0.13404984 | True |
| 46 | quartic-16 | invL_chi_pos12 | 30 | 32 | 2 | 56072565350536654827939916761/5237693404423743371377586478730182656 … 8010366479066553913281903903/748241914917677624482512354104311808 | 0.0040682466 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | reflection | 1 | 33915744370576885/22683539295125867855872 … 33915744370678375/22683539295125867855872 | 0.56818197 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | reflection | 2 | 515718152671565718540364508121/5237693404423743371377586478730182656 … 515718152674494941105397918681/5237693404423743371377586478730182656 | 0.037417026 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | same q | 1 | 6575397256095835/5670884823781466963968 … 268383561474335/231464686684957835264 | 0.44062394 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | same q | 2 | 410980300511135548840942463961/5237693404423743371377586478730182656 … 58711471502009253057996553503/748241914917677624482512354104311808 | 0.029817955 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 2 | 1 | 11048490573932605/22683539295125867855872 … 1578355796290585/3240505613589409693696 | 0.1850926 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 2 | 2 | 112049379922705128912253578201/5237693404423743371377586478730182656 … 112049379925634351477286988761/5237693404423743371377586478730182656 | 0.0081295461 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 4 | 1 | 1348123705898545/3240505613589409693696 … 9436865941391305/22683539295125867855872 | 0.15809345 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 4 | 2 | 85531560286067267525111147481/5237693404423743371377586478730182656 … 85531560288996490090144558041/5237693404423743371377586478730182656 | 0.0062055923 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 8 | 1 | 8257738129099765/22683539295125867855872 … 8257738129201255/22683539295125867855872 | 0.13833982 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 8 | 2 | 68405167334984115862376770521/5237693404423743371377586478730182656 … 68405167337913338427410181081/5237693404423743371377586478730182656 | 0.0049630169 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 16 | 1 | 4074392755283135/11341769647562933927936 … 72757013488105/202531600849338105856 | 0.13651456 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 16 | 2 | 66812759832409715477912447961/5237693404423743371377586478730182656 … 1363525710925284449856037929/106891702131096803497501764872044544 | 0.0048474826 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 32 | 1 | 8089328692346395/22683539295125867855872 … 8089328692447885/22683539295125867855872 | 0.1355185 | True |
| 47 | quartic-16 | invL_chi_pos12 | 210 | 32 | 2 | 66264020662640641881013447641/5237693404423743371377586478730182656 … 66264020665569864446046858201/5237693404423743371377586478730182656 | 0.0048076697 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | unsigned | 1 | 58768425483262105/22683539295125867855872 … 58768425483363595/22683539295125867855872 | 0.98453272 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | unsigned | 2 | 952356618621479862736219499481/5237693404423743371377586478730182656 … 952356618624409085301252910041/5237693404423743371377586478730182656 | 0.069096563 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | reflection | 1 | 550174194854035/354430301486341685248 … 2515082033625695/1620252806794704846848 | 0.58988355 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | reflection | 2 | 551780291911121272980781624281/5237693404423743371377586478730182656 … 551780291914050495545815034841/5237693404423743371377586478730182656 | 0.040033451 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | same q | 1 | 7677372932090905/5670884823781466963968 … 15354745864232555/11341769647562933927936 | 0.51446843 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | same q | 2 | 71274873553750742269676256543/748241914917677624482512354104311808 … 498924114879184418452767206361/5237693404423743371377586478730182656 | 0.036198564 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 2 | 1 | 13982298870180775/22683539295125867855872 … 13982298870282265/22683539295125867855872 | 0.23424195 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 2 | 2 | 206393917010714488767925939161/5237693404423743371377586478730182656 … 29484845287663387333279907103/748241914917677624482512354104311808 | 0.014974548 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 4 | 1 | 12825451666331875/22683539295125867855872 … 12825451666433365/22683539295125867855872 | 0.21486158 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 4 | 2 | 189311358328084905455291427801/5237693404423743371377586478730182656 … 189311358331014128020324838361/5237693404423743371377586478730182656 | 0.013735153 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 8 | 1 | 1571247536205545/2835442411890733481984 … 6284990144872925/11341769647562933927936 | 0.21058173 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 8 | 2 | 187115619182036673856609151961/5237693404423743371377586478730182656 … 187115619184965896421642562521/5237693404423743371377586478730182656 | 0.013575845 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 16 | 1 | 11534985383916655/22683539295125867855872 … 1647855054859735/3240505613589409693696 | 0.19324272 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 16 | 2 | 23500715491435740334078852383/748241914917677624482512354104311808 … 164505008442979404903585377241/5237693404423743371377586478730182656 | 0.011935372 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 32 | 1 | 11534985383916655/22683539295125867855872 … 1647855054859735/3240505613589409693696 | 0.19324272 | True |
| 48 | quartic-16 | invL_chi_pos12 | 450 | 32 | 2 | 23500715491435740334078852383/748241914917677624482512354104311808 … 164505008442979404903585377241/5237693404423743371377586478730182656 | 0.011935372 | True |
| 49 | quartic-16 | mobius_zeta | 12 | unsigned | 1 | 55856502602155625/11341769647562933927936 … 111713005204514335/22683539295125867855872 | 1.8715 | False |
| 49 | quartic-16 | mobius_zeta | 12 | unsigned | 2 | 1896858163361490447230397803481/5237693404423743371377586478730182656 … 1896858163367351922889278581721/5237693404423743371377586478730182656 | 0.13762322 | True |
| 49 | quartic-16 | mobius_zeta | 12 | reflection | 1 | 36008555113708985/11341769647562933927936 … 10288158603945865/3240505613589409693696 | 1.2064846 | False |
| 49 | quartic-16 | mobius_zeta | 12 | reflection | 2 | 1198301039172312270474291932121/5237693404423743371377586478730182656 … 1198301039178173746133172710361/5237693404423743371377586478730182656 | 0.086940629 | True |
| 49 | quartic-16 | mobius_zeta | 12 | same q | 1 | 54181987799653585/22683539295125867855872 … 27090993899928335/11341769647562933927936 | 0.90769728 | True |
| 49 | quartic-16 | mobius_zeta | 12 | same q | 2 | 882748965971820922367675427801/5237693404423743371377586478730182656 … 882748965977682398026556206041/5237693404423743371377586478730182656 | 0.064046302 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 2 | 1 | 31668455117004205/22683539295125867855872 … 15834227558603645/11341769647562933927936 | 0.5305337 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 2 | 2 | 472652403486540451136598666201/5237693404423743371377586478730182656 … 472652403492401926795479444441/5237693404423743371377586478730182656 | 0.034292466 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 4 | 1 | 21767060613282895/22683539295125867855872 … 5441765153371495/5670884823781466963968 | 0.36465812 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 4 | 2 | 42346688309004266374862765343/748241914917677624482512354104311808 … 296426818168891340282920135641/5237693404423743371377586478730182656 | 0.021506728 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 8 | 1 | 8185929340326995/11341769647562933927936 … 16371858680857075/22683539295125867855872 | 0.27427365 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 8 | 2 | 194221714446071355971195857881/5237693404423743371377586478730182656 … 194221714451932831630076636121/5237693404423743371377586478730182656 | 0.014091416 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 16 | 1 | 266480844960115/462929373369915670528 … 816097587703045/1417721205945366740992 | 0.21875006 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 16 | 2 | 132009622773354221871525227481/5237693404423743371377586478730182656 … 132009622779215697530406005721/5237693404423743371377586478730182656 | 0.0095777265 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 32 | 1 | 1709206090402525/3240505613589409693696 … 1495555329127595/2835442411890733481984 | 0.20043731 | True |
| 49 | quartic-16 | mobius_zeta | 12 | 32 | 2 | 118070352498508589561517665241/5237693404423743371377586478730182656 … 118070352504370065220398443481/5237693404423743371377586478730182656 | 0.0085663872 | True |
| 50 | quartic-16 | mobius_zeta | 24 | unsigned | 1 | 55856502602155625/11341769647562933927936 … 111713005204514335/22683539295125867855872 | 1.8715 | False |
| 50 | quartic-16 | mobius_zeta | 24 | unsigned | 2 | 1896858163361490447230397803481/5237693404423743371377586478730182656 … 1896858163367351922889278581721/5237693404423743371377586478730182656 | 0.13762322 | True |
| 50 | quartic-16 | mobius_zeta | 24 | reflection | 1 | 16741614134927725/5670884823781466963968 … 66966456539913985/22683539295125867855872 | 1.1218723 | False |
| 50 | quartic-16 | mobius_zeta | 24 | reflection | 2 | 1099680315301246185282469063641/5237693404423743371377586478730182656 … 1099680315307107660941349841881/5237693404423743371377586478730182656 | 0.079785376 | True |
| 50 | quartic-16 | mobius_zeta | 24 | same q | 1 | 46563385843938415/22683539295125867855872 … 11640846461035375/5670884823781466963968 | 0.78006474 | True |
| 50 | quartic-16 | mobius_zeta | 24 | same q | 2 | 742487744391652484830885800921/5237693404423743371377586478730182656 … 742487744397513960489766579161/5237693404423743371377586478730182656 | 0.053869895 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 2 | 1 | 24559137247953055/22683539295125867855872 … 877112044577005/810126403397352423424 | 0.41143308 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 2 | 2 | 49779314580295154720279919903/748241914917677624482512354104311808 … 348455202067927558700840217561/5237693404423743371377586478730182656 | 0.025281556 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 4 | 1 | 8652436002983525/11341769647562933927936 … 17304872006170135/22683539295125867855872 | 0.28990419 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 4 | 2 | 214371708697104092295142271961/5237693404423743371377586478730182656 … 214371708702965567954023050201/5237693404423743371377586478730182656 | 0.015553363 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 8 | 1 | 3372955869370555/5670884823781466963968 … 13491823477685305/22683539295125867855872 | 0.22602514 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 8 | 2 | 144018699718811849056457026521/5237693404423743371377586478730182656 … 144018699724673324715337804761/5237693404423743371377586478730182656 | 0.010449024 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 16 | 1 | 3045898095524155/5670884823781466963968 … 12183592382299705/22683539295125867855872 | 0.20410867 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 16 | 2 | 124549847060588134928219335641/5237693404423743371377586478730182656 … 124549847066449610587100113881/5237693404423743371377586478730182656 | 0.0090364956 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 32 | 1 | 5444232775950125/11341769647562933927936 … 1555495078871905/3240505613589409693696 | 0.18241174 | True |
| 50 | quartic-16 | mobius_zeta | 24 | 32 | 2 | 105635847069467894058801392601/5237693404423743371377586478730182656 … 15090835296475624245383167263/748241914917677624482512354104311808 | 0.0076642235 | True |
| 51 | quartic-16 | mobius_zeta | 120 | unsigned | 1 | 55856502602155625/11341769647562933927936 … 111713005204514335/22683539295125867855872 | 1.8715 | False |
| 51 | quartic-16 | mobius_zeta | 120 | unsigned | 2 | 1896858163361490447230397803481/5237693404423743371377586478730182656 … 1896858163367351922889278581721/5237693404423743371377586478730182656 | 0.13762322 | True |
| 51 | quartic-16 | mobius_zeta | 120 | reflection | 1 | 8601115654351085/2835442411890733481984 … 68808925235011765/22683539295125867855872 | 1.1527387 | False |
| 51 | quartic-16 | mobius_zeta | 120 | reflection | 2 | 162933941085920692808174304543/748241914917677624482512354104311808 … 1140537587607306325316100910041/5237693404423743371377586478730182656 | 0.082749703 | True |
| 51 | quartic-16 | mobius_zeta | 120 | same q | 1 | 1395138319667845/810126403397352423424 … 39063872950902745/22683539295125867855872 | 0.65442728 | True |
| 51 | quartic-16 | mobius_zeta | 120 | same q | 2 | 636621777492996195748527959001/5237693404423743371377586478730182656 … 636621777498857671407408737241/5237693404423743371377586478730182656 | 0.046188976 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 2 | 1 | 18133916579591425/22683539295125867855872 … 9066958289897255/11341769647562933927936 | 0.30379296 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 2 | 2 | 36896718470509600974519172383/748241914917677624482512354104311808 … 258277029299428682480514984921/5237693404423743371377586478730182656 | 0.018738837 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 4 | 1 | 2008517255703835/3240505613589409693696 … 7029810395064965/11341769647562933927936 | 0.23553731 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 4 | 2 | 186814486296327631124671196121/5237693404423743371377586478730182656 … 186814486302189106783551974361/5237693404423743371377586478730182656 | 0.013553997 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 8 | 1 | 6578917711631285/11341769647562933927936 … 13157835423465655/22683539295125867855872 | 0.22042992 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 8 | 2 | 173531742079777120610480778201/5237693404423743371377586478730182656 … 24790248869376942324194508063/748241914917677624482512354104311808 | 0.012590291 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 16 | 1 | 9973435278571675/22683539295125867855872 … 1246679409846845/2835442411890733481984 | 0.16708246 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 16 | 2 | 106997320862765989220554337241/5237693404423743371377586478730182656 … 106997320868627464879435115481/5237693404423743371377586478730182656 | 0.0077630029 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 32 | 1 | 9875806273869715/22683539295125867855872 … 308618946064775/708860602972683370496 | 0.16544691 | True |
| 51 | quartic-16 | mobius_zeta | 120 | 32 | 2 | 106252060426446653635883658201/5237693404423743371377586478730182656 … 106252060432308129294764436441/5237693404423743371377586478730182656 | 0.0077089318 | True |
| 52 | quartic-16 | mobius_zeta | 720 | unsigned | 1 | 55856502602155625/11341769647562933927936 … 111713005204514335/22683539295125867855872 | 1.8715 | False |
| 52 | quartic-16 | mobius_zeta | 720 | unsigned | 2 | 1896858163361490447230397803481/5237693404423743371377586478730182656 … 1896858163367351922889278581721/5237693404423743371377586478730182656 | 0.13762322 | True |
| 52 | quartic-16 | mobius_zeta | 720 | reflection | 1 | 4978300533422015/1620252806794704846848 … 69696207468111295/22683539295125867855872 | 1.1676031 | False |
| 52 | quartic-16 | mobius_zeta | 720 | reflection | 2 | 1212106507156554713336569359321/5237693404423743371377586478730182656 … 1212106507162416188995450137561/5237693404423743371377586478730182656 | 0.087942261 | True |
| 52 | quartic-16 | mobius_zeta | 720 | same q | 1 | 49582610286798565/22683539295125867855872 … 24791305143500825/11341769647562933927936 | 0.83064506 | True |
| 52 | quartic-16 | mobius_zeta | 720 | same q | 2 | 931105653136467283849337072601/5237693404423743371377586478730182656 … 931105653142328759508217850841/5237693404423743371377586478730182656 | 0.067554737 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 2 | 1 | 4319154401495305/5670884823781466963968 … 17276617606184305/22683539295125867855872 | 0.28943085 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 2 | 2 | 5891223360425009310088864809/106891702131096803497501764872044544 … 288669944666686931853235153881/5237693404423743371377586478730182656 | 0.020943941 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 4 | 1 | 8994106381885/12658225053083631616 … 16117438636541005/22683539295125867855872 | 0.27001141 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 4 | 2 | 274568868198885649976298531801/5237693404423743371377586478730182656 … 274568868204747125635179310041/5237693404423743371377586478730182656 | 0.019920862 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 8 | 1 | 316331463108925/462929373369915670528 … 7750120846270205/11341769647562933927936 | 0.25967167 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 8 | 2 | 268051119904547235428422609881/5237693404423743371377586478730182656 … 38293017130058387298186198303/748241914917677624482512354104311808 | 0.019447979 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 16 | 1 | 316331463108925/462929373369915670528 … 7750120846270205/11341769647562933927936 | 0.25967167 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 16 | 2 | 268051119904547235428422609881/5237693404423743371377586478730182656 … 38293017130058387298186198303/748241914917677624482512354104311808 | 0.019447979 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 32 | 1 | 7407498472875395/11341769647562933927936 … 14814996945953875/22683539295125867855872 | 0.24819193 | True |
| 52 | quartic-16 | mobius_zeta | 720 | 32 | 2 | 258707254897000141414286453721/5237693404423743371377586478730182656 … 258707254902861617073167231961/5237693404423743371377586478730182656 | 0.018770051 | True |
| 53 | quartic-16 | mobius_zeta | 900 | unsigned | 1 | 55856502602155625/11341769647562933927936 … 111713005204514335/22683539295125867855872 | 1.8715 | False |
| 53 | quartic-16 | mobius_zeta | 900 | unsigned | 2 | 1896858163361490447230397803481/5237693404423743371377586478730182656 … 1896858163367351922889278581721/5237693404423743371377586478730182656 | 0.13762322 | True |
| 53 | quartic-16 | mobius_zeta | 900 | reflection | 1 | 68691790337376985/22683539295125867855872 … 34345895168790035/11341769647562933927936 | 1.1507764 | False |
| 53 | quartic-16 | mobius_zeta | 900 | reflection | 2 | 1202903265865581993797987036121/5237693404423743371377586478730182656 … 1202903265871443469456867814361/5237693404423743371377586478730182656 | 0.087274536 | True |
| 53 | quartic-16 | mobius_zeta | 900 | same q | 1 | 48193680724752355/22683539295125867855872 … 3012105045309715/1417721205945366740992 | 0.80737667 | True |
| 53 | quartic-16 | mobius_zeta | 900 | same q | 2 | 906680559902237819110397537241/5237693404423743371377586478730182656 … 129525794272585613538468330783/748241914917677624482512354104311808 | 0.065782617 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 2 | 1 | 1652765872434415/1417721205945366740992 … 26444253959153725/22683539295125867855872 | 0.44301397 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 2 | 2 | 544349411998982766188276444121/5237693404423743371377586478730182656 … 77764201714977748835308174623/748241914917677624482512354104311808 | 0.039494316 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 4 | 1 | 25553666071954645/22683539295125867855872 … 12776833036078865/11341769647562933927936 | 0.42809417 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 4 | 2 | 534653969753559641073610091481/5237693404423743371377586478730182656 … 534653969759421116732490869721/5237693404423743371377586478730182656 | 0.038790881 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 8 | 1 | 1670043281428895/1620252806794704846848 … 23380605940207615/22683539295125867855872 | 0.39168944 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 8 | 2 | 495269409009736897911051217881/5237693404423743371377586478730182656 … 70752772716514053367133142303/748241914917677624482512354104311808 | 0.035933403 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 16 | 1 | 5844241663292905/5670884823781466963968 … 3339566664767815/3240505613589409693696 | 0.39162847 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 16 | 2 | 495255448445963852785804078041/5237693404423743371377586478730182656 … 495255448451825328444684856281/5237693404423743371377586478730182656 | 0.03593239 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 32 | 1 | 11582160292722335/11341769647562933927936 … 23164320585647755/22683539295125867855872 | 0.38806606 | True |
| 53 | quartic-16 | mobius_zeta | 900 | 32 | 2 | 492780466960699248467109964761/5237693404423743371377586478730182656 … 492780466966560724125990743001/5237693404423743371377586478730182656 | 0.035752822 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | unsigned | 1 | 2548915763180064404315/1757959562634105894507380736 … 10195663052793115521155/7031838250536423578029522944 | 1.8595904 | False |
| 54 | quartic-24 | invL_chi_neg4 | 12 | unsigned | 2 | 6537892164264933680113153324002577/60955135957517933571581177992489916694528 … 6537892164343879143557728570233457/60955135957517933571581177992489916694528 | 0.13756189 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | reflection | 1 | 6278212764325208617715/7031838250536423578029522944 … 3139106382199033260805/3515919125268211789014761472 | 1.1450853 | False |
| 54 | quartic-24 | invL_chi_neg4 | 12 | reflection | 2 | 3972723533523449115143581848548017/60955135957517933571581177992489916694528 … 3972723533602394578588157094778897/60955135957517933571581177992489916694528 | 0.083588923 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | same q | 1 | 4672214775392310584795/7031838250536423578029522944 … 2336107387732584244345/3515919125268211789014761472 | 0.85216682 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | same q | 2 | 2926487620751193298440121580026417/60955135957517933571581177992489916694528 … 2926487620830138761884696826257297/60955135957517933571581177992489916694528 | 0.061575377 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 2 | 1 | 401416407439712027125/878979781317052947253690368 … 3211331259590554120895/7031838250536423578029522944 | 0.58571578 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 2 | 2 | 1980349845696554212058994732402577/60955135957517933571581177992489916694528 … 1980349845775499675503569978633457/60955135957517933571581177992489916694528 | 0.041667967 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 4 | 1 | 537762380934075082205/1757959562634105894507380736 … 2151049523809158232715/7031838250536423578029522944 | 0.39233064 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 4 | 2 | 1293343108654907653555353320645137/60955135957517933571581177992489916694528 … 1293343108733853116999928566876017/60955135957517933571581177992489916694528 | 0.027212857 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 8 | 1 | 1508192325687114867485/7031838250536423578029522944 … 377048081439993192845/1757959562634105894507380736 | 0.2750797 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 8 | 2 | 850311812233975961501209872990577/60955135957517933571581177992489916694528 … 850311812312921424945785119221457/60955135957517933571581177992489916694528 | 0.017891164 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 16 | 1 | 625866792189766247575/3515919125268211789014761472 … 1251733584452390399045/7031838250536423578029522944 | 0.22830411 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 16 | 2 | 707496453404410669248670943228497/60955135957517933571581177992489916694528 … 707496453483356132693246189459377/60955135957517933571581177992489916694528 | 0.014886228 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 32 | 1 | 64365690040925986475/439489890658526473626845184 … 1029851040727673687495/7031838250536423578029522944 | 0.18783488 | True |
| 54 | quartic-24 | invL_chi_neg4 | 12 | 32 | 2 | 562668582411415742292244509616657/60955135957517933571581177992489916694528 … 562668582490361205736819755847537/60955135957517933571581177992489916694528 | 0.011838946 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | unsigned | 1 | 2548915763180064404315/1757959562634105894507380736 … 10195663052793115521155/7031838250536423578029522944 | 1.8595904 | False |
| 55 | quartic-24 | invL_chi_neg4 | 24 | unsigned | 2 | 6537892164264933680113153324002577/60955135957517933571581177992489916694528 … 6537892164343879143557728570233457/60955135957517933571581177992489916694528 | 0.13756189 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | reflection | 1 | 6024301846612979917925/7031838250536423578029522944 … 1506075461671459455455/1757959562634105894507380736 | 1.0987744 | False |
| 55 | quartic-24 | invL_chi_neg4 | 24 | reflection | 2 | 3811030505392166623784331255559537/60955135957517933571581177992489916694528 … 3811030505471112087228906501790417/60955135957517933571581177992489916694528 | 0.080186787 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | same q | 1 | 1036058562039083603405/1757959562634105894507380736 … 4144234248229192317515/7031838250536423578029522944 | 0.75586827 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | same q | 2 | 2587285250905295673968932783308817/60955135957517933571581177992489916694528 … 2587285250984241137413508029539697/60955135957517933571581177992489916694528 | 0.054438318 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 2 | 1 | 2449367150313748121975/7031838250536423578029522944 … 1224683575193303012935/3515919125268211789014761472 | 0.44674089 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 2 | 2 | 1476102430440459757045191768223537/60955135957517933571581177992489916694528 … 1476102430519405220489767014454417/60955135957517933571581177992489916694528 | 0.031058243 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 4 | 1 | 197076248731592788705/878979781317052947253690368 … 1576609989925600213535/7031838250536423578029522944 | 0.28755842 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 4 | 2 | 894482509347227622254113484125777/60955135957517933571581177992489916694528 … 894482509426173085698688730356657/60955135957517933571581177992489916694528 | 0.018820547 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 8 | 1 | 157461678287626279525/878979781317052947253690368 … 1259693426373868140095/7031838250536423578029522944 | 0.22975591 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 8 | 2 | 713120082519496927638972625624657/60955135957517933571581177992489916694528 … 713120082598442391083547871855537/60955135957517933571581177992489916694528 | 0.015004553 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 16 | 1 | 1033578988991812733015/7031838250536423578029522944 … 516789494532335318455/3515919125268211789014761472 | 0.18851482 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 16 | 2 | 566334539370516401954119494187057/60955135957517933571581177992489916694528 … 566334539449461865398694740417937/60955135957517933571581177992489916694528 | 0.011916081 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 32 | 1 | 785292784844304497915/7031838250536423578029522944 … 392646392458581200905/3515919125268211789014761472 | 0.14322981 | True |
| 55 | quartic-24 | invL_chi_neg4 | 24 | 32 | 2 | 400334092555635229422669396744817/60955135957517933571581177992489916694528 … 400334092634580692867244642975697/60955135957517933571581177992489916694528 | 0.0084233135 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | unsigned | 1 | 2548915763180064404315/1757959562634105894507380736 … 10195663052793115521155/7031838250536423578029522944 | 1.8595904 | False |
| 56 | quartic-24 | invL_chi_neg4 | 120 | unsigned | 2 | 6537892164264933680113153324002577/60955135957517933571581177992489916694528 … 6537892164343879143557728570233457/60955135957517933571581177992489916694528 | 0.13756189 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | reflection | 1 | 6069962492569179074045/7031838250536423578029522944 … 1517490623160509244485/1757959562634105894507380736 | 1.1071025 | False |
| 56 | quartic-24 | invL_chi_neg4 | 120 | reflection | 2 | 3848334395024729095039612943884657/60955135957517933571581177992489916694528 … 3848334395103674558484188190115537/60955135957517933571581177992489916694528 | 0.080971688 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | same q | 1 | 1641009991043616995305/3515919125268211789014761472 … 3282019982160091894505/7031838250536423578029522944 | 0.59860872 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | same q | 2 | 2147336814227810725270482153944977/60955135957517933571581177992489916694528 … 2147336814306756188715057400175857/60955135957517933571581177992489916694528 | 0.045181491 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 2 | 1 | 1357602200859298972025/7031838250536423578029522944 … 84850137558259804745/439489890658526473626845184 | 0.24761352 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 2 | 2 | 788192177640290102355822268801777/60955135957517933571581177992489916694528 … 788192177719235565800397515032657/60955135957517933571581177992489916694528 | 0.016584123 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 4 | 1 | 483126452904768976135/3515919125268211789014761472 … 966252905882395856165/7031838250536423578029522944 | 0.17623519 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 4 | 2 | 524320708633230661606034307269137/60955135957517933571581177992489916694528 … 524320708712176125050609553500017/60955135957517933571581177992489916694528 | 0.01103208 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 8 | 1 | 202744251475356178175/1757959562634105894507380736 … 810977005974282616595/7031838250536423578029522944 | 0.14791437 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 8 | 2 | 429444332850056200438660025453137/60955135957517933571581177992489916694528 … 429444332929001663883235271684017/60955135957517933571581177992489916694528 | 0.0090358136 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 16 | 1 | 45586456111981391705/439489890658526473626845184 … 729383297864560171175/7031838250536423578029522944 | 0.13303246 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 16 | 2 | 392254095615953219252531226001297/60955135957517933571581177992489916694528 … 392254095694898682697106472232177/60955135957517933571581177992489916694528 | 0.0082533046 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 32 | 1 | 714258656627531276765/7031838250536423578029522944 … 178564664175097295165/1757959562634105894507380736 | 0.13027388 | True |
| 56 | quartic-24 | invL_chi_neg4 | 120 | 32 | 2 | 388713731349348101152423715129137/60955135957517933571581177992489916694528 … 388713731428293564596998961360017/60955135957517933571581177992489916694528 | 0.0081788129 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | unsigned | 1 | 2548915763180064404315/1757959562634105894507380736 … 10195663052793115521155/7031838250536423578029522944 | 1.8595904 | False |
| 57 | quartic-24 | invL_chi_neg4 | 720 | unsigned | 2 | 6537892164264933680113153324002577/60955135957517933571581177992489916694528 … 6537892164343879143557728570233457/60955135957517933571581177992489916694528 | 0.13756189 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | reflection | 1 | 1463187635431194357545/1757959562634105894507380736 … 5852750541797635334075/7031838250536423578029522944 | 1.0674851 | False |
| 57 | quartic-24 | invL_chi_neg4 | 720 | reflection | 2 | 3778620176243154913987201163785297/60955135957517933571581177992489916694528 … 3778620176322100377431776410016177/60955135957517933571581177992489916694528 | 0.079504851 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | same q | 1 | 496932126110856743965/878979781317052947253690368 … 3975457008959711855615/7031838250536423578029522944 | 0.72508493 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | same q | 2 | 2771402361191246872864435411570897/60955135957517933571581177992489916694528 … 2771402361270192336309010657801777/60955135957517933571581177992489916694528 | 0.058312273 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 2 | 1 | 1147355649496806402485/7031838250536423578029522944 … 286838912392416076595/1757959562634105894507380736 | 0.20926658 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 2 | 2 | 802783833847572082239278866926577/60955135957517933571581177992489916694528 … 802783833926517545683854113157457/60955135957517933571581177992489916694528 | 0.016891142 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 4 | 1 | 905090188507647391235/7031838250536423578029522944 … 452545094290252647565/3515919125268211789014761472 | 0.1650797 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 4 | 2 | 610727977844698232114175667391857/60955135957517933571581177992489916694528 … 610727977923643695558750913622737/60955135957517933571581177992489916694528 | 0.01285015 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 8 | 1 | 782325003664676320625/7031838250536423578029522944 … 97790625467191778065/878979781317052947253690368 | 0.14268852 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 8 | 2 | 525790011120262207780014148979377/60955135957517933571581177992489916694528 … 525790011199207671224589395210257/60955135957517933571581177992489916694528 | 0.011062995 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 16 | 1 | 350859715056851619745/3515919125268211789014761472 … 701719430186561143385/7031838250536423578029522944 | 0.12798684 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 16 | 2 | 485519368634300287537085712192337/60955135957517933571581177992489916694528 … 485519368713245750981660958423217/60955135957517933571581177992489916694528 | 0.010215672 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 32 | 1 | 43584324697639302605/439489890658526473626845184 … 697349195235086745575/7031838250536423578029522944 | 0.12718975 | True |
| 57 | quartic-24 | invL_chi_neg4 | 720 | 32 | 2 | 484915846990703008435355491883857/60955135957517933571581177992489916694528 … 484915847069648471879930738114737/60955135957517933571581177992489916694528 | 0.010202974 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | unsigned | 1 | 2548915763180064404315/1757959562634105894507380736 … 10195663052793115521155/7031838250536423578029522944 | 1.8595904 | False |
| 58 | quartic-24 | invL_chi_neg4 | 900 | unsigned | 2 | 6537892164264933680113153324002577/60955135957517933571581177992489916694528 … 6537892164343879143557728570233457/60955135957517933571581177992489916694528 | 0.13756189 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | reflection | 1 | 727095748334008411015/878979781317052947253690368 … 5816765986744925192015/7031838250536423578029522944 | 1.0609219 | False |
| 58 | quartic-24 | invL_chi_neg4 | 900 | reflection | 2 | 3765994321928688014290357037856337/60955135957517933571581177992489916694528 … 3765994322007633477734932284087217/60955135957517933571581177992489916694528 | 0.079239194 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | same q | 1 | 4365854107804789619285/7031838250536423578029522944 … 1091463526969411880795/1757959562634105894507380736 | 0.79628959 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | same q | 2 | 3050595662976891378875205081745777/60955135957517933571581177992489916694528 … 3050595663055836842319780327976657/60955135957517933571581177992489916694528 | 0.064186698 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 2 | 1 | 1048396465935267636215/7031838250536423578029522944 … 524198233004062770055/3515919125268211789014761472 | 0.19121738 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 2 | 2 | 724097083901787650882826466335217/60955135957517933571581177992489916694528 … 724097083980733114327401712566097/60955135957517933571581177992489916694528 | 0.015235517 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 4 | 1 | 443938221176250747205/3515919125268211789014761472 … 887876442425359398305/7031838250536423578029522944 | 0.16194008 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 4 | 2 | 613479083336658092310654778163857/60955135957517933571581177992489916694528 … 613479083415603555755230024394737/60955135957517933571581177992489916694528 | 0.012908035 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 8 | 1 | 414585891761735314495/3515919125268211789014761472 … 829171783596328532885/7031838250536423578029522944 | 0.15123292 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 8 | 2 | 574104055934802912076188912549457/60955135957517933571581177992489916694528 … 574104056013748375520764158780337/60955135957517933571581177992489916694528 | 0.012079557 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 16 | 1 | 412600216911164407405/3515919125268211789014761472 … 825200433895186718705/7031838250536423578029522944 | 0.15050858 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 16 | 2 | 573487401003011454070092182859217/60955135957517933571581177992489916694528 … 573487401081956917514667429090097/60955135957517933571581177992489916694528 | 0.012066582 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 32 | 1 | 800190686086457870225/7031838250536423578029522944 … 100023835769914471765/878979781317052947253690368 | 0.14594705 | True |
| 58 | quartic-24 | invL_chi_neg4 | 900 | 32 | 2 | 568372889049636687122654204048497/60955135957517933571581177992489916694528 … 568372889128582150567229450279377/60955135957517933571581177992489916694528 | 0.011958969 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 59 | quartic-24 | invL_chi_pos12 | 12 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | reflection | 1 | 4281915585558820266155/7031838250536423578029522944 … 4281915585613468344185/7031838250536423578029522944 | 0.78098002 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | reflection | 2 | 2657779095354871513486041483903217/60955135957517933571581177992489916694528 … 2657779095414085649712786971119537/60955135957517933571581177992489916694528 | 0.055921559 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | same q | 1 | 3621926001743788106585/7031838250536423578029522944 … 3621926001798436184615/7031838250536423578029522944 | 0.6606043 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | same q | 2 | 2246871921639522012353982642900337/60955135957517933571581177992489916694528 … 2246871921698736148580728130116657/60955135957517933571581177992489916694528 | 0.04727578 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 2 | 1 | 336280155069200979805/878979781317052947253690368 … 1345120620304127958235/3515919125268211789014761472 | 0.490674 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 2 | 2 | 1601061238063302580541349049554577/60955135957517933571581177992489916694528 … 1601061238122516716768094536770897/60955135957517933571581177992489916694528 | 0.033687465 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 4 | 1 | 223783033871491747135/878979781317052947253690368 … 895132135513291027555/3515919125268211789014761472 | 0.3265269 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 4 | 2 | 1002128030060240758728719108391697/60955135957517933571581177992489916694528 … 1002128030119454894955464595608017/60955135957517933571581177992489916694528 | 0.021085485 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 8 | 1 | 342467837941688529035/1757959562634105894507380736 … 684935675910701097085/3515919125268211789014761472 | 0.24985129 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 8 | 2 | 744214078482016326215481003791377/60955135957517933571581177992489916694528 … 744214078541230462442226491007697/60955135957517933571581177992489916694528 | 0.015658793 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 16 | 1 | 1038979473365792321615/7031838250536423578029522944 … 1038979473420440399645/7031838250536423578029522944 | 0.18949981 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 16 | 2 | 533733853173206712333468424323697/60955135957517933571581177992489916694528 … 533733853232420848560213911540017/60955135957517933571581177992489916694528 | 0.011230139 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 32 | 1 | 211077174770015510705/1757959562634105894507380736 … 422154349567355060425/3515919125268211789014761472 | 0.15399375 | True |
| 59 | quartic-24 | invL_chi_pos12 | 12 | 32 | 2 | 411158825732499872324431486134097/60955135957517933571581177992489916694528 … 411158825791714008551176973350417/60955135957517933571581177992489916694528 | 0.0086510736 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 60 | quartic-24 | invL_chi_pos12 | 24 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | reflection | 1 | 2125125838085661537175/3515919125268211789014761472 … 1062562919056492788095/1757959562634105894507380736 | 0.77520483 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | reflection | 2 | 2624849165584848556914176841106897/60955135957517933571581177992489916694528 … 2624849165644062693140922328323217/60955135957517933571581177992489916694528 | 0.05522869 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | same q | 1 | 810152588225622897815/1757959562634105894507380736 … 1620305176478569834645/3515919125268211789014761472 | 0.59105601 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | same q | 2 | 1982659492389493164148968067477777/60955135957517933571581177992489916694528 … 1982659492448707300375713554694097/60955135957517933571581177992489916694528 | 0.041716563 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 2 | 1 | 1033546820481639672355/3515919125268211789014761472 … 516773410254481855685/1757959562634105894507380736 | 0.3770179 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 2 | 2 | 1196246798442848766639472270016977/60955135957517933571581177992489916694528 … 1196246798502062902866217757233297/60955135957517933571581177992489916694528 | 0.025169882 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 4 | 1 | 701500661449622981065/3515919125268211789014761472 … 43843791342309188755/219744945329263236813422592 | 0.25589388 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 4 | 2 | 768125498338865018768346324346897/60955135957517933571581177992489916694528 … 768125498398079154995091811563217/60955135957517933571581177992489916694528 | 0.016161906 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 8 | 1 | 1045395012954186729695/7031838250536423578029522944 … 1045395013008834807725/7031838250536423578029522944 | 0.19066995 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 8 | 2 | 538589696776934777469131314388977/60955135957517933571581177992489916694528 … 538589696836148913695876801605297/60955135957517933571581177992489916694528 | 0.01133231 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 16 | 1 | 423518185929058627645/3515919125268211789014761472 … 105879546489095666665/878979781317052947253690368 | 0.15449125 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 16 | 2 | 414244629200754142753839708235537/60955135957517933571581177992489916694528 … 414244629259968278980585195451857/60955135957517933571581177992489916694528 | 0.0087160011 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 32 | 1 | 698449444721505385895/7031838250536423578029522944 … 698449444776153463925/7031838250536423578029522944 | 0.12739043 | True |
| 60 | quartic-24 | invL_chi_pos12 | 24 | 32 | 2 | 319962423728547801110758076366257/60955135957517933571581177992489916694528 … 319962423787761937337503563582577/60955135957517933571581177992489916694528 | 0.0067322365 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 61 | quartic-24 | invL_chi_pos12 | 120 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | reflection | 1 | 537199179784740689965/878979781317052947253690368 … 2148796719166286798875/3515919125268211789014761472 | 0.78383951 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | reflection | 2 | 2675701695556338461730236667529297/60955135957517933571581177992489916694528 … 2675701695615552597956982154745617/60955135957517933571581177992489916694528 | 0.056298663 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | same q | 1 | 2787058147001395532825/7031838250536423578029522944 … 2787058147056043610855/7031838250536423578029522944 | 0.50833247 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | same q | 2 | 1809740782522321634932355945534257/60955135957517933571581177992489916694528 … 1809740782581535771159101432750577/60955135957517933571581177992489916694528 | 0.038078231 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 2 | 1 | 1109409999446044499105/7031838250536423578029522944 … 1109409999500692577135/7031838250536423578029522944 | 0.20234566 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 2 | 2 | 565977610633362724205218122911857/60955135957517933571581177992489916694528 … 565977610692576860431963610128177/60955135957517933571581177992489916694528 | 0.011908571 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 4 | 1 | 200953613815107708065/1757959562634105894507380736 … 401907227657539455145/3515919125268211789014761472 | 0.14660799 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 4 | 2 | 385719010155792498270804043502737/60955135957517933571581177992489916694528 … 385719010215006634497549530719057/60955135957517933571581177992489916694528 | 0.0081158018 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 8 | 1 | 648541835146566864335/7031838250536423578029522944 … 648541835201214942365/7031838250536423578029522944 | 0.11828776 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 8 | 2 | 292199144215235826677103456091057/60955135957517933571581177992489916694528 … 292199144274449962903848943307377/60955135957517933571581177992489916694528 | 0.0061480774 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 16 | 1 | 136390418241321326495/1757959562634105894507380736 … 272780836509966692005/3515919125268211789014761472 | 0.099505176 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 16 | 2 | 216392802745020394207697234675857/60955135957517933571581177992489916694528 … 216392802804234530434442721892177/60955135957517933571581177992489916694528 | 0.0045530582 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 32 | 1 | 464958698313240170795/7031838250536423578029522944 … 464958698367888248825/7031838250536423578029522944 | 0.084803973 | True |
| 61 | quartic-24 | invL_chi_pos12 | 120 | 32 | 2 | 170181782061398103827745271388017/60955135957517933571581177992489916694528 … 170181782120612240054490758604337/60955135957517933571581177992489916694528 | 0.0035807455 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 62 | quartic-24 | invL_chi_pos12 | 720 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | reflection | 1 | 2228671936019767713265/3515919125268211789014761472 … 278583992005886469035/439489890658526473626845184 | 0.81297644 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | reflection | 2 | 2835662050605962675751611565739537/60955135957517933571581177992489916694528 … 2835662050665176811978357052955857/60955135957517933571581177992489916694528 | 0.059664343 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | same q | 1 | 834207402590490909785/1757959562634105894507380736 … 1668414805208305858585/3515919125268211789014761472 | 0.60860547 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | same q | 2 | 2292020389125649701594218983364497/60955135957517933571581177992489916694528 … 2292020389184863837820964470580817/60955135957517933571581177992489916694528 | 0.048225736 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 2 | 1 | 988530769339934660525/7031838250536423578029522944 … 988530769394582738555/7031838250536423578029522944 | 0.18029846 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 2 | 2 | 643430896635853716766157441804977/60955135957517933571581177992489916694528 … 643430896695067852992902929021297/60955135957517933571581177992489916694528 | 0.013538243 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 4 | 1 | 52577595388539656225/439489890658526473626845184 … 420620763135641288815/3515919125268211789014761472 | 0.15343432 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 4 | 2 | 547288304241084154705646530780177/60955135957517933571581177992489916694528 … 547288304300298290932392017996497/60955135957517933571581177992489916694528 | 0.011515334 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 8 | 1 | 179705336557263734525/1757959562634105894507380736 … 359410673141851508065/3515919125268211789014761472 | 0.13110607 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 8 | 2 | 449304915426910312827689484625297/60955135957517933571581177992489916694528 … 449304915486124449054434971841617/60955135957517933571581177992489916694528 | 0.0094536944 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 16 | 1 | 338849665583542609825/3515919125268211789014761472 … 42356208201358331105/439489890658526473626845184 | 0.12360581 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 16 | 2 | 434878999970347595189093690483857/60955135957517933571581177992489916694528 … 434879000029561731415839177700177/60955135957517933571581177992489916694528 | 0.0091501629 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 32 | 1 | 84674415337098647515/878979781317052947253690368 … 338697661375718629075/3515919125268211789014761472 | 0.12355036 | True |
| 62 | quartic-24 | invL_chi_pos12 | 720 | 32 | 2 | 434863580519962518374869882397137/60955135957517933571581177992489916694528 … 434863580579176654601615369613457/60955135957517933571581177992489916694528 | 0.0091498384 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 63 | quartic-24 | invL_chi_pos12 | 900 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | reflection | 1 | 2120927445804410042905/3515919125268211789014761472 … 16569745670560422515/27468118166157904601677824 | 0.77367333 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | reflection | 2 | 2691149174911561949048212586099857/60955135957517933571581177992489916694528 … 2691149174970776085274958073316177/60955135957517933571581177992489916694528 | 0.056623689 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | same q | 1 | 109412810166566738335/219744945329263236813422592 … 1750604962692391852375/3515919125268211789014761472 | 0.63858685 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | same q | 2 | 2390917699232217099896467910035537/60955135957517933571581177992489916694528 … 2390917699291431236123213397251857/60955135957517933571581177992489916694528 | 0.050306606 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 2 | 1 | 204812719187389665485/1757959562634105894507380736 … 409625438402103369985/3515919125268211789014761472 | 0.14942344 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 2 | 2 | 492071331299031774045060048205777/60955135957517933571581177992489916694528 … 492071331358245910271805535422097/60955135957517933571581177992489916694528 | 0.01035353 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 4 | 1 | 180002157814780197575/1757959562634105894507380736 … 360004315656884434165/3515919125268211789014761472 | 0.13132262 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 4 | 2 | 433114044920178419166651606333457/60955135957517933571581177992489916694528 … 433114044979392555393397093549777/60955135957517933571581177992489916694528 | 0.009113027 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 8 | 1 | 687245001773049380045/7031838250536423578029522944 … 687245001827697458075/7031838250536423578029522944 | 0.12534685 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 8 | 2 | 421609812039820921061958617758897/60955135957517933571581177992489916694528 … 421609812099035057288704104975217/60955135957517933571581177992489916694528 | 0.0088709697 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 16 | 1 | 333783516537701766235/3515919125268211789014761472 … 166891758282512902625/1757959562634105894507380736 | 0.12175777 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 16 | 2 | 415135586143056360004209292859857/60955135957517933571581177992489916694528 … 415135586202270496230954780076177/60955135957517933571581177992489916694528 | 0.0087347474 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 32 | 1 | 332166412721728792585/3515919125268211789014761472 … 20760400796815801975/219744945329263236813422592 | 0.12116789 | True |
| 63 | quartic-24 | invL_chi_pos12 | 900 | 32 | 2 | 414645656740687158451273668964177/60955135957517933571581177992489916694528 … 414645656799901294678019156180497/60955135957517933571581177992489916694528 | 0.008724439 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 64 | quartic-24 | invL_chi_pos12 | 30 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | reflection | 1 | 4389289612422382565975/7031838250536423578029522944 … 4389289612477030644005/7031838250536423578029522944 | 0.800564 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | reflection | 2 | 2728807382679032536103253826854577/60955135957517933571581177992489916694528 … 2728807382738246672329999314070897/60955135957517933571581177992489916694528 | 0.057416045 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | same q | 1 | 3106407870281453772125/7031838250536423578029522944 … 3106407870336101850155/7031838250536423578029522944 | 0.56657877 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | same q | 2 | 1921725409019996899144152027109297/60955135957517933571581177992489916694528 … 1921725409079211035370897514325617/60955135957517933571581177992489916694528 | 0.040434467 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 2 | 1 | 1955048231009999972315/7031838250536423578029522944 … 1955048231064648050345/7031838250536423578029522944 | 0.3565819 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 2 | 2 | 1135580015918301049560965597976817/60955135957517933571581177992489916694528 … 1135580015977515185787711085193137/60955135957517933571581177992489916694528 | 0.02389341 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 4 | 1 | 325376930245959384485/1757959562634105894507380736 … 650753860519242807985/3515919125268211789014761472 | 0.23738243 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 4 | 2 | 711676095247204800854221787790097/60955135957517933571581177992489916694528 … 711676095306418937080967275006417/60955135957517933571581177992489916694528 | 0.01497417 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 8 | 1 | 960042306098248125725/7031838250536423578029522944 … 960042306152896203755/7031838250536423578029522944 | 0.17510244 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 8 | 2 | 465240892550812207812096507875377/60955135957517933571581177992489916694528 … 465240892610026344038841995091697/60955135957517933571581177992489916694528 | 0.0097889987 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 16 | 1 | 190968669870245251565/1757959562634105894507380736 … 381937339767814542145/3515919125268211789014761472 | 0.13932336 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 16 | 2 | 351318476839036545563938793508817/60955135957517933571581177992489916694528 … 351318476898250681790684280725137/60955135957517933571581177992489916694528 | 0.0073919902 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 32 | 1 | 309971524183854148315/3515919125268211789014761472 … 154985762105589093665/1757959562634105894507380736 | 0.11307162 | True |
| 64 | quartic-24 | invL_chi_pos12 | 30 | 32 | 2 | 263466356602673511224496524259217/60955135957517933571581177992489916694528 … 263466356661887647451242011475537/60955135957517933571581177992489916694528 | 0.0055435192 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 65 | quartic-24 | invL_chi_pos12 | 210 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | reflection | 1 | 4366596163134080221535/7031838250536423578029522944 … 4366596163188728299565/7031838250536423578029522944 | 0.79642494 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | reflection | 2 | 2740915304901566231352590724528817/60955135957517933571581177992489916694528 … 2740915304960780367579336211745137/60955135957517933571581177992489916694528 | 0.057670804 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | same q | 1 | 2851944884226092189045/7031838250536423578029522944 … 2851944884280740267075/7031838250536423578029522944 | 0.52016718 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | same q | 2 | 1901327358227317487006003436352177/60955135957517933571581177992489916694528 … 1901327358286531623232748923568497/60955135957517933571581177992489916694528 | 0.040005277 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 2 | 1 | 1003222378345292490665/7031838250536423578029522944 … 1003222378399940568695/7031838250536423578029522944 | 0.18297807 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 2 | 2 | 533248468713130983626025072849457/60955135957517933571581177992489916694528 … 533248468772345119852770560065777/60955135957517933571581177992489916694528 | 0.011219926 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 4 | 1 | 725011546858454086175/7031838250536423578029522944 … 725011546913102164205/7031838250536423578029522944 | 0.1322351 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 4 | 2 | 345526482505615439811447671438257/60955135957517933571581177992489916694528 … 345526482564829576038193158654577/60955135957517933571581177992489916694528 | 0.0072701225 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 8 | 1 | 142091093454100658735/1757959562634105894507380736 … 284182186935525356485/3515919125268211789014761472 | 0.10366417 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 8 | 2 | 236373243662718338308157730572497/60955135957517933571581177992489916694528 … 236373243721932474534903217788817/60955135957517933571581177992489916694528 | 0.0049734609 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 16 | 1 | 546213136349842011785/7031838250536423578029522944 … 546213136404490089815/7031838250536423578029522944 | 0.099623997 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 16 | 2 | 226020678295307495654628206461297/60955135957517933571581177992489916694528 … 226020678354521631881373693677617/60955135957517933571581177992489916694528 | 0.0047556355 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 32 | 1 | 265568006526535264195/3515919125268211789014761472 … 132784003276929651605/1757959562634105894507380736 | 0.096874075 | True |
| 65 | quartic-24 | invL_chi_pos12 | 210 | 32 | 2 | 218429646548797350667547820778897/60955135957517933571581177992489916694528 … 218429646608011486894293307995217/60955135957517933571581177992489916694528 | 0.0045959148 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | unsigned | 1 | 3853596531435002571205/3515919125268211789014761472 … 963399132865581652555/878979781317052947253690368 | 1.4057175 | False |
| 66 | quartic-24 | invL_chi_pos12 | 450 | unsigned | 2 | 4904612057570591089075006159901137/60955135957517933571581177992489916694528 … 4904612057629805225301751647117457/60955135957517933571581177992489916694528 | 0.10319652 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | reflection | 1 | 2143725370401442067695/3515919125268211789014761472 … 1071862685214383053355/1757959562634105894507380736 | 0.78198958 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | reflection | 2 | 2719760201262850674931388752839697/60955135957517933571581177992489916694528 … 2719760201322064811158134240056017/60955135957517933571581177992489916694528 | 0.057225685 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | same q | 1 | 3147699498669074516195/7031838250536423578029522944 … 3147699498723722594225/7031838250536423578029522944 | 0.57410997 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | same q | 2 | 2154003024376971755402100910502257/60955135957517933571581177992489916694528 … 2154003024436185891628846397718577/60955135957517933571581177992489916694528 | 0.045321753 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 2 | 1 | 791369893194233350025/7031838250536423578029522944 … 791369893248881428055/7031838250536423578029522944 | 0.14433822 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 2 | 2 | 423081286170299046968758919317297/60955135957517933571581177992489916694528 … 423081286229513183195504406533617/60955135957517933571581177992489916694528 | 0.0089019306 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 4 | 1 | 155572650051955829735/1757959562634105894507380736 … 311145300131235698485/3515919125268211789014761472 | 0.11349979 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 4 | 2 | 306717563958137202576982104937297/60955135957517933571581177992489916694528 … 306717564017351338803727592153617/60955135957517933571581177992489916694528 | 0.0064535553 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 8 | 1 | 590845594385640065465/7031838250536423578029522944 … 590845594440288143495/7031838250536423578029522944 | 0.10776453 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 8 | 2 | 293931000758391837569351038244017/60955135957517933571581177992489916694528 … 293931000817605973796096525460337/60955135957517933571581177992489916694528 | 0.0061845169 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 16 | 1 | 34442252349457576085/439489890658526473626845184 … 275538018822984647695/3515919125268211789014761472 | 0.10051094 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 16 | 2 | 277402811235512122343658911116177/60955135957517933571581177992489916694528 … 277402811294726258570404398332497/60955135957517933571581177992489916694528 | 0.0058367521 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 32 | 1 | 532775547509650863005/7031838250536423578029522944 … 532775547564298941035/7031838250536423578029522944 | 0.097173111 | True |
| 66 | quartic-24 | invL_chi_pos12 | 450 | 32 | 2 | 271633854730063900661014390505137/60955135957517933571581177992489916694528 … 271633854789278036887759877721457/60955135957517933571581177992489916694528 | 0.0057153691 | True |
| 67 | quartic-24 | mobius_zeta | 12 | unsigned | 1 | 7590675871692348606325/3515919125268211789014761472 … 3795337935873499375535/1757959562634105894507380736 | 2.7689318 | False |
| 67 | quartic-24 | mobius_zeta | 12 | unsigned | 2 | 9810264690385065343447616230796017/60955135957517933571581177992489916694528 … 9810264690503498094695164140822577/60955135957517933571581177992489916694528 | 0.20641493 | True |
| 67 | quartic-24 | mobius_zeta | 12 | reflection | 1 | 9450609707280691506305/7031838250536423578029522944 … 9450609707389991795795/7031838250536423578029522944 | 1.7236999 | False |
| 67 | quartic-24 | mobius_zeta | 12 | reflection | 2 | 6049761644743170446039401000484497/60955135957517933571581177992489916694528 … 6049761644861603197286948910511057/60955135957517933571581177992489916694528 | 0.12729128 | True |
| 67 | quartic-24 | mobius_zeta | 12 | same q | 1 | 3504423576155032787095/3515919125268211789014761472 … 27378309189138147905/27468118166157904601677824 | 1.278346 | False |
| 67 | quartic-24 | mobius_zeta | 12 | same q | 2 | 4464939398460249809059186979730097/60955135957517933571581177992489916694528 … 4464939398578682560306734889756657/60955135957517933571581177992489916694528 | 0.093945495 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 2 | 1 | 3836183502043556132735/7031838250536423578029522944 … 3836183502152856422225/7031838250536423578029522944 | 0.69968279 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 2 | 2 | 2359017640836467765215770924968977/60955135957517933571581177992489916694528 … 2359017640954900516463318834995537/60955135957517933571581177992489916694528 | 0.049635406 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 4 | 1 | 2442334398977576018405/7031838250536423578029522944 … 2442334399086876307895/7031838250536423578029522944 | 0.44545819 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 4 | 2 | 1450069296574877313127526660202577/60955135957517933571581177992489916694528 … 1450069296693310064375074570229137/60955135957517933571581177992489916694528 | 0.030510487 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 8 | 1 | 1780170203902655533745/7031838250536423578029522944 … 1780170204011955823235/7031838250536423578029522944 | 0.32468584 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 8 | 2 | 1026349902410849854421062452878737/60955135957517933571581177992489916694528 … 1026349902529282605668610362905297/60955135957517933571581177992489916694528 | 0.021595131 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 16 | 1 | 1403406581134997686835/7031838250536423578029522944 … 1403406581244297976325/7031838250536423578029522944 | 0.2559678 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 16 | 2 | 811118028311915096795176564535377/60955135957517933571581177992489916694528 … 811118028430347848042724474561937/60955135957517933571581177992489916694528 | 0.017066499 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 32 | 1 | 1272917541433065938795/7031838250536423578029522944 … 1272917541542366228285/7031838250536423578029522944 | 0.23216786 | True |
| 67 | quartic-24 | mobius_zeta | 12 | 32 | 2 | 740125086818159404543113805877137/60955135957517933571581177992489916694528 … 740125086936592155790661715903697/60955135957517933571581177992489916694528 | 0.015572757 | True |
| 68 | quartic-24 | mobius_zeta | 24 | unsigned | 1 | 7590675871692348606325/3515919125268211789014761472 … 3795337935873499375535/1757959562634105894507380736 | 2.7689318 | False |
| 68 | quartic-24 | mobius_zeta | 24 | unsigned | 2 | 9810264690385065343447616230796017/60955135957517933571581177992489916694528 … 9810264690503498094695164140822577/60955135957517933571581177992489916694528 | 0.20641493 | True |
| 68 | quartic-24 | mobius_zeta | 24 | reflection | 1 | 1103431153191557164765/878979781317052947253690368 … 4413724612820878803805/3515919125268211789014761472 | 1.6100414 | False |
| 68 | quartic-24 | mobius_zeta | 24 | reflection | 2 | 5626877424069821042629262549643697/60955135957517933571581177992489916694528 … 5626877424188253793876810459670257/60955135957517933571581177992489916694528 | 0.1183935 | True |
| 68 | quartic-24 | mobius_zeta | 24 | same q | 1 | 5822733262466965685645/7031838250536423578029522944 … 5822733262576265975135/7031838250536423578029522944 | 1.0620103 | False |
| 68 | quartic-24 | mobius_zeta | 24 | same q | 2 | 3669519437719660397623993168623697/60955135957517933571581177992489916694528 … 3669519437838093148871541078650257/60955135957517933571581177992489916694528 | 0.077209294 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 2 | 1 | 2841520247268319975925/7031838250536423578029522944 … 2841520247377620265415/7031838250536423578029522944 | 0.51826583 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 2 | 2 | 1724922101647003428483035549902417/60955135957517933571581177992489916694528 … 1724922101765436179730583459928977/60955135957517933571581177992489916694528 | 0.036293586 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 4 | 1 | 1863324400855973146805/7031838250536423578029522944 … 1863324400965273436295/7031838250536423578029522944 | 0.33985236 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 4 | 2 | 1091790138500878020435990893587537/60955135957517933571581177992489916694528 … 1091790138619310771683538803614097/60955135957517933571581177992489916694528 | 0.02297204 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 8 | 1 | 1409572715281517300465/7031838250536423578029522944 … 1409572715390817589955/7031838250536423578029522944 | 0.25709244 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 8 | 2 | 817982281371558627995669200856017/60955135957517933571581177992489916694528 … 817982281489991379243217110882577/60955135957517933571581177992489916694528 | 0.017210928 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 16 | 1 | 639820307025990944875/3515919125268211789014761472 … 159955076770160272405/878979781317052947253690368 | 0.23339408 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 16 | 2 | 747264213673026236574730226052337/60955135957517933571581177992489916694528 … 747264213791458987822278136078897/60955135957517933571581177992489916694528 | 0.01572297 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 32 | 1 | 467184872145653106445/3515919125268211789014761472 … 233592436100151625595/1757959562634105894507380736 | 0.17042001 | True |
| 68 | quartic-24 | mobius_zeta | 24 | 32 | 2 | 489220957952949649483038851772337/60955135957517933571581177992489916694528 … 489220958071382400730586761798897/60955135957517933571581177992489916694528 | 0.010293556 | True |
| 69 | quartic-24 | mobius_zeta | 120 | unsigned | 1 | 7590675871692348606325/3515919125268211789014761472 … 3795337935873499375535/1757959562634105894507380736 | 2.7689318 | False |
| 69 | quartic-24 | mobius_zeta | 120 | unsigned | 2 | 9810264690385065343447616230796017/60955135957517933571581177992489916694528 … 9810264690503498094695164140822577/60955135957517933571581177992489916694528 | 0.20641493 | True |
| 69 | quartic-24 | mobius_zeta | 120 | reflection | 1 | 2229684617307950891375/1757959562634105894507380736 … 4459369234670551927495/3515919125268211789014761472 | 1.6266917 | False |
| 69 | quartic-24 | mobius_zeta | 120 | reflection | 2 | 5698691712449266855945035671688817/60955135957517933571581177992489916694528 … 5698691712567699607192583581715377/60955135957517933571581177992489916694528 | 0.11990452 | True |
| 69 | quartic-24 | mobius_zeta | 120 | same q | 1 | 2304542826067293575155/3515919125268211789014761472 … 576135706530485929975/878979781317052947253690368 | 0.84065268 | True |
| 69 | quartic-24 | mobius_zeta | 120 | same q | 2 | 3017113809657652688256770733878257/60955135957517933571581177992489916694528 … 3017113809776085439504318643904817/60955135957517933571581177992489916694528 | 0.063482216 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 2 | 1 | 839264838472326606445/3515919125268211789014761472 … 419632419263488375595/1757959562634105894507380736 | 0.30614759 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 2 | 2 | 1015330422473910259989951382868017/60955135957517933571581177992489916694528 … 1015330422592343011237499292894577/60955135957517933571581177992489916694528 | 0.021363273 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 4 | 1 | 1173600882956738931275/7031838250536423578029522944 … 1173600883066039220765/7031838250536423578029522944 | 0.21405346 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 4 | 2 | 667339914915551544851202410218897/60955135957517933571581177992489916694528 … 667339915033984296098750320245457/60955135957517933571581177992489916694528 | 0.014041306 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 8 | 1 | 896335578326259602615/7031838250536423578029522944 … 896335578435559892105/7031838250536423578029522944 | 0.16348295 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 8 | 2 | 471374172059017775525484637407697/60955135957517933571581177992489916694528 … 471374172177450526773032547434257/60955135957517933571581177992489916694528 | 0.0099180472 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 16 | 1 | 677126667035333432855/7031838250536423578029522944 … 677126667144633722345/7031838250536423578029522944 | 0.12350136 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 16 | 2 | 315589286431359466441838681565457/60955135957517933571581177992489916694528 … 315589286549792217689386591592017/60955135957517933571581177992489916694528 | 0.0066402226 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 32 | 1 | 569124255669292052975/7031838250536423578029522944 … 569124255778592342465/7031838250536423578029522944 | 0.10380276 | True |
| 69 | quartic-24 | mobius_zeta | 120 | 32 | 2 | 267312620960940078488603990789137/60955135957517933571581177992489916694528 … 267312621079372829736151900815697/60955135957517933571581177992489916694528 | 0.0056244473 | True |
| 70 | quartic-24 | mobius_zeta | 720 | unsigned | 1 | 7590675871692348606325/3515919125268211789014761472 … 3795337935873499375535/1757959562634105894507380736 | 2.7689318 | False |
| 70 | quartic-24 | mobius_zeta | 720 | unsigned | 2 | 9810264690385065343447616230796017/60955135957517933571581177992489916694528 … 9810264690503498094695164140822577/60955135957517933571581177992489916694528 | 0.20641493 | True |
| 70 | quartic-24 | mobius_zeta | 720 | reflection | 1 | 8685580532624445276785/7031838250536423578029522944 … 8685580532733745566275/7031838250536423578029522944 | 1.5841659 | False |
| 70 | quartic-24 | mobius_zeta | 720 | reflection | 2 | 5657293928529946830954068718812497/60955135957517933571581177992489916694528 … 5657293928648379582201616628839057/60955135957517933571581177992489916694528 | 0.11903348 | True |
| 70 | quartic-24 | mobius_zeta | 720 | same q | 1 | 4788765047209269679175/7031838250536423578029522944 … 4788765047318569968665/7031838250536423578029522944 | 0.87342446 | True |
| 70 | quartic-24 | mobius_zeta | 720 | same q | 2 | 3440536149139103547962107007104657/60955135957517933571581177992489916694528 … 3440536149257536299209654917131217/60955135957517933571581177992489916694528 | 0.072391323 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 2 | 1 | 49537680827630834335/219744945329263236813422592 … 792602893296743494105/3515919125268211789014761472 | 0.28912621 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 2 | 2 | 1197189117009691179632929619245297/60955135957517933571581177992489916694528 … 1197189117128123930880477529271857/60955135957517933571581177992489916694528 | 0.025189709 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 4 | 1 | 1245390152487505454675/7031838250536423578029522944 … 1245390152596805744165/7031838250536423578029522944 | 0.22714713 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 4 | 2 | 906093440371463166731573772723217/60955135957517933571581177992489916694528 … 906093440489895917979121682749777/60955135957517933571581177992489916694528 | 0.019064849 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 8 | 1 | 501731882506219338505/3515919125268211789014761472 … 250865941280434741625/1757959562634105894507380736 | 0.18302209 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 8 | 2 | 772012031217745981265760969869617/60955135957517933571581177992489916694528 … 772012031336178732513308879896177/60955135957517933571581177992489916694528 | 0.016243681 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 16 | 1 | 123782177620980066265/878979781317052947253690368 … 495128710538570409805/3515919125268211789014761472 | 0.18061338 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 16 | 2 | 766283528830577232952171875884977/60955135957517933571581177992489916694528 … 766283528949009984199719785911537/60955135957517933571581177992489916694528 | 0.016123149 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 32 | 1 | 959473590559416637355/7031838250536423578029522944 … 959473590668716926845/7031838250536423578029522944 | 0.17499871 | True |
| 70 | quartic-24 | mobius_zeta | 720 | 32 | 2 | 756823414647005530751725849544977/60955135957517933571581177992489916694528 … 756823414765438281999273759571537/60955135957517933571581177992489916694528 | 0.015924102 | True |
| 71 | quartic-24 | mobius_zeta | 900 | unsigned | 1 | 7590675871692348606325/3515919125268211789014761472 … 3795337935873499375535/1757959562634105894507380736 | 2.7689318 | False |
| 71 | quartic-24 | mobius_zeta | 900 | unsigned | 2 | 9810264690385065343447616230796017/60955135957517933571581177992489916694528 … 9810264690503498094695164140822577/60955135957517933571581177992489916694528 | 0.20641493 | True |
| 71 | quartic-24 | mobius_zeta | 900 | reflection | 1 | 8393502524500956914975/7031838250536423578029522944 … 8393502524610257204465/7031838250536423578029522944 | 1.5308937 | False |
| 71 | quartic-24 | mobius_zeta | 900 | reflection | 2 | 5499611155800617954169310568514577/60955135957517933571581177992489916694528 … 5499611155919050705416858478541137/60955135957517933571581177992489916694528 | 0.11571572 | True |
| 71 | quartic-24 | mobius_zeta | 900 | same q | 1 | 161080704882085416295/219744945329263236813422592 … 2577291278168016805465/3515919125268211789014761472 | 0.94014604 | True |
| 71 | quartic-24 | mobius_zeta | 900 | same q | 2 | 3775295015694949583340653382901297/60955135957517933571581177992489916694528 … 3775295015813382334588201292927857/60955135957517933571581177992489916694528 | 0.079434887 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 2 | 1 | 648213059585777300965/3515919125268211789014761472 … 324106529820213722855/1757959562634105894507380736 | 0.23645559 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 2 | 2 | 927613984553352344335697294169457/60955135957517933571581177992489916694528 … 927613984671785095583245204196017/60955135957517933571581177992489916694528 | 0.019517657 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 4 | 1 | 1206761295137615738885/7031838250536423578029522944 … 1206761295246916028375/7031838250536423578029522944 | 0.2201016 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 4 | 2 | 890396329100828401785049055344657/60955135957517933571581177992489916694528 … 890396329219261153032596965371217/60955135957517933571581177992489916694528 | 0.018734571 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 8 | 1 | 1000972694212787755865/7031838250536423578029522944 … 1000972694322088045355/7031838250536423578029522944 | 0.18256774 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 8 | 2 | 766892486047908908300712625262737/60955135957517933571581177992489916694528 … 766892486166341659548260535289297/60955135957517933571581177992489916694528 | 0.016135962 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 16 | 1 | 972140257799096160215/7031838250536423578029522944 … 972140257908396449705/7031838250536423578029522944 | 0.17730899 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 16 | 2 | 757641552824572525129953821165137/60955135957517933571581177992489916694528 … 757641552943005276377501731191697/60955135957517933571581177992489916694528 | 0.015941316 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 32 | 1 | 969248806955896266065/7031838250536423578029522944 … 969248807065196555555/7031838250536423578029522944 | 0.17678161 | True |
| 71 | quartic-24 | mobius_zeta | 900 | 32 | 2 | 756882070022796867295086665060497/60955135957517933571581177992489916694528 … 756882070141229618542634575087057/60955135957517933571581177992489916694528 | 0.015925336 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | unsigned | 1 | 1148332523443535/1417721205945366740992 … 18373320375431165/22683539295125867855872 | 2.4624291 | False |
| 72 | quartic-32 | invL_chi_neg4 | 12 | unsigned | 2 | 648117787787543668050557130992601/10726796092259826424581297108439414079488 … 648117787807322084267923708799961/10726796092259826424581297108439414079488 | 0.18368378 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | reflection | 1 | 44802633222627845/90734157180503471423488 … 44802633223966265/90734157180503471423488 | 1.5011346 | False |
| 72 | quartic-32 | invL_chi_neg4 | 12 | reflection | 2 | 55910535505574663948301569391903/1532399441751403774940185301205630582784 … 391373748558801063855477563550681/10726796092259826424581297108439414079488 | 0.11091967 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | same q | 1 | 4727867172513455/12962022454357638774784 … 33095070208932605/90734157180503471423488 | 1.1088668 | False |
| 72 | quartic-32 | invL_chi_neg4 | 12 | same q | 2 | 288020043819108740742248546135001/10726796092259826424581297108439414079488 … 288020043838887156959615123942361/10726796092259826424581297108439414079488 | 0.081628082 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 2 | 1 | 11041405454396665/45367078590251735711744 … 11041405455065875/45367078590251735711744 | 0.7398956 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 2 | 2 | 188940942463710582948796993858521/10726796092259826424581297108439414079488 … 26991563211926999880880510237983/1532399441751403774940185301205630582784 | 0.053547963 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 4 | 1 | 14669181539399855/90734157180503471423488 … 14669181540738275/90734157180503471423488 | 0.49149825 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 4 | 2 | 123759189192061287124718122920921/10726796092259826424581297108439414079488 … 123759189211839703342084700728281/10726796092259826424581297108439414079488 | 0.03507473 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 8 | 1 | 9991374671760395/90734157180503471423488 … 9991374673098815/90734157180503471423488 | 0.334766 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 8 | 2 | 81636936044672321324211828648921/10726796092259826424581297108439414079488 … 11662419437778676791654058065183/1532399441751403774940185301205630582784 | 0.023136815 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 16 | 1 | 7383990148349705/90734157180503471423488 … 7383990149688125/90734157180503471423488 | 0.24740428 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 16 | 2 | 59946314220242929615988326886361/10726796092259826424581297108439414079488 … 59946314240021345833354904693721/10726796092259826424581297108439414079488 | 0.016989452 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 32 | 1 | 1440782307293615/22683539295125867855872 … 360195576907055/5670884823781466963968 | 0.19309652 | True |
| 72 | quartic-32 | invL_chi_neg4 | 12 | 32 | 2 | 44353926576299123142602051251161/10726796092259826424581297108439414079488 … 6336275228011077051424089865503/1532399441751403774940185301205630582784 | 0.012570396 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | unsigned | 1 | 1148332523443535/1417721205945366740992 … 18373320375431165/22683539295125867855872 | 2.4624291 | False |
| 73 | quartic-32 | invL_chi_neg4 | 24 | unsigned | 2 | 648117787787543668050557130992601/10726796092259826424581297108439414079488 … 648117787807322084267923708799961/10726796092259826424581297108439414079488 | 0.18368378 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | reflection | 1 | 5332047851759725/11341769647562933927936 … 10664095703854055/22683539295125867855872 | 1.4292234 | False |
| 73 | quartic-32 | invL_chi_neg4 | 24 | reflection | 2 | 373653952669740889476158550666201/10726796092259826424581297108439414079488 … 7625590871214679708031125070889/218914205964486253562883614457947226112 | 0.10589768 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | same q | 1 | 2078590752369655/6481011227178819387392 … 14550135267256795/45367078590251735711744 | 0.97501909 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | same q | 2 | 255163036169161701193751724518361/10726796092259826424581297108439414079488 … 255163036188940117411118302325721/10726796092259826424581297108439414079488 | 0.07231604 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 2 | 1 | 16889768216589935/90734157180503471423488 … 16889768217928355/90734157180503471423488 | 0.56590012 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 2 | 2 | 143931919350511355607507356052441/10726796092259826424581297108439414079488 … 20561702767184253117839133408543/1532399441751403774940185301205630582784 | 0.040791906 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 4 | 1 | 5176530244755715/45367078590251735711744 … 5176530245424925/45367078590251735711744 | 0.34688446 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 4 | 2 | 84867587197138842580136178969561/10726796092259826424581297108439414079488 … 84867587216917258797502756776921/10726796092259826424581297108439414079488 | 0.024052417 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 8 | 1 | 1865224210270985/22683539295125867855872 … 932612105302795/11341769647562933927936 | 0.24998107 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 8 | 2 | 8670573319277729950260344421663/1532399441751403774940185301205630582784 … 60694013254722525869188988759001/10726796092259826424581297108439414079488 | 0.017201358 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 16 | 1 | 2894702896688425/45367078590251735711744 … 413528985336805/6481011227178819387392 | 0.19397693 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 16 | 2 | 6380406291450871541917869178143/1532399441751403774940185301205630582784 … 44662844059934517010791662054361/10726796092259826424581297108439414079488 | 0.012657946 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 32 | 1 | 1007254742662865/22683539295125867855872 … 503627371498735/11341769647562933927936 | 0.13499429 | True |
| 73 | quartic-32 | invL_chi_neg4 | 24 | 32 | 2 | 29998147544877977334977009249241/10726796092259826424581297108439414079488 … 29998147564656393552343587056601/10726796092259826424581297108439414079488 | 0.0085018084 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | unsigned | 1 | 1148332523443535/1417721205945366740992 … 18373320375431165/22683539295125867855872 | 2.4624291 | False |
| 74 | quartic-32 | invL_chi_neg4 | 120 | unsigned | 2 | 648117787787543668050557130992601/10726796092259826424581297108439414079488 … 648117787807322084267923708799961/10726796092259826424581297108439414079488 | 0.18368378 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | reflection | 1 | 21600746392410235/45367078590251735711744 … 21600746393079445/45367078590251735711744 | 1.4474876 | False |
| 74 | quartic-32 | invL_chi_neg4 | 120 | reflection | 2 | 54273765892453890976371636469023/1532399441751403774940185301205630582784 … 379916361266955653051968033090521/10726796092259826424581297108439414079488 | 0.10767252 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | same q | 1 | 2704286394954385/11341769647562933927936 … 5408572790243375/22683539295125867855872 | 0.72486773 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | same q | 2 | 197683105794942845647485938396121/10726796092259826424581297108439414079488 … 197683105814721261864852516203481/10726796092259826424581297108439414079488 | 0.056025589 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 2 | 1 | 533564283913415/5670884823781466963968 … 2134257135988265/22683539295125867855872 | 0.2860374 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 2 | 2 | 71704902685103120644441679293401/10726796092259826424581297108439414079488 … 71704902704881536861808257100761/10726796092259826424581297108439414079488 | 0.020321966 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 4 | 1 | 5608119857996525/90734157180503471423488 … 5608119859334945/90734157180503471423488 | 0.18790286 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 4 | 2 | 44993617142440066545824458828761/10726796092259826424581297108439414079488 … 6427659594602640394741576662303/1532399441751403774940185301205630582784 | 0.012751691 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 8 | 1 | 2317171405926175/45367078590251735711744 … 2317171406595385/45367078590251735711744 | 0.15527597 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 8 | 2 | 37582002319998454651037124357081/10726796092259826424581297108439414079488 … 37582002339776870868403702164441/10726796092259826424581297108439414079488 | 0.010651157 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 16 | 1 | 1679876569872295/45367078590251735711744 … 239982367220215/6481011227178819387392 | 0.11257021 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 16 | 2 | 24680391865013265639172211174361/10726796092259826424581297108439414079488 … 24680391884791681856538788981721/10726796092259826424581297108439414079488 | 0.0069946974 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 32 | 1 | 101191826471315/3240505613589409693696 … 354171392816905/11341769647562933927936 | 0.094933515 | True |
| 74 | quartic-32 | invL_chi_neg4 | 120 | 32 | 2 | 2921039949683797027757454294303/1532399441751403774940185301205630582784 … 20447279667564995411668757867481/10726796092259826424581297108439414079488 | 0.0057949863 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | unsigned | 1 | 1148332523443535/1417721205945366740992 … 18373320375431165/22683539295125867855872 | 2.4624291 | False |
| 75 | quartic-32 | invL_chi_neg4 | 720 | unsigned | 2 | 648117787787543668050557130992601/10726796092259826424581297108439414079488 … 648117787807322084267923708799961/10726796092259826424581297108439414079488 | 0.18368378 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | reflection | 1 | 2572254098199245/5670884823781466963968 … 10289016393131585/22683539295125867855872 | 1.3789545 | False |
| 75 | quartic-32 | invL_chi_neg4 | 720 | reflection | 2 | 365971686940673979976899929533401/10726796092259826424581297108439414079488 … 365971686960452396194266507340761/10726796092259826424581297108439414079488 | 0.10372044 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | same q | 1 | 26232126748391855/90734157180503471423488 … 26232126749730275/90734157180503471423488 | 0.8789205 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | same q | 2 | 256822057956119850109276730649561/10726796092259826424581297108439414079488 … 256822057975898266326643308456921/10726796092259826424581297108439414079488 | 0.072786226 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 2 | 1 | 4933077177283925/90734157180503471423488 … 4933077178622345/90734157180503471423488 | 0.16528521 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 2 | 2 | 908740941416524525462257968169/218914205964486253562883614457947226112 … 44528306149188117965017218247641/10726796092259826424581297108439414079488 | 0.012619817 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 4 | 1 | 649028969417315/12962022454357638774784 … 4543202787259625/90734157180503471423488 | 0.15222228 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 4 | 2 | 42734854496614829498310916008921/10726796092259826424581297108439414079488 … 6104979216627606530811070545183/1532399441751403774940185301205630582784 | 0.012111533 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 8 | 1 | 239345575940525/5670884823781466963968 … 957382304096705/22683539295125867855872 | 0.12831029 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 8 | 2 | 36514470758870174574586081274841/10726796092259826424581297108439414079488 … 36514470778648590791952659082201/10726796092259826424581297108439414079488 | 0.010348607 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 16 | 1 | 1577358581077765/45367078590251735711744 … 1577358581746975/45367078590251735711744 | 0.10570037 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 16 | 2 | 30487336797902563010254985456601/10726796092259826424581297108439414079488 … 30487336817680979227621563263961/10726796092259826424581297108439414079488 | 0.0086404501 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 32 | 1 | 2949341211680345/90734157180503471423488 … 2949341213018765/90734157180503471423488 | 0.09881915 | True |
| 75 | quartic-32 | invL_chi_neg4 | 720 | 32 | 2 | 29388050007332613136048330337241/10726796092259826424581297108439414079488 … 4198292861015861336202129734943/1532399441751403774940185301205630582784 | 0.0083289 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | unsigned | 1 | 1148332523443535/1417721205945366740992 … 18373320375431165/22683539295125867855872 | 2.4624291 | False |
| 76 | quartic-32 | invL_chi_neg4 | 900 | unsigned | 2 | 648117787787543668050557130992601/10726796092259826424581297108439414079488 … 648117787807322084267923708799961/10726796092259826424581297108439414079488 | 0.18368378 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | reflection | 1 | 20191219657677415/45367078590251735711744 … 2884459951192375/6481011227178819387392 | 1.3530338 | False |
| 76 | quartic-32 | invL_chi_neg4 | 900 | reflection | 2 | 361726417080694498543339695467481/10726796092259826424581297108439414079488 … 361726417100472914760706273274841/10726796092259826424581297108439414079488 | 0.10251729 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | same q | 1 | 27539215697700125/90734157180503471423488 … 27539215699038545/90734157180503471423488 | 0.92271517 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | same q | 2 | 38898157289326610131298377563423/1532399441751403774940185301205630582784 … 272287101045064687136455220751321/10726796092259826424581297108439414079488 | 0.077169191 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 2 | 1 | 769894007006255/12962022454357638774784 … 5389258050382205/90734157180503471423488 | 0.18056978 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 2 | 2 | 51100265328081642700850604764121/10726796092259826424581297108439414079488 … 51100265347860058918217182571481/10726796092259826424581297108439414079488 | 0.014482383 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 4 | 1 | 139542075424375/2835442411890733481984 … 1116336603729605/22683539295125867855872 | 0.14961366 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 4 | 2 | 43685723509794632729829740866521/10726796092259826424581297108439414079488 … 43685723529573048947196318673881/10726796092259826424581297108439414079488 | 0.01238102 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 8 | 1 | 1960953612450145/45367078590251735711744 … 1960953613119355/45367078590251735711744 | 0.13140546 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 8 | 2 | 40027009916615220518013832227801/10726796092259826424581297108439414079488 … 5718144276627662390768630005023/1532399441751403774940185301205630582784 | 0.011344099 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 16 | 1 | 1886544680214625/45367078590251735711744 … 269506382983405/6481011227178819387392 | 0.12641924 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 16 | 2 | 38987704370292989593372810767321/10726796092259826424581297108439414079488 … 38987704390071405810739388574681/10726796092259826424581297108439414079488 | 0.011049549 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 32 | 1 | 3376900717351835/90734157180503471423488 … 3376900718690255/90734157180503471423488 | 0.11314474 | True |
| 76 | quartic-32 | invL_chi_neg4 | 900 | 32 | 2 | 725738501978283853216016278569/218914205964486253562883614457947226112 … 35561186616714325024951375457241/10726796092259826424581297108439414079488 | 0.010078436 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 77 | quartic-32 | invL_chi_pos12 | 12 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | reflection | 1 | 30292665119768615/90734157180503471423488 … 3786583140096565/11341769647562933927936 | 1.0149709 | False |
| 77 | quartic-32 | invL_chi_pos12 | 12 | reflection | 2 | 264561795654301059954072218987481/10726796092259826424581297108439414079488 … 264561795669136202086359090293721/10726796092259826424581297108439414079488 | 0.074979753 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | same q | 1 | 25603502288963195/90734157180503471423488 … 6400875572491775/22683539295125867855872 | 0.85785813 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | same q | 2 | 224876107793656932037311290895321/10726796092259826424581297108439414079488 … 224876107808492074169598162201561/10726796092259826424581297108439414079488 | 0.063732388 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 2 | 1 | 4753464400885325/22683539295125867855872 … 19013857604545205/90734157180503471423488 | 0.63706879 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 2 | 2 | 166279325117528941192350374783961/10726796092259826424581297108439414079488 … 166279325132364083324637246090201/10726796092259826424581297108439414079488 | 0.047125409 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 4 | 1 | 13000661309653595/90734157180503471423488 … 3250165327664375/22683539295125867855872 | 0.43559365 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 4 | 2 | 111447245397197488807293936430041/10726796092259826424581297108439414079488 … 111447245412032630939580807736281/10726796092259826424581297108439414079488 | 0.031585388 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 8 | 1 | 4748337442852915/45367078590251735711744 … 9496674886709735/90734157180503471423488 | 0.31819083 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 8 | 2 | 81364221186952750382674356956121/10726796092259826424581297108439414079488 … 81364221201787892514961228262361/10726796092259826424581297108439414079488 | 0.023059525 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 16 | 1 | 6844965067903835/90734157180503471423488 … 1711241267226935/22683539295125867855872 | 0.22934397 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 16 | 2 | 57047492065499687605835714227161/10726796092259826424581297108439414079488 … 57047492080334829738122585533401/10726796092259826424581297108439414079488 | 0.016167893 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 32 | 1 | 4818786784975235/90734157180503471423488 … 1204696696494785/22683539295125867855872 | 0.16145586 | True |
| 77 | quartic-32 | invL_chi_pos12 | 12 | 32 | 2 | 36333823556011486509743515069401/10726796092259826424581297108439414079488 … 36333823570846628642030386375641/10726796092259826424581297108439414079488 | 0.010297409 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 78 | quartic-32 | invL_chi_pos12 | 24 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | reflection | 1 | 7549056115659155/22683539295125867855872 … 30196224463640525/90734157180503471423488 | 1.0117396 | False |
| 78 | quartic-32 | invL_chi_pos12 | 24 | reflection | 2 | 262050815334713019899799268715481/10726796092259826424581297108439414079488 … 262050815349548162032086140021721/10726796092259826424581297108439414079488 | 0.074268114 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | same q | 1 | 11265598661907175/45367078590251735711744 … 22531197324818255/90734157180503471423488 | 0.75491901 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | same q | 2 | 195404441916872788730962541767641/10726796092259826424581297108439414079488 … 195404441931707930863249413073881/10726796092259826424581297108439414079488 | 0.055379791 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 2 | 1 | 1037324656330075/6481011227178819387392 … 2074649312803565/12962022454357638774784 | 0.48658513 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 2 | 2 | 124124620353186230578880593751001/10726796092259826424581297108439414079488 … 124124620368021372711167465057241/10726796092259826424581297108439414079488 | 0.035178297 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 4 | 1 | 4855921446973015/45367078590251735711744 … 9711842894949935/90734157180503471423488 | 0.32540014 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 4 | 2 | 83136995788139434924055913262041/10726796092259826424581297108439414079488 … 83136995802974577056342784568281/10726796092259826424581297108439414079488 | 0.023561949 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 8 | 1 | 6913934172275525/90734157180503471423488 … 3456967086639715/45367078590251735711744 | 0.23165482 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 8 | 2 | 57577386424063867016377732131801/10726796092259826424581297108439414079488 … 57577386438899009148664603438041/10726796092259826424581297108439414079488 | 0.016318071 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 16 | 1 | 24639078002075/462929373369915670528 … 689894184201515/12962022454357638774784 | 0.16180674 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 16 | 2 | 36477326225242218210175861877721/10726796092259826424581297108439414079488 … 36477326240077360342462733183961/10726796092259826424581297108439414079488 | 0.01033808 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 32 | 1 | 4041330871369235/90734157180503471423488 … 1010332718093285/22683539295125867855872 | 0.13540681 | True |
| 78 | quartic-32 | invL_chi_pos12 | 24 | 32 | 2 | 29984268733860535585065056824281/10726796092259826424581297108439414079488 … 29984268748695677717351928130521/10726796092259826424581297108439414079488 | 0.008497875 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 79 | quartic-32 | invL_chi_pos12 | 120 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | reflection | 1 | 30400086686766515/90734157180503471423488 … 7600021671942605/22683539295125867855872 | 1.0185701 | False |
| 79 | quartic-32 | invL_chi_pos12 | 120 | reflection | 2 | 265206850890429572051165700910041/10726796092259826424581297108439414079488 … 265206850905264714183452572216281/10726796092259826424581297108439414079488 | 0.075162569 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | same q | 1 | 17764199456934815/90734157180503471423488 … 555131233060585/2835442411890733481984 | 0.59519837 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | same q | 2 | 160395537086270563048226627742681/10726796092259826424581297108439414079488 … 160395537101105705180513499048921/10726796092259826424581297108439414079488 | 0.045457878 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 2 | 1 | 560120862656125/6481011227178819387392 … 1120241725455665/12962022454357638774784 | 0.26273981 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 2 | 2 | 66545376598454688401817967487961/10726796092259826424581297108439414079488 … 66545376613289830534104838794201/10726796092259826424581297108439414079488 | 0.018859699 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 4 | 1 | 2511553120208845/45367078590251735711744 … 5023106241421595/90734157180503471423488 | 0.16830168 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 4 | 2 | 39232110923078300889628887444441/10726796092259826424581297108439414079488 … 39232110937913443021915758750681/10726796092259826424581297108439414079488 | 0.011118816 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 8 | 1 | 1009189668275525/22683539295125867855872 … 4036758674106005/90734157180503471423488 | 0.13525361 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 8 | 2 | 31240302887759583062824363453401/10726796092259826424581297108439414079488 … 31240302902594725195111234759641/10726796092259826424581297108439414079488 | 0.0088538491 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 16 | 1 | 3118750879036505/90734157180503471423488 … 1559375440020205/45367078590251735711744 | 0.10449531 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 16 | 2 | 22942791399164706566962927856601/10726796092259826424581297108439414079488 … 22942791413999848699249799162841/10726796092259826424581297108439414079488 | 0.0065022421 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 32 | 1 | 179695802608625/5670884823781466963968 … 2875132842741905/90734157180503471423488 | 0.096332761 | True |
| 79 | quartic-32 | invL_chi_pos12 | 120 | 32 | 2 | 21695749327322556520844535229401/10726796092259826424581297108439414079488 … 21695749342157698653131406535641/10726796092259826424581297108439414079488 | 0.0061488165 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 80 | quartic-32 | invL_chi_pos12 | 720 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | reflection | 1 | 970638192726775/2835442411890733481984 … 31060422168260705/90734157180503471423488 | 1.040695 | False |
| 80 | quartic-32 | invL_chi_pos12 | 720 | reflection | 2 | 273196597720855898376906557844441/10726796092259826424581297108439414079488 … 273196597735691040509193429150681/10726796092259826424581297108439414079488 | 0.077426952 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | same q | 1 | 5418226466757365/22683539295125867855872 … 21672905868033365/90734157180503471423488 | 0.72616153 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | same q | 2 | 209398882747790863987244490255321/10726796092259826424581297108439414079488 … 209398882762626006119531361561561/10726796092259826424581297108439414079488 | 0.059345971 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 2 | 1 | 1048395333787535/22683539295125867855872 … 4193581336154045/90734157180503471423488 | 0.14050804 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 2 | 2 | 36313644804222660876752692669401/10726796092259826424581297108439414079488 … 36313644819057803009039563975641/10726796092259826424581297108439414079488 | 0.010291691 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 4 | 1 | 1830099031332955/45367078590251735711744 … 3660198063669815/90734157180503471423488 | 0.12263676 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 4 | 2 | 32963428119653796537419663109081/10726796092259826424581297108439414079488 … 32963428134488938669706534415321/10726796092259826424581297108439414079488 | 0.0093422019 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 8 | 1 | 893828037659135/22683539295125867855872 … 3575312151640445/90734157180503471423488 | 0.11979262 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 8 | 2 | 32730886525988303085296754846681/10726796092259826424581297108439414079488 … 32730886540823445217583626152921/10726796092259826424581297108439414079488 | 0.009276297 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 16 | 1 | 3539717341655435/90734157180503471423488 … 884929335664835/22683539295125867855872 | 0.1186 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 16 | 2 | 32653303537352778488570320481241/10726796092259826424581297108439414079488 … 32653303552187920620857191787481/10726796092259826424581297108439414079488 | 0.0092543091 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 32 | 1 | 3520705362098195/90734157180503471423488 … 880176340775525/22683539295125867855872 | 0.11796299 | True |
| 80 | quartic-32 | invL_chi_pos12 | 720 | 32 | 2 | 32621114125356962993549796142041/10726796092259826424581297108439414079488 … 32621114140192105125836667448281/10726796092259826424581297108439414079488 | 0.0092451863 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 81 | quartic-32 | invL_chi_pos12 | 900 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | reflection | 1 | 29923162842502595/90734157180503471423488 … 7480790710876625/22683539295125867855872 | 1.0025905 | False |
| 81 | quartic-32 | invL_chi_pos12 | 900 | reflection | 2 | 37690375688798628004161981807903/1532399441751403774940185301205630582784 … 5384339384416847717580015182889/218914205964486253562883614457947226112 | 0.0747731 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | same q | 1 | 22057148158820045/90734157180503471423488 … 11028574079911975/45367078590251735711744 | 0.73903576 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | same q | 2 | 213282411481816969395656783784921/10726796092259826424581297108439414079488 … 213282411496652111527943655091161/10726796092259826424581297108439414079488 | 0.060446606 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 2 | 1 | 4592067562693475/90734157180503471423488 … 1148016890924345/22683539295125867855872 | 0.15385952 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 2 | 2 | 42144827507725353150289428311001/10726796092259826424581297108439414079488 … 42144827522560495282576299617241/10726796092259826424581297108439414079488 | 0.011944313 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 4 | 1 | 3912163288336025/90734157180503471423488 … 1956081644669965/45367078590251735711744 | 0.13107898 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 4 | 2 | 36763185984959831006314370657241/10726796092259826424581297108439414079488 … 36763185999794973138601241963481/10726796092259826424581297108439414079488 | 0.010419096 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 8 | 1 | 3629797516637315/90734157180503471423488 … 907449379410305/22683539295125867855872 | 0.12161818 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 8 | 2 | 34298793708722837180717749201881/10726796092259826424581297108439414079488 … 34298793723557979313004620508121/10726796092259826424581297108439414079488 | 0.0097206593 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 16 | 1 | 3559100668574165/90734157180503471423488 … 1779550334789035/45367078590251735711744 | 0.11924944 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 16 | 2 | 34048839140343943317426086046681/10726796092259826424581297108439414079488 … 34048839155179085449712957352921/10726796092259826424581297108439414079488 | 0.0096498194 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 32 | 1 | 3008473513392155/90734157180503471423488 … 752118378599015/22683539295125867855872 | 0.10080041 | True |
| 81 | quartic-32 | invL_chi_pos12 | 900 | 32 | 2 | 28559019960035605353523640232921/10726796092259826424581297108439414079488 … 28559019974870747485810511539161/10726796092259826424581297108439414079488 | 0.0080939437 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 82 | quartic-32 | invL_chi_pos12 | 30 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | reflection | 1 | 4458694919047265/12962022454357638774784 … 79619552128405/231464686684957835264 | 1.0457356 | False |
| 82 | quartic-32 | invL_chi_pos12 | 30 | reflection | 2 | 272339660976648392932747756661721/10726796092259826424581297108439414079488 … 272339660991483535065034627967961/10726796092259826424581297108439414079488 | 0.077184087 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | same q | 1 | 21590210903654465/90734157180503471423488 … 10795105452329185/45367078590251735711744 | 0.72339079 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | same q | 2 | 26906446451563405162048751697183/1532399441751403774940185301205630582784 … 26906446453682711180946876169503/1532399441751403774940185301205630582784 | 0.053379102 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 2 | 1 | 13620965828911085/90734157180503471423488 … 6810482914957495/45367078590251735711744 | 0.45637726 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 2 | 2 | 118605048986876918588808668605401/10726796092259826424581297108439414079488 … 118605049001712060721095539911641/10726796092259826424581297108439414079488 | 0.033613989 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 4 | 1 | 8942162093967665/90734157180503471423488 … 4471081047485785/45367078590251735711744 | 0.29961161 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 4 | 2 | 77058666993116040983965545753561/10726796092259826424581297108439414079488 … 77058667007951183116252417059801/10726796092259826424581297108439414079488 | 0.021839283 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 8 | 1 | 6731481363227735/90734157180503471423488 … 841435170528955/11341769647562933927936 | 0.22554164 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 8 | 2 | 55755790837545401448551080750041/10726796092259826424581297108439414079488 … 55755790852380543580837952056281/10726796092259826424581297108439414079488 | 0.015801811 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 16 | 1 | 4805702318305445/90734157180503471423488 … 2402851159654675/45367078590251735711744 | 0.16101746 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 16 | 2 | 36953638086815657658055582510041/10726796092259826424581297108439414079488 … 36953638101650799790342453816281/10726796092259826424581297108439414079488 | 0.010473072 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 32 | 1 | 3940990479028475/90734157180503471423488 … 985247620008095/22683539295125867855872 | 0.13204485 | True |
| 82 | quartic-32 | invL_chi_pos12 | 30 | 32 | 2 | 29876554041797313547989628185561/10726796092259826424581297108439414079488 … 29876554056632455680276499491801/10726796092259826424581297108439414079488 | 0.0084673475 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 83 | quartic-32 | invL_chi_pos12 | 210 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | reflection | 1 | 30547152590024465/90734157180503471423488 … 15273576295514185/45367078590251735711744 | 1.0234976 | False |
| 83 | quartic-32 | invL_chi_pos12 | 210 | reflection | 2 | 38197233816876778178690884074783/1532399441751403774940185301205630582784 … 38197233818996084197589008547103/1532399441751403774940185301205630582784 | 0.075778644 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | same q | 1 | 8882468259456595/45367078590251735711744 … 17764936519917095/90734157180503471423488 | 0.59522307 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | same q | 2 | 165354243015801448231243423902681/10726796092259826424581297108439414079488 … 165354243030636590363530295208921/10726796092259826424581297108439414079488 | 0.04686323 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 2 | 1 | 6274130711885585/90734157180503471423488 … 3137065356444745/45367078590251735711744 | 0.21021788 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 2 | 2 | 53136608003104839211273379343321/10726796092259826424581297108439414079488 … 53136608017939981343560250649561/10726796092259826424581297108439414079488 | 0.015059505 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 4 | 1 | 2038966500095815/45367078590251735711744 … 4077933001195535/90734157180503471423488 | 0.13663318 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 4 | 2 | 32461797539679945021328688901081/10726796092259826424581297108439414079488 … 32461797554515087153615560207321/10726796092259826424581297108439414079488 | 0.0092000342 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 8 | 1 | 422868822366685/11341769647562933927936 … 3382950579937385/90734157180503471423488 | 0.11334745 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 8 | 2 | 3713909680632107467427351919903/1532399441751403774940185301205630582784 … 3713909682751413486325476392223/1532399441751403774940185301205630582784 | 0.007367943 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 16 | 1 | 214076044925335/6481011227178819387392 … 428152089994085/12962022454357638774784 | 0.10041815 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 16 | 2 | 23747038341465770801494533565401/10726796092259826424581297108439414079488 … 23747038356300912933781404871641/10726796092259826424581297108439414079488 | 0.0067301746 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 32 | 1 | 205132202340085/6481011227178819387392 … 410264404823585/12962022454357638774784 | 0.096222796 | True |
| 83 | quartic-32 | invL_chi_pos12 | 210 | 32 | 2 | 473851791852769262385922352169/218914205964486253562883614457947226112 … 3316962545088690855599580937503/1532399441751403774940185301205630582784 | 0.0065804484 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | unsigned | 1 | 55298689738461065/90734157180503471423488 … 27649344869732485/45367078590251735711744 | 1.8528102 | False |
| 84 | quartic-32 | invL_chi_pos12 | 450 | unsigned | 2 | 486035284554300034791938416143321/10726796092259826424581297108439414079488 … 486035284569135176924225287449561/10726796092259826424581297108439414079488 | 0.1377478 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | reflection | 1 | 29996134368905405/90734157180503471423488 … 14998067184954655/45367078590251735711744 | 1.0050355 | False |
| 84 | quartic-32 | invL_chi_pos12 | 450 | reflection | 2 | 37605439576759646345899515084063/1532399441751403774940185301205630582784 … 37605439578878952364797639556383/1532399441751403774940185301205630582784 | 0.074604597 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | same q | 1 | 1249292151654905/5670884823781466963968 … 19988674427482385/90734157180503471423488 | 0.66973052 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | same q | 2 | 191264514591358711248606955269081/10726796092259826424581297108439414079488 … 191264514606193853380893826575321/10726796092259826424581297108439414079488 | 0.054206489 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 2 | 1 | 5598806525231165/90734157180503471423488 … 2799403263117535/45367078590251735711744 | 0.18759081 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 2 | 2 | 52425762832368132386840820280281/10726796092259826424581297108439414079488 … 52425762847203274519127691586521/10726796092259826424581297108439414079488 | 0.014858044 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 4 | 1 | 4013620852918505/90734157180503471423488 … 2006810426961205/45367078590251735711744 | 0.13447837 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 4 | 2 | 5072224264678432124194621521183/1532399441751403774940185301205630582784 … 5072224266797738143092745993503/1532399441751403774940185301205630582784 | 0.010062673 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 8 | 1 | 3471188031681365/90734157180503471423488 … 1735594016342635/45367078590251735711744 | 0.11630389 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 8 | 2 | 30747496547354922554242221173721/10726796092259826424581297108439414079488 … 30747496562190064686529092479961/10726796092259826424581297108439414079488 | 0.0087141823 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 16 | 1 | 3206824827059255/90734157180503471423488 … 400853103507895/11341769647562933927936 | 0.10744627 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 16 | 2 | 28431631730569492366942137707481/10726796092259826424581297108439414079488 … 28431631745404634499229009013721/10726796092259826424581297108439414079488 | 0.0080578404 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 32 | 1 | 3137620250914595/90734157180503471423488 … 784405062979625/22683539295125867855872 | 0.10512753 | True |
| 84 | quartic-32 | invL_chi_pos12 | 450 | 32 | 2 | 28190411746596958659325209308121/10726796092259826424581297108439414079488 … 28190411761432100791612080614361/10726796092259826424581297108439414079488 | 0.007989476 | True |
| 85 | quartic-32 | mobius_zeta | 12 | unsigned | 1 | 15695979918796685/12962022454357638774784 … 109871859433584485/90734157180503471423488 | 3.6813115 | False |
| 85 | quartic-32 | mobius_zeta | 12 | unsigned | 2 | 972156801731512416077063546956761/10726796092259826424581297108439414079488 … 972156801761180927049288038968281/10726796092259826424581297108439414079488 | 0.27552004 | True |
| 85 | quartic-32 | mobius_zeta | 12 | reflection | 1 | 4266199481198615/5670884823781466963968 … 34129595850592765/45367078590251735711744 | 2.2870583 | False |
| 85 | quartic-32 | mobius_zeta | 12 | reflection | 2 | 604570630767205936601423088675801/10726796092259826424581297108439414079488 … 604570630796874447573647580687321/10726796092259826424581297108439414079488 | 0.17134204 | True |
| 85 | quartic-32 | mobius_zeta | 12 | same q | 1 | 892349007899215/1620252806794704846848 … 24985772222181865/45367078590251735711744 | 1.6743215 | False |
| 85 | quartic-32 | mobius_zeta | 12 | same q | 2 | 442289052881915245886063174446041/10726796092259826424581297108439414079488 … 63184150415940536694041095208223/1532399441751403774940185301205630582784 | 0.12534963 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 2 | 1 | 26841653275146845/90734157180503471423488 … 26841653277154535/90734157180503471423488 | 0.89934299 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 2 | 2 | 231610606110873025731521675750361/10726796092259826424581297108439414079488 … 33087229448648790957678023965983/1532399441751403774940185301205630582784 | 0.06564102 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 4 | 1 | 16555228332318575/90734157180503471423488 … 16555228334326265/90734157180503471423488 | 0.55469119 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 4 | 2 | 139597921067577439324609100344281/10726796092259826424581297108439414079488 … 139597921097245950296833592355801/10726796092259826424581297108439414079488 | 0.039563602 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 8 | 1 | 11655988470728855/90734157180503471423488 … 1665141210390935/12962022454357638774784 | 0.39053971 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 8 | 2 | 95834833341942359681016781040601/10726796092259826424581297108439414079488 … 13690690481658695807605896150303/1532399441751403774940185301205630582784 | 0.027160657 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 16 | 1 | 2093420293624715/22683539295125867855872 … 4186840588253275/45367078590251735711744 | 0.28056437 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 16 | 2 | 67682613769182926593316429982681/10726796092259826424581297108439414079488 … 67682613798851437565540921994201/10726796092259826424581297108439414079488 | 0.019182005 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 32 | 1 | 7090818413621255/90734157180503471423488 … 7090818415628945/90734157180503471423488 | 0.23758141 | True |
| 85 | quartic-32 | mobius_zeta | 12 | 32 | 2 | 59365237381083243064375063833561/10726796092259826424581297108439414079488 … 59365237410751754036599555845081/10726796092259826424581297108439414079488 | 0.016824768 | True |
| 86 | quartic-32 | mobius_zeta | 24 | unsigned | 1 | 15695979918796685/12962022454357638774784 … 109871859433584485/90734157180503471423488 | 3.6813115 | False |
| 86 | quartic-32 | mobius_zeta | 24 | unsigned | 2 | 972156801731512416077063546956761/10726796092259826424581297108439414079488 … 972156801761180927049288038968281/10726796092259826424581297108439414079488 | 0.27552004 | True |
| 86 | quartic-32 | mobius_zeta | 24 | reflection | 1 | 64242423185437715/90734157180503471423488 … 9177489026777915/12962022454357638774784 | 2.1524745 | False |
| 86 | quartic-32 | mobius_zeta | 24 | reflection | 2 | 566347136703568157588975287495641/10726796092259826424581297108439414079488 … 566347136733236668561199779507161/10726796092259826424581297108439414079488 | 0.16050907 | True |
| 86 | quartic-32 | mobius_zeta | 24 | same q | 1 | 5159692312023085/11341769647562933927936 … 20638769249096185/45367078590251735711744 | 1.3830245 | False |
| 86 | quartic-32 | mobius_zeta | 24 | same q | 2 | 362383856117872991954057151605721/10726796092259826424581297108439414079488 … 362383856147541502926281643617241/10726796092259826424581297108439414079488 | 0.10270361 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 2 | 1 | 19311268295512805/90734157180503471423488 … 19311268297520495/90734157180503471423488 | 0.64703369 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 2 | 2 | 164903080478455158431883922467801/10726796092259826424581297108439414079488 … 164903080508123669404108414479321/10726796092259826424581297108439414079488 | 0.046735366 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 4 | 1 | 245571004970255/1851717493479662682112 … 12032979245550185/90734157180503471423488 | 0.40317098 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 4 | 2 | 99418278382564035347207967697881/10726796092259826424581297108439414079488 … 99418278412232546319432459709401/10726796092259826424581297108439414079488 | 0.028176245 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 8 | 1 | 43083970197065/462929373369915670528 … 4222229080316215/45367078590251735711744 | 0.28293579 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 8 | 2 | 68558474068458780618154972769241/10726796092259826424581297108439414079488 … 9794067728303898798625637825823/1532399441751403774940185301205630582784 | 0.019430234 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 16 | 1 | 7134228422250695/90734157180503471423488 … 7134228424258385/90734157180503471423488 | 0.23903588 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 16 | 2 | 8567008421228650467674004684063/1532399441751403774940185301205630582784 … 59969058978269064245942524799961/10726796092259826424581297108439414079488 | 0.016995898 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 32 | 1 | 745507446353815/11341769647562933927936 … 2982029786419105/45367078590251735711744 | 0.19982879 | True |
| 86 | quartic-32 | mobius_zeta | 24 | 32 | 2 | 50756471579212256518007643663321/10726796092259826424581297108439414079488 … 50756471608880767490232135674841/10726796092259826424581297108439414079488 | 0.014384948 | True |
| 87 | quartic-32 | mobius_zeta | 120 | unsigned | 1 | 15695979918796685/12962022454357638774784 … 109871859433584485/90734157180503471423488 | 3.6813115 | False |
| 87 | quartic-32 | mobius_zeta | 120 | unsigned | 2 | 972156801731512416077063546956761/10726796092259826424581297108439414079488 … 972156801761180927049288038968281/10726796092259826424581297108439414079488 | 0.27552004 | True |
| 87 | quartic-32 | mobius_zeta | 120 | reflection | 1 | 32176751689095925/45367078590251735711744 … 16088375845049885/22683539295125867855872 | 2.1561963 | False |
| 87 | quartic-32 | mobius_zeta | 120 | reflection | 2 | 568225704145571177527720616094681/10726796092259826424581297108439414079488 … 568225704175239688499945108106201/10726796092259826424581297108439414079488 | 0.16104148 | True |
| 87 | quartic-32 | mobius_zeta | 120 | same q | 1 | 15025866475470535/45367078590251735711744 … 3756466619118595/11341769647562933927936 | 1.0068983 | False |
| 87 | quartic-32 | mobius_zeta | 120 | same q | 2 | 265969154765231239806275740462041/10726796092259826424581297108439414079488 … 265969154794899750778500232473561/10726796092259826424581297108439414079488 | 0.075378615 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 2 | 1 | 10352954253724715/90734157180503471423488 … 10352954255732405/90734157180503471423488 | 0.3468809 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 2 | 2 | 12689876594578474007153109400863/1532399441751403774940185301205630582784 … 88829136191717829022296257817561/10726796092259826424581297108439414079488 | 0.025175164 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 4 | 1 | 3755887314321865/45367078590251735711744 … 1877943657662855/22683539295125867855872 | 0.25168576 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 4 | 2 | 63894646963072242935893978475481/10726796092259826424581297108439414079488 … 63894646992740753908118470487001/10726796092259826424581297108439414079488 | 0.018108453 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 8 | 1 | 5453548293430985/90734157180503471423488 … 5453548295438675/90734157180503471423488 | 0.18272386 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 8 | 2 | 45255781751481957285599998602201/10726796092259826424581297108439414079488 … 6465111683021495465403498659103/1532399441751403774940185301205630582784 | 0.012825992 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 16 | 1 | 2158470872309725/45367078590251735711744 … 1079235436656785/22683539295125867855872 | 0.14464129 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 16 | 2 | 35201000905817413869788117560281/10726796092259826424581297108439414079488 … 35201000935485924842012609571801/10726796092259826424581297108439414079488 | 0.0099763549 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 32 | 1 | 3267121074649475/90734157180503471423488 … 466731582379595/12962022454357638774784 | 0.10946652 | True |
| 87 | quartic-32 | mobius_zeta | 120 | 32 | 2 | 26902601019912407403644668308441/10726796092259826424581297108439414079488 … 26902601049580918375869160319961/10726796092259826424581297108439414079488 | 0.0076244961 | True |
| 88 | quartic-32 | mobius_zeta | 720 | unsigned | 1 | 15695979918796685/12962022454357638774784 … 109871859433584485/90734157180503471423488 | 3.6813115 | False |
| 88 | quartic-32 | mobius_zeta | 720 | unsigned | 2 | 972156801731512416077063546956761/10726796092259826424581297108439414079488 … 972156801761180927049288038968281/10726796092259826424581297108439414079488 | 0.27552004 | True |
| 88 | quartic-32 | mobius_zeta | 720 | reflection | 1 | 1904444547878365/2835442411890733481984 … 30471112767057685/45367078590251735711744 | 2.0418997 | False |
| 88 | quartic-32 | mobius_zeta | 720 | reflection | 2 | 543276739699141012130345957944281/10726796092259826424581297108439414079488 … 543276739728809523102570449955801/10726796092259826424581297108439414079488 | 0.15397067 | True |
| 88 | quartic-32 | mobius_zeta | 720 | same q | 1 | 1122297726507425/3240505613589409693696 … 15712168172107795/45367078590251735711744 | 1.0528881 | False |
| 88 | quartic-32 | mobius_zeta | 720 | same q | 2 | 310131846893429010400791002311641/10726796092259826424581297108439414079488 … 310131846923097521373015494323161/10726796092259826424581297108439414079488 | 0.087894812 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 2 | 1 | 6832843501994015/90734157180503471423488 … 6832843504001705/90734157180503471423488 | 0.22893783 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 2 | 2 | 68207237082592233378307490933721/10726796092259826424581297108439414079488 … 68207237112260744350531982945241/10726796092259826424581297108439414079488 | 0.019330689 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 4 | 1 | 436301763503485/6481011227178819387392 … 190882021595515/2835442411890733481984 | 0.20465912 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 4 | 2 | 63522459828414458811767985761241/10726796092259826424581297108439414079488 … 63522459858082969783992477772761/10726796092259826424581297108439414079488 | 0.018002971 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 8 | 1 | 2212211872882075/45367078590251735711744 … 69131621058935/1417721205945366740992 | 0.14824253 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 8 | 2 | 45497955417202294578767232199641/10726796092259826424581297108439414079488 … 45497955446870805550991724211161/10726796092259826424581297108439414079488 | 0.012894626 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 16 | 1 | 540984425388685/11341769647562933927936 … 2163937702558585/45367078590251735711744 | 0.14500763 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 16 | 2 | 45238946162734915501061896104921/10726796092259826424581297108439414079488 … 45238946192403426473286388116441/10726796092259826424581297108439414079488 | 0.01282122 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 32 | 1 | 3907503993283745/90734157180503471423488 … 558214856470205/12962022454357638774784 | 0.13092287 | True |
| 88 | quartic-32 | mobius_zeta | 720 | 32 | 2 | 42624332602168158117281588014041/10726796092259826424581297108439414079488 … 42624332631836669089506080025561/10726796092259826424581297108439414079488 | 0.01208021 | True |
| 89 | quartic-32 | mobius_zeta | 900 | unsigned | 1 | 15695979918796685/12962022454357638774784 … 109871859433584485/90734157180503471423488 | 3.6813115 | False |
| 89 | quartic-32 | mobius_zeta | 900 | unsigned | 2 | 972156801731512416077063546956761/10726796092259826424581297108439414079488 … 972156801761180927049288038968281/10726796092259826424581297108439414079488 | 0.27552004 | True |
| 89 | quartic-32 | mobius_zeta | 900 | reflection | 1 | 7476556750631005/11341769647562933927936 … 29906227003527865/45367078590251735711744 | 2.0040461 | False |
| 89 | quartic-32 | mobius_zeta | 900 | reflection | 2 | 536616081838436084441078269701081/10726796092259826424581297108439414079488 … 536616081868104595413302761712601/10726796092259826424581297108439414079488 | 0.15208296 | True |
| 89 | quartic-32 | mobius_zeta | 900 | same q | 1 | 7879452898658345/22683539295125867855872 … 15758905798320535/45367078590251735711744 | 1.05602 | False |
| 89 | quartic-32 | mobius_zeta | 900 | same q | 2 | 6386012584217680086874473407529/218914205964486253562883614457947226112 … 312914616656334835229073688980441/10726796092259826424581297108439414079488 | 0.08868348 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 2 | 1 | 7800483286468175/90734157180503471423488 … 7800483288475865/90734157180503471423488 | 0.26135909 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 2 | 2 | 82121954488977881674401217735641/10726796092259826424581297108439414079488 … 82121954518646392646625709747161/10726796092259826424581297108439414079488 | 0.023274275 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 4 | 1 | 914914900766705/12962022454357638774784 … 6404404307374625/90734157180503471423488 | 0.21458276 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 4 | 2 | 70344932722093912827395016453081/10726796092259826424581297108439414079488 … 10049276107394631971374215494943/1532399441751403774940185301205630582784 | 0.019936536 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 8 | 1 | 5527302976565945/90734157180503471423488 … 789614711224805/12962022454357638774784 | 0.18519505 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 8 | 2 | 63359921209540644427020276034521/10726796092259826424581297108439414079488 … 9051417319887022199892109720863/1532399441751403774940185301205630582784 | 0.017956906 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 16 | 1 | 1255361548356155/22683539295125867855872 … 358674728245165/6481011227178819387392 | 0.16824606 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 16 | 2 | 59524440225217262873549912632281/10726796092259826424581297108439414079488 … 59524440254885773845774404643801/10726796092259826424581297108439414079488 | 0.016869888 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 32 | 1 | 2449289877628525/45367078590251735711744 … 1224644939316185/22683539295125867855872 | 0.16412936 | True |
| 89 | quartic-32 | mobius_zeta | 900 | 32 | 2 | 58182857438426080993613447654361/10726796092259826424581297108439414079488 … 58182857468094591965837939665881/10726796092259826424581297108439414079488 | 0.016489668 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | unsigned | 1 | 100073886734544772987903/193826854466630780201205760000 … 200147773476510215897681/387653708933261560402411520000 | 3.0656584 | False |
| 90 | quartic-40 | invL_chi_neg4 | 12 | unsigned | 2 | 321724294021062298608233076112960550079/8336236308262002795314869062703513600000000000 … 321724294041009059339681401308273050079/8336236308262002795314869062703513600000000000 | 0.22915576 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | reflection | 1 | 121053525519503782303931/387653708933261560402411520000 … 60526762763462226112903/193826854466630780201205760000 | 1.8541738 | False |
| 90 | quartic-40 | invL_chi_neg4 | 12 | reflection | 2 | 194235567570080835182594653261398050079/8336236308262002795314869062703513600000000000 … 194235567590027595914042978456710550079/8336236308262002795314869062703513600000000000 | 0.13834889 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | same q | 1 | 89133543846818688553931/387653708933261560402411520000 … 44566771927119679237903/193826854466630780201205760000 | 1.3652562 | False |
| 90 | quartic-40 | invL_chi_neg4 | 12 | same q | 2 | 142980152948623476242423471620773050079/8336236308262002795314869062703513600000000000 … 142980152968570236973871796816085550079/8336236308262002795314869062703513600000000000 | 0.10184101 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 2 | 1 | 30040588218172476112903/193826854466630780201205760000 … 60081176443765622147681/387653708933261560402411520000 | 0.92026187 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 2 | 2 | 95862636180939554741219990175460550079/8336236308262002795314869062703513600000000000 … 95862636200886315472668315370773050079/8336236308262002795314869062703513600000000000 | 0.068280437 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 4 | 1 | 38935103522446833085181/387653708933261560402411520000 … 2433443970616718937941/24228356808328847525150720000 | 0.596368 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 4 | 2 | 62426562836628548472812758730148050079/8336236308262002795314869062703513600000000000 … 62426562856575309204261083925460550079/8336236308262002795314869062703513600000000000 | 0.044464801 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 8 | 1 | 27353201375421778397681/387653708933261560402411520000 … 6838300345710612079889/96913427233315390100602880000 | 0.4189683 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 8 | 2 | 43196000782682484375929975527023050079/8336236308262002795314869062703513600000000000 … 43196000802629245107378300722335550079/8336236308262002795314869062703513600000000000 | 0.030767376 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 16 | 1 | 9192109807966569862903/193826854466630780201205760000 … 18384219623353809647681/387653708933261560402411520000 | 0.28159063 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 16 | 2 | 28384914696359081811289531191085550079/8336236308262002795314869062703513600000000000 … 28384914716305842542737856386398050079/8336236308262002795314869062703513600000000000 | 0.020217829 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 32 | 1 | 14260601922772387772681/387653708933261560402411520000 … 3565150482548264423639/96913427233315390100602880000 | 0.21842928 | True |
| 90 | quartic-40 | invL_chi_neg4 | 12 | 32 | 2 | 22216531591129862520149448183273050079/8336236308262002795314869062703513600000000000 … 22216531611076623251597773378585550079/8336236308262002795314869062703513600000000000 | 0.015824252 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | unsigned | 1 | 100073886734544772987903/193826854466630780201205760000 … 200147773476510215897681/387653708933261560402411520000 | 3.0656584 | False |
| 91 | quartic-40 | invL_chi_neg4 | 24 | unsigned | 2 | 321724294021062298608233076112960550079/8336236308262002795314869062703513600000000000 … 321724294041009059339681401308273050079/8336236308262002795314869062703513600000000000 | 0.22915576 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | reflection | 1 | 57511906172099296425403/193826854466630780201205760000 … 115023812351619262772681/387653708933261560402411520000 | 1.7618168 | False |
| 91 | quartic-40 | invL_chi_neg4 | 24 | reflection | 2 | 184465175364277404763407968691085550079/8336236308262002795314869062703513600000000000 … 184465175384224165494856293886398050079/8336236308262002795314869062703513600000000000 | 0.1313897 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | same q | 1 | 38949395929414452675403/193826854466630780201205760000 … 77898791866249575272681/387653708933261560402411520000 | 1.1931738 | False |
| 91 | quartic-40 | invL_chi_neg4 | 24 | same q | 2 | 125042388118295255524242119081710550079/8336236308262002795314869062703513600000000000 … 125042388138242016255690444277023050079/8336236308262002795314869062703513600000000000 | 0.089064408 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 2 | 1 | 44997148668779981522681/387653708933261560402411520000 … 11249287169050162861139/96913427233315390100602880000 | 0.68922019 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 2 | 2 | 72170387519838497519434516542648050079/8336236308262002795314869062703513600000000000 … 72170387539785258250882841737960550079/8336236308262002795314869062703513600000000000 | 0.051405071 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 4 | 1 | 28229937827840090897681/387653708933261560402411520000 … 7057484458815190204889/96913427233315390100602880000 | 0.43239725 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 4 | 2 | 44480199499290936127973471620773050079/8336236308262002795314869062703513600000000000 … 44480199519237696859421796816085550079/8336236308262002795314869062703513600000000000 | 0.031682077 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 8 | 1 | 9259189448994034706653/193826854466630780201205760000 … 18518378905408739335181/387653708933261560402411520000 | 0.28364554 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 8 | 2 | 28616728075623986069957216737960550079/8336236308262002795314869062703513600000000000 … 28616728095570746801405541933273050079/8336236308262002795314869062703513600000000000 | 0.020382944 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 16 | 1 | 14308752014935528397681/387653708933261560402411520000 … 3577188005589049579889/96913427233315390100602880000 | 0.21916679 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 16 | 2 | 22312542203766895935396538027023050079/8336236308262002795314869062703513600000000000 … 22312542223713656666844863222335550079/8336236308262002795314869062703513600000000000 | 0.015892638 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 32 | 1 | 9135855839580485428931/387653708933261560402411520000 … 4567927923500577675403/193826854466630780201205760000 | 0.13993367 | True |
| 91 | quartic-40 | invL_chi_neg4 | 24 | 32 | 2 | 13140015775587832005253364198898050079/8336236308262002795314869062703513600000000000 … 13140015795534592736701689394210550079/8336236308262002795314869062703513600000000000 | 0.009359288 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | unsigned | 1 | 100073886734544772987903/193826854466630780201205760000 … 200147773476510215897681/387653708933261560402411520000 | 3.0656584 | False |
| 92 | quartic-40 | invL_chi_neg4 | 120 | unsigned | 2 | 321724294021062298608233076112960550079/8336236308262002795314869062703513600000000000 … 321724294041009059339681401308273050079/8336236308262002795314869062703513600000000000 | 0.22915576 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | reflection | 1 | 116256274285007372147681/387653708933261560402411520000 … 29064068573107010517389/96913427233315390100602880000 | 1.7806944 | False |
| 92 | quartic-40 | invL_chi_neg4 | 120 | reflection | 2 | 185729026687448424052520248964523050079/8336236308262002795314869062703513600000000000 … 185729026707395184783968574159835550079/8336236308262002795314869062703513600000000000 | 0.13228991 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | same q | 1 | 28341846987775792519153/193826854466630780201205760000 … 56683693982972254960181/387653708933261560402411520000 | 0.86822271 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | same q | 2 | 94238074458348656344737324159835550079/8336236308262002795314869062703513600000000000 … 94238074478295417076185649355148050079/8336236308262002795314869062703513600000000000 | 0.067123304 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 2 | 1 | 10503808924383890175403/193826854466630780201205760000 … 21007617856188450272681/387653708933261560402411520000 | 0.32177315 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 2 | 2 | 32731715300290969507741660097335550079/8336236308262002795314869062703513600000000000 … 32731715320237730239189985292648050079/8336236308262002795314869062703513600000000000 | 0.023313941 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 4 | 1 | 12796618943414723710181/387653708933261560402411520000 … 1599577368854424204007/48456713616657695050301440000 | 0.19600549 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 4 | 2 | 18961786543369585152206166933273050079/8336236308262002795314869062703513600000000000 … 18961786563316345883654492128585550079/8336236308262002795314869062703513600000000000 | 0.013505982 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 8 | 1 | 297889774888184664283/12114178404164423762575360000 … 9532472803842579178931/387653708933261560402411520000 | 0.14600865 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 8 | 2 | 13843084643738285357927890566085550079/8336236308262002795314869062703513600000000000 … 13843084663685046089376215761398050079/8336236308262002795314869062703513600000000000 | 0.0098600655 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 16 | 1 | 426460658482765812941/24228356808328847525150720000 … 6823370543144922928931/387653708933261560402411520000 | 0.10451339 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 16 | 2 | 9827980098353075582927421816085550079/8336236308262002795314869062703513600000000000 … 9827980118299836314375747011398050079/8336236308262002795314869062703513600000000000 | 0.007000212 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 32 | 1 | 5408755641954719803931/387653708933261560402411520000 … 2704377824687694862903/193826854466630780201205760000 | 0.082845774 | True |
| 92 | quartic-40 | invL_chi_neg4 | 120 | 32 | 2 | 7175482530510523460075424745773050079/8336236308262002795314869062703513600000000000 … 7175482550457284191523749941085550079/8336236308262002795314869062703513600000000000 | 0.0051109077 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | unsigned | 1 | 100073886734544772987903/193826854466630780201205760000 … 200147773476510215897681/387653708933261560402411520000 | 3.0656584 | False |
| 93 | quartic-40 | invL_chi_neg4 | 720 | unsigned | 2 | 321724294021062298608233076112960550079/8336236308262002795314869062703513600000000000 … 321724294041009059339681401308273050079/8336236308262002795314869062703513600000000000 | 0.22915576 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | reflection | 1 | 55184264604152507362903/193826854466630780201205760000 … 110368529215725684647681/387653708933261560402411520000 | 1.690512 | False |
| 93 | quartic-40 | invL_chi_neg4 | 720 | reflection | 2 | 178204097274305424575717451112960550079/8336236308262002795314869062703513600000000000 … 178204097294252185307165776308273050079/8336236308262002795314869062703513600000000000 | 0.1269301 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | same q | 1 | 65374444482877094803931/387653708933261560402411520000 … 32687222245148882362903/193826854466630780201205760000 | 1.0013387 | False |
| 93 | quartic-40 | invL_chi_neg4 | 720 | same q | 2 | 117038316297377579007465649355148050079/8336236308262002795314869062703513600000000000 … 117038316317324339738913974550460550079/8336236308262002795314869062703513600000000000 | 0.083363318 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 2 | 1 | 13780927875961047928931/387653708933261560402411520000 … 6890463941690858925403/193826854466630780201205760000 | 0.21108213 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 2 | 2 | 25650332918097785390162875917648050079/8336236308262002795314869062703513600000000000 … 25650332938044546121611201112960550079/8336236308262002795314869062703513600000000000 | 0.018270058 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 4 | 1 | 11066805008413528397681/387653708933261560402411520000 … 2766701253958549579889/96913427233315390100602880000 | 0.16950997 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 4 | 2 | 21651934217384643685207416933273050079/8336236308262002795314869062703513600000000000 … 21651934237331404416655742128585550079/8336236308262002795314869062703513600000000000 | 0.015422104 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 8 | 1 | 8871299731047040116431/387653708933261560402411520000 … 4435649869233855019153/193826854466630780201205760000 | 0.13588147 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 8 | 2 | 17524995650221552707344125917648050079/8336236308262002795314869062703513600000000000 … 17524995670168313438792451112960550079/8336236308262002795314869062703513600000000000 | 0.012482594 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 16 | 1 | 4169256248620487831653/193826854466630780201205760000 … 8338512504661645585181/387653708933261560402411520000 | 0.12772079 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 16 | 2 | 16960299049131959909738837831710550079/8336236308262002795314869062703513600000000000 … 16960299069078720641187163027023050079/8336236308262002795314869062703513600000000000 | 0.012080375 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 32 | 1 | 4018188101399401894153/193826854466630780201205760000 … 8036376210219473710181/387653708933261560402411520000 | 0.12309297 | True |
| 93 | quartic-40 | invL_chi_neg4 | 720 | 32 | 2 | 16765994819574951409122880800460550079/8336236308262002795314869062703513600000000000 … 16765994839521712140571205995773050079/8336236308262002795314869062703513600000000000 | 0.011941978 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | unsigned | 1 | 100073886734544772987903/193826854466630780201205760000 … 200147773476510215897681/387653708933261560402411520000 | 3.0656584 | False |
| 94 | quartic-40 | invL_chi_neg4 | 900 | unsigned | 2 | 321724294021062298608233076112960550079/8336236308262002795314869062703513600000000000 … 321724294041009059339681401308273050079/8336236308262002795314869062703513600000000000 | 0.22915576 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | reflection | 1 | 6679207995209773625441/24228356808328847525150720000 … 106867327930777047928931/387653708933261560402411520000 | 1.6368842 | False |
| 94 | quartic-40 | invL_chi_neg4 | 900 | reflection | 2 | 172525338013750838214329960878585550079/8336236308262002795314869062703513600000000000 … 172525338033697598945778286073898050079/8336236308262002795314869062703513600000000000 | 0.12288527 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | same q | 1 | 4091272907346675969191/24228356808328847525150720000 … 65460366524967485428931/387653708933261560402411520000 | 1.0026548 | False |
| 94 | quartic-40 | invL_chi_neg4 | 900 | same q | 2 | 116930191213183391521876689394210550079/8336236308262002795314869062703513600000000000 … 116930191233130152253325014589523050079/8336236308262002795314869062703513600000000000 | 0.083286303 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 2 | 1 | 1694083544881908579007/48456713616657695050301440000 … 13552668366475938553931/387653708933261560402411520000 | 0.20758588 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 2 | 2 | 25414868212890917331965205019210550079/8336236308262002795314869062703513600000000000 … 25414868232837678063413530214523050079/8336236308262002795314869062703513600000000000 | 0.018102343 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 4 | 1 | 9700420385027020585181/387653708933261560402411520000 … 606276274527980656691/24228356808328847525150720000 | 0.14858109 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 4 | 2 | 19002105090073003003823618105148050079/8336236308262002795314869062703513600000000000 … 19002105110019763735271943300460550079/8336236308262002795314869062703513600000000000 | 0.0135347 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 8 | 1 | 2127868383901830829889/96913427233315390100602880000 … 8511473543027993241431/387653708933261560402411520000 | 0.13037003 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 8 | 2 | 17153431818822395937761474550460550079/8336236308262002795314869062703513600000000000 … 17153431838769156669209799745773050079/8336236308262002795314869062703513600000000000 | 0.012217939 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 16 | 1 | 8307623052242782303931/387653708933261560402411520000 … 4153811529831726112903/193826854466630780201205760000 | 0.12724765 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 16 | 2 | 17047390672483299265921557558273050079/8336236308262002795314869062703513600000000000 … 17047390692430059997369882753585550079/8336236308262002795314869062703513600000000000 | 0.012142408 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 32 | 1 | 6813203503336762772681/387653708933261560402411520000 … 1703300877689358173639/96913427233315390100602880000 | 0.10435767 | True |
| 94 | quartic-40 | invL_chi_neg4 | 900 | 32 | 2 | 14648586285150237134191733339523050079/8336236308262002795314869062703513600000000000 … 14648586305096997865640058534835550079/8336236308262002795314869062703513600000000000 | 0.010433803 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 95 | quartic-40 | invL_chi_pos12 | 12 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | reflection | 1 | 20628539008455108173639/96913427233315390100602880000 … 82514156039385965897681/387653708933261560402411520000 | 1.2638672 | False |
| 95 | quartic-40 | invL_chi_pos12 | 12 | reflection | 2 | 131484694313525250286498701112960550079/8336236308262002795314869062703513600000000000 … 131484694328485403522584868105148050079/8336236308262002795314869062703513600000000000 | 0.093653093 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | same q | 1 | 67842466596586809647681/387653708933261560402411520000 … 33921233301076171425403/193826854466630780201205760000 | 1.0391414 | False |
| 95 | quartic-40 | invL_chi_pos12 | 12 | same q | 2 | 107465726043841275248573705995773050079/8336236308262002795314869062703513600000000000 … 107465726058801428484659872987960550079/8336236308262002795314869062703513600000000000 | 0.076545013 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 2 | 1 | 12303572785047330829889/96913427233315390100602880000 … 49214291145754856522681/387653708933261560402411520000 | 0.75381406 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 2 | 2 | 77386233867988319194098886659835550079/8336236308262002795314869062703513600000000000 … 77386233882948472430185053652023050079/8336236308262002795314869062703513600000000000 | 0.055120181 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 4 | 1 | 4126311263213459360257/48456713616657695050301440000 … 33010490111273208085181/387653708933261560402411520000 | 0.50562085 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 4 | 2 | 51402095159642202890260449159835550079/8336236308262002795314869062703513600000000000 … 51402095174602356126346616152023050079/8336236308262002795314869062703513600000000000 | 0.036612362 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 8 | 1 | 11559201799637636269153/193826854466630780201205760000 … 23118403604840805741431/387653708933261560402411520000 | 0.35410401 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 8 | 2 | 35222792417550560008135595644210550079/8336236308262002795314869062703513600000000000 … 35222792432510713244221762636398050079/8336236308262002795314869062703513600000000000 | 0.02508827 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 16 | 1 | 3966622529253506611139/96913427233315390100602880000 … 15866490122579559647681/387653708933261560402411520000 | 0.24302663 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 16 | 2 | 23298739805550930212646113222335550079/8336236308262002795314869062703513600000000000 … 23298739820511083448732280214523050079/8336236308262002795314869062703513600000000000 | 0.01659508 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 32 | 1 | 5867624248179105019153/193826854466630780201205760000 … 11735248501923743241431/387653708933261560402411520000 | 0.17974851 | True |
| 95 | quartic-40 | invL_chi_pos12 | 12 | 32 | 2 | 17097848562039146675145165956710550079/8336236308262002795314869062703513600000000000 … 17097848576999299911231332948898050079/8336236308262002795314869062703513600000000000 | 0.012178348 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 96 | quartic-40 | invL_chi_pos12 | 24 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | reflection | 1 | 82559765936309547928931/387653708933261560402411520000 … 10319970742734385141507/48456713616657695050301440000 | 1.2645659 | False |
| 96 | quartic-40 | invL_chi_pos12 | 24 | reflection | 2 | 131384954987726541046442407167648050079/8336236308262002795314869062703513600000000000 … 131384955002686694282528574159835550079/8336236308262002795314869062703513600000000000 | 0.093582051 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | same q | 1 | 30729070561028940956653/193826854466630780201205760000 … 61458141127623415116431/387653708933261560402411520000 | 0.9413528 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | same q | 2 | 98107950107073283638334941347335550079/8336236308262002795314869062703513600000000000 … 98107950122033436874421108339523050079/8336236308262002795314869062703513600000000000 | 0.069879715 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 2 | 1 | 37824503070739364335181/387653708933261560402411520000 … 18912251538152448769153/193826854466630780201205760000 | 0.57935696 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 2 | 2 | 59314155278218234267181284120773050079/8336236308262002795314869062703513600000000000 … 59314155293178387503267451112960550079/8336236308262002795314869062703513600000000000 | 0.042247914 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 4 | 1 | 23834837581025360428931/387653708933261560402411520000 … 2979354698323861704007/48456713616657695050301440000 | 0.36507761 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 4 | 2 | 36308980640908911055411850527023050079/8336236308262002795314869062703513600000000000 … 36308980655869064291498017519210550079/8336236308262002795314869062703513600000000000 | 0.025861933 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 8 | 1 | 4006568716497975361139/96913427233315390100602880000 … 16026274871557434647681/387653708933261560402411520000 | 0.24547405 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 8 | 2 | 23625035790955805523557246034835550079/8336236308262002795314869062703513600000000000 … 23625035805915958759643413027023050079/8336236308262002795314869062703513600000000000 | 0.016827492 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 16 | 1 | 11757825630097458085181/387653708933261560402411520000 … 5878912817831495644153/193826854466630780201205760000 | 0.18009432 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 16 | 2 | 17151728784925097110658500917648050079/8336236308262002795314869062703513600000000000 … 17151728799885250346744667909835550079/8336236308262002795314869062703513600000000000 | 0.012216726 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 32 | 1 | 9601085440744692460181/387653708933261560402411520000 … 4800542723155112831653/193826854466630780201205760000 | 0.14705958 | True |
| 96 | quartic-40 | invL_chi_pos12 | 24 | 32 | 2 | 14198510866370779064249448183273050079/8336236308262002795314869062703513600000000000 … 14198510881330932300335615175460550079/8336236308262002795314869062703513600000000000 | 0.010113226 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 97 | quartic-40 | invL_chi_pos12 | 120 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | reflection | 1 | 82621785177690672928931/387653708933261560402411520000 … 10327723147907025766507/48456713616657695050301440000 | 1.2655158 | False |
| 97 | quartic-40 | invL_chi_pos12 | 120 | reflection | 2 | 132777808991488702913762348573898050079/8336236308262002795314869062703513600000000000 … 132777809006448856149848515566085550079/8336236308262002795314869062703513600000000000 | 0.094574145 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | same q | 1 | 5981914649984389047757/48456713616657695050301440000 … 47855317205440645585181/387653708933261560402411520000 | 0.73299869 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | same q | 2 | 81179813743519685098247304628585550079/8336236308262002795314869062703513600000000000 … 81179813758479838334333471620773050079/8336236308262002795314869062703513600000000000 | 0.057822248 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 2 | 1 | 17338034071249563553931/387653708933261560402411520000 … 270906782450235886829/6057089202082211881287680000 | 0.26556623 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 2 | 2 | 25706962660195195359145317323898050079/8336236308262002795314869062703513600000000000 … 25706962675155348595231484316085550079/8336236308262002795314869062703513600000000000 | 0.018310394 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 4 | 1 | 5796422264893323769153/193826854466630780201205760000 … 11592844535352180741431/387653708933261560402411520000 | 0.17756731 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 4 | 2 | 16784369689376352186449433534835550079/8336236308262002795314869062703513600000000000 … 16784369704336505422535600527023050079/8336236308262002795314869062703513600000000000 | 0.011955066 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 8 | 1 | 4491774451603124550403/193826854466630780201205760000 … 8983548908771782303931/387653708933261560402411520000 | 0.13760079 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 8 | 2 | 13353245886399016559746015566085550079/8336236308262002795314869062703513600000000000 … 13353245901359169795832182558273050079/8336236308262002795314869062703513600000000000 | 0.0095111662 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 16 | 1 | 3609393622238343300403/193826854466630780201205760000 … 7218787250042219803931/387653708933261560402411520000 | 0.11056998 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 16 | 2 | 10855585447996217439885312441085550079/8336236308262002795314869062703513600000000000 … 10855585462956370675971479433273050079/8336236308262002795314869062703513600000000000 | 0.0077321483 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 32 | 1 | 5199534438635149491431/387653708933261560402411520000 … 1299883611050170673639/96913427233315390100602880000 | 0.079641138 | True |
| 97 | quartic-40 | invL_chi_pos12 | 120 | 32 | 2 | 7142409465332204379354702089523050079/8336236308262002795314869062703513600000000000 … 7142409480292357615440869081710550079/8336236308262002795314869062703513600000000000 | 0.0050873506 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 98 | quartic-40 | invL_chi_pos12 | 720 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | reflection | 1 | 10262120965259576547757/48456713616657695050301440000 … 82096967727642145585181/387653708933261560402411520000 | 1.2574772 | False |
| 98 | quartic-40 | invL_chi_pos12 | 720 | reflection | 2 | 131442282432941370359995097597335550079/8336236308262002795314869062703513600000000000 … 131442282447901523596081264589523050079/8336236308262002795314869062703513600000000000 | 0.093622884 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | same q | 1 | 53240526748520079178931/387653708933261560402411520000 … 6655065844260701547757/48456713616657695050301440000 | 0.81548381 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | same q | 2 | 94534235735372338978201674745773050079/8336236308262002795314869062703513600000000000 … 94534235750332492214287841737960550079/8336236308262002795314869062703513600000000000 | 0.067334252 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 2 | 1 | 12211963632551465897681/387653708933261560402411520000 … 6105981819058499550403/193826854466630780201205760000 | 0.18705034 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 2 | 2 | 22046886624177660437476440370773050079/8336236308262002795314869062703513600000000000 … 22046886639137813673562607362960550079/8336236308262002795314869062703513600000000000 | 0.015703418 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 4 | 1 | 9594394823927794022681/387653708933261560402411520000 … 4797197414746663612903/193826854466630780201205760000 | 0.1469571 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 4 | 2 | 18281273287580542487420043886398050079/8336236308262002795314869062703513600000000000 … 18281273302540695723506210878585550079/8336236308262002795314869062703513600000000000 | 0.013021271 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 8 | 1 | 8071302501274586991431/387653708933261560402411520000 … 2017825626710030048639/96913427233315390100602880000 | 0.12362794 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 8 | 2 | 15670176424556109994723715761398050079/8336236308262002795314869062703513600000000000 … 15670176439516263230809882753585550079/8336236308262002795314869062703513600000000000 | 0.011161455 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 16 | 1 | 960865564847295297757/48456713616657695050301440000 … 7686924524343895585181/387653708933261560402411520000 | 0.11774043 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 16 | 2 | 15309394244060217648026767519210550079/8336236308262002795314869062703513600000000000 … 15309394259020370884112934511398050079/8336236308262002795314869062703513600000000000 | 0.010904479 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 32 | 1 | 467564177000562687941/24228356808328847525150720000 … 7481026837574536210181/387653708933261560402411520000 | 0.1145867 | True |
| 98 | quartic-40 | invL_chi_pos12 | 720 | 32 | 2 | 15159313656331349028112753847335550079/8336236308262002795314869062703513600000000000 … 15159313671291502264198920839523050079/8336236308262002795314869062703513600000000000 | 0.010797581 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 99 | quartic-40 | invL_chi_pos12 | 900 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | reflection | 1 | 20139521038159303486139/96913427233315390100602880000 … 80558084158202747147681/387653708933261560402411520000 | 1.2339061 | False |
| 99 | quartic-40 | invL_chi_pos12 | 900 | reflection | 2 | 129778968311923617000773310487960550079/8336236308262002795314869062703513600000000000 … 129778968326883770236859477480148050079/8336236308262002795314869062703513600000000000 | 0.092438149 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | same q | 1 | 53860656755054934647681/387653708933261560402411520000 … 26930328380310233925403/193826854466630780201205760000 | 0.82498232 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | same q | 2 | 95409521437645283173991284120773050079/8336236308262002795314869062703513600000000000 … 95409521452605436410077451112960550079/8336236308262002795314869062703513600000000000 | 0.067957695 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 2 | 1 | 181543763837716355579/6057089202082211881287680000 … 11618800891179379960181/387653708933261560402411520000 | 0.17796488 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 2 | 2 | 21098962504397021043747148378585550079/8336236308262002795314869062703513600000000000 … 21098962519357174279833315370773050079/8336236308262002795314869062703513600000000000 | 0.015028237 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 4 | 1 | 9274433976988176835181/387653708933261560402411520000 … 4637216991276855019153/193826854466630780201205760000 | 0.14205627 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 4 | 2 | 17406088326939359095916284120773050079/8336236308262002795314869062703513600000000000 … 17406088341899512332002451112960550079/8336236308262002795314869062703513600000000000 | 0.012397899 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 8 | 1 | 983098655817502329007/48456713616657695050301440000 … 7864789252105551835181/387653708933261560402411520000 | 0.12046478 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 8 | 2 | 15106076361416327381316376894210550079/8336236308262002795314869062703513600000000000 … 15106076376376480617402543886398050079/8336236308262002795314869062703513600000000000 | 0.010759661 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 16 | 1 | 7456557675807825272681/387653708933261560402411520000 … 3728278840686679237903/193826854466630780201205760000 | 0.11421191 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 16 | 2 | 14758628003109226286292426698898050079/8336236308262002795314869062703513600000000000 … 14758628018069379522378593691085550079/8336236308262002795314869062703513600000000000 | 0.010512183 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 32 | 1 | 3154082515681136269153/193826854466630780201205760000 … 6308165036927805741431/387653708933261560402411520000 | 0.096622005 | True |
| 99 | quartic-40 | invL_chi_pos12 | 900 | 32 | 2 | 12443550920072350527726611269210550079/8336236308262002795314869062703513600000000000 … 12443550935032503763812778261398050079/8336236308262002795314869062703513600000000000 | 0.0088632144 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 100 | quartic-40 | invL_chi_pos12 | 30 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | reflection | 1 | 41675975482273546425403/193826854466630780201205760000 … 83351950970112626053931/387653708933261560402411520000 | 1.2766997 | False |
| 100 | quartic-40 | invL_chi_pos12 | 30 | reflection | 2 | 132959403850322749135671816347335550079/8336236308262002795314869062703513600000000000 … 132959403865282902371757983339523050079/8336236308262002795314869062703513600000000000 | 0.09470349 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | same q | 1 | 28755751930036534706653/193826854466630780201205760000 … 57511503865638602616431/387653708933261560402411520000 | 0.88090226 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | same q | 2 | 92788242624872965250637734316085550079/8336236308262002795314869062703513600000000000 … 92788242639833118486723901308273050079/8336236308262002795314869062703513600000000000 | 0.066090627 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 2 | 1 | 33651363221824504960181/387653708933261560402411520000 … 16825681613695019081653/193826854466630780201205760000 | 0.51543708 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 2 | 2 | 52728682487618062960563959902023050079/8336236308262002795314869062703513600000000000 … 52728682502578216196650126894210550079/8336236308262002795314869062703513600000000000 | 0.037557255 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 4 | 1 | 20396421877526360428931/387653708933261560402411520000 … 2549552735386486704007/48456713616657695050301440000 | 0.31241148 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 4 | 2 | 30816912739589944617192836855148050079/8336236308262002795314869062703513600000000000 … 30816912754550097853279003847335550079/8336236308262002795314869062703513600000000000 | 0.021950077 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 8 | 1 | 7340793064060487831653/193826854466630780201205760000 … 14681586133686508866431/387653708933261560402411520000 | 0.22487749 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 8 | 2 | 21454374082997757119889921816085550079/8336236308262002795314869062703513600000000000 … 21454374097957910355976088808273050079/8336236308262002795314869062703513600000000000 | 0.015281387 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 16 | 1 | 11075571134348829178931/387653708933261560402411520000 … 1384446392489295297757/48456713616657695050301440000 | 0.16964424 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 16 | 2 | 15851745110721194808773237245773050079/8336236308262002795314869062703513600000000000 … 15851745125681348044859404237960550079/8336236308262002795314869062703513600000000000 | 0.011290782 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 32 | 1 | 8783812107405215897681/387653708933261560402411520000 … 4391906056485374550403/193826854466630780201205760000 | 0.13454143 | True |
| 100 | quartic-40 | invL_chi_pos12 | 30 | 32 | 2 | 12848443642634863444635942323898050079/8336236308262002795314869062703513600000000000 … 12848443657595016680722109316085550079/8336236308262002795314869062703513600000000000 | 0.0091516088 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 101 | quartic-40 | invL_chi_pos12 | 210 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | reflection | 1 | 82387019909088051835181/387653708933261560402411520000 … 41193509957326792519153/193826854466630780201205760000 | 1.2619199 | False |
| 101 | quartic-40 | invL_chi_pos12 | 210 | reflection | 2 | 132700484087089343677593520448898050079/8336236308262002795314869062703513600000000000 … 132700484102049496913679687441085550079/8336236308262002795314869062703513600000000000 | 0.094519068 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | same q | 1 | 22952880670671831581653/193826854466630780201205760000 … 45905761346909196366431/387653708933261560402411520000 | 0.70313739 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | same q | 2 | 78550949704950078636393330019210550079/8336236308262002795314869062703513600000000000 … 78550949719910231872479497011398050079/8336236308262002795314869062703513600000000000 | 0.055949778 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 2 | 1 | 14135307391505243241431/387653708933261560402411520000 … 3533826849267694111139/96913427233315390100602880000 | 0.21651015 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 2 | 2 | 21434473332218413252700424745773050079/8336236308262002795314869062703513600000000000 … 21434473347178566488786591737960550079/8336236308262002795314869062703513600000000000 | 0.015267212 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 4 | 1 | 2353087408823838642389/96913427233315390100602880000 … 9412349640860887772681/387653708933261560402411520000 | 0.14416872 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 4 | 2 | 14026959339995357945327363222335550079/8336236308262002795314869062703513600000000000 … 14026959354955511181413530214523050079/8336236308262002795314869062703513600000000000 | 0.0099910346 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 8 | 1 | 7539051643718501053931/387653708933261560402411520000 … 235595364040126070533/12114178404164423762575360000 | 0.11547546 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 8 | 2 | 11496837144732164441622338808273050079/8336236308262002795314869062703513600000000000 … 11496837159692317677708505800460550079/8336236308262002795314869062703513600000000000 | 0.008188895 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 16 | 1 | 5165180288213184647681/387653708933261560402411520000 … 2582590146889358925403/193826854466630780201205760000 | 0.079114936 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 16 | 2 | 7324466490747895508832924745773050079/8336236308262002795314869062703513600000000000 … 7324466505708048744919091737960550079/8336236308262002795314869062703513600000000000 | 0.005217025 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 32 | 1 | 2226410558426753456653/193826854466630780201205760000 … 4452821122419040116431/387653708933261560402411520000 | 0.068203749 | True |
| 101 | quartic-40 | invL_chi_pos12 | 210 | 32 | 2 | 6468110381758203414512011659835550079/8336236308262002795314869062703513600000000000 … 6468110396718356650598178652023050079/8336236308262002795314869062703513600000000000 | 0.0046070651 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | unsigned | 1 | 18803430218308182016507/48456713616657695050301440000 … 150427441752030989335181/387653708933261560402411520000 | 2.3040933 | False |
| 102 | quartic-40 | invL_chi_pos12 | 450 | unsigned | 2 | 241439443599011821930331445253585550079/8336236308262002795314869062703513600000000000 … 241439443613971975166417612245773050079/8336236308262002795314869062703513600000000000 | 0.17197097 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | reflection | 1 | 80991576708004329178931/387653708933261560402411520000 … 10123947089196232797757/48456713616657695050301440000 | 1.2405459 | False |
| 102 | quartic-40 | invL_chi_pos12 | 450 | reflection | 2 | 130439563305499605585045649355148050079/8336236308262002795314869062703513600000000000 … 130439563320459758821131816347335550079/8336236308262002795314869062703513600000000000 | 0.092908674 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | same q | 1 | 49803477951972344803931/387653708933261560402411520000 … 3112717372346117375441/24228356808328847525150720000 | 0.76283862 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | same q | 2 | 88232390848363872338385414980148050079/8336236308262002795314869062703513600000000000 … 88232390863324025574471581972335550079/8336236308262002795314869062703513600000000000 | 0.062845614 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 2 | 1 | 11588073067058313553931/387653708933261560402411520000 … 181063641759747605579/6057089202082211881287680000 | 0.17749422 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 2 | 2 | 18889304904062979391207299745773050079/8336236308262002795314869062703513600000000000 … 18889304919023132627293466737960550079/8336236308262002795314869062703513600000000000 | 0.013454356 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 4 | 1 | 7684907280806501053931/387653708933261560402411520000 … 240153352699126070533/12114178404164423762575360000 | 0.11770953 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 4 | 2 | 12017398729102430681899106386398050079/8336236308262002795314869062703513600000000000 … 12017398744062583917985273378585550079/8336236308262002795314869062703513600000000000 | 0.0085596774 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 8 | 1 | 6185175572988790116431/387653708933261560402411520000 … 1546293894638580829889/96913427233315390100602880000 | 0.094738179 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 8 | 2 | 9496347362437702017659389589523050079/8336236308262002795314869062703513600000000000 … 9496347377397855253745556581710550079/8336236308262002795314869062703513600000000000 | 0.0067639987 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 16 | 1 | 5133199641218641678931/387653708933261560402411520000 … 641649955848021860257/48456713616657695050301440000 | 0.07862509 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 16 | 2 | 7884618392287839897541147402023050079/8336236308262002795314869062703513600000000000 … 7884618407247993133627314394210550079/8336236308262002795314869062703513600000000000 | 0.0056160065 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 32 | 1 | 2366702063094808144153/193826854466630780201205760000 … 4733404131755149491431/387653708933261560402411520000 | 0.072501432 | True |
| 102 | quartic-40 | invL_chi_pos12 | 450 | 32 | 2 | 7548808716551373634937714784835550079/8336236308262002795314869062703513600000000000 … 7548808731511526871023881777023050079/8336236308262002795314869062703513600000000000 | 0.0053768181 | True |
| 103 | quartic-40 | mobius_zeta | 12 | unsigned | 1 | 4684515268304493699329/6057089202082211881287680000 … 299808977182618622147681/387653708933261560402411520000 | 4.5921666 | False |
| 103 | quartic-40 | mobius_zeta | 12 | unsigned | 2 | 482813167300704011445413178652023050079/8336236308262002795314869062703513600000000000 … 482813167330624207667585615175460550079/8336236308262002795314869062703513600000000000 | 0.34389513 | True |
| 103 | quartic-40 | mobius_zeta | 12 | reflection | 1 | 186009772090126669022681/387653708933261560402411520000 … 93004886050628847206653/193826854466630780201205760000 | 2.849107 | False |
| 103 | quartic-40 | mobius_zeta | 12 | reflection | 2 | 298194388283367516554270087831710550079/8336236308262002795314869062703513600000000000 … 298194388313287712776442524355148050079/8336236308262002795314869062703513600000000000 | 0.21239603 | True |
| 103 | quartic-40 | mobius_zeta | 12 | same q | 1 | 1053523995987775169977/3028544601041105940643840000 … 134851071497566247147681/387653708933261560402411520000 | 2.0655105 | False |
| 103 | quartic-40 | mobius_zeta | 12 | same q | 2 | 216098508369779181354439721620773050079/8336236308262002795314869062703513600000000000 … 216098508399699377576612158144210550079/8336236308262002795314869062703513600000000000 | 0.15392129 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 2 | 1 | 36398386661037608925403/193826854466630780201205760000 … 72796773333206243241431/387653708933261560402411520000 | 1.1150263 | False |
| 103 | quartic-40 | mobius_zeta | 12 | 2 | 2 | 115164507218109514989060532167648050079/8336236308262002795314869062703513600000000000 … 115164507248029711211232968691085550079/8336236308262002795314869062703513600000000000 | 0.082028653 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 4 | 1 | 22800086710491245644153/193826854466630780201205760000 … 45600173432113516678931/387653708933261560402411520000 | 0.69845671 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 4 | 2 | 71422122179079167826591567323898050079/8336236308262002795314869062703513600000000000 … 71422122208999364048764003847335550079/8336236308262002795314869062703513600000000000 | 0.050872101 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 8 | 1 | 31215192362744231522681/387653708933261560402411520000 … 15607596186937628456653/193826854466630780201205760000 | 0.47812232 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 8 | 2 | 48340838752742335568968613222335550079/8336236308262002795314869062703513600000000000 … 48340838782662531791141049745773050079/8336236308262002795314869062703513600000000000 | 0.034431909 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 16 | 1 | 22788560729054102616431/387653708933261560402411520000 … 1424285046261570500441/24228356808328847525150720000 | 0.34905181 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 16 | 2 | 35437541360976491207888515566085550079/8336236308262002795314869062703513600000000000 … 35437541390896687430060952089523050079/8336236308262002795314869062703513600000000000 | 0.02524123 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 32 | 1 | 15786010471837575272681/387653708933261560402411520000 … 7893005241484300331653/193826854466630780201205760000 | 0.24179393 | True |
| 103 | quartic-40 | mobius_zeta | 12 | 32 | 2 | 23747054491178220369226982362960550079/8336236308262002795314869062703513600000000000 … 23747054521098416591399418886398050079/8336236308262002795314869062703513600000000000 | 0.016914403 | True |
| 104 | quartic-40 | mobius_zeta | 24 | unsigned | 1 | 4684515268304493699329/6057089202082211881287680000 … 299808977182618622147681/387653708933261560402411520000 | 4.5921666 | False |
| 104 | quartic-40 | mobius_zeta | 24 | unsigned | 2 | 482813167300704011445413178652023050079/8336236308262002795314869062703513600000000000 … 482813167330624207667585615175460550079/8336236308262002795314869062703513600000000000 | 0.34389513 | True |
| 104 | quartic-40 | mobius_zeta | 24 | reflection | 1 | 174876665914719626053931/387653708933261560402411520000 … 43719166481462662861139/96913427233315390100602880000 | 2.6785815 | False |
| 104 | quartic-40 | mobius_zeta | 24 | reflection | 2 | 280732625210637869117672363222335550079/8336236308262002795314869062703513600000000000 … 280732625240558065339844799745773050079/8336236308262002795314869062703513600000000000 | 0.19995847 | True |
| 104 | quartic-40 | mobius_zeta | 24 | same q | 1 | 112986990042344149491431/387653708933261560402411520000 … 14123373756684396860257/48456713616657695050301440000 | 1.7306189 | False |
| 104 | quartic-40 | mobius_zeta | 24 | same q | 2 | 181632884199706706137668476503585550079/8336236308262002795314869062703513600000000000 … 181632884229626902359840913027023050079/8336236308262002795314869062703513600000000000 | 0.12937233 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 2 | 1 | 52607198251043606522681/387653708933261560402411520000 … 26303599131087315956653/193826854466630780201205760000 | 0.80578313 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 2 | 2 | 82752231767899567237902880800460550079/8336236308262002795314869062703513600000000000 … 82752231797819763460075317323898050079/8336236308262002795314869062703513600000000000 | 0.05894224 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 4 | 1 | 16119607727630214394153/193826854466630780201205760000 … 32239215466391454178931/387653708933261560402411520000 | 0.49380725 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 4 | 2 | 50140450416193312350660649355148050079/8336236308262002795314869062703513600000000000 … 50140450446113508572833085878585550079/8336236308262002795314869062703513600000000000 | 0.035713725 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 8 | 1 | 2864870345403396860257/48456713616657695050301440000 … 22918962774358200272681/387653708933261560402411520000 | 0.35104918 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 8 | 2 | 35701208453770028866892641542648050079/8336236308262002795314869062703513600000000000 … 35701208483690225089065078066085550079/8336236308262002795314869062703513600000000000 | 0.025429033 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 16 | 1 | 15828118448975829178931/387653708933261560402411520000 … 3957029615026713642389/96913427233315390100602880000 | 0.24243889 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 16 | 2 | 23860470125394436578377187441085550079/8336236308262002795314869062703513600000000000 … 23860470155314632800549623964523050079/8336236308262002795314869062703513600000000000 | 0.016995186 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 32 | 1 | 12719443665894227616431/387653708933261560402411520000 … 794965229814078312941/24228356808328847525150720000 | 0.1948234 | True |
| 104 | quartic-40 | mobius_zeta | 24 | 32 | 2 | 19260239075701088781848017519210550079/8336236308262002795314869062703513600000000000 … 19260239105621285004020454042648050079/8336236308262002795314869062703513600000000000 | 0.013718562 | True |
| 105 | quartic-40 | mobius_zeta | 120 | unsigned | 1 | 4684515268304493699329/6057089202082211881287680000 … 299808977182618622147681/387653708933261560402411520000 | 4.5921666 | False |
| 105 | quartic-40 | mobius_zeta | 120 | unsigned | 2 | 482813167300704011445413178652023050079/8336236308262002795314869062703513600000000000 … 482813167330624207667585615175460550079/8336236308262002795314869062703513600000000000 | 0.34389513 | True |
| 105 | quartic-40 | mobius_zeta | 120 | reflection | 1 | 174318256941953395585181/387653708933261560402411520000 … 87159128476542210487903/193826854466630780201205760000 | 2.6700284 | False |
| 105 | quartic-40 | mobius_zeta | 120 | reflection | 2 | 280699606321823076649708730409835550079/8336236308262002795314869062703513600000000000 … 280699606351743272871881166933273050079/8336236308262002795314869062703513600000000000 | 0.19993495 | True |
| 105 | quartic-40 | mobius_zeta | 120 | same q | 1 | 40377321168283323769153/193826854466630780201205760000 … 80754642347697672928931/387653708933261560402411520000 | 1.2369168 | False |
| 105 | quartic-40 | mobius_zeta | 120 | same q | 2 | 131656634796504895152626342714523050079/8336236308262002795314869062703513600000000000 … 131656634826425091374798779237960550079/8336236308262002795314869062703513600000000000 | 0.093775562 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 2 | 1 | 6479288592405424579889/96913427233315390100602880000 … 25917154380752723710181/387653708933261560402411520000 | 0.3969724 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 2 | 2 | 40669477268183683634903764589523050079/8336236308262002795314869062703513600000000000 … 40669477298103879857076201112960550079/8336236308262002795314869062703513600000000000 | 0.0289678 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 4 | 1 | 8435652833134335487903/193826854466630780201205760000 … 16871305677399696366431/387653708933261560402411520000 | 0.25841736 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 4 | 2 | 26737735290280877956760307558273050079/8336236308262002795314869062703513600000000000 … 26737735320201074178932744081710550079/8336236308262002795314869062703513600000000000 | 0.019044586 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 8 | 1 | 3219152931544783954889/96913427233315390100602880000 … 12876611737310161210181/387653708933261560402411520000 | 0.19723074 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 8 | 2 | 19631623266067050628284614198898050079/8336236308262002795314869062703513600000000000 … 19631623295987246850457050722335550079/8336236308262002795314869062703513600000000000 | 0.013983089 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 16 | 1 | 9017112154660786210181/387653708933261560402411520000 … 4508556082895905800403/193826854466630780201205760000 | 0.13811488 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 16 | 2 | 13045201095082944051935908144210550079/8336236308262002795314869062703513600000000000 … 13045201125003140274108344667648050079/8336236308262002795314869062703513600000000000 | 0.009291754 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 32 | 1 | 6962621460381461991431/387653708933261560402411520000 … 870327683939060922757/48456713616657695050301440000 | 0.1066463 | True |
| 105 | quartic-40 | mobius_zeta | 120 | 32 | 2 | 10094881784087692627958251894210550079/8336236308262002795314869062703513600000000000 … 10094881814007888850130688417648050079/8336236308262002795314869062703513600000000000 | 0.0071903191 | True |
| 106 | quartic-40 | mobius_zeta | 720 | unsigned | 1 | 4684515268304493699329/6057089202082211881287680000 … 299808977182618622147681/387653708933261560402411520000 | 4.5921666 | False |
| 106 | quartic-40 | mobius_zeta | 720 | unsigned | 2 | 482813167300704011445413178652023050079/8336236308262002795314869062703513600000000000 … 482813167330624207667585615175460550079/8336236308262002795314869062703513600000000000 | 0.34389513 | True |
| 106 | quartic-40 | mobius_zeta | 720 | reflection | 1 | 10220849038421187687941/24228356808328847525150720000 … 163533584625870028397681/387653708933261560402411520000 | 2.5048398 | False |
| 106 | quartic-40 | mobius_zeta | 720 | reflection | 2 | 264236108237552952102445112245773050079/8336236308262002795314869062703513600000000000 … 264236108267473148324617548769210550079/8336236308262002795314869062703513600000000000 | 0.18820844 | True |
| 106 | quartic-40 | mobius_zeta | 720 | same q | 1 | 38676134208767190956653/193826854466630780201205760000 … 77352268428665407303931/387653708933261560402411520000 | 1.1848027 | False |
| 106 | quartic-40 | mobius_zeta | 720 | same q | 2 | 135150431112866214611321694277023050079/8336236308262002795314869062703513600000000000 … 135150431142786410833494130800460550079/8336236308262002795314869062703513600000000000 | 0.096264101 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 2 | 1 | 18995254320436387772681/387653708933261560402411520000 … 9497627165783706581653/193826854466630780201205760000 | 0.29094983 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 2 | 2 | 37074425623984273908288271425460550079/8336236308262002795314869062703513600000000000 … 37074425653904470130460707948898050079/8336236308262002795314869062703513600000000000 | 0.026407139 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 4 | 1 | 15726116220874481522681/387653708933261560402411520000 … 7863058116002753456653/193826854466630780201205760000 | 0.24087653 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 4 | 2 | 32666666565067471203504306581710550079/8336236308262002795314869062703513600000000000 … 32666666594987667425676743105148050079/8336236308262002795314869062703513600000000000 | 0.023267608 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 8 | 1 | 12309577974828157303931/387653708933261560402411520000 … 3077394496489795673639/96913427233315390100602880000 | 0.1885455 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 8 | 2 | 26360332618365889656412460878585550079/8336236308262002795314869062703513600000000000 … 26360332648286085878584897402023050079/8336236308262002795314869062703513600000000000 | 0.018775772 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 16 | 1 | 11293432009482309647681/387653708933261560402411520000 … 5646716010306667519153/193826854466630780201205760000 | 0.17298121 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 16 | 2 | 25159447597987226207654609316085550079/8336236308262002795314869062703513600000000000 … 25159447627907422429827045839523050079/8336236308262002795314869062703513600000000000 | 0.017920414 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 32 | 1 | 2806006584723834736139/96913427233315390100602880000 … 11224026350026364335181/387653708933261560402411520000 | 0.17191813 | True |
| 106 | quartic-40 | mobius_zeta | 720 | 32 | 2 | 25137561526298592307086332948898050079/8336236308262002795314869062703513600000000000 … 25137561556218788529258769472335550079/8336236308262002795314869062703513600000000000 | 0.017904825 | True |
| 107 | quartic-40 | mobius_zeta | 900 | unsigned | 1 | 4684515268304493699329/6057089202082211881287680000 … 299808977182618622147681/387653708933261560402411520000 | 4.5921666 | False |
| 107 | quartic-40 | mobius_zeta | 900 | unsigned | 2 | 482813167300704011445413178652023050079/8336236308262002795314869062703513600000000000 … 482813167330624207667585615175460550079/8336236308262002795314869062703513600000000000 | 0.34389513 | True |
| 107 | quartic-40 | mobius_zeta | 900 | reflection | 1 | 160044482667954098710181/387653708933261560402411520000 … 80022241339542562050403/193826854466630780201205760000 | 2.4513973 | False |
| 107 | quartic-40 | mobius_zeta | 900 | reflection | 2 | 259171727631784268271417265566085550079/8336236308262002795314869062703513600000000000 … 259171727661704464493589702089523050079/8336236308262002795314869062703513600000000000 | 0.18460121 | True |
| 107 | quartic-40 | mobius_zeta | 900 | same q | 1 | 38681771458479608925403/193826854466630780201205760000 … 77363542928090243241431/387653708933261560402411520000 | 1.1849754 | False |
| 107 | quartic-40 | mobius_zeta | 900 | same q | 2 | 136600325560972296470087905214523050079/8336236308262002795314869062703513600000000000 … 136600325590892492692260341737960550079/8336236308262002795314869062703513600000000000 | 0.097296823 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 2 | 1 | 4392498700236389423639/96913427233315390100602880000 … 17569994812076583085181/387653708933261560402411520000 | 0.26911917 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 2 | 2 | 34043529388924138070006137636398050079/8336236308262002795314869062703513600000000000 … 34043529418844334292178574159835550079/8336236308262002795314869062703513600000000000 | 0.024248312 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 4 | 1 | 6814616360832011269153/193826854466630780201205760000 … 13629232732795047928931/387653708933261560402411520000 | 0.20875861 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 4 | 2 | 27643031260681775316839477480148050079/8336236308262002795314869062703513600000000000 … 27643031290601971539011914003585550079/8336236308262002795314869062703513600000000000 | 0.019689405 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 8 | 1 | 1365464916895439829007/48456713616657695050301440000 … 10923719346294544022681/387653708933261560402411520000 | 0.16731833 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 8 | 2 | 23314654043898303273693198183273050079/8336236308262002795314869062703513600000000000 … 23314654073818499495865634706710550079/8336236308262002795314869062703513600000000000 | 0.016606416 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 16 | 1 | 5186962161971964394153/193826854466630780201205760000 … 10373924335074954178931/387653708933261560402411520000 | 0.15889714 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 16 | 2 | 22694661983698256794504838808273050079/8336236308262002795314869062703513600000000000 … 22694662013618453016677275331710550079/8336236308262002795314869062703513600000000000 | 0.016164811 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 32 | 1 | 4913266937706269081653/193826854466630780201205760000 … 9826533886543563553931/387653708933261560402411520000 | 0.15051277 | True |
| 107 | quartic-40 | mobius_zeta | 900 | 32 | 2 | 22076214729307255053960004823898050079/8336236308262002795314869062703513600000000000 … 22076214759227451276132441347335550079/8336236308262002795314869062703513600000000000 | 0.015724308 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | unsigned | 1 | 629849068870749724675/1757959562634105894507380736 … 10077585102593962342585/28127353002145694312118091776 | 3.6761082 | False |
| 108 | quartic-48 | invL_chi_neg4 | 12 | unsigned | 2 | 3348592851545337511389308552697103057/124836118440996727954598252528619349390393344 … 3348592851912583147816544131497072337/124836118440996727954598252528619349390393344 | 0.27522176 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | reflection | 1 | 188689646588933570045/878979781317052947253690368 … 6038068691507840989225/28127353002145694312118091776 | 2.2025707 | False |
| 108 | quartic-48 | invL_chi_neg4 | 12 | reflection | 2 | 1992627851540141952747958221683860177/124836118440996727954598252528619349390393344 … 1992627851907387589175193800483829457/124836118440996727954598252528619349390393344 | 0.16377463 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | same q | 1 | 4436074003441883901595/28127353002145694312118091776 … 1109018501025962662345/7031838250536423578029522944 | 1.618194 | False |
| 108 | quartic-48 | invL_chi_neg4 | 12 | same q | 2 | 1460172383083778088586634362275389137/124836118440996727954598252528619349390393344 … 1460172383451023725013869941075358417/124836118440996727954598252528619349390393344 | 0.12001197 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 2 | 1 | 1501988279140628758115/14063676501072847156059045888 … 3003976558943224264015/28127353002145694312118091776 | 1.0957926 | False |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 2 | 2 | 991693031206819716049079458943687377/124836118440996727954598252528619349390393344 … 991693031574065352476315037743656657/124836118440996727954598252528619349390393344 | 0.081507521 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 4 | 1 | 935612546911955565695/14063676501072847156059045888 … 1871225094485877879175/28127353002145694312118091776 | 0.68258674 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 4 | 2 | 616050872091618919218277508952171217/124836118440996727954598252528619349390393344 … 616050872458864555645513087752140497/124836118440996727954598252528619349390393344 | 0.050633389 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 8 | 1 | 1324333716350760747835/28127353002145694312118091776 … 331083429253181873905/7031838250536423578029522944 | 0.48309134 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 8 | 2 | 429249991819758116386913081380095697/124836118440996727954598252528619349390393344 … 429249992187003752814148660180064977/124836118440996727954598252528619349390393344 | 0.035280174 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 16 | 1 | 456190456543752436415/14063676501072847156059045888 … 912380913749471620615/28127353002145694312118091776 | 0.33281892 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 16 | 2 | 293642423883017100845848354386641617/124836118440996727954598252528619349390393344 … 293642424250262737273083933186610897/124836118440996727954598252528619349390393344 | 0.024134551 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 32 | 1 | 691853648681252610385/28127353002145694312118091776 … 345926824671609679085/14063676501072847156059045888 | 0.25237484 | True |
| 108 | quartic-48 | invL_chi_neg4 | 12 | 32 | 2 | 223830697091500824897604938182840017/124836118440996727954598252528619349390393344 … 223830697458746461324840516982809297/124836118440996727954598252528619349390393344 | 0.018396706 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | unsigned | 1 | 629849068870749724675/1757959562634105894507380736 … 10077585102593962342585/28127353002145694312118091776 | 3.6761082 | False |
| 109 | quartic-48 | invL_chi_neg4 | 24 | unsigned | 2 | 3348592851545337511389308552697103057/124836118440996727954598252528619349390393344 … 3348592851912583147816544131497072337/124836118440996727954598252528619349390393344 | 0.27522176 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | reflection | 1 | 1443028983050637838345/7031838250536423578029522944 … 5772115932864518101165/28127353002145694312118091776 | 2.1055563 | False |
| 109 | quartic-48 | invL_chi_neg4 | 24 | reflection | 2 | 1912343642417461808359212566174909137/124836118440996727954598252528619349390393344 … 1912343642784707444786448144974878417/124836118440996727954598252528619349390393344 | 0.15717605 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | same q | 1 | 1945688809665622984235/14063676501072847156059045888 … 3891377619993212716255/28127353002145694312118091776 | 1.4194993 | False |
| 109 | quartic-48 | invL_chi_neg4 | 24 | same q | 2 | 1291861418683542056930291268340740817/124836118440996727954598252528619349390393344 … 1291861419050787693357526847140710097/124836118440996727954598252528619349390393344 | 0.10617844 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 2 | 1 | 1091092775947209052325/14063676501072847156059045888 … 2182185552556384852435/28127353002145694312118091776 | 0.79601911 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 2 | 2 | 719858749580294207157071991695610577/124836118440996727954598252528619349390393344 … 719858749947539843584307570495579857/124836118440996727954598252528619349390393344 | 0.059165387 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 4 | 1 | 690309523459526510015/14063676501072847156059045888 … 1380619047581019767815/28127353002145694312118091776 | 0.50362314 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 4 | 2 | 449373644305996773738079830169369297/124836118440996727954598252528619349390393344 … 449373644673242410165315408969338577/124836118440996727954598252528619349390393344 | 0.036934143 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 8 | 1 | 925298897046281436805/28127353002145694312118091776 … 462649448854124092295/14063676501072847156059045888 | 0.33753115 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 8 | 2 | 299334901116554071846708200896665297/124836118440996727954598252528619349390393344 … 299334901483799708273943779696634577/124836118440996727954598252528619349390393344 | 0.024602417 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 16 | 1 | 699093008121669572635/28127353002145694312118091776 … 174773252195909080105/7031838250536423578029522944 | 0.25501562 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 16 | 2 | 227578136178147995324045375278857937/124836118440996727954598252528619349390393344 … 227578136545393631751280954078827217/124836118440996727954598252528619349390393344 | 0.018704709 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 32 | 1 | 246744598401658164815/14063676501072847156059045888 … 493489197465283077415/28127353002145694312118091776 | 0.18001532 | True |
| 109 | quartic-48 | invL_chi_neg4 | 24 | 32 | 2 | 153555838460067078475179254128245457/124836118440996727954598252528619349390393344 … 153555838827312714902414832928214737/124836118440996727954598252528619349390393344 | 0.012620796 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | unsigned | 1 | 629849068870749724675/1757959562634105894507380736 … 10077585102593962342585/28127353002145694312118091776 | 3.6761082 | False |
| 110 | quartic-48 | invL_chi_neg4 | 120 | unsigned | 2 | 3348592851545337511389308552697103057/124836118440996727954598252528619349390393344 … 3348592851912583147816544131497072337/124836118440996727954598252528619349390393344 | 0.27522176 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | reflection | 1 | 5900453948495645430325/28127353002145694312118091776 … 2950226974578806089055/14063676501072847156059045888 | 2.1523715 | False |
| 110 | quartic-48 | invL_chi_neg4 | 120 | reflection | 2 | 1956506027332641779221771468211353297/124836118440996727954598252528619349390393344 … 1956506027699887415649007047011322577/124836118440996727954598252528619349390393344 | 0.16080576 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | same q | 1 | 2800452438029911177555/28127353002145694312118091776 … 700113109672969481335/7031838250536423578029522944 | 1.0215509 | False |
| 110 | quartic-48 | invL_chi_neg4 | 120 | same q | 2 | 966838457577750213785749458709257937/124836118440996727954598252528619349390393344 … 966838457944995850212985037509227217/124836118440996727954598252528619349390393344 | 0.079464717 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 2 | 1 | 1079513102994037434205/28127353002145694312118091776 … 539756551828002090995/14063676501072847156059045888 | 0.39378551 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 2 | 2 | 360360722663619899290732645880196817/124836118440996727954598252528619349390393344 … 360360723030865535717968224680166097/124836118440996727954598252528619349390393344 | 0.029618146 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 4 | 1 | 346129088271672907565/14063676501072847156059045888 … 692258177205312562915/28127353002145694312118091776 | 0.2525224 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 4 | 2 | 231228755973161409804574193931350737/124836118440996727954598252528619349390393344 … 231228756340407046231809772731320017/124836118440996727954598252528619349390393344 | 0.019004755 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 8 | 1 | 257714628211873232225/14063676501072847156059045888 … 515429257085713212235/28127353002145694312118091776 | 0.18801863 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 8 | 2 | 169386952100702688895793439661388497/124836118440996727954598252528619349390393344 … 169386952467948325323029018461357777/124836118440996727954598252528619349390393344 | 0.01392196 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 16 | 1 | 183301804776733524035/14063676501072847156059045888 … 366603610215433795855/28127353002145694312118091776 | 0.13372991 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 16 | 2 | 117689530608105846892908664410464977/124836118440996727954598252528619349390393344 … 117689530975351483320144243210434257/124836118440996727954598252528619349390393344 | 0.0096729347 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 32 | 1 | 304877445120204072235/28127353002145694312118091776 … 76219361445542705005/7031838250536423578029522944 | 0.1112134 | True |
| 110 | quartic-48 | invL_chi_neg4 | 120 | 32 | 2 | 98521053458341120914695794739537617/124836118440996727954598252528619349390393344 … 98521053825586757341931373539506897/124836118440996727954598252528619349390393344 | 0.0080974723 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | unsigned | 1 | 629849068870749724675/1757959562634105894507380736 … 10077585102593962342585/28127353002145694312118091776 | 3.6761082 | False |
| 111 | quartic-48 | invL_chi_neg4 | 720 | unsigned | 2 | 3348592851545337511389308552697103057/124836118440996727954598252528619349390393344 … 3348592851912583147816544131497072337/124836118440996727954598252528619349390393344 | 0.27522176 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | reflection | 1 | 5469936007440387935725/28127353002145694312118091776 … 2734968004051177341755/14063676501072847156059045888 | 1.9953269 | False |
| 111 | quartic-48 | invL_chi_neg4 | 720 | reflection | 2 | 1817535211119816636055533084178339537/124836118440996727954598252528619349390393344 … 1817535211487062272482768662978308817/124836118440996727954598252528619349390393344 | 0.14938372 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | same q | 1 | 1455530418449952155045/14063676501072847156059045888 … 2911060837561871057875/28127353002145694312118091776 | 1.0618987 | False |
| 111 | quartic-48 | invL_chi_neg4 | 720 | same q | 2 | 1058427410148941982369965218910048977/124836118440996727954598252528619349390393344 … 1058427410516187618797200797710018257/124836118440996727954598252528619349390393344 | 0.086992438 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 2 | 1 | 324880063413509808575/14063676501072847156059045888 … 649760127488986364935/28127353002145694312118091776 | 0.23701993 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 2 | 2 | 245213562519489171227272064700697297/124836118440996727954598252528619349390393344 … 245213562886734807654507643500666577/124836118440996727954598252528619349390393344 | 0.02015417 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 4 | 1 | 121868122275899773375/7031838250536423578029522944 … 487472489765565841285/28127353002145694312118091776 | 0.17782054 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 4 | 2 | 193246003734076517002208416825768657/124836118440996727954598252528619349390393344 … 193246004101322153429443995625737937/124836118440996727954598252528619349390393344 | 0.015882942 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 8 | 1 | 194263499271879263555/14063676501072847156059045888 … 388526999205725274895/28127353002145694312118091776 | 0.14172714 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 8 | 2 | 153034473426885417415356461935467217/124836118440996727954598252528619349390393344 … 153034473794131053842592040735436497/124836118440996727954598252528619349390393344 | 0.012577945 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 16 | 1 | 338178093562608131455/28127353002145694312118091776 … 42272261778071859905/3515919125268211789014761472 | 0.12336083 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 16 | 2 | 134381236989892554033002549151723217/124836118440996727954598252528619349390393344 … 134381237357138190460238127951692497/124836118440996727954598252528619349390393344 | 0.011044831 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 32 | 1 | 130369125612764717315/14063676501072847156059045888 … 260738251887496182415/28127353002145694312118091776 | 0.095112274 | True |
| 111 | quartic-48 | invL_chi_neg4 | 720 | 32 | 2 | 107500881397416359819893710249425617/124836118440996727954598252528619349390393344 … 107500881764661996247129289049394897/124836118440996727954598252528619349390393344 | 0.0088355268 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | unsigned | 1 | 629849068870749724675/1757959562634105894507380736 … 10077585102593962342585/28127353002145694312118091776 | 3.6761082 | False |
| 112 | quartic-48 | invL_chi_neg4 | 900 | unsigned | 2 | 3348592851545337511389308552697103057/124836118440996727954598252528619349390393344 … 3348592851912583147816544131497072337/124836118440996727954598252528619349390393344 | 0.27522176 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | reflection | 1 | 5314009990895913984145/28127353002145694312118091776 … 2657004995778940365965/14063676501072847156059045888 | 1.9384481 | False |
| 112 | quartic-48 | invL_chi_neg4 | 900 | reflection | 2 | 1758859743579588379367107333540218577/124836118440996727954598252528619349390393344 … 1758859743946834015794342912340187857/124836118440996727954598252528619349390393344 | 0.14456116 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | same q | 1 | 2929713545510600578135/28127353002145694312118091776 … 91553548317892728935/878979781317052947253690368 | 1.0687029 | False |
| 112 | quartic-48 | invL_chi_neg4 | 900 | same q | 2 | 1055486959325199428461739796960194257/124836118440996727954598252528619349390393344 … 1055486959692445064888975375760163537/124836118440996727954598252528619349390393344 | 0.086750761 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 2 | 1 | 322403651727683583365/14063676501072847156059045888 … 644807304117333914515/28127353002145694312118091776 | 0.23521324 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 2 | 2 | 246276132951512103800576331072578257/124836118440996727954598252528619349390393344 … 246276133318757740227811909872547537/124836118440996727954598252528619349390393344 | 0.020241503 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 4 | 1 | 455673976863429046975/28127353002145694312118091776 … 56959247190674474345/3515919125268211789014761472 | 0.16622106 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 4 | 2 | 181868116733687397224258502074920657/124836118440996727954598252528619349390393344 … 181868117100933033651494080874889937/124836118440996727954598252528619349390393344 | 0.01494779 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 8 | 1 | 395414359413525176515/28127353002145694312118091776 … 98853590018872981075/7031838250536423578029522944 | 0.14423952 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 8 | 2 | 163177610154976836072244814722201297/124836118440996727954598252528619349390393344 … 163177610522222472499480393522170577/124836118440996727954598252528619349390393344 | 0.013411612 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 16 | 1 | 364609533270863165425/28127353002145694312118091776 … 182304766966414956605/14063676501072847156059045888 | 0.13300251 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 16 | 2 | 156348092856524376263200880093071057/124836118440996727954598252528619349390393344 … 156348093223770012690436458893040337/124836118440996727954598252528619349390393344 | 0.012850292 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 32 | 1 | 259541726896353653395/28127353002145694312118091776 … 64885431889580100295/7031838250536423578029522944 | 0.094675805 | True |
| 112 | quartic-48 | invL_chi_neg4 | 900 | 32 | 2 | 117777641669815048239624089390079697/124836118440996727954598252528619349390393344 … 117777642037060684666859668190048977/124836118440996727954598252528619349390393344 | 0.0096801766 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 113 | quartic-48 | invL_chi_pos12 | 12 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | reflection | 1 | 4182148593379657003075/28127353002145694312118091776 … 2091074296938066806975/14063676501072847156059045888 | 1.525567 | False |
| 113 | quartic-48 | invL_chi_pos12 | 12 | reflection | 2 | 1390058778702975872419463585259074257/124836118440996727954598252528619349390393344 … 1390058778978410959668354986472386257/124836118440996727954598252528619349390393344 | 0.11424931 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | same q | 1 | 1733420121517493979605/14063676501072847156059045888 … 3466840243531464570085/28127353002145694312118091776 | 1.2646363 | False |
| 113 | quartic-48 | invL_chi_pos12 | 12 | same q | 2 | 1149957229731543347041541302153307857/124836118440996727954598252528619349390393344 … 1149957230006978434290432703366619857/124836118440996727954598252528619349390393344 | 0.094515299 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 2 | 1 | 159317904779852753935/1757959562634105894507380736 … 2549086476974120673835/28127353002145694312118091776 | 0.92985747 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 2 | 2 | 844718619572737790707249539756789457/124836118440996727954598252528619349390393344 … 844718619848172877956140940970101457/124836118440996727954598252528619349390393344 | 0.069427654 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 4 | 1 | 1697227152126176179915/28127353002145694312118091776 … 848613576311326395395/14063676501072847156059045888 | 0.61911566 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 4 | 2 | 558850265055188677535934891322792657/124836118440996727954598252528619349390393344 … 558850265330623764784826292536104657/124836118440996727954598252528619349390393344 | 0.045932056 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 8 | 1 | 147168168103376971985/3515919125268211789014761472 … 1177345345323492386755/28127353002145694312118091776 | 0.42947282 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 8 | 2 | 385590197593716356441301783170744017/124836118440996727954598252528619349390393344 … 385590197869151443690193184384056017/124836118440996727954598252528619349390393344 | 0.031691764 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 16 | 1 | 26138829817806466145/878979781317052947253690368 … 836442554666283527515/28127353002145694312118091776 | 0.30511808 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 16 | 2 | 274235177072097390747426379582381777/124836118440996727954598252528619349390393344 … 274235177347532477996317780795693777/124836118440996727954598252528619349390393344 | 0.022539464 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 32 | 1 | 37035150521946200785/1757959562634105894507380736 … 592562408847615823435/28127353002145694312118091776 | 0.21615531 | True |
| 113 | quartic-48 | invL_chi_pos12 | 12 | 32 | 2 | 189961117651813647012521713534781137/124836118440996727954598252528619349390393344 … 189961117927248734261413114748093137/124836118440996727954598252528619349390393344 | 0.015612956 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 114 | quartic-48 | invL_chi_pos12 | 24 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | reflection | 1 | 4165692428818323000745/28127353002145694312118091776 … 1041423107328699902905/7031838250536423578029522944 | 1.5195641 | False |
| 114 | quartic-48 | invL_chi_pos12 | 24 | reflection | 2 | 1378961813131549843174713177855584977/124836118440996727954598252528619349390393344 … 1378961813406984930423604579068896977/124836118440996727954598252528619349390393344 | 0.11333725 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | same q | 1 | 764223159747697401955/7031838250536423578029522944 … 3056892639487266218695/28127353002145694312118091776 | 1.1150953 | False |
| 114 | quartic-48 | invL_chi_pos12 | 24 | same q | 2 | 1012229842338117752181194050086860497/124836118440996727954598252528619349390393344 … 1012229842613552839430085451300172497/124836118440996727954598252528619349390393344 | 0.083195447 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 2 | 1 | 1915274325843046417165/28127353002145694312118091776 … 239409290792440378505/3515919125268211789014761472 | 0.69865505 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 2 | 2 | 631197194775502033202127279388103377/124836118440996727954598252528619349390393344 … 631197195050937120451018680601415377/124836118440996727954598252528619349390393344 | 0.05187827 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 4 | 1 | 607194926965813018805/14063676501072847156059045888 … 1214389854428102648485/28127353002145694312118091776 | 0.44298594 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 4 | 2 | 397653091745274930352951594615920337/124836118440996727954598252528619349390393344 … 397653092020710017601842995829232337/124836118440996727954598252528619349390393344 | 0.032683216 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 8 | 1 | 420482316860099296775/14063676501072847156059045888 … 840964634216675204425/28127353002145694312118091776 | 0.30676764 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 8 | 2 | 275743914125188469132215554775520977/124836118440996727954598252528619349390393344 … 275743914400623556381106955988832977/124836118440996727954598252528619349390393344 | 0.022663468 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 16 | 1 | 593666946346388545015/28127353002145694312118091776 … 296833473421432577945/14063676501072847156059045888 | 0.21655823 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 16 | 2 | 190412456210011264065392494001259217/124836118440996727954598252528619349390393344 … 190412456485446351314283895214571217/124836118440996727954598252528619349390393344 | 0.015650052 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 32 | 1 | 402379163645369472205/28127353002145694312118091776 … 50297395517730760385/3515919125268211789014761472 | 0.14678014 | True |
| 114 | quartic-48 | invL_chi_pos12 | 24 | 32 | 2 | 120317473559328599280922523619250897/124836118440996727954598252528619349390393344 … 120317473834763686529813924832562897/124836118440996727954598252528619349390393344 | 0.009888926 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 115 | quartic-48 | invL_chi_pos12 | 120 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | reflection | 1 | 4067510111900772982585/28127353002145694312118091776 … 1016877528099312398365/7031838250536423578029522944 | 1.4837491 | False |
| 115 | quartic-48 | invL_chi_pos12 | 120 | reflection | 2 | 1343087182869530594146360492555616977/124836118440996727954598252528619349390393344 … 1343087183144965681395251893768928977/124836118440996727954598252528619349390393344 | 0.1103887 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | same q | 1 | 2196692969594785935595/28127353002145694312118091776 … 1098346485045631273235/14063676501072847156059045888 | 0.80131113 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | same q | 2 | 753619292864889966807018395751807697/124836118440996727954598252528619349390393344 … 753619293140325054055909796965119697/124836118440996727954598252528619349390393344 | 0.061940175 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 2 | 1 | 924643080865772984905/28127353002145694312118091776 … 231160770340562398945/7031838250536423578029522944 | 0.33729192 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 2 | 2 | 302759250394486751045412402528885457/124836118440996727954598252528619349390393344 … 302759250669921838294303803742197457/124836118440996727954598252528619349390393344 | 0.024883865 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 4 | 1 | 302825853650017664855/14063676501072847156059045888 … 605651707796511940585/28127353002145694312118091776 | 0.22093004 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 4 | 2 | 203253781023875340619726970488237777/124836118440996727954598252528619349390393344 … 203253781299310427868618371701549777/124836118440996727954598252528619349390393344 | 0.016705484 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 8 | 1 | 101480414108682253855/7031838250536423578029522944 … 405921656931205626295/28127353002145694312118091776 | 0.14807237 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 8 | 2 | 133398061221655850087732606982614737/124836118440996727954598252528619349390393344 … 133398061497090937336624008195926737/124836118440996727954598252528619349390393344 | 0.010964023 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 16 | 1 | 143347682895681611375/14063676501072847156059045888 … 286695366287839833625/28127353002145694312118091776 | 0.10458093 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 16 | 2 | 90972356491585016109922525951344337/124836118440996727954598252528619349390393344 … 90972356767020103358813927164656337/124836118440996727954598252528619349390393344 | 0.0074770428 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 32 | 1 | 232372661043900441715/28127353002145694312118091776 … 116186330770188526295/14063676501072847156059045888 | 0.084765055 | True |
| 115 | quartic-48 | invL_chi_pos12 | 120 | 32 | 2 | 72450599227349676874686193341598417/124836118440996727954598252528619349390393344 … 72450599502784764123577594554910417/124836118440996727954598252528619349390393344 | 0.0059547346 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 116 | quartic-48 | invL_chi_pos12 | 720 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | reflection | 1 | 1034595973483671635365/7031838250536423578029522944 … 4138383894431163152335/28127353002145694312118091776 | 1.5096024 | False |
| 116 | quartic-48 | invL_chi_pos12 | 720 | reflection | 2 | 1376380874820251763164627970176757457/124836118440996727954598252528619349390393344 … 1376380875095686850413519371390069457/124836118440996727954598252528619349390393344 | 0.11312512 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | same q | 1 | 38313852173423034145/439489890658526473626845184 … 2452086539595550796155/28127353002145694312118091776 | 0.89447377 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | same q | 2 | 898716581658335877714466135651870417/124836118440996727954598252528619349390393344 … 898716581933770964963357536865182417/124836118440996727954598252528619349390393344 | 0.073865761 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 2 | 1 | 268998063805147062365/14063676501072847156059045888 … 537996128106770735605/28127353002145694312118091776 | 0.19625059 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 2 | 2 | 199292472422319621370571176853247697/124836118440996727954598252528619349390393344 … 199292472697754708619462578066559697/124836118440996727954598252528619349390393344 | 0.016379903 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 4 | 1 | 45635901149345361995/3515919125268211789014761472 … 365087209691239506835/28127353002145694312118091776 | 0.13317676 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 4 | 2 | 139680423314804077602343656273663697/124836118440996727954598252528619349390393344 … 139680423590239164851235057486975697/124836118440996727954598252528619349390393344 | 0.011480372 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 8 | 1 | 75696005874313959295/7031838250536423578029522944 … 302784023993732448055/28127353002145694312118091776 | 0.11044976 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 8 | 2 | 120119052901019171116396877097809617/124836118440996727954598252528619349390393344 … 120119053176454258365288278311121617/124836118440996727954598252528619349390393344 | 0.0098726178 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 16 | 1 | 123183013097920299965/14063676501072847156059045888 … 246366026692317210805/28127353002145694312118091776 | 0.089869564 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 16 | 2 | 101492236817643774453306191720580817/124836118440996727954598252528619349390393344 … 101492237093078861702197592933892817/124836118440996727954598252528619349390393344 | 0.0083416747 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 32 | 1 | 191466176870662992655/28127353002145694312118091776 … 95733088683569801765/14063676501072847156059045888 | 0.06984316 | True |
| 116 | quartic-48 | invL_chi_pos12 | 720 | 32 | 2 | 82202100177475311001878952876088017/124836118440996727954598252528619349390393344 … 82202100452910398250770354089400017/124836118440996727954598252528619349390393344 | 0.0067562131 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 117 | quartic-48 | invL_chi_pos12 | 900 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | reflection | 1 | 1010989157766969666145/7031838250536423578029522944 … 4043956631564355275455/28127353002145694312118091776 | 1.4751572 | False |
| 117 | quartic-48 | invL_chi_pos12 | 900 | reflection | 2 | 1352494818786517232406935420808724177/124836118440996727954598252528619349390393344 … 1352494819061952319655826822022036177/124836118440996727954598252528619349390393344 | 0.11116192 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | same q | 1 | 2520097010770361134525/28127353002145694312118091776 … 315012126408354718175/3515919125268211789014761472 | 0.91928268 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | same q | 2 | 927326419591374832479512358587591377/124836118440996727954598252528619349390393344 … 927326419866809919728403759800903377/124836118440996727954598252528619349390393344 | 0.076217212 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 2 | 1 | 32769307227808232515/1757959562634105894507380736 … 524308916141408331115/28127353002145694312118091776 | 0.19125776 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 2 | 2 | 200947543684666516295095926381752017/124836118440996727954598252528619349390393344 … 200947543960101603543987327595064017/124836118440996727954598252528619349390393344 | 0.016515934 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 4 | 1 | 376096183805673752155/28127353002145694312118091776 … 188048092151075181515/14063676501072847156059045888 | 0.13719262 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 4 | 2 | 147563148119876983067520108595378897/124836118440996727954598252528619349390393344 … 147563148395312070316411509808690897/124836118440996727954598252528619349390393344 | 0.012128255 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 8 | 1 | 311092128204997316695/28127353002145694312118091776 … 155546064350736963785/14063676501072847156059045888 | 0.1134804 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 8 | 2 | 124576583000238416561857699899304657/124836118440996727954598252528619349390393344 … 124576583275673503810749101112616657/124836118440996727954598252528619349390393344 | 0.010238983 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 16 | 1 | 128492753583959431415/14063676501072847156059045888 … 256985507664395473705/28127353002145694312118091776 | 0.093743346 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 16 | 2 | 106308770733949619254311657791825617/124836118440996727954598252528619349390393344 … 106308771009384706503203059005137617/124836118440996727954598252528619349390393344 | 0.0087375469 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 32 | 1 | 109836043584144810695/14063676501072847156059045888 … 219672087664766232265/28127353002145694312118091776 | 0.080132131 | True |
| 117 | quartic-48 | invL_chi_pos12 | 900 | 32 | 2 | 93858282206049346349409190805216977/124836118440996727954598252528619349390393344 … 93858282481484433598300592018528977/124836118440996727954598252528619349390393344 | 0.0077142379 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 118 | quartic-48 | invL_chi_pos12 | 30 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | reflection | 1 | 2086813944790613280935/14063676501072847156059045888 … 4173627890077703172745/28127353002145694312118091776 | 1.5224588 | False |
| 118 | quartic-48 | invL_chi_pos12 | 30 | reflection | 2 | 1379160017058134930890038851873535697/124836118440996727954598252528619349390393344 … 1379160017333570018138930253086847697/124836118440996727954598252528619349390393344 | 0.11335354 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | same q | 1 | 2813819856847607465305/28127353002145694312118091776 … 703454964336021019045/7031838250536423578029522944 | 1.0264271 | False |
| 118 | quartic-48 | invL_chi_pos12 | 30 | same q | 2 | 933949032950524614558491426532121297/124836118440996727954598252528619349390393344 … 933949033225959701807382827745433297/124836118440996727954598252528619349390393344 | 0.076761526 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 2 | 1 | 848244489736746693815/14063676501072847156059045888 … 1696488979969969998505/28127353002145694312118091776 | 0.61884639 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 2 | 2 | 554445645751632605731016474329446097/124836118440996727954598252528619349390393344 … 554445646027067692979907875542758097/124836118440996727954598252528619349390393344 | 0.045570039 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 4 | 1 | 525968394619138852535/14063676501072847156059045888 … 1051936789734754315945/28127353002145694312118091776 | 0.38372621 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 4 | 2 | 340359138997979938231857706210692817/124836118440996727954598252528619349390393344 … 340359139273415025480749107424004817/124836118440996727954598252528619349390393344 | 0.027974211 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 8 | 1 | 195141773016820769125/7031838250536423578029522944 … 780567092563759687375/28127353002145694312118091776 | 0.28473579 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 8 | 2 | 255579335051087085178567051534888657/124836118440996727954598252528619349390393344 … 255579335326522172427458452748200657/124836118440996727954598252528619349390393344 | 0.021006135 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 16 | 1 | 35381199472254759655/1757959562634105894507380736 … 566099192052552765355/28127353002145694312118091776 | 0.20650204 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 16 | 2 | 187268077572162740608313696944813777/124836118440996727954598252528619349390393344 … 187268077847597827857205098158125777/124836118440996727954598252528619349390393344 | 0.015391614 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 32 | 1 | 99232993014709915795/7031838250536423578029522944 … 396931972555316274055/28127353002145694312118091776 | 0.14479311 | True |
| 118 | quartic-48 | invL_chi_pos12 | 30 | 32 | 2 | 129145385136638454574423454770001617/124836118440996727954598252528619349390393344 … 129145385412073541823314855983313617/124836118440996727954598252528619349390393344 | 0.010614494 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 119 | quartic-48 | invL_chi_pos12 | 210 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | reflection | 1 | 2036549688589309859945/14063676501072847156059045888 … 4073099377675096330765/28127353002145694312118091776 | 1.4857879 | False |
| 119 | quartic-48 | invL_chi_pos12 | 210 | reflection | 2 | 1348348138184056397418469027532031697/124836118440996727954598252528619349390393344 … 1348348138459491484667360428745343697/124836118440996727954598252528619349390393344 | 0.1108211 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | same q | 1 | 2150074805839573192405/28127353002145694312118091776 … 134379675396003112705/1757959562634105894507380736 | 0.78430573 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | same q | 2 | 754055707824266925028425950881714897/124836118440996727954598252528619349390393344 … 754055708099702012277317352095026897/124836118440996727954598252528619349390393344 | 0.061976045 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 2 | 1 | 739185503187046722415/28127353002145694312118091776 … 369592751841761666645/14063676501072847156059045888 | 0.26964058 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 2 | 2 | 249628306156174059123086065669718737/124836118440996727954598252528619349390393344 … 249628306431609146371977466883030737/124836118440996727954598252528619349390393344 | 0.020517019 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 4 | 1 | 224038268342899973585/14063676501072847156059045888 … 448076537182276558045/28127353002145694312118091776 | 0.16344966 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 4 | 2 | 149260367400193524021002167029083857/124836118440996727954598252528619349390393344 … 149260367675628611269893568242395857/124836118440996727954598252528619349390393344 | 0.01226775 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 8 | 1 | 329038898126058108835/28127353002145694312118091776 … 164519449311267359855/14063676501072847156059045888 | 0.12002703 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 8 | 2 | 109274109851315265006799834590376657/124836118440996727954598252528619349390393344 … 109274110126750352255691235803688657/124836118440996727954598252528619349390393344 | 0.008981269 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 16 | 1 | 65449961125356536995/7031838250536423578029522944 … 261799844997902758855/28127353002145694312118091776 | 0.095499523 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 16 | 2 | 89450093250995457639097639974123217/124836118440996727954598252528619349390393344 … 89450093526430544887989041187435217/124836118440996727954598252528619349390393344 | 0.0073519276 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 32 | 1 | 93349752580587932765/14063676501072847156059045888 … 186699505657652476405/28127353002145694312118091776 | 0.068104371 | True |
| 119 | quartic-48 | invL_chi_pos12 | 210 | 32 | 2 | 62630239969035945507347168229467857/124836118440996727954598252528619349390393344 … 62630240244471032756238569442779857/124836118440996727954598252528619349390393344 | 0.0051475965 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | unsigned | 1 | 3782653716305768018435/14063676501072847156059045888 … 7565307433108012647745/28127353002145694312118091776 | 2.7596779 | False |
| 120 | quartic-48 | invL_chi_pos12 | 450 | unsigned | 2 | 2511382978148652813898736054082119377/124836118440996727954598252528619349390393344 … 2511382978424087901147627455295431377/124836118440996727954598252528619349390393344 | 0.20641125 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | reflection | 1 | 1008514663701674102365/7031838250536423578029522944 … 4034058655303173020335/28127353002145694312118091776 | 1.4715466 | False |
| 120 | quartic-48 | invL_chi_pos12 | 450 | reflection | 2 | 1342193180989752251463396663970477777/124836118440996727954598252528619349390393344 … 1342193181265187338712288065183789777/124836118440996727954598252528619349390393344 | 0.11031522 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | same q | 1 | 2294594950290813873115/28127353002145694312118091776 … 1147297475393645241995/14063676501072847156059045888 | 0.83702388 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | same q | 2 | 829859974637738505029971969283168977/124836118440996727954598252528619349390393344 … 829859974913173592278863370496480977/124836118440996727954598252528619349390393344 | 0.068206418 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 2 | 1 | 63426912064649071085/3515919125268211789014761472 … 507415297013669179555/28127353002145694312118091776 | 0.18509529 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 2 | 2 | 170786944549794948046739730892809937/124836118440996727954598252528619349390393344 … 170786944825230035295631132106121937/124836118440996727954598252528619349390393344 | 0.014037026 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 4 | 1 | 82643340154495959895/7031838250536423578029522944 … 330573361114460450455/28127353002145694312118091776 | 0.12058677 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 4 | 2 | 109542946466877354994274889606246097/124836118440996727954598252528619349390393344 … 109542946742312442243166290819558097/124836118440996727954598252528619349390393344 | 0.0090033647 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 8 | 1 | 135947605574760061355/14063676501072847156059045888 … 271895211645996733585/28127353002145694312118091776 | 0.099182117 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 8 | 2 | 92466459651018712875069190534512337/124836118440996727954598252528619349390393344 … 92466459926453800123960591747824337/124836118440996727954598252528619349390393344 | 0.0075998436 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 16 | 1 | 223413051582201168835/28127353002145694312118091776 … 111706526039338889855/14063676501072847156059045888 | 0.081496763 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 16 | 2 | 76205311916749275968160265168184017/124836118440996727954598252528619349390393344 … 76205312192184363217051666381496017/124836118440996727954598252528619349390393344 | 0.0062633354 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 32 | 1 | 85281554558569246955/14063676501072847156059045888 … 170563109613615104785/28127353002145694312118091776 | 0.062218125 | True |
| 120 | quartic-48 | invL_chi_pos12 | 450 | 32 | 2 | 58683413358264478595228441044264657/124836118440996727954598252528619349390393344 … 58683413633699565844119842257576657/124836118440996727954598252528619349390393344 | 0.0048232058 | True |
| 121 | quartic-48 | mobius_zeta | 12 | unsigned | 1 | 15097698464019371961145/28127353002145694312118091776 … 3774424616253072512185/7031838250536423578029522944 | 5.5073486 | False |
| 121 | quartic-48 | mobius_zeta | 12 | unsigned | 2 | 5021119285690369280429030819001348817/124836118440996727954598252528619349390393344 … 5021119286241219963214946700192378577/124836118440996727954598252528619349390393344 | 0.41268717 | True |
| 121 | quartic-48 | mobius_zeta | 12 | reflection | 1 | 9439221641721751629925/28127353002145694312118091776 … 589951352669666857345/1757959562634105894507380736 | 3.4432456 | False |
| 121 | quartic-48 | mobius_zeta | 12 | reflection | 2 | 3144228913685948447573390666877199057/124836118440996727954598252528619349390393344 … 3144228914236799130359306548068228817/124836118440996727954598252528619349390393344 | 0.25842503 | True |
| 121 | quartic-48 | mobius_zeta | 12 | same q | 1 | 1718981920876629364375/7031838250536423578029522944 … 6875927684499435545095/28127353002145694312118091776 | 2.5082055 | False |
| 121 | quartic-48 | mobius_zeta | 12 | same q | 2 | 2288806147108536615153799806049054417/124836118440996727954598252528619349390393344 … 2288806147659387297939715687240084177/124836118440996727954598252528619349390393344 | 0.1881176 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 2 | 1 | 939159805251087347305/7031838250536423578029522944 … 3756639221997267476815/28127353002145694312118091776 | 1.3703494 | False |
| 121 | quartic-48 | mobius_zeta | 12 | 2 | 2 | 1245867759691256256372323590168821457/124836118440996727954598252528619349390393344 … 1245867760242106939158239471359851217/124836118440996727954598252528619349390393344 | 0.10239821 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 4 | 1 | 2362872897085559592265/28127353002145694312118091776 … 590718224519619419965/7031838250536423578029522944 | 0.86193036 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 4 | 2 | 789429194430362434992428911185279697/124836118440996727954598252528619349390393344 … 789429194981213117778344792376309457/124836118440996727954598252528619349390393344 | 0.064883401 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 8 | 1 | 400572952260656532385/7031838250536423578029522944 … 1602291810035544217135/28127353002145694312118091776 | 0.58448508 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 8 | 2 | 529469294839959722373403820770508497/124836118440996727954598252528619349390393344 … 529469295390810405159319701961538257/124836118440996727954598252528619349390393344 | 0.043517226 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 16 | 1 | 1124593517852633512915/28127353002145694312118091776 … 562296759422775800255/14063676501072847156059045888 | 0.41022998 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 16 | 2 | 365381031295909614109081533992350417/124836118440996727954598252528619349390393344 … 365381031846760296894997415183380177/124836118440996727954598252528619349390393344 | 0.030030767 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 32 | 1 | 384257982846548538665/14063676501072847156059045888 … 768515966686015164925/28127353002145694312118091776 | 0.28033977 | True |
| 121 | quartic-48 | mobius_zeta | 12 | 32 | 2 | 240122415285134298594657426905128657/124836118440996727954598252528619349390393344 … 240122415835984981380573308096158417/124836118440996727954598252528619349390393344 | 0.019735727 | True |
| 122 | quartic-48 | mobius_zeta | 24 | unsigned | 1 | 15097698464019371961145/28127353002145694312118091776 … 3774424616253072512185/7031838250536423578029522944 | 5.5073486 | False |
| 122 | quartic-48 | mobius_zeta | 24 | unsigned | 2 | 5021119285690369280429030819001348817/124836118440996727954598252528619349390393344 … 5021119286241219963214946700192378577/124836118440996727954598252528619349390393344 | 0.41268717 | True |
| 122 | quartic-48 | mobius_zeta | 24 | reflection | 1 | 8809318332192626277505/28127353002145694312118091776 … 2202329583296386091275/7031838250536423578029522944 | 3.213469 | False |
| 122 | quartic-48 | mobius_zeta | 24 | reflection | 2 | 2926165363457169571560458352925803217/124836118440996727954598252528619349390393344 … 2926165364008020254346374234116832977/124836118440996727954598252528619349390393344 | 0.24050233 | True |
| 122 | quartic-48 | mobius_zeta | 24 | same q | 1 | 5641533031809528075985/28127353002145694312118091776 … 1410383258200611540895/7031838250536423578029522944 | 2.0579222 | False |
| 122 | quartic-48 | mobius_zeta | 24 | same q | 2 | 1868635759919608276472084662762316497/124836118440996727954598252528619349390393344 … 1868635760470458959258000543953346257/124836118440996727954598252528619349390393344 | 0.15358368 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 2 | 1 | 2680269200641817987335/28127353002145694312118091776 … 1340134600817368037465/14063676501072847156059045888 | 0.97771039 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 2 | 2 | 890872603086102101119556252195476177/124836118440996727954598252528619349390393344 … 890872603636952783905472133386505937/124836118440996727954598252528619349390393344 | 0.073221063 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 4 | 1 | 824143798603746824525/14063676501072847156059045888 … 1648287598200411736645/28127353002145694312118091776 | 0.60126345 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 4 | 2 | 544792965541533197273552335595468497/124836118440996727954598252528619349390393344 … 544792966092383880059468216786498257/124836118440996727954598252528619349390393344 | 0.044776683 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 8 | 1 | 1130289777244026151585/28127353002145694312118091776 … 282572444559236059795/7031838250536423578029522944 | 0.41230786 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 8 | 2 | 367398049473926550669807013044198097/124836118440996727954598252528619349390393344 … 367398050024777233455722894235227857/124836118440996727954598252528619349390393344 | 0.030196546 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 16 | 1 | 769952324338227106405/28127353002145694312118091776 … 48122020333196574625/1757959562634105894507380736 | 0.28086372 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 16 | 2 | 240927770474324230518038758677682897/124836118440996727954598252528619349390393344 … 240927771025174913303954639868712657/124836118440996727954598252528619349390393344 | 0.019801919 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 32 | 1 | 603990191218441826365/28127353002145694312118091776 … 75498774026419989245/3515919125268211789014761472 | 0.22032395 | True |
| 122 | quartic-48 | mobius_zeta | 24 | 32 | 2 | 193380250798284603481077178699893457/124836118440996727954598252528619349390393344 … 193380251349135286266993059890923217/124836118440996727954598252528619349390393344 | 0.015893976 | True |
| 123 | quartic-48 | mobius_zeta | 120 | unsigned | 1 | 15097698464019371961145/28127353002145694312118091776 … 3774424616253072512185/7031838250536423578029522944 | 5.5073486 | False |
| 123 | quartic-48 | mobius_zeta | 120 | unsigned | 2 | 5021119285690369280429030819001348817/124836118440996727954598252528619349390393344 … 5021119286241219963214946700192378577/124836118440996727954598252528619349390393344 | 0.41268717 | True |
| 123 | quartic-48 | mobius_zeta | 120 | reflection | 1 | 2178038125981776476425/7031838250536423578029522944 … 8712152504920023993295/28127353002145694312118091776 | 3.1780248 | False |
| 123 | quartic-48 | mobius_zeta | 120 | reflection | 2 | 2893542791867452124148416274634116817/124836118440996727954598252528619349390393344 … 2893542792418302806934332155825146577/124836118440996727954598252528619349390393344 | 0.23782107 | True |
| 123 | quartic-48 | mobius_zeta | 120 | same q | 1 | 1984079594042863395155/14063676501072847156059045888 … 3968159189078644877905/28127353002145694312118091776 | 1.4475078 | False |
| 123 | quartic-48 | mobius_zeta | 120 | same q | 2 | 1331852289795590203716235636410418897/124836118440996727954598252528619349390393344 … 1331852290346440886502151517601448657/124836118440996727954598252528619349390393344 | 0.1094653 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 2 | 1 | 648669079484898925355/14063676501072847156059045888 … 1297338159962715938305/28127353002145694312118091776 | 0.47324388 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 2 | 2 | 433136984142182912923802458574233297/124836118440996727954598252528619349390393344 … 433136984693033595709718339765263057/124836118440996727954598252528619349390393344 | 0.035599647 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 4 | 1 | 391293626338748059955/14063676501072847156059045888 … 782587253670414207505/28127353002145694312118091776 | 0.2854727 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 4 | 2 | 258135209332704393317282529695149777/124836118440996727954598252528619349390393344 … 258135209883555076103198410886179537/124836118440996727954598252528619349390393344 | 0.021216203 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 8 | 1 | 304556316740397491525/14063676501072847156059045888 … 609112634473713070645/28127353002145694312118091776 | 0.22219251 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 8 | 2 | 203593225411947037705972391762390737/124836118440996727954598252528619349390393344 … 203593225962797720491888272953420497/124836118440996727954598252528619349390393344 | 0.016733383 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 16 | 1 | 56395145772148940435/3515919125268211789014761472 … 451161167170109611075/28127353002145694312118091776 | 0.16457487 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 16 | 2 | 150322627870015298004595861608785617/124836118440996727954598252528619349390393344 … 150322628420865980790511742799815377/124836118440996727954598252528619349390393344 | 0.012355058 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 32 | 1 | 22733437753480810195/1757959562634105894507380736 … 363735005048611050715/28127353002145694312118091776 | 0.1326835 | True |
| 123 | quartic-48 | mobius_zeta | 120 | 32 | 2 | 124464797998303976398907121333298897/124836118440996727954598252528619349390393344 … 124464798549154659184823002524328657/124836118440996727954598252528619349390393344 | 0.010229796 | True |
| 124 | quartic-48 | mobius_zeta | 720 | unsigned | 1 | 15097698464019371961145/28127353002145694312118091776 … 3774424616253072512185/7031838250536423578029522944 | 5.5073486 | False |
| 124 | quartic-48 | mobius_zeta | 720 | unsigned | 2 | 5021119285690369280429030819001348817/124836118440996727954598252528619349390393344 … 5021119286241219963214946700192378577/124836118440996727954598252528619349390393344 | 0.41268717 | True |
| 124 | quartic-48 | mobius_zeta | 720 | reflection | 1 | 8279889984399064957135/28127353002145694312118091776 … 4139944992695991522365/14063676501072847156059045888 | 3.0203438 | False |
| 124 | quartic-48 | mobius_zeta | 720 | reflection | 2 | 2768255304084680341930844261545415377/124836118440996727954598252528619349390393344 … 2768255304635531024716760142736445137/124836118440996727954598252528619349390393344 | 0.22752366 | True |
| 124 | quartic-48 | mobius_zeta | 720 | same q | 1 | 3636835506387207260395/28127353002145694312118091776 … 1818417753690062673995/14063676501072847156059045888 | 1.3266473 | False |
| 124 | quartic-48 | mobius_zeta | 720 | same q | 2 | 1291917287795260503034902207359564497/124836118440996727954598252528619349390393344 … 1291917288346111185820818088550594257/124836118440996727954598252528619349390393344 | 0.10618303 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 2 | 1 | 217848035988290553475/7031838250536423578029522944 … 871392144946080301495/28127353002145694312118091776 | 0.31786701 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 2 | 2 | 347643087907431357043740660297103057/124836118440996727954598252528619349390393344 … 347643088458282039829656541488132817/124836118440996727954598252528619349390393344 | 0.02857288 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 4 | 1 | 626383855838054544685/28127353002145694312118091776 … 78297982103871579035/3515919125268211789014761472 | 0.22849272 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 4 | 2 | 264197484144232609330002683024603857/124836118440996727954598252528619349390393344 … 264197484695083292115918564215633617/124836118440996727954598252528619349390393344 | 0.021714463 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 8 | 1 | 31627264959709554205/1757959562634105894507380736 … 506036240348270954875/28127353002145694312118091776 | 0.18459224 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 8 | 2 | 220859208918092915638778819306843857/124836118440996727954598252528619349390393344 … 220859209468943598424694700497873617/124836118440996727954598252528619349390393344 | 0.018152479 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 16 | 1 | 389937340281749127595/28127353002145694312118091776 … 194968670637333607595/14063676501072847156059045888 | 0.1422416 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 16 | 2 | 168691458054892357595211232709616337/124836118440996727954598252528619349390393344 … 168691458605743040381127113900646097/124836118440996727954598252528619349390393344 | 0.013864797 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 32 | 1 | 365777644558299330175/28127353002145694312118091776 … 182888822775608708885/14063676501072847156059045888 | 0.13342861 | True |
| 124 | quartic-48 | mobius_zeta | 720 | 32 | 2 | 161711856145073839158573018849755857/124836118440996727954598252528619349390393344 … 161711856695924521944488900040785617/124836118440996727954598252528619349390393344 | 0.013291142 | True |
| 125 | quartic-48 | mobius_zeta | 900 | unsigned | 1 | 15097698464019371961145/28127353002145694312118091776 … 3774424616253072512185/7031838250536423578029522944 | 5.5073486 | False |
| 125 | quartic-48 | mobius_zeta | 900 | unsigned | 2 | 5021119285690369280429030819001348817/124836118440996727954598252528619349390393344 … 5021119286241219963214946700192378577/124836118440996727954598252528619349390393344 | 0.41268717 | True |
| 125 | quartic-48 | mobius_zeta | 900 | reflection | 1 | 2010406814979335734045/7031838250536423578029522944 … 8041627260910261023775/28127353002145694312118091776 | 2.9334302 | False |
| 125 | quartic-48 | mobius_zeta | 900 | reflection | 2 | 2702937631841085812789002221804082897/124836118440996727954598252528619349390393344 … 2702937632391936495574918102995112657/124836118440996727954598252528619349390393344 | 0.22215518 | True |
| 125 | quartic-48 | mobius_zeta | 900 | same q | 1 | 3609073239461505456235/28127353002145694312118091776 … 1804536620227211771915/14063676501072847156059045888 | 1.3165202 | False |
| 125 | quartic-48 | mobius_zeta | 900 | same q | 2 | 1296744288466784626172475441167211217/124836118440996727954598252528619349390393344 … 1296744289017635308958391322358240977/124836118440996727954598252528619349390393344 | 0.10657977 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 2 | 1 | 109483697242142399225/3515919125268211789014761472 … 875869578930057281395/28127353002145694312118091776 | 0.31950029 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 2 | 2 | 358162809832894315286244468743710417/124836118440996727954598252528619349390393344 … 358162810383744998072160349934740177/124836118440996727954598252528619349390393344 | 0.029437499 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 4 | 1 | 313775210966451759665/14063676501072847156059045888 … 627550422925821606925/28127353002145694312118091776 | 0.22891826 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 4 | 2 | 276248387204767867509066969274347217/124836118440996727954598252528619349390393344 … 276248387755618550294982850465376977/124836118440996727954598252528619349390393344 | 0.02270493 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 8 | 1 | 458202223861746124075/28127353002145694312118091776 … 229101112427332105835/14063676501072847156059045888 | 0.16714331 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 8 | 2 | 203353655632004266771203845748781777/124836118440996727954598252528619349390393344 … 203353656182854949557119726939811537/124836118440996727954598252528619349390393344 | 0.016713693 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 16 | 1 | 112149741966506794165/7031838250536423578029522944 … 448598968858945264255/28127353002145694312118091776 | 0.16364023 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 16 | 2 | 201798306878932031892661529811680977/124836118440996727954598252528619349390393344 … 201798307429782714678577411002710737/124836118440996727954598252528619349390393344 | 0.016585858 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 32 | 1 | 397135180700952631315/28127353002145694312118091776 … 198567590846935359455/14063676501072847156059045888 | 0.14486724 | True |
| 125 | quartic-48 | mobius_zeta | 900 | 32 | 2 | 182652992573010058710855468209535697/124836118440996727954598252528619349390393344 … 182652993123860741496771349400565457/124836118440996727954598252528619349390393344 | 0.015012299 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | unsigned | 1 | 130938013925757923885/650370817019139406079983616 … 130938013946775503405/650370817019139406079983616 | 4.896453 | False |
| 126 | quartic-64 | invL_chi_neg4 | 12 | unsigned | 2 | 2432997912617521389641698647108843654989253/161244532193255858557676052195741395698331976466432 … 2432997913268867319112451482183401939256773/161244532193255858557676052195741395698331976466432 | 0.36697259 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | reflection | 1 | 79471734414468062765/650370817019139406079983616 … 79471734435485642285/650370817019139406079983616 | 2.9718613 | False |
| 126 | quartic-64 | invL_chi_neg4 | 12 | reflection | 2 | 1477180679560207259006962670790937543296453/161244532193255858557676052195741395698331976466432 … 1477180680211553188477715505865495827563973/161244532193255858557676052195741395698331976466432 | 0.2228053 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | same q | 1 | 58654432400386273325/650370817019139406079983616 … 58654432421403852845/650370817019139406079983616 | 2.1933941 | False |
| 126 | quartic-64 | invL_chi_neg4 | 12 | same q | 2 | 1090965894147187065862372022472928935921093/161244532193255858557676052195741395698331976466432 … 1090965894798532995333124857547487220188613/161244532193255858557676052195741395698331976466432 | 0.16455196 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 2 | 1 | 39090555948973737005/650370817019139406079983616 … 39090555969991316525/650370817019139406079983616 | 1.4617991 | False |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 2 | 2 | 726784032009026539595578458670506731750853/161244532193255858557676052195741395698331976466432 … 726784032660372469066331293745065016018373/161244532193255858557676052195741395698331976466432 | 0.10962189 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 4 | 1 | 24262389814528951085/650370817019139406079983616 … 24262389835546530605/650370817019139406079983616 | 0.90729689 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 4 | 2 | 447716652832538142786677190198406472648133/161244532193255858557676052195741395698331976466432 … 447716653483884072257430025272964756915653/161244532193255858557676052195741395698331976466432 | 0.06752975 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 8 | 1 | 16999454670519860525/650370817019139406079983616 … 16999454691537440045/650370817019139406079983616 | 0.63569798 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 8 | 2 | 313466291950651195250721058392341747451333/161244532193255858557676052195741395698331976466432 … 313466292601997124721473893466900031718853/161244532193255858557676052195741395698331976466432 | 0.047280574 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 16 | 1 | 12130731610196115245/650370817019139406079983616 … 12130731631213694765/650370817019139406079983616 | 0.45363112 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 16 | 2 | 223314671407842145609075787708692206044613/161244532193255858557676052195741395698331976466432 … 223314672059188075079828622783250490312133/161244532193255858557676052195741395698331976466432 | 0.033682875 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 32 | 1 | 8427444185284279085/650370817019139406079983616 … 8427444206301858605/650370817019139406079983616 | 0.31514595 | True |
| 126 | quartic-64 | invL_chi_neg4 | 12 | 32 | 2 | 152717395144006710913993076462101217265093/161244532193255858557676052195741395698331976466432 … 152717395795352640384745911536659501532613/161244532193255858557676052195741395698331976466432 | 0.023034586 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | unsigned | 1 | 130938013925757923885/650370817019139406079983616 … 130938013946775503405/650370817019139406079983616 | 4.896453 | False |
| 127 | quartic-64 | invL_chi_neg4 | 24 | unsigned | 2 | 2432997912617521389641698647108843654989253/161244532193255858557676052195741395698331976466432 … 2432997913268867319112451482183401939256773/161244532193255858557676052195741395698331976466432 | 0.36697259 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | reflection | 1 | 75549920175228454445/650370817019139406079983616 … 75549920196246033965/650370817019139406079983616 | 2.8252043 | False |
| 127 | quartic-64 | invL_chi_neg4 | 24 | reflection | 2 | 1410405374057213674851024647540784104064453/161244532193255858557676052195741395698331976466432 … 1410405374708559604321777482615342388331973/161244532193255858557676052195741395698331976466432 | 0.21273348 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | same q | 1 | 50778398223097452845/650370817019139406079983616 … 50778398244115032365/650370817019139406079983616 | 1.8988683 | False |
| 127 | quartic-64 | invL_chi_neg4 | 24 | same q | 2 | 952178943243749687140417146187593396372933/161244532193255858557676052195741395698331976466432 … 952178943895095616611169981262151680640453/161244532193255858557676052195741395698331976466432 | 0.14361853 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 2 | 1 | 28369331747360794925/650370817019139406079983616 … 28369331768378374445/650370817019139406079983616 | 1.0608768 | False |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 2 | 2 | 526103221078999849110355032849623134356933/161244532193255858557676052195741395698331976466432 … 526103221730345778581107867924181418624453/161244532193255858557676052195741395698331976466432 | 0.079352909 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 4 | 1 | 17603306277310480685/650370817019139406079983616 … 17603306298328060205/650370817019139406079983616 | 0.65827914 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 4 | 2 | 324829184378347362681809003677143275259333/161244532193255858557676052195741395698331976466432 … 324829185029693292152561838751701559526853/161244532193255858557676052195741395698331976466432 | 0.048994456 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 8 | 1 | 12245789119180578605/650370817019139406079983616 … 12245789140198158125/650370817019139406079983616 | 0.45793372 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 8 | 2 | 225801982092192954644149311821772609930693/161244532193255858557676052195741395698331976466432 … 225801982743538884114902146896330894198213/161244532193255858557676052195741395698331976466432 | 0.034058039 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 16 | 1 | 8443990320856701485/650370817019139406079983616 … 8443990341874281005/650370817019139406079983616 | 0.3157647 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 16 | 2 | 153114254784490938032043161675258696156613/161244532193255858557676052195741395698331976466432 … 153114255435836867502795996749816980424133/161244532193255858557676052195741395698331976466432 | 0.023094444 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 32 | 1 | 5933266707341150765/650370817019139406079983616 … 5933266728358730285/650370817019139406079983616 | 0.22187569 | True |
| 127 | quartic-64 | invL_chi_neg4 | 24 | 32 | 2 | 107637923918884221041466344559849321907653/161244532193255858557676052195741395698331976466432 … 107637924570230150512219179634407606175173/161244532193255858557676052195741395698331976466432 | 0.016235184 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | unsigned | 1 | 130938013925757923885/650370817019139406079983616 … 130938013946775503405/650370817019139406079983616 | 4.896453 | False |
| 128 | quartic-64 | invL_chi_neg4 | 120 | unsigned | 2 | 2432997912617521389641698647108843654989253/161244532193255858557676052195741395698331976466432 … 2432997913268867319112451482183401939256773/161244532193255858557676052195741395698331976466432 | 0.36697259 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | reflection | 1 | 76484040022467234605/650370817019139406079983616 … 76484040043484814125/650370817019139406079983616 | 2.8601359 | False |
| 128 | quartic-64 | invL_chi_neg4 | 120 | reflection | 2 | 1423664004928832420097616614147085383091653/161244532193255858557676052195741395698331976466432 … 1423664005580178349568369449221643667359173/161244532193255858557676052195741395698331976466432 | 0.2147333 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | same q | 1 | 34804912172448431405/650370817019139406079983616 … 34804912193466010925/650370817019139406079983616 | 1.3015366 | False |
| 128 | quartic-64 | invL_chi_neg4 | 120 | same q | 2 | 666679609713262662848216948152198942541253/161244532193255858557676052195741395698331976466432 … 666679610364608592318969783226757226808773/161244532193255858557676052195741395698331976466432 | 0.10055625 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 2 | 1 | 13334432786031422765/650370817019139406079983616 … 13334432807049002285/650370817019139406079983616 | 0.49864376 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 2 | 2 | 248533052130270542313036343409447414646213/161244532193255858557676052195741395698331976466432 … 248533052781616471783789178484005698913733/161244532193255858557676052195741395698331976466432 | 0.0374866 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 4 | 1 | 8326177510293121325/650370817019139406079983616 … 8326177531310700845/650370817019139406079983616 | 0.31135906 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 4 | 2 | 156247155402365474319596468240134780339653/161244532193255858557676052195741395698331976466432 … 156247156053711403790349303314693064607173/161244532193255858557676052195741395698331976466432 | 0.023566984 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 8 | 1 | 5620929570950601005/650370817019139406079983616 … 5620929591968180525/650370817019139406079983616 | 0.21019578 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 8 | 2 | 102799546895762615269753465763206167905733/161244532193255858557676052195741395698331976466432 … 102799547547108544740506300837764452173253/161244532193255858557676052195741395698331976466432 | 0.015505404 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 16 | 1 | 3774151772480073005/650370817019139406079983616 … 3774151793497652525/650370817019139406079983616 | 0.14113516 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 16 | 2 | 67399814622712498896188649592987556890053/161244532193255858557676052195741395698331976466432 … 67399815274058428366941484667545841157573/161244532193255858557676052195741395698331976466432 | 0.010166012 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 32 | 1 | 3221081284938168365/650370817019139406079983616 … 3221081305955747885/650370817019139406079983616 | 0.12045298 | True |
| 128 | quartic-64 | invL_chi_neg4 | 120 | 32 | 2 | 60692914363012695143208545523039391565253/161244532193255858557676052195741395698331976466432 … 60692915014358624613961380597597675832773/161244532193255858557676052195741395698331976466432 | 0.0091544001 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | unsigned | 1 | 130938013925757923885/650370817019139406079983616 … 130938013946775503405/650370817019139406079983616 | 4.896453 | False |
| 129 | quartic-64 | invL_chi_neg4 | 720 | unsigned | 2 | 2432997912617521389641698647108843654989253/161244532193255858557676052195741395698331976466432 … 2432997913268867319112451482183401939256773/161244532193255858557676052195741395698331976466432 | 0.36697259 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | reflection | 1 | 70513597085508070445/650370817019139406079983616 … 70513597106525649965/650370817019139406079983616 | 2.63687 | False |
| 129 | quartic-64 | invL_chi_neg4 | 720 | reflection | 2 | 1306734721181398049385658774083371632543173/161244532193255858557676052195741395698331976466432 … 1306734721832743978856411609157929916810693/161244532193255858557676052195741395698331976466432 | 0.19709669 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | same q | 1 | 34521028326853272365/650370817019139406079983616 … 34521028347870851885/650370817019139406079983616 | 1.2909207 | False |
| 129 | quartic-64 | invL_chi_neg4 | 720 | same q | 2 | 699508892434885770076568126536235630577093/161244532193255858557676052195741395698331976466432 … 699508893086231699547320961610793914844613/161244532193255858557676052195741395698331976466432 | 0.10550794 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 2 | 1 | 6605620833002512685/650370817019139406079983616 … 6605620854020092205/650370817019139406079983616 | 0.2470185 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 2 | 2 | 134202437591519939993272563605182617339333/161244532193255858557676052195741395698331976466432 … 134202438242865869464025398679740901606853/161244532193255858557676052195741395698331976466432 | 0.020241948 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 4 | 1 | 4624649898278846765/650370817019139406079983616 … 4624649919296426285/650370817019139406079983616 | 0.1729397 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 4 | 2 | 96657649635786816842315849688438407808453/161244532193255858557676052195741395698331976466432 … 96657650287132746313068684762996692075973/161244532193255858557676052195741395698331976466432 | 0.014579013 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 8 | 1 | 3761376190576313645/650370817019139406079983616 … 3761376211593893165/650370817019139406079983616 | 0.14065741 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 8 | 2 | 81714753644389180966175705582987982259653/161244532193255858557676052195741395698331976466432 … 81714754295735110436928540657546266527173/161244532193255858557676052195741395698331976466432 | 0.012325155 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 16 | 1 | 3076941343616756525/650370817019139406079983616 … 3076941364634336045/650370817019139406079983616 | 0.11506283 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 16 | 2 | 72620756011966034472698081995542899574213/161244532193255858557676052195741395698331976466432 … 72620756663311963943450917070101183841733/161244532193255858557676052195741395698331976466432 | 0.010953494 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 32 | 1 | 2157532276129103405/650370817019139406079983616 … 2157532297146682925/650370817019139406079983616 | 0.080681349 | True |
| 129 | quartic-64 | invL_chi_neg4 | 720 | 32 | 2 | 51428358179770282221787997441552899753413/161244532193255858557676052195741395698331976466432 … 51428358831116211692540832516111184020933/161244532193255858557676052195741395698331976466432 | 0.0077570137 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | unsigned | 1 | 130938013925757923885/650370817019139406079983616 … 130938013946775503405/650370817019139406079983616 | 4.896453 | False |
| 130 | quartic-64 | invL_chi_neg4 | 900 | unsigned | 2 | 2432997912617521389641698647108843654989253/161244532193255858557676052195741395698331976466432 … 2432997913268867319112451482183401939256773/161244532193255858557676052195741395698331976466432 | 0.36697259 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | reflection | 1 | 69090062168056728365/650370817019139406079983616 … 69090062189074307885/650370817019139406079983616 | 2.5836366 | False |
| 130 | quartic-64 | invL_chi_neg4 | 900 | reflection | 2 | 1288405509732141394083200062302859774510533/161244532193255858557676052195741395698331976466432 … 1288405510383487323553952897377418058778053/161244532193255858557676052195741395698331976466432 | 0.19433207 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | same q | 1 | 35805416541180826925/650370817019139406079983616 … 35805416562198406445/650370817019139406079983616 | 1.3389507 | False |
| 130 | quartic-64 | invL_chi_neg4 | 900 | same q | 2 | 732502279502984496577566451772377389450693/161244532193255858557676052195741395698331976466432 … 732502280154330426048319286846935673718213/161244532193255858557676052195741395698331976466432 | 0.11048438 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 2 | 1 | 5719373123200624685/650370817019139406079983616 … 5719373144218204205/650370817019139406079983616 | 0.21387709 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 2 | 2 | 111066830521522273115831953797157471503813/161244532193255858557676052195741395698331976466432 … 111066831172868202586584788871715755771333/161244532193255858557676052195741395698331976466432 | 0.016752371 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 4 | 1 | 4311692762528940845/650370817019139406079983616 … 4311692783546520365/650370817019139406079983616 | 0.16123661 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 4 | 2 | 89091870631212946598398070855030544123333/161244532193255858557676052195741395698331976466432 … 89091871282558876069150905929588828390853/161244532193255858557676052195741395698331976466432 | 0.013437856 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 8 | 1 | 2984174287725858605/650370817019139406079983616 … 2984174308743438125/650370817019139406079983616 | 0.11159379 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 8 | 2 | 64092901707374579224949359771725097190853/161244532193255858557676052195741395698331976466432 … 64092902358720508695702194846283381458373/161244532193255858557676052195741395698331976466432 | 0.0096672251 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 16 | 1 | 2172057633017004845/650370817019139406079983616 … 2172057654034584365/650370817019139406079983616 | 0.081224527 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 16 | 2 | 47562264142253070561809901768326214436293/161244532193255858557676052195741395698331976466432 … 47562264793599000032562736842884498703813/161244532193255858557676052195741395698331976466432 | 0.0071738851 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 32 | 1 | 1860409870437201965/650370817019139406079983616 … 1860409891454781485/650370817019139406079983616 | 0.069570397 | True |
| 130 | quartic-64 | invL_chi_neg4 | 900 | 32 | 2 | 44313688062553118117101587434234021791173/161244532193255858557676052195741395698331976466432 … 44313688713899047587854422508792306058693/161244532193255858557676052195741395698331976466432 | 0.0066838977 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 131 | quartic-64 | invL_chi_pos12 | 12 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | reflection | 1 | 53275478680073972525/650370817019139406079983616 … 53275478695837291565/650370817019139406079983616 | 1.9922471 | False |
| 131 | quartic-64 | invL_chi_pos12 | 12 | reflection | 2 | 988872637905343422115888044167413571896773/161244532193255858557676052195741395698331976466432 … 988872638393857034346189970402959672591813/161244532193255858557676052195741395698331976466432 | 0.14915309 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | same q | 1 | 44207272392445598765/650370817019139406079983616 … 44207272408208917805/650370817019139406079983616 | 1.6531397 | False |
| 131 | quartic-64 | invL_chi_pos12 | 12 | same q | 2 | 821321717467294401077452711743699094717893/161244532193255858557676052195741395698331976466432 … 821321717955808013307754637979245195412933/161244532193255858557676052195741395698331976466432 | 0.12388114 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 2 | 1 | 32080989950999041325/650370817019139406079983616 … 32080989966762360365/650370817019139406079983616 | 1.199675 | False |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 2 | 2 | 591857515560811566186752169039437669975493/161244532193255858557676052195741395698331976466432 … 591857516049325178417054095274983770670533/161244532193255858557676052195741395698331976466432 | 0.089270725 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 4 | 1 | 21446452043281184045/650370817019139406079983616 … 21446452059044503085/650370817019139406079983616 | 0.80199433 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 4 | 2 | 395504079472634000533169302084784819389893/161244532193255858557676052195741395698331976466432 … 395504079961147612763471228320330920084933/161244532193255858557676052195741395698331976466432 | 0.059654452 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 8 | 1 | 14675301288601644845/650370817019139406079983616 … 14675301304364963885/650370817019139406079983616 | 0.54878581 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 8 | 2 | 270140012784438366713779732725075453527493/161244532193255858557676052195741395698331976466432 … 270140013272951978944081658960621554222533/161244532193255858557676052195741395698331976466432 | 0.040745609 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 16 | 1 | 10435589012199603245/650370817019139406079983616 … 10435589027962922285/650370817019139406079983616 | 0.39024092 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 16 | 2 | 191784169539410876915230565774904299996613/161244532193255858557676052195741395698331976466432 … 191784170027924489145532492010450400691653/161244532193255858557676052195741395698331976466432 | 0.028927084 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 32 | 1 | 7395153693456842285/650370817019139406079983616 … 7395153709220161325/650370817019139406079983616 | 0.27654324 | True |
| 131 | quartic-64 | invL_chi_pos12 | 12 | 32 | 2 | 135103332497364325651212996231194304169413/161244532193255858557676052195741395698331976466432 … 135103332985877937881514922466740404864453/161244532193255858557676052195741395698331976466432 | 0.020377831 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 132 | quartic-64 | invL_chi_pos12 | 24 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | reflection | 1 | 53318947103674250285/650370817019139406079983616 … 53318947119437569325/650370817019139406079983616 | 1.9938726 | False |
| 132 | quartic-64 | invL_chi_pos12 | 24 | reflection | 2 | 982722444805325963132003378224832924206533/161244532193255858557676052195741395698331976466432 … 982722445293839575362305304460379024901573/161244532193255858557676052195741395698331976466432 | 0.14822545 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | same q | 1 | 39061184051010091565/650370817019139406079983616 … 39061184066773410605/650370817019139406079983616 | 1.4607007 | False |
| 132 | quartic-64 | invL_chi_pos12 | 24 | same q | 2 | 723707359868814904419834966762106625050053/161244532193255858557676052195741395698331976466432 … 723707360357328516650136892997652725745093/161244532193255858557676052195741395698331976466432 | 0.10915783 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 2 | 1 | 24367811319703500845/650370817019139406079983616 … 24367811335466819885/650370817019139406079983616 | 0.91123914 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 2 | 2 | 450711856667851962587031162277804822349253/161244532193255858557676052195741395698331976466432 … 450711857156365574817333088513350923044293/161244532193255858557676052195741395698331976466432 | 0.067981521 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 4 | 1 | 15162636116521594925/650370817019139406079983616 … 15162636132284913965/650370817019139406079983616 | 0.56700979 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 4 | 2 | 279595544215166262742883829681977604818373/161244532193255858557676052195741395698331976466432 … 279595544703679874973185755917523705513413/161244532193255858557676052195741395698331976466432 | 0.0421718 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 8 | 1 | 10502035350632702765/650370817019139406079983616 … 10502035366396021805/650370817019139406079983616 | 0.3927257 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 8 | 2 | 193040988241600333660794589803978367288773/161244532193255858557676052195741395698331976466432 … 193040988730113945891096516039524467983813/161244532193255858557676052195741395698331976466432 | 0.029116651 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 16 | 1 | 7412516472983448365/650370817019139406079983616 … 7412516488746767405/650370817019139406079983616 | 0.27719253 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 16 | 2 | 135516432774807272813196049732695024584133/161244532193255858557676052195741395698331976466432 … 135516433263320885043497975968241125279173/161244532193255858557676052195741395698331976466432 | 0.02044014 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 32 | 1 | 5077379666431120685/650370817019139406079983616 … 5077379682194439725/650370817019139406079983616 | 0.18986962 | True |
| 132 | quartic-64 | invL_chi_pos12 | 24 | 32 | 2 | 91325639122695514237115806069723565245893/161244532193255858557676052195741395698331976466432 … 91325639611209126467417732305269665940933/161244532193255858557676052195741395698331976466432 | 0.013774778 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 133 | quartic-64 | invL_chi_pos12 | 120 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | reflection | 1 | 52845102989540614445/650370817019139406079983616 … 52845103005303933485/650370817019139406079983616 | 1.9761531 | False |
| 133 | quartic-64 | invL_chi_pos12 | 120 | reflection | 2 | 976993574862192654047884733830788279813573/161244532193255858557676052195741395698331976466432 … 976993575350706266278186660066334380508613/161244532193255858557676052195741395698331976466432 | 0.14736135 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | same q | 1 | 27872089252637239085/650370817019139406079983616 … 27872089268400558125/650370817019139406079983616 | 1.0422823 | False |
| 133 | quartic-64 | invL_chi_pos12 | 120 | same q | 2 | 533918017088877814107883113307131415741893/161244532193255858557676052195741395698331976466432 … 533918017577391426338185039542677516436933/161244532193255858557676052195741395698331976466432 | 0.080531626 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 2 | 1 | 11577735149541589805/650370817019139406079983616 … 11577735165304908845/650370817019139406079983616 | 0.43295171 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 2 | 2 | 215359450209761102032101492288518142674373/161244532193255858557676052195741395698331976466432 … 215359450698274714262403418524064243369413/161244532193255858557676052195741395698331976466432 | 0.032482977 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 4 | 1 | 7077882969840734765/650370817019139406079983616 … 7077882985604053805/650370817019139406079983616 | 0.26467884 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 4 | 2 | 131434543202710295028239068526088862418373/161244532193255858557676052195741395698331976466432 … 131434543691223907258540994761634963113413/161244532193255858557676052195741395698331976466432 | 0.019824462 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 8 | 1 | 4926909661725877805/650370817019139406079983616 … 4926909677489196845/650370817019139406079983616 | 0.18424277 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 8 | 2 | 91268684181058408431663886499266141210053/161244532193255858557676052195741395698331976466432 … 91268684669572020661965812734812241905093/161244532193255858557676052195741395698331976466432 | 0.013766188 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 16 | 1 | 3655655866091671085/650370817019139406079983616 … 3655655881854990125/650370817019139406079983616 | 0.13670398 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 16 | 2 | 69095315153379670181884439972661455078853/161244532193255858557676052195741395698331976466432 … 69095315641893282412186366208207555773893/161244532193255858557676052195741395698331976466432 | 0.010421746 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 32 | 1 | 3119017518932756525/650370817019139406079983616 … 3119017534696075565/650370817019139406079983616 | 0.11663628 | True |
| 133 | quartic-64 | invL_chi_pos12 | 120 | 32 | 2 | 61103448218594972397610154135571205309893/161244532193255858557676052195741395698331976466432 … 61103448707108584627912080371117306004933/161244532193255858557676052195741395698331976466432 | 0.0092163215 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 134 | quartic-64 | invL_chi_pos12 | 720 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | reflection | 1 | 53571210202630215725/650370817019139406079983616 … 53571210218393534765/650370817019139406079983616 | 2.003306 | False |
| 134 | quartic-64 | invL_chi_pos12 | 720 | reflection | 2 | 997546501166478569541053217873257620424133/161244532193255858557676052195741395698331976466432 … 997546501654992181771355144108803721119173/161244532193255858557676052195741395698331976466432 | 0.15046138 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | same q | 1 | 28916664772112341805/650370817019139406079983616 … 28916664787875660845/650370817019139406079983616 | 1.0813444 | False |
| 134 | quartic-64 | invL_chi_pos12 | 720 | same q | 2 | 592019456718176018725776843805219016525253/161244532193255858557676052195741395698331976466432 … 592019457206689630956078770040765117220293/161244532193255858557676052195741395698331976466432 | 0.08929515 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 2 | 1 | 6012286605513417005/650370817019139406079983616 … 6012286621276736045/650370817019139406079983616 | 0.22483065 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 2 | 2 | 122239375336990882944409912430773231273413/161244532193255858557676052195741395698331976466432 … 122239375825504495174711838666319331968453/161244532193255858557676052195741395698331976466432 | 0.018437542 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 4 | 1 | 4123959073175356205/650370817019139406079983616 … 4123959088938675245/650370817019139406079983616 | 0.15421627 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 4 | 2 | 87605343476650094733460839705126440125893/161244532193255858557676052195741395698331976466432 … 87605343965163706963762765940672540820933/161244532193255858557676052195741395698331976466432 | 0.013213641 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 8 | 1 | 2865875757445894445/650370817019139406079983616 … 2865875773209213485/650370817019139406079983616 | 0.10716999 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 8 | 2 | 60778896055457605426988081812485193713093/161244532193255858557676052195741395698331976466432 … 60778896543971217657290008048031294408133/161244532193255858557676052195741395698331976466432 | 0.0091673688 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 16 | 1 | 2420610394986456365/650370817019139406079983616 … 2420610410749775405/650370817019139406079983616 | 0.090519207 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 16 | 2 | 54681048515281260137099166066562653865413/161244532193255858557676052195741395698331976466432 … 54681049003794872367401092302108754560453/161244532193255858557676052195741395698331976466432 | 0.0082476217 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 32 | 1 | 1386819675410601005/650370817019139406079983616 … 1386819691173920045/650370817019139406079983616 | 0.051860398 | True |
| 134 | quartic-64 | invL_chi_pos12 | 720 | 32 | 2 | 29476216670663858240556151121590810691013/161244532193255858557676052195741395698331976466432 … 29476217159177470470858077357136911386053/161244532193255858557676052195741395698331976466432 | 0.0044459404 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 135 | quartic-64 | invL_chi_pos12 | 900 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | reflection | 1 | 52414743140981772845/650370817019139406079983616 … 52414743156745091885/650370817019139406079983616 | 1.9600597 | False |
| 135 | quartic-64 | invL_chi_pos12 | 900 | reflection | 2 | 979307815026074677876631722007134067082693/161244532193255858557676052195741395698331976466432 … 979307815514588290106933648242680167777733/161244532193255858557676052195741395698331976466432 | 0.14771041 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | same q | 1 | 29271442594435036205/650370817019139406079983616 … 29271442610198355245/650370817019139406079983616 | 1.0946114 | False |
| 135 | quartic-64 | invL_chi_pos12 | 900 | same q | 2 | 601829133406976022626003886710284527191493/161244532193255858557676052195741395698331976466432 … 601829133895489634856305812945830627886533/161244532193255858557676052195741395698331976466432 | 0.090774758 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 2 | 1 | 4985051523138072365/650370817019139406079983616 … 4985051538901391405/650370817019139406079983616 | 0.18641699 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 2 | 2 | 99772983277381284260420798553655476864453/161244532193255858557676052195741395698331976466432 … 99772983765894896490722724789201577559493/161244532193255858557676052195741395698331976466432 | 0.015048903 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 4 | 1 | 3315458296850931245/650370817019139406079983616 … 3315458312614250285/650370817019139406079983616 | 0.12398222 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 4 | 2 | 68203560771612062381810515071466770908613/161244532193255858557676052195741395698331976466432 … 68203561260125674612112441307012871603653/161244532193255858557676052195741395698331976466432 | 0.010287242 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 8 | 1 | 2613947463681993005/650370817019139406079983616 … 2613947479445312045/650370817019139406079983616 | 0.097749085 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 8 | 2 | 54639528185113740554159054917851357496773/161244532193255858557676052195741395698331976466432 … 54639528673627352784460981153397458191813/161244532193255858557676052195741395698331976466432 | 0.0082413591 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 16 | 1 | 2128691630709409325/650370817019139406079983616 … 2128691646472728365/650370817019139406079983616 | 0.079602847 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 16 | 2 | 47238948886182011566526576664879065318853/161244532193255858557676052195741395698331976466432 … 47238949374695623796828502900425166013893/161244532193255858557676052195741395698331976466432 | 0.007125119 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 32 | 1 | 1851870589864793645/650370817019139406079983616 … 1851870605628112685/650370817019139406079983616 | 0.069251069 | True |
| 135 | quartic-64 | invL_chi_pos12 | 900 | 32 | 2 | 42966952078337758211292767282294219720133/161244532193255858557676052195741395698331976466432 … 42966952566851370441594693517840320415173/161244532193255858557676052195741395698331976466432 | 0.0064807676 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 136 | quartic-64 | invL_chi_pos12 | 30 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | reflection | 1 | 54098584170106304045/650370817019139406079983616 … 54098584185869623085/650370817019139406079983616 | 2.0230273 | False |
| 136 | quartic-64 | invL_chi_pos12 | 30 | reflection | 2 | 1005147104889768616328412984878216968259013/161244532193255858557676052195741395698331976466432 … 1005147105378282228558714911113763068954053/161244532193255858557676052195741395698331976466432 | 0.15160779 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | same q | 1 | 36178711342071069485/650370817019139406079983616 … 36178711357834388525/650370817019139406079983616 | 1.3529101 | False |
| 136 | quartic-64 | invL_chi_pos12 | 30 | same q | 2 | 673885304095451108064717316486835402819013/161244532193255858557676052195741395698331976466432 … 673885304583964720295019242722381503514053/161244532193255858557676052195741395698331976466432 | 0.10164309 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 2 | 1 | 21755630505956645165/650370817019139406079983616 … 21755630521719964205/650370817019139406079983616 | 0.81355612 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 2 | 2 | 399789672848607092896051072382765918438853/161244532193255858557676052195741395698331976466432 … 399789673337120705126352998618312019133893/161244532193255858557676052195741395698331976466432 | 0.060300854 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 4 | 1 | 13459492675837568045/650370817019139406079983616 … 13459492691600887085/650370817019139406079983616 | 0.5033204 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 4 | 2 | 245982708734244011219925132542895388739013/161244532193255858557676052195741395698331976466432 … 245982709222757623450227058778441489434053/161244532193255858557676052195741395698331976466432 | 0.037101928 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 8 | 1 | 9489510535587276845/650370817019139406079983616 … 9489510551350595885/650370817019139406079983616 | 0.35486213 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 8 | 2 | 173671271578707572217742420463569983882693/161244532193255858557676052195741395698331976466432 … 173671272067221184448044346699116084577733/161244532193255858557676052195741395698331976466432 | 0.026195089 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 16 | 1 | 6664743523695088685/650370817019139406079983616 … 6664743539458407725/650370817019139406079983616 | 0.24922941 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 16 | 2 | 121949172655112267357703323211618494039493/161244532193255858557676052195741395698331976466432 … 121949173143625879588005249447164594734533/161244532193255858557676052195741395698331976466432 | 0.01839377 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 32 | 1 | 4755288513874039085/650370817019139406079983616 … 4755288529637358125/650370817019139406079983616 | 0.17782496 | True |
| 136 | quartic-64 | invL_chi_pos12 | 30 | 32 | 2 | 86194353624945214811497397626183473546693/161244532193255858557676052195741395698331976466432 … 86194354113458827041799323861729574241733/161244532193255858557676052195741395698331976466432 | 0.013000819 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 137 | quartic-64 | invL_chi_pos12 | 210 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | reflection | 1 | 52781856507388121645/650370817019139406079983616 … 52781856523151440685/650370817019139406079983616 | 1.973788 | False |
| 137 | quartic-64 | invL_chi_pos12 | 210 | reflection | 2 | 977971164807184473856492186013334446392773/161244532193255858557676052195741395698331976466432 … 977971165295698086086794112248880547087813/161244532193255858557676052195741395698331976466432 | 0.1475088 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | same q | 1 | 26292482449506913325/650370817019139406079983616 … 26292482465270232365/650370817019139406079983616 | 0.9832126 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | same q | 2 | 512536108734027365112137233481959741179333/161244532193255858557676052195741395698331976466432 … 512536109222540977342439159717505841874373/161244532193255858557676052195741395698331976466432 | 0.077306562 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 2 | 1 | 8739750370330976045/650370817019139406079983616 … 8739750386094295085/650370817019139406079983616 | 0.3268247 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 2 | 2 | 162991701232834826713648196967945045919173/161244532193255858557676052195741395698331976466432 … 162991701721348438943950123203491146614213/161244532193255858557676052195741395698331976466432 | 0.024584274 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 4 | 1 | 5583124136379860525/650370817019139406079983616 … 5583124152143179565/650370817019139406079983616 | 0.20878204 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 4 | 2 | 105485320544166848414192355606731345741253/161244532193255858557676052195741395698331976466432 … 105485321032680460644494281842277446436293/161244532193255858557676052195741395698331976466432 | 0.015910503 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 8 | 1 | 3763099961405580845/650370817019139406079983616 … 3763099977168899885/650370817019139406079983616 | 0.14072187 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 8 | 2 | 70535605668199475048562407004935810565573/161244532193255858557676052195741395698331976466432 … 70535606156713087278864333240481911260613/161244532193255858557676052195741395698331976466432 | 0.010638987 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 16 | 1 | 2377512734284624685/650370817019139406079983616 … 2377512750047943725/650370817019139406079983616 | 0.088907561 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 16 | 2 | 41600441886580790591946798953501457761733/161244532193255858557676052195741395698331976466432 … 41600442375094402822248725189047558456773/161244532193255858557676052195741395698331976466432 | 0.0062746549 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 32 | 1 | 1863382233002612525/650370817019139406079983616 … 1863382248765931565/650370817019139406079983616 | 0.069681549 | True |
| 137 | quartic-64 | invL_chi_pos12 | 210 | 32 | 2 | 32646716495121627951085416304918539126213/161244532193255858557676052195741395698331976466432 … 32646716983635240181387342540464639821253/161244532193255858557676052195741395698331976466432 | 0.0049241515 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | unsigned | 1 | 98249347388983593005/650370817019139406079983616 … 98249347404746912045/650370817019139406079983616 | 3.6740539 | False |
| 138 | quartic-64 | invL_chi_pos12 | 450 | unsigned | 2 | 1824900626453245863310234582504225904379333/161244532193255858557676052195741395698331976466432 … 1824900626941759475540536508739772005074373/161244532193255858557676052195741395698331976466432 | 0.2752524 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | reflection | 1 | 52140630775483339565/650370817019139406079983616 … 52140630791246658605/650370817019139406079983616 | 1.9498092 | False |
| 138 | quartic-64 | invL_chi_pos12 | 450 | reflection | 2 | 971808046572434993359725442507737730237893/161244532193255858557676052195741395698331976466432 … 971808047060948605590027368743283830932933/161244532193255858557676052195741395698331976466432 | 0.14657921 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | same q | 1 | 27128437259837692205/650370817019139406079983616 … 27128437275601011245/650370817019139406079983616 | 1.0144733 | False |
| 138 | quartic-64 | invL_chi_pos12 | 450 | same q | 2 | 547843230262682529677857943061023503795653/161244532193255858557676052195741395698331976466432 … 547843230751196141908159869296569604490693/161244532193255858557676052195741395698331976466432 | 0.082631986 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 2 | 1 | 6441996533700335405/650370817019139406079983616 … 6441996549463654445/650370817019139406079983616 | 0.24089974 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 2 | 2 | 124195610404981151892532878114910881039813/161244532193255858557676052195741395698331976466432 … 124195610893494764122834804350456981734853/161244532193255858557676052195741395698331976466432 | 0.018732604 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 4 | 1 | 4183216522706873645/650370817019139406079983616 … 4183216538470192685/650370817019139406079983616 | 0.15643221 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 4 | 2 | 82757529833050489641579440067569019110853/161244532193255858557676052195741395698331976466432 … 82757530321564101871881366303115119805893/161244532193255858557676052195741395698331976466432 | 0.012482438 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 8 | 1 | 3227996797563726125/650370817019139406079983616 … 3227996813327045165/650370817019139406079983616 | 0.12071158 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 8 | 2 | 66580943214661855572163821213789607019973/161244532193255858557676052195741395698331976466432 … 66580943703175467802465747449335707715013/161244532193255858557676052195741395698331976466432 | 0.0100425 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 16 | 1 | 2354353196049186605/650370817019139406079983616 … 2354353211812505645/650370817019139406079983616 | 0.088041506 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 16 | 2 | 47241547258380516012145159210915054863813/161244532193255858557676052195741395698331976466432 … 47241547746894128242447085446461155558853/161244532193255858557676052195741395698331976466432 | 0.0071255109 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 32 | 1 | 1878903175022266925/650370817019139406079983616 … 1878903190785585965/650370817019139406079983616 | 0.070261958 | True |
| 138 | quartic-64 | invL_chi_pos12 | 450 | 32 | 2 | 39904458066472204219978627165126095652293/161244532193255858557676052195741395698331976466432 … 39904458554985816450280553400672196347333/161244532193255858557676052195741395698331976466432 | 0.0060188472 | True |
| 139 | quartic-64 | mobius_zeta | 12 | unsigned | 1 | 196330019450763541805/650370817019139406079983616 … 196330019482289964845/650370817019139406079983616 | 7.3418001 | False |
| 139 | quartic-64 | mobius_zeta | 12 | unsigned | 2 | 3649543218743339937127316735942432051021253/161244532193255858557676052195741395698331976466432 … 3649543219720360497384340908526120432420293/161244532193255858557676052195741395698331976466432 | 0.55046588 | True |
| 139 | quartic-64 | mobius_zeta | 12 | reflection | 1 | 121207850999539838765/650370817019139406079983616 … 121207851031066261805/650370817019139406079983616 | 4.5325917 | False |
| 139 | quartic-64 | mobius_zeta | 12 | reflection | 2 | 2249792467876248470664469410807733598930373/161244532193255858557676052195741395698331976466432 … 2249792468853269030921493583391421980329413/161244532193255858557676052195741395698331976466432 | 0.33933945 | True |
| 139 | quartic-64 | mobius_zeta | 12 | same q | 1 | 88728616611413492525/650370817019139406079983616 … 88728616642939915565/650370817019139406079983616 | 3.3180242 | False |
| 139 | quartic-64 | mobius_zeta | 12 | same q | 2 | 1650279770743731852261860478857633894876613/161244532193255858557676052195741395698331976466432 … 1650279771720752412518884651441322276275653/161244532193255858557676052195741395698331976466432 | 0.24891408 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 2 | 1 | 48861084850324440365/650370817019139406079983616 … 48861084881850863405/650370817019139406079983616 | 1.82717 | False |
| 139 | quartic-64 | mobius_zeta | 12 | 2 | 2 | 908449620496293837758744413504465614259653/161244532193255858557676052195741395698331976466432 … 908449621473314398015768586088153995658693/161244532193255858557676052195741395698331976466432 | 0.13702277 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 4 | 1 | 29955653669485702445/650370817019139406079983616 … 29955653701012125485/650370817019139406079983616 | 1.1201976 | False |
| 139 | quartic-64 | mobius_zeta | 12 | 4 | 2 | 550173740575168281318649260530370436777413/161244532193255858557676052195741395698331976466432 … 550173741552188841575673433114058818176453/161244532193255858557676052195741395698331976466432 | 0.082983501 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 8 | 1 | 20636885909313071405/650370817019139406079983616 … 20636885940839494445/650370817019139406079983616 | 0.77172045 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 8 | 2 | 379222029745120129506504421190583918904773/161244532193255858557676052195741395698331976466432 … 379222030722140689763528593774272300303813/161244532193255858557676052195741395698331976466432 | 0.057198607 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 16 | 1 | 14197783255642976045/650370817019139406079983616 … 14197783287169399085/650370817019139406079983616 | 0.53092893 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 16 | 2 | 262356846445808182405107225948666017203653/161244532193255858557676052195741395698331976466432 … 262356847422828742662131398532354398602693/161244532193255858557676052195741395698331976466432 | 0.039571663 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 32 | 1 | 10374875633511311405/650370817019139406079983616 … 10374875665037734445/650370817019139406079983616 | 0.38797054 | True |
| 139 | quartic-64 | mobius_zeta | 12 | 32 | 2 | 194211274864840012944127245931793167795653/161244532193255858557676052195741395698331976466432 … 194211275841860573201151418515481549194693/161244532193255858557676052195741395698331976466432 | 0.029293167 | True |
| 140 | quartic-64 | mobius_zeta | 24 | unsigned | 1 | 196330019450763541805/650370817019139406079983616 … 196330019482289964845/650370817019139406079983616 | 7.3418001 | False |
| 140 | quartic-64 | mobius_zeta | 24 | unsigned | 2 | 3649543218743339937127316735942432051021253/161244532193255858557676052195741395698331976466432 … 3649543219720360497384340908526120432420293/161244532193255858557676052195741395698331976466432 | 0.55046588 | True |
| 140 | quartic-64 | mobius_zeta | 24 | reflection | 1 | 114312829324988541485/650370817019139406079983616 … 114312829356514964525/650370817019139406079983616 | 4.274751 | False |
| 140 | quartic-64 | mobius_zeta | 24 | reflection | 2 | 2116647659325757998692555484218877233710533/161244532193255858557676052195741395698331976466432 … 2116647660302778558949579656802565615109573/161244532193255858557676052195741395698331976466432 | 0.31925703 | True |
| 140 | quartic-64 | mobius_zeta | 24 | same q | 1 | 72853037303221606445/650370817019139406079983616 … 72853037334748029485/650370817019139406079983616 | 2.7243538 | False |
| 140 | quartic-64 | mobius_zeta | 24 | same q | 2 | 1348041225012384719648793758222609678976453/161244532193255858557676052195741395698331976466432 … 1348041225989405279905817930806298060375493/161244532193255858557676052195741395698331976466432 | 0.20332701 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 2 | 1 | 34502458847606493485/650370817019139406079983616 … 34502458879132916525/650370817019139406079983616 | 1.2902263 | False |
| 140 | quartic-64 | mobius_zeta | 24 | 2 | 2 | 637343745473894281688102273349767487145413/161244532193255858557676052195741395698331976466432 … 637343746450914841945126445933455868544453/161244532193255858557676052195741395698331976466432 | 0.096131479 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 4 | 1 | 21286903041087572525/650370817019139406079983616 … 21286903072613995565/650370817019139406079983616 | 0.79602797 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 4 | 2 | 392703179104312893889387322639532221384133/161244532193255858557676052195741395698331976466432 … 392703180081333454146411495223220602783173/161244532193255858557676052195741395698331976466432 | 0.059231988 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 8 | 1 | 14274492109042004525/650370817019139406079983616 … 14274492140568427565/650370817019139406079983616 | 0.53379747 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 8 | 2 | 264045622999179682075532913277132105958853/161244532193255858557676052195741395698331976466432 … 264045623976200242332557085860820487357893/161244532193255858557676052195741395698331976466432 | 0.039826383 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 16 | 1 | 10383996342364901165/650370817019139406079983616 … 10383996373891324205/650370817019139406079983616 | 0.38831161 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 16 | 2 | 194504062057266226959564279567015934019013/161244532193255858557676052195741395698331976466432 … 194504063034286787216588452150704315418053/161244532193255858557676052195741395698331976466432 | 0.029337329 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 32 | 1 | 7970446675154570285/650370817019139406079983616 … 7970446706680993325/650370817019139406079983616 | 0.29805644 | True |
| 140 | quartic-64 | mobius_zeta | 24 | 32 | 2 | 151050293254274835962019279508231773865413/161244532193255858557676052195741395698331976466432 … 151050294231295396219043452091920155264453/161244532193255858557676052195741395698331976466432 | 0.022783134 | True |
| 141 | quartic-64 | mobius_zeta | 120 | unsigned | 1 | 196330019450763541805/650370817019139406079983616 … 196330019482289964845/650370817019139406079983616 | 7.3418001 | False |
| 141 | quartic-64 | mobius_zeta | 120 | unsigned | 2 | 3649543218743339937127316735942432051021253/161244532193255858557676052195741395698331976466432 … 3649543219720360497384340908526120432420293/161244532193255858557676052195741395698331976466432 | 0.55046588 | True |
| 141 | quartic-64 | mobius_zeta | 120 | reflection | 1 | 113554927011133425965/650370817019139406079983616 … 113554927042659849005/650370817019139406079983616 | 4.246409 | False |
| 141 | quartic-64 | mobius_zeta | 120 | reflection | 2 | 2109884711235632313695678709510959598781893/161244532193255858557676052195741395698331976466432 … 2109884712212652873952702882094647980180933/161244532193255858557676052195741395698331976466432 | 0.31823696 | True |
| 141 | quartic-64 | mobius_zeta | 120 | same q | 1 | 50231190675204066605/650370817019139406079983616 … 50231190706730489645/650370817019139406079983616 | 1.8784054 | False |
| 141 | quartic-64 | mobius_zeta | 120 | same q | 2 | 940014925861459085823949323203468334843333/161244532193255858557676052195741395698331976466432 … 940014926838479646080973495787156716242373/161244532193255858557676052195741395698331976466432 | 0.14178381 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 2 | 1 | 16648528563019865645/650370817019139406079983616 … 16648528594546288685/650370817019139406079983616 | 0.62257503 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 2 | 2 | 314971497563284222718102938453466462930373/161244532193255858557676052195741395698331976466432 … 314971498540304782975127111037154844329413/161244532193255858557676052195741395698331976466432 | 0.047507606 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 4 | 1 | 10222092411804066605/650370817019139406079983616 … 10222092443330489645/650370817019139406079983616 | 0.38225718 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 4 | 2 | 196545058275072641955960726195501904020933/161244532193255858557676052195741395698331976466432 … 196545059252093202212984898779190285419973/161244532193255858557676052195741395698331976466432 | 0.029645175 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 8 | 1 | 7044839510914073645/650370817019139406079983616 … 7044839542440496685/650370817019139406079983616 | 0.26344317 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 8 | 2 | 132547987525725647240595493020629577876933/161244532193255858557676052195741395698331976466432 … 132547988502746207497619665604317959275973/161244532193255858557676052195741395698331976466432 | 0.019992405 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 16 | 1 | 4941909956269829165/650370817019139406079983616 … 4941909987796252205/650370817019139406079983616 | 0.18480371 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 16 | 2 | 91111973543807473424872113488149962409413/161244532193255858557676052195741395698331976466432 … 91111974520828033681896286071838343808453/161244532193255858557676052195741395698331976466432 | 0.013742551 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 32 | 1 | 4137418850607825965/650370817019139406079983616 … 4137418882134249005/650370817019139406079983616 | 0.1547196 | True |
| 141 | quartic-64 | mobius_zeta | 120 | 32 | 2 | 80048045337840784944521777308456772552133/161244532193255858557676052195741395698331976466432 … 80048046314861345201545949892145153951173/161244532193255858557676052195741395698331976466432 | 0.012073763 | True |
| 142 | quartic-64 | mobius_zeta | 720 | unsigned | 1 | 196330019450763541805/650370817019139406079983616 … 196330019482289964845/650370817019139406079983616 | 7.3418001 | False |
| 142 | quartic-64 | mobius_zeta | 720 | unsigned | 2 | 3649543218743339937127316735942432051021253/161244532193255858557676052195741395698331976466432 … 3649543219720360497384340908526120432420293/161244532193255858557676052195741395698331976466432 | 0.55046588 | True |
| 142 | quartic-64 | mobius_zeta | 720 | reflection | 1 | 107385769772615456045/650370817019139406079983616 … 107385769804141879085/650370817019139406079983616 | 4.0157122 | False |
| 142 | quartic-64 | mobius_zeta | 720 | reflection | 2 | 2005045126979563907839173502561580834473413/161244532193255858557676052195741395698331976466432 … 2005045127956584468096197675145269215872453/161244532193255858557676052195741395698331976466432 | 0.30242385 | True |
| 142 | quartic-64 | mobius_zeta | 720 | same q | 1 | 44029681719478411565/650370817019139406079983616 … 44029681751004834605/650370817019139406079983616 | 1.6464987 | False |
| 142 | quartic-64 | mobius_zeta | 720 | same q | 2 | 858108856288768056805512883868777689236933/161244532193255858557676052195741395698331976466432 … 858108857265788617062537056452466070635973/161244532193255858557676052195741395698331976466432 | 0.1294298 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 2 | 1 | 9079198399514704685/650370817019139406079983616 … 9079198431041127725/650370817019139406079983616 | 0.33951843 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 2 | 2 | 194177444404748744933876172808436638664133/161244532193255858557676052195741395698331976466432 … 194177445381769305190900345392125020063173/161244532193255858557676052195741395698331976466432 | 0.029288065 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 4 | 1 | 6137934888946142765/650370817019139406079983616 … 6137934920472565805/650370817019139406079983616 | 0.2295293 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 4 | 2 | 133900771164190407089551066771698908513733/161244532193255858557676052195741395698331976466432 … 133900772141210967346575239355387289912773/161244532193255858557676052195741395698331976466432 | 0.020196447 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 8 | 1 | 4474472761592076845/650370817019139406079983616 … 4474472793118499885/650370817019139406079983616 | 0.1673238 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 8 | 2 | 101611814179708553048796624872421432346053/161244532193255858557676052195741395698331976466432 … 101611815156729113305820797456109813745093/161244532193255858557676052195741395698331976466432 | 0.015326257 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 16 | 1 | 4038225075700125485/650370817019139406079983616 … 4038225107226548525/650370817019139406079983616 | 0.15101023 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 16 | 2 | 94426584905480196259857979706218093594053/161244532193255858557676052195741395698331976466432 … 94426585882500756516882152289906474993093/161244532193255858557676052195741395698331976466432 | 0.014242498 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 32 | 1 | 3265939072082547245/650370817019139406079983616 … 3265939103608970285/650370817019139406079983616 | 0.12213044 | True |
| 142 | quartic-64 | mobius_zeta | 720 | 32 | 2 | 76232908613643381248306385999994338002373/161244532193255858557676052195741395698331976466432 … 76232909590663941505330558583682719401413/161244532193255858557676052195741395698331976466432 | 0.01149832 | True |
| 143 | quartic-64 | mobius_zeta | 900 | unsigned | 1 | 196330019450763541805/650370817019139406079983616 … 196330019482289964845/650370817019139406079983616 | 7.3418001 | False |
| 143 | quartic-64 | mobius_zeta | 900 | unsigned | 2 | 3649543218743339937127316735942432051021253/161244532193255858557676052195741395698331976466432 … 3649543219720360497384340908526120432420293/161244532193255858557676052195741395698331976466432 | 0.55046588 | True |
| 143 | quartic-64 | mobius_zeta | 900 | reflection | 1 | 104810068744319621165/650370817019139406079983616 … 104810068775846044205/650370817019139406079983616 | 3.9193933 | False |
| 143 | quartic-64 | mobius_zeta | 900 | reflection | 2 | 1964785378227994608748163810404904201733573/161244532193255858557676052195741395698331976466432 … 1964785379205015169005187982988592583132613/161244532193255858557676052195741395698331976466432 | 0.29635142 | True |
| 143 | quartic-64 | mobius_zeta | 900 | same q | 1 | 44318168257815983405/650370817019139406079983616 … 44318168289342406445/650370817019139406079983616 | 1.6572867 | False |
| 143 | quartic-64 | mobius_zeta | 900 | same q | 2 | 880343350789406353072090871824492806129093/161244532193255858557676052195741395698331976466432 … 880343351766426913329115044408181187528133/161244532193255858557676052195741395698331976466432 | 0.13278346 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 2 | 1 | 6454667178269922605/650370817019139406079983616 … 6454667209796345645/650370817019139406079983616 | 0.24137356 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 2 | 2 | 130543507024835647990529748140185852954053/161244532193255858557676052195741395698331976466432 … 130543508001856208247553920723874234353093/161244532193255858557676052195741395698331976466432 | 0.019690066 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 4 | 1 | 4567682219959393325/650370817019139406079983616 … 4567682251485816365/650370817019139406079983616 | 0.17080938 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 4 | 2 | 96316214413119855960925448402587159741893/161244532193255858557676052195741395698331976466432 … 96316215390140416217949620986275541140933/161244532193255858557676052195741395698331976466432 | 0.014527514 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 8 | 1 | 3297803446214658605/650370817019139406079983616 … 3297803477741081645/650370817019139406079983616 | 0.12332202 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 8 | 2 | 71013173606634782125894398105231688320453/161244532193255858557676052195741395698331976466432 … 71013174583655342382918570688920069719493/161244532193255858557676052195741395698331976466432 | 0.01071102 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 16 | 1 | 2954852275171950125/650370817019139406079983616 … 2954852306698373165/650370817019139406079983616 | 0.11049729 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 16 | 2 | 65502719491252760722682252279183012644293/161244532193255858557676052195741395698331976466432 … 65502720468273320979706424862871394043333/161244532193255858557676052195741395698331976466432 | 0.00987987 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 32 | 1 | 2819472390263759405/650370817019139406079983616 … 2819472421790182445/650370817019139406079983616 | 0.10543473 | True |
| 143 | quartic-64 | mobius_zeta | 900 | 32 | 2 | 64594981411733471036878959210429998024133/161244532193255858557676052195741395698331976466432 … 64594982388754031293903131794118379423173/161244532193255858557676052195741395698331976466432 | 0.0097429546 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | unsigned | 1 | 7222460422586348045677885537/942964003850496155454264594923520 … 7222460422589437855734126557/942964003850496155454264594923520 | 0.96892657 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | unsigned | 2 | 327126124696344082994078929705990193455853/633451774641493725596745775475615247762456576000 … 2944135122269431831865789322821645086904057/5701065971773443530370711979280537229862109184000 | 0.065328469 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | reflection | 1 | 1282884893867779243962506179/235741000962624038863566148730880 … 641442446934275848238283217/117870500481312019431783074365440 | 0.68841984 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | reflection | 2 | 241277661758852679546993067577301748632907/712633246471680441296338997410067153732763648000 … 482555323518289130323755874021536833716159/1425266492943360882592677994820134307465527296000 | 0.042830372 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | same q | 1 | 4323253230688369783687039481/942964003850496155454264594923520 … 480361470076828843749253389/104773778205610683939362732769280 | 0.57998448 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | same q | 2 | 1556427164804665357057913623991470587444461/5701065971773443530370711979280537229862109184000 … 1556427164807000441976992579459203933245841/5701065971773443530370711979280537229862109184000 | 0.03453612 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 2 | 1 | 553320236647739218236578257/157160667308416025909044099153920 … 1659960709944762559737855281/471482001925248077727132297461760 | 0.44538286 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 2 | 2 | 43265791706938512389102253255198167501237/237544415490560147098779665803355717910921216000 … 259594750242214845564383258398122341457767/1425266492943360882592677994820134307465527296000 | 0.023040964 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 4 | 1 | 2671498358984947677636581381/942964003850496155454264594923520 … 890499452996012495897607467/314321334616832051818088198307840 | 0.3583939 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 4 | 2 | 78479449202634210197609054998688575991161/633451774641493725596745775475615247762456576000 … 706315042826042976697560450455930529721829/5701065971773443530370711979280537229862109184000 | 0.015672678 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 8 | 1 | 786830624295461077382129881/314321334616832051818088198307840 … 2360491872889473042202630663/942964003850496155454264594923520 | 0.31667094 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 8 | 2 | 189488513582718518693818506712049359088423/1900355323924481176790237326426845743287369728000 … 568465540750490641000534475603881423066649/5701065971773443530370711979280537229862109184000 | 0.012613886 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 16 | 1 | 20443132689446060472001583/8419321462950858530841648168960 … 27257510252631530749052599/11225761950601144707788864225280 | 0.3071646 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 16 | 2 | 27157539556525551914891484396210293654707/285053298588672176518535598964026861493105459200 … 3394692444580288270105679021199620118097/35631662323584022064816949870503357686638182400 | 0.012052168 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 32 | 1 | 1863645457292812927410737533/942964003850496155454264594923520 … 1863645457295902737466978553/942964003850496155454264594923520 | 0.25001668 | True |
| 144 | factorial-5040 | invL_chi_neg4 | 12 | 32 | 2 | 300145912496801408174883303095739213464639/5701065971773443530370711979280537229862109184000 … 300145912499136493093962258563472559266019/5701065971773443530370711979280537229862109184000 | 0.0066600452 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | unsigned | 1 | 7222460422586348045677885537/942964003850496155454264594923520 … 7222460422589437855734126557/942964003850496155454264594923520 | 0.96892657 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | unsigned | 2 | 327126124696344082994078929705990193455853/633451774641493725596745775475615247762456576000 … 2944135122269431831865789322821645086904057/5701065971773443530370711979280537229862109184000 | 0.065328469 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | reflection | 1 | 2499191343061549003530584953/471482001925248077727132297461760 … 277687927007010434284300607/52386889102805341969681366384640 | 0.67055623 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | reflection | 2 | 945479362199844024345997375479191312427647/2850532985886721765185355989640268614931054592000 … 105053262466779062978392983690339776147593/316725887320746862798372887737807623881228288000 | 0.041959161 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | same q | 1 | 112166719265055067591369549/26193444551402670984840683192320 … 252375118346567015209096549/58935250240656009715891537182720 | 0.54171669 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | same q | 2 | 102876288237440036978386916092127883889207/407218997983817395026479427091466944990150656000 … 102876288237606828758321127196965980017877/407218997983817395026479427091466944990150656000 | 0.031958624 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 2 | 1 | 1407812684205917786539970347/471482001925248077727132297461760 … 156423631578606965729787873/52386889102805341969681366384640 | 0.37772921 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 2 | 2 | 97138816790229958633017129781573110167323/712633246471680441296338997410067153732763648000 … 194277633581043688495803998430079556784991/1425266492943360882592677994820134307465527296000 | 0.017243584 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 4 | 1 | 244303451799341673808026511/94296400385049615545426459492352 … 244303451799650654813650613/94296400385049615545426459492352 | 0.32774442 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 4 | 2 | 34252266478504046836711901225196700091251/316725887320746862798372887737807623881228288000 … 308270398307703963989946588760636973721949/2850532985886721765185355989640268614931054592000 | 0.013680645 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 8 | 1 | 767758876987157113379113591/314321334616832051818088198307840 … 2303276630964561150193581793/942964003850496155454264594923520 | 0.30899525 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 8 | 2 | 184013324242650723901910797267916354281961/1900355323924481176790237326426845743287369728000 … 552039972730287256624811347271482408647263/5701065971773443530370711979280537229862109184000 | 0.012249413 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 16 | 1 | 1877133079304516012546365013/942964003850496155454264594923520 … 625711026435868607534202011/314321334616832051818088198307840 | 0.25182611 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 16 | 2 | 8876330397334233987586711058848648877153/162887599193526958010591770836586777996060262400 … 422682399876235747598114071465899396601/7756552342548902762409131944599370380764774400 | 0.0068936027 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 32 | 1 | 61239445813793103524322919/31432133461683205181808819830784 … 183718337441688291578592859/94296400385049615545426459492352 | 0.24646667 | True |
| 145 | factorial-5040 | invL_chi_neg4 | 24 | 32 | 2 | 14719271370193445687449862602537195876253/285053298588672176518535598964026861493105459200 … 817737298350566662966878354217992398129/15836294366037343139918644386890381194061414400 | 0.0065322238 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | unsigned | 1 | 7222460422586348045677885537/942964003850496155454264594923520 … 7222460422589437855734126557/942964003850496155454264594923520 | 0.96892657 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | unsigned | 2 | 327126124696344082994078929705990193455853/633451774641493725596745775475615247762456576000 … 2944135122269431831865789322821645086904057/5701065971773443530370711979280537229862109184000 | 0.065328469 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | reflection | 1 | 1179084345364268887866735223/235741000962624038863566148730880 … 589542172682520670190397739/117870500481312019431783074365440 | 0.63271854 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | reflection | 2 | 2723813768857671428604906646236725341843/9049311066307053222810653935365932110892236800 … 24514323919752401213431002037098147302321/81443799596763479005295885418293388998030131200 | 0.038076998 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | same q | 1 | 635573785159170942825394489/157160667308416025909044099153920 … 1906721355479057733504303977/471482001925248077727132297461760 | 0.51159103 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | same q | 2 | 132479582552532303718028418932452646161/554039453039207340172080853185669312911769600 … 19474498635255607002537019804038158211401/81443799596763479005295885418293388998030131200 | 0.030248864 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 2 | 1 | 274650162179584877188048573/117870500481312019431783074365440 … 183100108119980735630052467/78580333654208012954522049576960 | 0.29476475 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 2 | 2 | 247519749314006051429504472565401064594859/2850532985886721765185355989640268614931054592000 … 82506583105057864629681316766422579165183/950177661962240588395118663213422871643684864000 | 0.010984609 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 4 | 1 | 1983976994874702882725254513/942964003850496155454264594923520 … 1983976994877792692781495533/942964003850496155454264594923520 | 0.26615972 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 4 | 2 | 130086965571689783876252838956894552584379/1900355323924481176790237326426845743287369728000 … 390260896717404436547837472338417003554517/5701065971773443530370711979280537229862109184000 | 0.0086596389 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 8 | 1 | 40818625271627938296332875/20954755641122136787872546553856 … 367367627445269406678244079/188592800770099231090852918984704 | 0.24642036 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 8 | 2 | 46457264389283105008105142052376365475979/814437995967634790052958854182933889980301312000 … 46457264389616688567973564262052557733319/814437995967634790052958854182933889980301312000 | 0.0072159982 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 16 | 1 | 181387251600748015544904557/94296400385049615545426459492352 … 60462417200352332183509553/31432133461683205181808819830784 | 0.24333941 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 16 | 2 | 15990854364946094710945871870753944329997/285053298588672176518535598964026861493105459200 … 7995427182531424478449909822070305810033/142526649294336088259267799482013430746552729600 | 0.007096536 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 32 | 1 | 28487289455176671484276327/14967682600801526277051818967040 … 256385605097031444795092803/134709143407213736493466370703360 | 0.24076723 | True |
| 146 | factorial-5040 | invL_chi_neg4 | 120 | 32 | 2 | 316240316735501087272028421587310198836239/5701065971773443530370711979280537229862109184000 … 105413438912612057397035792351681181545873/1900355323924481176790237326426845743287369728000 | 0.0070171697 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | unsigned | 1 | 7222460422586348045677885537/942964003850496155454264594923520 … 7222460422589437855734126557/942964003850496155454264594923520 | 0.96892657 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | unsigned | 2 | 327126124696344082994078929705990193455853/633451774641493725596745775475615247762456576000 … 2944135122269431831865789322821645086904057/5701065971773443530370711979280537229862109184000 | 0.065328469 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | reflection | 1 | 4797178324147075894128760021/942964003850496155454264594923520 … 4797178324150165704185001041/942964003850496155454264594923520 | 0.64356373 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | reflection | 2 | 1816661539754141655199717214127907036769689/5701065971773443530370711979280537229862109184000 … 605553846585492246706265389865213460857023/1900355323924481176790237326426845743287369728000 | 0.040310554 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | same q | 1 | 36110789090243489418716653/7366906280082001214486442147840 … 128393916765396012656999239/26193444551402670984840683192320 | 0.62008703 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | same q | 2 | 49344082532099775685810798473328347940921/158362943660373431399186443868903811940614144000 … 222048371394740876201033462563444233959317/712633246471680441296338997410067153732763648000 | 0.039416887 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 2 | 1 | 114274050234299705654054447/31432133461683205181808819830784 … 342822150703208097967787443/94296400385049615545426459492352 | 0.45991182 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 2 | 2 | 28049184066952952925190333087276199445863/118772207745280073549389832901677858955460608000 … 336590208804019206332053735914247729800701/1425266492943360882592677994820134307465527296000 | 0.029874883 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 4 | 1 | 478239104842638262732234199/134709143407213736493466370703360 … 53137678315897740463204451/14967682600801526277051818967040 | 0.44910596 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 4 | 2 | 1321378817380481852068834106526002490882811/5701065971773443530370711979280537229862109184000 … 440459605794272312329304353997911945561397/1900355323924481176790237326426845743287369728000 | 0.029320548 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 8 | 1 | 1097147438408733986040386593/314321334616832051818088198307840 … 3291442315229291768177400799/942964003850496155454264594923520 | 0.44156226 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 8 | 2 | 1311113666602091487688849803234623050543091/5701065971773443530370711979280537229862109184000 … 1311113666604426572607928758702356396344471/5701065971773443530370711979280537229862109184000 | 0.029092771 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 16 | 1 | 202814701652166273678382841/58935250240656009715891537182720 … 90139867401048616358621291/26193444551402670984840683192320 | 0.43533653 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 16 | 2 | 383016018544323240709264803907324721869/1675798345612417263483454432475172613128192000 … 13296127500919619896040794064902571934691/58174142569116770718068489584495277855735808000 | 0.028913189 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 32 | 1 | 202814701652166273678382841/58935250240656009715891537182720 … 90139867401048616358621291/26193444551402670984840683192320 | 0.43533653 | True |
| 147 | factorial-5040 | invL_chi_neg4 | 720 | 32 | 2 | 383016018544323240709264803907324721869/1675798345612417263483454432475172613128192000 … 13296127500919619896040794064902571934691/58174142569116770718068489584495277855735808000 | 0.028913189 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | unsigned | 1 | 7222460422586348045677885537/942964003850496155454264594923520 … 7222460422589437855734126557/942964003850496155454264594923520 | 0.96892657 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | unsigned | 2 | 327126124696344082994078929705990193455853/633451774641493725596745775475615247762456576000 … 2944135122269431831865789322821645086904057/5701065971773443530370711979280537229862109184000 | 0.065328469 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | reflection | 1 | 5386134546599460512721914267/942964003850496155454264594923520 … 1795378182200850107592718429/314321334616832051818088198307840 | 0.72257494 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | reflection | 2 | 147810179196335261708395257963830082280777/380071064784896235358047465285369148657473945600 … 443430537589472802109001564985036916002607/1140213194354688706074142395856107445972421836800 | 0.049197196 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | same q | 1 | 2580707335230341454984892147/471482001925248077727132297461760 … 860235778410628786671004219/157160667308416025909044099153920 | 0.69242772 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | same q | 2 | 1075020896548449712848936414295658174320457/2850532985886721765185355989640268614931054592000 … 358340298849872418436158630676508282407049/950177661962240588395118663213422871643684864000 | 0.047708048 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 2 | 1 | 922718371661556879366993257/235741000962624038863566148730880 … 12815532939754574053903521/3274180568925333873105085399040 | 0.4951478 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 2 | 2 | 331778792171118766735058796412233009641/1187722077452800735493898329016778589554606080 … 79626910121185258262368058912322589603909/285053298588672176518535598964026861493105459200 | 0.035337401 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 4 | 1 | 64405046048519644015160801/16838642925901717061683296337920 … 128810092097149638389473067/33677285851803434123366592675840 | 0.4838532 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 4 | 2 | 112102958327459964027654538660562405437927/407218997983817395026479427091466944990150656000 … 112102958327626755807588749765400501566597/407218997983817395026479427091466944990150656000 | 0.034824898 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 8 | 1 | 128498171993349916397930821/33677285851803434123366592675840 … 64249085996730133378541143/16838642925901717061683296337920 | 0.48268153 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 8 | 2 | 49000301135028627735475882437932508740473/178158311617920110324084749352516788433190912000 … 392002409080812793113576798370393406374129/1425266492943360882592677994820134307465527296000 | 0.034793128 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 16 | 1 | 445876633266045448215966857/117870500481312019431783074365440 … 891753266532863348945993969/235741000962624038863566148730880 | 0.47853135 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 16 | 2 | 130248245944813760318613948945685010569331/475088830981120294197559331606711435821842432000 … 195372368917512526092805792851994184079169/712633246471680441296338997410067153732763648000 | 0.0346815 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 32 | 1 | 445876633266045448215966857/117870500481312019431783074365440 … 891753266532863348945993969/235741000962624038863566148730880 | 0.47853135 | True |
| 148 | factorial-5040 | invL_chi_neg4 | 900 | 32 | 2 | 130248245944813760318613948945685010569331/475088830981120294197559331606711435821842432000 … 195372368917512526092805792851994184079169/712633246471680441296338997410067153732763648000 | 0.0346815 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | reflection | 1 | 3735577807044203966732839919/942964003850496155454264594923520 … 177884657478405839167359053/44903047802404578831155456901120 | 0.50114509 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | reflection | 2 | 304961949440134085581421898335372724249499/1425266492943360882592677994820134307465527296000 … 203307966293714772857185678334602247230847/950177661962240588395118663213422871643684864000 | 0.02706764 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | same q | 1 | 569891237516495602603481969/157160667308416025909044099153920 … 427418428137661533925324001/117870500481312019431783074365440 | 0.45872132 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | same q | 2 | 1074356203244569379435566660669781711157833/5701065971773443530370711979280537229862109184000 … 153479457606617382036141876762272042506417/814437995967634790052958854182933889980301312000 | 0.023839275 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 2 | 1 | 87506209533937123697978849/29467625120328004857945768591360 … 200014193220593329579787383/67354571703606868246733185351680 | 0.37565965 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 2 | 2 | 249095620534464818902494609629990229064681/1900355323924481176790237326426845743287369728000 … 747286861605146751524910305556093273581129/5701065971773443530370711979280537229862109184000 | 0.016581816 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 4 | 1 | 2370489492657875278198833343/942964003850496155454264594923520 … 2370489492660193933980533537/942964003850496155454264594923520 | 0.31801216 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 4 | 2 | 7720225913762163053746196363389761805267/81443799596763479005295885418293388998030131200 … 938221899244971716284132330040635265201/9897683978773339462449152741806488246288384000 | 0.01199148 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 8 | 1 | 2118587425162971543787289737/942964003850496155454264594923520 … 2118587425165290199568989931/942964003850496155454264594923520 | 0.28421833 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 8 | 2 | 3408807785816361983492664314972191432553/45246555331535266114053269676829660554461184000 … 107377445253653476184375545088154676722191/1425266492943360882592677994820134307465527296000 | 0.0095305465 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 16 | 1 | 24862750301108275052792257/11787050048131201943178307436544 … 331503337348496776667513459/157160667308416025909044099153920 | 0.26683626 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 16 | 2 | 372177243392504902652868645963083890264243/5701065971773443530370711979280537229862109184000 … 124059081131419065823431707543068825550443/1900355323924481176790237326426845743287369728000 | 0.0082583742 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 32 | 1 | 1890961534842155597490200183/942964003850496155454264594923520 … 90045787373546393012947637/44903047802404578831155456901120 | 0.25368126 | True |
| 149 | factorial-5040 | invL_chi_pos12 | 12 | 32 | 2 | 52664540962870345114353843181950032091967/950177661962240588395118663213422871643684864000 … 5642629388910256526849098852818263909623/101804749495954348756619856772866736247537664000 | 0.0070115542 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | reflection | 1 | 3749089973374586234356130143/942964003850496155454264594923520 … 3749089973376904890137830337/942964003850496155454264594923520 | 0.50295781 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | reflection | 2 | 20171800024902850784606159322978732289589/95017766196224058839511866321342287164368486400 … 605154000747961670946898018022423261881213/2850532985886721765185355989640268614931054592000 | 0.026855958 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | same q | 1 | 854643523373057384593823153/235741000962624038863566148730880 … 569762348915758032359498801/157160667308416025909044099153920 | 0.45861758 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | same q | 2 | 1087013343152447876368185365320891626884387/5701065971773443530370711979280537229862109184000 … 1087013343154200171185611841987014213271473/5701065971773443530370711979280537229862109184000 | 0.024120129 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 2 | 1 | 1251661810793811417263938277/471482001925248077727132297461760 … 625830905397485372577394187/235741000962624038863566148730880 | 0.33583248 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 2 | 2 | 837080141462094989808127256283851482239/7820392279524613896256120684884138861264896000 … 87175917589659934626793035213864330991331/814437995967634790052958854182933889980301312000 | 0.013540644 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 4 | 1 | 537475626678006668004043981/235741000962624038863566148730880 … 1074951253357172663898938059/471482001925248077727132297461760 | 0.2884194 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 4 | 2 | 149162559824658446431109762527321688205593/1900355323924481176790237326426845743287369728000 … 89497535895145526822151152849617530200773/1140213194354688706074142395856107445972421836800 | 0.0099294645 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 8 | 1 | 99762172965658524820163527/47148200192524807772713229746176 … 332540576552581525364161789/157160667308416025909044099153920 | 0.26767117 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 8 | 2 | 15079568301549189432869593932133209262303/228042638870937741214828479171221489194484367360 … 41887689726720225626574036107716979771629/633451774641493725596745775475615247762456576000 | 0.0083651486 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 16 | 1 | 632370824740848936112877351/314321334616832051818088198307840 … 271016067746409352017190321/134709143407213736493466370703360 | 0.25450644 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 16 | 2 | 53456714264741356563872878625243562724759/950177661962240588395118663213422871643684864000 … 8018507139755010855016593710439599068391/142526649294336088259267799482013430746552729600 | 0.0071170211 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 32 | 1 | 175753004354653777230055393/94296400385049615545426459492352 … 439382510887214107020563531/235741000962624038863566148730880 | 0.23578081 | True |
| 150 | factorial-5040 | invL_chi_pos12 | 24 | 32 | 2 | 254489734732691141284248332489647307389837/5701065971773443530370711979280537229862109184000 … 28276637192715937344630534350641099308547/633451774641493725596745775475615247762456576000 | 0.0056469639 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | reflection | 1 | 64503190892808502221263277/14967682600801526277051818967040 … 812740205249850859144257329/188592800770099231090852918984704 | 0.54516435 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | reflection | 2 | 47153542362798019949978812078319997164329/190035532392448117679023732642684574328736972800 … 50521652531631889047028244250561517904177/203609498991908697513239713545733472495075328000 | 0.031389206 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | same q | 1 | 1793286919071889867323343927/471482001925248077727132297461760 … 74720288294710383133924751/19645083413552003238630512394240 | 0.48115552 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | same q | 2 | 5031236007980880060562769747661649701173/23269657027646708287227395833798111142294323200 … 410884273985689303218435021614408921058157/1900355323924481176790237326426845743287369728000 | 0.027351775 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 2 | 1 | 2079665687072587288780238423/942964003850496155454264594923520 … 231073965230545104951326513/104773778205610683939362732769280 | 0.2789968 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 2 | 2 | 393887579552182939688378768690583839377/5278764788679114379972881462296793731353804800 … 30385613279864990691491110489425223779589/407218997983817395026479427091466944990150656000 | 0.0094393217 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 4 | 1 | 21310244169282212042026833/10477377820561068393936273276928 … 479480493809429434891028791/235741000962624038863566148730880 | 0.25729813 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 4 | 2 | 71342194677554646229869723222362505702311/1140213194354688706074142395856107445972421836800 … 39634552598836169551863899197548346099849/633451774641493725596745775475615247762456576000 | 0.0079151876 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 8 | 1 | 626962672670405612792851741/314321334616832051818088198307840 … 1880888018013535494160255417/942964003850496155454264594923520 | 0.25232985 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 8 | 2 | 6291527438388848702123903343040227343463/105575295773582287599457629245935874627076096000 … 42467810209343765591514657148786857866761/712633246471680441296338997410067153732763648000 | 0.0075386677 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 16 | 1 | 205388380261458819093937179/104773778205610683939362732769280 … 369699084471089605525426961/188592800770099231090852918984704 | 0.24798424 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 16 | 2 | 288211787122922444663304356199019446583/4948841989386669731224576370903244123144192000 … 166009989383679475534776547503696494425351/2850532985886721765185355989640268614931054592000 | 0.0073673103 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 32 | 1 | 891081385309313984036420191/471482001925248077727132297461760 … 18564195527301527331818131/9822541706776001619315256197120 | 0.2390854 | True |
| 151 | factorial-5040 | invL_chi_pos12 | 120 | 32 | 2 | 61160549946160032288030978207843945328777/1140213194354688706074142395856107445972421836800 … 305802749732552456257581367705342313030971/5701065971773443530370711979280537229862109184000 | 0.0067855668 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | reflection | 1 | 4135663733214655911088435823/942964003850496155454264594923520 … 1378554577738991522290045339/314321334616832051818088198307840 | 0.55481848 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | reflection | 2 | 248470251097307217790697808870340688606729/950177661962240588395118663213422871643684864000 … 74541075329279780078080666494408335901373/285053298588672176518535598964026861493105459200 | 0.033080373 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | same q | 1 | 127481977660713648755654917/29467625120328004857945768591360 … 226634626952508634220147641/52386889102805341969681366384640 | 0.54727356 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | same q | 2 | 1479912882933485045521033989650312271618913/5701065971773443530370711979280537229862109184000 … 493304294311745780112820155438811619335333/1900355323924481176790237326426845743287369728000 | 0.032838317 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 2 | 1 | 253293592013426398022508761/78580333654208012954522049576960 … 1519761552081717716025902663/471482001925248077727132297461760 | 0.40776613 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 2 | 2 | 1106909184024098868908332301101527253692317/5701065971773443530370711979280537229862109184000 … 1106909184025851163725758777767649840079403/5701065971773443530370711979280537229862109184000 | 0.024561605 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 4 | 1 | 1006471382954422672547954039/314321334616832051818088198307840 … 3019414148865586673425562311/942964003850496155454264594923520 | 0.40506842 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 4 | 2 | 45864428574863471181735846525764243235599/237544415490560147098779665803355717910921216000 … 550373142899237801589543396642232212020731/2850532985886721765185355989640268614931054592000 | 0.024424854 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 8 | 1 | 85478205714505649121479501/26941828681442747298693274140672 … 2991737200010016375033482729/942964003850496155454264594923520 | 0.40135543 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 8 | 2 | 1712081323431918063128884313800540571381/8907915580896005516204237467625839421659545600 … 547866023499089927609956218749234276035463/2850532985886721765185355989640268614931054592000 | 0.024313591 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 16 | 1 | 4939148245591600782526131/1637090284462666936552542699520 … 40642134135186867235953595/13470914340721373649346637070336 | 0.38166316 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 16 | 2 | 1048334732990537322081322739052484407122711/5701065971773443530370711979280537229862109184000 … 1048334732992289616898749215718606993509797/5701065971773443530370711979280537229862109184000 | 0.023261875 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 32 | 1 | 4939148245591600782526131/1637090284462666936552542699520 … 40642134135186867235953595/13470914340721373649346637070336 | 0.38166316 | True |
| 152 | factorial-5040 | invL_chi_pos12 | 720 | 32 | 2 | 1048334732990537322081322739052484407122711/5701065971773443530370711979280537229862109184000 … 1048334732992289616898749215718606993509797/5701065971773443530370711979280537229862109184000 | 0.023261875 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | reflection | 1 | 546876762312165310094409773/117870500481312019431783074365440 … 2187507049249820568268489189/471482001925248077727132297461760 | 0.58692844 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | reflection | 2 | 333733237460071079688158377758462208739753/1140213194354688706074142395856107445972421836800 … 185407354144678632584246485050937070009539/633451774641493725596745775475615247762456576000 | 0.037026632 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | same q | 1 | 546876762312165310094409773/117870500481312019431783074365440 … 2187507049249820568268489189/471482001925248077727132297461760 | 0.58692844 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | same q | 2 | 333733237460071079688158377758462208739753/1140213194354688706074142395856107445972421836800 … 185407354144678632584246485050937070009539/633451774641493725596745775475615247762456576000 | 0.037026632 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 2 | 1 | 350383288901853832063008543/104773778205610683939362732769280 … 3153449600119003144348777081/942964003850496155454264594923520 | 0.42304989 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 2 | 2 | 205175542364300554346547112497948984727411/950177661962240588395118663213422871643684864000 … 2747886728097222368073011499227268961499/12725593686994293594577482096608342030942208000 | 0.027316282 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 4 | 1 | 99576374382408089553877481/31432133461683205181808819830784 … 186705701967160083899876539/58935250240656009715891537182720 | 0.40075898 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 4 | 2 | 1132784312280374737520441257129511000512147/5701065971773443530370711979280537229862109184000 … 377594770760709010779289244598544528966411/1900355323924481176790237326426845743287369728000 | 0.025135757 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 8 | 1 | 198062741152484615459163677/62864266923366410363617639661568 … 2970941117289587887669155349/942964003850496155454264594923520 | 0.39856553 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 8 | 2 | 565061805294223400026693641374697309428209/2850532985886721765185355989640268614931054592000 … 70632725661887443429425859963469825327719/356316623235840220648169498705033576866381824000 | 0.025076718 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 16 | 1 | 20553325266202588362826771/6735457170360686824673318535168 … 479577589545113504429574689/157160667308416025909044099153920 | 0.38602535 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 16 | 2 | 6288396773123382302802194462422487902867/32577519838705391602118354167317355599212052480 … 366823145099448065935936835863352656462937/1900355323924481176790237326426845743287369728000 | 0.024418711 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 32 | 1 | 20553325266202588362826771/6735457170360686824673318535168 … 479577589545113504429574689/157160667308416025909044099153920 | 0.38602535 | True |
| 153 | factorial-5040 | invL_chi_pos12 | 900 | 32 | 2 | 6288396773123382302802194462422487902867/32577519838705391602118354167317355599212052480 … 366823145099448065935936835863352656462937/1900355323924481176790237326426845743287369728000 | 0.024418711 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | reflection | 1 | 501620791528636902602818439/117870500481312019431783074365440 … 2006483166115706938302123853/471482001925248077727132297461760 | 0.53835805 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | reflection | 2 | 1396591878626137332893006178913826004385637/5701065971773443530370711979280537229862109184000 … 199513125518269946815776093654278370110389/814437995967634790052958854182933889980301312000 | 0.030989478 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | same q | 1 | 424139788515509109632731607/117870500481312019431783074365440 … 339311830812639153284355305/94296400385049615545426459492352 | 0.45520256 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | same q | 2 | 220513937882180734008870861887353142368967/1140213194354688706074142395856107445972421836800 … 367523229804218654953926928700962766077307/1900355323924481176790237326426845743287369728000 | 0.024465314 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 2 | 1 | 2398323738886206626675918621/942964003850496155454264594923520 … 159888249259235018830507921/62864266923366410363617639661568 | 0.32174626 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 2 | 2 | 17875362693503693679095298803198851022159/178158311617920110324084749352516788433190912000 … 95335267698978415424746006394747636516029/950177661962240588395118663213422871643684864000 | 0.012692571 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 4 | 1 | 430339004578762486870928353/188592800770099231090852918984704 … 717231674298710363378780653/314321334616832051818088198307840 | 0.28865987 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 4 | 2 | 2737989892345259767305562321244751685439/33934916498651449585539952257622245415845888000 … 229991150957877967862380473317620434770419/2850532985886721765185355989640268614931054592000 | 0.010206712 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 8 | 1 | 279157691481376122444698003/134709143407213736493466370703360 … 43424529786043366953213027/20954755641122136787872546553856 | 0.2621521 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 8 | 2 | 29120657127527123575504931248581293120971/475088830981120294197559331606711435821842432000 … 174723942766038888861742825824549051919369/2850532985886721765185355989640268614931054592000 | 0.0077540244 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 16 | 1 | 229612540635052912869029623/117870500481312019431783074365440 … 306150054180456993122322863/157160667308416025909044099153920 | 0.2464287 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 16 | 2 | 299603797111436844026432194205010645427361/5701065971773443530370711979280537229862109184000 … 299603797113189138843858670871133231814447/5701065971773443530370711979280537229862109184000 | 0.006648016 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 32 | 1 | 257303988374053901552962483/134709143407213736493466370703360 … 360225583724139193330487515/188592800770099231090852918984704 | 0.24162967 | True |
| 154 | factorial-5040 | invL_chi_pos12 | 30 | 32 | 2 | 418790563480190745158349978336250694111/8483729124662862396384988064405561353961472000 … 140713629330220237781918831054041526414839/2850532985886721765185355989640268614931054592000 | 0.0062446903 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | reflection | 1 | 290177403635043354301623109/67354571703606868246733185351680 … 11284676808035904488901177/2619344455140267098484068319232 | 0.54500103 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | reflection | 2 | 157299873415449133480893432057398072956127/633451774641493725596745775475615247762456576000 … 1415698860740794496145467365182705242992229/5701065971773443530370711979280537229862109184000 | 0.031413449 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | same q | 1 | 3655748647723332353037719011/942964003850496155454264594923520 … 731149729545130201763883841/188592800770099231090852918984704 | 0.49043564 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | same q | 2 | 5637401377464629104234639035903111095753/25451187373988587189154964193216684061884416000 … 7794925361443390210901145806842095505159/35191765257860762533152543081978624875692032000 | 0.028020232 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 2 | 1 | 417730545326836393947808735/188592800770099231090852918984704 … 696217575545500208506914623/314321334616832051818088198307840 | 0.28020245 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 2 | 2 | 23477776583844427994781421418738042166343/285053298588672176518535598964026861493105459200 … 234777765839320427356527452520441714856973/2850532985886721765185355989640268614931054592000 | 0.010419136 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 4 | 1 | 123098309463873175241732273/58935250240656009715891537182720 … 109420719523571636647189809/52386889102805341969681366384640 | 0.26422735 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 4 | 2 | 27317168469332876877092224254089527737821/380071064784896235358047465285369148657473945600 … 409757527041745447973809840477465502454401/5701065971773443530370711979280537229862109184000 | 0.0090922566 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 8 | 1 | 123098309463873175241732273/58935250240656009715891537182720 … 109420719523571636647189809/52386889102805341969681366384640 | 0.26422735 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 8 | 2 | 27317168469332876877092224254089527737821/380071064784896235358047465285369148657473945600 … 409757527041745447973809840477465502454401/5701065971773443530370711979280537229862109184000 | 0.0090922566 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 16 | 1 | 963969696213363492599749517/471482001925248077727132297461760 … 481984848107261410245299807/235741000962624038863566148730880 | 0.25864201 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 16 | 2 | 44347819077676091979467384335717319655493/633451774641493725596745775475615247762456576000 … 399130371700837122632632935687578463286523/5701065971773443530370711979280537229862109184000 | 0.0088564469 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 32 | 1 | 963969696213363492599749517/471482001925248077727132297461760 … 481984848107261410245299807/235741000962624038863566148730880 | 0.25864201 | True |
| 155 | factorial-5040 | invL_chi_pos12 | 210 | 32 | 2 | 44347819077676091979467384335717319655493/633451774641493725596745775475615247762456576000 … 399130371700837122632632935687578463286523/5701065971773443530370711979280537229862109184000 | 0.0088564469 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | unsigned | 1 | 5809500864051898719728230631/942964003850496155454264594923520 … 387300057603614491700662055/62864266923366410363617639661568 | 0.77937149 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | unsigned | 2 | 281306665149493004353776256128996944592889/712633246471680441296338997410067153732763648000 … 1125226660598848164823818262849049071565099/2850532985886721765185355989640268614931054592000 | 0.049936115 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | reflection | 1 | 189715779013443374612238599/44903047802404578831155456901120 … 3984031359284629522638710773/942964003850496155454264594923520 | 0.53447629 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | reflection | 2 | 347531416153551053882049604750828896582667/1425266492943360882592677994820134307465527296000 … 77229203589775361685868049759413231817653/316725887320746862798372887737807623881228288000 | 0.030845997 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | same q | 1 | 778140667194684760952085971/188592800770099231090852918984704 … 555814762282248922934590007/134709143407213736493466370703360 | 0.5219559 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | same q | 2 | 85379601975158855263047785204226180291583/356316623235840220648169498705033576866381824000 … 75892979533571887723677279996318970614023/316725887320746862798372887737807623881228288000 | 0.030312297 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 2 | 1 | 124455237507624806193699973/44903047802404578831155456901120 … 2613559987662439585849399627/942964003850496155454264594923520 | 0.3506212 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 2 | 2 | 46991773286662007758579179062908955374523/316725887320746862798372887737807623881228288000 … 1691703838323336868943703399596967566257/11402131943546887060741423958561074459724218368 | 0.018768911 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 4 | 1 | 634441258731728385566114183/235741000962624038863566148730880 … 140986946384957344335897607/52386889102805341969681366384640 | 0.34045295 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 4 | 2 | 10062200324151081599504964296767567726109/70383530515721525066305086163957249751384064000 … 23286806464513997267923673848694159205769/162887599193526958010591770836586777996060262400 | 0.018085175 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 8 | 1 | 802149889223308180974093659/314321334616832051818088198307840 … 343778523953177599814854453/134709143407213736493466370703360 | 0.32283639 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 8 | 2 | 123985936828368394452694552999638841854227/950177661962240588395118663213422871643684864000 … 415131484917389878087942965772296672719/3181398421748573398644370524152085507735552000 | 0.01650701 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 16 | 1 | 398349925580825181365568617/157160667308416025909044099153920 … 298762444185908717996888987/117870500481312019431783074365440 | 0.32064294 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 16 | 2 | 741254919278282429249113343617716669469633/5701065971773443530370711979280537229862109184000 … 247084973093344908022179940094613085285573/1900355323924481176790237326426845743287369728000 | 0.016447971 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 32 | 1 | 1166992446730567199970615023/471482001925248077727132297461760 … 7293702792073290799134157/2946762512032800485794576859136 | 0.3131149 | True |
| 156 | factorial-5040 | invL_chi_pos12 | 450 | 32 | 2 | 241224191138638529276079550195549293610453/1900355323924481176790237326426845743287369728000 … 20676359240504796647019003635793441920527/162887599193526958010591770836586777996060262400 | 0.01605783 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | unsigned | 1 | 2511140259576816557314759993/235741000962624038863566148730880 … 558031168795105319521406877/52386889102805341969681366384640 | 1.3475245 | False |
| 157 | factorial-5040 | mobius_zeta | 12 | unsigned | 2 | 360459378761741638488686100755512902826601/475088830981120294197559331606711435821842432000 … 2162756272572199182365191301003232272238539/2850532985886721765185355989640268614931054592000 | 0.095980348 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | reflection | 1 | 6667460012032186460691431521/942964003850496155454264594923520 … 444497334135787732187847689/62864266923366410363617639661568 | 0.89447069 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | reflection | 2 | 888564024337602752859718319297923062606457/1900355323924481176790237326426845743287369728000 … 2665692073016306961445304350834078898377237/5701065971773443530370711979280537229862109184000 | 0.059149997 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | same q | 1 | 5209671770772971818558199681/942964003850496155454264594923520 … 148847764879360038305270957/26941828681442747298693274140672 | 0.69890164 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | same q | 2 | 1939827826708327670195360041693396606712671/5701065971773443530370711979280537229862109184000 … 39588322994118905572683866012932781985113/116348285138233541436136979168990555711471616000 | 0.043043535 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 2 | 1 | 3599073718143890642919183071/942964003850496155454264594923520 … 719814743629704033009093377/188592800770099231090852918984704 | 0.48283244 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 2 | 2 | 230286665230898112505049251296212593117663/1140213194354688706074142395856107445972421836800 … 127937036239776585043488405491263630682909/633451774641493725596745775475615247762456576000 | 0.025549567 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 4 | 1 | 94351577923724402086172863/31432133461683205181808819830784 … 353818417214545198088933713/117870500481312019431783074365440 | 0.37973106 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 4 | 2 | 187950282733363424927014561509520442686487/1425266492943360882592677994820134307465527296000 … 125300188489492067095701273163065246883969/950177661962240588395118663213422871643684864000 | 0.016681985 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 8 | 1 | 86309752946082355807163501/33677285851803434123366592675840 … 1208336541247467742363430921/471482001925248077727132297461760 | 0.32420791 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 8 | 2 | 30502275443078039652413844595127520456401/316725887320746862798372887737807623881228288000 … 137260239494725854152399648913151269693271/1425266492943360882592677994820134307465527296000 | 0.012182867 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 16 | 1 | 2101372713048121604386489799/942964003850496155454264594923520 … 300196101864678732358967659/134709143407213736493466370703360 | 0.2819089 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 16 | 2 | 8725200118497524145006684765369012883999/116348285138233541436136979168990555711471616000 … 427534805809877385971476946443391341873817/5701065971773443530370711979280537229862109184000 | 0.009486723 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 32 | 1 | 1992838967779437746897581553/942964003850496155454264594923520 … 1992838967784067269023865367/942964003850496155454264594923520 | 0.26734859 | True |
| 157 | factorial-5040 | mobius_zeta | 12 | 32 | 2 | 2224244777561250213869965684827804695647/32577519838705391602118354167317355599212052480 … 389242836076717490293393387785175532296091/5701065971773443530370711979280537229862109184000 | 0.0086370488 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | unsigned | 1 | 2511140259576816557314759993/235741000962624038863566148730880 … 558031168795105319521406877/52386889102805341969681366384640 | 1.3475245 | False |
| 158 | factorial-5040 | mobius_zeta | 24 | unsigned | 2 | 360459378761741638488686100755512902826601/475088830981120294197559331606711435821842432000 … 2162756272572199182365191301003232272238539/2850532985886721765185355989640268614931054592000 | 0.095980348 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | reflection | 1 | 78353404523824769243814143/11787050048131201943178307436544 … 348237353439478392312856403/52386889102805341969681366384640 | 0.84091782 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | reflection | 2 | 27008683270199197845161150724684274971979/63345177464149372559674577547561524776245657600 … 43406812398596901945190231395748115322071/101804749495954348756619856772866736247537664000 | 0.053937482 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | same q | 1 | 264969517697983195874095653/52386889102805341969681366384640 … 74522676852630110122812587/14733812560164002428972884295680 | 0.63984402 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | same q | 2 | 433226455249598304971024880957162700592377/1425266492943360882592677994820134307465527296000 … 866452910500945961375124458384480256463687/2850532985886721765185355989640268614931054592000 | 0.038452068 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 2 | 1 | 503923629495777235568715779/157160667308416025909044099153920 … 377942722122411616942322311/117870500481312019431783074365440 | 0.40562216 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 2 | 2 | 86863339064806807100638285351974677534813/570106597177344353037071197928053722986210918400 … 24128705295876854829792562401668235719611/158362943660373431399186443868903811940614144000 | 0.019274418 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 4 | 1 | 8806179197655625801597135/3367728585180343412336659267584 … 136985009741566930365193423/52386889102805341969681366384640 | 0.33078914 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 4 | 2 | 3256790152875447253410664635033481603631/31672588732074686279837288773780762388122828800 … 293111113760539604240034513623168199605723/2850532985886721765185355989640268614931054592000 | 0.013007895 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 8 | 1 | 2115606848914386113696902397/942964003850496155454264594923520 … 302229549845573662260455173/134709143407213736493466370703360 | 0.28381847 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 8 | 2 | 438632685642130770691033806010211348768491/5701065971773443530370711979280537229862109184000 … 438632685645629473557183198950521059326357/5701065971773443530370711979280537229862109184000 | 0.0097329779 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 16 | 1 | 44608554312152611375704407/20954755641122136787872546553856 … 2007384944051497034032982129/942964003850496155454264594923520 | 0.2693 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 16 | 2 | 11443647721004962614261671437719331265249/162887599193526958010591770836586777996060262400 … 400527670238672394365307893260486304841581/5701065971773443530370711979280537229862109184000 | 0.008887452 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 32 | 1 | 397074149210743620926452607/188592800770099231090852918984704 … 661790248686115875586182283/314321334616832051818088198307840 | 0.2663467 | True |
| 158 | factorial-5040 | mobius_zeta | 24 | 32 | 2 | 131043581425090194756683737352825890800937/1900355323924481176790237326426845743287369728000 … 393130744278769287136200604998787382960677/5701065971773443530370711979280537229862109184000 | 0.008723319 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | unsigned | 1 | 2511140259576816557314759993/235741000962624038863566148730880 … 558031168795105319521406877/52386889102805341969681366384640 | 1.3475245 | False |
| 159 | factorial-5040 | mobius_zeta | 120 | unsigned | 2 | 360459378761741638488686100755512902826601/475088830981120294197559331606711435821842432000 … 2162756272572199182365191301003232272238539/2850532985886721765185355989640268614931054592000 | 0.095980348 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | reflection | 1 | 6656136543774611095411257803/942964003850496155454264594923520 … 6656136543779240617537541617/942964003850496155454264594923520 | 0.8929516 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | reflection | 2 | 893188656150230084565176175800822886020417/1900355323924481176790237326426845743287369728000 … 382795138350598422365953988620396909802731/814437995967634790052958854182933889980301312000 | 0.05945785 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | same q | 1 | 1187611590207146387265514949/235741000962624038863566148730880 … 475044636083321507118834361/94296400385049615545426459492352 | 0.63729442 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | same q | 2 | 313393405169770343533200714329114202029021/950177661962240588395118663213422871643684864000 … 235045053877765095508169209864374365341499/712633246471680441296338997410067153732763648000 | 0.041723991 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 2 | 1 | 1243060325098826779755543547/471482001925248077727132297461760 … 621530162550570770409342727/235741000962624038863566148730880 | 0.33352462 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 2 | 2 | 332115364643340412601511746284637541309757/2850532985886721765185355989640268614931054592000 … 1581501736405189352545649727403773317089/13573966599460579834215980903048898166338355200 | 0.014738854 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 4 | 1 | 213130938139036059468551923/94296400385049615545426459492352 … 177609115116249176400983587/78580333654208012954522049576960 | 0.28592504 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 4 | 2 | 659300121294938943834691734832075868831/7423262984080004596836864556354866184716288000 … 253171246579005905865596322645671988910037/2850532985886721765185355989640268614931054592000 | 0.011235415 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 8 | 1 | 131695654664697674102162491/58935250240656009715891537182720 … 70237682487993076925362789/31432133461683205181808819830784 | 0.28268133 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 8 | 2 | 123305805964858196185558863300198698484077/1425266492943360882592677994820134307465527296000 … 11743410091974559228771067765264392964147/135739665994605798342159809030488981663383552000 | 0.010944307 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 16 | 1 | 1960233861283517229651066823/942964003850496155454264594923520 … 217803762365349639086372293/104773778205610683939362732769280 | 0.26297447 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 16 | 2 | 12636144945645306168937793833465351896391/162887599193526958010591770836586777996060262400 … 49140563677898268753219130790177447436839/633451774641493725596745775475615247762456576000 | 0.0098135782 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 32 | 1 | 136466607961984429018935169/67354571703606868246733185351680 … 95526625573620576419568809/47148200192524807772713229746176 | 0.2563068 | True |
| 159 | factorial-5040 | mobius_zeta | 120 | 32 | 2 | 14025470203903750582444980989710460406941/190035532392448117679023732642684574328736972800 … 26297756632538201271218676414476470172881/356316623235840220648169498705033576866381824000 | 0.0093364855 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | unsigned | 1 | 2511140259576816557314759993/235741000962624038863566148730880 … 558031168795105319521406877/52386889102805341969681366384640 | 1.3475245 | False |
| 160 | factorial-5040 | mobius_zeta | 720 | unsigned | 2 | 360459378761741638488686100755512902826601/475088830981120294197559331606711435821842432000 … 2162756272572199182365191301003232272238539/2850532985886721765185355989640268614931054592000 | 0.095980348 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | reflection | 1 | 1130237263574882012893107353/157160667308416025909044099153920 … 1695355895363480399871231983/235741000962624038863566148730880 | 0.90975944 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | reflection | 2 | 475430470973907446522299353649999871307497/950177661962240588395118663213422871643684864000 … 1819249251177897565050985659974686822961/3635883910569798169879280599030954865983488000 | 0.063296983 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | same q | 1 | 321071747312663479774162643/52386889102805341969681366384640 … 1444822862908143039515302847/235741000962624038863566148730880 | 0.77531876 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | same q | 2 | 15559538320934703201855011947898109447893/35191765257860762533152543081978624875692032000 … 630161301998730155391665332124950860279133/1425266492943360882592677994820134307465527296000 | 0.0559315 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 2 | 1 | 2241599888236829487626509363/471482001925248077727132297461760 … 224159988823914424868965127/47148200192524807772713229746176 | 0.60144205 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 2 | 2 | 1023788210904815569509352006882702409781571/2850532985886721765185355989640268614931054592000 … 42657842121106871705934445973035719377521/118772207745280073549389832901677858955460608000 | 0.045434407 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 4 | 1 | 31475563989937719861344345/6735457170360686824673318535168 … 734429826432651717119082019/157160667308416025909044099153920 | 0.59116301 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 4 | 2 | 72527422013240599057093378617384706429637/203609498991908697513239713545733472495075328000 … 338461302729039246077460665704513581764617/950177661962240588395118663213422871643684864000 | 0.045061435 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 8 | 1 | 1096525151603999894438936567/235741000962624038863566148730880 … 313292900458616364277287863/67354571703606868246733185351680 | 0.58841575 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 8 | 2 | 1013468052906054081097826600809674356430233/2850532985886721765185355989640268614931054592000 … 506734026453901716265450648639914605854583/1425266492943360882592677994820134307465527296000 | 0.044976412 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 16 | 1 | 25499445994678698865850771/5612880975300572353894432112640 … 2141953463555325465794606671/471482001925248077727132297461760 | 0.57470599 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 16 | 2 | 251099997158780362545695131420756956926783/712633246471680441296338997410067153732763648000 … 200879997727374160323171044430636536597213/570106597177344353037071197928053722986210918400 | 0.044573983 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 32 | 1 | 25499445994678698865850771/5612880975300572353894432112640 … 2141953463555325465794606671/471482001925248077727132297461760 | 0.57470599 | True |
| 160 | factorial-5040 | mobius_zeta | 720 | 32 | 2 | 251099997158780362545695131420756956926783/712633246471680441296338997410067153732763648000 … 200879997727374160323171044430636536597213/570106597177344353037071197928053722986210918400 | 0.044573983 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | unsigned | 1 | 2511140259576816557314759993/235741000962624038863566148730880 … 558031168795105319521406877/52386889102805341969681366384640 | 1.3475245 | False |
| 161 | factorial-5040 | mobius_zeta | 900 | unsigned | 2 | 360459378761741638488686100755512902826601/475088830981120294197559331606711435821842432000 … 2162756272572199182365191301003232272238539/2850532985886721765185355989640268614931054592000 | 0.095980348 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | reflection | 1 | 28185417198168338335943227/3683453140041000607243221073920 … 400859266818651340895986107/52386889102805341969681366384640 | 0.96798835 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | reflection | 2 | 4070957108653292986844948859936927443969/7271767821139596339758561198061909731966976000 … 531938395531280067425431549855143471104927/950177661962240588395118663213422871643684864000 | 0.07082023 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | same q | 1 | 6178947763598448683509106017/942964003850496155454264594923520 … 686549751511453133959487759/104773778205610683939362732769280 | 0.82893451 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | same q | 2 | 2831105941496413168197308440407116141765261/5701065971773443530370711979280537229862109184000 … 11650641734567538564047151577561423260589/23461176838573841688768362054652416583794688000 | 0.062820424 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 2 | 1 | 39252020767306935847809797/7858033365420801295452204957696 … 2355121246040730911931729727/471482001925248077727132297461760 | 0.63190088 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 2 | 2 | 382366535274740322801108509083171081501513/950177661962240588395118663213422871643684864000 … 71693725364123144989775013982479256236467/178158311617920110324084749352516788433190912000 | 0.050906809 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 4 | 1 | 4422188382735429316088126017/942964003850496155454264594923520 … 491354264748895426468267759/104773778205610683939362732769280 | 0.59325709 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 4 | 2 | 2113404746929057875970311026881591262502067/5701065971773443530370711979280537229862109184000 … 2113404746932556578836460419821900973059933/5701065971773443530370711979280537229862109184000 | 0.046895095 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 8 | 1 | 734266388290940780049029767/157160667308416025909044099153920 … 275349895609392137651278901/58935250240656009715891537182720 | 0.59103146 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 8 | 2 | 1055342690479973005235972712414437546632777/2850532985886721765185355989640268614931054592000 … 35178089682724078555634913629486413397057/95017766196224058839511866321342287164368486400 | 0.046834754 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 16 | 1 | 72739955476001549219083553/15716066730841602590904409915392 … 2182198664282361237635648497/471482001925248077727132297461760 | 0.58550415 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 16 | 2 | 1051994599580583451526389443149961659616919/2850532985886721765185355989640268614931054592000 … 29222072210620355637762892767225458747107/79181471830186715699593221934451905970307072000 | 0.04668617 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 32 | 1 | 72739955476001549219083553/15716066730841602590904409915392 … 2182198664282361237635648497/471482001925248077727132297461760 | 0.58550415 | True |
| 161 | factorial-5040 | mobius_zeta | 900 | 32 | 2 | 1051994599580583451526389443149961659616919/2850532985886721765185355989640268614931054592000 … 29222072210620355637762892767225458747107/79181471830186715699593221934451905970307072000 | 0.04668617 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | unsigned | 1 | 1213630412392273989301520699/1438306460091601657632506511360000 … 1213630412412990941189909699/1438306460091601657632506511360000 | 2.4152985 | False |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | unsigned | 2 | 14756191590070419122257666571413645957567141/234490086612503669241309932388307590709248000000000 … 14756191590492610077861908151069290436692141/234490086612503669241309932388307590709248000000000 | 0.18012981 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | reflection | 1 | 1485434154034574764123382773/2876612920183203315265013022720000 … 1485434154076008667900160773/2876612920183203315265013022720000 | 1.4781135 | False |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | reflection | 2 | 17931622876822814118755344793254794441212407/468980173225007338482619864776615181418496000000000 … 5977207625889065343321275984188694466487469/156326724408335779494206621592205060472832000000000 | 0.10944625 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | same q | 1 | 1098074738073423169740697273/2876612920183203315265013022720000 … 1098074738114857073517475273/2876612920183203315265013022720000 | 1.0926631 | False |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | same q | 2 | 13205776553804159519663347222042330845462407/468980173225007338482619864776615181418496000000000 … 13205776554648541430871830381353619803712407/468980173225007338482619864776615181418496000000000 | 0.080601895 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 2 | 1 | 730486198716570289487631523/2876612920183203315265013022720000 … 730486198758004193264409523/2876612920183203315265013022720000 | 0.72688613 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 2 | 2 | 8613826892105506180029278686486244716681157/468980173225007338482619864776615181418496000000000 … 8613826892949888091237761845797533674931157/468980173225007338482619864776615181418496000000000 | 0.052574778 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 4 | 1 | 239897255937567071349973199/1438306460091601657632506511360000 … 239897255958284023238362199/1438306460091601657632506511360000 | 0.47742993 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 4 | 2 | 153458446507122412872882742604282224299737/13027227034027981624517218466017088372736000000000 … 197303716967885313379723639038051751180019/16749291900893119231522138027736256479232000000000 | 0.033718994 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 8 | 1 | 329029442902372130525342773/2876612920183203315265013022720000 … 47004206134829433471731539/410944702883314759323573288960000 | 0.32740788 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 8 | 2 | 3681201728170878076777036930085994780743657/468980173225007338482619864776615181418496000000000 … 3681201729015259987985520089397283738993657/468980173225007338482619864776615181418496000000000 | 0.022468337 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 16 | 1 | 252020066855385342753695773/2876612920183203315265013022720000 … 36002866699545606647210539/410944702883314759323573288960000 | 0.25077803 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 16 | 2 | 2858162955861814478463463800166004028556157/468980173225007338482619864776615181418496000000000 … 2858162956706196389671946959477292986806157/468980173225007338482619864776615181418496000000000 | 0.017444892 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 32 | 1 | 95173446123631615174295699/1438306460091601657632506511360000 … 95173446144348567062684699/1438306460091601657632506511360000 | 0.1894088 | True |
| 162 | factorial-40320 | invL_chi_neg4 | 12 | 32 | 2 | 1000815531165337052300009141900038260348391/234490086612503669241309932388307590709248000000000 … 1000815531587528007904250721555682739473391/234490086612503669241309932388307590709248000000000 | 0.012217022 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | unsigned | 1 | 1213630412392273989301520699/1438306460091601657632506511360000 … 1213630412412990941189909699/1438306460091601657632506511360000 | 2.4152985 | False |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | unsigned | 2 | 14756191590070419122257666571413645957567141/234490086612503669241309932388307590709248000000000 … 14756191590492610077861908151069290436692141/234490086612503669241309932388307590709248000000000 | 0.18012981 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | reflection | 1 | 176009403892150207612624331/359576615022900414408126627840000 … 176009403897329445584721581/359576615022900414408126627840000 | 1.4011358 | False |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | reflection | 2 | 4246291685175697673104835309188847359416383/117245043306251834620654966194153795354624000000000 … 606613097912399021558136585573809942711269/16749291900893119231522138027736256479232000000000 | 0.10366953 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | same q | 1 | 69058586306145093079410707/205472351441657379661786644480000 … 483410104163732603444263949/1438306460091601657632506511360000 | 0.96205541 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | same q | 2 | 162582159492352442301287653967584299907681/6513613517013990812258609233008544186368000000000 … 1463239435536719719612649280622169818950379/58622521653125917310327483097076897677312000000000 | 0.071447443 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 2 | 1 | 555382948778782376943076273/2876612920183203315265013022720000 … 555382948820216280719854273/2876612920183203315265013022720000 | 0.55264584 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 2 | 2 | 720583563556109094909745778017820554339573/52108908136111926498068873864068353490944000000000 … 6485252072849363765396195161471673947306157/468980173225007338482619864776615181418496000000000 | 0.039582951 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 4 | 1 | 84920300525764529028449287/719153230045800828816253255680000 … 84920300536123004972643787/719153230045800828816253255680000 | 0.33800714 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 4 | 2 | 19407357415811595072839318847284491244467/2392755985841874175931734003962322354176000000000 … 316986837861954545457082471114920770180461/39081681102083944873551655398051265118208000000000 | 0.023216876 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 8 | 1 | 18167860172990734671213707/205472351441657379661786644480000 … 127175021231652094586884949/1438306460091601657632506511360000 | 0.25309652 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 8 | 2 | 722089135576951338369295187971665322978883/117245043306251834620654966194153795354624000000000 … 722089135788046816171415977799487562541383/117245043306251834620654966194153795354624000000000 | 0.01762918 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 16 | 1 | 11949188504959974664958353/179788307511450207204063313920000 … 853513464824970975071927/12842021965103586228861665280000 | 0.19024478 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 16 | 2 | 20563590623712469624312740985737939129559/4785511971683748351863468007924644708352000000000 … 1007615940984101967195565887956803496473391/234490086612503669241309932388307590709248000000000 | 0.012300035 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 32 | 1 | 19191259254139980137846539/410944702883314759323573288960000 … 134338814820413764741703773/2876612920183203315265013022720000 | 0.13367675 | True |
| 163 | factorial-40320 | invL_chi_neg4 | 24 | 32 | 2 | 195298555209909433952224087849735567798201/66997167603572476926088552110945025916928000000000 … 455696629104582649624683924753145977612469/156326724408335779494206621592205060472832000000000 | 0.0083440785 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | unsigned | 1 | 1213630412392273989301520699/1438306460091601657632506511360000 … 1213630412412990941189909699/1438306460091601657632506511360000 | 2.4152985 | False |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | unsigned | 2 | 14756191590070419122257666571413645957567141/234490086612503669241309932388307590709248000000000 … 14756191590492610077861908151069290436692141/234490086612503669241309932388307590709248000000000 | 0.18012981 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | reflection | 1 | 712094450612458170689311199/1438306460091601657632506511360000 … 712094450633175122577700199/1438306460091601657632506511360000 | 1.41717 | False |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | reflection | 2 | 2871992275036926294662896631883974115001547/78163362204167889747103310796102530236416000000000 … 8615976825532969839592931475307566824129641/234490086612503669241309932388307590709248000000000 | 0.1051758 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | same q | 1 | 182040909813932599974870037/719153230045800828816253255680000 … 182040909824291075919064537/719153230045800828816253255680000 | 0.72457501 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | same q | 2 | 384458604132801659063432274050310535910543/19540840551041972436775827699025632559104000000000 … 1153375812503952716091357217064842727512879/58622521653125917310327483097076897677312000000000 | 0.05631734 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 2 | 1 | 69785144232377721265846537/719153230045800828816253255680000 … 69785144242736197210041037/719153230045800828816253255680000 | 0.27776488 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 2 | 2 | 1590860343083962117397127992550070785879641/234490086612503669241309932388307590709248000000000 … 530286781168717691000456524068571755001547/78163362204167889747103310796102530236416000000000 | 0.019419738 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 4 | 1 | 92795892443629964610929699/1438306460091601657632506511360000 … 13256556066335273785616957/205472351441657379661786644480000 | 0.18467713 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 4 | 2 | 508550147926006629256933912603510742447633/117245043306251834620654966194153795354624000000000 … 508550148137102107059054702431332982010133/117245043306251834620654966194153795354624000000000 | 0.012415811 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 8 | 1 | 150593016599326434127463023/2876612920183203315265013022720000 … 21513288091537191129177289/410944702883314759323573288960000 | 0.14985085 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 8 | 2 | 1630442429055149843108212888764001081774907/468980173225007338482619864776615181418496000000000 … 1630442429899531754316696048075290040024907/468980173225007338482619864776615181418496000000000 | 0.0099514594 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 16 | 1 | 1770553167796890300801307/44947076877862551801015828480000 … 7082212673777180189253853/179788307511450207204063313920000 | 0.11275695 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 16 | 2 | 575030756631199919778738026744724058254641/234490086612503669241309932388307590709248000000000 … 191676919017796958460993202133456179126547/78163362204167889747103310796102530236416000000000 | 0.0070194386 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 32 | 1 | 48969016683399150548446199/1438306460091601657632506511360000 … 48969016704116102436835199/1438306460091601657632506511360000 | 0.097455363 | True |
| 164 | factorial-40320 | invL_chi_neg4 | 120 | 32 | 2 | 6892048922632514682104969850805562680403/3256806758506995406129304616504272093184000000000 … 15507110089116625397368731528551406003563/7327815206640739663790935387134612209664000000000 | 0.0060574823 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | unsigned | 1 | 1213630412392273989301520699/1438306460091601657632506511360000 … 1213630412412990941189909699/1438306460091601657632506511360000 | 2.4152985 | False |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | unsigned | 2 | 14756191590070419122257666571413645957567141/234490086612503669241309932388307590709248000000000 … 14756191590492610077861908151069290436692141/234490086612503669241309932388307590709248000000000 | 0.18012981 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | reflection | 1 | 1334449240928583940184649523/2876612920183203315265013022720000 … 1334449240970017843961427523/2876612920183203315265013022720000 | 1.3278726 | False |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | reflection | 2 | 16157666893707468920155789005888324466056157/468980173225007338482619864776615181418496000000000 … 5385888964850616943788090721733204474768719/156326724408335779494206621592205060472832000000000 | 0.098618856 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | same q | 1 | 849241519547373386384708773/2876612920183203315265013022720000 … 849241519588807290161486773/2876612920183203315265013022720000 | 0.84505618 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | same q | 2 | 1257163940627711989872739783186288349745823/52108908136111926498068873864068353490944000000000 … 11314475466493789820063141207987884105962407/468980173225007338482619864776615181418496000000000 | 0.069058276 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 2 | 1 | 40636244820061982629041037/719153230045800828816253255680000 … 40636244830420458573235537/719153230045800828816253255680000 | 0.16174391 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 2 | 2 | 83823083495778929310651700438821803566793/19540840551041972436775827699025632559104000000000 … 251469250592884526833015496230376530481629/58622521653125917310327483097076897677312000000000 | 0.012278807 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 4 | 1 | 5277884742721318365489541/102736175720828689830893322240000 … 36945193209407704502621287/719153230045800828816253255680000 | 0.14705246 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 4 | 2 | 11636426984316930466388310530216263891261/2894939340895107027670492992448241860608000000000 … 134650083735980331911670676086165979188163/33498583801786238463044276055472512958464000000000 | 0.011505778 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 8 | 1 | 7372549144002812620000603/179788307511450207204063313920000 … 1843137286648107901512307/44947076877862551801015828480000 | 0.11737944 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 8 | 2 | 754284139702446793872327953926589940692141/234490086612503669241309932388307590709248000000000 … 251428046708212583158856511194078139939047/78163362204167889747103310796102530236416000000000 | 0.0092075965 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 16 | 1 | 98223673474733311350654523/2876612920183203315265013022720000 … 98223673516167215127432523/2876612920183203315265013022720000 | 0.097739596 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 16 | 2 | 1284152703688463146939809496010357755493657/468980173225007338482619864776615181418496000000000 … 1284152704532845058148292655321646713743657/468980173225007338482619864776615181418496000000000 | 0.0078378686 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 32 | 1 | 46109584090171285865132699/1438306460091601657632506511360000 … 46109584110888237753521699/1438306460091601657632506511360000 | 0.091764682 | True |
| 165 | factorial-40320 | invL_chi_neg4 | 720 | 32 | 2 | 88801639129640128452532138052868671969413/33498583801786238463044276055472512958464000000000 … 621611474329671854771966546025725182910891/234490086612503669241309932388307590709248000000000 | 0.0075880525 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | unsigned | 1 | 1213630412392273989301520699/1438306460091601657632506511360000 … 1213630412412990941189909699/1438306460091601657632506511360000 | 2.4152985 | False |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | unsigned | 2 | 14756191590070419122257666571413645957567141/234490086612503669241309932388307590709248000000000 … 14756191590492610077861908151069290436692141/234490086612503669241309932388307590709248000000000 | 0.18012981 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | reflection | 1 | 82792027686238274885563603/179788307511450207204063313920000 … 20698006922206973467903057/44947076877862551801015828480000 | 1.318144 | False |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | reflection | 2 | 8136416090632984420247772935840916501410891/234490086612503669241309932388307590709248000000000 … 55349769326905954937768806227867761772353/1595170657227916117287822669308214902784000000000 | 0.099321771 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | same q | 1 | 111414781097227315612703831/359576615022900414408126627840000 … 111414781102406553584801081/359576615022900414408126627840000 | 0.88692554 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | same q | 2 | 854647795898553565879636351272274830313163/33498583801786238463044276055472512958464000000000 … 1994178190570688638920565346187189430439047/78163362204167889747103310796102530236416000000000 | 0.073029196 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 2 | 1 | 7397744978474052866819041/102736175720828689830893322240000 … 51784214859676846011927787/719153230045800828816253255680000 | 0.20611602 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 2 | 2 | 480132246508697133679193607113572666626547/78163362204167889747103310796102530236416000000000 … 205770962849754622377403200142337497000663/33498583801786238463044276055472512958464000000000 | 0.017583019 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 4 | 1 | 85386231513294606966390449/1438306460091601657632506511360000 … 85386231534011558854779449/1438306460091601657632506511360000 | 0.16993084 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 4 | 2 | 1216142972874192416124823940986511701285891/234490086612503669241309932388307590709248000000000 … 1216142973296383371729065520642156180410891/234490086612503669241309932388307590709248000000000 | 0.014845538 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 8 | 1 | 77441604174525183724406699/1438306460091601657632506511360000 … 77441604195242135612795699/1438306460091601657632506511360000 | 0.15411989 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 8 | 2 | 382676722022989677494632566983168505657797/78163362204167889747103310796102530236416000000000 … 1148030166491159988088139280605149996098391/234490086612503669241309932388307590709248000000000 | 0.01401408 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 16 | 1 | 37632858902726476510707787/719153230045800828816253255680000 … 37632858913084952454902287/719153230045800828816253255680000 | 0.14978957 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 16 | 2 | 282170410556177705376754743997078921919129/58622521653125917310327483097076897677312000000000 … 94056803553908481425938379636996680566793/19540840551041972436775827699025632559104000000000 | 0.013777892 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 32 | 1 | 3964829740354213011648239/89894153755725103602031656960000 … 7929659483298045009345103/179788307511450207204063313920000 | 0.12624927 | True |
| 166 | factorial-40320 | invL_chi_neg4 | 900 | 32 | 2 | 498207778899605676763264646681106847072633/117245043306251834620654966194153795354624000000000 … 166069259703567051521795145502976362211711/39081681102083944873551655398051265118208000000000 | 0.012163311 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | reflection | 1 | 994949897410628466389705773/2876612920183203315265013022720000 … 994949897441704884327044023/2876612920183203315265013022720000 | 0.99004646 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | reflection | 2 | 11912948353129787387184679889552118855306157/468980173225007338482619864776615181418496000000000 … 567283254941099714187860311853420196891067/22332389201190825642029517370315008638976000000000 | 0.072711075 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | same q | 1 | 837948677774841833329856023/2876612920183203315265013022720000 … 837948677805918251267194273/2876612920183203315265013022720000 | 0.833819 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | same q | 2 | 10049174884413625645056846455444296526462407/468980173225007338482619864776615181418496000000000 … 3255320662470661566510279596635569098111/151921014974087249265506920886496657408000000000 | 0.061335472 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 2 | 1 | 89091408291605115053821039/410944702883314759323573288960000 … 623639858072312223314085523/2876612920183203315265013022720000 | 0.62056636 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 2 | 2 | 2479674866815952304272354260311635197643719/156326724408335779494206621592205060472832000000000 … 7439024601081163523577449440304610872337407/468980173225007338482619864776615181418496000000000 | 0.045404333 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 4 | 1 | 420229293759890167437087523/2876612920183203315265013022720000 … 420229293790966585374425773/2876612920183203315265013022720000 | 0.41815827 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 4 | 2 | 4857577495674852211452389932161377004743657/468980173225007338482619864776615181418496000000000 … 4857577496308158822212776591531082284149907/468980173225007338482619864776615181418496000000000 | 0.029648385 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 8 | 1 | 77701218649305261733103287/719153230045800828816253255680000 … 155402437314148732434875699/1438306460091601657632506511360000 | 0.30927313 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 8 | 2 | 128722601325760844996038617235984930180019/16749291900893119231522138027736256479232000000000 … 1802116418877305135324733970988641662223391/234490086612503669241309932388307590709248000000000 | 0.021998555 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 16 | 1 | 223270087287972149111583523/2876612920183203315265013022720000 … 223270087319048567048921773/2876612920183203315265013022720000 | 0.22216974 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 16 | 2 | 833625891176303156454107691488550295081219/156326724408335779494206621592205060472832000000000 … 2500877674162216080122709733835356164649907/468980173225007338482619864776615181418496000000000 | 0.01526419 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 32 | 1 | 79725343877040910393223699/1438306460091601657632506511360000 … 9965667986572389920236603/179788307511450207204063313920000 | 0.15866486 | True |
| 167 | factorial-40320 | invL_chi_pos12 | 12 | 32 | 2 | 273818446007006473225797106190627020720297/78163362204167889747103310796102530236416000000000 … 51340958646104545316099040516045856366501/14655630413281479327581870774269224419328000000000 | 0.01002756 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | reflection | 1 | 71750472097479634454534207/205472351441657379661786644480000 … 251126652348947825075204287/719153230045800828816253255680000 | 0.99955608 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | reflection | 2 | 753990376760312684279318422204885678123627/29311260826562958655163741548538448838656000000000 … 670213668266572753290526745258215340521349/26054454068055963249034436932034176745472000000000 | 0.073632084 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | same q | 1 | 752719867281264457623833023/2876612920183203315265013022720000 … 752719867312340875561171273/2876612920183203315265013022720000 | 0.74901022 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | same q | 2 | 9053375574450832086988883126796752115212407/468980173225007338482619864776615181418496000000000 … 3017791858361379565916423262055485798206219/156326724408335779494206621592205060472832000000000 | 0.055257578 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 2 | 1 | 236386640210635534234534949/1438306460091601657632506511360000 … 118193320113086871601602037/719153230045800828816253255680000 | 0.4704433 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 2 | 2 | 2743135061851501495163043566094515100973391/234490086612503669241309932388307590709248000000000 … 228594588514012900045269741314947311723043/19540840551041972436775827699025632559104000000000 | 0.033485632 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 4 | 1 | 158565191700678183167678699/1438306460091601657632506511360000 … 9910324482263524508521739/89894153755725103602031656960000 | 0.31556746 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 4 | 2 | 611886898685879116748166014325242409376547/78163362204167889747103310796102530236416000000000 … 917830348187145327812345686330289933916383/117245043306251834620654966194153795354624000000000 | 0.022408032 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 8 | 1 | 225314360540804711873420023/2876612920183203315265013022720000 … 32187765795983018544394039/410944702883314759323573288960000 | 0.22420394 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 8 | 2 | 840476617601818345355096204989959602643719/156326724408335779494206621592205060472832000000000 … 2521429853438761646825675274339584087337407/468980173225007338482619864776615181418496000000000 | 0.015389631 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 16 | 1 | 159802299595412134745760523/2876612920183203315265013022720000 … 159802299626488552683098773/2876612920183203315265013022720000 | 0.15901474 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 16 | 2 | 969774414741376136184338051775484225507/275708508656676859778142189756975415296000000000 … 1649586280108387418409945685439803946993657/468980173225007338482619864776615181418496000000000 | 0.010068305 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 32 | 1 | 136774782899658102081892273/2876612920183203315265013022720000 … 136774782930734520019230523/2876612920183203315265013022720000 | 0.13610071 | True |
| 168 | factorial-40320 | invL_chi_pos12 | 24 | 32 | 2 | 1407832299203218763253883792346175461993657/468980173225007338482619864776615181418496000000000 … 201118899976646482002038635959411534485701/66997167603572476926088552110945025916928000000000 | 0.0085927511 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | reflection | 1 | 1004379147985168646481041773/2876612920183203315265013022720000 … 1004379148016245064418380023/2876612920183203315265013022720000 | 0.99942924 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | reflection | 2 | 12057825022784021286423582764513096308212407/468980173225007338482619864776615181418496000000000 … 1722546431916761128169138489126114512516951/66997167603572476926088552110945025916928000000000 | 0.073595335 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | same q | 1 | 74655331083758377516397831/359576615022900414408126627840000 … 298621324350571719034260449/1438306460091601657632506511360000 | 0.59429924 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | same q | 2 | 3737002334287143642923059437761784020223391/234490086612503669241309932388307590709248000000000 … 934250583650949237075813191861659164981629/58622521653125917310327483097076897677312000000000 | 0.045617835 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 2 | 1 | 36588431579659413910311289/410944702883314759323573288960000 … 256119021088692315309517273/2876612920183203315265013022720000 | 0.25485678 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 2 | 2 | 2931021970235932404386870812485404614899907/468980173225007338482619864776615181418496000000000 … 977007323623079671715752490618369964768719/156326724408335779494206621592205060472832000000000 | 0.01788959 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 4 | 1 | 84903547859820859791006449/1438306460091601657632506511360000 … 42451773937679534379837787/719153230045800828816253255680000 | 0.16897023 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 4 | 2 | 919497052794249093338636957441573078879641/234490086612503669241309932388307590709248000000000 … 65678360936493028479916449080458979898769/16749291900893119231522138027736256479232000000000 | 0.011224362 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 8 | 1 | 140970520414407406261589023/2876612920183203315265013022720000 … 140970520445483824198927273/2876612920183203315265013022720000 | 0.14027577 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 8 | 2 | 171270281673030956491741996168702072902073/52108908136111926498068873864068353490944000000000 … 1541432535690585219186064624888023935524907/468980173225007338482619864776615181418496000000000 | 0.0094081846 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 16 | 1 | 3938263644244683870224041/102736175720828689830893322240000 … 55135691034963783151805699/1438306460091601657632506511360000 | 0.10972793 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 16 | 2 | 72443471620315530172911338265141514498627/29311260826562958655163741548538448838656000000000 … 21464732343673242472721630955777213173783/8684818022685321083011478977344725581824000000000 | 0.0070745781 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 32 | 1 | 103143641059733787032951773/2876612920183203315265013022720000 … 14734805870115743567184289/410944702883314759323573288960000 | 0.10263532 | True |
| 169 | factorial-40320 | invL_chi_pos12 | 120 | 32 | 2 | 1112662276185408968574626758304358871431157/468980173225007338482619864776615181418496000000000 … 370887425606238526445004472558021383612469/156326724408335779494206621592205060472832000000000 | 0.0067911711 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | reflection | 1 | 1017784588239353964425075023/2876612920183203315265013022720000 … 1017784588270430382362413273/2876612920183203315265013022720000 | 1.0127686 | False |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | reflection | 2 | 12275940311810106632435688769117371578337407/468980173225007338482619864776615181418496000000000 … 12275940312443413243196075428487076857743657/468980173225007338482619864776615181418496000000000 | 0.074926609 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | same q | 1 | 104230090189223656266335539/410944702883314759323573288960000 … 729610631355642011801687023/2876612920183203315265013022720000 | 0.72601487 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | same q | 2 | 9733794168252918748791840900387789943962407/468980173225007338482619864776615181418496000000000 … 1390542024126603622793175365679642174766951/66997167603572476926088552110945025916928000000000 | 0.059410536 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 2 | 1 | 10602028906057445469309707/205472351441657379661786644480000 … 37107101178970163626918537/719153230045800828816253255680000 | 0.1476969 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 2 | 2 | 304869957595054260455190267925147281657797/78163362204167889747103310796102530236416000000000 … 228652468275454021686441033365073621169129/58622521653125917310327483097076897677312000000000 | 0.011164703 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 4 | 1 | 132830864445308632576737523/2876612920183203315265013022720000 … 132830864476385050514075773/2876612920183203315265013022720000 | 0.13217623 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 4 | 2 | 1704479116409140793159551382161278043431157/468980173225007338482619864776615181418496000000000 … 568159705680815801306646013843661107612469/156326724408335779494206621592205060472832000000000 | 0.010403345 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 8 | 1 | 130356568351329496975021273/2876612920183203315265013022720000 … 130356568382405914912359523/2876612920183203315265013022720000 | 0.12971413 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 8 | 2 | 1695825063793235057125441676214584771431157/468980173225007338482619864776615181418496000000000 … 1695825064426541667885828335584290050837407/468980173225007338482619864776615181418496000000000 | 0.010350525 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 16 | 1 | 9236795758945224700661207/205472351441657379661786644480000 … 32328785164077390936648787/719153230045800828816253255680000 | 0.12867783 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 16 | 2 | 10077001681407851317144890564358423308649/2791548650148853205253689671289376079872000000000 … 846468141554912816020364137090960197629641/234490086612503669241309932388307590709248000000000 | 0.010332893 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 32 | 1 | 32189744293769142119736787/719153230045800828816253255680000 … 64379488603076493208142699/1438306460091601657632506511360000 | 0.12812441 | True |
| 170 | factorial-40320 | invL_chi_pos12 | 720 | 32 | 2 | 211467223696760104815727860346092106169129/58622521653125917310327483097076897677312000000000 … 31328477596433100912707584113674854236283/8684818022685321083011478977344725581824000000000 | 0.010325578 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | reflection | 1 | 987458506391106241411610773/2876612920183203315265013022720000 … 987458506422182659348949023/2876612920183203315265013022720000 | 0.98259199 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | reflection | 2 | 3996584420040267644102989855141073625674969/156326724408335779494206621592205060472832000000000 … 11989753260754109543069356224792926156431157/468980173225007338482619864776615181418496000000000 | 0.073179857 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | same q | 1 | 358632770451719980600756949/1438306460091601657632506511360000 … 25616626461947013540673291/102736175720828689830893322240000 | 0.71373062 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | same q | 2 | 675528527756427445879120278562165979031913/33498583801786238463044276055472512958464000000000 … 1182174923652911356633508819905003623231629/58622521653125917310327483097076897677312000000000 | 0.057723551 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 2 | 1 | 178257859608854389837623523/2876612920183203315265013022720000 … 178257859639930807774961773/2876612920183203315265013022720000 | 0.17737935 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 2 | 2 | 267495313544330924344027736645992047214573/52108908136111926498068873864068353490944000000000 … 2407457822532284929856636289183633704337407/468980173225007338482619864776615181418496000000000 | 0.014693999 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 4 | 1 | 137220341320833337768005523/2876612920183203315265013022720000 … 137220341351909755705343773/2876612920183203315265013022720000 | 0.13654408 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 4 | 2 | 1800904421180280246896488423265342858337407/468980173225007338482619864776615181418496000000000 … 1800904421813586857656875082635048137743657/468980173225007338482619864776615181418496000000000 | 0.01099188 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 8 | 1 | 128958924783867426776682523/2876612920183203315265013022720000 … 128958924814943844714020773/2876612920183203315265013022720000 | 0.12832337 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 8 | 2 | 27129261115028441330192800919330743744939/7444129733730275214009839123438336212992000000000 … 1709143450880098414562533117287542135337407/468980173225007338482619864776615181418496000000000 | 0.010431814 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 16 | 1 | 126890486721472778299882273/2876612920183203315265013022720000 … 126890486752549196237220523/2876612920183203315265013022720000 | 0.12626513 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 16 | 2 | 566612153468031702035374762016979141987469/156326724408335779494206621592205060472832000000000 … 1699836461037401716866510945420642705368657/468980173225007338482619864776615181418496000000000 | 0.010375008 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 32 | 1 | 24562619557139524922151787/719153230045800828816253255680000 … 49125239129817258812972699/1438306460091601657632506511360000 | 0.097766268 | True |
| 171 | factorial-40320 | invL_chi_pos12 | 900 | 32 | 2 | 331978282128764327540753100427898813291383/117245043306251834620654966194153795354624000000000 … 221318854858060653487233176846883422095297/78163362204167889747103310796102530236416000000000 | 0.0081049618 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | reflection | 1 | 147488219308844327861828539/410944702883314759323573288960000 … 1032417535192986712970138023/2876612920183203315265013022720000 | 1.0273294 | False |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | reflection | 2 | 153218802802874887436130621255981111298147/5789878681790214055340985984896483721216000000000 … 1772960432523738927583852425872025042079451/66997167603572476926088552110945025916928000000000 | 0.07574926 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | same q | 1 | 102367834793967121615755289/410944702883314759323573288960000 … 716574843588846269247625273/2876612920183203315265013022720000 | 0.71304333 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | same q | 2 | 8624266359037190065817890880876191195618657/468980173225007338482619864776615181418496000000000 … 410679350460499841741822740011709355953567/22332389201190825642029517370315008638976000000000 | 0.052638496 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 2 | 1 | 222890207259144995441835449/1438306460091601657632506511360000 … 15920729091048800315036041/102736175720828689830893322240000 | 0.44358346 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 2 | 2 | 2634839025310616544948971195535579417629641/234490086612503669241309932388307590709248000000000 … 1317419512813634925164582262610216028666383/117245043306251834620654966194153795354624000000000 | 0.032163655 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 4 | 1 | 35787660161691943997543081/359576615022900414408126627840000 … 143150640662305984958841449/1438306460091601657632506511360000 | 0.2848903 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 4 | 2 | 820076599593673192162083761569099367916383/117245043306251834620654966194153795354624000000000 … 1640153199503999689704360852823051375535891/234490086612503669241309932388307590709248000000000 | 0.020021459 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 8 | 1 | 27114554396843050056631331/359576615022900414408126627840000 … 108458217602910409195194449/1438306460091601657632506511360000 | 0.2158474 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 8 | 2 | 99799596770359218668302029965597257285543/19540840551041972436775827699025632559104000000000 … 1197595161560963929399817689272019727129641/234490086612503669241309932388307590709248000000000 | 0.014619124 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 16 | 1 | 39786834972110456859472537/719153230045800828816253255680000 … 79573669959759122687614199/1438306460091601657632506511360000 | 0.15836301 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 16 | 2 | 119115770749338871438177980678667361000663/33498583801786238463044276055472512958464000000000 … 138968399260337567574573199072587361117961/39081681102083944873551655398051265118208000000000 | 0.010178379 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 32 | 1 | 8366538751956132097853353/179788307511450207204063313920000 … 66932310031187265751495949/1438306460091601657632506511360000 | 0.13320489 | True |
| 172 | factorial-40320 | invL_chi_pos12 | 30 | 32 | 2 | 3134187939489436603445849497287313125509/1046830743805819951970133626733516029952000000000 … 702058098762287104552063617077210779817141/234490086612503669241309932388307590709248000000000 | 0.0085700698 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | reflection | 1 | 1013555153591087971444587523/2876612920183203315265013022720000 … 144793593374594912768846539/410944702883314759323573288960000 | 1.00856 | False |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | reflection | 2 | 12241405105811367776255599690957881245556157/468980173225007338482619864776615181418496000000000 … 453385374312765718037629124086206908331941/17369636045370642166022957954689451163648000000000 | 0.074715822 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | same q | 1 | 607536781855820434135754773/2876612920183203315265013022720000 … 607536781886896852073093023/2876612920183203315265013022720000 | 0.60454264 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | same q | 2 | 2627629853891800945580080969561056497362469/156326724408335779494206621592205060472832000000000 … 7882889562308709447500629568052874771493657/468980173225007338482619864776615181418496000000000 | 0.048113478 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 2 | 1 | 14774294399187174634412207/205472351441657379661786644480000 … 51710030404924215704777287/719153230045800828816253255680000 | 0.20582075 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 2 | 2 | 131692021726827124135739700640057936490099/26054454068055963249034436932034176745472000000000 … 37038381120565544456307832357667939628563/7327815206640739663790935387134612209664000000000 | 0.014468159 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 4 | 1 | 20033652939113560378582789/410944702883314759323573288960000 … 140235570604871340587417773/2876612920183203315265013022720000 | 0.13954444 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 4 | 2 | 518239930680529159029841811902734091456219/156326724408335779494206621592205060472832000000000 … 1554719792674894087849912095077907553774907/468980173225007338482619864776615181418496000000000 | 0.0094892838 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 8 | 1 | 119945269041499298921794273/2876612920183203315265013022720000 … 119945269072575716859132523/2876612920183203315265013022720000 | 0.11935414 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 8 | 2 | 3831023344134726006789918851199118664249/1367289134766785243389562287978469916672000000000 … 1314041007671517631089328825331002981243657/468980173225007338482619864776615181418496000000000 | 0.0080202929 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 16 | 1 | 13676930720569540942249331/359576615022900414408126627840000 … 54707722897816372737666449/1438306460091601657632506511360000 | 0.10887621 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 16 | 2 | 51848594515499596742628931960058130598043/19540840551041972436775827699025632559104000000000 … 622183134502648466291740513205550206879641/234490086612503669241309932388307590709248000000000 | 0.0075950308 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 32 | 1 | 52875979395265216357000199/1438306460091601657632506511360000 … 13218994852700856331417331/359576615022900414408126627840000 | 0.10523078 | True |
| 173 | factorial-40320 | invL_chi_pos12 | 210 | 32 | 2 | 25514482136316708116986210308651744228709/9770420275520986218387913849512816279552000000000 … 612347571588254300187862377092494501192141/234490086612503669241309932388307590709248000000000 | 0.0074749674 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | unsigned | 1 | 913146942069943145890915199/1438306460091601657632506511360000 … 228286735521370338714896081/359576615022900414408126627840000 | 1.8172933 | False |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | unsigned | 2 | 75250352783237445927818059660604919334853/1595170657227916117287822669308214902784000000000 … 2765450464863139464192362024948443945481629/58622521653125917310327483097076897677312000000000 | 0.13503215 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | reflection | 1 | 31107647217930522316561739/89894153755725103602031656960000 … 497722355502426566033656949/1438306460091601657632506511360000 | 0.99053884 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | reflection | 2 | 2011308791199601694149208907174585193032797/78163362204167889747103310796102530236416000000000 … 1508481593478864596956955012802152054700379/58622521653125917310327483097076897677312000000000 | 0.07365654 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | same q | 1 | 80981832074546665255940831/359576615022900414408126627840000 … 323927328313724869992432449/1438306460091601657632506511360000 | 0.64466182 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | same q | 2 | 2114161369831317916372823775082212179291383/117245043306251834620654966194153795354624000000000 … 1409440913326429712708613626616425666095297/78163362204167889747103310796102530236416000000000 | 0.051615416 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 2 | 1 | 2791162502909840430706057/44947076877862551801015828480000 … 89317200108653102751262949/1438306460091601657632506511360000 | 0.17775403 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 2 | 2 | 159767220760831299414565926939172888094413/33498583801786238463044276055472512958464000000000 … 69898159102654525080134676141191428522751/14655630413281479327581870774269224419328000000000 | 0.013652023 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 4 | 1 | 133807775738580945631306273/2876612920183203315265013022720000 … 133807775769657363568644523/2876612920183203315265013022720000 | 0.13314833 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 4 | 2 | 535102474457705720354890630261639523393719/156326724408335779494206621592205060472832000000000 … 229329632000917681689294078593517692798201/66997167603572476926088552110945025916928000000000 | 0.0097980471 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 8 | 1 | 16736624079427794243775039/410944702883314759323573288960000 … 117156368587070977643763523/2876612920183203315265013022720000 | 0.11657898 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 8 | 2 | 156973947963537842298897832900915082620823/52108908136111926498068873864068353490944000000000 … 1412765532305147191450467155477941022993657/468980173225007338482619864776615181418496000000000 | 0.0086228613 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 16 | 1 | 109421668499083562159795773/2876612920183203315265013022720000 … 109421668530159980097134023/2876612920183203315265013022720000 | 0.1088824 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 16 | 2 | 1326534939980840849687278089347297651181157/468980173225007338482619864776615181418496000000000 … 147392771179349717827518305413000325620823/52108908136111926498068873864068353490944000000000 | 0.00809655 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 32 | 1 | 107396891110684019788382773/2876612920183203315265013022720000 … 107396891141760437725721023/2876612920183203315265013022720000 | 0.1068676 | True |
| 174 | factorial-40320 | invL_chi_pos12 | 450 | 32 | 2 | 1317553179994355895145526611594209084837407/468980173225007338482619864776615181418496000000000 … 188221882946808929415130467280559194891951/66997167603572476926088552110945025916928000000000 | 0.0080417295 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | unsigned | 1 | 3627501170629654170675320023/2876612920183203315265013022720000 … 518214452955971863732996789/410944702883314759323573288960000 | 3.6096237 | False |
| 175 | factorial-40320 | mobius_zeta | 12 | unsigned | 2 | 11064176271165827535907856876426032714822633/117245043306251834620654966194153795354624000000000 … 12805759573475070212886604069704452307647/135700281604458141922054359021011337216000000000 | 0.27012227 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | reflection | 1 | 2242086807513676834907156773/2876612920183203315265013022720000 … 320298115367975101480402039/410944702883314759323573288960000 | 2.2310371 | False |
| 175 | factorial-40320 | mobius_zeta | 12 | reflection | 2 | 1514523533910340865615526495038442466021349/26054454068055963249034436932034176745472000000000 … 13630711805826334046592076534943210352160891/234490086612503669241309932388307590709248000000000 | 0.166391 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | same q | 1 | 410284991201353827813186787/719153230045800828816253255680000 … 205142495608445523338550581/359576615022900414408126627840000 | 1.6330519 | False |
| 175 | factorial-40320 | mobius_zeta | 12 | same q | 2 | 19925075630951904214848239614417290549368657/468980173225007338482619864776615181418496000000000 … 19925075632218436726952915773611746865306157/468980173225007338482619864776615181418496000000000 | 0.12161336 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 2 | 1 | 13951702219543424792446057/44947076877862551801015828480000 … 223227235528232015543051287/719153230045800828816253255680000 | 0.8885084 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 2 | 2 | 10668006686716501617808807661811330775806157/468980173225007338482619864776615181418496000000000 … 508000318475382577614927801000275575797317/22332389201190825642029517370315008638976000000000 | 0.065112533 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 4 | 1 | 135088869516644895916063537/719153230045800828816253255680000 … 16886108691522764347497239/89894153755725103602031656960000 | 0.53769243 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 4 | 2 | 6222379202574528438540579808233612449993657/468980173225007338482619864776615181418496000000000 … 6222379203841060950645255967428068765931157/468980173225007338482619864776615181418496000000000 | 0.037978498 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 8 | 1 | 54536797856333753952208039/410944702883314759323573288960000 … 381757585056485153121113773/2876612920183203315265013022720000 | 0.37987616 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 8 | 2 | 2146652208451582209503545483432080680410891/234490086612503669241309932388307590709248000000000 … 2146652209084848465555883563029308838379641/234490086612503669241309932388307590709248000000000 | 0.026204326 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 16 | 1 | 67719421882684908836637787/719153230045800828816253255680000 … 33859710949111063850276081/359576615022900414408126627840000 | 0.26954271 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 16 | 2 | 2950121668930497975691380027513483419806157/468980173225007338482619864776615181418496000000000 … 2950121670197030487796056186707939735743657/468980173225007338482619864776615181418496000000000 | 0.018006165 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 32 | 1 | 57733277438040161177373787/719153230045800828816253255680000 … 28866638726788690020644081/359576615022900414408126627840000 | 0.229795 | True |
| 175 | factorial-40320 | mobius_zeta | 12 | 32 | 2 | 2592019316682998294650921812144598750337407/468980173225007338482619864776615181418496000000000 … 864006439316510268918532657113018355424969/156326724408335779494206621592205060472832000000000 | 0.015820476 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | unsigned | 1 | 3627501170629654170675320023/2876612920183203315265013022720000 … 518214452955971863732996789/410944702883314759323573288960000 | 3.6096237 | False |
| 176 | factorial-40320 | mobius_zeta | 24 | unsigned | 2 | 11064176271165827535907856876426032714822633/117245043306251834620654966194153795354624000000000 … 12805759573475070212886604069704452307647/135700281604458141922054359021011337216000000000 | 0.27012227 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | reflection | 1 | 1059183528846088574569111949/1438306460091601657632506511360000 … 1059183528877163012296940699/1438306460091601657632506511360000 | 2.1079271 | False |
| 176 | factorial-40320 | mobius_zeta | 24 | reflection | 2 | 25718600728832337685017232417343928356556157/468980173225007338482619864776615181418496000000000 … 952540767781439636930441058390310543425691/17369636045370642166022957954689451163648000000000 | 0.15697433 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | same q | 1 | 685485250813518953730934949/1438306460091601657632506511360000 … 685485250844593391458763699/1438306460091601657632506511360000 | 1.3642139 | False |
| 176 | factorial-40320 | mobius_zeta | 24 | same q | 2 | 16640260836776936773625825135281155681837407/468980173225007338482619864776615181418496000000000 … 16640260838043469285730501294475611997774907/468980173225007338482619864776615181418496000000000 | 0.10156438 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 2 | 1 | 629295459215049715494515023/2876612920183203315265013022720000 … 629295459277198590950172523/2876612920183203315265013022720000 | 0.62619409 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 2 | 2 | 407250802380952170980469563097898162115099/26054454068055963249034436932034176745472000000000 … 3665257222061835794876564147478311617004641/234490086612503669241309932388307590709248000000000 | 0.044742038 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 4 | 1 | 392910275322300885562555273/2876612920183203315265013022720000 … 392910275384449761018212773/2876612920183203315265013022720000 | 0.39097389 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 4 | 2 | 1107665568975360419185807924501523882072633/117245043306251834620654966194153795354624000000000 … 69229098080749596700748560268758622566063/7327815206640739663790935387134612209664000000000 | 0.027042694 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 8 | 1 | 136534447872202912528801199/1438306460091601657632506511360000 … 136534447903277350256629949/1438306460091601657632506511360000 | 0.27172312 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 8 | 2 | 2986307825512295605346427670562759379774907/468980173225007338482619864776615181418496000000000 … 995435942259609372483701276585738565237469/156326724408335779494206621592205060472832000000000 | 0.018227029 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 16 | 1 | 58079367254958450424658287/719153230045800828816253255680000 … 4148526233606833520612333/51368087860414344915446661120000 | 0.23117253 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 16 | 2 | 2617867387906735679712507675044194332774907/468980173225007338482619864776615181418496000000000 … 872622463057756063939061278079550216237469/156326724408335779494206621592205060472832000000000 | 0.01597824 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 32 | 1 | 97838076598231538780573699/1438306460091601657632506511360000 … 97838076629305976508402449/1438306460091601657632506511360000 | 0.1947118 | True |
| 176 | factorial-40320 | mobius_zeta | 24 | 32 | 2 | 247487143122554044450991404695714370402073/52108908136111926498068873864068353490944000000000 … 2227384289369518912163598801455885649556157/468980173225007338482619864776615181418496000000000 | 0.013594914 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | unsigned | 1 | 3627501170629654170675320023/2876612920183203315265013022720000 … 518214452955971863732996789/410944702883314759323573288960000 | 3.6096237 | False |
| 177 | factorial-40320 | mobius_zeta | 120 | unsigned | 2 | 11064176271165827535907856876426032714822633/117245043306251834620654966194153795354624000000000 … 12805759573475070212886604069704452307647/135700281604458141922054359021011337216000000000 | 0.27012227 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | reflection | 1 | 302832193244116545776399539/410944702883314759323573288960000 … 2119825352770964695890454273/2876612920183203315265013022720000 | 2.1093782 | False |
| 177 | factorial-40320 | mobius_zeta | 120 | reflection | 2 | 10951841780815988108819815068262132875841/199396332153489514660977833663526862848000000000 … 6439682967436434136012220299936748209978883/117245043306251834620654966194153795354624000000000 | 0.15721927 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | same q | 1 | 506745015699409232070907199/1438306460091601657632506511360000 … 506745015730483669798735949/1438306460091601657632506511360000 | 1.0084952 | False |
| 177 | factorial-40320 | mobius_zeta | 120 | same q | 2 | 12514033718017328141026637826341378023493657/468980173225007338482619864776615181418496000000000 … 1787719102754837236161616283647976334204451/66997167603572476926088552110945025916928000000000 | 0.07637982 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 2 | 1 | 331331205172982324513410273/2876612920183203315265013022720000 … 331331205235131199969067773/2876612920183203315265013022720000 | 0.3296983 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 2 | 2 | 1902304703010753620392211289686221325973391/234490086612503669241309932388307590709248000000000 … 1902304703644019876444549369283449483942141/234490086612503669241309932388307590709248000000000 | 0.02322156 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 4 | 1 | 61803023145794334564414787/719153230045800828816253255680000 … 30901511580665776714164581/359576615022900414408126627840000 | 0.24599375 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 4 | 2 | 2853116283949509919872593220281987842806157/468980173225007338482619864776615181418496000000000 … 105670973526520090073232199239868302175691/17369636045370642166022957954689451163648000000000 | 0.01741409 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 8 | 1 | 175447341729330718219948273/2876612920183203315265013022720000 … 25063905970211370525086539/410944702883314759323573288960000 | 0.17458268 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 8 | 2 | 965545646610302720097877830333609424254641/234490086612503669241309932388307590709248000000000 … 3973438877545551342181958477081636140837/964979780298369009223497664149413953536000000000 | 0.01178648 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 16 | 1 | 2173618948721586566653057/44947076877862551801015828480000 … 34777903195082603930363287/719153230045800828816253255680000 | 0.13842603 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 16 | 2 | 499302603009689402481691555167389889674969/156326724408335779494206621592205060472832000000000 … 1497907810295600719549750824696625984962407/468980173225007338482619864776615181418496000000000 | 0.00914253 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 32 | 1 | 7745098470689344999927457/205472351441657379661786644480000 … 54215689325899852727320949/1438306460091601657632506511360000 | 0.10789699 | True |
| 177 | factorial-40320 | mobius_zeta | 120 | 32 | 2 | 396312621870887750208405884056377375143719/156326724408335779494206621592205060472832000000000 … 1188937866879195762729893811363588441368657/468980173225007338482619864776615181418496000000000 | 0.0072567217 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | unsigned | 1 | 3627501170629654170675320023/2876612920183203315265013022720000 … 518214452955971863732996789/410944702883314759323573288960000 | 3.6096237 | False |
| 178 | factorial-40320 | mobius_zeta | 720 | unsigned | 2 | 11064176271165827535907856876426032714822633/117245043306251834620654966194153795354624000000000 … 12805759573475070212886604069704452307647/135700281604458141922054359021011337216000000000 | 0.27012227 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | reflection | 1 | 502377412012862584104552787/719153230045800828816253255680000 … 251188706014199901484233581/359576615022900414408126627840000 | 1.9996061 | False |
| 178 | factorial-40320 | mobius_zeta | 720 | reflection | 2 | 8225222077913436486776498176259197564831219/156326724408335779494206621592205060472832000000000 … 24675666235006841972434170687972049010431157/468980173225007338482619864776615181418496000000000 | 0.15060875 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | same q | 1 | 133057333478731214782573331/359576615022900414408126627840000 … 38016380996142806918437291/102736175720828689830893322240000 | 1.0592127 | False |
| 178 | factorial-40320 | mobius_zeta | 720 | same q | 2 | 14544032585834149006440930209325514263649907/468980173225007338482619864776615181418496000000000 … 14544032587100681518545606368519970579587407/468980173225007338482619864776615181418496000000000 | 0.088769985 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 2 | 1 | 56006944766219366497882537/719153230045800828816253255680000 … 500062006979969512158901/6421010982551793114430832640000 | 0.2229237 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 2 | 2 | 3047768669069814600200647494050612035524907/468980173225007338482619864776615181418496000000000 … 145131841444587957728824935868812778641067/22332389201190825642029517370315008638976000000000 | 0.018602157 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 4 | 1 | 202062480059138739250860523/2876612920183203315265013022720000 … 202062480121287614706518023/2876612920183203315265013022720000 | 0.20106665 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 4 | 2 | 102097849686885364770177429530833947836269/16749291900893119231522138027736256479232000000000 … 119114158020805113569568507752408618973043/19540840551041972436775827699025632559104000000000 | 0.017448413 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 8 | 1 | 71142192531892678687072199/1438306460091601657632506511360000 … 71142192562967116414900949/1438306460091601657632506511360000 | 0.14158316 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 8 | 2 | 2007624739337366176865775873843037029306157/468980173225007338482619864776615181418496000000000 … 669208246867966229656817344345831115081219/156326724408335779494206621592205060472832000000000 | 0.012253604 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 16 | 1 | 34869308933311129863361537/719153230045800828816253255680000 … 4358663618606043590909489/89894153755725103602031656960000 | 0.13878985 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 16 | 2 | 1997989887470220436836813630317437283899907/468980173225007338482619864776615181418496000000000 … 1997989888736752948941489789511893599837407/468980173225007338482619864776615181418496000000000 | 0.012194798 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 32 | 1 | 127128758177211380971928023/2876612920183203315265013022720000 … 18161251177051465203940789/410944702883314759323573288960000 | 0.12650223 | True |
| 178 | factorial-40320 | mobius_zeta | 720 | 32 | 2 | 39596012597488487910651500340328088947459/9770420275520986218387913849512816279552000000000 … 67878878783784997564855291983221592336269/16749291900893119231522138027736256479232000000000 | 0.011600428 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | unsigned | 1 | 3627501170629654170675320023/2876612920183203315265013022720000 … 518214452955971863732996789/410944702883314759323573288960000 | 3.6096237 | False |
| 179 | factorial-40320 | mobius_zeta | 900 | unsigned | 2 | 11064176271165827535907856876426032714822633/117245043306251834620654966194153795354624000000000 … 12805759573475070212886604069704452307647/135700281604458141922054359021011337216000000000 | 0.27012227 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | reflection | 1 | 244661184164087037047270081/359576615022900414408126627840000 … 69903195477673041851207791/102736175720828689830893322240000 | 1.9476433 | False |
| 179 | factorial-40320 | mobius_zeta | 900 | reflection | 2 | 24078721134628823083171944437783456292587407/468980173225007338482619864776615181418496000000000 … 163800824053709902008684493856992602779081/3190341314455832234575645338616429805568000000000 | 0.14696527 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | same q | 1 | 996386998603841022130475773/2876612920183203315265013022720000 … 996386998665989897586133273/2876612920183203315265013022720000 | 0.99147648 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | same q | 2 | 1671923685968010335398859205879481981919129/58622521653125917310327483097076897677312000000000 … 1114615790750884599607962483852526014274211/39081681102083944873551655398051265118208000000000 | 0.081637133 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 2 | 1 | 298673844643632703449674023/2876612920183203315265013022720000 … 42667692100825939843618789/410944702883314759323573288960000 | 0.29720188 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 2 | 2 | 1121440821461517261869718699092333878072633/117245043306251834620654966194153795354624000000000 … 23363350453711466456164327893561415772021/2442605068880246554596978462378204069888000000000 | 0.027379005 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 4 | 1 | 32168549344521720983924539/410944702883314759323573288960000 … 225179845473800922343129273/2876612920183203315265013022720000 | 0.22407009 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 4 | 2 | 245395243064755621164115059913703815094413/33498583801786238463044276055472512958464000000000 … 1717766702086555604201143498993154863629641/234490086612503669241309932388307590709248000000000 | 0.020968892 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 8 | 1 | 99776390154588679939601699/1438306460091601657632506511360000 … 99776390185663117667430449/1438306460091601657632506511360000 | 0.19856932 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 8 | 2 | 3175466053912717197593233249440887410587407/468980173225007338482619864776615181418496000000000 … 3175466055179249709697909408635343726524907/468980173225007338482619864776615181418496000000000 | 0.019381562 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 16 | 1 | 5773596518287361029047989/89894153755725103602031656960000 … 46188772161836107096298287/719153230045800828816253255680000 | 0.18384456 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 16 | 2 | 1010884749841280345498737025033793899206219/156326724408335779494206621592205060472832000000000 … 3032654250790373548600887234295838013556157/468980173225007338482619864776615181418496000000000 | 0.018509906 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 32 | 1 | 181123060862174334420400273/2876612920183203315265013022720000 … 181123060924323209876057773/2876612920183203315265013022720000 | 0.18023043 | True |
| 179 | factorial-40320 | mobius_zeta | 900 | 32 | 2 | 745670132098321746167716931809386297322633/117245043306251834620654966194153795354624000000000 … 1294566202109296656586607589597222875533/203550422406687212883081538531517005824000000000 | 0.01820489 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | unsigned | 1 | 6537141287256174891334819035979/5760660377250036754419600419685662720 … 19611423861976677753931062184763/17281981131750110263258801259056988160 | 2.0878707 | False |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | unsigned | 2 | 275389475978223402941599115343028310219671185049/3268952219073932913510831321046117664784281796555571200 … 4130842139747175313495320332001721111202537804749/49034283286108993702662469815691764971764226948333568000 | 0.15499824 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | reflection | 1 | 3998518776607394448621853592689/5760660377250036754419600419685662720 … 11995556330030336425792165854893/17281981131750110263258801259056988160 | 1.2770705 | False |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | reflection | 2 | 356603228612850217114788889867495427507428466549/7004897612301284814666067116527394995966318135476224000 … 832074200121258596391618610309588150153156431619/16344761095369664567554156605230588323921408982777856000 | 0.093663738 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | same q | 1 | 1272046994469794944524928912403/2468854447392872894751257322722426880 … 8904328961496717691601107463647/17281981131750110263258801259056988160 | 0.94797236 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | same q | 2 | 6748250294913588017039589898693962611641818877/179612759289776533709386336321215256306828670140416000 … 368454466117046759604628328839949650177137316487/9806856657221798740532493963138352994352845389666713600 | 0.069126092 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 2 | 1 | 3002594036294588108010254340239/8640990565875055131629400629528494080 … 22746924518171701878587552111/65462049741477690391131822950973440 | 0.63932412 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 2 | 2 | 9635948980553424133776308562071421778740289043/389160978461182489703670395362633055331462118637568000 … 75883098226472231889196780042330975126796653027/3064642705381812106416404363480735310735264184270848000 | 0.0455568 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 4 | 1 | 3784159157101383089751810905359/17281981131750110263258801259056988160 … 36039611021995582568365866497/164590296492858192983417154848161792 | 0.40286902 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 4 | 2 | 725733382089505914337487916055512035038433302721/49034283286108993702662469815691764971764226948333568000 … 3721709652119641967737546245701582015107196573/251457863005687147193140870849701358829560138196582400 | 0.027231106 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 8 | 1 | 915026534093270010530358352909/5760660377250036754419600419685662720 … 392154228926851873073954305079/2468854447392872894751257322722426880 | 0.29224657 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 8 | 2 | 518469994083160323578913973790404654734759531961/49034283286108993702662469815691764971764226948333568000 … 20738799766279383718009903025868044505689182439/1961371331444359748106498792627670598870569077933342720 | 0.019454129 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 16 | 1 | 2064041045011643951203472721937/17281981131750110263258801259056988160 … 688013681739932343710025932921/5760660377250036754419600419685662720 | 0.21974187 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 16 | 2 | 369890888629916124173040890928260654064161143367/49034283286108993702662469815691764971764226948333568000 … 41098987633748932616041610309395234663514574709/5448253698456554855851385535076862774640469660925952000 | 0.013879116 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 32 | 1 | 307642076765918780157314327/3273102487073884519556591147548672 … 812175082766102119578612361693/8640990565875055131629400629528494080 | 0.17293151 | True |
| 180 | primorial-30030 | invL_chi_neg4 | 12 | 32 | 2 | 68903578168574864167688581959344852818805015081/12258570821527248425665617453922941242941056737083392000 … 45935718791353954340347988282279311530448348223/8172380547684832283777078302615294161960704491388928000 | 0.010341652 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | unsigned | 1 | 6537141287256174891334819035979/5760660377250036754419600419685662720 … 19611423861976677753931062184763/17281981131750110263258801259056988160 | 2.0878707 | False |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | unsigned | 2 | 275389475978223402941599115343028310219671185049/3268952219073932913510831321046117664784281796555571200 … 4130842139747175313495320332001721111202537804749/49034283286108993702662469815691764971764226948333568000 | 0.15499824 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | reflection | 1 | 356118370836564224196957952073/540061910367190945726837539345530880 … 271328282547100196529268084361/411475741232145482458542887120404480 | 1.213218 | False |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | reflection | 2 | 84652603893384575133933344033826434840617793093/1751224403075321203666516779131848748991579533869056000 … 395045484848098728853577872467239438907461372603/8172380547684832283777078302615294161960704491388928000 | 0.088937829 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | same q | 1 | 362337041689931465676242515349/785544596897732284693581875411681280 … 996426864673330665600492551813/2160247641468763782907350157382123520 | 0.8486525 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | same q | 2 | 118502467730130385690201702248511370249121083417/3502448806150642407333033558263697497983159067738112000 … 3427757331189358820318507093668296779742076853/101310502657249986988972045073743316057364105265152000 | 0.062250609 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 2 | 1 | 903855427295473191912804828545/3456396226350022052651760251811397632 … 1506425712228506346496876406517/5760660377250036754419600419685662720 | 0.48113112 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 2 | 2 | 896475208891783612819858015679554294595489325343/49034283286108993702662469815691764971764226948333568000 … 81497746269600716562835601594168250227541759487/4457662116918999427514769983244705906524020631666688000 | 0.033637713 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 4 | 1 | 223636535611544953945892931313/1329383163980777712558369327619768320 … 27688332982459404583078220799/164590296492858192983417154848161792 | 0.30951421 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 4 | 2 | 37328709737212943153497824947033051202713735149/3268952219073932913510831321046117664784281796555571200 … 559930646132018416673800976061792225948176056249/49034283286108993702662469815691764971764226948333568000 | 0.021009824 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 8 | 1 | 86991523305355616425018931647/720082547156254594302450052460707840 … 1043898279768343937063529718177/8640990565875055131629400629528494080 | 0.22227092 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 8 | 2 | 187993952337558261574194049961932233984437641133/24517141643054496851331234907845882485882113474166784000 … 427258982669250900590592842932001052132210581/55720776461487492843934624790558823831550257895833600 | 0.014107889 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 16 | 1 | 31374957484274287857740788327/332345790995194428139592331904942080 … 54383259646347201617637535661/576066037725003675441960041968566272 | 0.17369246 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 16 | 2 | 27791734282780651055441354219072964090374024249/4903428328610899370266246981569176497176422694833356800 … 827134949111996368826628404901863389319078189/145935366922943433638876398260987395749298294489088000 | 0.010428067 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 32 | 1 | 572927781048025927784501678543/8640990565875055131629400629528494080 … 47743981762675205645650351413/720082547156254594302450052460707840 | 0.12199003 | True |
| 181 | primorial-30030 | invL_chi_neg4 | 24 | 32 | 2 | 8239812801127158907097311753919889427330955911/2228831058459499713757384991622352953262010315833344000 … 11329742606163860332967153777658376581796941191/3064642705381812106416404363480735310735264184270848000 | 0.006801868 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | unsigned | 1 | 6537141287256174891334819035979/5760660377250036754419600419685662720 … 19611423861976677753931062184763/17281981131750110263258801259056988160 | 2.0878707 | False |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | unsigned | 2 | 275389475978223402941599115343028310219671185049/3268952219073932913510831321046117664784281796555571200 … 4130842139747175313495320332001721111202537804749/49034283286108993702662469815691764971764226948333568000 | 0.15499824 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | reflection | 1 | 5761321449944460922492349119579/8640990565875055131629400629528494080 … 720165181256067182806956457249/1080123820734381891453675078691061760 | 1.2267232 | False |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | reflection | 2 | 895021000045081613019126966403861295378361619/18241920865367929204859549782623424468662286811136000 … 1202908224097501822583373443774937809942253030443/24517141643054496851331234907845882485882113474166784000 | 0.090271501 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | same q | 1 | 6032182788436119104778133828201/17281981131750110263258801259056988160 … 2010727596214757394901579635009/5760660377250036754419600419685662720 | 0.64219803 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | same q | 2 | 118862084036313917077807050107723741069811859799/4457662116918999427514769983244705906524020631666688000 … 1307482924473277357227211153041257609675400486803/49034283286108993702662469815691764971764226948333568000 | 0.049059622 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 2 | 1 | 41540896260318498295136188789/314217838759092913877432750164672512 … 761583098175223495386365153407/5760660377250036754419600419685662720 | 0.2432389 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 2 | 2 | 425561577058825378644733536829146573016359843667/49034283286108993702662469815691764971764226948333568000 … 425561577132649648016067138685443030923829872681/49034283286108993702662469815691764971764226948333568000 | 0.015968002 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 4 | 1 | 306897945485861848905305960743/3456396226350022052651760251811397632 … 1534489727637462324453134880541/17281981131750110263258801259056988160 | 0.16336479 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 4 | 2 | 29454881597091599043225690909420439001155651801/5448253698456554855851385535076862774640469660925952000 … 265093934447648660760364820041080408917870895223/49034283286108993702662469815691764971764226948333568000 | 0.0099469049 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 8 | 1 | 36259524490425451774188754359/523696397931821523129054583607787520 … 1196564308392192988474833970673/17281981131750110263258801259056988160 | 0.12738859 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 8 | 2 | 21654876866844527817985838272686840158231171077/5448253698456554855851385535076862774640469660925952000 … 1610693321284504295315753275293206771335128667/405242010628999947955888180294973264229456421060608000 | 0.0073128456 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 16 | 1 | 30568754744740302656134943053/576066037725003675441960041968566272 … 28658207579698817487832917763/540061910367190945726837539345530880 | 0.097632291 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 16 | 2 | 2636761434889777816867946078311091540703192961/942966986271326801974278265686380095610850518237184000 … 68555797344046357924233398964236609012018031493/24517141643054496851331234907845882485882113474166784000 | 0.0051447272 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 32 | 1 | 142485433232262254954986053389/2880330188625018377209800209842831360 … 149460244685616540149741503/3021325372683585710359930290044928 | 0.091015675 | True |
| 182 | primorial-30030 | invL_chi_neg4 | 120 | 32 | 2 | 188949858751490437924210321576566268366196249/71478547064298824639449664454361173428227736076288000 … 32404900794336677446835470614455229501670163957/12258570821527248425665617453922941242941056737083392000 | 0.0048636113 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | unsigned | 1 | 6537141287256174891334819035979/5760660377250036754419600419685662720 … 19611423861976677753931062184763/17281981131750110263258801259056988160 | 2.0878707 | False |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | unsigned | 2 | 275389475978223402941599115343028310219671185049/3268952219073932913510831321046117664784281796555571200 … 4130842139747175313495320332001721111202537804749/49034283286108993702662469815691764971764226948333568000 | 0.15499824 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | reflection | 1 | 2754082923708783835752707591711/4320495282937527565814700314764247040 … 1101633169504328842293743544367/1728198113175011026325880125905698816 | 1.1728203 | False |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | reflection | 2 | 1167196543699996096563953765946413393631633232957/24517141643054496851331234907845882485882113474166784000 … 37788025891508295495001960854524787055988353/793743254437143772705621435762946208426641850368000 | 0.08759154 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | same q | 1 | 1456650959085533724181304408999/3456396226350022052651760251811397632 … 2427751598545273900277709040607/5760660377250036754419600419685662720 | 0.77538962 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | same q | 2 | 336120842833602912285064121227271959479099015557/9806856657221798740532493963138352994352845389666713600 … 1680604214241838830796654207992656255302965106799/49034283286108993702662469815691764971764226948333568000 | 0.06305995 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 2 | 1 | 8564567829242237178275274493/78554459689773228469358187541168128 … 314034153773574209857860910881/2880330188625018377209800209842831360 | 0.20059616 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 2 | 2 | 223993265262434925793413829258221985806566116603/24517141643054496851331234907845882485882113474166784000 … 574341705895761693536104179965051832718720849/62864465751421786798285217712425339707390034549145600 | 0.016809436 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 4 | 1 | 9777051524738425822807370373/102868935308036370614635721780101120 … 14932224148765532892347666359/157108919379546456938716375082336256 | 0.17486853 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 4 | 2 | 49297501612626980548421438354450727067271345911/6129285410763624212832808726961470621470528368541696000 … 1991818247347677342215682367130819567907276749/247647895384388857084153887958039217029112257314816000 | 0.014798002 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 8 | 1 | 412369880725667536955680643671/5760660377250036754419600419685662720 … 1237109642385155690793647007839/17281981131750110263258801259056988160 | 0.13170512 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 8 | 2 | 96755710877090453698274393195363036524484058017/16344761095369664567554156605230588323921408982777856000 … 58053426541019126093231356288477113496184440613/9806856657221798740532493963138352994352845389666713600 | 0.010891458 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 16 | 1 | 575416738810017636463461575257/8640990565875055131629400629528494080 … 8220239127344202520382344481/123442722369643644737562866136121344 | 0.12251999 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 16 | 2 | 636157580737954634219579486065991708201441077/111441552922974985687869249581117647663100515791667200 … 6664507990441054962570204183936495464669145307/1167482935383547469111011186087899165994386355912704000 | 0.010502811 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 32 | 1 | 101799517507162267252659199057/1571089193795464569387163750823362560 … 159970670398134002815122323779/2468854447392872894751257322722426880 | 0.11921554 | True |
| 183 | primorial-30030 | invL_chi_neg4 | 720 | 32 | 2 | 39382598012367839104666871593779518057659087249/7004897612301284814666067116527394995966318135476224000 … 25061653287309013009454700273886644028280330887/4457662116918999427514769983244705906524020631666688000 | 0.010344049 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | unsigned | 1 | 6537141287256174891334819035979/5760660377250036754419600419685662720 … 19611423861976677753931062184763/17281981131750110263258801259056988160 | 2.0878707 | False |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | unsigned | 2 | 275389475978223402941599115343028310219671185049/3268952219073932913510831321046117664784281796555571200 … 4130842139747175313495320332001721111202537804749/49034283286108993702662469815691764971764226948333568000 | 0.15499824 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | reflection | 1 | 460167994081731279924247323307/720082547156254594302450052460707840 … 424770456083450146081097724469/664691581990388856279184663809884160 | 1.1757693 | False |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | reflection | 2 | 168780473100720126100267903883831317459594152847/3502448806150642407333033558263697497983159067738112000 … 32818425326165361594098392447637984754747057901/681031712307069356981423191884607846830058707615744000 | 0.088662181 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | same q | 1 | 284158942566855469083110051449/617213611848218223687814330680606720 … 1326075065346684369042281086233/2880330188625018377209800209842831360 | 0.84705934 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | same q | 2 | 58279307556967213055788738697767773623505442511/1532321352690906053208202181740367655367632092135424000 … 932468920948387543578286620092432606929822094683/24517141643054496851331234907845882485882113474166784000 | 0.069976551 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 2 | 1 | 2324931282324441925576708631473/17281981131750110263258801259056988160 … 70452463107048333500100415403/523696397931821523129054583607787520 | 0.24751675 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 2 | 2 | 608660976069174393924709943594491106782959397361/49034283286108993702662469815691764971764226948333568000 … 1623095936381329768789449454535433505841145137/130758088762957316540433252841844706591371271862222848 | 0.022838293 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 4 | 1 | 2189273926390551186989270659/19287925370256819490244197833768960 … 17832631256855335849718105339/157108919379546456938716375082336256 | 0.20883467 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 4 | 2 | 37188094748910943448223331754704940326808039051/3502448806150642407333033558263697497983159067738112000 … 32539582909911092352903765401385351405173910983/3064642705381812106416404363480735310735264184270848000 | 0.019535302 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 8 | 1 | 120374648790525919265041180181/1234427223696436447375628661361213440 … 877731814205997890436032083/9001031839453182428780625655758848 | 0.1794145 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 8 | 2 | 12612485720855040770165385090173649062311574363/1362063424614138713962846383769215693660117415231488000 … 227024743012302868548643732551273912075343353041/24517141643054496851331234907845882485882113474166784000 | 0.017036931 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 16 | 1 | 398478257842577581307837300183/4320495282937527565814700314764247040 … 796956515789231702578977138779/8640990565875055131629400629528494080 | 0.16969111 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 16 | 2 | 218979428385484861763577536848761981368055444979/24517141643054496851331234907845882485882113474166784000 … 36496571403732832741540722962818368386965076581/4086190273842416141888539151307647080980352245694464000 | 0.016433175 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 32 | 1 | 501138330187707246080736510591/5760660377250036754419600419685662720 … 1503414990771274818168814608599/17281981131750110263258801259056988160 | 0.16005651 | True |
| 184 | primorial-30030 | invL_chi_neg4 | 900 | 32 | 2 | 12235711049885736178935380901795255054289586689/1400979522460256962933213423305478999193263627095244800 … 142749962273275011878023977806376794935868521043/16344761095369664567554156605230588323921408982777856000 | 0.016068873 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | reflection | 1 | 388551384634176863843249914531/822951482464290964917085774240808960 … 2719859692491278313518325455149/5760660377250036754419600419685662720 | 0.86868482 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | reflection | 2 | 1683796112388309460246632636271803635366453590799/49034283286108993702662469815691764971764226948333568000 … 1683796112443679786673783357565855861095464991143/49034283286108993702662469815691764971764226948333568000 | 0.063179717 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | same q | 1 | 455207340274817879744107078777/1152132075450007350883920083937132544 … 2276036701426129665336111447317/5760660377250036754419600419685662720 | 0.72693402 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | same q | 2 | 467064299239366731446216615561287239212932383851/16344761095369664567554156605230588323921408982777856000 … 66723471322546215274561931808472092541324216757/2334965870767094938222022372175798331988772711825408000 | 0.052575826 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 2 | 1 | 85933376144639773811861938051/288033018862501837720980020984283136 … 39060625521473539610291245783/130924099482955380782263645901946880 | 0.54891817 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 2 | 2 | 173752806707633371060574322529645387059349570139/8172380547684832283777078302615294161960704491388928000 … 3545975647282893036702709715890899823418737487/166783276483363924158715883726842737999198050844672000 | 0.039117514 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 4 | 1 | 106811719836069830827832256633/523696397931821523129054583607787520 … 234985783649761681144346175279/1152132075450007350883920083937132544 | 0.37525572 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 4 | 2 | 231599355485767988394091585436239189789872765809/16344761095369664567554156605230588323921408982777856000 … 231599355504224763869808492534256598366209899257/16344761095369664567554156605230588323921408982777856000 | 0.026070345 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 8 | 1 | 2635996283851115391800250044119/17281981131750110263258801259056988160 … 527199256801447238329395640883/3456396226350022052651760251811397632 | 0.28063334 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 8 | 2 | 24160294437227660432255995063293355737745282771/2334965870767094938222022372175798331988772711825408000 … 33824412215810079700301774508214179748110822569/3268952219073932913510831321046117664784281796555571200 | 0.01903749 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 16 | 1 | 619120467784598379035016882537/5760660377250036754419600419685662720 … 88445781119519806521513276567/822951482464290964917085774240808960 | 0.19773834 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 16 | 2 | 329218565837235686546523730441064725099162000801/49034283286108993702662469815691764971764226948333568000 … 65843713178521202594734890347023390165634680229/9806856657221798740532493963138352994352845389666713600 | 0.012353001 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 32 | 1 | 477429313746182820286161772593/5760660377250036754419600419685662720 … 13640837537092088197192509315/164590296492858192983417154848161792 | 0.15248419 | True |
| 185 | primorial-30030 | invL_chi_pos12 | 12 | 32 | 2 | 3809089813421638070623452564328470064677174481/778321956922364979407340790725266110662924237275136000 … 2051048361546440383559215665356802049604046091/419096438342811911988568118082835598049266896994304000 | 0.0090042996 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | reflection | 1 | 146279252194586701189818035699/308606805924109111843907165340303360 … 102395476538162200830956726993/216024764146876378290735015738212352 | 0.87209789 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | reflection | 2 | 56116121864774906975253419643628781995809409601/1634476109536966456755415660523058832392140898277785600 … 280580609333102922614125551767152614267215614729/8172380547684832283777078302615294161960704491388928000 | 0.063167993 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | same q | 1 | 195539311509991798515453230563/540061910367190945726837539345530880 … 782157246059482294042653942289/2160247641468763782907350157382123520 | 0.66615998 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | same q | 2 | 11953477354780110514294787175045994598729346107/454021141538046237987615461256405231220039138410496000 … 478139094211711948878143605999636904589548437/18160845661521849519504618450256209248801565536419840 | 0.048440229 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 2 | 1 | 113550105048347391328877993393/493770889478574578950251464544485376 … 3974253676848279496357457929051/17281981131750110263258801259056988160 | 0.42310686 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 2 | 2 | 790580427467391105673245274099992235680474600899/49034283286108993702662469815691764971764226948333568000 … 112940061074680204585770856484863494487069428749/7004897612301284814666067116527394995966318135476224000 | 0.029664309 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 4 | 1 | 678040015471003749097804944449/4320495282937527565814700314764247040 … 678040015510033949059486984523/4320495282937527565814700314764247040 | 0.28874189 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 4 | 2 | 262636734774573380858298769555616296215591279031/24517141643054496851331234907845882485882113474166784000 … 262636734802258544071874130202642409080096979203/24517141643054496851331234907845882485882113474166784000 | 0.019709411 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 8 | 1 | 625137725016588940012388362417/5760660377250036754419600419685662720 … 625137725068629206627964415849/5760660377250036754419600419685662720 | 0.19966017 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 8 | 2 | 111290917449264615499518374525577985226286977749/16344761095369664567554156605230588323921408982777856000 … 111290917467721390975235281623595393802624111197/16344761095369664567554156605230588323921408982777856000 | 0.012527637 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 16 | 1 | 143627192036582559463251318475/1728198113175011026325880125905698816 … 102590851465853313891374381789/1234427223696436447375628661361213440 | 0.15290833 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 16 | 2 | 773643911290854265332795055091863188492801259/157161164378554466995713044281063349268475086372864000 … 314292839034006324493467159482699922576517439/63846723028787752217008424239181985640318003838976000 | 0.0090569898 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 32 | 1 | 100005350046771602417203620143/1571089193795464569387163750823362560 … 1100058850670608426435967981869/17281981131750110263258801259056988160 | 0.11711443 | True |
| 186 | primorial-30030 | invL_chi_pos12 | 24 | 32 | 2 | 3572255877459369276378107119033850941343167633/1089650739691310971170277107015372554928093932185190400 … 17861279393449104873796171294508390898828215981/5448253698456554855851385535076862774640469660925952000 | 0.0060317488 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | reflection | 1 | 235407402418220462142262782829/493770889478574578950251464544485376 … 8239259084793836974825925559311/17281981131750110263258801259056988160 | 0.87716771 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | reflection | 2 | 340049661775881333662665633444215233077472067053/9806856657221798740532493963138352994352845389666713600 … 1700248308934776994740478888515128391116371735609/49034283286108993702662469815691764971764226948333568000 | 0.063797039 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | same q | 1 | 2570774471736645675872762764171/8640990565875055131629400629528494080 … 2570774471814706075796126844319/8640990565875055131629400629528494080 | 0.5473794 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | same q | 2 | 555783141910933033776487408305974828945520953393/24517141643054496851331234907845882485882113474166784000 … 111156628387723639398012553790600188362005330713/4903428328610899370266246981569176497176422694833356800 | 0.041708401 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 2 | 1 | 2172842929054078221667416208381/17281981131750110263258801259056988160 … 15194705798672720430168841739/120853014907343428414397211601797120 | 0.23132513 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 2 | 2 | 15008922197902833894801980952860550462806648551/1816084566152184951950461845025620924880156553641984000 … 15008922199953586725437192852640262526844107823/1816084566152184951950461845025620924880156553641984000 | 0.015205526 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 4 | 1 | 1460225625584238549548517908393/17281981131750110263258801259056988160 … 208603660820051335627892295527/2468854447392872894751257322722426880 | 0.15545849 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 4 | 2 | 11869171351037964558611805794152474030397544131/2334965870767094938222022372175798331988772711825408000 … 16616839895144505477199909531416945357823988473/3268952219073932913510831321046117664784281796555571200 | 0.0093525032 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 8 | 1 | 15894829081192179659990037463/246885444739287289475125732272242688 … 556319017919786688023015391353/8640990565875055131629400629528494080 | 0.11845363 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 8 | 2 | 20979466774761507487825794869394989397446848789/6129285410763624212832808726961470621470528368541696000 … 201725642131565368184804182991841515515127633/58935436641957925123392391605398755975678157389824000 | 0.0062975642 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 16 | 1 | 22527653953040665020952134981/411475741232145482458542887120404480 … 157693577697304788454452971583/2880330188625018377209800209842831360 | 0.10073021 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 16 | 2 | 11499708098003575828234515261620464571602198139/4086190273842416141888539151307647080980352245694464000 … 11499708102617769697163742036124816715686481501/4086190273842416141888539151307647080980352245694464000 | 0.0051779307 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 32 | 1 | 46067704039648410540039376327/1080123820734381891453675078691061760 … 92135408098811921060919772691/2160247641468763782907350157382123520 | 0.078471333 | True |
| 187 | primorial-30030 | invL_chi_pos12 | 120 | 32 | 2 | 587760238492830043931810397151476787823696467/306464270538181210641640436348073531073526418427084800 … 11755204776777891682030048104786063972600354383/6129285410763624212832808726961470621470528368541696000 | 0.0035286482 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | reflection | 1 | 2832539784436041462382473242711/5760660377250036754419600419685662720 … 2832539784488081728998049296143/5760660377250036754419600419685662720 | 0.90467325 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | reflection | 2 | 12158624882279178193626652289059283202638741783/333566552966727848317431767453685475998396101689344000 … 119154523850027301392684573852384457101127096163/3268952219073932913510831321046117664784281796555571200 | 0.067064079 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | same q | 1 | 1044528958407430435264216514537/2880330188625018377209800209842831360 … 1044528958433450568572004541253/2880330188625018377209800209842831360 | 0.66721563 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | same q | 2 | 28634919757322105179239479050874084908794421321/980685665722179874053249396313835299435284538966671360 … 715872993960737792694562336918878235584366233197/24517141643054496851331234907845882485882113474166784000 | 0.053722244 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 2 | 1 | 30899311841151589826946060317/314217838759092913877432750164672512 … 1699462151419458240328761477731/17281981131750110263258801259056988160 | 0.18092808 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 2 | 2 | 4213534167346267414003563916714855844420609647/538838277869329601128159008963645768920486010421248000 … 383431609283880661101475037715104107571286878221/49034283286108993702662469815691764971764226948333568000 | 0.014387194 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 4 | 1 | 219689706670495524071486016647/2880330188625018377209800209842831360 … 219689706696515657379274043363/2880330188625018377209800209842831360 | 0.14033159 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 4 | 2 | 378299164479589083097174466948485888687505649/64860163076863748283945065893772175888577019772928000 … 2648094151869811789339024243584329236821904361/454021141538046237987615461256405231220039138410496000 | 0.010731127 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 8 | 1 | 1264429895507987943553496168773/17281981131750110263258801259056988160 … 1264429895664108743400224329069/17281981131750110263258801259056988160 | 0.13461369 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 8 | 2 | 271001563857918707092728410946905790323423725361/49034283286108993702662469815691764971764226948333568000 … 54200312782657806703975826448191603210487025141/9806856657221798740532493963138352994352845389666713600 | 0.010168572 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 16 | 1 | 157044450325356015482002485769/2468854447392872894751257322722426880 … 1099311152433612908220745560679/17281981131750110263258801259056988160 | 0.11703483 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 16 | 2 | 6874243316555626765905395173510576600995781627/1400979522460256962933213423305478999193263627095244800 … 240598516134817263233839552366922406763863757289/49034283286108993702662469815691764971764226948333568000 | 0.0090277831 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 32 | 1 | 1066678795329330606270007336859/17281981131750110263258801259056988160 … 213335759097090281223347099431/3456396226350022052651760251811397632 | 0.11356072 | True |
| 188 | primorial-30030 | invL_chi_pos12 | 720 | 32 | 2 | 47131748517194893008956786507586905068937220691/9806856657221798740532493963138352994352845389666713600 … 235658742641344791471934653831986751073697503799/49034283286108993702662469815691764971764226948333568000 | 0.008842432 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | reflection | 1 | 8268359985488070727328630778601/17281981131750110263258801259056988160 … 8268359985644191527175358938897/17281981131750110263258801259056988160 | 0.88026585 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | reflection | 2 | 585052987359407340974798718750402066513703829363/16344761095369664567554156605230588323921408982777856000 … 585052987377864116450515625848419475090040962811/16344761095369664567554156605230588323921408982777856000 | 0.065857407 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | same q | 1 | 1591818130712316927204843198137/4320495282937527565814700314764247040 … 1591818130751347127166525238211/4320495282937527565814700314764247040 | 0.67787235 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | same q | 2 | 60996203492374818736394989173326603491342492519/2043095136921208070944269575653823540490176122847232000 … 23460078267185352181099847138684145985917167/785805821892772334978565221405316746342375431864320 | 0.054929067 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 2 | 1 | 643938335630909965022278669347/5760660377250036754419600419685662720 … 643938335682950231637854722779/5760660377250036754419600419685662720 | 0.20566482 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 2 | 2 | 472897644481966666764837231866377725086699406949/49034283286108993702662469815691764971764226948333568000 … 42990694957939726653817086650948177346882800663/4457662116918999427514769983244705906524020631666688000 | 0.017744155 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 4 | 1 | 1756147501167992568714285457351/17281981131750110263258801259056988160 … 1756147501324113368561013617647/17281981131750110263258801259056988160 | 0.18696291 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 4 | 2 | 8861001866922652038642483437715963562048094641/1000699658900183544952295302361056427995188305068032000 … 434189091534580276320632409742134440269368037753/49034283286108993702662469815691764971764226948333568000 | 0.016291725 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 8 | 1 | 16958178730879638247835098901/196386149224433071173395468852920320 … 46634991514797780176756776987/540061910367190945726837539345530880 | 0.15887529 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 8 | 2 | 146495172937207238593385463145719879596905877/19049838106491450544934914458310709002239404408832000 … 20948809733096764364806939079507510878413729319/2724126849228277427925692767538431387320234830462976000 | 0.014148814 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 16 | 1 | 93933138076903445247200054389/1152132075450007350883920083937132544 … 469665690436557492851576325377/5760660377250036754419600419685662720 | 0.1500046 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 16 | 2 | 32969400843351748488710956011502582704553813253/4457662116918999427514769983244705906524020631666688000 … 362663409332239559802971237420580635479103346127/49034283286108993702662469815691764971764226948333568000 | 0.013607925 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 32 | 1 | 89198877777748135749536791731/1152132075450007350883920083937132544 … 445994388940780945363260012087/5760660377250036754419600419685662720 | 0.14244432 | True |
| 189 | primorial-30030 | invL_chi_pos12 | 900 | 32 | 2 | 10107390049576419147146803903904574571916638663/1400979522460256962933213423305478999193263627095244800 … 353758651790544996577288857930712335746093753549/49034283286108993702662469815691764971764226948333568000 | 0.013273799 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | reflection | 1 | 700900678611870240283516227703/1440165094312509188604900104921415680 … 700900678624880306937410241061/1440165094312509188604900104921415680 | 0.89543116 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | reflection | 2 | 871397184620908173994479718662735108215421825233/24517141643054496851331234907845882485882113474166784000 … 174279436929718667441611015861952244215985505081/4903428328610899370266246981569176497176422694833356800 | 0.065393461 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | same q | 1 | 1169286802345988529982355085455/3456396226350022052651760251811397632 … 531494001080551222705318507961/1571089193795464569387163750823362560 | 0.62242285 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | same q | 2 | 402408025741583763476458763022297007308382664813/16344761095369664567554156605230588323921408982777856000 … 30954463520003118380936590009254955068055369097/1257289315028435735965704354248506794147800690982912000 | 0.045297691 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 2 | 1 | 1836720847272415113001723465477/8640990565875055131629400629528494080 … 367344169470095102585017509125/1728198113175011026325880125905698816 | 0.39108182 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 2 | 2 | 30157564776940660731145021729067308143044911199/2043095136921208070944269575653823540490176122847232000 … 376969559740596970820120438953993552688588161/25538689211515100886803369695672794256127201535590400 | 0.027157869 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 4 | 1 | 215288647162763536634385614341/1571089193795464569387163750823362560 … 2368175118946519702824969918047/17281981131750110263258801259056988160 | 0.25212058 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 4 | 2 | 439549610759353563151235368618162644690980875151/49034283286108993702662469815691764971764226948333568000 … 87909922162944777915677217982442974083998455099/9806856657221798740532493963138352994352845389666713600 | 0.016492864 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 8 | 1 | 463599083345904970536441185021/4320495282937527565814700314764247040 … 13245688096712433442803520717/123442722369643644737562866136121344 | 0.19742268 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 8 | 2 | 23659284386009331748829457027293302522761078209/3502448806150642407333033558263697497983159067738112000 … 33122998145950097091076311967615846104766649527/4903428328610899370266246981569176497176422694833356800 | 0.012428474 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 16 | 1 | 68723436715644269572599834223/864099056587505513162940062952849408 … 343617183617251547824681211189/4320495282937527565814700314764247040 | 0.14632864 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 16 | 2 | 7042854861518030088529103490866631228794700541/1532321352690906053208202181740367655367632092135424000 … 2561038132090310105228204920474823011936838837/557207764614874928439346247905588238315502578958336000 | 0.0084564267 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 32 | 1 | 5975530586535482145292015411/98193074612216535586697734426460160 … 131461672923295707177265359079/2160247641468763782907350157382123520 | 0.11196534 | True |
| 190 | primorial-30030 | invL_chi_pos12 | 30 | 32 | 2 | 74164980543319462140732251829579450480318554741/24517141643054496851331234907845882485882113474166784000 … 74164980571004625354307612476605563344824254913/24517141643054496851331234907845882485882113474166784000 | 0.0055656649 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | reflection | 1 | 128066260786149185578009200007/265876632796155542511673865523953664 … 1189186707322259694631046594393/2468854447392872894751257322722426880 | 0.88622208 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | reflection | 2 | 133397605476245518893585535429527260448111938579/3771867945085307207897113062745520382443402072948736000 … 1734168871246562072043762681877906611554466601871/49034283286108993702662469815691764971764226948333568000 | 0.065069813 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | same q | 1 | 527016407969947788346337573315/1728198113175011026325880125905698816 … 2635082039927799341655051946723/8640990565875055131629400629528494080 | 0.56107202 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | same q | 2 | 9179705182555381335099211425450476050440070267/383080338172726513302050545435091913841908023033856000 … 29375056585561478432996244593792829004633509863/1225857082152724842566561745392294124294105673708339200 | 0.044088658 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 2 | 1 | 1856196649817781397734497347391/17281981131750110263258801259056988160 … 1856196649973902197581225507687/17281981131750110263258801259056988160 | 0.19761434 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 2 | 2 | 118285718203826077903903715084479337165638009807/16344761095369664567554156605230588323921408982777856000 … 2150649422223324606902193130590849922581366241/297177474461266628500984665549647060434934708777779200 | 0.013315017 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 4 | 1 | 43540110070113971171208465203/540061910367190945726837539345530880 … 174160440299970984665674880849/2160247641468763782907350157382123520 | 0.1483317 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 4 | 2 | 2677558412138266942279343229534588299754688501/490342832861089937026624698156917649717642269483335680 … 66938960317299255163771261061877763926120062611/12258570821527248425665617453922941242941056737083392000 | 0.010046785 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 8 | 1 | 384927340036482076935677293561/5760660377250036754419600419685662720 … 384927340088522343551253346993/5760660377250036754419600419685662720 | 0.12294036 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 8 | 2 | 5331050550541247512300152749186719933121078711/1257289315028435735965704354248506794147800690982912000 … 69303657175492993135618892837444767706911156691/16344761095369664567554156605230588323921408982777856000 | 0.0078012749 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 16 | 1 | 1098451105925798334914403854999/17281981131750110263258801259056988160 … 31384317316626260993175200437/493770889478574578950251464544485376 | 0.11694326 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 16 | 2 | 39724661183159451650666612079710855808591666863/9806856657221798740532493963138352994352845389666713600 … 18056664179197053152771252881146045888360884969/4457662116918999427514769983244705906524020631666688000 | 0.0074527813 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 32 | 1 | 122476777798801943077901204341/2160247641468763782907350157382123520 … 8748341272736931647053016027/154303402962054555921953582670151680 | 0.10431295 | True |
| 191 | primorial-30030 | invL_chi_pos12 | 210 | 32 | 2 | 5899921684603403514705349888969905125892780893/1751224403075321203666516779131848748991579533869056000 … 41299451806066406209725129546302392313502316337/12258570821527248425665617453922941242941056737083392000 | 0.0061985834 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | unsigned | 1 | 4935573575031967359401067137051/5760660377250036754419600419685662720 … 4935573575084007626016643190483/5760660377250036754419600419685662720 | 1.5763526 | False |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | unsigned | 2 | 3104584470278341275157429017473166176278711895233/49034283286108993702662469815691764971764226948333568000 … 443512067190530228797797105538174057429674756511/7004897612301284814666067116527394995966318135476224000 | 0.11649081 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | reflection | 1 | 1010629258149005306059919978753/2160247641468763782907350157382123520 … 101062925816852040604076099879/216024764146876378290735015738212352 | 0.86074861 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | reflection | 2 | 31126852892860976905207339638651825298125848881/908042283076092475975230922512810462440078276820992000 … 31126852893886353320524945588541681330144578517/908042283076092475975230922512810462440078276820992000 | 0.063069174 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | same q | 1 | 5711258543915884687348118116747/17281981131750110263258801259056988160 … 5711258544072005487194846277043/17281981131750110263258801259056988160 | 0.60803181 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | same q | 2 | 429969623071562963203972041841370697895610423291/16344761095369664567554156605230588323921408982777856000 … 429969623090019738679688948939388106471947556739/16344761095369664567554156605230588323921408982777856000 | 0.048400205 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 2 | 1 | 1432819008473494323975087235759/17281981131750110263258801259056988160 … 286563801725923024764363079211/3456396226350022052651760251811397632 | 0.15254073 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 2 | 2 | 272819658879563981037997616641850700808934910623/49034283286108993702662469815691764971764226948333568000 … 272819658934934307465148337935902926537946310967/49034283286108993702662469815691764971764226948333568000 | 0.010236791 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 4 | 1 | 4651820482505998483524755573/67507738795898868215854692418191360 … 148858255459707051453633198373/2160247641468763782907350157382123520 | 0.12678194 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 4 | 2 | 22180131376973433800393959894821656251961716931/4903428328610899370266246981569176497176422694833356800 … 110900656912552332215545160121134394124314284827/24517141643054496851331234907845882485882113474166784000 | 0.0083224709 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 8 | 1 | 72915355458803929636565486927/1234427223696436447375628661361213440 … 510407488289687907379322488637/8640990565875055131629400629528494080 | 0.10867797 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 8 | 2 | 30483560047797782396236303912972295094774191377/8172380547684832283777078302615294161960704491388928000 … 30483560057026170134094757461980999382942758101/8172380547684832283777078302615294161960704491388928000 | 0.0068628595 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 16 | 1 | 69203932216552550071794337963/1440165094312509188604900104921415680 … 69203932229562616725688351321/1440165094312509188604900104921415680 | 0.088411039 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 16 | 2 | 35981485943868984319705527177551593614026078873/12258570821527248425665617453922941242941056737083392000 … 35981485957711565926493207501064650046278928959/12258570821527248425665617453922941242941056737083392000 | 0.0054004165 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 32 | 1 | 775634116229128182939078407093/17281981131750110263258801259056988160 … 775634116385248982785806567389/17281981131750110263258801259056988160 | 0.082575532 | True |
| 192 | primorial-30030 | invL_chi_pos12 | 450 | 32 | 2 | 14997205812480392049972804343628645375319902557/5448253698456554855851385535076862774640469660925952000 … 14997205818632650541878440042967781567432280373/5448253698456554855851385535076862774640469660925952000 | 0.005064552 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | unsigned | 1 | 4179172176047927070079131162719/2468854447392872894751257322722426880 … 29254205232647707130640277048919/17281981131750110263258801259056988160 | 3.1144602 | False |
| 193 | primorial-30030 | mobius_zeta | 12 | unsigned | 2 | 884982515330526062947874197359807796238554325803/7004897612301284814666067116527394995966318135476224000 … 247795104296976583835792749779977579837370702679/1961371331444359748106498792627670598870569077933342720 | 0.23244537 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | reflection | 1 | 206720350414938120349758342161/196386149224433071173395468852920320 … 9095695418413386115432546510027/8640990565875055131629400629528494080 | 1.9366912 | False |
| 193 | primorial-30030 | mobius_zeta | 12 | reflection | 2 | 638888836661456123962467447968282686143555279431/8172380547684832283777078302615294161960704491388928000 … 63888883667991148317241734179841350652095316049/817238054768483228377707830261529416196070449138892800 | 0.14383505 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | same q | 1 | 1116288377748495966987553961867/1440165094312509188604900104921415680 … 446515351109805641464566881743/576066037725003675441960041968566272 | 1.4261071 | False |
| 193 | primorial-30030 | mobius_zeta | 12 | same q | 2 | 127957505125743124102189900935694550896040945567/2228831058459499713757384991622352953262010315833344000 … 703766278219270221376969295891516260494322022207/12258570821527248425665617453922941242941056737083392000 | 0.10562741 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 2 | 1 | 231180138261103523272337347631/540061910367190945726837539345530880 … 336262019303069562945507001549/785544596897732284693581875411681280 | 0.78758054 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 2 | 2 | 1069046520252198745376152834150997865715556747/34289708591684610980882846024959276204030927935897600 … 54597733002549155755271354136311138222772622663/1751224403075321203666516779131848748991579533869056000 | 0.057361542 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 4 | 1 | 925277988559936758929748891373/3456396226350022052651760251811397632 … 4626389943111901434735103366751/17281981131750110263258801259056988160 | 0.49253456 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 4 | 2 | 929685424195831318721705022947806301763876364757/49034283286108993702662469815691764971764226948333568000 … 929685424306563473981404385928591224028263651111/49034283286108993702662469815691764971764226948333568000 | 0.034883833 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 8 | 1 | 37105335069258730966774167133/189911880568682530365481332517109760 … 3376585491614762158062808118989/17281981131750110263258801259056988160 | 0.35947793 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 8 | 2 | 669536034195703200795943483487560952042729155247/49034283286108993702662469815691764971764226948333568000 … 51502771869725796619664834343718913408239726277/3771867945085307207897113062745520382443402072948736000 | 0.025122458 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 16 | 1 | 48219575485247960602599307501/360041273578127297151225026230353920 … 385756603934019958168520944989/2880330188625018377209800209842831360 | 0.24641044 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 16 | 2 | 54104410963939634527451359467155755305629132263/6129285410763624212832808726961470621470528368541696000 … 216417643911124615739655119359015482354710172229/24517141643054496851331234907845882485882113474166784000 | 0.016240928 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 32 | 1 | 649676403628227227261479970321/5760660377250036754419600419685662720 … 649676403732299773956932940283/5760660377250036754419600419685662720 | 0.20749748 | True |
| 193 | primorial-30030 | mobius_zeta | 12 | 32 | 2 | 71836638469727511126759838009011103267329917849/9806856657221798740532493963138352994352845389666713600 … 359183192459369710893498553025840438601036875599/49034283286108993702662469815691764971764226948333568000 | 0.01347734 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | unsigned | 1 | 4179172176047927070079131162719/2468854447392872894751257322722426880 … 29254205232647707130640277048919/17281981131750110263258801259056988160 | 3.1144602 | False |
| 194 | primorial-30030 | mobius_zeta | 24 | unsigned | 2 | 884982515330526062947874197359807796238554325803/7004897612301284814666067116527394995966318135476224000 … 247795104296976583835792749779977579837370702679/1961371331444359748106498792627670598870569077933342720 | 0.23244537 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | reflection | 1 | 425877424463059695011584799797/432049528293752756581470031476424704 … 774322589947027520024988677353/785544596897732284693581875411681280 | 1.8135899 | False |
| 194 | primorial-30030 | mobius_zeta | 24 | reflection | 2 | 594737788445509205324624767598270703077877539111/8172380547684832283777078302615294161960704491388928000 … 59473778846396456453457466142840152345527542017/817238054768483228377707830261529416196070449138892800 | 0.13389518 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | same q | 1 | 106207406711633613334704350527/164590296492858192983417154848161792 … 3717259235011249013410105238407/5760660377250036754419600419685662720 | 1.1872402 | False |
| 194 | primorial-30030 | mobius_zeta | 24 | same q | 2 | 13792522580153172088462858078648852287940310959/290143688083485169838239466365040029418723236380672000 … 93237452646264729528396895130897638357051993537/1961371331444359748106498792627670598870569077933342720 | 0.087461834 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 2 | 1 | 891649406422247217366886856107/2880330188625018377209800209842831360 … 27864043952321359084831666909/90010318394531824287806256557588480 | 0.56956049 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 2 | 2 | 5485291575931187559376680916944134919544834717/247647895384388857084153887958039217029112257314816000 … 1131341387651153429183627275558045454514858917/51077378423030201773606739391345588512254403071180800 | 0.04075239 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 4 | 1 | 250404381995312691511364479559/1234427223696436447375628661361213440 … 9959265193882373071720061431/49096537306108267793348867213230080 | 0.3732196 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 4 | 2 | 175449498502106618084595354471924243701537707319/12258570821527248425665617453922941242941056737083392000 … 70179799411915862759808078086848189707053811563/4903428328610899370266246981569176497176422694833356800 | 0.026332997 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 8 | 1 | 331762112202976067824642766081/2468854447392872894751257322722426880 … 2322334785733050114858858272453/17281981131750110263258801259056988160 | 0.24724032 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 8 | 2 | 435103364575518472139479805755158976448230380953/49034283286108993702662469815691764971764226948333568000 … 435103364686250627399179168735943898712617667307/49034283286108993702662469815691764971764226948333568000 | 0.016326031 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 16 | 1 | 489959593387467315593446346621/4320495282937527565814700314764247040 … 195983837386208690246014429637/1728198113175011026325880125905698816 | 0.20864824 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 16 | 2 | 7555690834688568256998121244538945767907689387/1021547568460604035472134787826911770245088061423616000 … 1343233926576975672576330306365386367125764359/181608456615218495195046184502562092488015655364198400 | 0.013608291 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 32 | 1 | 1549249469585130349117325079343/17281981131750110263258801259056988160 … 1549249469897347989203683989229/17281981131750110263258801259056988160 | 0.16493614 | True |
| 194 | primorial-30030 | mobius_zeta | 24 | 32 | 2 | 439719369871227694086103614040532321129433163/81048402125799989591177636058994652845891284212121600 … 266030218882824910181792049475306976547694349969/49034283286108993702662469815691764971764226948333568000 | 0.0099820363 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | unsigned | 1 | 4179172176047927070079131162719/2468854447392872894751257322722426880 … 29254205232647707130640277048919/17281981131750110263258801259056988160 | 3.1144602 | False |
| 195 | primorial-30030 | mobius_zeta | 120 | unsigned | 2 | 884982515330526062947874197359807796238554325803/7004897612301284814666067116527394995966318135476224000 … 247795104296976583835792749779977579837370702679/1961371331444359748106498792627670598870569077933342720 | 0.23244537 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | reflection | 1 | 2885429924246408413029201808227/2880330188625018377209800209842831360 … 51525534362472226542445148093/51434467654018185307317860890050560 | 1.8431312 | False |
| 195 | primorial-30030 | mobius_zeta | 120 | reflection | 2 | 912710023067082594334446296130038032312713527611/12258570821527248425665617453922941242941056737083392000 … 1825420046189531266298742273750468525757620698399/24517141643054496851331234907845882485882113474166784000 | 0.13698751 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | same q | 1 | 2834026293769600365172492032331/5760660377250036754419600419685662720 … 2834026293873672911867945002293/5760660377250036754419600419685662720 | 0.90514803 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | same q | 2 | 363482024932920099236150667986216115929405336023/9806856657221798740532493963138352994352845389666713600 … 259630017825047521634350386130266500273059138067/7004897612301284814666067116527394995966318135476224000 | 0.068193207 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 2 | 1 | 2917221947295733496312109621137/17281981131750110263258801259056988160 … 2917221947607951136398468531023/17281981131750110263258801259056988160 | 0.31057318 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 2 | 2 | 193004646147770402732738427414593104994487979643/16344761095369664567554156605230588323921408982777856000 … 9190697437365767673935153098802606940442082941/778321956922364979407340790725266110662924237275136000 | 0.021725871 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 4 | 1 | 1011989480647690771127899839043/8640990565875055131629400629528494080 … 505994740401899795585539646993/4320495282937527565814700314764247040 | 0.21547678 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 4 | 2 | 27317445908891496191678588765442686015880325499/3502448806150642407333033558263697497983159067738112000 … 19122212141760655097159980284849126324335592167/2451714164305449685133123490784588248588211347416678400 | 0.014350145 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 8 | 1 | 140915654884288139403158109053/1571089193795464569387163750823362560 … 1550072204039387173521098109469/17281981131750110263258801259056988160 | 0.16502373 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 8 | 2 | 13535624875612347371975948938379305503775659097/2334965870767094938222022372175798331988772711825408000 … 94749374166197150023731430228916779281225375797/16344761095369664567554156605230588323921408982777856000 | 0.010665612 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 16 | 1 | 157672977204559034097636137039/2160247641468763782907350157382123520 … 630691908974344956433724003099/8640990565875055131629400629528494080 | 0.1342894 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 16 | 2 | 54737223509201055561215080696530321226439066951/12258570821527248425665617453922941242941056737083392000 … 15639206724824026964611406126207586226438825297/3502448806150642407333033558263697497983159067738112000 | 0.0082154419 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 32 | 1 | 33907605924034066518616263671/617213611848218223687814330680606720 … 36515883314814288561831318949/664691581990388856279184663809884160 | 0.10107637 | True |
| 195 | primorial-30030 | mobius_zeta | 120 | 32 | 2 | 5433153203941652304093079977362921129347943281/1634476109536966456755415660523058832392140898277785600 … 3395720754770452591301911714618178253017199683/1021547568460604035472134787826911770245088061423616000 | 0.0061159141 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | unsigned | 1 | 4179172176047927070079131162719/2468854447392872894751257322722426880 … 29254205232647707130640277048919/17281981131750110263258801259056988160 | 3.1144602 | False |
| 196 | primorial-30030 | mobius_zeta | 720 | unsigned | 2 | 884982515330526062947874197359807796238554325803/7004897612301284814666067116527394995966318135476224000 … 247795104296976583835792749779977579837370702679/1961371331444359748106498792627670598870569077933342720 | 0.23244537 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | reflection | 1 | 695154213793358460516176834839/720082547156254594302450052460707840 … 2780616855225470115412433824337/2880330188625018377209800209842831360 | 1.7761796 | False |
| 196 | primorial-30030 | mobius_zeta | 720 | reflection | 2 | 447636718258002325022461845860116017289233425797/6129285410763624212832808726961470621470528368541696000 … 358109374617475075543939412986171306057825469273/4903428328610899370266246981569176497176422694833356800 | 0.13437048 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | same q | 1 | 6834323412104922981833119991/13847741291466434505816347162705920 … 1421539269769860253569015443109/2880330188625018377209800209842831360 | 0.90803918 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | same q | 2 | 989981533556908375628885359534545518283839515741/24517141643054496851331234907845882485882113474166784000 … 494990766806137226629367520512468989708016579459/12258570821527248425665617453922941242941056737083392000 | 0.07429255 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 2 | 1 | 1377395551484791610169543272437/8640990565875055131629400629528494080 … 68869777582045021510636136369/432049528293752756581470031476424704 | 0.29328047 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 2 | 2 | 178035258521736259316430841750160309005183053061/12258570821527248425665617453922941242941056737083392000 … 4624292429855046704710537207671598430422853887/318404436922785673393912141660336136180287187976192000 | 0.026721091 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 4 | 1 | 700593937402494900617922240887/5760660377250036754419600419685662720 … 700593937506567447313375210849/5760660377250036754419600419685662720 | 0.22375982 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 4 | 2 | 5336090147423866700964735754868969946676810681/495295790768777714168307775916078434058224514629632000 … 25155853557414045650248009652991092713590073513/2334965870767094938222022372175798331988772711825408000 | 0.019821957 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 8 | 1 | 150103208997048376066660880963/1728198113175011026325880125905698816 … 375258022570675350188241929879/4320495282937527565814700314764247040 | 0.15980283 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 8 | 2 | 5763680151902106447349278342839076096865203997/742943686153166571252461663874117651087336771944448000 … 31700240844689265065395977800680328721457562513/4086190273842416141888539151307647080980352245694464000 | 0.014273549 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 16 | 1 | 497292610403304594130549069281/5760660377250036754419600419685662720 … 497292610507377140826002039243/5760660377250036754419600419685662720 | 0.15882825 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 16 | 2 | 380094530030443150884947030690755993208410061729/49034283286108993702662469815691764971764226948333568000 … 34554048194652300558604217606503719588436122553/4457662116918999427514769983244705906524020631666688000 | 0.014261979 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 32 | 1 | 30192596711386262445890781971/392772298448866142346790937705840640 … 132847425561321318770555331661/1728198113175011026325880125905698816 | 0.14143198 | True |
| 196 | primorial-30030 | mobius_zeta | 720 | 32 | 2 | 10279243649677242957434806536308299496791681/1425498089601401061185605843819168700847846588416000 … 7366362982756874135615454962848287674063073529/1021547568460604035472134787826911770245088061423616000 | 0.013267299 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | unsigned | 1 | 4179172176047927070079131162719/2468854447392872894751257322722426880 … 29254205232647707130640277048919/17281981131750110263258801259056988160 | 3.1144602 | False |
| 197 | primorial-30030 | mobius_zeta | 900 | unsigned | 2 | 884982515330526062947874197359807796238554325803/7004897612301284814666067116527394995966318135476224000 … 247795104296976583835792749779977579837370702679/1961371331444359748106498792627670598870569077933342720 | 0.23244537 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | reflection | 1 | 4047011155821876084781827652961/4320495282937527565814700314764247040 … 1618804462359972197921366952173/1728198113175011026325880125905698816 | 1.723411 | False |
| 197 | primorial-30030 | mobius_zeta | 900 | reflection | 2 | 44455180673671823029221753056756299122582889/623449247121538381470597200453805021891471417016320 … 874099990023755259126997560223666962063882876551/12258570821527248425665617453922941242941056737083392000 | 0.13119258 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | same q | 1 | 1291374315125321824349977109257/2468854447392872894751257322722426880 … 1807924041237894082107239734937/3456396226350022052651760251811397632 | 0.96237573 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | same q | 2 | 240684791145396857117589769972898204621002774861/5448253698456554855851385535076862774640469660925952000 … 103150624781871612824667013939850893516829155243/2334965870767094938222022372175798331988772711825408000 | 0.081279183 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 2 | 1 | 476102993068547775968544344767/2468854447392872894751257322722426880 … 666544190358410414373233864651/3456396226350022052651760251811397632 | 0.35480802 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 2 | 2 | 8744434623184312651866039620461455518074788263/466993174153418987644404474435159666397754542365081600 … 23542708603720127787323936490493275683647180871/1257289315028435735965704354248506794147800690982912000 | 0.034451585 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 4 | 1 | 181460891360049853034000346709/1080123820734381891453675078691061760 … 22333648169792425297156649671/132938316398077771255836932761976832 | 0.30909893 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 4 | 2 | 15221131878843064606687558139635722179374210789/908042283076092475975230922512810462440078276820992000 … 131721333584656673721286458737357999992082479/7858058218927723349785652214053167463423754318643200 | 0.030841031 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 8 | 1 | 2473614058286294911824623606927/17281981131750110263258801259056988160 … 2473614058598512551910982516813/17281981131750110263258801259056988160 | 0.26334581 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 8 | 2 | 415916714376883565009762632735882916776267961/28591418825719529855779865781744469371291094430515200 … 713297165267087469251442278122824124535686839469/49034283286108993702662469815691764971764226948333568000 | 0.026764471 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 16 | 1 | 21637054297697497504459365347/164590296492858192983417154848161792 … 757296900523484959351530757107/5760660377250036754419600419685662720 | 0.24186995 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 16 | 2 | 678099503516373008127659485530790748233144074799/49034283286108993702662469815691764971764226948333568000 … 678099503627105163387358848511575670497531361153/49034283286108993702662469815691764971764226948333568000 | 0.025443778 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 32 | 1 | 2259884766198041789917261116347/17281981131750110263258801259056988160 … 2259884766510259430003620026233/17281981131750110263258801259056988160 | 0.24059177 | True |
| 197 | primorial-30030 | mobius_zeta | 900 | 32 | 2 | 61499262713659904646153288609843651809825699911/4457662116918999427514769983244705906524020631666688000 … 5411935119687928850939084301512520737379759883/392274266288871949621299758525534119774113815586668544 | 0.025383457 | True |

</details>


<details><summary>Owner classes and both parities at all primary anchors</summary>

Signed h=1 and h=2 intervals below have denominator 2 raised to the supplied bit count.

| chart | class | occupied groups | rows | bits | signed h1 ticks | signed h2 ticks |
|---|---|---|---|---|---|---|
| 0 | locked_complete | 40 | 111 | 68 | 3718616051791 … 3718616053989 | 1017859624999 … 1017859627308 |
| 0 | prime | 75 | 95 | 68 | -13411752919618 … -13411752917779 | 1415321907484 … 1415321909418 |
| 0 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 0 | q_mod4_1 | 51 | 86 | 68 | 7682531050885 … 7682531052505 | -1117921080683 … -1117921078977 |
| 0 | q_mod4_3 | 82 | 179 | 68 | -9640122213781 … -9640122210234 | 1889869049579 … 1889869053305 |
| 0 | rotating_complete | 77 | 132 | 68 | 14748432957803 … 14748432960333 | -2877745481494 … -2877745478832 |
| 1 | locked_complete | 19 | 103 | 68 | 2950395228763 … 2950395230761 | 1151792706650 … 1151792708751 |
| 1 | prime | 56 | 93 | 68 | -12262885000025 … -12262884998233 | 855448325199 … 855448327084 |
| 1 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 1 | q_mod4_1 | 33 | 84 | 68 | 12316108036292 … 12316108037878 | -1135165437847 … -1135165436177 |
| 1 | q_mod4_3 | 52 | 179 | 68 | -16351458891251 … -16351458887800 | 2627473770758 … 2627473774388 |
| 1 | rotating_complete | 40 | 119 | 68 | 19477169556036 … 19477169558303 | -2999814851945 … -2999814849559 |
| 2 | locked_complete | 4 | 88 | 68 | 10855962491962 … 10855962493598 | -489805759659 … -489805757935 |
| 2 | prime | 14 | 90 | 68 | 17233260594033 … 17233260595744 | -2504393856789 … -2504393854988 |
| 2 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 2 | q_mod4_1 | 12 | 85 | 68 | -31460507572029 … -31460507570405 | 2303821104881 … 2303821106590 |
| 2 | q_mod4_3 | 17 | 163 | 68 | 5104325431576 … 5104325434703 | 1304150124434 … 1304150127724 |
| 2 | rotating_complete | 1 | 9 | 68 | 10079779479597 … 10079779479768 | -870954528388 … -870954528208 |
| 3 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 3 | prime | 3 | 124 | 68 | -3023566392251 … -3023566389818 | 284028167946 … 284028170503 |
| 3 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 3 | q_mod4_1 | 9 | 93 | 68 | -1825323535829 … -1825323534047 | -324113859049 … -324113857174 |
| 3 | q_mod4_3 | 9 | 201 | 68 | -7388126066371 … -7388126062439 | 1808123166069 … 1808123170202 |
| 3 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 4 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 4 | prime | 3 | 114 | 68 | -15462771102056 … -15462771099888 | 1972014211917 … 1972014214199 |
| 4 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 4 | q_mod4_1 | 8 | 93 | 68 | 6449584962399 … 6449584964113 | -1169387704562 … -1169387702755 |
| 4 | q_mod4_3 | 10 | 161 | 68 | -24731973490817 … -24731973487791 | 3899770261158 … 3899770264345 |
| 4 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 5 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 5 | prime | 66 | 106 | 68 | -23179555988890 … -23179555986855 | 3392714262354 … 3392714264495 |
| 5 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 5 | q_mod4_1 | 48 | 73 | 68 | -51526622286830 … -51526622285422 | 5142501962955 … 5142501964436 |
| 5 | q_mod4_3 | 41 | 63 | 68 | 23418384308318 … 23418384309509 | -853031999227 … -853031997973 |
| 5 | rotating_complete | 75 | 121 | 68 | 8674028989607 … 8674028991925 | -496575709129 … -496575706690 |
| 6 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 6 | prime | 44 | 104 | 68 | -63743641663232 … -63743641661202 | 8410679783418 … 8410679785552 |
| 6 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 6 | q_mod4_1 | 32 | 74 | 68 | 33917293419782 … 33917293421181 | -3627422949398 … -3627422947925 |
| 6 | q_mod4_3 | 27 | 68 | 68 | -22189108737723 … -22189108736372 | 3026841584745 … 3026841586164 |
| 6 | rotating_complete | 39 | 109 | 68 | 59954416742594 … 59954416744743 | -6109799678062 … -6109799675804 |
| 7 | locked_complete | 1 | 19 | 68 | -10486608289170 … -10486608288808 | 1166197768011 … 1166197768392 |
| 7 | prime | 14 | 104 | 68 | -3982573946424 … -3982573944386 | 1829178185695 … 1829178187837 |
| 7 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 7 | q_mod4_1 | 12 | 80 | 68 | -34336630391925 … -34336630390415 | 3882350163791 … 3882350165381 |
| 7 | q_mod4_3 | 11 | 70 | 68 | -13262767153926 … -13262767152549 | 1958158061385 … 1958158062832 |
| 7 | rotating_complete | 1 | 15 | 68 | 7241208308489 … 7241208308794 | -638238703827 … -638238703507 |
| 8 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 8 | prime | 3 | 131 | 68 | -29780280780808 … -29780280778181 | 4586126892069 … 4586126894827 |
| 8 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 8 | q_mod4_1 | 8 | 108 | 68 | -15439423294634 … -15439423292569 | 1195565330573 … 1195565332746 |
| 8 | q_mod4_3 | 8 | 81 | 68 | -21843194851582 … -21843194849975 | 4105338549327 … 4105338551015 |
| 8 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 9 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 9 | prime | 3 | 136 | 68 | -91597755818277 … -91597755815697 | 10290853470929 … 10290853473645 |
| 9 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 9 | q_mod4_1 | 7 | 97 | 68 | 7346988812701 … 7346988814472 | -1140106313982 … -1140106312114 |
| 9 | q_mod4_3 | 8 | 91 | 68 | 45020682318886 … 45020682320622 | -3219423401469 … -3219423399642 |
| 9 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 10 | locked_complete | 9 | 51 | 68 | -29888827206132 … -29888827205131 | 2571497579471 … 2571497580523 |
| 10 | prime | 43 | 76 | 68 | -21574780134900 … -21574780133416 | 3849089962400 … 3849089963960 |
| 10 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 10 | q_mod4_1 | 24 | 88 | 68 | -22329329341168 … -22329329339468 | 2324847726141 … 2324847727929 |
| 10 | q_mod4_3 | 24 | 64 | 68 | -6040387608792 … -6040387607539 | 1284520548732 … 1284520550049 |
| 10 | rotating_complete | 19 | 55 | 68 | 30980652815284 … 30980652816334 | -2739092116518 … -2739092115413 |
| 11 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 11 | prime | 8 | 94 | 68 | -21712654313591 … -21712654311736 | 3378708429216 … 3378708431165 |
| 11 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 11 | q_mod4_1 | 10 | 75 | 68 | -10181359658111 … -10181359656735 | 585236460388 … 585236461839 |
| 11 | q_mod4_3 | 10 | 69 | 68 | -3599792273610 … -3599792272255 | 1068769451158 … 1068769452582 |
| 11 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 12 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 12 | prime | 5 | 104 | 68 | -19436566065427 … -19436566063375 | 2629023443850 … 2629023446006 |
| 12 | q_2 | 0 | 0 | 68 | 0 | 0 |
| 12 | q_mod4_1 | 8 | 75 | 68 | -16491898795845 … -16491898794436 | 970107468464 … 970107469948 |
| 12 | q_mod4_3 | 9 | 75 | 68 | 623828546584 … 623828548061 | 779358129451 … 779358131003 |
| 12 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 13 | locked_complete | 99 | 320 | 68 | 6105794283191 … 6105794289362 | -2083454967782 … -2083454961291 |
| 13 | prime | 66 | 106 | 68 | 454184966261206 … 454184966263241 | -42837335606845 … -42837335604704 |
| 13 | q_2 | 61 | 208 | 68 | 62674404995818 … 62674404999871 | -8079927493559 … -8079927489298 |
| 13 | q_mod4_1 | 48 | 73 | 68 | -182976847051009 … -182976847049601 | 15995688969280 … 15995688970761 |
| 13 | q_mod4_3 | 82 | 181 | 68 | -189636553624152 … -189636553620733 | 17411616715211 … 17411616718811 |
| 13 | rotating_complete | 75 | 121 | 68 | -298320975782151 … -298320975779833 | 26076946821153 … 26076946823592 |
| 14 | locked_complete | 49 | 240 | 68 | 35042498949669 … 35042498954313 | -6288788316370 … -6288788311486 |
| 14 | prime | 44 | 104 | 68 | 467906054947268 … 467906054949298 | -45382050584075 … -45382050581941 |
| 14 | q_2 | 32 | 166 | 68 | 62010911862222 … 62010911865455 | -7979810555666 … -7979810552267 |
| 14 | q_mod4_1 | 32 | 74 | 68 | -142418053602623 … -142418053601224 | 12434984178884 … 12434984180357 |
| 14 | q_mod4_3 | 48 | 160 | 68 | -243624571209513 … -243624571206398 | 23486309279929 … 23486309283204 |
| 14 | rotating_complete | 39 | 109 | 68 | -267309999593586 … -267309999591437 | 25021553691800 … 25021553694058 |
| 15 | locked_complete | 10 | 251 | 68 | -43669318737220 … -43669318732464 | 2293886883237 … 2293886888244 |
| 15 | prime | 14 | 104 | 68 | 469413817418885 … 469413817420923 | -45384843829119 … -45384843826977 |
| 15 | q_2 | 8 | 154 | 68 | 55502775634789 … 55502775637746 | -6967850808082 … -6967850804971 |
| 15 | q_mod4_1 | 12 | 80 | 68 | -191891343338626 … -191891343337116 | 17571971326696 … 17571971328286 |
| 15 | q_mod4_3 | 16 | 184 | 68 | -194231889447924 … -194231889444379 | 18080592364698 … 18080592368427 |
| 15 | rotating_complete | 1 | 15 | 68 | -39666020103370 … -39666020103065 | 3541493508447 … 3541493508767 |
| 16 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 16 | prime | 3 | 131 | 68 | 624369185449317 … 624369185451944 | -61615514753951 … -61615514751193 |
| 16 | q_2 | 2 | 204 | 68 | 81633310336591 … 81633310340597 | -10699231139559 … -10699231135349 |
| 16 | q_mod4_1 | 8 | 108 | 68 | -235098546190613 … -235098546188548 | 21563556360513 … 21563556362686 |
| 16 | q_mod4_3 | 9 | 169 | 68 | -264177546394110 … -264177546390744 | 24976398951465 … 24976398955000 |
| 16 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 17 | locked_complete | 0 | 0 | 68 | 0 | 0 |
| 17 | prime | 3 | 136 | 68 | 569531448211081 … 569531448213661 | -53378902472485 … -53378902469769 |
| 17 | q_2 | 2 | 214 | 68 | 64274124869597 … 64274124873630 | -8250300312983 … -8250300308736 |
| 17 | q_mod4_1 | 7 | 97 | 68 | -183886566014586 … -183886566012815 | 15754922781474 … 15754922783342 |
| 17 | q_mod4_3 | 10 | 209 | 68 | -286481500291673 … -286481500287702 | 25751273056713 … 25751273060893 |
| 17 | rotating_complete | 0 | 0 | 68 | 0 | 0 |
| 18 | locked_complete | 218 | 613 | 69 | 10624828845225 … 10624828861329 | -369194956682 … -369194939965 |
| 18 | prime | 388 | 471 | 69 | -5825673065327 … -5825673052847 | 933198907790 … 933198920741 |
| 18 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 18 | q_mod4_1 | 250 | 450 | 69 | -3236149965884 … -3236149954240 | 1033171094123 … 1033171106217 |
| 18 | q_mod4_3 | 481 | 1030 | 69 | 52026789081508 … 52026789108538 | -4844894193601 … -4844894165541 |
| 18 | rotating_complete | 496 | 845 | 69 | 45205757087314 … 45205757109149 | -4371878302813 … -4371878280133 |
| 19 | locked_complete | 110 | 563 | 69 | 10599728515164 … 10599728529706 | -365130916527 … -365130901422 |
| 19 | prime | 282 | 479 | 69 | 9215127725077 … 9215127737395 | -418904599170 … -418904586373 |
| 19 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 19 | q_mod4_1 | 160 | 433 | 69 | 17434858002356 … 17434858013407 | -1739742136794 … -1739742125310 |
| 19 | q_mod4_3 | 272 | 971 | 69 | 16283885128416 … 16283885153514 | -702620553752 … -702620527683 |
| 19 | rotating_complete | 290 | 782 | 69 | 15123396238008 … 15123396257888 | -1221011623672 … -1221011603010 |
| 20 | locked_complete | 34 | 796 | 69 | 41316690778526 … 41316690798906 | -3621473912877 … -3621473891701 |
| 20 | prime | 67 | 432 | 69 | 9913935389431 … 9913935400538 | -920844645920 … -920844634381 |
| 20 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 20 | q_mod4_1 | 46 | 466 | 69 | 952967323718 … 952967335765 | 217143295089 … 217143307602 |
| 20 | q_mod4_3 | 69 | 931 | 69 | 34421643123963 … 34421643147845 | -2547529575244 … -2547529550431 |
| 20 | rotating_complete | 29 | 325 | 69 | 16378765775287 … 16378765783419 | -1644631566235 … -1644631557778 |
| 21 | locked_complete | 4 | 470 | 69 | 48091697715600 … 48091697728132 | -4488999940781 … -4488999927779 |
| 21 | prime | 12 | 443 | 69 | 15857028827847 … 15857028839483 | -1387900017600 … -1387900005521 |
| 21 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 21 | q_mod4_1 | 16 | 498 | 69 | -15236143732535 … -15236143719629 | 2411442950399 … 2411442963803 |
| 21 | q_mod4_3 | 22 | 858 | 69 | 45872730579576 … 45872730602066 | -4512552854292 … -4512552830944 |
| 21 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 22 | locked_complete | 3 | 397 | 69 | 5528459033404 … 5528459041353 | -408900390847 … -408900382501 |
| 22 | prime | 10 | 466 | 69 | -2493640991575 … -2493640978958 | 428799417907 … 428799430990 |
| 22 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 22 | q_mod4_1 | 15 | 468 | 69 | 3876392178729 … 3876392191135 | 438465458610 … 438465471484 |
| 22 | q_mod4_3 | 21 | 855 | 69 | 33231829947568 … 33231829970316 | -2499040032215 … -2499040008612 |
| 22 | rotating_complete | 1 | 102 | 69 | 10135237800316 … 10135237803063 | -854267091205 … -854267088356 |
| 23 | locked_complete | 0 | 0 | 69 | 0 | 0 |
| 23 | prime | 277 | 450 | 69 | 19985620554279 … 19985620565878 | -1879006644870 … -1879006632821 |
| 23 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 23 | q_mod4_1 | 262 | 458 | 69 | 10288303921100 … 10288303933009 | -164720424553 … -164720412186 |
| 23 | q_mod4_3 | 251 | 378 | 69 | 44907930558295 … 44907930567878 | -4033586739044 … -4033586729083 |
| 23 | rotating_complete | 488 | 803 | 69 | 59512301793657 … 59512301814238 | -4535895341062 … -4535895319678 |
| 24 | locked_complete | 0 | 0 | 69 | 0 | 0 |
| 24 | prime | 235 | 463 | 69 | 61113173708226 … 61113173720405 | -5068273714760 … -5068273702118 |
| 24 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 24 | q_mod4_1 | 156 | 441 | 69 | 9813014493486 … 9813014504941 | -793492668990 … -793492657094 |
| 24 | q_mod4_3 | 158 | 398 | 69 | 4260011153867 … 4260011164244 | -217584030149 … -217584019374 |
| 24 | rotating_complete | 284 | 793 | 69 | 31874518959554 … 31874518979971 | -3043489791559 … -3043489770349 |
| 25 | locked_complete | 13 | 234 | 69 | 20391015105475 … 20391015111386 | -2104889171599 … -2104889165454 |
| 25 | prime | 67 | 476 | 69 | 26671252413085 … 26671252425711 | -2242541824088 … -2242541810986 |
| 25 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 25 | q_mod4_1 | 48 | 468 | 69 | 23236256521678 … 23236256533742 | -1439171481404 … -1439171468872 |
| 25 | q_mod4_3 | 46 | 416 | 69 | 25310772087329 … 25310772098287 | -2326797315110 … -2326797303736 |
| 25 | rotating_complete | 29 | 364 | 69 | 44786514058465 … 44786514067440 | -3604953066008 … -3604953056669 |
| 26 | locked_complete | 1 | 108 | 69 | 10013130996390 … 10013130999325 | -719328215831 … -719328212788 |
| 26 | prime | 12 | 482 | 69 | 31985560683186 … 31985560695797 | -2762915178956 … -2762915165863 |
| 26 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 26 | q_mod4_1 | 17 | 450 | 69 | 14381157118710 … 14381157130399 | -983359579514 … -983359567375 |
| 26 | q_mod4_3 | 16 | 400 | 69 | 26611268697848 … 26611268708199 | -2138884100134 … -2138884089383 |
| 26 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 27 | locked_complete | 1 | 114 | 69 | 1741203878950 … 1741203881189 | -103148523261 … -103148520908 |
| 27 | prime | 10 | 507 | 69 | 42029866095698 … 42029866108937 | -3946056418099 … -3946056404353 |
| 27 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 27 | q_mod4_1 | 16 | 440 | 69 | 9550136500366 … 9550136511970 | 182546716593 … 182546728637 |
| 27 | q_mod4_3 | 17 | 447 | 69 | 27661718557871 … 27661718569604 | -3118870388175 … -3118870375995 |
| 27 | rotating_complete | 1 | 110 | 69 | -6130249517376 … -6130249514462 | 563964565768 … 563964568792 |
| 28 | locked_complete | 52 | 236 | 69 | 20151538363486 … 20151538369577 | -2066873678418 … -2066873672091 |
| 28 | prime | 234 | 427 | 69 | 6865549560359 … 6865549571634 | -437245446678 … -437245434976 |
| 28 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 28 | q_mod4_1 | 133 | 456 | 69 | 11099161395959 … 11099161407780 | -181566754599 … -181566742322 |
| 28 | q_mod4_3 | 132 | 411 | 69 | 56796730192776 … 56796730203292 | -5393884178735 … -5393884167808 |
| 28 | rotating_complete | 177 | 556 | 69 | 50084860498818 … 50084860512983 | -3902167623569 … -3902167608848 |
| 29 | locked_complete | 11 | 336 | 69 | 4066321204406 … 4066321212704 | 142994970628 … 142994979262 |
| 29 | prime | 38 | 431 | 69 | 17303842830374 … 17303842841861 | -1114509951309 … -1114509939391 |
| 29 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 29 | q_mod4_1 | 31 | 482 | 69 | 11013668825797 … 11013668838559 | -485399478289 … -485399465045 |
| 29 | q_mod4_3 | 29 | 427 | 69 | 46287592497354 … 46287592508436 | -4423460974198 … -4423460962689 |
| 29 | rotating_complete | 8 | 170 | 69 | -577559749918 … -577559745599 | 72213235264 … 72213239753 |
| 30 | locked_complete | 3 | 179 | 69 | 7299746607803 … 7299746611968 | -499687739467 … -499687735123 |
| 30 | prime | 18 | 448 | 69 | 27557262287770 … 27557262299623 | -2548621051430 … -2548621039129 |
| 30 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 30 | q_mod4_1 | 20 | 438 | 69 | 42255305961111 … 42255305972049 | -4209190355364 … -4209190343988 |
| 30 | q_mod4_3 | 20 | 406 | 69 | 6191070476533 … 6191070487039 | 552454205335 … 552454216247 |
| 30 | rotating_complete | 2 | 102 | 69 | 3725405798732 … 3725405801479 | 47919886830 … 47919889679 |
| 31 | locked_complete | 545 | 1667 | 69 | -11300227270185 … -11300227226977 | 141934161924 … 141934206799 |
| 31 | prime | 277 | 450 | 69 | 395360196309209 … 395360196320808 | -31762441042642 … -31762441030593 |
| 31 | q_2 | 325 | 1044 | 69 | 25083114620552 … 25083114647773 | -3672975599365 … -3672975571100 |
| 31 | q_mod4_1 | 262 | 458 | 69 | -204279935333822 … -204279935321913 | 16726285090838 … 16726285103205 |
| 31 | q_mod4_3 | 471 | 1001 | 69 | -242654081738026 … -242654081712456 | 21483489712770 … 21483489739341 |
| 31 | rotating_complete | 488 | 803 | 69 | -364975596625471 … -364975596604890 | 29036790474889 … 29036790496273 |
| 32 | locked_complete | 274 | 1455 | 69 | -11221634493440 … -11221634455374 | 125674441730 … 125674481251 |
| 32 | prime | 235 | 463 | 69 | 425173027213788 … 425173027225967 | -34796565481548 … -34796565468906 |
| 32 | q_2 | 164 | 956 | 69 | 25042623596716 … 25042623621785 | -3670868110224 … -3670868084199 |
| 32 | q_mod4_1 | 156 | 441 | 69 | -197253920846479 … -197253920835024 | 16204663801256 … 16204663813152 |
| 32 | q_mod4_3 | 268 | 897 | 69 | -279343299001659 … -279343298978285 | 25019460637938 … 25019460662209 |
| 32 | rotating_complete | 284 | 793 | 69 | -370529650529891 … -370529650509474 | 29222781759692 … 29222781780902 |
| 33 | locked_complete | 66 | 1694 | 69 | -29340655619305 … -29340655575834 | 773868912587 … 773868957752 |
| 33 | prime | 67 | 476 | 69 | 449489184194787 … 449489184207413 | -37537348057609 … -37537348044507 |
| 33 | q_2 | 34 | 952 | 69 | 25243800788322 … 25243800812882 | -3691039387741 … -3691039362229 |
| 33 | q_mod4_1 | 48 | 468 | 69 | -221253531874966 … -221253531862902 | 18642236074757 … 18642236087289 |
| 33 | q_mod4_3 | 69 | 987 | 69 | -280092737073318 … -280092737047473 | 25340263839414 … 25340263866246 |
| 33 | rotating_complete | 29 | 364 | 69 | -143252914997139 … -143252914988164 | 9980186253558 … 9980186262897 |
| 34 | locked_complete | 8 | 1108 | 69 | -38268946432467 … -38268946405581 | 2938350086332 … 2938350114326 |
| 34 | prime | 12 | 482 | 69 | 442262842350607 … 442262842363218 | -36430472433755 … -36430472420662 |
| 34 | q_2 | 6 | 914 | 69 | 26075096806834 … 26075096831246 | -3882372252940 … -3882372227614 |
| 34 | q_mod4_1 | 17 | 450 | 69 | -209430999359475 … -209430999347786 | 17357256431281 … 17357256443420 |
| 34 | q_mod4_3 | 21 | 855 | 69 | -285787757127546 … -285787757105551 | 25384333228129 … 25384333250979 |
| 34 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 35 | locked_complete | 6 | 966 | 69 | -7599246053496 … -7599246031824 | 355048191695 … 355048214333 |
| 35 | prime | 10 | 507 | 69 | 472405033698992 … 472405033712231 | -40313523855742 … -40313523841996 |
| 35 | q_2 | 5 | 896 | 69 | 24902895071517 … 24902895095083 | -3490402892136 … -3490402867674 |
| 35 | q_mod4_1 | 16 | 440 | 69 | -240284402926629 … -240284402915025 | 21589490876624 … 21589490888668 |
| 35 | q_mod4_3 | 21 | 914 | 69 | -289362778743225 … -289362778719327 | 26227268798468 … 26227268823280 |
| 35 | rotating_complete | 1 | 110 | 69 | -9270499146042 … -9270499143128 | 252663108481 … 252663111505 |
| 36 | locked_complete | 615 | 1735 | 70 | -9405342560548 … -9405342494282 | 972130282701 … 972130350702 |
| 36 | prime | 1029 | 1211 | 70 | -7656187005342 … -7656186957846 | 1430784327681 … 1430784376388 |
| 36 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 36 | q_mod4_1 | 759 | 1319 | 70 | -1684307891877 … -1684307842069 | 521181505435 … 521181556562 |
| 36 | q_mod4_3 | 1381 | 2910 | 70 | -34795643739284 … -34795643627204 | 3914712119962 … 3914712234952 |
| 36 | rotating_complete | 1496 | 2461 | 70 | -27904570781668 … -27904570687884 | 3617916936428 … 3617917032673 |
| 37 | locked_complete | 309 | 1477 | 70 | -9409614200993 … -9409614143820 | 971877811770 … 971877870420 |
| 37 | prime | 745 | 1212 | 70 | -17439980267120 … -17439980219359 | 2444739333234 … 2444739382207 |
| 37 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 37 | q_mod4_1 | 484 | 1312 | 70 | 13065519573759 … 13065519623748 | -871273932099 … -871273880798 |
| 37 | q_mod4_3 | 779 | 2654 | 70 | -39605013509930 … -39605013408031 | 4266203804086 … 4266203908639 |
| 37 | rotating_complete | 906 | 2415 | 70 | -6458003777328 … -6458003686671 | 1218559534354 … 1218559627426 |
| 38 | locked_complete | 97 | 2222 | 70 | -18934390193828 … -18934390110669 | 2110278345975 … 2110278431356 |
| 38 | prime | 186 | 1156 | 70 | -10813151964122 … -10813151918619 | 1469395537296 … 1469395583955 |
| 38 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 38 | q_mod4_1 | 110 | 1351 | 70 | -5851061946959 … -5851061895623 | 1198106806015 … 1198106858702 |
| 38 | q_mod4_3 | 174 | 2665 | 70 | -27319797473864 … -27319797372088 | 3162485352663 … 3162485457104 |
| 38 | rotating_complete | 128 | 1425 | 70 | 22623554155895 … 22623554207864 | -2132526375969 … -2132526322575 |
| 39 | locked_complete | 16 | 1912 | 70 | -17157416757954 … -17157416684366 | 1896161943097 … 1896162018597 |
| 39 | prime | 32 | 1175 | 70 | -1449394400567 … -1449394354747 | 614095208045 … 614095255040 |
| 39 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 39 | q_mod4_1 | 32 | 1410 | 70 | 531503190594 … 531503245567 | 262935251527 … 262935307910 |
| 39 | q_mod4_3 | 44 | 2483 | 70 | -43185805277495 … -43185805181793 | 5015765225920 … 5015765324105 |
| 39 | rotating_complete | 8 | 615 | 70 | 393686507138 … 393686526643 | -20548698073 … -20548677953 |
| 40 | locked_complete | 12 | 1609 | 70 | -15275169263649 … -15275169205511 | 1509632362194 … 1509632421941 |
| 40 | prime | 26 | 1208 | 70 | -18424525974077 … -18424525926287 | 2152168759095 … 2152168808093 |
| 40 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 40 | q_mod4_1 | 27 | 1326 | 70 | 5060633386131 … 5060633437167 | 37951384501 … 37951436863 |
| 40 | q_mod4_3 | 40 | 2382 | 70 | -27135916608730 … -27135916517336 | 3037596804669 … 3037596898445 |
| 40 | rotating_complete | 6 | 603 | 70 | 3498841008029 … 3498841028358 | -283087764635 … -283087743703 |
| 41 | locked_complete | 0 | 0 | 70 | 0 | 0 |
| 41 | prime | 762 | 1194 | 70 | -27215917167526 … -27215917120942 | 2616581006036 … 2616581053814 |
| 41 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 41 | q_mod4_1 | 791 | 1352 | 70 | -20823913179667 … -20823913127763 | 1819876069914 … 1819876123170 |
| 41 | q_mod4_3 | 730 | 1132 | 70 | 8304127047507 … 8304127089994 | -621745686905 … -621745643286 |
| 41 | rotating_complete | 1485 | 2436 | 70 | -14590437541967 … -14590437450230 | 1467503349997 … 1467503444170 |
| 42 | locked_complete | 0 | 0 | 70 | 0 | 0 |
| 42 | prime | 617 | 1204 | 70 | 14747501842740 … 14747501890296 | -1383385949283 … -1383385900523 |
| 42 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 42 | q_mod4_1 | 483 | 1303 | 70 | -8930649160725 … -8930649110979 | 619693259455 … 619693310504 |
| 42 | q_mod4_3 | 464 | 1173 | 70 | -45583853038838 … -45583852993965 | 4575867907424 … 4575867953470 |
| 42 | rotating_complete | 905 | 2404 | 70 | -46254064508537 … -46254064418245 | 4208103738400 … 4208103831096 |
| 43 | locked_complete | 36 | 662 | 70 | -4386369024543 … -4386368998899 | 349833294766 … 349833321072 |
| 43 | prime | 186 | 1194 | 70 | -9048314029003 … -9048313982048 | 854736383752 … 854736431901 |
| 43 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 43 | q_mod4_1 | 112 | 1362 | 70 | -14930863475224 … -14930863422443 | 1518623530853 … 1518623584996 |
| 43 | q_mod4_3 | 113 | 1164 | 70 | -15277845613320 … -15277845568502 | 1347359046443 … 1347359092425 |
| 43 | rotating_complete | 128 | 1522 | 70 | -23995294580692 … -23995294525010 | 2199742392063 … 2199742449267 |
| 44 | locked_complete | 6 | 650 | 70 | -3976278137980 … -3976278114675 | 305415574940 … 305415598895 |
| 44 | prime | 32 | 1231 | 70 | -22336758528685 … -22336758479496 | 2107868248238 … 2107868298658 |
| 44 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 44 | q_mod4_1 | 32 | 1364 | 70 | -23271868461398 … -23271868409801 | 2364006254559 … 2364006307520 |
| 44 | q_mod4_3 | 33 | 1123 | 70 | 7150551685178 … 7150551728786 | -970153456782 … -970153412051 |
| 44 | rotating_complete | 8 | 577 | 70 | -8504062035964 … -8504062017859 | 506889896383 … 506889915065 |
| 45 | locked_complete | 4 | 473 | 70 | -1401757562846 … -1401757547726 | 30427100432 … 30427116025 |
| 45 | prime | 26 | 1191 | 70 | -23236896134490 … -23236896087351 | 2732785632764 … 2732785681094 |
| 45 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 45 | q_mod4_1 | 28 | 1238 | 70 | -20378067071155 … -20378067023640 | 1582605284121 … 1582605332874 |
| 45 | q_mod4_3 | 30 | 1141 | 70 | 7240150282636 … 7240150326915 | -1006583911383 … -1006583865963 |
| 45 | rotating_complete | 6 | 554 | 70 | 5019899361028 … 5019899380235 | -537725521052 … -537725501291 |
| 46 | locked_complete | 148 | 718 | 70 | -15088813485911 … -15088813459252 | 1686648584877 … 1686648612254 |
| 46 | prime | 651 | 1158 | 70 | -24011045241002 … -24011045196721 | 2328220292467 … 2328220337906 |
| 46 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 46 | q_mod4_1 | 392 | 1407 | 70 | -35984705956472 … -35984705904273 | 3422923503932 … 3422923557538 |
| 46 | q_mod4_3 | 387 | 1141 | 70 | 20256232602396 … 20256232645777 | -1942491182144 … -1942491137622 |
| 46 | rotating_complete | 583 | 1749 | 70 | -9608583433651 … -9608583368290 | 861708027141 … 861708094251 |
| 47 | locked_complete | 35 | 1044 | 70 | -19124987954452 … -19124987915363 | 2086401440396 … 2086401480529 |
| 47 | prime | 107 | 1071 | 70 | -18742933819117 … -18742933778087 | 1903890857904 … 1903890900005 |
| 47 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 47 | q_mod4_1 | 76 | 1382 | 70 | -22371749158034 … -22371749106182 | 2326338040456 … 2326338093690 |
| 47 | q_mod4_3 | 77 | 1145 | 70 | 386744539496 … 386744583384 | -269273866233 … -269273821200 |
| 47 | rotating_complete | 48 | 943 | 70 | -11634931601714 … -11634931567801 | 1019299829933 … 1019299864789 |
| 48 | locked_complete | 9 | 548 | 70 | -7852212967199 … -7852212946702 | 765220889337 … 765220910382 |
| 48 | prime | 50 | 1168 | 70 | -19325666095118 … -19325666049501 | 1872799071929 … 1872799118714 |
| 48 | q_2 | 0 | 0 | 70 | 0 | 0 |
| 48 | q_mod4_1 | 41 | 1248 | 70 | -19670193581603 … -19670193532807 | 1726288451435 … 1726288501479 |
| 48 | q_mod4_3 | 42 | 1116 | 70 | 3662700290223 … 3662700333187 | -467004826256 … -467004782176 |
| 48 | rotating_complete | 18 | 791 | 70 | -7681261360178 … -7681261333038 | 324360682569 … 324360710500 |
| 49 | locked_complete | 1537 | 4704 | 70 | -53933493352645 … -53933493171018 | 6244979232017 … 6244979418348 |
| 49 | prime | 762 | 1194 | 70 | 465333304266894 … 465333304313478 | -37070172116682 … -37070172068904 |
| 49 | q_2 | 921 | 2965 | 70 | -17168147303999 … -17168147189299 | 1947240398263 … 1947240515928 |
| 49 | q_mod4_1 | 791 | 1352 | 70 | -237831185225348 … -237831185173444 | 19756363503031 … 19756363556287 |
| 49 | q_mod4_3 | 1350 | 2880 | 70 | -261490431134563 … -261490431024496 | 21909691236731 … 21909691349678 |
| 49 | rotating_complete | 1485 | 2436 | 70 | -415665958203492 … -415665958111755 | 31580460783206 … 31580460877379 |
| 50 | locked_complete | 771 | 4140 | 70 | -53923440751361 … -53923440593121 | 6244009438292 … 6244009600672 |
| 50 | prime | 617 | 1204 | 70 | 472677674123774 … 472677674171330 | -37185224300354 … -37185224251594 |
| 50 | q_2 | 464 | 2655 | 70 | -17121925269712 … -17121925168029 | 1940003979599 … 1940004083937 |
| 50 | q_mod4_1 | 483 | 1303 | 70 | -207386184318732 … -207386184268986 | 16392334935643 … 16392334986692 |
| 50 | q_mod4_3 | 775 | 2669 | 70 | -299167360445872 … -299167360343759 | 25374262711974 … 25374262816756 |
| 50 | rotating_complete | 905 | 2404 | 70 | -396216990622782 … -396216990532490 | 28734309092746 … 28734309185442 |
| 51 | locked_complete | 189 | 4777 | 70 | -66529575978319 … -66529575795289 | 6527040367318 … 6527040555125 |
| 51 | prime | 186 | 1194 | 70 | 469851420103817 … 469851420150772 | -37387599672839 … -37387599624690 |
| 51 | q_2 | 94 | 2523 | 70 | -16698345377683 … -16698345279512 | 1888488426719 … 1888488527413 |
| 51 | q_mod4_1 | 112 | 1362 | 70 | -223969159944192 … -223969159891411 | 18022557470328 … 18022557524471 |
| 51 | q_mod4_3 | 176 | 2804 | 70 | -279626495179117 … -279626495071552 | 23894710472496 … 23894710582865 |
| 51 | rotating_complete | 128 | 1522 | 70 | -244732917085923 … -244732917030241 | 15921419518298 … 15921419575502 |
| 52 | locked_complete | 30 | 4077 | 70 | -39831737928033 … -39831737777329 | 3358214158744 … 3358214313525 |
| 52 | prime | 32 | 1231 | 70 | 506251685512683 … 506251685561872 | -41089707588907 … -41089707538487 |
| 52 | q_2 | 16 | 2555 | 70 | -13326207661761 … -13326207563048 | 1360045910300 … 1360046011568 |
| 52 | q_mod4_1 | 32 | 1364 | 70 | -251139951985796 … -251139951934199 | 20911930131442 … 20911930184403 |
| 52 | q_mod4_3 | 45 | 2357 | 70 | -290567680702105 … -290567680610041 | 24810271307534 … 24810271401955 |
| 52 | rotating_complete | 8 | 577 | 70 | -45111570216670 … -45111570198565 | 2155537574821 … 2155537593503 |
| 53 | locked_complete | 24 | 3935 | 70 | -50713987322819 … -50713987175490 | 4838568260843 … 4838568412107 |
| 53 | prime | 26 | 1191 | 70 | 487364241139376 … 487364241186515 | -40099602682414 … -40099602634084 |
| 53 | q_2 | 14 | 2427 | 70 | -17713831152761 … -17713831058596 | 2013183534269 … 2013183630861 |
| 53 | q_mod4_1 | 28 | 1238 | 70 | -238319391876836 … -238319391829321 | 19875640579827 … 19875640628580 |
| 53 | q_mod4_3 | 40 | 2385 | 70 | -280345676653757 … -280345676560360 | 24312814545533 … 24312814641315 |
| 53 | rotating_complete | 6 | 554 | 70 | -40811894025831 … -40811894006624 | 2550183622698 … 2550183642459 |
| 54 | locked_complete | 2411 | 6802 | 71 | -8896750445769 … -8896750096328 | 552902122366 … 552902478609 |
| 54 | prime | 3709 | 4300 | 71 | 11544182926499 … 11544183154407 | -1781618843412 … -1781618611204 |
| 54 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 54 | q_mod4_1 | 3210 | 5470 | 71 | 16960756417398 … 16960756695238 | -2021119352651 … -2021119069341 |
| 54 | q_mod4_3 | 5515 | 11585 | 71 | -13270541815997 … -13270541224952 | 631439389219 … 631439991849 |
| 54 | rotating_complete | 6273 | 10199 | 71 | 6066517283386 … 6066517797539 | -1095831218403 … -1095830694051 |
| 55 | locked_complete | 1207 | 5774 | 71 | -8879459654844 … -8879459355939 | 549783365508 … 549783670187 |
| 55 | prime | 2779 | 4286 | 71 | 9452794423921 … 9452794652840 | -1417534755837 … -1417534522632 |
| 55 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 55 | q_mod4_1 | 2009 | 5307 | 71 | 12228986488117 … 12228986759497 | -1319972968761 … -1319972692074 |
| 55 | q_mod4_3 | 3174 | 10638 | 71 | -6436825358705 … -6436824814617 | -436100795985 … -436100241259 |
| 55 | rotating_complete | 3909 | 10067 | 71 | 8062266680617 … 8062267188099 | -1442267125397 … -1442266607848 |
| 56 | locked_complete | 385 | 8890 | 71 | -7622501742297 … -7622501284737 | 297929245889 … 297929712339 |
| 56 | prime | 724 | 4096 | 71 | 4209110834735 … 4209111050919 | -769750148769 … -769749928489 |
| 56 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 56 | q_mod4_1 | 444 | 5449 | 71 | 15515991201386 … 15515991477990 | -1990120210553 … -1990119928500 |
| 56 | q_mod4_3 | 685 | 10858 | 71 | -4503787140473 … -4503786582419 | -413765531019 … -413764962107 |
| 56 | rotating_complete | 645 | 6877 | 71 | -369011040573 … -369010707179 | -315945470350 … -315945130079 |
| 57 | locked_complete | 63 | 7394 | 71 | -7030301049068 … -7030300676059 | 181602315603 … 181602696006 |
| 57 | prime | 122 | 4056 | 71 | 3134362718236 … 3134362934861 | -667244272986 … -667244052305 |
| 57 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 57 | q_mod4_1 | 96 | 5517 | 71 | 11775774976660 … 11775775257295 | -1491907475013 … -1491907188861 |
| 57 | q_mod4_3 | 138 | 9544 | 71 | 274425354256 … 274425843298 | -966997228519 … -966996729933 |
| 57 | rotating_complete | 71 | 4828 | 71 | -12651420021121 … -12651419788058 | 1065828222034 … 1065828459925 |
| 58 | locked_complete | 49 | 6562 | 71 | -15358212346824 … -15358212016027 | 1176441587298 … 1176441924657 |
| 58 | prime | 97 | 4124 | 71 | 6787667970242 … 6787668190048 | -1006499994461 … -1006499770531 |
| 58 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 58 | q_mod4_1 | 82 | 5181 | 71 | 10092755928224 … 10092756195248 | -1595765620263 … -1595765348058 |
| 58 | q_mod4_3 | 113 | 9256 | 71 | -547206762306 … -547206280971 | -763730368253 … -763729877662 |
| 58 | rotating_complete | 52 | 4510 | 71 | -4490457201758 … -4490457000270 | 364538945438 … 364539151436 |
| 59 | locked_complete | 0 | 0 | 71 | 0 | 0 |
| 59 | prime | 2799 | 4173 | 71 | -12234951860684 … -12234951639905 | 1517488299560 … 1517488524512 |
| 59 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 59 | q_mod4_1 | 3169 | 5400 | 71 | -5017571210533 … -5017570936962 | 691363802289 … 691364081260 |
| 59 | q_mod4_3 | 3083 | 4711 | 71 | -690575934840 … -690575696392 | 267127132389 … 267127375548 |
| 59 | rotating_complete | 6206 | 10055 | 71 | -4394237096280 … -4394236589614 | 767701995299 … 767702512020 |
| 60 | locked_complete | 0 | 0 | 71 | 0 | 0 |
| 60 | prime | 2298 | 4249 | 71 | 8431502596755 … 8431502818532 | -388200572518 … -388200346492 |
| 60 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 60 | q_mod4_1 | 1982 | 5298 | 71 | -22987494663135 … -22987494396304 | 2773048040620 … 2773048312749 |
| 60 | q_mod4_3 | 1948 | 4835 | 71 | -3330281860415 … -3330281615280 | 81129794395 … 81130044365 |
| 60 | rotating_complete | 3870 | 10036 | 71 | -28641477139943 … -28641476635233 | 3129463766247 … 3129464280993 |
| 61 | locked_complete | 144 | 2683 | 71 | -462509422026 … -462509288672 | 314324549333 … 314324685370 |
| 61 | prime | 721 | 4189 | 71 | -3505821265195 … -3505821042728 | 317819515056 … 317819741712 |
| 61 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 61 | q_mod4_1 | 443 | 5546 | 71 | -8802619841366 … -8802619560470 | 1422611353280 … 1422611639722 |
| 61 | q_mod4_3 | 444 | 4627 | 71 | -5505311280498 … -5505311047918 | 713310181325 … 713310418532 |
| 61 | rotating_complete | 642 | 6947 | 71 | -3413366884420 … -3413366548418 | 648419342986 … 648419685935 |
| 62 | locked_complete | 23 | 2608 | 71 | -631234185922 … -631234051897 | 345720986626 … 345721123259 |
| 62 | prime | 122 | 4228 | 71 | -1267632896795 … -1267632673352 | 219488532610 … 219488760281 |
| 62 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 62 | q_mod4_1 | 96 | 5552 | 71 | -11694162556392 … -11694162272180 | 1758667448466 … 1758667738230 |
| 62 | q_mod4_3 | 95 | 4678 | 71 | -4945383940862 … -4945383703752 | 514120602933 … 514120844721 |
| 62 | rotating_complete | 71 | 4854 | 71 | -6634917305307 … -6634917074152 | 629436671843 … 629436907852 |
| 63 | locked_complete | 18 | 2141 | 71 | 909285214864 … 909285315742 | 199510822430 … 199510925449 |
| 63 | prime | 97 | 4168 | 71 | 1903486103256 … 1903486324392 | 41173868845 … 41174094149 |
| 63 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 63 | q_mod4_1 | 81 | 5058 | 71 | -14799797379506 … -14799797125022 | 1880031527681 … 1880031787223 |
| 63 | q_mod4_3 | 80 | 4652 | 71 | -5407580782086 … -5407580549738 | 631960887894 … 631961124894 |
| 63 | rotating_complete | 52 | 4532 | 71 | 3597039194172 … 3597039391961 | -272757408051 … -272757205730 |
| 64 | locked_complete | 579 | 2862 | 71 | 2188581113278 … 2188581259534 | -18478552166 … -18478403048 |
| 64 | prime | 2458 | 4164 | 71 | -10293981066495 … -10293980846994 | 1119377299468 … 1119377523133 |
| 64 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 64 | q_mod4_1 | 1640 | 5668 | 71 | -3136268656145 … -3136268366788 | 732424716910 … 732425011935 |
| 64 | q_mod4_3 | 1616 | 4784 | 71 | -4497986281479 … -4497986037940 | 622438029695 … 622438278018 |
| 64 | rotating_complete | 2609 | 7462 | 71 | -8257640101337 … -8257639726044 | 1190902474145 … 1190902856900 |
| 65 | locked_complete | 140 | 4233 | 71 | -14019771199003 … -14019770984612 | 1647090667512 … 1647090886136 |
| 65 | prime | 415 | 3994 | 71 | -5899467477047 … -5899467266365 | 713344328351 … 713344543027 |
| 65 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 65 | q_mod4_1 | 262 | 5495 | 71 | -1934664688724 … -1934664403701 | 742069314114 … 742069604632 |
| 65 | q_mod4_3 | 266 | 4779 | 71 | -10335266097334 … -10335265854435 | 1048943408510 … 1048943656188 |
| 65 | rotating_complete | 288 | 5167 | 71 | -2201443591957 … -2201443341821 | 500477318961 … 500477574264 |
| 66 | locked_complete | 38 | 2276 | 71 | -3132695110888 … -3132694997657 | 636560427936 … 636560543443 |
| 66 | prime | 194 | 4144 | 71 | -4918725916997 … -4918725697493 | 686046707415 … 686046931063 |
| 66 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 66 | q_mod4_1 | 142 | 5124 | 71 | -10353102751520 … -10353102491083 | 1463966897924 … 1463967163485 |
| 66 | q_mod4_3 | 143 | 4758 | 71 | -3210892041630 … -3210891802633 | 408084973053 … 408085216808 |
| 66 | rotating_complete | 132 | 5618 | 71 | 273808012218 … 273808274140 | -21797819950 … -21797552410 |
| 67 | locked_complete | 5985 | 18297 | 71 | -31971101164836 … -31971100226728 | 3601454412159 … 3601455368564 |
| 67 | prime | 2799 | 4173 | 71 | 385986470168772 … 385986470389551 | -29693181717210 … -29693181492258 |
| 67 | q_2 | 3579 | 11485 | 71 | -23749622797315 … -23749622207944 | 2890215091165 … 2890215692021 |
| 67 | q_mod4_1 | 3169 | 5400 | 71 | -175237200709072 … -175237200435501 | 13343294192636 … 13343294471607 |
| 67 | q_mod4_3 | 5491 | 11526 | 71 | -215282973165248 … -215282972577459 | 16656258163411 … 16656258762726 |
| 67 | rotating_complete | 6206 | 10055 | 71 | -370169943936893 … -370169943430227 | 27784758933078 … 27784759449799 |
| 68 | locked_complete | 3019 | 16345 | 71 | -31959550300139 … -31959549465783 | 3598507044135 … 3598507894836 |
| 68 | prime | 2298 | 4249 | 71 | 384149770967465 … 384149771189242 | -29568873062463 … -29568872836437 |
| 68 | q_2 | 1812 | 10523 | 71 | -23741524250896 … -23741523712237 | 2888036146063 … 2888036695245 |
| 68 | q_mod4_1 | 1982 | 5298 | 71 | -174127657676668 … -174127657409837 | 13078375861600 … 13078376133729 |
| 68 | q_mod4_3 | 3157 | 10660 | 71 | -214562421316227 … -214562420774791 | 16798112388849 … 16798112940945 |
| 68 | rotating_complete | 3870 | 10036 | 71 | -362546256699059 … -362546256194349 | 27016440852223 … 27016441366969 |
| 69 | locked_complete | 746 | 19014 | 71 | -41481023420849 … -41481022453335 | 4119783675665 … 4119784662193 |
| 69 | prime | 721 | 4189 | 71 | 391286553379620 … 391286553602087 | -30423918754183 … -30423918527527 |
| 69 | q_2 | 363 | 10107 | 71 | -23593637969509 … -23593637450417 | 2867286705828 … 2867287235027 |
| 69 | q_mod4_1 | 443 | 5546 | 71 | -197387860951420 … -197387860670524 | 15652767913049 … 15652768199491 |
| 69 | q_mod4_3 | 687 | 10916 | 71 | -198416104914771 … -198416104359886 | 15083261247140 … 15083261812941 |
| 69 | rotating_complete | 642 | 6947 | 71 | -263811063695584 … -263811063359582 | 17381139239798 … 17381139582747 |
| 70 | locked_complete | 122 | 16660 | 71 | -37862043339683 … -37862042487080 | 3688767293682 … 3688768162945 |
| 70 | prime | 122 | 4228 | 71 | 396006089950652 … 396006090174095 | -31106828290204 … -31106828062533 |
| 70 | q_2 | 61 | 9627 | 71 | -23542264255352 … -23542263753343 | 2839394203730 … 2839394715366 |
| 70 | q_mod4_1 | 96 | 5552 | 71 | -182166170599735 … -182166170315523 | 14282815904766 … 14282816194530 |
| 70 | q_mod4_3 | 137 | 9437 | 71 | -217987815576014 … -217987815095758 | 17115014675693 … 17115015165386 |
| 70 | rotating_complete | 71 | 4854 | 71 | -111803906743175 … -111803906512020 | 6613820196830 … 6613820432839 |
| 71 | locked_complete | 96 | 15684 | 71 | -25835333178337 … -25835332406518 | 2305882784366 … 2305883571869 |
| 71 | prime | 97 | 4168 | 71 | 394843363764035 … 394843363985171 | -31227271049509 … -31227270824205 |
| 71 | q_2 | 49 | 9315 | 71 | -24838602651346 … -24838602168509 | 3071540509123 … 3071541001275 |
| 71 | q_mod4_1 | 81 | 5058 | 71 | -186514458132303 … -186514457877819 | 14826990707542 … 14826990967084 |
| 71 | q_mod4_3 | 113 | 9371 | 71 | -211883917622195 … -211883917149142 | 16539662893686 … 16539663376110 |
| 71 | rotating_complete | 52 | 4532 | 71 | -82419711301007 … -82419711103218 | 4240526621216 … 4240526823537 |
| 72 | locked_complete | 6099 | 17398 | 72 | -4149898495943 … -4149897171750 | 746264491340 … 746265832931 |
| 72 | prime | 8742 | 10024 | 72 | 5080902403199 … 5080903205483 | -624624936870 … -624624124562 |
| 72 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 72 | q_mod4_1 | 8416 | 14216 | 72 | 17696798658417 … 17696799725297 | -1528330067840 … -1528328986744 |
| 72 | q_mod4_3 | 14193 | 29658 | 72 | 1742687440306 … 1742689699967 | -45980158714 … -45977869395 |
| 72 | rotating_complete | 16461 | 26419 | 72 | 24273956875995 … 24273958870282 | -2414441521695 … -2414439500989 |
| 73 | locked_complete | 3055 | 14709 | 72 | -4146911676669 … -4146910559051 | 745496545806 … 745497678133 |
| 73 | prime | 6814 | 10104 | 72 | 12216626507953 … 12216627315994 | -1331603378948 … -1331602560803 |
| 73 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 73 | q_mod4_1 | 5289 | 13748 | 72 | 10033421234248 … 10033422271938 | -1017565496507 … -1017564445069 |
| 73 | q_mod4_3 | 8215 | 27252 | 72 | 2273941576100 … 2273943646448 | 149717016075 … 149719113675 |
| 73 | rotating_complete | 10358 | 26141 | 72 | 15319902338946 … 15319904308355 | -1469230856870 … -1469228861320 |
| 74 | locked_complete | 977 | 22647 | 72 | 4102835374827 … 4102837111445 | -4642264240 … -4640504975 |
| 74 | prime | 1832 | 9743 | 72 | 2015649193896 … 2015649961801 | -350560038135 … -350559260487 |
| 74 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 74 | q_mod4_1 | 1156 | 14301 | 72 | 11077720494234 … 11077721565169 | -1119624724854 … -1119623639618 |
| 74 | q_mod4_3 | 1762 | 27912 | 72 | 11370975102889 … 11370977232348 | -720186995036 … -720184837665 |
| 74 | rotating_complete | 1808 | 18904 | 72 | 14044261596612 … 14044262966261 | -1335272353269 … -1335270964716 |
| 75 | locked_complete | 161 | 18801 | 72 | 9858355891853 … 9858357315921 | -745460032669 … -745458589800 |
| 75 | prime | 307 | 9629 | 72 | 6098546480706 … 6098547249743 | -785221961253 … -785221182587 |
| 75 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 75 | q_mod4_1 | 226 | 14325 | 72 | 13610595940999 … 13610597019493 | -1460837191852 … -1460836099033 |
| 75 | q_mod4_3 | 333 | 24166 | 72 | 4917706667847 … 4917708527090 | 1286147163 … 1288030572 |
| 75 | rotating_complete | 236 | 15218 | 72 | 8527520357273 … 8527521372042 | -740230426238 … -740229396251 |
| 76 | locked_complete | 129 | 17418 | 72 | 7218764349619 … 7218765629581 | -442957246422 … -442955949042 |
| 76 | prime | 246 | 9816 | 72 | 6638164016412 … 6638164805072 | -793391420083 … -793390621607 |
| 76 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 76 | q_mod4_1 | 186 | 13387 | 72 | 7407761863817 … 7407762877270 | -567127946593 … -567126919753 |
| 76 | q_mod4_3 | 273 | 23757 | 72 | 10581630592833 … 10581632399858 | -877598295458 … -877596464676 |
| 76 | rotating_complete | 177 | 14364 | 72 | 4897134719911 … 4897135686609 | -432377712327 … -432376731265 |
| 77 | locked_complete | 0 | 0 | 72 | 0 | 0 |
| 77 | prime | 6891 | 10052 | 72 | 9719276018870 … 9719276816976 | -1001977934530 … -1001977126372 |
| 77 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 77 | q_mod4_1 | 8327 | 14042 | 72 | -554758587171 … -554757529280 | 194318869008 … 194319940941 |
| 77 | q_mod4_3 | 8141 | 12357 | 72 | 14734175839257 … 14734176758439 | -1071206667374 … -1071205735835 |
| 77 | rotating_complete | 16407 | 26323 | 72 | 13124222279164 … 13124224243695 | -749581847133 … -749579856279 |
| 78 | locked_complete | 0 | 0 | 72 | 0 | 0 |
| 78 | prime | 5626 | 10092 | 72 | 3295096977246 … 3295097777723 | 129329930889 … 129330741458 |
| 78 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 78 | q_mod4_1 | 5267 | 13884 | 72 | -4900429575418 … -4900428540706 | 588697283900 … 588698332496 |
| 78 | q_mod4_3 | 5150 | 12621 | 72 | 25510904713803 … 25510905661063 | -2598226653292 … -2598225693411 |
| 78 | rotating_complete | 10338 | 26382 | 72 | 21051099303444 … 21051101267541 | -2060472447522 … -2060470457043 |
| 79 | locked_complete | 366 | 6803 | 72 | -6148145268677 … -6148144749638 | 773690382562 … 773690908404 |
| 79 | prime | 1810 | 9771 | 72 | 6291859283571 … 6291860069807 | -370088604408 … -370087808401 |
| 79 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 79 | q_mod4_1 | 1154 | 14284 | 72 | -96435623432 … -96434541613 | 195714155421 … 195715251524 |
| 79 | q_mod4_3 | 1150 | 12016 | 72 | 17679421865601 … 17679422764563 | -1700621869195 … -1700620958217 |
| 79 | rotating_complete | 1810 | 18854 | 72 | 21654898927167 … 21654900309043 | -2187253328226 … -2187251927496 |
| 80 | locked_complete | 60 | 6682 | 72 | -1597413771736 … -1597413261209 | 199059812310 … 199060329519 |
| 80 | prime | 307 | 9897 | 72 | 18358007783041 … 18358008575282 | -1610791985247 … -1610791183109 |
| 80 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 80 | q_mod4_1 | 226 | 14318 | 72 | 909091400412 … 909092483159 | 24916205887 … 24917302952 |
| 80 | q_mod4_3 | 233 | 12154 | 72 | 4338376518333 … 4338377437130 | -242571878341 … -242570947390 |
| 80 | rotating_complete | 236 | 15430 | 72 | 12182839447586 … 12182840487878 | -1234741539138 … -1234740483416 |
| 81 | locked_complete | 48 | 5645 | 72 | -93311418946 … -93311007926 | 38193833462 … 38194250127 |
| 81 | prime | 246 | 9787 | 72 | 865643133368 … 865643913733 | 276115166331 … 276115956483 |
| 81 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 81 | q_mod4_1 | 186 | 13210 | 72 | -1132178085904 … -1132177091074 | 368082630775 … 368083638815 |
| 81 | q_mod4_3 | 190 | 12174 | 72 | 24434369950682 … 24434370863998 | -2569508666648 … -2569507741158 |
| 81 | rotating_complete | 177 | 14667 | 72 | 20490606647026 … 20490607629288 | -1989296922575 … -1989295925646 |
| 82 | locked_complete | 1467 | 7295 | 72 | -6152016190161 … -6152015636776 | 774756807323 … 774757368003 |
| 82 | prime | 6037 | 9868 | 72 | 2338229484676 … 2338230274914 | -81654365297 … -81653565191 |
| 82 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 82 | q_mod4_1 | 4357 | 14756 | 72 | 5242866970655 … 5242868075905 | -308944552297 … -308943432291 |
| 82 | q_mod4_3 | 4282 | 12347 | 72 | 16311362989743 … 16311363933738 | -1487635631928 … -1487634675586 |
| 82 | rotating_complete | 7078 | 19639 | 72 | 24369413056274 … 24369414527791 | -2181862593059 … -2181861101903 |
| 83 | locked_complete | 358 | 10983 | 72 | 2560053916875 … 2560054759722 | 44649998989 … 44650852819 |
| 83 | prime | 1050 | 9464 | 72 | 7309068199491 … 7309068949959 | -672482420869 … -672481660937 |
| 83 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 83 | q_mod4_1 | 676 | 14255 | 72 | -1887123582394 … -1887122502738 | 487454484142 … 487455578053 |
| 83 | q_mod4_3 | 672 | 12228 | 72 | 18462324475284 … 18462325410096 | -1691189419168 … -1691188472128 |
| 83 | rotating_complete | 860 | 14381 | 72 | 6240665455611 … 6240666482896 | -619462110175 … -619461068509 |
| 84 | locked_complete | 97 | 5760 | 72 | -3145590988520 … -3145590550825 | 389081598723 … 389082042178 |
| 84 | prime | 490 | 9753 | 72 | 6336696952060 … 6336697726246 | -575313861385 … -575313077446 |
| 84 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 84 | q_mod4_1 | 345 | 13293 | 72 | 1197795408193 … 1197796414742 | 279584274043 … 279585293885 |
| 84 | q_mod4_3 | 346 | 12249 | 72 | 16720080442709 … 16720081370840 | -1633622200903 … -1633621260523 |
| 84 | rotating_complete | 421 | 17033 | 72 | 21829665185927 … 21829666360109 | -2225306320792 … -2225305129577 |
| 85 | locked_complete | 15174 | 46418 | 72 | -19246100275295 … -19246096727408 | 2306769933019 … 2306773527324 |
| 85 | prime | 6891 | 10052 | 72 | 426598669455997 … 426598670254103 | -33414599387308 … -33414598579150 |
| 85 | q_2 | 9078 | 29360 | 72 | -15747174438584 … -15747172201014 | 2050069286354 … 2050071553284 |
| 85 | q_mod4_1 | 8327 | 14042 | 72 | -202464660233881 … -202464659175990 | 15945261671999 … 15945262743932 |
| 85 | q_mod4_3 | 14240 | 29418 | 72 | -227011041496548 … -227011039266232 | 17751213306876 … 17751215566610 |
| 85 | rotating_complete | 16407 | 26323 | 72 | -413537523041470 … -413537521076939 | 31865078630693 … 31865080621547 |
| 86 | locked_complete | 7640 | 41446 | 72 | -21017166018899 … -21017162844398 | 2537529735671 … 2537532951618 |
| 86 | prime | 5626 | 10092 | 72 | 420971757944526 … 420971758745003 | -32307663266191 … -32307662455622 |
| 86 | q_2 | 4586 | 26782 | 72 | -15751459793035 … -15751457745391 | 2051110085005 … 2051112159431 |
| 86 | q_mod4_1 | 5267 | 13884 | 72 | -194870229280854 … -194870228246142 | 14951182808096 … 14951183856692 |
| 86 | q_mod4_3 | 8208 | 27296 | 72 | -228983821041489 … -228983818965280 | 17638794506534 … 17638796610039 |
| 86 | rotating_complete | 10338 | 26382 | 72 | -402721932125709 … -402721930161612 | 30165086258428 … 30165088248907 |
| 87 | locked_complete | 1894 | 48069 | 72 | -33085539842972 … -33085536165565 | 3589024587152 … 3589028312628 |
| 87 | prime | 1810 | 9771 | 72 | 421124406710261 … 421124407496497 | -32616708229206 … -32616707433199 |
| 87 | q_2 | 919 | 25476 | 72 | -15693174332724 … -15693172374101 | 2038628412230 … 2038630396329 |
| 87 | q_mod4_1 | 1154 | 14284 | 72 | -206260234791570 … -206260233709751 | 16160143204104 … 16160144300207 |
| 87 | q_mod4_3 | 1763 | 27841 | 72 | -217731890738745 … -217731888631813 | 16729120290880 … 16729122425653 |
| 87 | rotating_complete | 1810 | 18854 | 72 | -329578991945365 … -329578990563489 | 22755230331656 … 22755231732386 |
| 88 | locked_complete | 313 | 42653 | 72 | -37840604731869 … -37840601556982 | 4212121906589 … 4212125124129 |
| 88 | prime | 307 | 9897 | 72 | 423190415822831 … 423190416615072 | -32880248719921 … -32880247917783 |
| 88 | q_2 | 154 | 24114 | 72 | -16001022369026 … -16001020521974 | 2094570827710 … 2094572698876 |
| 88 | q_mod4_1 | 226 | 14318 | 72 | -187055475054768 … -187055473972021 | 14186998551132 … 14186999648197 |
| 88 | q_mod4_3 | 336 | 24315 | 72 | -239416825223592 … -239416823390703 | 19040352390422 … 19040354247626 |
| 88 | rotating_complete | 236 | 15430 | 72 | -147953500892711 … -147953499852419 | 8057221390124 … 8057222445846 |
| 89 | locked_complete | 250 | 40307 | 72 | -29509932712498 … -29509929690225 | 3174311395649 … 3174314458229 |
| 89 | prime | 246 | 9787 | 72 | 416843121114954 … 416843121895319 | -32457083818590 … -32457083028438 |
| 89 | q_2 | 123 | 23270 | 72 | -15128553763441 … -15128551970322 | 1974612687383 … 1974614503772 |
| 89 | q_mod4_1 | 186 | 13210 | 72 | -195842439171630 … -195842438176800 | 15369004074035 … 15369005082075 |
| 89 | q_mod4_3 | 273 | 23985 | 72 | -223097530556453 … -223097528724863 | 17250029253354 … 17250031108929 |
| 89 | rotating_complete | 177 | 14667 | 72 | -126294781983980 … -126294781001718 | 6920913144695 … 6920914141624 |
| 90 | locked_complete | 12357 | 34980 | 73 | 3669893465469 … 3669897728904 | -525415898148 … -525411599733 |
| 90 | prime | 17053 | 19423 | 73 | -858042419275 … -858039952412 | -82280677729 … -82278191443 |
| 90 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 90 | q_mod4_1 | 17519 | 29332 | 73 | 8939814162348 … 8939817649712 | -972449530638 … -972446013942 |
| 90 | q_mod4_3 | 29252 | 60458 | 73 | -7077959469010 … -7077952176418 | 631074744797 … 631082097847 |
| 90 | rotating_complete | 34344 | 54728 | 73 | -1773307165495 … -1773300675234 | 177353561493 … 177360106482 |
| 91 | locked_complete | 6196 | 29834 | 73 | 3668343879786 … 3668347491650 | -525145926169 … -525142284471 |
| 91 | prime | 13460 | 19517 | 73 | 2735920906086 … 2735923399846 | -390351055463 … -390348542186 |
| 91 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 91 | q_mod4_1 | 11085 | 28452 | 73 | -3315966260707 … -3315962874479 | 313735860993 … 313739275673 |
| 91 | q_mod4_3 | 17026 | 55806 | 73 | 1567960014150 … 1567966718971 | -344000841316 … -343994080689 |
| 91 | rotating_complete | 21806 | 54257 | 73 | -11341384526417 … -11341378092310 | 1240548253291 … 1240554741655 |
| 92 | locked_complete | 1982 | 45848 | 73 | -2278113437790 … -2278107894861 | 196718646616 … 196724235393 |
| 92 | prime | 3715 | 18876 | 73 | -3706041267565 … -3706038865557 | 192022368907 … 192024789791 |
| 92 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 92 | q_mod4_1 | 2407 | 29419 | 73 | -3528482456039 … -3528478938543 | 377456605405 … 377460152320 |
| 92 | q_mod4_3 | 3633 | 56778 | 73 | 8216080225312 … 8216087068134 | -989785276291 … -989778376691 |
| 92 | rotating_complete | 3890 | 39480 | 73 | -7209764819026 … -7209760249056 | 963074750037 … 963079359487 |
| 93 | locked_complete | 329 | 38393 | 73 | 13057643649192 … 13057648234016 | -1725622596178 … -1725617972961 |
| 93 | prime | 621 | 18774 | 73 | -396110393835 … -396108003152 | -78096033570 … -78093624113 |
| 93 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 93 | q_mod4_1 | 460 | 29631 | 73 | -7679067763649 … -7679064223933 | 670179475262 … 670183044609 |
| 93 | q_mod4_3 | 672 | 49486 | 73 | 8548611685971 … 8548617671311 | -938269651534 … -938263616708 |
| 93 | rotating_complete | 555 | 34818 | 73 | -6088407564288 … -6088403842290 | 471194759241 … 471198516057 |
| 94 | locked_complete | 262 | 35358 | 73 | 10419172304144 … 10419176525422 | -1400336892087 … -1400332635451 |
| 94 | prime | 497 | 19011 | 73 | -2334523849304 … -2334521431621 | 294071338672 … 294073775366 |
| 94 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 94 | q_mod4_1 | 372 | 27537 | 73 | 6284847520983 … 6284850814332 | -700869311457 … -700865990571 |
| 94 | q_mod4_3 | 542 | 48499 | 73 | -3408599263659 … -3408593414674 | 67058275406 … 67064172890 |
| 94 | rotating_complete | 427 | 33363 | 73 | -1127327897309 … -1127324312766 | 41613854141 … 41617472047 |
| 95 | locked_complete | 0 | 0 | 73 | 0 | 0 |
| 95 | prime | 13472 | 19328 | 73 | -20323217343058 … -20323214867236 | 1749457458242 … 1749459953392 |
| 95 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 95 | q_mod4_1 | 17305 | 28891 | 73 | -17323884023440 … -17323880551901 | 1641796988583 … 1641800489013 |
| 95 | q_mod4_3 | 16914 | 25474 | 73 | -5474445494252 … -5474442444844 | 641918988143 … 641922063025 |
| 95 | rotating_complete | 34139 | 54268 | 73 | -26174164699318 … -26174158199530 | 2721647491171 … 2721654045227 |
| 96 | locked_complete | 0 | 0 | 73 | 0 | 0 |
| 96 | prime | 11115 | 19383 | 73 | 1978438923839 … 1978441413341 | -263085658580 … -263083149695 |
| 96 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 96 | q_mod4_1 | 11015 | 28532 | 73 | -35127022090735 … -35127018675298 | 3501611757002 … 3501615200971 |
| 96 | q_mod4_3 | 10852 | 26100 | 73 | -9983948280894 … -9983945171934 | 796553807000 … 796556942060 |
| 96 | rotating_complete | 21762 | 54458 | 73 | -45582246221189 … -45582239745172 | 4359280368503 … 4359286898978 |
| 97 | locked_complete | 743 | 13831 | 73 | -12360348479671 … -12360346800904 | 1325051863601 … 1325053556199 |
| 97 | prime | 3643 | 18810 | 73 | 7203091167312 … 7203093588082 | -991113096376 … -991110656796 |
| 97 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 97 | q_mod4_1 | 2410 | 29421 | 73 | -35365967021071 … -35365963500661 | 3714206780594 … 3714210330425 |
| 97 | q_mod4_3 | 2396 | 25128 | 73 | -14996630738811 … -14996627750809 | 1316489504449 … 1316492517579 |
| 97 | rotating_complete | 3891 | 39850 | 73 | -27840569135087 … -27840564549171 | 2522461161621 … 2522465787387 |
| 98 | locked_complete | 123 | 13688 | 73 | -7593361586186 … -7593359986516 | 709070720170 … 709072333528 |
| 98 | prime | 621 | 18878 | 73 | -9730025165534 … -9730022742073 | 635432651844 … 635435094183 |
| 98 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 98 | q_mod4_1 | 461 | 29344 | 73 | -20636967900591 … -20636964391525 | 2228602639516 … 2228606177926 |
| 98 | q_mod4_3 | 463 | 25035 | 73 | -12755189467282 … -12755186494346 | 1169462219185 … 1169465217156 |
| 98 | rotating_complete | 555 | 34791 | 73 | -18923758254195 … -18923754510416 | 1666842098504 … 1666845877074 |
| 99 | locked_complete | 98 | 11542 | 73 | -6386834865920 … -6386833492266 | 567308009448 … 567309394644 |
| 99 | prime | 497 | 18733 | 73 | -7297072269736 … -7297069858694 | 601223320966 … 601225750741 |
| 99 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 99 | q_mod4_1 | 370 | 27195 | 73 | -22704792909290 … -22704789656546 | 2348350925999 … 2348354205938 |
| 99 | q_mod4_3 | 376 | 25245 | 73 | -13029577526104 … -13029574526662 | 1054395453291 … 1054398477978 |
| 99 | rotating_complete | 427 | 33951 | 73 | -10065389913498 … -10065386257441 | 885564353475 … 885568043483 |
| 100 | locked_complete | 2975 | 14612 | 73 | -12322963830466 … -12322962047674 | 1318877155791 … 1318878953195 |
| 100 | prime | 11826 | 18848 | 73 | -8964335469547 … -8964333048064 | 817430850862 … 817433291193 |
| 100 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 100 | q_mod4_1 | 9126 | 30225 | 73 | -21629108720551 … -21629105092131 | 2212104776110 … 2212108434755 |
| 100 | q_mod4_3 | 8976 | 25268 | 73 | -12529489668958 … -12529486642103 | 1004282879755 … 1004285931878 |
| 100 | rotating_complete | 15005 | 40665 | 73 | -27606309380085 … -27606304568888 | 2614627450351 … 2614632302213 |
| 101 | locked_complete | 727 | 22048 | 73 | -5508934178021 … -5508931517915 | 384294043154 … 384296725308 |
| 101 | prime | 2127 | 18424 | 73 | -14641673396421 … -14641671034698 | 1451623711621 … 1451626091768 |
| 101 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 101 | q_mod4_1 | 1393 | 29062 | 73 | -21303102205727 … -21303098719103 | 2310756008591 … 2310759524277 |
| 101 | q_mod4_3 | 1389 | 25573 | 73 | -7208106737570 … -7208103701510 | 276005516305 … 276008577938 |
| 101 | rotating_complete | 1885 | 31073 | 73 | -15567924224249 … -15567920751392 | 1472878662234 … 1472882166164 |
| 102 | locked_complete | 197 | 11666 | 73 | -6199810950863 … -6199809574499 | 539416423243 … 539417811273 |
| 102 | prime | 993 | 18823 | 73 | -12241209178426 … -12241206759109 | 1263327815669 … 1263330253809 |
| 102 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 102 | q_mod4_1 | 685 | 27242 | 73 | -13193041555306 … -13193038293826 | 1224770303519 … 1224773592241 |
| 102 | q_mod4_3 | 685 | 25178 | 73 | -17548903681131 … -17548900651055 | 1527061520125 … 1527064575379 |
| 102 | rotating_complete | 969 | 37605 | 73 | -26351609546211 … -26351605336999 | 2399159473381 … 2399163720198 |
| 103 | locked_complete | 30770 | 94460 | 73 | -8190404676946 … -8190393218923 | 1153281862919 … 1153293415402 |
| 103 | prime | 13472 | 19328 | 73 | 522003387616391 … 522003390092213 | -40097161807913 … -40097159312763 |
| 103 | q_2 | 18398 | 59552 | 73 | -6910818932324 … -6910811699980 | 1023268290183 … 1023275582079 |
| 103 | q_mod4_1 | 17305 | 28891 | 73 | -246166339782873 … -246166336311334 | 18938442441660 … 18938445942090 |
| 103 | q_mod4_3 | 29290 | 60388 | 73 | -269439351181365 … -269439343903823 | 20604623886024 … 20604631223954 |
| 103 | rotating_complete | 34139 | 54268 | 73 | -503903044692829 … -503903038193041 | 38076234003805 … 38076240557861 |
| 104 | locked_complete | 15493 | 83993 | 73 | -7226072852481 … -7226062664666 | 1028132353802 … 1028142625610 |
| 104 | prime | 11115 | 19383 | 73 | 529093000241963 … 529093002731465 | -40805440266083 … -40805437757198 |
| 104 | q_2 | 9296 | 54262 | 73 | -6911913277459 … -6911906709118 | 1023669896912 … 1023676519515 |
| 104 | q_mod4_1 | 11015 | 28532 | 73 | -239672119826447 … -239672116411010 | 18197592175030 … 18197595618999 |
| 104 | q_mod4_3 | 17053 | 55842 | 73 | -283049843054147 … -283049836321604 | 22058028545194 … 22058035333579 |
| 104 | rotating_complete | 21762 | 54458 | 73 | -498535363768070 … -498535357292053 | 37236763647946 … 37236770178421 |
| 105 | locked_complete | 3841 | 97289 | 73 | -19886353922441 … -19886342140736 | 2257304307579 … 2257316186573 |
| 105 | prime | 3643 | 18810 | 73 | 521329328238416 … 521329330659186 | -40732170513545 … -40732168073965 |
| 105 | q_2 | 1861 | 51404 | 73 | -6947967218209 … -6947960980496 | 1029387791365 … 1029394080482 |
| 105 | q_mod4_1 | 2410 | 29421 | 73 | -242015433248595 … -242015429728185 | 18774216973868 … 18774220523699 |
| 105 | q_mod4_3 | 3637 | 57252 | 73 | -272931857022828 … -272931850130908 | 21404529384236 … 21404536333408 |
| 105 | rotating_complete | 3891 | 39850 | 73 | -406881989270686 … -406881984684770 | 28235911860654 … 28235916486420 |
| 106 | locked_complete | 638 | 87032 | 73 | -10667563588848 … -10667553209482 | 1051265888831 … 1051276355229 |
| 106 | prime | 621 | 18878 | 73 | 512136613173946 … 512136615597407 | -39291517157876 … -39291514715537 |
| 106 | q_2 | 311 | 48924 | 73 | -7124900493975 … -7124894563256 | 1061637417130 … 1061643396773 |
| 106 | q_mod4_1 | 461 | 29344 | 73 | -235652919161366 … -235652915652300 | 17956345056198 … 17956348594608 |
| 106 | q_mod4_3 | 671 | 49731 | 73 | -270102512835496 … -270102506870349 | 20778378354526 … 20778384369404 |
| 106 | rotating_complete | 555 | 34791 | 73 | -221954453980426 … -221954450236647 | 12680138458362 … 12680142236932 |
| 107 | locked_complete | 509 | 82302 | 73 | -14755600318370 … -14755590457866 | 1564967234283 … 1564977177089 |
| 107 | prime | 497 | 18733 | 73 | 515548903751298 … 515548906162340 | -40021734215669 … -40021731785894 |
| 107 | q_2 | 249 | 47292 | 73 | -6520432537836 … -6520426786746 | 942280503431 … 942286301813 |
| 107 | q_mod4_1 | 370 | 27195 | 73 | -235600039260465 … -235600036007721 | 18023185612901 … 18023188892840 |
| 107 | q_mod4_3 | 542 | 49099 | 73 | -273714404784562 … -273714398881572 | 21477283563961 … 21477289516050 |
| 107 | rotating_complete | 427 | 33951 | 73 | -202982516308860 … -202982512652803 | 11923724084672 … 11923727774680 |
| 108 | locked_complete | 21884 | 61868 | 73 | -8588724729836 … -8588718399400 | 1043944824841 … 1043951217145 |
| 108 | prime | 29203 | 33033 | 73 | -1847981992649 … -1847978451803 | 124920577108 … 124924150987 |
| 108 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 108 | q_mod4_1 | 31483 | 52429 | 73 | -8616689440863 … -8616684212185 | 1175270542645 … 1175275823752 |
| 108 | q_mod4_3 | 52468 | 107669 | 73 | -11372274340650 … -11372263484108 | 1363041483702 … 1363052447913 |
| 108 | rotating_complete | 61980 | 98129 | 73 | -11023794596771 … -11023784865179 | 1451634130059 … 1451643959780 |
| 109 | locked_complete | 10970 | 52674 | 73 | -8588372973800 … -8588367592778 | 1043870813588 … 1043876247284 |
| 109 | prime | 23141 | 33138 | 73 | -1722782454919 … -1722778885939 | 203750997336 … 203754599454 |
| 109 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 109 | q_mod4_1 | 20037 | 51132 | 73 | -6287699668556 … -6287694579018 | 900915384514 … 900920525184 |
| 109 | q_mod4_3 | 30641 | 99373 | 73 | -13821988836066 … -13821978813002 | 1557832936543 … 1557843058980 |
| 109 | rotating_complete | 39582 | 97634 | 73 | -9032412139302 … -9032402459057 | 1096846983804 … 1096856761683 |
| 110 | locked_complete | 3510 | 81503 | 73 | -14998763340144 … -14998755070422 | 1898974272273 … 1898982623498 |
| 110 | prime | 6574 | 32093 | 73 | -5948077123986 … -5948073641562 | 549753414174 … 549756928691 |
| 110 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 110 | q_mod4_1 | 4360 | 52808 | 73 | -4174442857503 … -4174437560433 | 641972155688 … 641977505566 |
| 110 | q_mod4_3 | 6537 | 101572 | 73 | -11710422479671 … -11710412246470 | 1471573273498 … 1471583608271 |
| 110 | rotating_complete | 7182 | 71886 | 73 | -3296483886434 … -3296476893355 | 499883094973 … 499890159938 |
| 111 | locked_complete | 583 | 67926 | 73 | -8074728952370 … -8074722116675 | 1018972722487 … 1018979626108 |
| 111 | prime | 1098 | 32167 | 73 | -2597885931089 … -2597882491093 | 208683081884 … 208686554047 |
| 111 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 111 | q_mod4_1 | 789 | 52972 | 73 | -9934931263196 … -9934925936277 | 1255546870166 … 1255552250057 |
| 111 | q_mod4_3 | 1160 | 88306 | 73 | -9273757041259 … -9273748205329 | 1192020916083 … 1192029840319 |
| 111 | rotating_complete | 1088 | 66600 | 73 | -980536948274 … -980530857079 | 250237740176 … 250243897971 |
| 112 | locked_complete | 467 | 62791 | 73 | -14291068862353 … -14291062436081 | 1805176542080 … 1805183031143 |
| 112 | prime | 880 | 32158 | 73 | -2266119028844 … -2266115555512 | 304213879639 … 304217385129 |
| 112 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 112 | q_mod4_1 | 658 | 49123 | 73 | -1911422430134 … -1911417523791 | 464616632452 … 464621587918 |
| 112 | q_mod4_3 | 953 | 86276 | 73 | -17687188638621 … -17687179912708 | 1907067339758 … 1907076151947 |
| 112 | rotating_complete | 837 | 63739 | 73 | -6790815984187 … -6790810199397 | 759123767424 … 759129615953 |
| 113 | locked_complete | 0 | 0 | 73 | 0 | 0 |
| 113 | prime | 23276 | 32947 | 73 | -7657013022194 … -7657009451935 | 646388516811 … 646392120017 |
| 113 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 113 | q_mod4_1 | 31289 | 51890 | 73 | -5757002930319 … -5756997720324 | 640769307433 … 640774569318 |
| 113 | q_mod4_3 | 30545 | 45790 | 73 | 5780839700782 … 5780844290466 | -407542252616 … -407537617142 |
| 113 | rotating_complete | 61755 | 97593 | 73 | 949442132276 … 949451909013 | 113717550684 … 113727425014 |
| 114 | locked_complete | 0 | 0 | 73 | 0 | 0 |
| 114 | prime | 19309 | 33015 | 73 | -2935357561985 … -2935354000637 | 461453524476 … 461457118839 |
| 114 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 114 | q_mod4_1 | 19996 | 51124 | 73 | -7213912343235 … -7213907207585 | 734296104787 … 734301291561 |
| 114 | q_mod4_3 | 19675 | 46804 | 73 | 2511776842829 … 2511781523334 | -315200346315 … -315195619006 |
| 114 | rotating_complete | 39546 | 97740 | 73 | -3993201874276 … -3993192102934 | 326589334691 … 326599203773 |
| 115 | locked_complete | 1316 | 24469 | 73 | -4263562996165 … -4263560511215 | 465261944124 … 465264453543 |
| 115 | prime | 6439 | 32052 | 73 | -3142787131469 … -3142783707462 | 325904004245 … 325907460304 |
| 115 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 115 | q_mod4_1 | 4357 | 52596 | 73 | -4486455057008 … -4486449795117 | 679633670684 … 679638985171 |
| 115 | q_mod4_3 | 4342 | 44995 | 73 | -21388480172 … -21384004609 | -123023553609 … -123019033051 |
| 115 | rotating_complete | 7183 | 72178 | 73 | 1648770335107 … 1648777355118 | -139649147183 … -139642054994 |
| 116 | locked_complete | 218 | 24407 | 73 | -5146649305684 … -5146646893481 | 576237093574 … 576239530184 |
| 116 | prime | 1098 | 31956 | 73 | 1188579800663 … 1188583268483 | -40012563731 … -40009063955 |
| 116 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 116 | q_mod4_1 | 793 | 52704 | 73 | -9390359636497 … -9390354382423 | 1188857176183 … 1188862482961 |
| 116 | q_mod4_3 | 792 | 44933 | 73 | 576319727405 … 576324242998 | -271236535182 … -271231974656 |
| 116 | rotating_complete | 1088 | 66653 | 73 | -4508131357114 … -4508125230010 | 328677092813 … 328683286570 |
| 117 | locked_complete | 175 | 20787 | 73 | -4220648720359 … -4220646604761 | 456961691901 … 456963828286 |
| 117 | prime | 880 | 32045 | 73 | -1298175337379 … -1298171887362 | -60359487407 … -60356005345 |
| 117 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 117 | q_mod4_1 | 659 | 49064 | 73 | -7029832019008 … -7029827104707 | 905325174400 … 905330137765 |
| 117 | q_mod4_3 | 658 | 45452 | 73 | 549380842416 … 549385355277 | 54822215664 … 54826773977 |
| 117 | rotating_complete | 837 | 64966 | 73 | 464182032914 … 464187917433 | 127933228003 … 127939177488 |
| 118 | locked_complete | 5268 | 25878 | 73 | -4267733187415 … -4267730544003 | 465841507785 … 465844177075 |
| 118 | prime | 20538 | 32180 | 73 | -405113855463 … -405110362525 | 87373009994 … 87376535112 |
| 118 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 118 | q_mod4_1 | 16509 | 54099 | 73 | -3864595410774 … -3864589980387 | 490526184885 … 490531669371 |
| 118 | q_mod4_3 | 16298 | 45190 | 73 | -3365884659126 … -3365880145840 | 302203236016 … 302207794492 |
| 118 | rotating_complete | 27413 | 73180 | 73 | -1896540302188 … -1896533061167 | 194891648805 … 194898963006 |
| 119 | locked_complete | 1288 | 38882 | 73 | -7462422153289 … -7462418187695 | 795839849693 … 795843854169 |
| 119 | prime | 3764 | 31278 | 73 | -103888279305 … -103884915924 | -4369700848 … -4366306189 |
| 119 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 119 | q_mod4_1 | 2525 | 52006 | 73 | -6005370365670 … -6005365128026 | 706117132468 … 706122422118 |
| 119 | q_mod4_3 | 2513 | 45897 | 73 | -1490189947942 … -1490185419919 | 172833065348 … 172837639268 |
| 119 | rotating_complete | 3532 | 57428 | 73 | 1292386843124 … 1292392261327 | -76316092641 … -76310617010 |
| 120 | locked_complete | 351 | 21043 | 73 | -4192692100470 … -4192689957454 | 453438825160 … 453440989219 |
| 120 | prime | 1758 | 32097 | 73 | -166897489862 … -166894024686 | 118240259791 … 118243757064 |
| 120 | q_2 | 0 | 0 | 73 | 0 | 0 |
| 120 | q_mod4_1 | 1226 | 48957 | 73 | -3816375282081 … -3816370374913 | 521827623882 … 521832580007 |
| 120 | q_mod4_3 | 1222 | 45127 | 73 | -3587257779639 … -3587253264250 | 228992740986 … 228997301502 |
| 120 | rotating_complete | 1862 | 69455 | 73 | -4928501739870 … -4928495217086 | 364744907150 … 364751499389 |
| 121 | locked_complete | 54462 | 167397 | 73 | -16951885031745 … -16951867993036 | 1976878091682 … 1976895297788 |
| 121 | prime | 23276 | 32947 | 73 | 356425961717504 … 356425965287763 | -27462597073064 … -27462593469858 |
| 121 | q_2 | 32565 | 105548 | 73 | -10856638935740 … -10856628165260 | 1276334928792 … 1276345804820 |
| 121 | q_mod4_1 | 31289 | 51890 | 73 | -172988966067852 … -172988960857857 | 13487890213637 … 13487895475522 |
| 121 | q_mod4_3 | 52443 | 107640 | 73 | -189881033705642 … -189881022846929 | 14695638891722 … 14695649858075 |
| 121 | rotating_complete | 61755 | 97593 | 73 | -351093592055193 … -351093582278456 | 26755727974111 … 26755737848441 |
| 122 | locked_complete | 27425 | 148737 | 73 | -17418213816995 … -17418198702377 | 2037433182689 … 2037448446044 |
| 122 | prime | 19309 | 33015 | 73 | 355230948239661 … 355230951801009 | -27414317665641 … -27414314071278 |
| 122 | q_2 | 16454 | 95908 | 73 | -10852378879686 … -10852369121005 | 1275577133085 … 1275586987674 |
| 122 | q_mod4_1 | 19996 | 51124 | 73 | -166838383962974 … -166838378827324 | 12772863219782 … 12772868406556 |
| 122 | q_mod4_3 | 30648 | 99638 | 73 | -194836595909482 … -194836585869042 | 15362360847898 … 15362370987976 |
| 122 | rotating_complete | 39546 | 97740 | 73 | -345479941564800 … -345479931793458 | 26164975992587 … 26164985861669 |
| 123 | locked_complete | 6802 | 171754 | 73 | -23080709452331 … -23080691946702 | 2491590466564 … 2491608143947 |
| 123 | prime | 6439 | 32052 | 73 | 337336280756083 … 337336284180090 | -25890147696979 … -25890144240920 |
| 123 | q_2 | 3294 | 90760 | 73 | -10858542529120 … -10858533259607 | 1276352504405 … 1276361864678 |
| 123 | q_mod4_1 | 4357 | 52596 | 73 | -162846362961095 … -162846357699204 | 12515461716568 … 12515467031055 |
| 123 | q_mod4_3 | 6538 | 101583 | 73 | -180941809437898 … -180941799185207 | 14097259304824 … 14097269659098 |
| 123 | rotating_complete | 7183 | 72178 | 73 | -285530275911995 … -285530268891984 | 20060921959957 … 20060929052146 |
| 124 | locked_complete | 1131 | 154359 | 73 | -24361964215686 … -24361948587062 | 2667916252586 … 2667932035569 |
| 124 | prime | 1098 | 31956 | 73 | 345528689691836 … 345528693159656 | -26621491409137 … -26621487909361 |
| 124 | q_2 | 550 | 86614 | 73 | -10841929593878 … -10841920766821 | 1273847177151 … 1273856090822 |
| 124 | q_mod4_1 | 793 | 52704 | 73 | -164605865487320 … -164605860233246 | 12635737839445 … 12635743146223 |
| 124 | q_mod4_3 | 1159 | 88547 | 73 | -187435804573002 … -187435795571275 | 14722305564812 … 14722314655086 |
| 124 | rotating_complete | 1088 | 66653 | 73 | -171020359669686 … -171020353542582 | 10223128387553 … 10223134581310 |
| 125 | locked_complete | 905 | 146569 | 73 | -20256251915322 … -20256237093107 | 2133446470752 … 2133461439536 |
| 125 | prime | 880 | 32045 | 73 | 344835298101002 … 344835301551019 | -26776238370671 … -26776234888609 |
| 125 | q_2 | 440 | 83832 | 73 | -10917053456977 … -10917044938218 | 1283883911601 … 1283892514192 |
| 125 | q_mod4_1 | 659 | 49064 | 73 | -166047963678090 … -166047958763789 | 12876812441177 … 12876817404542 |
| 125 | q_mod4_3 | 952 | 87730 | 73 | -185189504638158 … -185189495830751 | 14618753328162 … 14618762223299 |
| 125 | rotating_complete | 837 | 64966 | 73 | -151106430724236 … -151106424839717 | 8756144768018 … 8756150717503 |
| 126 | locked_complete | 53444 | 151386 | 74 | -1704595577602 … -1704572523411 | 83759055946 … 83782261523 |
| 126 | prime | 67684 | 75699 | 74 | -1211121860335 … -1211109507614 | -42720041852 … -42707613432 |
| 126 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 126 | q_mod4_1 | 79070 | 130187 | 74 | 5541886832034 … 5541906421784 | -663172590487 … -663152870550 |
| 126 | q_mod4_3 | 130228 | 265982 | 74 | 1562697008772 … 1562737031970 | -368475382426 … -368435093246 |
| 126 | rotating_complete | 155745 | 244656 | 74 | 8687643983124 … 8687680481924 | -1101380721278 … -1101343977822 |
| 127 | locked_complete | 26781 | 128798 | 74 | -1705716300835 … -1705696728025 | 83972253002 … 83991954610 |
| 127 | prime | 54158 | 75960 | 74 | 3541129871342 … 3541142338060 | -385666277591 … -385653734913 |
| 127 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 127 | q_mod4_1 | 50462 | 126791 | 74 | 2295834061333 … 2295852983616 | -389222899264 … -389203850190 |
| 127 | q_mod4_3 | 76510 | 245141 | 74 | 55217792999 … 55254661806 | -299265391350 … -299228277402 |
| 127 | rotating_complete | 100016 | 242864 | 74 | 3867454999814 … 3867491065638 | -745141527869 … -745105219181 |
| 128 | locked_complete | 8573 | 198483 | 74 | 1878349023770 … 1878379155085 | -401619989831 … -401589660033 |
| 128 | prime | 16037 | 73710 | 74 | 746692418217 … 746704430402 | -197882784434 … -197870698539 |
| 128 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 128 | q_mod4_1 | 11056 | 130905 | 74 | 7753142230422 … 7753161794208 | -966666288011 … -966646593320 |
| 128 | q_mod4_3 | 16374 | 250071 | 74 | -2591268592317 … -2591230965183 | 87635991730 … 87673868935 |
| 128 | rotating_complete | 18571 | 181149 | 74 | 4157422203108 … 4157448581595 | -561647587510 … -561621027874 |
| 129 | locked_complete | 1427 | 166319 | 74 | 2116268925023 … 2116294052876 | -430095302643 … -430070008471 |
| 129 | prime | 2680 | 73530 | 74 | -9779900051 … -9767972492 | -19618451875 … -19606450786 |
| 129 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 129 | q_mod4_1 | 1944 | 131623 | 74 | 7407010329991 … 7407029943410 | -992453074150 … -992433329108 |
| 129 | q_mod4_3 | 2832 | 217995 | 74 | -1560355774087 … -1560323117502 | -53787727424 … -53754852844 |
| 129 | rotating_complete | 3002 | 175328 | 74 | -1566122500941 … -1566098351971 | -68221223271 … -68196898973 |
| 130 | locked_complete | 1141 | 153435 | 74 | 1222070513492 … 1222093546661 | -314523385847 … -314500199243 |
| 130 | prime | 2145 | 73844 | 74 | -766649779084 … -766637760172 | 18744016078 … 18756108834 |
| 130 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 130 | q_mod4_1 | 1575 | 122435 | 74 | 7426549276689 … 7426567551651 | -902049888858 … -902031491461 |
| 130 | q_mod4_3 | 2284 | 214087 | 74 | -795645807954 … -795613736277 | -190257968240 … -190225682476 |
| 130 | rotating_complete | 2341 | 173090 | 74 | 228406526801 … 228429919251 | -120520531265 … -120496965725 |
| 131 | locked_complete | 0 | 0 | 74 | 0 | 0 |
| 131 | prime | 54553 | 75681 | 74 | -6022090146913 … -6022077828176 | 516823532374 … 516835926792 |
| 131 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 131 | q_mod4_1 | 78618 | 129411 | 74 | 6716656996177 … 6716676123199 | -524024696460 … -524005440027 |
| 131 | q_mod4_3 | 76434 | 113743 | 74 | 1168775709166 … 1168792619204 | 169664858566 … 169681882347 |
| 131 | rotating_complete | 154933 | 243011 | 74 | 9917729640937 … 9917765600370 | -615951895162 … -615915692718 |
| 132 | locked_complete | 0 | 0 | 74 | 0 | 0 |
| 132 | prime | 45776 | 75981 | 74 | 7203276914535 … 7203289234029 | -588802611572 … -588790216097 |
| 132 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 132 | q_mod4_1 | 50634 | 127641 | 74 | 10064985202616 … 10065004166750 | -992725393016 … -992706301241 |
| 132 | q_mod4_3 | 49860 | 116639 | 74 | -15403821580390 … -15403804267150 | 1743828715387 … 1743846145266 |
| 132 | rotating_complete | 100323 | 244010 | 74 | -4682453219855 … -4682417075753 | 671189579815 … 671225967927 |
| 133 | locked_complete | 3215 | 60077 | 74 | 3808946093702 … 3808955220066 | -338243537581 … -338234351140 |
| 133 | prime | 15710 | 73676 | 74 | -3998297593250 … -3998285592492 | 450952749339 … 450964823773 |
| 133 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 133 | q_mod4_1 | 11055 | 131038 | 74 | 6640213919169 … 6640233437496 | -588520731464 … -588501082099 |
| 133 | q_mod4_3 | 11017 | 112065 | 74 | -770778946112 … -770762333638 | 298611687223 … 298628411762 |
| 133 | rotating_complete | 18569 | 181705 | 74 | 2780151338690 … 2780177742585 | -74136367805 … -74109782205 |
| 134 | locked_complete | 535 | 60243 | 74 | 3813497926055 … 3813506963205 | -338222256220 … -338213158827 |
| 134 | prime | 2680 | 73723 | 74 | -4387012844115 … -4387000771549 | 498075426180 … 498087572469 |
| 134 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 134 | q_mod4_1 | 1948 | 131122 | 74 | 9564879515491 … 9564899100178 | -906920549848 … -906900834039 |
| 134 | q_mod4_3 | 1940 | 112172 | 74 | -3293095167404 … -3293078542075 | 566032949813 … 566049687314 |
| 134 | rotating_complete | 3004 | 175181 | 74 | 2484189556974 … 2484213706746 | 4512617151 … 4536942104 |
| 135 | locked_complete | 428 | 51040 | 74 | 3919184529752 … 3919192167158 | -351802614062 … -351794925616 |
| 135 | prime | 2145 | 73570 | 74 | -685210572372 … -685198511390 | 155173003577 … 155185138129 |
| 135 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 135 | q_mod4_1 | 1575 | 121989 | 74 | 4698158886412 … 4698177067291 | -367055187879 … -367036885011 |
| 135 | q_mod4_3 | 1568 | 112370 | 74 | -2217974979008 … -2217958149381 | 381874580185 … 381891522182 |
| 135 | rotating_complete | 2341 | 173532 | 74 | 5565318568757 … 5565342368933 | -477517880749 … -477493907041 |
| 136 | locked_complete | 12858 | 63057 | 74 | 3807285667973 … 3807295295669 | -337932181354 … -337922490601 |
| 136 | prime | 48246 | 73609 | 74 | -512146357157 … -512134352615 | 54972687833 … 54984765984 |
| 136 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 136 | q_mod4_1 | 41826 | 134104 | 74 | 6448325955029 … 6448346048334 | -552593912647 … -552573685238 |
| 136 | q_mod4_3 | 41353 | 112436 | 74 | -4073485751038 … -4073468988009 | 660131517697 … 660148393162 |
| 136 | rotating_complete | 70136 | 183139 | 74 | -1624300738635 … -1624273684531 | 473167066935 … 473194304178 |
| 137 | locked_complete | 3148 | 94968 | 74 | 3397150253822 … 3397164785685 | -232940875192 … -232926248361 |
| 137 | prime | 9188 | 72047 | 74 | -3190235544118 … -3190223877221 | 376409854833 … 376421593777 |
| 137 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 137 | q_mod4_1 | 6366 | 129254 | 74 | 7343791753444 … 7343811073766 | -718284097425 … -718264647849 |
| 137 | q_mod4_3 | 6336 | 114296 | 74 | -2299272851204 … -2299255867579 | 505810230453 … 505827328374 |
| 137 | rotating_complete | 9269 | 146413 | 74 | 3304473894170 … 3304494695999 | -182487073978 … -182466125736 |
| 138 | locked_complete | 857 | 51418 | 74 | 4533515254846 … 4533523015939 | -431864925374 … -431857112863 |
| 138 | prime | 4288 | 73520 | 74 | 2722405231375 … 2722417221746 | -152090452670 … -152078388779 |
| 138 | q_2 | 0 | 0 | 74 | 0 | 0 |
| 138 | q_mod4_1 | 3030 | 121944 | 74 | 4485251313275 … 4485269505197 | -369325156898 … -369306843032 |
| 138 | q_mod4_3 | 3020 | 112319 | 74 | -5366832790586 … -5366816030389 | 685520259260 … 685537131776 |
| 138 | rotating_complete | 4888 | 178065 | 74 | -798044172994 … -798018858301 | 163925715838 … 163951208596 |
| 139 | locked_complete | 132871 | 407857 | 74 | -1056054650592 … -1055992655807 | 190100420774 … 190162823416 |
| 139 | prime | 54553 | 75681 | 74 | 380902138894999 … 380902151213736 | -29452831113859 … -29452818719441 |
| 139 | q_2 | 79424 | 257216 | 74 | 1470640758300 … 1470679856036 | -164978798410 … -164939443458 |
| 139 | q_mod4_1 | 78618 | 129411 | 74 | -173804338479408 … -173804319352386 | 13284985423713 … 13285004680146 |
| 139 | q_mod4_3 | 129885 | 264390 | 74 | -204505210054143 … -204505170240638 | 16035632596650 … 16035672674545 |
| 139 | rotating_complete | 154933 | 243011 | 74 | -369067386895035 … -369067350935602 | 28098525682851 … 28098561885295 |
| 140 | locked_complete | 66940 | 363514 | 74 | -1055083393224 … -1055027969749 | 189931643836 … 189987430825 |
| 140 | prime | 45776 | 75981 | 74 | 375503247990233 … 375503260309727 | -28547704687966 … -28547692292491 |
| 140 | q_2 | 40156 | 234760 | 74 | 1470948864672 … 1470984675024 | -165074459700 … -165038414588 |
| 140 | q_mod4_1 | 50634 | 127641 | 74 | -178435258761241 … -178435239797107 | 13591998116804 … 13592017208579 |
| 140 | q_mod4_3 | 76648 | 245402 | 74 | -194472926826343 … -194472889893516 | 14823191076105 … 14823228254334 |
| 140 | rotating_complete | 100323 | 244010 | 74 | -358843013690611 … -358842977546509 | 26589472870834 … 26589509258946 |
| 141 | locked_complete | 16611 | 420914 | 74 | -2345325203388 … -2345261148059 | 227409693446 … 227474169689 |
| 141 | prime | 15710 | 73676 | 74 | 368245543255033 … 368245555255791 | -28214912314544 … -28214900240110 |
| 141 | q_2 | 8040 | 222500 | 74 | 1470091814915 … 1470125678957 | -164820034826 … -164785948284 |
| 141 | q_mod4_1 | 11055 | 131038 | 74 | -173713644838464 … -173713625320137 | 13184757159928 … 13184776809293 |
| 141 | q_mod4_3 | 16377 | 250452 | 74 | -191933792580963 … -191933754853813 | 14897391957996 … 14897429935598 |
| 141 | rotating_complete | 18569 | 181705 | 74 | -317504482119858 … -317504455715963 | 22402787259023 … 22402813844623 |
| 142 | locked_complete | 2766 | 377148 | 74 | -1993332424958 … -1993275061374 | 179924600078 … 179982340810 |
| 142 | prime | 2680 | 73723 | 74 | 375343568530924 … 375343580603490 | -29054678986015 … -29054666839726 |
| 142 | q_2 | 1341 | 211138 | 74 | 1533709313179 … 1533741500718 | -175005038405 … -174972639728 |
| 142 | q_mod4_1 | 1948 | 131122 | 74 | -179000545550894 … -179000525966207 | 13834436893976 … 13834456609785 |
| 142 | q_mod4_3 | 2834 | 218227 | 74 | -193758623948870 … -193758591005232 | 15088075599503 … 15088108761368 |
| 142 | rotating_complete | 3004 | 175181 | 74 | -215348685805435 … -215348661655663 | 13132472636479 … 13132496961432 |
| 143 | locked_complete | 2212 | 358734 | 74 | -1010295909967 … -1010241720722 | 56383386005 … 56437933984 |
| 143 | prime | 2145 | 73570 | 74 | 376311461517881 … 376311473578863 | -29281598301459 … -29281586166907 |
| 143 | q_2 | 1073 | 205086 | 74 | 1468885441580 … 1468916735044 | -164317313256 … -164285814706 |
| 143 | q_mod4_1 | 1575 | 121989 | 74 | -175828105751658 … -175828087570779 | 13599502115212 … 13599520418080 |
| 143 | q_mod4_3 | 2283 | 215435 | 74 | -197790091892978 … -197790059290463 | 15533921788694 … 15533954606644 |
| 143 | rotating_complete | 2341 | 173532 | 74 | -195825740447316 … -195825716647140 | 11735568324547 … 11735592298255 |
| 144 | locked_complete | 162 | 463 | 69 | 36146443366418 … 36146443379255 | -3722744899221 … -3722744885921 |
| 144 | prime | 296 | 366 | 69 | -27862837738198 … -27862837727794 | 3260759906691 … 3260759917461 |
| 144 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 144 | q_mod4_1 | 185 | 334 | 69 | 4698037991641 … 4698038001068 | 332630656229 … 332630665990 |
| 144 | q_mod4_3 | 355 | 766 | 69 | 36359113978929 … 36359114000247 | -2803401118155 … -2803401096071 |
| 144 | rotating_complete | 358 | 611 | 69 | 29317708486134 … 29317708503131 | -1720527394137 … -1720527376529 |
| 145 | locked_complete | 80 | 408 | 69 | 26580700143534 … 26580700154672 | -2479533574777 … -2479533563231 |
| 145 | prime | 212 | 358 | 69 | -6619450978205 … -6619450968187 | 1578748074908 … 1578748085284 |
| 145 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 145 | q_mod4_1 | 113 | 310 | 69 | 38176933399 … 38176942314 | 817342397325 … 817342406550 |
| 145 | q_mod4_3 | 199 | 726 | 69 | 19416778961978 … 19416778982164 | -1535629953994 … -1535629933082 |
| 145 | rotating_complete | 200 | 557 | 69 | 14617276378081 … 14617276393519 | -626373816525 … -626373800530 |
| 146 | locked_complete | 24 | 561 | 69 | 13827469656179 … 13827469671060 | -307900095617 … -307900080175 |
| 146 | prime | 49 | 319 | 69 | -192880471031 … -192880462269 | 540891276511 … 540891285592 |
| 146 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 146 | q_mod4_1 | 35 | 332 | 69 | -4132743907861 … -4132743898813 | 1247530919330 … 1247530928710 |
| 146 | q_mod4_3 | 52 | 679 | 69 | 18919802752898 … 18919802771785 | -1154362179872 … -1154362160306 |
| 146 | rotating_complete | 17 | 184 | 69 | -14406502400513 … -14406502395534 | 2021916342270 … 2021916347433 |
| 147 | locked_complete | 3 | 359 | 69 | 36877108582023 … 36877108590244 | -2445641390869 … -2445641382289 |
| 147 | prime | 9 | 322 | 69 | 13570992275774 … 13570992284502 | -1484491022153 … -1484491013103 |
| 147 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 147 | q_mod4_1 | 15 | 362 | 69 | -10453766938730 … -10453766928861 | 1675180384652 … 1675180394883 |
| 147 | q_mod4_3 | 18 | 608 | 69 | 28972455203981 … 28972455220570 | -2398825148104 … -2398825130907 |
| 147 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 148 | locked_complete | 2 | 276 | 69 | 8936993336555 … 8936993343888 | -277898552997 … -277898545388 |
| 148 | prime | 8 | 351 | 69 | -1364234534207 … -1364234523903 | 396501723400 … 396501734055 |
| 148 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 148 | q_mod4_1 | 13 | 343 | 69 | -7442251832202 … -7442251822324 | 2043899273737 … 2043899283958 |
| 148 | q_mod4_3 | 18 | 614 | 69 | 23483476564126 … 23483476581968 | -2209205036475 … -2209205018019 |
| 148 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 149 | locked_complete | 0 | 0 | 69 | 0 | 0 |
| 149 | prime | 205 | 340 | 69 | -16328815595773 … -16328815586451 | 2583735704066 … 2583735713728 |
| 149 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 149 | q_mod4_1 | 189 | 338 | 69 | 11154124627504 … 11154124636689 | -285034207302 … -285034197779 |
| 149 | q_mod4_3 | 184 | 272 | 69 | 32277561293642 … 32277561301075 | -2171072776624 … -2171072768919 |
| 149 | rotating_complete | 349 | 582 | 69 | 29068741212970 … 29068741228697 | -714081698988 … -714081682679 |
| 150 | locked_complete | 0 | 0 | 69 | 0 | 0 |
| 150 | prime | 172 | 355 | 69 | 50825536558808 … 50825536568628 | -3509436444726 … -3509436434551 |
| 150 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 150 | q_mod4_1 | 116 | 337 | 69 | 15887519444172 … 15887519453247 | -1445647034546 … -1445647025134 |
| 150 | q_mod4_3 | 114 | 278 | 69 | -39467833576168 … -39467833568643 | 5065019512537 … 5065019520340 |
| 150 | rotating_complete | 199 | 549 | 69 | -23326039336754 … -23326039321920 | 3723166100019 … 3723166115402 |
| 151 | locked_complete | 9 | 165 | 69 | 30804233570062 … 30804233574517 | -2724492944240 … -2724492939620 |
| 151 | prime | 49 | 371 | 69 | 4225819077367 … 4225819087841 | 262193810106 … 262193820951 |
| 151 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 151 | q_mod4_1 | 34 | 351 | 69 | 33531273620566 … 33531273630334 | -2558852807683 … -2558852797564 |
| 151 | q_mod4_3 | 33 | 300 | 69 | -9695440599851 … -9695440591548 | 2285488582785 … 2285488591388 |
| 151 | rotating_complete | 17 | 232 | 69 | 16718284667355 … 16718284673468 | -386326172509 … -386326166164 |
| 152 | locked_complete | 1 | 108 | 69 | 7438478593323 … 7438478595586 | -387272915605 … -387272913234 |
| 152 | prime | 9 | 374 | 69 | -6285403269948 … -6285403259390 | 2248154476319 … 2248154487251 |
| 152 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 152 | q_mod4_1 | 15 | 328 | 69 | 49209750681386 … 49209750690325 | -4537585585487 … -4537585576220 |
| 152 | q_mod4_3 | 14 | 288 | 69 | -25957673317595 … -25957673309554 | 3759629254623 … 3759629262952 |
| 152 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 153 | locked_complete | 0 | 0 | 69 | 0 | 0 |
| 153 | prime | 8 | 382 | 69 | 25363522376435 … 25363522387142 | -1265621098022 … -1265621086933 |
| 153 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 153 | q_mod4_1 | 12 | 327 | 69 | 39559161097629 … 39559161106939 | -3445781425626 … -3445781415989 |
| 153 | q_mod4_3 | 14 | 315 | 69 | -33262379537905 … -33262379529123 | 4142625695418 … 4142625704515 |
| 153 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 154 | locked_complete | 38 | 197 | 69 | 23613696527949 … 23613696533558 | -1985468964842 … -1985468959036 |
| 154 | prime | 176 | 338 | 69 | -20554687340546 … -20554687330922 | 2860547332759 … 2860547342721 |
| 154 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 154 | q_mod4_1 | 97 | 360 | 69 | 22266046252442 … 22266046262474 | -1393870111988 … -1393870101596 |
| 154 | q_mod4_3 | 97 | 302 | 69 | 24763554966925 … 24763554975258 | -1243930027316 … -1243930018681 |
| 154 | rotating_complete | 121 | 389 | 69 | 7346828350985 … 7346828361506 | 1141081415063 … 1141081425973 |
| 155 | locked_complete | 8 | 258 | 69 | 17077392675875 … 17077392682924 | -837564598868 … -837564591561 |
| 155 | prime | 28 | 339 | 69 | 8094780530200 … 8094780539554 | -142233008264 … -142232998571 |
| 155 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 155 | q_mod4_1 | 25 | 370 | 69 | 34998809830607 … 34998809840920 | -3189855592202 … -3189855581519 |
| 155 | q_mod4_3 | 23 | 319 | 69 | -16554693281339 … -16554693272518 | 3571997689711 … 3571997698851 |
| 155 | rotating_complete | 3 | 71 | 69 | -2440155961673 … -2440155959769 | 595862005935 … 595862007910 |
| 156 | locked_complete | 1 | 51 | 69 | 3346972593877 … 3346972595179 | -177304497448 … -177304496095 |
| 156 | prime | 14 | 357 | 69 | 3567144577238 … 3567144587214 | 624950233183 … 624950243516 |
| 156 | q_2 | 0 | 0 | 69 | 0 | 0 |
| 156 | q_mod4_1 | 16 | 326 | 69 | 57418117595796 … 57418117604573 | -5017641847668 … -5017641838565 |
| 156 | q_mod4_3 | 17 | 303 | 69 | -32249090145785 … -32249090137488 | 4328844577596 … 4328844586196 |
| 156 | rotating_complete | 1 | 53 | 69 | 531229644846 … 531229646261 | 94027808614 … 94027810082 |
| 157 | locked_complete | 400 | 1206 | 69 | -33539354365253 … -33539354331724 | 3625920615130 … 3625920649865 |
| 157 | prime | 205 | 340 | 69 | 455515602357457 … 455515602366779 | -37093327768731 … -37093327759069 |
| 157 | q_2 | 241 | 766 | 69 | -24968792334094 … -24968792312605 | 3202343059694 … 3202343081949 |
| 157 | q_mod4_1 | 189 | 338 | 69 | -208505363249581 … -208505363240396 | 16984631744431 … 16984631753954 |
| 157 | q_mod4_3 | 346 | 720 | 69 | -243414428196233 … -243414428176459 | 20397464489789 … 20397464510283 |
| 157 | rotating_complete | 349 | 582 | 69 | -399558672481474 … -399558672465747 | 31818634559071 … 31818634575380 |
| 158 | locked_complete | 201 | 1061 | 69 | -23537497755572 … -23537497726296 | 2307356676941 … 2307356707278 |
| 158 | prime | 172 | 355 | 69 | 482149024093730 … 482149024103550 | -39146805632893 … -39146805622718 |
| 158 | q_2 | 123 | 702 | 69 | -24952901322642 … -24952901303358 | 3199420041505 … 3199420061491 |
| 158 | q_mod4_1 | 116 | 337 | 69 | -227603269164832 … -227603269155757 | 19249913537121 … 19249913546533 |
| 158 | q_mod4_3 | 196 | 648 | 69 | -250435457404000 … -250435457386137 | 20092236515424 … 20092236533935 |
| 158 | rotating_complete | 199 | 549 | 69 | -376390885207449 … -376390885192615 | 28520138811534 … 28520138826917 |
| 159 | locked_complete | 47 | 1189 | 69 | -72234824845915 … -72234824814054 | 6837057052760 … 6837057085810 |
| 159 | prime | 49 | 371 | 69 | 532485772132998 … 532485772143472 | -44708383651829 … -44708383640984 |
| 159 | q_2 | 25 | 676 | 69 | -25725782448894 … -25725782430214 | 3341388305021 … 3341388324377 |
| 159 | q_mod4_1 | 34 | 351 | 69 | -260255909008507 … -260255908998739 | 22581074852525 … 22581074862644 |
| 159 | q_mod4_3 | 50 | 722 | 69 | -271236527675941 … -271236527656071 | 22808418320100 … 22808418340692 |
| 159 | rotating_complete | 17 | 232 | 69 | -138554800065530 … -138554800059417 | 9647215405320 … 9647215411665 |
| 160 | locked_complete | 6 | 842 | 69 | 6901283154753 … 6901283175945 | -1778960906607 … -1778960884573 |
| 160 | prime | 9 | 374 | 69 | 541557866739911 … 541557866750469 | -45965034007971 … -45965033997039 |
| 160 | q_2 | 5 | 680 | 69 | -27145886792384 … -27145886773280 | 3533358935434 … 3533358955218 |
| 160 | q_mod4_1 | 15 | 328 | 69 | -244027380014821 … -244027380005882 | 20676019718644 … 20676019727911 |
| 160 | q_mod4_3 | 18 | 616 | 69 | -289926357638432 … -289926357621377 | 24248373601257 … 24248373618928 |
| 160 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 161 | locked_complete | 5 | 852 | 69 | 1731659148808 … 1731659171501 | -505434182333 … -505434158788 |
| 161 | prime | 8 | 382 | 69 | 559700794864387 … 559700794875094 | -49323929880400 … -49323929869311 |
| 161 | q_2 | 5 | 646 | 69 | -9898518965230 … -9898518946690 | 1029189614725 … 1029189633911 |
| 161 | q_mod4_1 | 12 | 327 | 69 | -290700015631041 … -290700015621731 | 26586987822983 … 26586987832620 |
| 161 | q_mod4_3 | 18 | 659 | 69 | -279375860337125 … -279375860318493 | 24979260681096 … 24979260700387 |
| 161 | rotating_complete | 0 | 0 | 69 | 0 | 0 |
| 162 | locked_complete | 5722 | 16279 | 72 | -2509208283030 … -2509207019074 | 451169115485 … 451170395720 |
| 162 | prime | 8222 | 9435 | 72 | -910599161089 … -910598386243 | 190577029397 … 190577813678 |
| 162 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 162 | q_mod4_1 | 7857 | 13301 | 72 | 11360716456828 … 11360717477992 | -651215831104 … -651214796639 |
| 162 | q_mod4_3 | 13286 | 27790 | 72 | -4938804512912 … -4938802356170 | 775607027643 … 775609212175 |
| 162 | rotating_complete | 15363 | 24734 | 72 | 14570015162056 … 14570017063720 | -1051109894864 … -1051107968466 |
| 163 | locked_complete | 2865 | 13829 | 72 | -2507731146113 … -2507730073202 | 450852088776 … 450853175516 |
| 163 | prime | 6404 | 9529 | 72 | 6543896991299 … 6543897766508 | -493255091760 … -493254307022 |
| 163 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 163 | q_mod4_1 | 4940 | 12884 | 72 | 6759414565434 … 6759415555026 | -534582173439 … -534581170963 |
| 163 | q_mod4_3 | 7696 | 25579 | 72 | -7803265833705 … -7803263853473 | 1345195170329 … 1345197176140 |
| 163 | rotating_complete | 9691 | 24504 | 72 | 4197371367188 … 4197373240395 | -8251095079 … -8249197368 |
| 164 | locked_complete | 915 | 21197 | 72 | -1245281341450 … -1245279694696 | 599443139915 … 599444807866 |
| 164 | prime | 1717 | 9196 | 72 | 273539084713 … 273539822590 | -70031777242 … -70031030169 |
| 164 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 164 | q_mod4_1 | 1083 | 13382 | 72 | 3209860837236 … 3209861860336 | -32941043082 … -32940006600 |
| 164 | q_mod4_3 | 1647 | 26174 | 72 | 1902861813654 … 1902863844391 | 439522636549 … 439524693460 |
| 164 | rotating_complete | 1681 | 17621 | 72 | 14239250934169 … 14239252229637 | -1183233232918 … -1183231919829 |
| 165 | locked_complete | 151 | 17681 | 72 | 2184887510025 … 2184888859557 | 214977510086 … 214978877299 |
| 165 | prime | 287 | 9059 | 72 | -190065618975 … -190064886471 | 95147408519 … 95148150082 |
| 165 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 165 | q_mod4_1 | 215 | 13398 | 72 | 7959988573683 … 7959989599690 | -667695233124 … -667694193719 |
| 165 | q_mod4_3 | 314 | 22709 | 72 | -2105915668097 … -2105913904779 | 835675210320 … 835676996347 |
| 165 | rotating_complete | 219 | 14142 | 72 | 8697977644134 … 8697978606181 | -765759020153 … -765758043964 |
| 166 | locked_complete | 121 | 16334 | 72 | 1663718746309 … 1663720014961 | 217913335075 … 217914620061 |
| 166 | prime | 231 | 9254 | 72 | 5442946559202 … 5442947311775 | -574154289124 … -574153527297 |
| 166 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 166 | q_mod4_1 | 177 | 12519 | 72 | 1747413506492 … 1747414471690 | 181778689015 … 181779666732 |
| 166 | q_mod4_3 | 255 | 22275 | 72 | -1061307982040 … -1061306257704 | 574812439493 … 574814186104 |
| 166 | rotating_complete | 163 | 13263 | 72 | 3705575038936 … 3705575940139 | -249493395733 … -249492481267 |
| 167 | locked_complete | 0 | 0 | 72 | 0 | 0 |
| 167 | prime | 6497 | 9501 | 72 | 5730408919656 … 5730409681422 | -423438361551 … -423437590284 |
| 167 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 167 | q_mod4_1 | 7799 | 13147 | 72 | -5428478728337 … -5428477721117 | 782100456109 … 782101476476 |
| 167 | q_mod4_3 | 7586 | 11528 | 72 | -1965616482128 … -1965615603997 | 1047981007653 … 1047981897312 |
| 167 | rotating_complete | 15339 | 24620 | 72 | -1742054036436 … -1742052161454 | 1102693221256 … 1102695120858 |
| 168 | locked_complete | 0 | 0 | 72 | 0 | 0 |
| 168 | prime | 5285 | 9523 | 72 | -3563431955100 … -3563431185484 | 938869157271 … 938869936410 |
| 168 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 168 | q_mod4_1 | 4917 | 12974 | 72 | -8433978971861 … -8433977981294 | 1003440609269 … 1003441612810 |
| 168 | q_mod4_3 | 4809 | 11797 | 72 | 10338329042860 … 10338329947437 | -536496124147 … -536495207773 |
| 168 | rotating_complete | 9648 | 24619 | 72 | 13527013831543 … 13527015702843 | -1007155730670 … -1007153834751 |
| 169 | locked_complete | 343 | 6384 | 72 | -22692381778 … -22691890551 | -38654102654 … -38653605043 |
| 169 | prime | 1697 | 9206 | 72 | -7905935629599 … -7905934874633 | 1402748639021 … 1402749403193 |
| 169 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 169 | q_mod4_1 | 1082 | 13375 | 72 | 9091980031177 … 9091981063475 | -964478314400 … -964477268727 |
| 169 | q_mod4_3 | 1075 | 11223 | 72 | -2830015511164 … -2830014652842 | 963116853953 … 963117723498 |
| 169 | rotating_complete | 1683 | 17538 | 72 | 12743363598745 … 12743364906475 | -943957890972 … -943956565704 |
| 170 | locked_complete | 56 | 6225 | 72 | -1519935353837 … -1519934885363 | 170824844749 … 170825319448 |
| 170 | prime | 287 | 9337 | 72 | 9303622577426 … 9303623336089 | -411023979681 … -411023211681 |
| 170 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 170 | q_mod4_1 | 213 | 13389 | 72 | 2114348018083 … 2114349050336 | -149725502431 … -149724456789 |
| 170 | q_mod4_3 | 216 | 11334 | 72 | -13275003193825 … -13275002322991 | 1994895188442 … 1994896070610 |
| 170 | rotating_complete | 219 | 14292 | 72 | 5161682871604 … 5161683850144 | -339135614163 … -339134621331 |
| 171 | locked_complete | 45 | 5292 | 72 | 4063167654754 … 4063168075925 | -558917404592 … -558916978129 |
| 171 | prime | 231 | 9227 | 72 | -11708293337216 … -11708292588856 | 1799056916352 … 1799057673939 |
| 171 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 171 | q_mod4_1 | 177 | 12367 | 72 | -400983053416 … -400982106089 | 262397308898 … 262398268592 |
| 171 | q_mod4_3 | 179 | 11366 | 72 | 10888324753847 … 10888325625704 | -730698636949 … -730697753726 |
| 171 | rotating_complete | 163 | 13538 | 72 | 16121042765602 … 16121043677769 | -1416773631468 … -1416772705763 |
| 172 | locked_complete | 1376 | 6836 | 72 | 5631537101483 … 5631537629852 | -765260437621 … -765259902416 |
| 172 | prime | 5671 | 9327 | 72 | -11749181991941 … -11749181231227 | 1684214829198 … 1684215599239 |
| 172 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 172 | q_mod4_1 | 4076 | 13827 | 72 | 2715083386699 … 2715084444511 | 22782285946 … 22783357585 |
| 172 | q_mod4_3 | 4003 | 11518 | 72 | 7372829813999 … 7372830712062 | -301523979631 … -301523070050 |
| 172 | rotating_complete | 6606 | 18339 | 72 | 11085792161300 … 11085793560894 | -388883214778 … -388881796845 |
| 173 | locked_complete | 335 | 10255 | 72 | 9944956631414 … 9944957427228 | -905182867281 … -905182061212 |
| 173 | prime | 984 | 8936 | 72 | -7734248706630 … -7734247983296 | 1255614137153 … 1255614869423 |
| 173 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 173 | q_mod4_1 | 634 | 13343 | 72 | 1506424425378 … 1506425461628 | 24187158994 … 24188208587 |
| 173 | q_mod4_3 | 630 | 11473 | 72 | 4550078856922 … 4550079745926 | 129249822560 … 129250723037 |
| 173 | rotating_complete | 800 | 13446 | 72 | 4292454110007 … 4292455085051 | -263417354937 … -263416366447 |
| 174 | locked_complete | 91 | 5405 | 72 | 4407375984200 … 4407376412125 | -601505400009 … -601504966679 |
| 174 | prime | 460 | 9206 | 72 | -4447949680126 … -4447948937349 | 813182781495 … 813183533478 |
| 174 | q_2 | 0 | 0 | 72 | 0 | 0 |
| 174 | q_mod4_1 | 326 | 12447 | 72 | 687941000632 … 687941964034 | 311638666596 … 311639642445 |
| 174 | q_mod4_3 | 326 | 11489 | 72 | 2483869738269 … 2483870626067 | 228083125560 … 228084024847 |
| 174 | rotating_complete | 390 | 15817 | 72 | 12058584013987 … 12058585140009 | -914908449905 … -914907308066 |
| 175 | locked_complete | 14232 | 43540 | 72 | -9086174578919 … -9086171192279 | 877067361698 … 877070791878 |
| 175 | prime | 6497 | 9501 | 72 | 437643280023333 … 437643280785099 | -33812009365192 … -33812008593925 |
| 175 | q_2 | 8516 | 27500 | 72 | -9484029784861 … -9484027651426 | 1122025164153 … 1122027325088 |
| 175 | q_mod4_1 | 7799 | 13147 | 72 | -203463139601134 … -203463138593914 | 15615985508733 … 15615986529100 |
| 175 | q_mod4_3 | 13306 | 27576 | 72 | -233114735007976 … -233114732874589 | 18042646870089 … 18042649031052 |
| 175 | rotating_complete | 15339 | 24620 | 72 | -423294723786675 … -423294721911693 | 32156267473706 … 32156269373308 |
| 176 | locked_complete | 7165 | 38798 | 72 | -7801267165091 … -7801264141458 | 710525728518 … 710528790949 |
| 176 | prime | 5285 | 9523 | 72 | 441929238129397 … 441929238899013 | -34061729893883 … -34061729114744 |
| 176 | q_2 | 4301 | 25082 | 72 | -9486868519311 … -9486866564325 | 1122662736356 … 1122664716424 |
| 176 | q_mod4_1 | 4917 | 12974 | 72 | -204686338686865 … -204686337696298 | 15803444156827 … 15803445160368 |
| 176 | q_mod4_3 | 7677 | 25527 | 72 | -236178373750023 … -236178371772346 | 18104449144995 … 18104451148199 |
| 176 | rotating_complete | 9648 | 24619 | 72 | -414809419418148 … -414809417546848 | 30833456946567 … 30833458842486 |
| 177 | locked_complete | 1774 | 45023 | 72 | -24513966418863 … -24513962928997 | 2310939915002 … 2310943449891 |
| 177 | prime | 1697 | 9206 | 72 | 439402021587306 … 439402022342272 | -33968543255975 … -33968542491803 |
| 177 | q_2 | 861 | 23890 | 72 | -9467439648499 … -9467437778801 | 1118715281516 … 1118717175104 |
| 177 | q_mod4_1 | 1082 | 13375 | 72 | -215055011145266 … -215055010112968 | 16795668874075 … 16795669919748 |
| 177 | q_mod4_3 | 1649 | 26061 | 72 | -223256330073296 … -223256328061274 | 17008194621527 … 17008196659610 |
| 177 | rotating_complete | 1683 | 17538 | 72 | -323586518501411 … -323586517193681 | 21343457454088 … 21343458779356 |
| 178 | locked_complete | 293 | 39849 | 72 | -38906088068918 … -38906085047735 | 4079225153678 … 4079228214710 |
| 178 | prime | 287 | 9337 | 72 | 438921461267290 … 438921462025953 | -33969680619416 … -33969679851416 |
| 178 | q_2 | 144 | 22602 | 72 | -9831135411612 … -9831133643178 | 1181246149015 … 1181247940051 |
| 178 | q_mod4_1 | 213 | 13389 | 72 | -194928482826331 … -194928481794078 | 14828847683896 … 14828848729538 |
| 178 | q_mod4_3 | 313 | 22706 | 72 | -242721642946659 … -242721641200450 | 18930706730517 … 18930708499432 |
| 178 | rotating_complete | 219 | 14292 | 72 | -156994713834446 … -156994712855906 | 8756562164137 … 8756563156969 |
| 179 | locked_complete | 235 | 37904 | 72 | -26442638244267 … -26442635305642 | 2543146676813 … 2543149653342 |
| 179 | prime | 231 | 9227 | 72 | 434308258613990 … 434308259362350 | -33775493220017 … -33775492462430 |
| 179 | q_2 | 116 | 21806 | 72 | -8671626753804 … -8671625047973 | 1010846729772 … 1010848457409 |
| 179 | q_mod4_1 | 177 | 12367 | 72 | -201224657106370 … -201224656159043 | 15636196753008 … 15636197712702 |
| 179 | q_mod4_3 | 257 | 22426 | 72 | -230995831166545 … -230995829423394 | 17827275108839 … 17827276874416 |
| 179 | rotating_complete | 163 | 13538 | 72 | -127928988391217 … -127928987479050 | 6887196998315 … 6887197924020 |
| 180 | locked_complete | 3564 | 10107 | 71 | -14325236201852 … -14325235740822 | 1800383815556 … 1800384286693 |
| 180 | prime | 5296 | 6113 | 71 | -5281820762208 … -5281820472891 | 487775828986 … 487776124416 |
| 180 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 180 | q_mod4_1 | 4810 | 8122 | 71 | 4941069170902 … 4941069539953 | -431002398389 … -431002021216 |
| 180 | q_mod4_3 | 8214 | 17223 | 71 | -15024300360634 … -15024299571891 | 1598289338297 … 1598290144263 |
| 180 | rotating_complete | 9410 | 15182 | 71 | -1434539637599 … -1434538946327 | 97666924488 … 97667630942 |
| 181 | locked_complete | 1784 | 8579 | 71 | -14896474704698 … -14896474311812 | 1874295374698 … 1874295776163 |
| 181 | prime | 4047 | 6117 | 71 | -2506522994167 … -2506522700987 | 210700713234 … 210701012531 |
| 181 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 181 | q_mod4_1 | 3006 | 7867 | 71 | 2192562396859 … 2192562752153 | -156672942298 … -156672579137 |
| 181 | q_mod4_3 | 4748 | 15812 | 71 | -15057537761787 … -15057537040133 | 1601491095932 … 1601491833398 |
| 181 | rotating_complete | 5891 | 14964 | 71 | -2761543114470 … -2761542441858 | 203905261022 … 203905948598 |
| 182 | locked_complete | 569 | 13246 | 71 | -20073695091784 … -20073694489510 | 2411250209670 … 2411250825190 |
| 182 | prime | 1071 | 5904 | 71 | -3153428723902 … -3153428445887 | 287142449874 … 287142733793 |
| 182 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 182 | q_mod4_1 | 659 | 8200 | 71 | -1206676877385 … -1206676509499 | 94532527968 … 94532904054 |
| 182 | q_mod4_3 | 1019 | 16200 | 71 | -11021839917374 … -11021839177914 | 1276486488728 … 1276487244388 |
| 182 | rotating_complete | 989 | 10496 | 71 | -1705508925899 … -1705508469661 | 130627662194 … 130628128928 |
| 183 | locked_complete | 94 | 11044 | 71 | -16369942800431 … -16369942308288 | 1982178720439 … 1982179223626 |
| 183 | prime | 180 | 5864 | 71 | -897467314220 … -897467036442 | -35929611475 … -35929327833 |
| 183 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 183 | q_mod4_1 | 135 | 8304 | 71 | -9231087635670 … -9231087260779 | 1114929223499 … 1114929606694 |
| 183 | q_mod4_3 | 202 | 14084 | 71 | -4486187590039 … -4486186946934 | 452766974211 … 452767631400 |
| 183 | rotating_complete | 121 | 8019 | 71 | -1183871746264 … -1183871415225 | 215353268675 … 215353607733 |
| 184 | locked_complete | 74 | 10057 | 71 | -6901198943358 … -6901198501210 | 829202297149 … 829202749354 |
| 184 | prime | 144 | 5983 | 71 | 156478561156 … 156478844541 | -23337371351 … -23337081983 |
| 184 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 184 | q_mod4_1 | 114 | 7720 | 71 | -7281373275660 … -7281372922879 | 752333101414 … 752333461915 |
| 184 | q_mod4_3 | 164 | 13877 | 71 | -8074699678195 … -8074699039134 | 910801635972 … 910802288910 |
| 184 | rotating_complete | 89 | 7501 | 71 | -2909539557544 … -2909539252266 | 321662104148 … 321662416927 |
| 185 | locked_complete | 0 | 0 | 71 | 0 | 0 |
| 185 | prime | 4139 | 6104 | 71 | 5765178963705 … 5765179253403 | -309281996518 … -309281700716 |
| 185 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 185 | q_mod4_1 | 4771 | 8111 | 71 | -67308720599 … -67308353587 | 173197489097 … 173197864220 |
| 185 | q_mod4_3 | 4619 | 7065 | 71 | 5151977838350 … 5151978151737 | -422765354842 … -422765034390 |
| 185 | rotating_complete | 9344 | 15118 | 71 | 3365696998927 … 3365697674013 | -24579548167 … -24578857963 |
| 186 | locked_complete | 0 | 0 | 71 | 0 | 0 |
| 186 | prime | 3379 | 6169 | 71 | 11363883898991 … 11363884189694 | -940656410983 … -940656114111 |
| 186 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 186 | q_mod4_1 | 2992 | 8005 | 71 | 6051882584276 … 6051882946377 | -524900888895 … -524900518789 |
| 186 | q_mod4_3 | 2929 | 7248 | 71 | -6551266039510 … -6551265714766 | 904601191215 … 904601523207 |
| 186 | rotating_complete | 5845 | 15133 | 71 | -1089957383150 … -1089956706199 | 463439957189 … 463440649273 |
| 187 | locked_complete | 213 | 3940 | 71 | 11418939627585 … 11418939804922 | -1006893017815 … -1006892836538 |
| 187 | prime | 1063 | 5985 | 71 | -5062122297453 … -5062122008775 | 700924317017 … 700924611680 |
| 187 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 187 | q_mod4_1 | 661 | 8239 | 71 | 11861307884161 … 11861308260256 | -935354964950 … -935354580616 |
| 187 | q_mod4_3 | 660 | 6932 | 71 | 4052113542873 … 4052113852592 | -325625400464 … -325625083813 |
| 187 | rotating_complete | 991 | 10571 | 71 | 2256243414789 … 2256243876813 | -1906549105 … -1906076510 |
| 188 | locked_complete | 35 | 3926 | 71 | 14098480314660 … 14098480488232 | -1310355462950 … -1310355285452 |
| 188 | prime | 180 | 6046 | 71 | -3334019937185 … -3334019647075 | 686614693004 … 686614989160 |
| 188 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 188 | q_mod4_1 | 134 | 8218 | 71 | 12138129944899 … 12138130320803 | -980602842045 … -980602457923 |
| 188 | q_mod4_3 | 141 | 7044 | 71 | 2014386423431 … 2014386742084 | -274667111269 … -274666785572 |
| 188 | rotating_complete | 121 | 8064 | 71 | -9593424921948 … -9593424591092 | 976534047808 … 976534386728 |
| 189 | locked_complete | 28 | 3283 | 71 | 12451040170016 … 12451040317065 | -1132089785587 … -1132089635255 |
| 189 | prime | 144 | 5962 | 71 | 2186025293895 … 2186025581154 | -230115110491 … -230114817270 |
| 189 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 189 | q_mod4_1 | 114 | 7596 | 71 | 6455109013349 … 6455109357867 | -275931115498 … -275930763384 |
| 189 | q_mod4_3 | 116 | 6990 | 71 | 2064543202362 … 2064543518385 | -1541166428 … -1540843415 |
| 189 | rotating_complete | 89 | 7591 | 71 | 2262141350774 … 2262141659354 | -31325733531 … -31325417360 |
| 190 | locked_complete | 856 | 4231 | 71 | 9287148983925 … 9287149178905 | -740737547535 … -740737348324 |
| 190 | prime | 3606 | 6030 | 71 | -217127183885 … -217126899563 | 31608468133 … 31608758485 |
| 190 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 190 | q_mod4_1 | 2473 | 8473 | 71 | 11856650512446 … 11856650896390 | -984569214577 … -984568822160 |
| 190 | q_mod4_3 | 2439 | 7163 | 71 | -785663505535 … -785663177858 | 393362926246 … 393363261086 |
| 190 | rotating_complete | 3970 | 11243 | 71 | 568431437532 … 568431941547 | 278124502331 … 278125017589 |
| 191 | locked_complete | 208 | 6315 | 71 | 6293975883907 … 6293976173265 | -247572752773 … -247572457100 |
| 191 | prime | 613 | 5786 | 71 | 1001773881354 … 1001774155198 | -15764895071 … -15764615441 |
| 191 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 191 | q_mod4_1 | 395 | 8237 | 71 | 13019947089299 … 13019947466570 | -1041160536419 … -1041160150911 |
| 191 | q_mod4_3 | 392 | 7089 | 71 | -3309780540039 … -3309780215935 | 523758410331 … 523758741524 |
| 191 | rotating_complete | 468 | 8023 | 71 | -2064205598655 … -2064205258876 | 378066558482 … 378066906284 |
| 192 | locked_complete | 56 | 3313 | 71 | 12325590132123 … 12325590279315 | -1111813941460 … -1111813790955 |
| 192 | prime | 287 | 5943 | 71 | 3454899817310 … 3454900097978 | -274309399140 … -274309112529 |
| 192 | q_2 | 0 | 0 | 71 | 0 | 0 |
| 192 | q_mod4_1 | 206 | 7617 | 71 | 9593280546736 … 9593280892003 | -691618192242 … -691617839358 |
| 192 | q_mod4_3 | 210 | 7090 | 71 | -2398442969368 … -2398442646812 | 450049425555 … 450049755201 |
| 192 | rotating_complete | 219 | 9066 | 71 | 1051732186197 … 1051732566964 | 44537071010 … 44537460843 |
| 193 | locked_complete | 8855 | 27138 | 71 | -4288717084184 … -4288715843142 | 568118597184 … 568119865364 |
| 193 | prime | 4139 | 6104 | 71 | 309610491046505 … 309610491336203 | -24307843833244 … -24307843537442 |
| 193 | q_2 | 5297 | 17128 | 71 | -6477117835061 … -6477117053453 | 952192188597 … 952192987333 |
| 193 | q_mod4_1 | 4771 | 8111 | 71 | -142825553426925 … -142825553059913 | 11302821050443 … 11302821425566 |
| 193 | q_mod4_3 | 8180 | 17081 | 71 | -153252041741361 … -153252040967712 | 11448470269582 … 11448471060312 |
| 193 | rotating_complete | 9344 | 15118 | 71 | -285564441357810 … -285564440682724 | 21527519933128 … 21527520623332 |
| 194 | locked_complete | 4462 | 24068 | 71 | -6022545312104 … -6022544210693 | 794097951982 … 794099077461 |
| 194 | prime | 3379 | 6169 | 71 | 304488307996418 … 304488308287121 | -23500074069413 … -23500073772541 |
| 194 | q_2 | 2679 | 15498 | 71 | -6478215519759 … -6478214809739 | 952310679606 … 952311405124 |
| 194 | q_mod4_1 | 2992 | 8005 | 71 | -148617413557879 … -148617413195778 | 11799757754139 … 11799758124245 |
| 194 | q_mod4_3 | 4716 | 15828 | 71 | -142339289234275 … -142339288516699 | 10144562943843 … 10144563677247 |
| 194 | rotating_complete | 5845 | 15133 | 71 | -271988995642917 … -271988994965966 | 19743370436597 … 19743371128681 |
| 195 | locked_complete | 1104 | 28012 | 71 | -16298204686468 … -16298203403592 | 1705328286708 … 1705329597596 |
| 195 | prime | 1063 | 5985 | 71 | 308540277116487 … 308540277405165 | -24069625292870 … -24069624998207 |
| 195 | q_2 | 537 | 14940 | 71 | -6363747615540 … -6363746923798 | 932755997340 … 932756704022 |
| 195 | q_mod4_1 | 661 | 8239 | 71 | -148357078024009 … -148357077647914 | 11656729572608 … 11656729956942 |
| 195 | q_mod4_3 | 1018 | 16128 | 71 | -146472492323186 … -146472491590629 | 10826301284041 … 10826302032726 |
| 195 | rotating_complete | 991 | 10571 | 71 | -209089564971172 … -209089564509148 | 13495021841091 … 13495022313686 |
| 196 | locked_complete | 183 | 24960 | 71 | -10608993602432 … -10608992462092 | 1049950007317 … 1049951172617 |
| 196 | prime | 180 | 6046 | 71 | 312289448968787 … 312289449258897 | -24698627179321 … -24698626883165 |
| 196 | q_2 | 91 | 14176 | 71 | -6795596900792 … -6795596243758 | 999228807806 … 999229479016 |
| 196 | q_mod4_1 | 134 | 8218 | 71 | -142384032530693 … -142384032154789 | 11395559091304 … 11395559475426 |
| 196 | q_mod4_3 | 202 | 14084 | 71 | -155811168750736 … -155811168108974 | 11652806560472 … 11652807216318 |
| 196 | rotating_complete | 121 | 8064 | 71 | -84513550091958 … -84513549761102 | 4387045866749 … 4387046205669 |
| 197 | locked_complete | 145 | 23342 | 71 | -5037946715403 … -5037945668824 | 317384607052 … 317385676973 |
| 197 | prime | 144 | 5962 | 71 | 312014324382696 … 312014324669955 | -24876082449282 … -24876082156061 |
| 197 | q_2 | 73 | 13622 | 71 | -6368398463641 … -6368397831434 | 954996088871 … 954996734700 |
| 197 | q_mod4_1 | 114 | 7596 | 71 | -144242911880719 … -144242911536201 | 11637112443495 … 11637112795609 |
| 197 | q_mod4_3 | 164 | 13840 | 71 | -154329906559385 … -154329905927745 | 11704352352405 … 11704352997885 |
| 197 | rotating_complete | 89 | 7591 | 71 | -83536913577460 … -83536913268880 | 4840110388912 … 4840110705083 |

| track | A | odd Ω | count | bits | signed h=1 ticks | signed h=2 ticks |
|---|---|---|---|---|---|---|
| quartic-8 | 12 | False | 182 | 68 | -3096436712907 … -3096436709356 | 458141722247 … 458141725980 |
| quartic-8 | 12 | True | 178 | 68 | -12272907369607 … -12272907366152 | 1729128154133 … 1729128157766 |
| quartic-8 | 24 | False | 178 | 68 | -3688767428932 … -3688767425517 | 562895451700 … 562895455293 |
| quartic-8 | 24 | True | 178 | 68 | -12609468426052 … -12609468422638 | 1784861206410 … 1784861210002 |
| quartic-8 | 120 | False | 172 | 68 | -1204070615158 … -1204070611861 | 122597147497 … 122597150966 |
| quartic-8 | 120 | True | 166 | 68 | -7918850931262 … -7918850928097 | 980980225029 … 980980228360 |
| quartic-8 | 720 | False | 198 | 68 | -2746132799715 … -2746132795856 | 386058754798 … 386058758855 |
| quartic-8 | 720 | True | 220 | 68 | -9490883194736 … -9490883190448 | 1381978720168 … 1381978724676 |
| quartic-8 | 900 | False | 176 | 68 | 2016471064749 … 2016471068019 | -399001765057 … -399001761611 |
| quartic-8 | 900 | True | 192 | 68 | -35761630695223 … -35761630691585 | 5101398533570 … 5101398537400 |
| quartic-12 | 12 | False | 975 | 69 | 27056998524755 … 27056998550381 | -2039924006240 … -2039923979639 |
| quartic-12 | 12 | True | 976 | 69 | 15907967525542 … 15907967551070 | -838600185448 … -838600158944 |
| quartic-12 | 24 | False | 931 | 69 | 26999929931801 … 26999929955781 | -2025351010980 … -2025350986069 |
| quartic-12 | 24 | True | 952 | 69 | 15933940924048 … 15933940948535 | -835916278736 … -835916253297 |
| quartic-12 | 120 | False | 913 | 69 | 27926717520044 … 27926717543530 | -2203734305909 … -2203734281510 |
| quartic-12 | 120 | True | 916 | 69 | 17361828317068 … 17361828340618 | -1047496620166 … -1047496595700 |
| quartic-12 | 720 | False | 917 | 69 | 29784944241517 … 29784944265485 | -2443050782387 … -2443050757502 |
| quartic-12 | 720 | True | 882 | 69 | 16708671433371 … 16708671456435 | -1045959139106 … -1045959115160 |
| quartic-12 | 900 | False | 903 | 69 | 21194472146490 … 21194472170789 | -1033900157708 … -1033900132506 |
| quartic-12 | 900 | True | 886 | 69 | 13420108988232 … 13420109011704 | -597874997990 … -597874973632 |
| quartic-16 | 12 | False | 2734 | 70 | -19937923636607 … -19937923531863 | 2623100109008 … 2623100216486 |
| quartic-16 | 12 | True | 2706 | 70 | -24198214999896 … -24198214895256 | 3243577844070 … 3243577951416 |
| quartic-16 | 24 | False | 2604 | 70 | -19892996087337 … -19892995987180 | 2612875180113 … 2612875282874 |
| quartic-16 | 24 | True | 2574 | 70 | -24086478115954 … -24086478016462 | 3226794025108 … 3226794127174 |
| quartic-16 | 120 | False | 2608 | 70 | -19944049205211 … -19944049105106 | 2616267360203 … 2616267462916 |
| quartic-16 | 120 | True | 2564 | 70 | -24039962179734 … -24039962081224 | 3213720335771 … 3213720436845 |
| quartic-16 | 720 | False | 2548 | 70 | -20038248267227 … -20038248167924 | 2641374812372 … 2641374914223 |
| quartic-16 | 720 | True | 2520 | 70 | -24065448220241 … -24065448123049 | 3251420873120 … 3251420972832 |
| quartic-16 | 900 | False | 2466 | 70 | -17692274961203 … -17692274865419 | 2227962378938 … 2227962477188 |
| quartic-16 | 900 | True | 2450 | 70 | -22807534235473 … -22807534141037 | 2999754569327 … 2999754666213 |
| quartic-24 | 12 | False | 10714 | 71 | 8022791767413 … 8022792319377 | -1641700488937 … -1641699926259 |
| quartic-24 | 12 | True | 10641 | 71 | 7211605760487 … 7211606305316 | -1529598317907 … -1529597762437 |
| quartic-24 | 24 | False | 10132 | 71 | 7980752090234 … 7980752614530 | -1636096694218 … -1636096159790 |
| quartic-24 | 24 | True | 10099 | 71 | 7264203463099 … 7264203983190 | -1537511826365 … -1537511296175 |
| quartic-24 | 120 | False | 10204 | 71 | 7978840451052 … 7978840978227 | -1637255586000 … -1637255048621 |
| quartic-24 | 120 | True | 10199 | 71 | 7242474444596 … 7242474968263 | -1536380304341 … -1536379770475 |
| quartic-24 | 720 | False | 9568 | 71 | 7954086555337 … 7954087048677 | -1624474850753 … -1624474347845 |
| quartic-24 | 720 | True | 9549 | 71 | 7230476493815 … 7230476986777 | -1501674125765 … -1501673623254 |
| quartic-24 | 900 | False | 9288 | 71 | 9112704469187 … 9112704955045 | -1826559352974 … -1826558857828 |
| quartic-24 | 900 | True | 9273 | 71 | 7220512666973 … 7220513149280 | -1539436630003 … -1539436138423 |
| quartic-32 | 12 | False | 26952 | 72 | 12260804470167 … 12260806536083 | -1064173848120 … -1064171755252 |
| quartic-32 | 12 | True | 26946 | 72 | 12259584031755 … 12259586094664 | -1134761315304 … -1134759225449 |
| quartic-32 | 24 | False | 25524 | 72 | 12230945280999 … 12230947241964 | -1060068499142 … -1060066512653 |
| quartic-32 | 24 | True | 25580 | 72 | 12293044037302 … 12293045992416 | -1139383360238 … -1139381379544 |
| quartic-32 | 120 | False | 25982 | 72 | 12151539999177 … 12151541985898 | -1047341019705 … -1047339007002 |
| quartic-32 | 120 | True | 25974 | 72 | 12312804791842 … 12312806773420 | -1143030738320 … -1143028730768 |
| quartic-32 | 720 | False | 24084 | 72 | 12117189544227 … 12117191394969 | -1058641844641 … -1058639969815 |
| quartic-32 | 720 | True | 24036 | 72 | 12509659545325 … 12509661401357 | -1186131161301 … -1186129281233 |
| quartic-32 | 900 | False | 23470 | 72 | 12534678777513 … 12534680583589 | -1129366772757 … -1129364943211 |
| quartic-32 | 900 | True | 23490 | 72 | 12092877695549 … 12092879498611 | -1108750889377 … -1108749062825 |
| quartic-40 | 12 | False | 54557 | 73 | -1514281328293 … -1514274703434 | 31715221524 … 31721900940 |
| quartic-40 | 12 | True | 54656 | 73 | 2518093602356 … 2518100224316 | -455370685094 … -455364008478 |
| quartic-40 | 24 | False | 51819 | 73 | -1543523984082 … -1543517707196 | 35787557036 … 35793885741 |
| quartic-40 | 24 | True | 51956 | 73 | 2531438643611 … 2531444951534 | -456403592822 … -456397232943 |
| quartic-40 | 120 | False | 52549 | 73 | -1548944187214 … -1548937816907 | 35733745055 … 35740167911 |
| quartic-40 | 120 | True | 52524 | 73 | 2530500688922 … 2530507080941 | -456040047034 … -456033602491 |
| quartic-40 | 720 | False | 49021 | 73 | -1845577348190 … -1845571381586 | 79932057027 … 79938072652 |
| quartic-40 | 720 | True | 48870 | 73 | 2319010876677 … 2319016825812 | -426118266869 … -426112268864 |
| quartic-40 | 900 | False | 47499 | 73 | -2020831865339 … -2020826091944 | 110329053992 … 110334874886 |
| quartic-40 | 900 | True | 47548 | 73 | 2562556273359 … 2562562059981 | -450068751371 … -450062917201 |
| quartic-48 | 12 | False | 96473 | 73 | -10871751310064 … -10871741501106 | 1328252606123 … 1328262511554 |
| quartic-48 | 12 | True | 96658 | 73 | -10965194464098 … -10965184646990 | 1334979997332 … 1334989911098 |
| quartic-48 | 24 | False | 91775 | 73 | -10882679527866 … -10882670187570 | 1329716826971 … 1329726259042 |
| quartic-48 | 24 | True | 91868 | 73 | -10949791431675 … -10949782090389 | 1332782491422 … 1332791924576 |
| quartic-48 | 120 | False | 93219 | 73 | -10886536631046 … -10886527117753 | 1330438149990 … 1330447756502 |
| quartic-48 | 120 | True | 93254 | 73 | -10946405830114 … -10946396330712 | 1332860693370 … 1332870286026 |
| quartic-48 | 720 | False | 86817 | 73 | -10898992855432 … -10898984034528 | 1327124063571 … 1327132971292 |
| quartic-48 | 720 | True | 86628 | 73 | -10907581380112 … -10907572598171 | 1329126804562 … 1329135673131 |
| quartic-48 | 900 | False | 83697 | 73 | -10925912680059 … -10925904131191 | 1343203830552 … 1343212463117 |
| quartic-48 | 900 | True | 83860 | 73 | -10938817417540 … -10938808860820 | 1332694021297 … 1332702661877 |
| quartic-64 | 12 | False | 235878 | 74 | 2466528439258 … 2466564408180 | -479688433434 … -479652228634 |
| quartic-64 | 12 | True | 235990 | 74 | 3426933541213 … 3426969537960 | -594679581331 … -594643348594 |
| quartic-64 | 24 | False | 224080 | 74 | 2458765091269 … 2458799180080 | -478665474614 … -478631161723 |
| quartic-64 | 24 | True | 223812 | 74 | 3433416634405 … 3433450803402 | -595489093591 … -595454700782 |
| quartic-64 | 120 | False | 227546 | 74 | 2460474493972 … 2460509114404 | -479268184974 … -479233336996 |
| quartic-64 | 120 | True | 227140 | 74 | 3448091562350 … 3448126145023 | -597644895741 … -597610085928 |
| quartic-64 | 720 | False | 211552 | 74 | 2409448085675 … 2409480206338 | -472799483203 … -472767150988 |
| quartic-64 | 720 | True | 211596 | 74 | 3427426570178 … 3427458647078 | -593059770246 … -593027481750 |
| quartic-64 | 900 | False | 205054 | 74 | 2471061032580 … 2471092214529 | -481248585871 … -481217198868 |
| quartic-64 | 900 | True | 205312 | 74 | 3393192657071 … 3393223840673 | -592315255149 … -592283866235 |
| factorial-5040 | 12 | False | 731 | 69 | -4967590121598 … -4967590101109 | 1720005162440 … 1720005183660 |
| factorial-5040 | 12 | True | 735 | 69 | 18161904353970 … 18161904374630 | -930015717675 … -930015696280 |
| factorial-5040 | 24 | False | 689 | 69 | -5229337947910 … -5229337928477 | 1764707372659 … 1764707392781 |
| factorial-5040 | 24 | True | 705 | 69 | 18064842865082 … 18064842884768 | -904246854420 … -904246834029 |
| factorial-5040 | 120 | False | 661 | 69 | -4393921774202 … -4393921756048 | 1638843798886 … 1638843817701 |
| factorial-5040 | 120 | True | 669 | 69 | 18988100148208 … 18988100166751 | -1004783782917 … -1004783763705 |
| factorial-5040 | 720 | False | 659 | 69 | -408739542808 … -408739524903 | 1128557134382 … 1128557152946 |
| factorial-5040 | 720 | True | 633 | 69 | 32498420083833 … 32498420101114 | -3336692919987 … -3336692902073 |
| factorial-5040 | 900 | False | 657 | 69 | -7072375961945 … -7072375942782 | 1879904695626 … 1879904715446 |
| factorial-5040 | 900 | True | 651 | 69 | 21749366159662 … 21749366178523 | -1648708734964 … -1648708715452 |
| factorial-40320 | 12 | False | 25247 | 72 | 1574802778229 … 1574804755816 | 334255575210 … 334257578044 |
| factorial-40320 | 12 | True | 25279 | 72 | 3936510004598 … 3936511979763 | -19287349274 … -19285348830 |
| factorial-40320 | 24 | False | 23965 | 72 | 1537565562593 … 1537567435514 | 339602925879 … 339604822765 |
| factorial-40320 | 24 | True | 24027 | 72 | 3962480160435 … 3962482032547 | -22245020749 … -22243124610 |
| factorial-40320 | 120 | False | 24413 | 72 | 1451568372545 … 1451570270982 | 352893575250 … 352895498100 |
| factorial-40320 | 120 | True | 24339 | 72 | 3934693363058 … 3934695256335 | -16343759025 … -16341841409 |
| factorial-40320 | 720 | False | 22605 | 72 | 1544549454762 … 1544551216053 | 318664061475 … 318665845371 |
| factorial-40320 | 720 | True | 22561 | 72 | 4119457831849 … 4119459592387 | -55536675760 … -55534892661 |
| factorial-40320 | 900 | False | 22009 | 72 | 1865176526840 … 1865178253379 | 271760614057 … 271762362605 |
| factorial-40320 | 900 | True | 22039 | 72 | 4263875556814 … 4263877272382 | -89323774673 … -89322037066 |
| primorial-30030 | 12 | False | 15743 | 71 | -8034617489066 … -8034616762465 | 858779382869 … 858780125213 |
| primorial-30030 | 12 | True | 15715 | 71 | -7330434462874 … -7330433742364 | 796283386025 … 796284122250 |
| primorial-30030 | 24 | False | 14887 | 71 | -8056530286127 … -8056529601402 | 860913231605 … 860913931217 |
| primorial-30030 | 24 | True | 14909 | 71 | -7314968072968 … -7314967387565 | 794605635263 … 794606335575 |
| primorial-30030 | 120 | False | 15153 | 71 | -8040452428841 … -8040451736774 | 858314396110 … 858315103330 |
| primorial-30030 | 120 | True | 15151 | 71 | -7341493089820 … -7341492396526 | 799847070460 … 799847778905 |
| primorial-30030 | 720 | False | 14129 | 71 | -8035370191668 … -8035369545021 | 857747622517 … 857748283293 |
| primorial-30030 | 720 | True | 14123 | 71 | -6579372348261 … -6579371699134 | 674018963718 … 674019626968 |
| primorial-30030 | 900 | False | 13815 | 71 | -7831358735766 … -7831358094190 | 825786912161 … 825787567552 |
| primorial-30030 | 900 | True | 13765 | 71 | -7368235656933 … -7368235023282 | 814010453874 … 814011101290 |

</details>


<details><summary>Raw and admitted waves, prime frontiers and exact cofactor placement</summary>


### m = 24 · tick denominator 2361183241434822606848


| channel | raw ticks | admitted ticks | completed ticks | discrepancy ticks | abs raw native | abs discrepancy native |
|---|---|---|---|---|---|---|
| catalan_L | 9291166543426 … 9291170879652 | 38591408365 … 38596153323 | -95436629770 … -95431860598 | -134028038135 … -134028013921 | 0.00504674365443686 … 0.005046746009773076 | 7.280087227057347e-05 … 7.28008854230501e-05 |
| invL_chi_neg4 | 19669935101438 … 19669938534219 | 28922509827767 … 28922513669280 | 28788481789632 … 28788485655359 | -134028038135 … -134028013921 | 0.01068424720323255 … 0.01068424906783864 | 7.280087227057347e-05 … 7.28008854230501e-05 |
| invL_chi_pos12 | -40676802248418 … -40676799758013 | -18790473273090 … -18790470373953 | -18790473273090 … -18790470373953 | 0 | 0.022094683170521934 … 0.022094684523251494 | 0.0 |
| mobius_zeta | 4931352997004158 … 4931353002287085 | -1700859081548392 … -1700859075856733 | -508197688291 … -508191889611 | 1700350883860101 … 1700350883967122 | 2.6785952365720975 … 2.6785952394416594 | 0.9235907023439114 … 0.9235907024020427 |

| channel | milestone P | raw ticks | admitted ticks |
|---|---|---|---|
| catalan_L | 1 | 0 | -56432597510251 … -56432596561026 |
| catalan_L | 153 | 16608487481521 … 16608488481475 | -39824110028640 … -39824108079591 |
| catalan_L | 10053 | 53682944064473 … 53682947840357 | -11286706136305 … -11286701527102 |
| catalan_L | 15798 | 8223093675814 … 8223097764964 | 538653850558 … 538658552074 |
| catalan_L | 22118 | 3460628637534 … 3460632938135 | 987783186833 … 987787927277 |
| catalan_L | 23608 | 6449815783238 … 6449820119235 | 496383502941 … 496388247871 |
| catalan_L | 23609 | 9291166543426 … 9291170879652 | 38591408365 … 38596153323 |
| catalan_L | 36864 | 7827863673709 … 7827868212880 | -95436629770 … -95431860598 |
| catalan_L | 55296 | 6745512075254 … 6745516727656 | -95436629770 … -95431860598 |
| catalan_L | 110592 | -95436629770 … -95431860598 | -95436629770 … -95431860598 |
| invL_chi_neg4 | 1 | 0 | 56432596561026 … 56432597510251 |
| invL_chi_neg4 | 153 | -56250202233005 … -56250201684209 | 182394328061 … 182395825952 |
| invL_chi_neg4 | 10053 | -49934923983423 … -49934921107417 | 15034725384036 … 15034729093361 |
| invL_chi_neg4 | 15798 | 21738133057070 … 21738136242775 | 29422572269960 … 29422576068031 |
| invL_chi_neg4 | 22118 | 27398856595377 … 27398859992533 | 29871701606235 … 29871705443234 |
| invL_chi_neg4 | 23608 | 23426870050979 … 23426873483531 | 29380301922343 … 29380305763828 |
| invL_chi_neg4 | 23609 | 19669935101438 … 19669938534219 | 28922509827767 … 28922513669280 |
| invL_chi_neg4 | 36864 | 20865181716154 … 20865185351880 | 28788481789632 … 28788485655359 |
| invL_chi_neg4 | 55296 | 21947533201378 … 21947536950335 | 28788481789632 … 28788485655359 |
| invL_chi_neg4 | 110592 | 28788481789632 … 28788485655359 | 28788481789632 … 28788485655359 |
| invL_chi_pos12 | 1 | 0 | 49512607373007 … 49512608322175 |
| invL_chi_pos12 | 153 | -109508905330886 … -109508904974840 | -59996297957858 … -59996296652717 |
| invL_chi_pos12 | 10053 | -80652799608670 … -80652797586956 | -20970799951950 … -20970797096917 |
| invL_chi_pos12 | 15798 | -21138131752735 … -21138129476772 | -17282876237869 … -17282873349540 |
| invL_chi_pos12 | 22118 | -41105296899572 … -41105294440278 | -18790473273090 … -18790470373953 |
| invL_chi_pos12 | 23608 | -43975945103182 … -43975942612978 | -18790473273090 … -18790470373953 |
| invL_chi_pos12 | 23609 | -40676802248418 … -40676799758013 | -18790473273090 … -18790470373953 |
| invL_chi_pos12 | 36864 | -23476789148116 … -23476786478980 | -18790473273090 … -18790470373953 |
| invL_chi_pos12 | 55296 | -27482539773941 … -27482536991574 | -18790473273090 … -18790470373953 |
| invL_chi_pos12 | 110592 | -18790473273090 … -18790470373953 | -18790473273090 … -18790470373953 |
| mobius_zeta | 1 | 0 | -15530962459275244 … -15530962458325891 |
| mobius_zeta | 153 | -1139184592100360 … -1139184591182111 | -16670147051375346 … -16670147049508002 |
| mobius_zeta | 10053 | 7209324667107267 … 7209324671634978 | -6425270310923239 … -6425270305562209 |
| mobius_zeta | 15798 | 6528781726831583 … 6528781731794976 | -3459848142833104 … -3459848137257345 |
| mobius_zeta | 22118 | 5214939695242694 … 5214939700480406 | -1929469356211439 … -1929469350533884 |
| mobius_zeta | 23608 | 4933199466689158 … 4933199471971795 | -1702311754718357 … -1702311749026787 |
| mobius_zeta | 23609 | 4931352997004158 … 4931353002287085 | -1700859081548392 … -1700859075856733 |
| mobius_zeta | 36864 | 3208665358178147 … 3208665363715692 | -487484370016892 … -487484364249346 |
| mobius_zeta | 55296 | 1850355899811224 … 1850355905493134 | -508197688291 … -508191889611 |
| mobius_zeta | 110592 | -508197688291 … -508191889611 | -508197688291 … -508191889611 |

Each entry below gives physical count, positive count, negative count, and signed low/high tick numerators. Both owner-prime rail p and endpoint rail n=cp are shown.

| channel | rail of | cofactor c | R1 | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| catalan_L | p | 2 | 750,0,0,0,0 | 744,0,0,0,0 | 747,0,0,0,0 | 748,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 3 | 317,0,317,-94262290236231,-94262290230209 | 321,0,321,-95558646844713,-95558646838622 | 321,321,0,95404353713726,95404353719811 | 322,322,0,94282555329083,94282555335099 | 0,0,0,0,0 |
| catalan_L | p | 4 | 98,0,0,0,0 | 102,0,0,0,0 | 95,0,0,0,0 | 94,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2989,0,0,0,0 |
| catalan_L | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1281,643,638,-134028038135,-134028013921 |
| catalan_L | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 389,0,0,0,0 |
| invL_chi_neg4 | p | 2 | 750,0,0,0,0 | 744,0,0,0,0 | 747,0,0,0,0 | 748,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 3 | 317,0,317,-94262290236231,-94262290230209 | 321,0,321,-95558646844713,-95558646838622 | 321,321,0,95404353713726,95404353719811 | 322,322,0,94282555329083,94282555335099 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 4 | 98,0,0,0,0 | 102,0,0,0,0 | 95,0,0,0,0 | 94,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2989,0,0,0,0 |
| invL_chi_neg4 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1281,643,638,-134028038135,-134028013921 |
| invL_chi_neg4 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 389,0,0,0,0 |
| invL_chi_pos12 | p | 2 | 750,0,0,0,0 | 744,0,0,0,0 | 747,0,0,0,0 | 748,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 3 | 317,0,0,0,0 | 321,0,0,0,0 | 321,0,0,0,0 | 322,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 4 | 98,0,0,0,0 | 102,0,0,0,0 | 95,0,0,0,0 | 94,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2989,0,0,0,0 |
| invL_chi_pos12 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1281,0,0,0,0 |
| invL_chi_pos12 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 389,0,0,0,0 |
| mobius_zeta | p | 2 | 750,750,0,329993020738413,329993020759096 | 744,744,0,330342901334842,330342901355533 | 747,747,0,332217141387667,332217141408500 | 748,748,0,328289974287539,328289974308139 | 0,0,0,0,0 |
| mobius_zeta | p | 3 | 317,317,0,94262290230209,94262290236231 | 321,321,0,95558646838622,95558646844713 | 321,321,0,95404353713726,95404353719811 | 322,322,0,94282555329083,94282555335099 | 0,0,0,0,0 |
| mobius_zeta | p | 4 | 98,0,0,0,0 | 102,0,0,0,0 | 95,0,0,0,0 | 94,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2989,2989,0,1320843037748461,1320843037831268 |
| mobius_zeta | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1281,1281,0,379507846111640,379507846135854 |
| mobius_zeta | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 389,0,0,0,0 |

### m = 32 · tick denominator 4722366482869645213696


| channel | raw ticks | admitted ticks | completed ticks | discrepancy ticks | abs raw native | abs discrepancy native |
|---|---|---|---|---|---|---|
| catalan_L | -8149245654910 … -8149229792446 | 2667633658674 … 2667650985980 | -34148960975 … -34131501855 | -2701782619649 … -2701782487835 | 0.00524618714809194 … 0.005246197359787633 | 0.0017393124167094428 … 0.001739312501566654 |
| invL_chi_neg4 | -20788795595095 … -20788783039768 | -31605676373521 … -31605662353352 | -34307458993170 … -34307444841187 | -2701782619649 … -2701782487835 | 0.013383086400238511 … 0.013383094482915872 | 0.0017393124167094428 … 0.001739312501566654 |
| invL_chi_pos12 | 119883886911272 … 119883896043696 | 105672021701134 … 105672032298400 | 104026039352146 … 104026049966111 | -1645982348988 … -1645982332289 | 0.07717702442999189 … 0.07717703030912484 | 0.0010596254587943218 … 0.00105962546954455 |
| mobius_zeta | 5253846710775253 … 5253846730078095 | -2318306103188314 … -2318306082420630 | 1150082176356 … 1150103404594 | 2319456185364670 … 2319456185825224 | 3.3822414871235678 … 3.3822414995500574 | 1.4931842076047481 … 1.4931842079012367 |

| channel | milestone P | raw ticks | admitted ticks |
|---|---|---|---|
| catalan_L | 1 | 0 | -39260831659935 … -39260828386500 |
| catalan_L | 204 | 18509815243733 … 18509818947462 | -20751016416033 … -20751009439109 |
| catalan_L | 23831 | 23189131158487 … 23189145777832 | 181801420025 … 181818479979 |
| catalan_L | 37449 | 23050124689468 … 23050140330897 | -435477043904 … -435459753300 |
| catalan_L | 41971 | -8149245654910 … -8149229792446 | 2667633658674 … 2667650985980 |
| catalan_L | 41972 | -8149245654910 … -8149229792446 | 2667633658674 … 2667650985980 |
| catalan_L | 52428 | -3166874341290 … -3166858093820 | 2165743030355 … 2165760418365 |
| catalan_L | 87381 | 11908249127695 … 11908266006631 | -34148960975 … -34131501855 |
| catalan_L | 131072 | -4850811868483 … -4850794699985 | -34148960975 … -34131501855 |
| catalan_L | 262144 | -34148960975 … -34131501855 | -34148960975 … -34131501855 |
| invL_chi_neg4 | 1 | 0 | 39260828386500 … 39260831659935 |
| invL_chi_neg4 | 204 | -62429731666018 … -62429729564468 | -23168903279447 … -23168897904702 |
| invL_chi_neg4 | 23831 | -56476973243222 … -56476961922333 | -33469645945369 … -33469632183871 |
| invL_chi_neg4 | 37449 | -58194387160296 … -58194374826004 | -34708787076099 … -34708773092632 |
| invL_chi_neg4 | 41971 | -20788795595095 … -20788783039768 | -31605676373521 … -31605662353352 |
| invL_chi_neg4 | 41972 | -20788795595095 … -20788783039768 | -31605676373521 … -31605662353352 |
| invL_chi_neg4 | 52428 | -26774948489655 … -26774935549322 | -32107567001840 … -32107552920967 |
| invL_chi_neg4 | 87381 | -46249856501656 … -46249842929857 | -34307458993170 … -34307444841187 |
| invL_chi_neg4 | 131072 | -29490795795040 … -29490781933679 | -34307458993170 … -34307444841187 |
| invL_chi_neg4 | 262144 | -34307458993170 … -34307444841187 | -34307458993170 … -34307444841187 |
| invL_chi_pos12 | 1 | 0 | 61706570010552 … 61706573283873 |
| invL_chi_pos12 | 204 | -34456769677370 … -34456768298347 | 27249800333217 … 27249804985435 |
| invL_chi_pos12 | 23831 | 83291225101901 … 83291233167017 | 102610307310613 … 102610317816338 |
| invL_chi_pos12 | 37449 | 106591822689913 … 106591831627952 | 105070136857834 … 105070147445048 |
| invL_chi_pos12 | 41971 | 119883886911272 … 119883896043696 | 105672021701134 … 105672032298400 |
| invL_chi_pos12 | 41972 | 119883886911272 … 119883896043696 | 105672021701134 … 105672032298400 |
| invL_chi_pos12 | 52428 | 82823051888857 … 82823061362282 | 104026039352146 … 104026049966111 |
| invL_chi_pos12 | 87381 | 102625267629320 … 102625277663101 | 104026039352146 … 104026049966111 |
| invL_chi_pos12 | 131072 | 103814930285718 … 103814940609061 | 104026039352146 … 104026049966111 |
| invL_chi_pos12 | 262144 | 104026039352146 … 104026049966111 | 104026039352146 … 104026049966111 |
| mobius_zeta | 1 | 0 | -17017606546159135 … -17017606542885444 |
| mobius_zeta | 204 | -1144211614543960 … -1144211611059227 | -18161818160702599 … -18161818153944671 |
| mobius_zeta | 23831 | 7446223773239042 … 7446223790909555 | -5225831256014469 … -5225831235903347 |
| mobius_zeta | 37449 | 5766970267312402 … 5766970286329899 | -2768098408421801 … -2768098387755129 |
| mobius_zeta | 41971 | 5253846710775253 … 5253846730078095 | -2318306103188314 … -2318306082420630 |
| mobius_zeta | 41972 | 5253846710775253 … 5253846730078095 | -2318306103188314 … -2318306082420630 |
| mobius_zeta | 52428 | 4349936717969154 … 4349936737754492 | -1529221821916811 … -1529221800990933 |
| mobius_zeta | 87381 | 2577140141005800 … 2577140161576441 | -384504590923852 … -384504569773027 |
| mobius_zeta | 131072 | 1466505853087806 … 1466505874025422 | 1150082176356 … 1150103404594 |
| mobius_zeta | 262144 | 1150082176356 … 1150103404594 | 1150082176356 … 1150103404594 |

Each entry below gives physical count, positive count, negative count, and signed low/high tick numerators. Both owner-prime rail p and endpoint rail n=cp are shown.

| channel | rail of | cofactor c | R1 | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| catalan_L | p | 2 | 1950,0,0,0,0 | 1968,0,0,0,0 | 1969,0,0,0,0 | 1975,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 3 | 1020,0,1020,-145697973664468,-145697973635616 | 1035,0,1035,-146375314926113,-146375314897110 | 1015,1015,0,143098539983299,143098540011641 | 1023,1023,0,145981226944381,145981226973299 | 0,0,0,0,0 |
| catalan_L | p | 4 | 548,0,0,0,0 | 533,0,0,0,0 | 526,0,0,0,0 | 546,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 5 | 247,247,0,20945364789539,20945364793780 | 237,237,0,20357836151382,20357836155509 | 234,0,234,-19976504097573,-19976504093506 | 248,0,248,-21034957800096,-21034957795832 | 0,0,0,0,0 |
| catalan_L | p | 6 | 40,0,0,0,0 | 42,0,0,0,0 | 40,0,0,0,0 | 40,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7862,0,0,0,0 |
| catalan_L | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4093,2038,2055,-2993521662901,-2993521547786 |
| catalan_L | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2153,0,0,0,0 |
| catalan_L | n | 5 | 237,237,0,20357836151382,20357836155509 | 247,247,0,20945364789539,20945364793780 | 248,0,248,-21034957800096,-21034957795832 | 234,0,234,-19976504097573,-19976504093506 | 0,0,0,0,0 |
| catalan_L | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 162,0,0,0,0 |
| invL_chi_neg4 | p | 2 | 1950,0,0,0,0 | 1968,0,0,0,0 | 1969,0,0,0,0 | 1975,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 3 | 1020,0,1020,-145697973664468,-145697973635616 | 1035,0,1035,-146375314926113,-146375314897110 | 1015,1015,0,143098539983299,143098540011641 | 1023,1023,0,145981226944381,145981226973299 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 4 | 548,0,0,0,0 | 533,0,0,0,0 | 526,0,0,0,0 | 546,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 5 | 247,247,0,20945364789539,20945364793780 | 237,237,0,20357836151382,20357836155509 | 234,0,234,-19976504097573,-19976504093506 | 248,0,248,-21034957800096,-21034957795832 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 6 | 40,0,0,0,0 | 42,0,0,0,0 | 40,0,0,0,0 | 40,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7862,0,0,0,0 |
| invL_chi_neg4 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4093,2038,2055,-2993521662901,-2993521547786 |
| invL_chi_neg4 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2153,0,0,0,0 |
| invL_chi_neg4 | n | 5 | 237,237,0,20357836151382,20357836155509 | 247,247,0,20945364789539,20945364793780 | 248,0,248,-21034957800096,-21034957795832 | 234,0,234,-19976504097573,-19976504093506 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 162,0,0,0,0 |
| invL_chi_pos12 | p | 2 | 1950,0,0,0,0 | 1968,0,0,0,0 | 1969,0,0,0,0 | 1975,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 3 | 1020,0,0,0,0 | 1035,0,0,0,0 | 1015,0,0,0,0 | 1023,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 4 | 548,0,0,0,0 | 533,0,0,0,0 | 526,0,0,0,0 | 546,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 5 | 247,0,247,-20945364793780,-20945364789539 | 237,237,0,20357836151382,20357836155509 | 234,234,0,19976504093506,19976504097573 | 248,0,248,-21034957800096,-21034957795832 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 6 | 40,0,0,0,0 | 42,0,0,0,0 | 40,0,0,0,0 | 40,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7862,0,0,0,0 |
| invL_chi_pos12 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4093,0,0,0,0 |
| invL_chi_pos12 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2153,0,0,0,0 |
| invL_chi_pos12 | n | 5 | 237,237,0,20357836151382,20357836155509 | 247,0,247,-20945364793780,-20945364789539 | 248,0,248,-21034957800096,-21034957795832 | 234,234,0,19976504093506,19976504097573 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 162,0,0,0,0 |
| mobius_zeta | p | 2 | 1950,1950,0,416833373713810,416833373795400 | 1968,1968,0,418048877585694,418048877667506 | 1969,1969,0,413467705440621,413467705521533 | 1975,1975,0,419171910488398,419171910570460 | 0,0,0,0,0 |
| mobius_zeta | p | 3 | 1020,1020,0,145697973635616,145697973664468 | 1035,1035,0,146375314897110,146375314926113 | 1015,1015,0,143098539983299,143098540011641 | 1023,1023,0,145981226944381,145981226973299 | 0,0,0,0,0 |
| mobius_zeta | p | 4 | 548,0,0,0,0 | 533,0,0,0,0 | 526,0,0,0,0 | 546,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 5 | 247,247,0,20945364789539,20945364793780 | 237,237,0,20357836151382,20357836155509 | 234,234,0,19976504093506,19976504097573 | 248,248,0,21034957795832,21034957800096 | 0,0,0,0,0 |
| mobius_zeta | p | 6 | 40,0,40,-2846231636860,-2846231636274 | 42,0,42,-2989665172929,-2989665172317 | 40,0,40,-2850488997434,-2850488996849 | 40,0,40,-2847014347295,-2847014346714 | 0,0,0,0,0 |
| mobius_zeta | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7862,7862,0,1667521867228523,1667521867554899 |
| mobius_zeta | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4093,4093,0,581153055460406,581153055575521 |
| mobius_zeta | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 2153,0,0,0,0 |
| mobius_zeta | n | 5 | 237,237,0,20357836151382,20357836155509 | 247,247,0,20945364789539,20945364793780 | 248,248,0,21034957795832,21034957800096 | 234,234,0,19976504093506,19976504097573 | 0,0,0,0,0 |
| mobius_zeta | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 162,0,162,-11533400154518,-11533400152154 |

### m = 40 · tick denominator 9444732965739290427392


| channel | raw ticks | admitted ticks | completed ticks | discrepancy ticks | abs raw native | abs discrepancy native |
|---|---|---|---|---|---|---|
| catalan_L | 11227981758769 … 11228032178046 | -2035431620270 … -2035376649003 | -17968334690 … -17912859354 | 2017463285580 … 2017463789649 | 0.007058768788357509 … 0.007058800485774414 | 0.0012683318496476265 … 0.0012683321665439842 |
| invL_chi_neg4 | 5757668731035 … 5757708641122 | 19021077558084 … 19021122020161 | 21038540843664 … 21038585809810 | 2017463285580 … 2017463789649 | 0.0036197112896617055 … 0.003619736380197343 | 0.0012683318496476265 … 0.0012683321665439842 |
| invL_chi_pos12 | -110341748989289 … -110341719918204 | -50287093780373 … -50287060157298 | -48024304183642 … -48024270458959 | 2262789596731 … 2262789698339 | 0.06936925133530837 … 0.06936926961161767 | 0.0014225627475347833 … 0.0014225628114133498 |
| mobius_zeta | 6474444277923647 … 6474444339216839 | -3210937802288454 … -3210937736443272 | 601200314682 … 601267764493 | 3211539002603136 … 3211539004207765 | 4.070331264590323 … 4.070331303123916 | 2.0190192468439876 … 2.0190192478527806 |

| channel | milestone P | raw ticks | admitted ticks |
|---|---|---|---|
| catalan_L | 1 | 0 | -47767900845088 … -47767890885974 |
| catalan_L | 256 | 17624932273604 … 17624943852797 | -30142968571160 … -30142947033305 |
| catalan_L | 46545 | 5106441888016 … 5106490110903 | -1441855692565 … -1441801166191 |
| catalan_L | 65580 | 9712661925423 … 9712712343726 | -1840493183721 … -1840438212630 |
| catalan_L | 65581 | 11227981758769 … 11228032178046 | -2035431620270 … -2035376649003 |
| catalan_L | 73142 | 14023711499208 … 14023762526111 | -2390536033687 … -2390480955115 |
| catalan_L | 102400 | 22075229530064 … 22075282094337 | -3057109716010 … -3057054406737 |
| catalan_L | 170666 | 13705383299 … 13759478907 | -17968334690 … -17912859354 |
| catalan_L | 256000 | 2457897473781 … 2457952262577 | -17968334690 … -17912859354 |
| catalan_L | 512000 | -17968334690 … -17912859354 | -17968334690 … -17912859354 |
| invL_chi_neg4 | 1 | 0 | 47767890885974 … 47767900845088 |
| invL_chi_neg4 | 256 | -50030340644490 … -50030333980954 | -2262449758388 … -2262433136190 |
| invL_chi_neg4 | 46545 | 13481590062431 … 13481627796664 | 20029881339525 … 20029925377245 |
| invL_chi_neg4 | 65580 | 7662865438277 … 7662905347390 | 19216015994633 … 19216060456534 |
| invL_chi_neg4 | 65581 | 5757668731035 … 5757708641122 | 19021077558084 … 19021122020161 |
| invL_chi_neg4 | 73142 | 2251729663441 … 2251770181154 | 18665973144667 … 18666017714049 |
| invL_chi_neg4 | 102400 | -7132937038730 … -7132894983647 | 17999399462344 … 17999444262427 |
| invL_chi_neg4 | 170666 | 21006868505403 … 21006912091821 | 21038540843664 … 21038585809810 |
| invL_chi_neg4 | 256000 | 18562675721733 … 18562720001339 | 21038540843664 … 21038585809810 |
| invL_chi_neg4 | 512000 | 21038540843664 … 21038585809810 | 21038540843664 … 21038585809810 |
| invL_chi_pos12 | 1 | 0 | 33078327308392 … 33078337267278 |
| invL_chi_pos12 | 256 | -108928093403296 … -108928089003057 | -75849766094847 … -75849751735946 |
| invL_chi_pos12 | 46545 | -3323393490152 … -3323366324405 | -41558754052410 … -41558720583176 |
| invL_chi_pos12 | 65580 | -108499936082561 … -108499907012338 | -50155539144338 … -50155505521327 |
| invL_chi_pos12 | 65581 | -110341748989289 … -110341719918204 | -50287093780373 … -50287060157298 |
| invL_chi_pos12 | 73142 | -97709464051227 … -97709434440974 | -49419908019156 … -49419874357234 |
| invL_chi_pos12 | 102400 | -67912715494693 … -67912684515010 | -48024304183642 … -48024270458959 |
| invL_chi_pos12 | 170666 | -55211131102318 … -55211098757363 | -48024304183642 … -48024270458959 |
| invL_chi_pos12 | 256000 | -49272953829196 … -49272920791053 | -48024304183642 … -48024270458959 |
| invL_chi_pos12 | 512000 | -48024304183642 … -48024270458959 | -48024304183642 … -48024270458959 |
| mobius_zeta | 1 | 0 | -21266402243100221 … -21266402233140595 |
| mobius_zeta | 256 | -1266989737590344 … -1266989726592297 | -22533391980689601 … -22533391959732892 |
| mobius_zeta | 46545 | 8260905214047659 … 8260905272509092 | -5176941393382637 … -5176941328617717 |
| mobius_zeta | 65580 | 6475330503509288 … 6475330564801236 | -3211761834973506 … -3211761769128770 |
| mobius_zeta | 65581 | 6474444277923647 … 6474444339216839 | -3210937802288454 … -3210937736443272 |
| mobius_zeta | 73142 | 5908779736196676 … 5908779798263955 | -2705124554400129 … -2705124488281181 |
| mobius_zeta | 102400 | 4332218944524569 … 4332219008518312 | -1484854326447176 … -1484854259708433 |
| mobius_zeta | 170666 | 2526788840712592 … 2526788906600806 | -374569624557712 … -374569557289770 |
| mobius_zeta | 256000 | 1430279096167601 … 1430279162930872 | 601200314682 … 601267764493 |
| mobius_zeta | 512000 | 601200314682 … 601267764493 | 601200314682 … 601267764493 |

Each entry below gives physical count, positive count, negative count, and signed low/high tick numerators. Both owner-prime rail p and endpoint rail n=cp are shown.

| channel | rail of | cofactor c | R1 | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| catalan_L | p | 2 | 3971,0,0,0,0 | 4006,0,0,0,0 | 4001,0,0,0,0 | 3997,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 3 | 2232,0,2232,-207929382733234,-207929382634036 | 2260,0,2260,-213212262609640,-213212262507967 | 2258,2258,0,212187460892573,212187460993765 | 2255,2255,0,210516053568005,210516053668403 | 0,0,0,0,0 |
| catalan_L | p | 4 | 1331,0,0,0,0 | 1367,0,0,0,0 | 1376,0,0,0,0 | 1363,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 5 | 810,810,0,44985415903729,44985415925513 | 824,824,0,46386538714173,46386538736650 | 815,0,815,-45701574479632,-45701574457522 | 806,0,806,-45133658932877,-45133658911027 | 0,0,0,0,0 |
| catalan_L | p | 6 | 423,0,0,0,0 | 458,0,0,0,0 | 447,0,0,0,0 | 430,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 7 | 166,0,166,-6620522621212,-6620522617950 | 176,0,176,-7045842501738,-7045842498280 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 0,0,0,0,0 |
| catalan_L | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 15975,0,0,0,0 |
| catalan_L | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 9005,4513,4492,1561869117704,1561869520165 |
| catalan_L | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5437,0,0,0,0 |
| catalan_L | n | 5 | 824,824,0,46386538714173,46386538736650 | 810,810,0,44985415903729,44985415925513 | 806,0,806,-45133658932877,-45133658911027 | 815,0,815,-45701574479632,-45701574457522 | 0,0,0,0,0 |
| catalan_L | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1758,0,0,0,0 |
| catalan_L | n | 7 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 166,0,166,-6620522621212,-6620522617950 | 176,0,176,-7045842501738,-7045842498280 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 2 | 3971,0,0,0,0 | 4006,0,0,0,0 | 4001,0,0,0,0 | 3997,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 3 | 2232,0,2232,-207929382733234,-207929382634036 | 2260,0,2260,-213212262609640,-213212262507967 | 2258,2258,0,212187460892573,212187460993765 | 2255,2255,0,210516053568005,210516053668403 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 4 | 1331,0,0,0,0 | 1367,0,0,0,0 | 1376,0,0,0,0 | 1363,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 5 | 810,810,0,44985415903729,44985415925513 | 824,824,0,46386538714173,46386538736650 | 815,0,815,-45701574479632,-45701574457522 | 806,0,806,-45133658932877,-45133658911027 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 6 | 423,0,0,0,0 | 458,0,0,0,0 | 447,0,0,0,0 | 430,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 7 | 166,0,166,-6620522621212,-6620522617950 | 176,0,176,-7045842501738,-7045842498280 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 15975,0,0,0,0 |
| invL_chi_neg4 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 9005,4513,4492,1561869117704,1561869520165 |
| invL_chi_neg4 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5437,0,0,0,0 |
| invL_chi_neg4 | n | 5 | 824,824,0,46386538714173,46386538736650 | 810,810,0,44985415903729,44985415925513 | 806,0,806,-45133658932877,-45133658911027 | 815,0,815,-45701574479632,-45701574457522 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1758,0,0,0,0 |
| invL_chi_neg4 | n | 7 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 166,0,166,-6620522621212,-6620522617950 | 176,0,176,-7045842501738,-7045842498280 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 2 | 3971,0,0,0,0 | 4006,0,0,0,0 | 4001,0,0,0,0 | 3997,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 3 | 2232,0,0,0,0 | 2260,0,0,0,0 | 2258,0,0,0,0 | 2255,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 4 | 1331,0,0,0,0 | 1367,0,0,0,0 | 1376,0,0,0,0 | 1363,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 5 | 810,0,810,-44985415925513,-44985415903729 | 824,824,0,46386538714173,46386538736650 | 815,815,0,45701574457522,45701574479632 | 806,0,806,-45133658932877,-45133658911027 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 6 | 423,0,0,0,0 | 458,0,0,0,0 | 447,0,0,0,0 | 430,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 7 | 166,0,166,-6620522621212,-6620522617950 | 176,176,0,7045842498280,7045842501738 | 169,169,0,6726834747576,6726834750882 | 171,0,171,-6858403341218,-6858403337857 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 15975,0,0,0,0 |
| invL_chi_pos12 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 9005,0,0,0,0 |
| invL_chi_pos12 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5437,0,0,0,0 |
| invL_chi_pos12 | n | 5 | 824,824,0,46386538714173,46386538736650 | 810,0,810,-44985415925513,-44985415903729 | 806,0,806,-45133658932877,-45133658911027 | 815,815,0,45701574457522,45701574479632 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1758,0,0,0,0 |
| invL_chi_pos12 | n | 7 | 169,169,0,6726834747576,6726834750882 | 171,0,171,-6858403341218,-6858403337857 | 166,0,166,-6620522621212,-6620522617950 | 176,176,0,7045842498280,7045842501738 | 0,0,0,0,0 |
| mobius_zeta | p | 2 | 3971,3971,0,553188480046068,553188480307970 | 4006,4006,0,565521049196501,565521049464198 | 4001,4001,0,562999176637516,562999176904003 | 3997,3997,0,558553791080191,558553791344669 | 0,0,0,0,0 |
| mobius_zeta | p | 3 | 2232,2232,0,207929382634036,207929382733234 | 2260,2260,0,213212262507967,213212262609640 | 2258,2258,0,212187460892573,212187460993765 | 2255,2255,0,210516053568005,210516053668403 | 0,0,0,0,0 |
| mobius_zeta | p | 4 | 1331,0,0,0,0 | 1367,0,0,0,0 | 1376,0,0,0,0 | 1363,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 5 | 810,810,0,44985415903729,44985415925513 | 824,824,0,46386538714173,46386538736650 | 815,815,0,45701574457522,45701574479632 | 806,806,0,45133658911027,45133658932877 | 0,0,0,0,0 |
| mobius_zeta | p | 6 | 423,0,423,-19738918045175,-19738918035556 | 458,0,458,-21347037739531,-21347037729124 | 447,0,447,-20774737034569,-20774737024431 | 430,0,430,-20166752328560,-20166752318728 | 0,0,0,0,0 |
| mobius_zeta | p | 7 | 166,166,0,6620522617950,6620522621212 | 176,176,0,7045842498280,7045842501738 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 0,0,0,0,0 |
| mobius_zeta | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 15975,15975,0,2240262496960276,2240262498020840 |
| mobius_zeta | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 9005,9005,0,843845159602581,843845160005042 |
| mobius_zeta | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5437,0,0,0,0 |
| mobius_zeta | n | 5 | 824,824,0,46386538714173,46386538736650 | 810,810,0,44985415903729,44985415925513 | 806,806,0,45133658911027,45133658932877 | 815,815,0,45701574457522,45701574479632 | 0,0,0,0,0 |
| mobius_zeta | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1758,0,1758,-82027445147835,-82027445107839 |
| mobius_zeta | n | 7 | 169,169,0,6726834747576,6726834750882 | 171,171,0,6858403337857,6858403341218 | 166,166,0,6620522617950,6620522621212 | 176,176,0,7045842498280,7045842501738 | 0,0,0,0,0 |

### m = 48 · tick denominator 9444732965739290427392


| channel | raw ticks | admitted ticks | completed ticks | discrepancy ticks | abs raw native | abs discrepancy native |
|---|---|---|---|---|---|---|
| catalan_L | 10145458945257 … 10145532583824 | -1382907630099 … -1382827472848 | -6056238894 … -5975252246 | 1376851391205 … 1376852220602 | 0.011021550483249765 … 0.01102163048073318 | 0.0014957467373314744 … 0.0014957476383494525 |
| invL_chi_neg4 | -3179323534215 … -3179265232458 | 8349036522457 … 8349101342898 | 9724636922225 … 9724702567707 | 1375600399768 … 1375601224809 | 0.003453804549232151 … 0.0034538678855249205 | 0.0014943877189419264 … 0.0014943886152277504 |
| invL_chi_pos12 | -72619735344867 … -72619692833735 | -62813125722328 … -62813076692512 | -62112917688831 … -62112868454227 | 700208033497 … 700208238285 | 0.07889062633477806 … 0.07889067251687686 | 0.0007606731476225726 … 0.0007606733700946454 |
| mobius_zeta | 4346131121557235 … 4346131211030511 | -2332476626911270 … -2332476530919310 | -1317019563490 … -1316921094253 | 2331159607347780 … 2331159609825057 | 4.72143289145729 … 4.721432988656859 | 2.5324623987471484 … 2.532462401438346 |

| channel | milestone P | raw ticks | admitted ticks |
|---|---|---|---|
| catalan_L | 1 | 0 | -25990547832591 … -25990533781116 |
| catalan_L | 307 | 9236274857853 … 9236291890690 | -16754272974410 … -16754241890559 |
| catalan_L | 80430 | 7410734618258 … 7410806880018 | -1022544342544 … -1022464456792 |
| catalan_L | 94435 | 10145458945257 … 10145532583824 | -1382907630099 … -1382827472848 |
| catalan_L | 94436 | 10145458945257 … 10145532583824 | -1382907630099 … -1382827472848 |
| catalan_L | 126390 | -10555500382571 … -10555424638130 | 1057699050434 … 1057779575095 |
| catalan_L | 176947 | 6835650990046 … 6835728566148 | -417429271672 … -417348479624 |
| catalan_L | 294912 | 3766318153843 … 3766397532031 | -6056238894 … -5975252246 |
| catalan_L | 442368 | -451123442669 … -451043259104 | -6056238894 … -5975252246 |
| catalan_L | 884736 | -6056238894 … -5975252246 | -6056238894 … -5975252246 |
| invL_chi_neg4 | 1 | 0 | 25990533781116 … 25990547832591 |
| invL_chi_neg4 | 307 | -26402433946632 … -26402423973056 | -411900165383 … -411876140793 |
| invL_chi_neg4 | 80430 | 335536542845 … 335593487253 | 8768807879655 … 8768872448055 |
| invL_chi_neg4 | 94435 | -3179323534215 … -3179265232458 | 8349036522457 … 8349101342898 |
| invL_chi_neg4 | 94436 | -3179323534215 … -3179265232458 | 8349036522457 … 8349101342898 |
| invL_chi_neg4 | 126390 | 22401596424778 … 22401656828053 | 10788392211553 … 10788457395048 |
| invL_chi_neg4 | 176947 | 2060186843675 … 2060249078611 | 9313263889447 … 9313329340329 |
| invL_chi_neg4 | 294912 | 5952264137948 … 5952328174970 | 9724636922225 … 9724702567707 |
| invL_chi_neg4 | 442368 | 10169704929083 … 10169769771482 | 9724636922225 … 9724702567707 |
| invL_chi_neg4 | 884736 | 9724636922225 … 9724702567707 | 9724636922225 … 9724702567707 |
| invL_chi_pos12 | 1 | 0 | 12719630581429 … 12719644632676 |
| invL_chi_pos12 | 307 | -43870042794135 … -43870036162127 | -31150412212647 … -31150391529625 |
| invL_chi_pos12 | 80430 | -75749833372112 … -75749792057518 | -63078624889993 … -63078575951407 |
| invL_chi_pos12 | 94435 | -72619735344867 … -72619692833735 | -62813125722328 … -62813076692512 |
| invL_chi_pos12 | 94436 | -72619735344867 … -72619692833735 | -62813125722328 … -62813076692512 |
| invL_chi_pos12 | 126390 | -61873495347091 … -61873450965848 | -62090934591988 … -62090885430525 |
| invL_chi_pos12 | 176947 | -62084281539782 … -62084235521124 | -62112917688831 … -62112868454227 |
| invL_chi_pos12 | 294912 | -64403427735957 … -64403380109813 | -62112917688831 … -62112868454227 |
| invL_chi_pos12 | 442368 | -65479941035418 … -65479892603897 | -62112917688831 … -62112868454227 |
| invL_chi_pos12 | 884736 | -62112917688831 … -62112868454227 | -62112917688831 … -62112868454227 |
| mobius_zeta | 1 | 0 | -14459393597162120 … -14459393583110133 |
| mobius_zeta | 307 | -823105369310490 … -823105352924559 | -15282498966471637 … -15282498936034692 |
| mobius_zeta | 80430 | 4926402140784699 … 4926402228503017 | -2894069994265502 … -2894069898923192 |
| mobius_zeta | 94435 | 4346131121557235 … 4346131211030511 | -2332476626911270 … -2332476530919310 |
| mobius_zeta | 94436 | 4346131121557235 … 4346131211030511 | -2332476626911270 … -2332476530919310 |
| mobius_zeta | 126390 | 3376147019719835 … 3376147111859254 | -1507363199491694 … -1507363102572055 |
| mobius_zeta | 176947 | 2441454206181515 … 2441454300604208 | -828591817799159 … -828591720160520 |
| mobius_zeta | 294912 | 1408109847663508 … 1408109944311516 | -209368627002855 … -209368528746387 |
| mobius_zeta | 442368 | 795159502615920 … 795159600282074 | -1317019563490 … -1316921094253 |
| mobius_zeta | 884736 | -1317019563490 … -1316921094253 | -1317019563490 … -1316921094253 |

Each entry below gives physical count, positive count, negative count, and signed low/high tick numerators. Both owner-prime rail p and endpoint rail n=cp are shown.

| channel | rail of | cofactor c | R1 | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| catalan_L | p | 2 | 6990,0,0,0,0 | 6996,0,0,0,0 | 7011,0,0,0,0 | 7022,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 3 | 4115,0,4115,-155290763388830,-155290763234560 | 4135,0,4135,-156402454632541,-156402454477185 | 4117,4117,0,156316944851817,156316945007079 | 4133,4133,0,156439089506965,156439089662330 | 0,0,0,0,0 |
| catalan_L | p | 4 | 2642,0,0,0,0 | 2652,0,0,0,0 | 2658,0,0,0,0 | 2650,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 5 | 1730,1730,0,39064037176640,39064037216104 | 1761,1761,0,39614911455448,39614911495492 | 1738,0,1738,-39411930029774,-39411929989925 | 1746,0,1746,-39507159087289,-39507159047329 | 0,0,0,0,0 |
| catalan_L | p | 6 | 1124,0,0,0,0 | 1136,0,0,0,0 | 1126,0,0,0,0 | 1138,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 7 | 668,0,668,-10802742892345,-10802742881232 | 685,0,685,-11023968450043,-11023968438702 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 0,0,0,0,0 |
| catalan_L | p | 8 | 346,0,0,0,0 | 342,0,0,0,0 | 360,0,0,0,0 | 344,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 9 | 83,83,0,1041202393228,1041202394320 | 83,83,0,1041277545819,1041277546908 | 87,0,87,-1091590450478,-1091590449335 | 79,0,79,-989638497132,-989638496100 | 0,0,0,0,0 |
| catalan_L | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28019,0,0,0,0 |
| catalan_L | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 16500,8250,8250,1062816337411,1062816957664 |
| catalan_L | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 10602,0,0,0,0 |
| catalan_L | n | 5 | 1761,1761,0,39614911455448,39614911495492 | 1730,1730,0,39064037176640,39064037216104 | 1746,0,1746,-39507159087289,-39507159047329 | 1738,0,1738,-39411930029774,-39411929989925 | 0,0,0,0,0 |
| catalan_L | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4524,0,0,0,0 |
| catalan_L | n | 7 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 668,0,668,-10802742892345,-10802742881232 | 685,0,685,-11023968450043,-11023968438702 | 0,0,0,0,0 |
| catalan_L | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1392,0,0,0,0 |
| catalan_L | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 332,166,166,1250991437,1250995793 |
| invL_chi_neg4 | p | 2 | 6990,0,0,0,0 | 6996,0,0,0,0 | 7011,0,0,0,0 | 7022,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 3 | 4115,0,4115,-155290763388830,-155290763234560 | 4135,0,4135,-156402454632541,-156402454477185 | 4117,4117,0,156316944851817,156316945007079 | 4133,4133,0,156439089506965,156439089662330 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 4 | 2642,0,0,0,0 | 2652,0,0,0,0 | 2658,0,0,0,0 | 2650,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 5 | 1730,1730,0,39064037176640,39064037216104 | 1761,1761,0,39614911455448,39614911495492 | 1738,0,1738,-39411930029774,-39411929989925 | 1746,0,1746,-39507159087289,-39507159047329 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 6 | 1124,0,0,0,0 | 1136,0,0,0,0 | 1126,0,0,0,0 | 1138,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 7 | 668,0,668,-10802742892345,-10802742881232 | 685,0,685,-11023968450043,-11023968438702 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 8 | 346,0,0,0,0 | 342,0,0,0,0 | 360,0,0,0,0 | 344,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 9 | 83,0,0,0,0 | 83,0,0,0,0 | 87,0,0,0,0 | 79,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28019,0,0,0,0 |
| invL_chi_neg4 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 16500,8250,8250,1062816337411,1062816957664 |
| invL_chi_neg4 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 10602,0,0,0,0 |
| invL_chi_neg4 | n | 5 | 1761,1761,0,39614911455448,39614911495492 | 1730,1730,0,39064037176640,39064037216104 | 1746,0,1746,-39507159087289,-39507159047329 | 1738,0,1738,-39411930029774,-39411929989925 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4524,0,0,0,0 |
| invL_chi_neg4 | n | 7 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 668,0,668,-10802742892345,-10802742881232 | 685,0,685,-11023968450043,-11023968438702 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1392,0,0,0,0 |
| invL_chi_neg4 | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 332,0,0,0,0 |
| invL_chi_pos12 | p | 2 | 6990,0,0,0,0 | 6996,0,0,0,0 | 7011,0,0,0,0 | 7022,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 3 | 4115,0,0,0,0 | 4135,0,0,0,0 | 4117,0,0,0,0 | 4133,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 4 | 2642,0,0,0,0 | 2652,0,0,0,0 | 2658,0,0,0,0 | 2650,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 5 | 1730,0,1730,-39064037216104,-39064037176640 | 1761,1761,0,39614911455448,39614911495492 | 1738,1738,0,39411929989925,39411930029774 | 1746,0,1746,-39507159087289,-39507159047329 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 6 | 1124,0,0,0,0 | 1136,0,0,0,0 | 1126,0,0,0,0 | 1138,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 7 | 668,0,668,-10802742892345,-10802742881232 | 685,685,0,11023968438702,11023968450043 | 696,696,0,11201486623187,11201486634710 | 697,0,697,-11178149278027,-11178149266533 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 8 | 346,0,0,0,0 | 342,0,0,0,0 | 360,0,0,0,0 | 344,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 9 | 83,0,0,0,0 | 83,0,0,0,0 | 87,0,0,0,0 | 79,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28019,0,0,0,0 |
| invL_chi_pos12 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 16500,0,0,0,0 |
| invL_chi_pos12 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 10602,0,0,0,0 |
| invL_chi_pos12 | n | 5 | 1761,1761,0,39614911455448,39614911495492 | 1730,0,1730,-39064037216104,-39064037176640 | 1746,0,1746,-39507159087289,-39507159047329 | 1738,1738,0,39411929989925,39411930029774 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4524,0,0,0,0 |
| invL_chi_pos12 | n | 7 | 696,696,0,11201486623187,11201486634710 | 697,0,697,-11178149278027,-11178149266533 | 668,0,668,-10802742892345,-10802742881232 | 685,685,0,11023968438702,11023968450043 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1392,0,0,0,0 |
| invL_chi_pos12 | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 332,0,0,0,0 |
| mobius_zeta | p | 2 | 6990,6990,0,395560605316547,395560605706043 | 6996,6996,0,397719723146280,397719723537836 | 7011,7011,0,398201237796931,398201238189026 | 7022,7022,0,398467020188694,398467020581012 | 0,0,0,0,0 |
| mobius_zeta | p | 3 | 4115,4115,0,155290763234560,155290763388830 | 4135,4135,0,156402454477185,156402454632541 | 4117,4117,0,156316944851817,156316945007079 | 4133,4133,0,156439089506965,156439089662330 | 0,0,0,0,0 |
| mobius_zeta | p | 4 | 2642,0,0,0,0 | 2652,0,0,0,0 | 2658,0,0,0,0 | 2650,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 5 | 1730,1730,0,39064037176640,39064037216104 | 1761,1761,0,39614911455448,39614911495492 | 1738,1738,0,39411929989925,39411930029774 | 1746,1746,0,39507159047329,39507159087289 | 0,0,0,0,0 |
| mobius_zeta | p | 6 | 1124,0,1124,-21086920566113,-21086920544595 | 1136,0,1136,-21311216943074,-21311216921310 | 1126,0,1126,-21255557099964,-21255557078289 | 1138,0,1138,-21388921441044,-21388921419230 | 0,0,0,0,0 |
| mobius_zeta | p | 7 | 668,668,0,10802742881232,10802742892345 | 685,685,0,11023968438702,11023968450043 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 0,0,0,0,0 |
| mobius_zeta | p | 8 | 346,0,0,0,0 | 342,0,0,0,0 | 360,0,0,0,0 | 344,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 9 | 83,0,0,0,0 | 83,0,0,0,0 | 87,0,0,0,0 | 79,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28019,28019,0,1589948586448452,1589948588013917 |
| mobius_zeta | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 16500,16500,0,624449252070527,624449252690780 |
| mobius_zeta | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 10602,0,0,0,0 |
| mobius_zeta | n | 5 | 1761,1761,0,39614911455448,39614911495492 | 1730,1730,0,39064037176640,39064037216104 | 1746,1746,0,39507159047329,39507159087289 | 1738,1738,0,39411929989925,39411930029774 | 0,0,0,0,0 |
| mobius_zeta | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 4524,0,4524,-85042616050195,-85042615963424 |
| mobius_zeta | n | 7 | 696,696,0,11201486623187,11201486634710 | 697,697,0,11178149266533,11178149278027 | 668,668,0,10802742881232,10802742892345 | 685,685,0,11023968438702,11023968450043 | 0,0,0,0,0 |
| mobius_zeta | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 1392,0,0,0,0 |
| mobius_zeta | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 332,0,0,0,0 |

### m = 64 · tick denominator 18889465931478580854784


| channel | raw ticks | admitted ticks | completed ticks | discrepancy ticks | abs raw native | abs discrepancy native |
|---|---|---|---|---|---|---|
| catalan_L | 5502496318148 … 5502762207962 | -157883071246 … -157594459832 | -2289978908 … -1997973130 | 155593092338 … 155596486702 | 0.007084626695261407 … 0.007084969036258174 | 0.0002003307066177339 … 0.00020033507696174093 |
| invL_chi_neg4 | -9912941553393 … -9912730876068 | -4252584885599 … -4252351486674 | -4099686830099 … -4099450139368 | 152898055500 … 152901347306 | 0.012762934080648382 … 0.01276320533393316 | 0.00019686076700791802 … 0.00019686500530546788 |
| invL_chi_pos12 | 42121415722366 … 42121569547793 | 49905680268082 … 49905856815109 | 50177804724211 … 50177982241889 | 272124456129 … 272125426780 | 0.05423256809544153 … 0.05423276615022676 | 0.00035036828284037584 … 0.0003503695325822364 |
| mobius_zeta | 4666117065302004 … 4666117388227745 | -2723270899019497 … -2723270553372156 | -1536579012127 … -1536223975699 | 2721734320007370 … 2721734329396457 | 6.007763679009561 … 6.007764094786 | 3.504313407232475 … 3.504313419321202 |

| channel | milestone P | raw ticks | admitted ticks |
|---|---|---|---|
| catalan_L | 1 | 0 | -19498000738116 … -19497952593265 |
| catalan_L | 409 | 10192937123863 … 10192998999584 | -9305063613616 … -9304953593931 |
| catalan_L | 167886 | 5967657711977 … 5967923599802 | -214652760904 … -214364149883 |
| catalan_L | 167887 | 5502496318148 … 5502762207962 | -157883071246 … -157594459832 |
| catalan_L | 190650 | 6827425445282 … 6827694714431 | -329144968367 … -328855705159 |
| catalan_L | 299593 | 6113119620273 … 6113398269236 | -266197587953 … -265906734056 |
| catalan_L | 419430 | -857746881764 … -857463479707 | 302442466169 … 302733988134 |
| catalan_L | 699050 | 1500718225571 … 1501006200204 | -2289978908 … -1997973130 |
| catalan_L | 1048576 | -667835764747 … -667545767929 | -2289978908 … -1997973130 |
| catalan_L | 2097152 | -2289978908 … -1997973130 | -2289978908 … -1997973130 |
| invL_chi_neg4 | 1 | 0 | 19497952593265 … 19498000738116 |
| invL_chi_neg4 | 409 | -23850606268813 … -23850569204547 | -4352653675298 … -4352568467068 |
| invL_chi_neg4 | 167886 | -10499890542819 … -10499679867456 | -4317602793134 … -4317369394575 |
| invL_chi_neg4 | 167887 | -9912941553393 … -9912730876068 | -4252584885599 … -4252351486674 |
| invL_chi_neg4 | 190650 | -11605433724716 … -11605219711793 | -4448883305126 … -4448649298144 |
| invL_chi_neg4 | 299593 | -10742899442436 … -10742676108520 | -4363594439144 … -4363358900294 |
| invL_chi_neg4 | 419430 | -2634756917181 … -2634528830171 | -3794954385022 … -3794718178104 |
| invL_chi_neg4 | 699050 | -5602691003433 … -5602458343847 | -4099686830099 … -4099450139368 |
| invL_chi_neg4 | 1048576 | -3434139035300 … -3433904353529 | -4099686830099 … -4099450139368 |
| invL_chi_neg4 | 2097152 | -4099686830099 … -4099450139368 | -4099686830099 … -4099450139368 |
| invL_chi_pos12 | 1 | 0 | 28704013685198 … 28704061829593 |
| invL_chi_pos12 | 409 | -27198540468651 … -27198515584472 | 1505473216653 … 1505546244796 |
| invL_chi_pos12 | 167886 | 41564864351689 … 41565018175377 | 49871059979296 … 49871236526180 |
| invL_chi_pos12 | 167887 | 42121415722366 … 42121569547793 | 49905680268082 … 49905856815109 |
| invL_chi_pos12 | 190650 | 59086349231768 … 59086506022297 | 50930758308340 … 50930935092928 |
| invL_chi_pos12 | 299593 | 47853298930794 … 47853464061732 | 50196672026790 … 50196849362662 |
| invL_chi_pos12 | 419430 | 47492143085677 … 47492312483447 | 50177804724211 … 50177982241889 |
| invL_chi_pos12 | 699050 | 50370701244058 … 50370874730591 | 50177804724211 … 50177982241889 |
| invL_chi_pos12 | 1048576 | 49529122408132 … 49529297916850 | 50177804724211 … 50177982241889 |
| invL_chi_pos12 | 2097152 | 50177804724211 … 50177982241889 | 50177804724211 … 50177982241889 |
| mobius_zeta | 1 | 0 | -15703516902197144 … -15703516854051269 |
| mobius_zeta | 409 | -821450558174047 … -821450497651059 | -16524967460369280 … -16524967351702328 |
| mobius_zeta | 167886 | 4666388678345325 … 4666389001268544 | -2723521217059663 … -2723520871413248 |
| mobius_zeta | 167887 | 4666117065302004 … 4666117388227745 | -2723270899019497 … -2723270553372156 |
| mobius_zeta | 190650 | 4192090411916828 … 4192090739115929 | -2305368817812288 … -2305368470619128 |
| mobius_zeta | 299593 | 2753604818601035 … 2753605157555395 | -1197830976094651 … -1197830624935357 |
| mobius_zeta | 419430 | 1960850564832157 … 1960850909678132 | -656900654325791 … -656900301359908 |
| mobius_zeta | 699050 | 1120532094635837 … 1120532445112581 | -166128584156625 … -166128229648736 |
| mobius_zeta | 1048576 | 631757554375035 … 631757907402503 | -1536579012127 … -1536223975699 |
| mobius_zeta | 2097152 | -1536579012127 … -1536223975699 | -1536579012127 … -1536223975699 |

Each entry below gives physical count, positive count, negative count, and signed low/high tick numerators. Both owner-prime rail p and endpoint rail n=cp are shown.

| channel | rail of | cofactor c | R1 | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| catalan_L | p | 2 | 16653,0,0,0,0 | 16654,0,0,0,0 | 16689,0,0,0,0 | 16699,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 3 | 10259,0,10259,-186011942483727,-186011941905091 | 10307,0,10307,-186814692531096,-186814691949909 | 10296,10296,0,186792431123936,186792431705019 | 10282,10282,0,186505547550625,186505548130874 | 0,0,0,0,0 |
| catalan_L | p | 4 | 7005,0,0,0,0 | 7008,0,0,0,0 | 7029,0,0,0,0 | 7018,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 5 | 4986,4986,0,53848603417408,53848603586900 | 5000,5000,0,54066232000210,54066232170432 | 5013,0,5013,-54129209768774,-54129209598321 | 5015,0,5015,-54065403805280,-54065403635067 | 0,0,0,0,0 |
| catalan_L | p | 6 | 3637,0,0,0,0 | 3642,0,0,0,0 | 3659,0,0,0,0 | 3671,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 7 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,0,2663,-20489478033499,-20489477968222 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 0,0,0,0,0 |
| catalan_L | p | 8 | 1907,0,0,0,0 | 1920,0,0,0,0 | 1915,0,0,0,0 | 1928,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 9 | 1337,1337,0,7950978977396,7950979003013 | 1333,1333,0,7963387970609,7963387996275 | 1338,0,1338,-7979069074656,-7979069048939 | 1337,0,1337,-7932602836511,-7932602810953 | 0,0,0,0,0 |
| catalan_L | p | 10 | 864,0,0,0,0 | 870,0,0,0,0 | 868,0,0,0,0 | 849,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | p | 11 | 467,0,467,-2269953469665,-2269953462259 | 477,0,477,-2327782322681,-2327782315091 | 483,483,0,2343314103183,2343314110837 | 459,459,0,2237640924718,2237640932016 | 0,0,0,0,0 |
| catalan_L | p | 12 | 136,0,0,0,0 | 151,0,0,0,0 | 136,0,0,0,0 | 144,0,0,0,0 | 0,0,0,0,0 |
| catalan_L | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 66695,0,0,0,0 |
| catalan_L | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 41144,20578,20566,471343659738,471345980893 |
| catalan_L | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28060,0,0,0,0 |
| catalan_L | n | 5 | 5000,5000,0,54066232000210,54066232170432 | 4986,4986,0,53848603417408,53848603586900 | 5015,0,5015,-54065403805280,-54065403635067 | 5013,0,5013,-54129209768774,-54129209598321 | 0,0,0,0,0 |
| catalan_L | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 14609,0,0,0,0 |
| catalan_L | n | 7 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,0,2663,-20489478033499,-20489477968222 | 0,0,0,0,0 |
| catalan_L | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7670,0,0,0,0 |
| catalan_L | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5345,2670,2675,2695036838,2695139396 |
| catalan_L | n | 10 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 3451,0,0,0,0 |
| catalan_L | n | 11 | 459,459,0,2237640924718,2237640932016 | 483,483,0,2343314103183,2343314110837 | 477,0,477,-2327782322681,-2327782315091 | 467,0,467,-2269953469665,-2269953462259 | 0,0,0,0,0 |
| catalan_L | n | 12 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 567,0,0,0,0 |
| invL_chi_neg4 | p | 2 | 16653,0,0,0,0 | 16654,0,0,0,0 | 16689,0,0,0,0 | 16699,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 3 | 10259,0,10259,-186011942483727,-186011941905091 | 10307,0,10307,-186814692531096,-186814691949909 | 10296,10296,0,186792431123936,186792431705019 | 10282,10282,0,186505547550625,186505548130874 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 4 | 7005,0,0,0,0 | 7008,0,0,0,0 | 7029,0,0,0,0 | 7018,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 5 | 4986,4986,0,53848603417408,53848603586900 | 5000,5000,0,54066232000210,54066232170432 | 5013,0,5013,-54129209768774,-54129209598321 | 5015,0,5015,-54065403805280,-54065403635067 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 6 | 3637,0,0,0,0 | 3642,0,0,0,0 | 3659,0,0,0,0 | 3671,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 7 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,0,2663,-20489478033499,-20489477968222 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 8 | 1907,0,0,0,0 | 1920,0,0,0,0 | 1915,0,0,0,0 | 1928,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 9 | 1337,0,0,0,0 | 1333,0,0,0,0 | 1338,0,0,0,0 | 1337,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 10 | 864,0,0,0,0 | 870,0,0,0,0 | 868,0,0,0,0 | 849,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 11 | 467,0,467,-2269953469665,-2269953462259 | 477,0,477,-2327782322681,-2327782315091 | 483,483,0,2343314103183,2343314110837 | 459,459,0,2237640924718,2237640932016 | 0,0,0,0,0 |
| invL_chi_neg4 | p | 12 | 136,0,0,0,0 | 151,0,0,0,0 | 136,0,0,0,0 | 144,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 66695,0,0,0,0 |
| invL_chi_neg4 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 41144,20578,20566,471343659738,471345980893 |
| invL_chi_neg4 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28060,0,0,0,0 |
| invL_chi_neg4 | n | 5 | 5000,5000,0,54066232000210,54066232170432 | 4986,4986,0,53848603417408,53848603586900 | 5015,0,5015,-54065403805280,-54065403635067 | 5013,0,5013,-54129209768774,-54129209598321 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 14609,0,0,0,0 |
| invL_chi_neg4 | n | 7 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,0,2663,-20489478033499,-20489477968222 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7670,0,0,0,0 |
| invL_chi_neg4 | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5345,0,0,0,0 |
| invL_chi_neg4 | n | 10 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 3451,0,0,0,0 |
| invL_chi_neg4 | n | 11 | 459,459,0,2237640924718,2237640932016 | 483,483,0,2343314103183,2343314110837 | 477,0,477,-2327782322681,-2327782315091 | 467,0,467,-2269953469665,-2269953462259 | 0,0,0,0,0 |
| invL_chi_neg4 | n | 12 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 567,0,0,0,0 |
| invL_chi_pos12 | p | 2 | 16653,0,0,0,0 | 16654,0,0,0,0 | 16689,0,0,0,0 | 16699,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 3 | 10259,0,0,0,0 | 10307,0,0,0,0 | 10296,0,0,0,0 | 10282,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 4 | 7005,0,0,0,0 | 7008,0,0,0,0 | 7029,0,0,0,0 | 7018,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 5 | 4986,0,4986,-53848603586900,-53848603417408 | 5000,5000,0,54066232000210,54066232170432 | 5013,5013,0,54129209598321,54129209768774 | 5015,0,5015,-54065403805280,-54065403635067 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 6 | 3637,0,0,0,0 | 3642,0,0,0,0 | 3659,0,0,0,0 | 3671,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 7 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,2663,0,20489477968222,20489478033499 | 2656,2656,0,20450333560041,20450333625157 | 2660,0,2660,-20401438543509,-20401438478536 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 8 | 1907,0,0,0,0 | 1920,0,0,0,0 | 1915,0,0,0,0 | 1928,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 9 | 1337,0,0,0,0 | 1333,0,0,0,0 | 1338,0,0,0,0 | 1337,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 10 | 864,0,0,0,0 | 870,0,0,0,0 | 868,0,0,0,0 | 849,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 11 | 467,467,0,2269953462259,2269953469665 | 477,0,477,-2327782322681,-2327782315091 | 483,0,483,-2343314110837,-2343314103183 | 459,459,0,2237640924718,2237640932016 | 0,0,0,0,0 |
| invL_chi_pos12 | p | 12 | 136,0,0,0,0 | 151,0,0,0,0 | 136,0,0,0,0 | 144,0,0,0,0 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 66695,0,0,0,0 |
| invL_chi_pos12 | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 41144,0,0,0,0 |
| invL_chi_pos12 | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28060,0,0,0,0 |
| invL_chi_pos12 | n | 5 | 5000,5000,0,54066232000210,54066232170432 | 4986,0,4986,-53848603586900,-53848603417408 | 5015,0,5015,-54065403805280,-54065403635067 | 5013,5013,0,54129209598321,54129209768774 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 14609,0,0,0,0 |
| invL_chi_pos12 | n | 7 | 2656,2656,0,20450333560041,20450333625157 | 2660,0,2660,-20401438543509,-20401438478536 | 2657,0,2657,-20384180688435,-20384180623478 | 2663,2663,0,20489477968222,20489478033499 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7670,0,0,0,0 |
| invL_chi_pos12 | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5345,0,0,0,0 |
| invL_chi_pos12 | n | 10 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 3451,0,0,0,0 |
| invL_chi_pos12 | n | 11 | 459,459,0,2237640924718,2237640932016 | 483,0,483,-2343314110837,-2343314103183 | 477,0,477,-2327782322681,-2327782315091 | 467,467,0,2269953462259,2269953469665 | 0,0,0,0,0 |
| invL_chi_pos12 | n | 12 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 567,0,0,0,0 |
| mobius_zeta | p | 2 | 16653,16653,0,453303684221180,453303685622926 | 16654,16654,0,454928731924229,454928733331077 | 16689,16689,0,455187772920620,455187774328342 | 16699,16699,0,454650334793014,454650336199129 | 0,0,0,0,0 |
| mobius_zeta | p | 3 | 10259,10259,0,186011941905091,186011942483727 | 10307,10307,0,186814691949909,186814692531096 | 10296,10296,0,186792431123936,186792431705019 | 10282,10282,0,186505547550625,186505548130874 | 0,0,0,0,0 |
| mobius_zeta | p | 4 | 7005,0,0,0,0 | 7008,0,0,0,0 | 7029,0,0,0,0 | 7018,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 5 | 4986,4986,0,53848603417408,53848603586900 | 5000,5000,0,54066232000210,54066232170432 | 5013,5013,0,54129209598321,54129209768774 | 5015,5015,0,54065403635067,54065403805280 | 0,0,0,0,0 |
| mobius_zeta | p | 6 | 3637,0,3637,-32624439433403,-32624439330075 | 3642,0,3642,-32746983329149,-32746983225436 | 3659,0,3659,-32821072583506,-32821072479531 | 3671,0,3671,-32801104750461,-32801104646571 | 0,0,0,0,0 |
| mobius_zeta | p | 7 | 2657,2657,0,20384180623478,20384180688435 | 2663,2663,0,20489477968222,20489478033499 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 0,0,0,0,0 |
| mobius_zeta | p | 8 | 1907,0,0,0,0 | 1920,0,0,0,0 | 1915,0,0,0,0 | 1928,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 9 | 1337,0,0,0,0 | 1333,0,0,0,0 | 1338,0,0,0,0 | 1337,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | p | 10 | 864,0,864,-4619852833008,-4619852818019 | 870,0,870,-4665382607183,-4665382592049 | 868,0,868,-4651377157262,-4651377142190 | 849,0,849,-4544173773796,-4544173759047 | 0,0,0,0,0 |
| mobius_zeta | p | 11 | 467,467,0,2269953462259,2269953469665 | 477,477,0,2327782315091,2327782322681 | 483,483,0,2343314103183,2343314110837 | 459,459,0,2237640924718,2237640932016 | 0,0,0,0,0 |
| mobius_zeta | p | 12 | 136,0,0,0,0 | 151,0,0,0,0 | 136,0,0,0,0 | 144,0,0,0,0 | 0,0,0,0,0 |
| mobius_zeta | n | 2 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 66695,66695,0,1818070523859043,1818070529481474 |
| mobius_zeta | n | 3 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 41144,41144,0,746124612529561,746124614850716 |
| mobius_zeta | n | 4 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 28060,0,0,0,0 |
| mobius_zeta | n | 5 | 5000,5000,0,54066232000210,54066232170432 | 4986,4986,0,53848603417408,53848603586900 | 5015,5015,0,54065403635067,54065403805280 | 5013,5013,0,54129209598321,54129209768774 | 0,0,0,0,0 |
| mobius_zeta | n | 6 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 14609,0,14609,-130993600096519,-130993599681613 |
| mobius_zeta | n | 7 | 2656,2656,0,20450333560041,20450333625157 | 2660,2660,0,20401438478536,20401438543509 | 2657,2657,0,20384180623478,20384180688435 | 2663,2663,0,20489477968222,20489478033499 | 0,0,0,0,0 |
| mobius_zeta | n | 8 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 7670,0,0,0,0 |
| mobius_zeta | n | 9 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 5345,0,0,0,0 |
| mobius_zeta | n | 10 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 3451,0,3451,-18480786371249,-18480786311305 |
| mobius_zeta | n | 11 | 459,459,0,2237640924718,2237640932016 | 483,483,0,2343314103183,2343314110837 | 477,477,0,2327782315091,2327782322681 | 467,467,0,2269953462259,2269953469665 | 0,0,0,0,0 |
| mobius_zeta | n | 12 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 0,0,0,0,0 | 567,0,0,0,0 |

</details>


<details><summary>S1 wave, rail and first-owner flux; Gaussian residual owner rails</summary>


| m | A₀ | head wave 0 | last wave 0 | head tails | last tails | common negative over waves | wave L1 credit | residual L1 | head/model | last/model | full owner table |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 24 | -432 | 397 | 1117 | 1021 | 549 | 5644 | 9723 | -0.28335605 | -0.58656771 | B.S1.rows.0.waves.0.cells |
| 1 | 120 | 1905 | 3045 | -1220 | -1627 | 1082 | 5974 | 1823 | -0.28335605 | -0.58656771 | B.S1.rows.0.waves.1.cells |
| 1 | 720 | 685 | 1418 | 0 | 0 | 0 | 1370 | 733 | -0.28335605 | -0.58656771 | B.S1.rows.0.waves.2.cells |
| 1 | 900 | 685 | 1418 | 0 | 0 | 0 | 1370 | 733 | -0.28335605 | -0.58656771 | B.S1.rows.0.waves.3.cells |
| 2 | 24 | -13429 | 0 | -202872 | -200803 | 219817 | 779432 | 2785830 | 0.74401568 | 0.69070684 | B.S1.rows.1.waves.0.cells |
| 2 | 120 | 32918 | 52958 | -249219 | -253761 | 118825 | 499734 | 1217904 | 0.74401568 | 0.69070684 | B.S1.rows.1.waves.1.cells |
| 2 | 720 | 100878 | 120478 | -317179 | -321281 | 161617 | 524990 | 339842 | 0.74401568 | 0.69070684 | B.S1.rows.1.waves.2.cells |
| 2 | 900 | 100684 | 96656 | -316985 | -297459 | 242580 | 678472 | 133312 | 0.74401568 | 0.69070684 | B.S1.rows.1.waves.3.cells |
| 3 | 24 | -68029 | 0 | -5548410 | -5626229 | 7341296 | 24727362 | 71647838 | 1.0567754 | 1.0586174 | B.S1.rows.2.waves.0.cells |
| 3 | 120 | -101940 | 0 | -5514499 | -5626229 | 2962311 | 9586876 | 32986008 | 1.0567754 | 1.0586174 | B.S1.rows.2.waves.1.cells |
| 3 | 720 | 1447856 | 1549356 | -7064295 | -7175585 | 3000006 | 8895724 | 12203592 | 1.0567754 | 1.0586174 | B.S1.rows.2.waves.2.cells |
| 3 | 900 | 1613972 | 1582644 | -7230411 | -7208873 | 3460852 | 10086992 | 10839996 | 1.0567754 | 1.0586174 | B.S1.rows.2.waves.3.cells |
| 4 | 24 | -215029 | 0 | -51459776 | -50974049 | 77465481 | 268109148 | 713085114 | 1.1999269 | 1.1836549 | B.S1.rows.3.waves.0.cells |
| 4 | 120 | -322440 | 0 | -51352365 | -50974049 | 34723940 | 101027730 | 330688708 | 1.1999269 | 1.1836549 | B.S1.rows.3.waves.1.cells |
| 4 | 720 | 5671054 | 5993054 | -57345859 | -56967103 | 25378969 | 66419204 | 133434762 | 1.1999269 | 1.1836549 | B.S1.rows.3.waves.2.cells |
| 4 | 900 | 7271812 | 7166984 | -58946617 | -58141033 | 21798131 | 58149844 | 125138214 | 1.1999269 | 1.1836549 | B.S1.rows.3.waves.3.cells |
| 5 | 24 | -524989 | 0 | -276211620 | -274997610 | 463561295 | 1610005548 | 4303635009 | 1.2506287 | 1.2427698 | B.S1.rows.4.waves.0.cells |
| 5 | 120 | -787380 | 0 | -275949229 | -274997610 | 226868248 | 674029648 | 1950445729 | 1.2506287 | 1.2427698 | B.S1.rows.4.waves.1.cells |
| 5 | 720 | 7331367 | 8118307 | -284067976 | -283115917 | 128626490 | 319969642 | 803788521 | 1.2506287 | 1.2427698 | B.S1.rows.4.waves.2.cells |
| 5 | 900 | 15182059 | 14922251 | -291918668 | -289919861 | 120798273 | 301449972 | 743244245 | 1.2506287 | 1.2427698 | B.S1.rows.4.waves.3.cells |
| 6 | 24 | -1088629 | 0 | -1085433246 | -1085600342 | 1974921236 | 6865664058 | 18635449739 | 1.2793444 | 1.2782594 | B.S1.rows.5.waves.0.cells |
| 6 | 120 | -1632840 | 0 | -1084889035 | -1085600342 | 1009258125 | 3056717792 | 8422967227 | 1.2793444 | 1.2782594 | B.S1.rows.5.waves.1.cells |
| 6 | 720 | -1632400 | 0 | -1084889475 | -1085600342 | 568363982 | 1394779906 | 3378593313 | 1.2793444 | 1.2782594 | B.S1.rows.5.waves.2.cells |
| 6 | 900 | 13585712 | 13044084 | -1100107587 | -1098644426 | 524550960 | 1269994616 | 3072504331 | 1.2793444 | 1.2782594 | B.S1.rows.5.waves.3.cells |

| m | A₀ | rail | head | last | residual |
|---|---|---|---|---|---|
| 1 | 24 | R1 | 599 | 2173 | 1574 |
| 1 | 24 | R5 | 290 | 3221 | 2931 |
| 1 | 24 | R7 | 286 | 3093 | 2807 |
| 1 | 24 | R11 | 976 | 3010 | 2034 |
| 1 | 24 | nonunit | -1466 | -10079 | -8613 |
| 1 | 120 | R1 | 599 | 2173 | 1574 |
| 1 | 120 | R5 | 290 | 3221 | 2931 |
| 1 | 120 | R7 | 286 | 3093 | 2807 |
| 1 | 120 | R11 | 976 | 3010 | 2034 |
| 1 | 120 | nonunit | -1466 | -10079 | -8613 |
| 1 | 720 | R1 | 599 | 2173 | 1574 |
| 1 | 720 | R5 | 290 | 3221 | 2931 |
| 1 | 720 | R7 | 286 | 3093 | 2807 |
| 1 | 720 | R11 | 976 | 3010 | 2034 |
| 1 | 720 | nonunit | -1466 | -10079 | -8613 |
| 1 | 900 | R1 | 599 | 2173 | 1574 |
| 1 | 900 | R5 | 290 | 3221 | 2931 |
| 1 | 900 | R7 | 286 | 3093 | 2807 |
| 1 | 900 | R11 | 976 | 3010 | 2034 |
| 1 | 900 | nonunit | -1466 | -10079 | -8613 |
| 2 | 24 | R1 | 67826 | 142564 | 74738 |
| 2 | 24 | R5 | 109235 | 233127 | 123892 |
| 2 | 24 | R7 | 96958 | 225864 | 128906 |
| 2 | 24 | R11 | 106421 | 197823 | 91402 |
| 2 | 24 | nonunit | -596741 | -1000181 | -403440 |
| 2 | 120 | R1 | 67826 | 142564 | 74738 |
| 2 | 120 | R5 | 109235 | 233127 | 123892 |
| 2 | 120 | R7 | 96958 | 225864 | 128906 |
| 2 | 120 | R11 | 106421 | 197823 | 91402 |
| 2 | 120 | nonunit | -596741 | -1000181 | -403440 |
| 2 | 720 | R1 | 67826 | 142564 | 74738 |
| 2 | 720 | R5 | 109235 | 233127 | 123892 |
| 2 | 720 | R7 | 96958 | 225864 | 128906 |
| 2 | 720 | R11 | 106421 | 197823 | 91402 |
| 2 | 720 | nonunit | -596741 | -1000181 | -403440 |
| 2 | 900 | R1 | 67826 | 142564 | 74738 |
| 2 | 900 | R5 | 109235 | 233127 | 123892 |
| 2 | 900 | R7 | 96958 | 225864 | 128906 |
| 2 | 900 | R11 | 106421 | 197823 | 91402 |
| 2 | 900 | nonunit | -596741 | -1000181 | -403440 |
| 3 | 24 | R1 | 6328 | 676672 | 670344 |
| 3 | 24 | R5 | 414315 | 1419164 | 1004849 |
| 3 | 24 | R7 | 387100 | 1268905 | 881805 |
| 3 | 24 | R11 | 437127 | 1085517 | 648390 |
| 3 | 24 | nonunit | -6861309 | -10076487 | -3215178 |
| 3 | 120 | R1 | 6328 | 676672 | 670344 |
| 3 | 120 | R5 | 414315 | 1419164 | 1004849 |
| 3 | 120 | R7 | 387100 | 1268905 | 881805 |
| 3 | 120 | R11 | 437127 | 1085517 | 648390 |
| 3 | 120 | nonunit | -6861309 | -10076487 | -3215178 |
| 3 | 720 | R1 | 6328 | 676672 | 670344 |
| 3 | 720 | R5 | 414315 | 1419164 | 1004849 |
| 3 | 720 | R7 | 387100 | 1268905 | 881805 |
| 3 | 720 | R11 | 437127 | 1085517 | 648390 |
| 3 | 720 | nonunit | -6861309 | -10076487 | -3215178 |
| 3 | 900 | R1 | 6328 | 676672 | 670344 |
| 3 | 900 | R5 | 414315 | 1419164 | 1004849 |
| 3 | 900 | R7 | 387100 | 1268905 | 881805 |
| 3 | 900 | R11 | 437127 | 1085517 | 648390 |
| 3 | 900 | nonunit | -6861309 | -10076487 | -3215178 |
| 4 | 24 | R1 | -10376574 | -6619604 | 3756970 |
| 4 | 24 | R5 | -7841098 | -4517846 | 3323252 |
| 4 | 24 | R7 | -7908999 | -4805504 | 3103495 |
| 4 | 24 | R11 | -7977364 | -4760402 | 3216962 |
| 4 | 24 | nonunit | -17570770 | -30270693 | -12699923 |
| 4 | 120 | R1 | -10376574 | -6619604 | 3756970 |
| 4 | 120 | R5 | -7841098 | -4517846 | 3323252 |
| 4 | 120 | R7 | -7908999 | -4805504 | 3103495 |
| 4 | 120 | R11 | -7977364 | -4760402 | 3216962 |
| 4 | 120 | nonunit | -17570770 | -30270693 | -12699923 |
| 4 | 720 | R1 | -10376574 | -6619604 | 3756970 |
| 4 | 720 | R5 | -7841098 | -4517846 | 3323252 |
| 4 | 720 | R7 | -7908999 | -4805504 | 3103495 |
| 4 | 720 | R11 | -7977364 | -4760402 | 3216962 |
| 4 | 720 | nonunit | -17570770 | -30270693 | -12699923 |
| 4 | 900 | R1 | -10376574 | -6619604 | 3756970 |
| 4 | 900 | R5 | -7841098 | -4517846 | 3323252 |
| 4 | 900 | R7 | -7908999 | -4805504 | 3103495 |
| 4 | 900 | R11 | -7977364 | -4760402 | 3216962 |
| 4 | 900 | nonunit | -17570770 | -30270693 | -12699923 |
| 5 | 24 | R1 | -88637166 | -80621765 | 8015401 |
| 5 | 24 | R5 | -76740226 | -63915959 | 12824267 |
| 5 | 24 | R7 | -77319325 | -65449905 | 11869420 |
| 5 | 24 | R11 | -79802310 | -73737727 | 6064583 |
| 5 | 24 | nonunit | 45762418 | 8727746 | -37034672 |
| 5 | 120 | R1 | -88637166 | -80621765 | 8015401 |
| 5 | 120 | R5 | -76740226 | -63915959 | 12824267 |
| 5 | 120 | R7 | -77319325 | -65449905 | 11869420 |
| 5 | 120 | R11 | -79802310 | -73737727 | 6064583 |
| 5 | 120 | nonunit | 45762418 | 8727746 | -37034672 |
| 5 | 720 | R1 | -88637166 | -80621765 | 8015401 |
| 5 | 720 | R5 | -76740226 | -63915959 | 12824267 |
| 5 | 720 | R7 | -77319325 | -65449905 | 11869420 |
| 5 | 720 | R11 | -79802310 | -73737727 | 6064583 |
| 5 | 720 | nonunit | 45762418 | 8727746 | -37034672 |
| 5 | 900 | R1 | -88637166 | -80621765 | 8015401 |
| 5 | 900 | R5 | -76740226 | -63915959 | 12824267 |
| 5 | 900 | R7 | -77319325 | -65449905 | 11869420 |
| 5 | 900 | R11 | -79802310 | -73737727 | 6064583 |
| 5 | 900 | nonunit | 45762418 | 8727746 | -37034672 |
| 6 | 24 | R1 | -452498544 | -424463226 | 28035318 |
| 6 | 24 | R5 | -413473881 | -399787593 | 13686288 |
| 6 | 24 | R7 | -417845471 | -397661224 | 20184247 |
| 6 | 24 | R11 | -427807046 | -398530553 | 29276493 |
| 6 | 24 | nonunit | 625103067 | 534842254 | -90260813 |
| 6 | 120 | R1 | -452498544 | -424463226 | 28035318 |
| 6 | 120 | R5 | -413473881 | -399787593 | 13686288 |
| 6 | 120 | R7 | -417845471 | -397661224 | 20184247 |
| 6 | 120 | R11 | -427807046 | -398530553 | 29276493 |
| 6 | 120 | nonunit | 625103067 | 534842254 | -90260813 |
| 6 | 720 | R1 | -452498544 | -424463226 | 28035318 |
| 6 | 720 | R5 | -413473881 | -399787593 | 13686288 |
| 6 | 720 | R7 | -417845471 | -397661224 | 20184247 |
| 6 | 720 | R11 | -427807046 | -398530553 | 29276493 |
| 6 | 720 | nonunit | 625103067 | 534842254 | -90260813 |
| 6 | 900 | R1 | -452498544 | -424463226 | 28035318 |
| 6 | 900 | R5 | -413473881 | -399787593 | 13686288 |
| 6 | 900 | R7 | -417845471 | -397661224 | 20184247 |
| 6 | 900 | R11 | -427807046 | -398530553 | 29276493 |
| 6 | 900 | nonunit | 625103067 | 534842254 | -90260813 |

| X | M | owner bank | R1 signed/L1/rows | R5 | R7 | R11 | nonunit |
|---|---|---|---|---|---|---|---|
| 5040 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/572/204 |
| 5040 | 30 | LPF_R1 | -126/258/122 | 44/44/15 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 30 | LPF_R5 | 130/226/58 | -72/424/159 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/572/204 |
| 5040 | 210 | LPF_R1 | -122/242/115 | 36/36/15 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 210 | LPF_R5 | 130/226/59 | -68/416/156 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/572/204 |
| 5040 | 450 | LPF_R1 | -120/268/122 | 46/46/15 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 450 | LPF_R5 | 134/206/57 | -84/412/157 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/572/204 |
| 5040 | 2310 | LPF_R1 | -130/238/111 | 50/50/15 | 0/0/0 | 0/0/0 | 0/0/0 |
| 5040 | 2310 | LPF_R5 | 150/214/56 | -94/386/144 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 14/1122/395 |
| 10000 | 30 | LPF_R1 | -254/526/239 | 136/152/45 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 30 | LPF_R5 | 198/438/113 | -126/786/291 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 14/1122/395 |
| 10000 | 210 | LPF_R1 | -260/508/232 | 136/152/46 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 210 | LPF_R5 | 210/426/113 | -132/756/283 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 14/1122/395 |
| 10000 | 450 | LPF_R1 | -250/514/230 | 148/156/47 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 450 | LPF_R5 | 200/436/113 | -144/768/288 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 14/1122/395 |
| 10000 | 2310 | LPF_R1 | -240/512/223 | 138/154/46 | 0/0/0 | 0/0/0 | 0/0/0 |
| 10000 | 2310 | LPF_R5 | 204/460/114 | -148/792/290 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 32/3092/1025 |
| 27000 | 30 | LPF_R1 | -516/1304/569 | 290/430/123 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 30 | LPF_R5 | 556/1240/305 | -378/2138/757 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 32/3092/1025 |
| 27000 | 210 | LPF_R1 | -494/1318/572 | 286/434/124 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 210 | LPF_R5 | 510/1154/292 | -350/2062/743 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 32/3092/1025 |
| 27000 | 450 | LPF_R1 | -498/1326/576 | 274/442/123 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 450 | LPF_R5 | 544/1160/294 | -368/2068/745 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 32/3092/1025 |
| 27000 | 2310 | LPF_R1 | -482/1282/551 | 290/426/123 | 0/0/0 | 0/0/0 | 0/0/0 |
| 27000 | 2310 | LPF_R5 | 518/1222/296 | -374/2102/750 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 4/4580/1493 |
| 40320 | 30 | LPF_R1 | -758/1982/845 | 458/722/197 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 30 | LPF_R5 | 714/1870/452 | -442/3126/1079 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 4/4580/1493 |
| 40320 | 210 | LPF_R1 | -688/1948/827 | 452/704/197 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 210 | LPF_R5 | 712/1780/444 | -504/3020/1067 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 4/4580/1493 |
| 40320 | 450 | LPF_R1 | -746/1986/842 | 456/716/196 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 450 | LPF_R5 | 732/1808/444 | -470/3074/1078 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 4/4580/1493 |
| 40320 | 2310 | LPF_R1 | -732/1948/828 | 448/680/196 | 0/0/0 | 0/0/0 | 0/0/0 |
| 40320 | 2310 | LPF_R5 | 744/1864/454 | -488/3128/1080 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/11480/3591 |
| 100000 | 30 | LPF_R1 | -1614/4758/1958 | 1086/1894/513 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 30 | LPF_R5 | 1558/4790/1108 | -1102/7594/2574 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/11480/3591 |
| 100000 | 210 | LPF_R1 | -1492/4596/1901 | 1006/1838/507 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 210 | LPF_R5 | 1472/4656/1095 | -1058/7354/2519 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/11480/3591 |
| 100000 | 450 | LPF_R1 | -1574/4878/1978 | 1060/1904/509 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 450 | LPF_R5 | 1526/4654/1093 | -1084/7568/2587 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 12/11480/3591 |
| 100000 | 2310 | LPF_R1 | -1538/4558/1889 | 1020/1836/511 | 0/0/0 | 0/0/0 | 0/0/0 |
| 100000 | 2310 | LPF_R5 | 1470/4546/1093 | -1024/7208/2457 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 30 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 8/59392/17409 |
| 518400 | 30 | LPF_R1 | -6732/24040/9323 | 5184/10784/2763 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 30 | LPF_R5 | 6734/25970/5720 | -5338/39074/12237 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 210 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 8/59392/17409 |
| 518400 | 210 | LPF_R1 | -6556/23236/9088 | 5056/10436/2750 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 210 | LPF_R5 | 6394/24978/5622 | -5046/37626/11915 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 450 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 8/59392/17409 |
| 518400 | 450 | LPF_R1 | -6766/24026/9342 | 5202/10826/2763 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 450 | LPF_R5 | 6736/25172/5628 | -5324/38220/12145 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 2310 | ramified_two | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 8/59392/17409 |
| 518400 | 2310 | LPF_R1 | -6292/22672/8897 | 4932/10292/2751 | 0/0/0 | 0/0/0 | 0/0/0 |
| 518400 | 2310 | LPF_R5 | 6476/24548/5599 | -5268/36776/11716 | 0/0/0 | 0/0/0 | 0/0/0 |

</details>


<details><summary>All original-variable cubic and quartic root brackets</summary>

Each endpoint is the numerator over D=28948022309329048855892746252171976963317496166410141009864396001978282409984. Residual columns are outward upper numerators over 1000000000000000000000000000000000000000000000000000000000000000. The complete coefficient boxes are in C under the same group and zero-based index. Exact classical coefficients are listed in ascending order.

| group | polynomial | classical coefficients or Jensen shift | root index | left numerator | right numerator | monic residual | original residual |
|---|---|---|---|---|---|---|---|
| classical_cubics | cubics-1 | -20,6,0,1 | 0 | 57896044618658097711785492504343953926634992332820282019728792003956564819947 | 57896044618658097711785492504343953926634992332820282019728792003956564819985 | 1 | 1 |
| classical_cubics | cubics-2 | -50,0,-3,1 | 0 | 144740111546645244279463731260859884816587480832050705049321980009891412049903 | 144740111546645244279463731260859884816587480832050705049321980009891412049941 | 1 | 1 |
| classical_cubics | cubics-3 | -30,-4,-3,1 | 0 | 144740111546645244279463731260859884816587480832050705049321980009891412049901 | 144740111546645244279463731260859884816587480832050705049321980009891412049941 | 1 | 1 |
| classical_cubics | cubics-4 | -60,-3,-2,1 | 0 | 144740111546645244279463731260859884816587480832050705049321980009891412049920 | 144740111546645244279463731260859884816587480832050705049321980009891412049920 | 0 | 0 |
| classical_cubics | cubics-5 | -55,-4,-2,1 | 0 | 144740111546645244279463731260859884816587480832050705049321980009891412049902 | 144740111546645244279463731260859884816587480832050705049321980009891412049941 | 1 | 1 |
| classical_cubics | cubics-6 | -8,-2,4,1 | 0 | -115792089237316195423570985008687907853269984665640564039457584007913129639958 | -115792089237316195423570985008687907853269984665640564039457584007913129639919 | 1 | 1 |
| classical_cubics | cubics-6 | -8,-2,4,1 | 1 | -40938685753732063808775600771489814153753716235621618530910926800378377391261 | -40938685753732063808775600771489814153753716235621618530910926800378377391223 | 1 | 1 |
| classical_cubics | cubics-6 | -8,-2,4,1 | 2 | 40938685753732063808775600771489814153753716235621618530910926800378377391223 | 40938685753732063808775600771489814153753716235621618530910926800378377391260 | 1 | 1 |
| classical_cubics | cubics-7 | 2,1,2,1 | 0 | -57896044618658097711785492504343953926634992332820282019728792003956564819986 | -57896044618658097711785492504343953926634992332820282019728792003956564819948 | 1 | 1 |
| classical_cubics | cubics-8 | -1,-4,1,1 | 0 | -71226749869515937126819704363869261882912609092875535018319930950395178862509 | -71226749869515937126819704363869261882912609092875535018319930950395178862473 | 1 | 1 |
| classical_cubics | cubics-8 | -1,-4,1,1 | 1 | -6922145993650636497712602262208813544597447381302500684881240881083177934723 | -6922145993650636497712602262208813544597447381302500684881240881083177934686 | 1 | 1 |
| classical_cubics | cubics-8 | -1,-4,1,1 | 2 | 49200873553837524768639560373906098464192560307767894693336775829500074387196 | 49200873553837524768639560373906098464192560307767894693336775829500074387233 | 1 | 1 |
| classical_cubics | cubics-9 | 2,-5,-2,1 | 0 | -48671196980435453173365376799598217680231526426508921156634977245437479279188 | -48671196980435453173365376799598217680231526426508921156634977245437479279150 | 1 | 1 |
| classical_cubics | cubics-9 | 2,-5,-2,1 | 1 | 10361260472022638986367526482534125471593340633338273252332071592447115242362 | 10361260472022638986367526482534125471593340633338273252332071592447115242399 | 1 | 1 |
| classical_cubics | cubics-9 | 2,-5,-2,1 | 2 | 96205981127070911898783342821408046135273178125990929924031697656946928856739 | 96205981127070911898783342821408046135273178125990929924031697656946928856776 | 1 | 1 |
| classical_cubics | cubics-10 | 1,-5,1,1 | 0 | -82970771246071341061284630657369358172965023461689058933371973178243382596481 | -82970771246071341061284630657369358172965023461689058933371973178243382596443 | 1 | 1 |
| classical_cubics | cubics-10 | 1,-5,1,1 | 1 | 6100965943828979279572875739524797723614177895963256740718864456685913297683 | 6100965943828979279572875739524797723614177895963256740718864456685913297721 | 1 | 1 |
| classical_cubics | cubics-10 | 1,-5,1,1 | 2 | 47921782992913312925819008665672583486033349399315661182788712719579186888758 | 47921782992913312925819008665672583486033349399315661182788712719579186888796 | 1 | 1 |
| classical_cubics | cubics-11 | 1,-6,-1,1 | 0 | -60610311262254848952477985057527842374736624295891327228506154189998666427392 | -60610311262254848952477985057527842374736624295891327228506154189998666427353 | 1 | 1 |
| classical_cubics | cubics-11 | 1,-6,-1,1 | 1 | 4717423465565622029896929077183365801886784328645999960083563042471917978457 | 4717423465565622029896929077183365801886784328645999960083563042471917978495 | 1 | 1 |
| classical_cubics | cubics-11 | 1,-6,-1,1 | 2 | 84840910106018275778473802232516453536167336133655468278286987149505030858863 | 84840910106018275778473802232516453536167336133655468278286987149505030858901 | 1 | 1 |
| classical_cubics | cubics-12 | -2,-3,3,1 | 0 | -106212583302288371251933233140816001132931888061824449232148317599998302390467 | -106212583302288371251933233140816001132931888061824449232148317599998302390429 | 1 | 1 |
| classical_cubics | cubics-12 | -2,-3,3,1 | 1 | -13779941877041336552383506359931485338274326098090724980047949550846596906294 | -13779941877041336552383506359931485338274326098090724980047949550846596906256 | 1 | 1 |
| classical_cubics | cubics-12 | -2,-3,3,1 | 2 | 33148458251342561236638500744231555581253725660684751182603079144910052066749 | 33148458251342561236638500744231555581253725660684751182603079144910052066786 | 1 | 1 |
| classical_quartics | quartics-1 | 40,-20,-21,0,1 | 0 | -99330417279675729352364045632254271725292124816781649863021945035167756172749 | -99330417279675729352364045632254271725292124816781649863021945035167756172712 | 1 | 1 |
| classical_quartics | quartics-1 | 40,-20,-21,0,1 | 1 | -69723375531739952369577765468058617842364017248355738457782075534977090076254 | -69723375531739952369577765468058617842364017248355738457782075534977090076217 | 1 | 1 |
| classical_quartics | quartics-1 | 40,-20,-21,0,1 | 2 | 28948022309329048855892746252171976963317496166410141009864396001978282409984 | 28948022309329048855892746252171976963317496166410141009864396001978282409984 | 0 | 0 |
| classical_quartics | quartics-1 | 40,-20,-21,0,1 | 3 | 140105770502086632866049064848140912604338645898727247310939624568166563838966 | 140105770502086632866049064848140912604338645898727247310939624568166563839003 | 1 | 1 |
| classical_quartics | quartics-2 | 30,61,41,11,1 | 0 | -144740111546645244279463731260859884816587480832050705049321980009891412049920 | -144740111546645244279463731260859884816587480832050705049321980009891412049920 | 0 | 0 |
| classical_quartics | quartics-2 | 30,61,41,11,1 | 1 | -86844066927987146567678238756515930889952488499230423029593188005934847229972 | -86844066927987146567678238756515930889952488499230423029593188005934847229933 | 1 | 1 |
| classical_quartics | quartics-2 | 30,61,41,11,1 | 2 | -57896044618658097711785492504343953926634992332820282019728792003956564819987 | -57896044618658097711785492504343953926634992332820282019728792003956564819951 | 1 | 1 |
| classical_quartics | quartics-2 | 30,61,41,11,1 | 3 | -28948022309329048855892746252171976963317496166410141009864396001978282410001 | -28948022309329048855892746252171976963317496166410141009864396001978282409962 | 1 | 1 |
| classical_quartics | quartics-3 | 2,0,-4,0,1 | 0 | -53488970636538442627700907204170983774579242352982238215812588184583778081717 | -53488970636538442627700907204170983774579242352982238215812588184583778081680 | 1 | 1 |
| classical_quartics | quartics-3 | 2,0,-4,0,1 | 1 | -22155857075030465780744038078594946763596849574669653618181412708990733305803 | -22155857075030465780744038078594946763596849574669653618181412708990733305766 | 1 | 1 |
| classical_quartics | quartics-3 | 2,0,-4,0,1 | 2 | 22155857075030465780744038078594946763596849574669653618181412708990733305764 | 22155857075030465780744038078594946763596849574669653618181412708990733305801 | 1 | 1 |
| classical_quartics | quartics-3 | 2,0,-4,0,1 | 3 | 53488970636538442627700907204170983774579242352982238215812588184583778081683 | 53488970636538442627700907204170983774579242352982238215812588184583778081719 | 1 | 1 |
| classical_quartics | quartics-4 | -1,4,2,-4,1 | 0 | -24540948327209393771808160951999006811261746186572097205948192182605495671737 | -24540948327209393771808160951999006811261746186572097205948192182605495671699 | 1 | 1 |
| classical_quartics | quartics-4 | -1,4,2,-4,1 | 1 | 6792165234298583075148708173577030199720646591740487391682983292987549104179 | 6792165234298583075148708173577030199720646591740487391682983292987549104216 | 1 | 1 |
| classical_quartics | quartics-4 | -1,4,2,-4,1 | 2 | 51103879384359514636636784330766923726914345741079794628045808710969015715750 | 51103879384359514636636784330766923726914345741079794628045808710969015715787 | 1 | 1 |
| classical_quartics | quartics-4 | -1,4,2,-4,1 | 3 | 82436992945867491483593653456342960737896738519392379225676984186562060491665 | 82436992945867491483593653456342960737896738519392379225676984186562060491704 | 1 | 1 |
| classical_quartics | quartics-5 | 5,0,-5,0,1 | 0 | -55062410502289743385567974867583504052313941033344481543779071439305732815391 | -55062410502289743385567974867583504052313941033344481543779071439305732815353 | 1 | 1 |
| classical_quartics | quartics-5 | 5,0,-5,0,1 | 1 | -34030441192914231201472412177780631322586096480347383557131752638035952072213 | -34030441192914231201472412177780631322586096480347383557131752638035952072174 | 1 | 1 |
| classical_quartics | quartics-5 | 5,0,-5,0,1 | 2 | 34030441192914231201472412177780631322586096480347383557131752638035952072172 | 34030441192914231201472412177780631322586096480347383557131752638035952072210 | 1 | 1 |
| classical_quartics | quartics-5 | 5,0,-5,0,1 | 3 | 55062410502289743385567974867583504052313941033344481543779071439305732815353 | 55062410502289743385567974867583504052313941033344481543779071439305732815390 | 1 | 1 |
| classical_quartics | quartics-6 | 1,-5,0,0,1 | 0 | 5798927641638830098580832132989857674211703097504225491347580325549010418788 | 5798927641638830098580832132989857674211703097504225491347580325549010418828 | 1 | 1 |
| classical_quartics | quartics-6 | 1,-5,0,0,1 | 1 | 47396764113981305483445881450281871087649775325903233767792511285612724345654 | 47396764113981305483445881450281871087649775325903233767792511285612724345692 | 1 | 1 |
| classical_quartics | quartics-7 | -1,-6,0,0,1 | 0 | -4820959086807225184157474837618847027369162995577462714476382668482819071259 | -4820959086807225184157474837618847027369162995577462714476382668482819071223 | 1 | 1 |
| classical_quartics | quartics-7 | -1,-6,0,0,1 | 1 | 54120862823007409171126762839152082016285850607538227703764736204191059318787 | 54120862823007409171126762839152082016285850607538227703764736204191059318826 | 1 | 1 |
| classical_quartics | quartics-8 | -1,-1,0,0,1 | 0 | -20972609392076432516975593837276800353123429386436537439593615746042650803878 | -20972609392076432516975593837276800353123429386436537439593615746042650803839 | 1 | 1 |
| classical_quartics | quartics-8 | -1,-1,0,0,1 | 1 | 35338126995148993207035566318006985332818335628687568483849827080052118594894 | 35338126995148993207035566318006985332818335628687568483849827080052118594931 | 1 | 1 |
| classical_quartics | quartics-9 | 1,0,1,0,1 | no real roots | — | — | — | — |
| classical_quartics | quartics-10 | 1,-3,-2,3,1 | 0 | -95608822843774257736542326931388305219861019127208576574295516626286944377133 | -95608822843774257736542326931388305219861019127208576574295516626286944377097 | 1 | 1 |
| classical_quartics | quartics-10 | 1,-3,-2,3,1 | 1 | -28948022309329048855892746252171976963317496166410141009864396001978282410003 | -28948022309329048855892746252171976963317496166410141009864396001978282409963 | 1 | 1 |
| classical_quartics | quartics-10 | 1,-3,-2,3,1 | 2 | 8764755915787111168864088174872374329908530627978153544702328620352097147148 | 8764755915787111168864088174872374329908530627978153544702328620352097147184 | 1 | 1 |
| classical_quartics | quartics-10 | 1,-3,-2,3,1 | 3 | 28948022309329048855892746252171976963317496166410141009864396001978282409984 | 28948022309329048855892746252171976963317496166410141009864396001978282409984 | 0 | 0 |
| jensen_cubics | xi/n=0 | xi/n=0 | 0 | -2036956025511621227358205386311554035456467943843494786084994659405026904723406 | -2036956025511621227358205386311554035456467943843494786084994659405026904723368 | 1 | 1 |
| jensen_cubics | xi/n=0 | xi/n=0 | 1 | -1424109387714299115377213593146500910981791209284580859849442055306133479377952 | -1424109387714299115377213593146500910981791209284580859849442055306133479377914 | 1 | 1 |
| jensen_cubics | xi/n=0 | xi/n=0 | 2 | -832402766118008700920109230923646924025283422381654263451083653047301052134912 | -832402766118008700920109230923646924025283422381654263451083653047301052134874 | 1 | 1 |
| jensen_cubics | xi/n=1 | xi/n=1 | 0 | -2107032481535209123042040989346340351003779786573325375582319570333293385139378 | -2107032481535209123042040989346340351003779786573325375582319570333293385139340 | 1 | 1 |
| jensen_cubics | xi/n=1 | xi/n=1 | 1 | -1498663996049052217204531733387822795183736870921089159311835954330448741766246 | -1498663996049052217204531733387822795183736870921089159311835954330448741766208 | 1 | 1 |
| jensen_cubics | xi/n=1 | xi/n=1 | 2 | -920921326018598542824572156467053958306295667477921606546902384821766787792002 | -920921326018598542824572156467053958306295667477921606546902384821766787791964 | 1 | 1 |
| jensen_cubics | xi/n=2 | xi/n=2 | 0 | -2173843058959041689339577280109821795312386635749253442337607825567325297553479 | -2173843058959041689339577280109821795312386635749253442337607825567325297553441 | 1 | 1 |
| jensen_cubics | xi/n=2 | xi/n=2 | 1 | -1569208412482572481040726473662686438906065360456386341216764984183141895215768 | -1569208412482572481040726473662686438906065360456386341216764984183141895215730 | 1 | 1 |
| jensen_cubics | xi/n=2 | xi/n=2 | 2 | -1001072485466156125178075082155836516826007752975640467683839133358215251467212 | -1001072485466156125178075082155836516826007752975640467683839133358215251467174 | 1 | 1 |
| jensen_cubics | xi/n=3 | xi/n=3 | 0 | -2237853575243234951753202695732901093371946393530254706891708866546528257538392 | -2237853575243234951753202695732901093371946393530254706891708866546528257538354 | 1 | 1 |
| jensen_cubics | xi/n=3 | xi/n=3 | 1 | -1636288511423540123274610508230564160948046297236472867235762144743825354008392 | -1636288511423540123274610508230564160948046297236472867235762144743825354008354 | 1 | 1 |
| jensen_cubics | xi/n=3 | xi/n=3 | 2 | -1074987354981511789974287813739822086341113840299625256228914629831204216891280 | -1074987354981511789974287813739822086341113840299625256228914629831204216891241 | 1 | 1 |
| jensen_cubics | xi/n=4 | xi/n=4 | 0 | -2299430042041617250508728498693857314748998597143701538862387406764701975625437 | -2299430042041617250508728498693857314748998597143701538862387406764701975625398 | 1 | 1 |
| jensen_cubics | xi/n=4 | xi/n=4 | 1 | -1700372183385826584903864764599175954582329408244606794299807991261226306967029 | -1700372183385826584903864764599175954582329408244606794299807991261226306966991 | 1 | 1 |
| jensen_cubics | xi/n=4 | xi/n=4 | 2 | -1144051225620231768509889785739544818244119258348629728078943755650164892311091 | -1144051225620231768509889785739544818244119258348629728078943755650164892311052 | 1 | 1 |
| jensen_cubics | xi/n=5 | xi/n=5 | 0 | -2358866281173375299583574288533491977979181057164282005090151016270832909586406 | -2358866281173375299583574288533491977979181057164282005090151016270832909586367 | 1 | 1 |
| jensen_cubics | xi/n=5 | xi/n=5 | 1 | -1761848272677100553447614925024492140853481707349136729299228670824028431749008 | -1761848272677100553447614925024492140853481707349136729299228670824028431748970 | 1 | 1 |
| jensen_cubics | xi/n=5 | xi/n=5 | 2 | -1209214104057518620466158124874204442694902780657140304868948552389140554001817 | -1209214104057518620466158124874204442694902780657140304868948552389140554001777 | 1 | 1 |
| jensen_cubics | xi/n=6 | xi/n=6 | 0 | -2416402245355327617286292459378090197278506329630177023996959499155880065980611 | -2416402245355327617286292459378090197278506329630177023996959499155880065980571 | 1 | 1 |
| jensen_cubics | xi/n=6 | xi/n=6 | 1 | -1821037453761157100474776586276920615618735953410340810255641024150864566485065 | -1821037453761157100474776586276920615618735953410340810255641024150864566485028 | 1 | 1 |
| jensen_cubics | xi/n=6 | xi/n=6 | 2 | -1271156597449504132078674408397290799829640377667097247160769601591741991890526 | -1271156597449504132078674408397290799829640377667097247160769601591741991890486 | 1 | 1 |
| jensen_cubics | xi/n=7 | xi/n=7 | 0 | -2472236732957634317985782342701123851674850399166245534541086460081961754050134 | -2472236732957634317985782342701123851674850399166245534541086460081961754050094 | 1 | 1 |
| jensen_cubics | xi/n=7 | xi/n=7 | 1 | -1878204734460147468159811412929010447719051117155828228136458364761950989933903 | -1878204734460147468159811412929010447719051117155828228136458364761950989933866 | 1 | 1 |
| jensen_cubics | xi/n=7 | xi/n=7 | 2 | -1330384100500239682336030806382213892068224973809705584604886755171341273121223 | -1330384100500239682336030806382213892068224973809705584604886755171341273121183 | 1 | 1 |
| jensen_cubics | xi/n=8 | xi/n=8 | 0 | -2526536501165690315110461238242498571488572442124573903935070434613964934937409 | -2526536501165690315110461238242498571488572442124573903935070434613964934937369 | 1 | 1 |
| jensen_cubics | xi/n=8 | xi/n=8 | 1 | -1933570507825129985007130789175475955563740219738184028976831696494149224351966 | -1933570507825129985007130789175475955563740219738184028976831696494149224351928 | 1 | 1 |
| jensen_cubics | xi/n=8 | xi/n=8 | 2 | -1387283178792103900938465985108440456457759785830764104277423025928254544347719 | -1387283178792103900938465985108440456457759785830764104277423025928254544347679 | 1 | 1 |
| jensen_cubics | xi/n=9 | xi/n=9 | 0 | -2579442960305548905166501413411393347856485059402500537308540714342735529000016 | -2579442960305548905166501413411393347856485059402500537308540714342735528999976 | 1 | 1 |
| jensen_cubics | xi/n=9 | xi/n=9 | 1 | -1987319539741891721973694501911048268779027375593614613428947222872725257380491 | -1987319539741891721973694501911048268779027375593614613428947222872725257380453 | 1 | 1 |
| jensen_cubics | xi/n=9 | xi/n=9 | 2 | -1442156899835373017050120214590726711458968290717677429094245980340618238033731 | -1442156899835373017050120214590726711458968290717677429094245980340618238033691 | 1 | 1 |
| jensen_cubics | xi/n=10 | xi/n=10 | 0 | -2631077190095004509857109454959203972602756708775654122924484386715877799427686 | -2631077190095004509857109454959203972602756708775654122924484386715877799427646 | 1 | 1 |
| jensen_cubics | xi/n=10 | xi/n=10 | 1 | -2039608052721048970011413326404842928573234920347270490482165664746018529051043 | -2039608052721048970011413326404842928573234920347270490482165664746018529051005 | 1 | 1 |
| jensen_cubics | xi/n=10 | xi/n=10 | 2 | -1495247863121630956734875130329501875354520860152448594152328745226387256202586 | -1495247863121630956734875130329501875354520860152448594152328745226387256202546 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=0 | zeta_Qi/n=0 | 0 | -499624799283016541121918486283825938479075192610952577935526298579777086845360 | -499624799283016541121918486283825938479075192610952577935526298579777086845322 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=0 | zeta_Qi/n=0 | 1 | -344682385846286039795466741992912314910313041388736171614023568431179314680071 | -344682385846286039795466741992912314910313041388736171614023568431179314680032 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=0 | zeta_Qi/n=0 | 2 | -179316554916676828048208139808272952725620525715638215457370734643815133732968 | -179316554916676828048208139808272952725620525715638215457370734643815133732930 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=1 | zeta_Qi/n=1 | 0 | -517754065100681709493282383799806425149325764514335473039649882835724594559971 | -517754065100681709493282383799806425149325764514335473039649882835724594559933 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=1 | zeta_Qi/n=1 | 1 | -364176384565022861172623204619578156396070580352188214068585331259656386381615 | -364176384565022861172623204619578156396070580352188214068585331259656386381577 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=1 | zeta_Qi/n=1 | 2 | -207810544927954160539682445700970972262345969824810593684532613700770275537637 | -207810544927954160539682445700970972262345969824810593684532613700770275537599 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=2 | zeta_Qi/n=2 | 0 | -534997179050612962457666762612611288082112153970053455047210091044377006425100 | -534997179050612962457666762612611288082112153970053455047210091044377006425062 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=2 | zeta_Qi/n=2 | 1 | -382539535980427020186802762132988303946451954658660426526840722332106346211198 | -382539535980427020186802762132988303946451954658660426526840722332106346211160 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=2 | zeta_Qi/n=2 | 2 | -232071570047250225498178066067176113121115669595066470995924459760013369294068 | -232071570047250225498178066067176113121115669595066470995924459760013369294030 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=3 | zeta_Qi/n=3 | 0 | -551474216051709806977062222906868384491997367678106288353008770551794250635125 | -551474216051709806977062222906868384491997367678106288353008770551794250635086 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=3 | zeta_Qi/n=3 | 1 | -399939961629584814640560380203628514795207162786876035586708357547253994969450 | -399939961629584814640560380203628514795207162786876035586708357547253994969412 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=3 | zeta_Qi/n=3 | 2 | -253476011817056619634062313520024325350811406723895788522014362574224207549801 | -253476011817056619634062313520024325350811406723895788522014362574224207549762 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=4 | zeta_Qi/n=4 | 0 | -567284365621292900781630765995832614615935759499688470838994407203452649466747 | -567284365621292900781630765995832614615935759499688470838994407203452649466708 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=4 | zeta_Qi/n=4 | 1 | -416512015779996116913353019514027387789794365954036263445732712913863820506069 | -416512015779996116913353019514027387789794365954036263445732712913863820506031 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=4 | zeta_Qi/n=4 | 2 | -272845479348447093989372773048176163564143367482634037015533152822939603862171 | -272845479348447093989372773048176163564143367482634037015533152822939603862131 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=5 | zeta_Qi/n=5 | 0 | -582509324624719338846140244462513919706069366866604699096468253929992483045820 | -582509324624719338846140244462513919706069366866604699096468253929992483045780 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=5 | zeta_Qi/n=5 | 1 | -432365020428705994841224882353643576466010527520902376738250778588880185956583 | -432365020428705994841224882353643576466010527520902376738250778588880185956545 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=5 | zeta_Qi/n=5 | 2 | -290698596109450568330844685023980594269663910804280281120043612912794261680624 | -290698596109450568330844685023980594269663910804280281120043612912794261680585 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=6 | zeta_Qi/n=6 | 0 | -597216629378445578313654687698046093489971003880580445300215590278649733563225 | -597216629378445578313654687698046093489971003880580445300215590278649733563185 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=6 | zeta_Qi/n=6 | 1 | -447588850427281529461245708516474895138902614297721434501077523134247464515877 | -447588850427281529461245708516474895138902614297721434501077523134247464515839 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=6 | zeta_Qi/n=6 | 2 | -307378542751733005787493992354526704018378719203606762087894848592653580110304 | -307378542751733005787493992354526704018378719203606762087894848592653580110264 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=7 | zeta_Qi/n=7 | 0 | -611462485593250073746544604304194072038918596043737999019984056880942578143685 | -611462485593250073746544604304194072038918596043737999019984056880942578143645 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=7 | zeta_Qi/n=7 | 1 | -462257963160430828501296603704713918720824936889594190258303384073209209402273 | -462257963160430828501296603704713918720824936889594190258303384073209209402235 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=7 | zeta_Qi/n=7 | 2 | -323121858366475408314508615167799314922280206152219629138424453050313750466174 | -323121858366475408314508615167799314922280206152219629138424453050313750466134 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=8 | zeta_Qi/n=8 | 0 | -625294044099680979027642436306403485656081559743410176077900828526287217574975 | -625294044099680979027642436306403485656081559743410176077900828526287217574939 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=8 | zeta_Qi/n=8 | 1 | -476434477891008111046686524049357348162987932443434902380037912456725593070433 | -476434477891008111046686524049357348162987932443434902380037912456725593070395 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=8 | zeta_Qi/n=8 | 2 | -338097500645012116962588972219961178860858380107767386331310285984573996923409 | -338097500645012116962588972219961178860858380107767386331310285984573996923369 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=9 | zeta_Qi/n=9 | 0 | -638751191409935860419909103452455034184520615278425780492896588560513324364008 | -638751191409935860419909103452455034184520615278425780492896588560513324363972 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=9 | zeta_Qi/n=9 | 1 | -490170582321258330648048284926340663151584101368716590980991893703785055885423 | -490170582321258330648048284926340663151584101368716590980991893703785055885386 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=9 | zeta_Qi/n=9 | 2 | -352429999995919146299241106617625704165757540893500157538605673833857356466089 | -352429999995919146299241106617625704165757540893500157538605673833857356466049 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=10 | zeta_Qi/n=10 | 0 | -651867948628974601458325175173753007520177830247936583755879315416142405961334 | -651867948628974601458325175173753007520177830247936583755879315416142405961298 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=10 | zeta_Qi/n=10 | 1 | -503510428674059348432355565258117918205968421567709353016521899124501971872335 | -503510428674059348432355565258117918205968421567709353016521899124501971872297 | 1 | 1 |
| jensen_cubics | zeta_Qi/n=10 | zeta_Qi/n=10 | 2 | -366213710321724967310408031361019243152025014084326364142141859246259404971033 | -366213710321724967310408031361019243152025014084326364142141859246259404970996 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=0 | zeta_Qw/n=0 | 0 | -569577340591778531742669543847487368220387697510508087865489378668065151411211 | -569577340591778531742669543847487368220387697510508087865489378668065151411172 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=0 | zeta_Qw/n=0 | 1 | -404639777012157846199378175330387141853623489401252272738932759917446771719767 | -404639777012157846199378175330387141853623489401252272738932759917446771719729 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=0 | zeta_Qw/n=0 | 2 | -247304229258855389505946539738434481146789424088500715552616540274004327301467 | -247304229258855389505946539738434481146789424088500715552616540274004327301428 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=1 | zeta_Qw/n=1 | 0 | -587541361205344085552156359703537196185170350000103482245290967999957583503784 | -587541361205344085552156359703537196185170350000103482245290967999957583503744 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=1 | zeta_Qw/n=1 | 1 | -423982616306262503083973775530453860912398621292507487147511806064882529838423 | -423982616306262503083973775530453860912398621292507487147511806064882529838384 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=1 | zeta_Qw/n=1 | 2 | -269311934656829804434649683722154689187727201435442097746176517013396903462184 | -269311934656829804434649683722154689187727201435442097746176517013396903462145 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=2 | zeta_Qw/n=2 | 0 | -604724938583829145794899785455590006108818934884538027891810095891705546676501 | -604724938583829145794899785455590006108818934884538027891810095891705546676461 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=2 | zeta_Qw/n=2 | 1 | -442257779881169043805977025089668257090842245501918373198477961476243605842431 | -442257779881169043805977025089668257090842245501918373198477961476243605842392 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=2 | zeta_Qw/n=2 | 2 | -289595502024505100053722532498226306591644215804429820496814527162418541310893 | -289595502024505100053722532498226306591644215804429820496814527162418541310853 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=3 | zeta_Qw/n=3 | 0 | -621230717971562398447376353864228123479023244936145828716784248975339517805002 | -621230717971562398447376353864228123479023244936145828716784248975339517804963 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=3 | zeta_Qw/n=3 | 1 | -459642498954093319446382373241436471547257929281151556024548771355262365296608 | -459642498954093319446382373241436471547257929281151556024548771355262365296570 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=3 | zeta_Qw/n=3 | 2 | -308513483811360686986149315747433312208680529344334336856353171494357985240986 | -308513483811360686986149315747433312208680529344334336856353171494357985240946 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=4 | zeta_Qw/n=4 | 0 | -637141715133626978153230537038621238949160806566253837103936893808631358291448 | -637141715133626978153230537038621238949160806566253837103936893808631358291408 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=4 | zeta_Qw/n=4 | 1 | -476268915101281415726337065409067040659322433198001827019941365807360128937603 | -476268915101281415726337065409067040659322433198001827019941365807360128937565 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=4 | zeta_Qw/n=4 | 2 | -326322942017122443997934505807789122905399297954465416987043637133672919295800 | -326322942017122443997934505807789122905399297954465416987043637133672919295760 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=5 | zeta_Qw/n=5 | 0 | -652525840778147515793930875619931542133753507395594192845440714815214339406968 | -652525840778147515793930875619931542133753507395594192845440714815214339406928 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=5 | zeta_Qw/n=5 | 1 | -492239267100521483429031512285405399638382635573769850340962234507553742378042 | -492239267100521483429031512285405399638382635573769850340962234507553742378004 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=5 | zeta_Qw/n=5 | 2 | -343213356414900537583813747642771739420733897458484484992721182759077022014702 | -343213356414900537583813747642771739420733897458484484992721182759077022014666 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=6 | zeta_Qw/n=6 | 0 | -667439307061138682038243552890990311234554196328268545840263473540645243830876 | -667439307061138682038243552890990311234554196328268545840263473540645243830839 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=6 | zeta_Qw/n=6 | 1 | -507634820295730756745911794744673460124012443053740115557495019163545119851336 | -507634820295730756745911794744673460124012443053740115557495019163545119851298 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=6 | zeta_Qw/n=6 | 2 | -359327958214983145247168543303465581655711497854014822832135035349113226992170 | -359327958214983145247168543303465581655711497854014822832135035349113226992134 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=7 | zeta_Qw/n=7 | 0 | -681929170838093346086743752558221301951418423275815097579808042816434572626989 | -681929170838093346086743752558221301951418423275815097579808042816434572626953 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=7 | zeta_Qw/n=7 | 1 | -522521511116414048625433648428571664099179529138105335827147560578559421315409 | -522521511116414048625433648428571664099179529138105335827147560578559421315371 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=7 | zeta_Qw/n=7 | 2 | -374777493821002614718556323619990269620556763526444209022162518886431321872475 | -374777493821002614718556323619990269620556763526444209022162518886431321872438 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=8 | zeta_Qw/n=8 | 0 | -696035239526967144245341114153480360116577173475691399349964350739350462202989 | -696035239526967144245341114153480360116577173475691399349964350739350462202952 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=8 | zeta_Qw/n=8 | 1 | -536953722625246782298780834541860162295853069665330985323652077886007701031896 | -536953722625246782298780834541860162295853069665330985323652077886007701031858 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=8 | zeta_Qw/n=8 | 2 | -389649331052928051877401686369123086566663001888707792763064661291001549209240 | -389649331052928051877401686369123086566663001888707792763064661291001549209203 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=9 | zeta_Qw/n=9 | 0 | -709791512170504896316102972046530683506301624475888527212171447008956452460875 | -709791512170504896316102972046530683506301624475888527212171447008956452460838 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=9 | zeta_Qw/n=9 | 1 | -550976921362403408264986870973557429310215556507869496007486517689541566355555 | -550976921362403408264986870973557429310215556507869496007486517689541566355517 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=9 | zeta_Qw/n=9 | 2 | -404013632459560427139698078368826878969027711723151812114044669366762645919201 | -404013632459560427139698078368826878969027711723151812114044669366762645919165 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=10 | zeta_Qw/n=10 | 0 | -723227281147506715812543585588201357046600299200590601643729386719528736734882 | -723227281147506715812543585588201357046600299200590601643729386719528736734846 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=10 | zeta_Qw/n=10 | 1 | -564629560850579934330051646031447877914057840414776183971438574313403066232835 | -564629560850579934330051646031447877914057840414776183971438574313403066232797 | 1 | 1 |
| jensen_cubics | zeta_Qw/n=10 | zeta_Qw/n=10 | 2 | -417927638057066931411107403355754651791345661816208681011060245927172412133721 | -417927638057066931411107403355754651791345661816208681011060245927172412133684 | 1 | 1 |
| jensen_quartics | xi/n=0 | xi/n=0 | 0 | -2321440569268829015693163887741914586206221296551968150988215649400379863460070 | -2321440569268829015693163887741914586206221296551968150988215649400379863460033 | 1 | 1 |
| jensen_quartics | xi/n=0 | xi/n=0 | 1 | -1747577544539817088706618739139075959420702523077178378405876191849753336442488 | -1747577544539817088706618739139075959420702523077178378405876191849753336442451 | 1 | 1 |
| jensen_quartics | xi/n=0 | xi/n=0 | 2 | -1245284042135987948983028000458976181451424939688411864131995288535785493823058 | -1245284042135987948983028000458976181451424939688411864131995288535785493823021 | 1 | 1 |
| jensen_quartics | xi/n=0 | xi/n=0 | 3 | -721188248859179124045382544928322745580067673978889795061990082861426525871214 | -721188248859179124045382544928322745580067673978889795061990082861426525871175 | 1 | 1 |
| jensen_quartics | xi/n=1 | xi/n=1 | 0 | -2386920161998387721833631286859419980963723421767297939466354341366877422317781 | -2386920161998387721833631286859419980963723421767297939466354341366877422317744 | 1 | 1 |
| jensen_quartics | xi/n=1 | xi/n=1 | 1 | -1816103510710646310270436656063418228051521099345308016315074930960024726174341 | -1816103510710646310270436656063418228051521099345308016315074930960024726174304 | 1 | 1 |
| jensen_quartics | xi/n=1 | xi/n=1 | 2 | -1316921144496682422680568044461445561656108418646629307506285309453087177845636 | -1316921144496682422680568044461445561656108418646629307506285309453087177845599 | 1 | 1 |
| jensen_quartics | xi/n=1 | xi/n=1 | 3 | -805553792004643939293202460520175897387926725815805071696568009031587265977526 | -805553792004643939293202460520175897387926725815805071696568009031587265977486 | 1 | 1 |
| jensen_quartics | xi/n=2 | xi/n=2 | 0 | -2449865123044762588597082670768988779156332251053687221148386382898979108434538 | -2449865123044762588597082670768988779156332251053687221148386382898979108434501 | 1 | 1 |
| jensen_quartics | xi/n=2 | xi/n=2 | 1 | -1881518302840304272672488930402658984596819032144863391848844791676333362246971 | -1881518302840304272672488930402658984596819032144863391848844791676333362246933 | 1 | 1 |
| jensen_quartics | xi/n=2 | xi/n=2 | 2 | -1385064248902766964200237878475913418298370137615437354842574998251938966683129 | -1385064248902766964200237878475913418298370137615437354842574998251938966683092 | 1 | 1 |
| jensen_quartics | xi/n=2 | xi/n=2 | 3 | -882391580743215327866325210623488605496620620607815805968708015334825667219438 | -882391580743215327866325210623488605496620620607815805968708015334825667219398 | 1 | 1 |
| jensen_quartics | xi/n=3 | xi/n=3 | 0 | -2510582533244181299520379972557874778659062815226516714793114622368180070128969 | -2510582533244181299520379972557874778659062815226516714793114622368180070128932 | 1 | 1 |
| jensen_quartics | xi/n=3 | xi/n=3 | 1 | -1944255883837112020335226268816356470954137170989598816447286437188096763598781 | -1944255883837112020335226268816356470954137170989598816447286437188096763598744 | 1 | 1 |
| jensen_quartics | xi/n=3 | xi/n=3 | 2 | -1450095520618605984702451549413466066556740495818885747664107996732382127714185 | -1450095520618605984702451549413466066556740495818885747664107996732382127714148 | 1 | 1 |
| jensen_quartics | xi/n=3 | xi/n=3 | 3 | -953537330363668167338586274589073467263989202947582802750343148612798605096135 | -953537330363668167338586274589073467263989202947582802750343148612798605096095 | 1 | 1 |
| jensen_quartics | xi/n=4 | xi/n=4 | 0 | -2569323673243515870367949132253747531968161706590084462650319095196640588358899 | -2569323673243515870367949132253747531968161706590084462650319095196640588358862 | 1 | 1 |
| jensen_quartics | xi/n=4 | xi/n=4 | 1 | -2004655997118712906942333283531286977842484869285639893090615156615439687093167 | -2004655997118712906942333283531286977842484869285639893090615156615439687093130 | 1 | 1 |
| jensen_quartics | xi/n=4 | xi/n=4 | 2 | -1512381230492708566776803120310371611001741285704991317694205596498907801970309 | -1512381230492708566776803120310371611001741285704991317694205596498907801970272 | 1 | 1 |
| jensen_quartics | xi/n=4 | xi/n=4 | 3 | -1020210643022388620576044248480845294557699531980029712242631137667681116360600 | -1020210643022388620576044248480845294557699531980029712242631137667681116360564 | 1 | 1 |
| jensen_quartics | xi/n=5 | xi/n=5 | 0 | -2626296817663464019099032729921583263920907077673143773445740212156734717457482 | -2626296817663464019099032729921583263920907077673143773445740212156734717457445 | 1 | 1 |
| jensen_quartics | xi/n=5 | xi/n=5 | 1 | -2062992301807937205342860192627612690807651072867860432408855019998211033248485 | -2062992301807937205342860192627612690807651072867860432408855019998211033248448 | 1 | 1 |
| jensen_quartics | xi/n=5 | xi/n=5 | 2 | -1572244994454369755508987510321994327473157075123072923956563569191807875051706 | -1572244994454369755508987510321994327473157075123072923956563569191807875051670 | 1 | 1 |
| jensen_quartics | xi/n=5 | xi/n=5 | 3 | -1083260948162214153168777505865211868100794988612742978740001365184561873383920 | -1083260948162214153168777505865211868100794988612742978740001365184561873383883 | 1 | 1 |
| jensen_quartics | xi/n=6 | xi/n=6 | 0 | -2681676623856370760453917215472753434978919884483812155907095368054339838162820 | -2681676623856370760453917215472753434978919884483812155907095368054339838162783 | 1 | 1 |
| jensen_quartics | xi/n=6 | xi/n=6 | 1 | -2119489634663234171220701865366542925667062850657391086033603289051476944233204 | -2119489634663234171220701865366542925667062850657391086033603289051476944233167 | 1 | 1 |
| jensen_quartics | xi/n=6 | xi/n=6 | 2 | -1629964094870351527218629870142284592824144232227374177966251186384450560826214 | -1629964094870351527218629870142284592824144232227374177966251186384450560826177 | 1 | 1 |
| jensen_quartics | xi/n=6 | xi/n=6 | 3 | -1143303737167405499082250465034883301812708352807128376469625596530071346251449 | -1143303737167405499082250465034883301812708352807128376469625596530071346251412 | 1 | 1 |
| jensen_quartics | xi/n=7 | xi/n=7 | 0 | -2735611111782012629209734909118106615761738259408687113484071064202751652598173 | -2735611111782012629209734909118106615761738259408687113484071064202751652598135 | 1 | 1 |
| jensen_quartics | xi/n=7 | xi/n=7 | 1 | -2174335501421633659828231833265025985810200245980837567307992313287894972230713 | -2174335501421633659828231833265025985810200245980837567307992313287894972230676 | 1 | 1 |
| jensen_quartics | xi/n=7 | xi/n=7 | 2 | -1685773649516027411253133067964061482070024593628019689117555014436571621807120 | -1685773649516027411253133067964061482070024593628019689117555014436571621807084 | 1 | 1 |
| jensen_quartics | xi/n=7 | xi/n=7 | 3 | -1200799987657558567783644206354692561038133497907151679676148484121273358213456 | -1200799987657558567783644206354692561038133497907151679676148484121273358213419 | 1 | 1 |
| jensen_quartics | xi/n=8 | xi/n=8 | 0 | -2788226925885274073790190314598107431346354119824919773044823951074355418977835 | -2788226925885274073790190314598107431346354119824919773044823951074355418977797 | 1 | 1 |
| jensen_quartics | xi/n=8 | xi/n=8 | 1 | -2227688172025784704425099213918396283077325123814145363931280081892368580149594 | -2227688172025784704425099213918396283077325123814145363931280081892368580149557 | 1 | 1 |
| jensen_quartics | xi/n=8 | xi/n=8 | 2 | -1739872781577847749004442379910652742212870862782684167180377978146889038600707 | -1739872781577847749004442379910652742212870862782684167180377978146889038600670 | 1 | 1 |
| jensen_quartics | xi/n=8 | xi/n=8 | 3 | -1256104653688178331700689598123734647489424194529974135619163212294492328157514 | -1256104653688178331700689598123734647489424194529974135619163212294492328157477 | 1 | 1 |
| jensen_quartics | xi/n=9 | xi/n=9 | 0 | -2839633356597948035385557492678438880217167502977511258627494284587292995955805 | -2839633356597948035385557492678438880217167502977511258627494284587292995955767 | 1 | 1 |
| jensen_quartics | xi/n=9 | xi/n=9 | 1 | -2279682608814353416165300753612536088470243899753198104215059519169778307219380 | -2279682608814353416165300753612536088470243899753198104215059519169778307219343 | 1 | 1 |
| jensen_quartics | xi/n=9 | xi/n=9 | 2 | -1792430667021509578367550309052060133582885088332455784469148316103407918807706 | -1792430667021509578367550309052060133582885088332455784469148316103407918807669 | 1 | 1 |
| jensen_quartics | xi/n=9 | xi/n=9 | 3 | -1309497508816434885552788660248363266437053494637332462766936275723898890925529 | -1309497508816434885552788660248363266437053494637332462766936275723898890925491 | 1 | 1 |
| jensen_quartics | xi/n=10 | xi/n=10 | 0 | -2889925454113345947387007796178344241398161275012745832809142355523657360765756 | -2889925454113345947387007796178344241398161275012745832809142355523657360765717 | 1 | 1 |
| jensen_quartics | xi/n=10 | xi/n=10 | 1 | -2330434927927960599704534824086720371172613366508990235461464782119850300904870 | -2330434927927960599704534824086720371172613366508990235461464782119850300904833 | 1 | 1 |
| jensen_quartics | xi/n=10 | xi/n=10 | 2 | -1843591794758566239518768202706092516046013575819344821169592397766413238330302 | -1843591794758566239518768202706092516046013575819344821169592397766413238330265 | 1 | 1 |
| jensen_quartics | xi/n=10 | xi/n=10 | 3 | -1361203486146423231111305944158458610391315355765113932328912984953730683040128 | -1361203486146423231111305944158458610391315355765113932328912984953730683040091 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=0 | zeta_Qi/n=0 | 0 | -571895190168082613507066407273177618887517667876857870024601310993084064273340 | -571895190168082613507066407273177618887517667876857870024601310993084064273304 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=0 | zeta_Qi/n=0 | 1 | -427845607950876485366078131911185432362726562811283442976312362541844783356436 | -427845607950876485366078131911185432362726562811283442976312362541844783356399 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=0 | zeta_Qi/n=0 | 2 | -300882001755233813829116022395126723504723301777968250112507660783821474406148 | -300882001755233813829116022395126723504723301777968250112507660783821474406110 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=0 | zeta_Qi/n=0 | 3 | -152365192917352062238523483914317630322022220455669477943602436076118019936368 | -152365192917352062238523483914317630322022220455669477943602436076118019936329 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=1 | zeta_Qi/n=1 | 0 | -588735449458119080243939190289367863271565181832175744516582245301764726775887 | -588735449458119080243939190289367863271565181832175744516582245301764726775850 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=1 | zeta_Qi/n=1 | 1 | -445382097685563311434663067290623443897989252457508853714374298169320792049426 | -445382097685563311434663067290623443897989252457508853714374298169320792049389 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=1 | zeta_Qi/n=1 | 2 | -319419657553390515582626400937847586533748615780536012110903525894951692494333 | -319419657553390515582626400937847586533748615780536012110903525894951692494296 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=1 | zeta_Qi/n=1 | 3 | -179273842073980703595634795899195379829603320894819859751440294815958417920848 | -179273842073980703595634795899195379829603320894819859751440294815958417920808 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=2 | zeta_Qi/n=2 | 0 | -604883431091649651964027529591755553935746970801329637259191387527028089238485 | -604883431091649651964027529591755553935746970801329637259191387527028089238448 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=2 | zeta_Qi/n=2 | 1 | -462151079128853964146484766877343321933714915715562041591078139973552423899156 | -462151079128853964146484766877343321933714915715562041591078139973552423899119 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=2 | zeta_Qi/n=2 | 2 | -337004715207401014510357024466439824606474597451370886887357380094405349433622 | -337004715207401014510357024466439824606474597451370886887357380094405349433585 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=2 | zeta_Qi/n=2 | 3 | -202481027236563691048043901238489599041418098950241584211348413302710741634580 | -202481027236563691048043901238489599041418098950241584211348413302710741634540 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=3 | zeta_Qi/n=3 | 0 | -620424718186013685872680458095462763472836805732775608987857894720960320732332 | -620424718186013685872680458095462763472836805732775608987857894720960320732295 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=3 | zeta_Qi/n=3 | 1 | -478231663625873742129210312801453005226702420067812491214261142787328484133504 | -478231663625873742129210312801453005226702420067812491214261142787328484133466 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=3 | zeta_Qi/n=3 | 2 | -353760614481091525125878677047465283707344601628979338637630093656795670558975 | -353760614481091525125878677047465283707344601628979338637630093656795670558938 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=3 | zeta_Qi/n=3 | 3 | -223105484706669195784705963466333835552947496485577589560597899421923623021832 | -223105484706669195784705963466333835552947496485577589560597899421923623021796 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=4 | zeta_Qi/n=4 | 0 | -635429872611911081233908098697360266449523403715990506384735441137483653597793 | -635429872611911081233908098697360266449523403715990506384735441137483653597755 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=4 | zeta_Qi/n=4 | 1 | -493697859310667989549686374604713777969891455691867891269257309600433375654372 | -493697859310667989549686374604713777969891455691867891269257309600433375654334 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=4 | zeta_Qi/n=4 | 2 | -369787241837516834854684120396565376158814937516762832550812415976931891416445 | -369787241837516834854684120396565376158814937516762832550812415976931891416408 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=4 | zeta_Qi/n=4 | 3 | -241848947790405297052667822088211366677428609997761912401545027194040320242091 | -241848947790405297052667822088211366677428609997761912401545027194040320242054 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=5 | zeta_Qi/n=5 | 0 | -649957500606998200788892190178916453452110854110019467964509293619104150181592 | -649957500606998200788892190178916453452110854110019467964509293619104150181555 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=5 | zeta_Qi/n=5 | 1 | -508615521041368887022985144483887469731954724098257518614669125992250700072651 | -508615521041368887022985144483887469731954724098257518614669125992250700072614 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=5 | zeta_Qi/n=5 | 2 | -385168499044568257714782291410690228994236499754097367542078795299965457341916 | -385168499044568257714782291410690228994236499754097367542078795299965457341880 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=5 | zeta_Qi/n=5 | 3 | -259170509383678139223199558685236104684701038546837168397660067762747396656375 | -259170509383678139223199558685236104684701038546837168397660067762747396656338 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=6 | zeta_Qi/n=6 | 0 | -664056691580501297182009424195923257372698608093749849733271498555118743785035 | -664056691580501297182009424195923257372698608093749849733271498555118743784998 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=6 | zeta_Qi/n=6 | 1 | -523041968895034785289883976403207309366766742958473443052921291318045464707993 | -523041968895034785289883976403207309366766742958473443052921291318045464707956 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=6 | zeta_Qi/n=6 | 2 | -399975913760096113190767726112486997103362869313559226250579406594399710369929 | -399975913760096113190767726112486997103362869313559226250579406594399710369892 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=6 | zeta_Qi/n=6 | 3 | -275381835257909551753805304190658843733203431748286572185510328871723465153209 | -275381835257909551753805304190658843733203431748286572185510328871723465153172 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=7 | zeta_Qi/n=7 | 0 | -677768923051896696520558384600858528685649403378412287427034417774492998045797 | -677768923051896696520558384600858528685649403378412287427034417774492998045759 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=7 | zeta_Qi/n=7 | 1 | -537026652458978803060163606082376235957633377041368885868237825680070499655805 | -537026652458978803060163606082376235957633377041368885868237825680070499655768 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=7 | zeta_Qi/n=7 | 2 | -414270796053047504469379568798005140363413028953716354210875346500220676178682 | -414270796053047504469379568798005140363413028953716354210875346500220676178645 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=7 | zeta_Qi/n=7 | 3 | -290701658617011938665789017286389445233208020352652425546184446001998236211467 | -290701658617011938665789017286389445233208020352652425546184446001998236211430 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=8 | zeta_Qi/n=8 | 0 | -691129540790738142473362375672713233340466374857614390539676416664379607232738 | -691129540790738142473362375672713233340466374857614390539676416664379607232700 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=8 | zeta_Qi/n=8 | 1 | -550612142028408219616529923525038376409689045278460519528239884229793130925273 | -550612142028408219616529923525038376409689045278460519528239884229793130925236 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=8 | zeta_Qi/n=8 | 2 | -428105826248076335752434714092180957888518825911022592577349945265486212704757 | -428105826248076335752434714092180957888518825911022592577349945265486212704721 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=8 | zeta_Qi/n=8 | 3 | -305288189235595085313937646705295967697142097340425869371392628637882031424591 | -305288189235595085313937646705295967697142097340425869371392628637882031424553 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=9 | zeta_Qi/n=9 | 0 | -704168910630457135365983419537203428146888652784666548127540239347178219882878 | -704168910630457135365983419537203428146888652784666548127540239347178219882840 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=9 | zeta_Qi/n=9 | 1 | -563835142331202983515455125583832186728428133428880526333700275034036917372751 | -563835142331202983515455125583832186728428133428880526333700275034036917372714 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=9 | zeta_Qi/n=9 | 2 | -441526363049245130085964840809504037115138932273547797277361858659753154243822 | -441526363049245130085964840809504037115138932273547797277361858659753154243785 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=9 | zeta_Qi/n=9 | 3 | -319259034155439973967381643126647239847105969379534862814121725341570085573488 | -319259034155439973967381643126647239847105969379534862814121725341570085573450 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=10 | zeta_Qi/n=10 | 0 | -716913319369106122367586445226616401900982527244989773375346568818593802776371 | -716913319369106122367586445226616401900982527244989773375346568818593802776333 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=10 | zeta_Qi/n=10 | 1 | -576727411951242580837275709424060307583495258387042928142536803604646605737328 | -576727411951242580837275709424060307583495258387042928142536803604646605737291 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=10 | zeta_Qi/n=10 | 2 | -454571560922527440181798846687313859960018952863536374757370775288535869315339 | -454571560922527440181798846687313859960018952863536374757370775288535869315303 | 1 | 1 |
| jensen_quartics | zeta_Qi/n=10 | zeta_Qi/n=10 | 3 | -332703807965851487936488026447090002493777102298100188138359444276716797357604 | -332703807965851487936488026447090002493777102298100188138359444276716797357567 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=0 | zeta_Qw/n=0 | 0 | -645044081641370949741924034028245358118452619477021379643894985647725078871048 | -645044081641370949741924034028245358118452619477021379643894985647725078871011 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=0 | zeta_Qw/n=0 | 1 | -491312734651474620269995381040541693203490978474699294505116649328791876196239 | -491312734651474620269995381040541693203490978474699294505116649328791876196202 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=0 | zeta_Qw/n=0 | 2 | -355327134390680246225354674020385263163867023646803614980891415252054765777117 | -355327134390680246225354674020385263163867023646803614980891415252054765777080 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=0 | zeta_Qw/n=0 | 3 | -216097265541056041190432336185688680561250942038879800388736004542410968228119 | -216097265541056041190432336185688680561250942038879800388736004542410968228082 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=1 | zeta_Qw/n=1 | 0 | -661882735377875436681743095486354221853721476711642188903699177459833626243807 | -661882735377875436681743095486354221853721476711642188903699177459833626243769 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=1 | zeta_Qw/n=1 | 1 | -508922830952407298129273453523192703162866859609072696732203555938031763954683 | -508922830952407298129273453523192703162866859609072696732203555938031763954645 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=1 | zeta_Qw/n=1 | 2 | -374126605316696351810027312462496172634337502439685033781587484485568419141779 | -374126605316696351810027312462496172634337502439685033781587484485568419141742 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=1 | zeta_Qw/n=1 | 3 | -237172122339025299585088595919269662070814689494115042698646561490389782432832 | -237172122339025299585088595919269662070814689494115042698646561490389782432795 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=2 | zeta_Qw/n=2 | 0 | -678105229156340146166274018210880983699167048491329038007038072900076427713960 | -678105229156340146166274018210880983699167048491329038007038072900076427713923 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=2 | zeta_Qw/n=2 | 1 | -525796873081782781223531223886116862534614738479162216300785285080811246837692 | -525796873081782781223531223886116862534614738479162216300785285080811246837655 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=2 | zeta_Qw/n=2 | 2 | -391920570315862231895451093007081763411293661953419729857536574877445261275880 | -391920570315862231895451093007081763411293661953419729857536574877445261275843 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=2 | zeta_Qw/n=2 | 3 | -256692928428703380554621055366717600001540155824931311298221656241613555295928 | -256692928428703380554621055366717600001540155824931311298221656241613555295891 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=3 | zeta_Qw/n=3 | 0 | -693782549097738564614692328182037372785253153819513668575675534976320237397727 | -693782549097738564614692328182037372785253153819513668575675534976320237397689 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=3 | zeta_Qw/n=3 | 1 | -542023218597177679624991818670678196605204743253932797301002281072819330299363 | -542023218597177679624991818670678196605204743253932797301002281072819330299325 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=3 | zeta_Qw/n=3 | 2 | -408874077726932756674369333173638650805055194786918287212269326796987216843983 | -408874077726932756674369333173638650805055194786918287212269326796987216843946 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=3 | zeta_Qw/n=3 | 3 | -274964917580858782922615997647615649822996958431263355058948719486759090825390 | -274964917580858782922615997647615649822996958431263355058948719486759090825353 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=4 | zeta_Qw/n=4 | 0 | -708973299193828320406835021814449070157452507280082467532866677597606682670637 | -708973299193828320406835021814449070157452507280082467532866677597606682670599 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=4 | zeta_Qw/n=4 | 1 | -557676260306427302239024680248197543044640781187156630861148933381161387878771 | -557676260306427302239024680248197543044640781187156630861148933381161387878734 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=4 | zeta_Qw/n=4 | 2 | -425109401103684833534218001099539185688003206219655279354528010661677583569463 | -425109401103684833534218001099539185688003206219655279354528010661677583569426 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=4 | zeta_Qw/n=4 | 3 | -292212325120818926228957144235292442700396892550236993156955221135347817614077 | -292212325120818926228957144235292442700396892550236993156955221135347817614040 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=5 | zeta_Qw/n=5 | 0 | -723726460301672193561649154063294411615203970186588449117572405089189379190587 | -723726460301672193561649154063294411615203970186588449117572405089189379190548 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=5 | zeta_Qw/n=5 | 1 | -572818431030955020361704418991618851852451066284907615846940797252876976174329 | -572818431030955020361704418991618851852451066284907615846940797252876976174292 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=5 | zeta_Qw/n=5 | 2 | -440721069813970543442400589328175142746823028136500941948199842541437604729961 | -440721069813970543442400589328175142746823028136500941948199842541437604729924 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=5 | zeta_Qw/n=5 | 3 | -308603486282539021342677692202417397804559451706700972060478325854234160804301 | -308603486282539021342677692202417397804559451706700972060478325854234160804263 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=6 | zeta_Qw/n=6 | 0 | -738083422517352230439751155594411494128010183125740440537898679608528550636161 | -738083422517352230439751155594411494128010183125740440537898679608528550636122 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=6 | zeta_Qw/n=6 | 1 | -587502304722165326340629300475322314615101502310511489250433666121212019565733 | -587502304722165326340629300475322314615101502310511489250433666121212019565695 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=6 | zeta_Qw/n=6 | 2 | -455784408739144643218390591630709043653526955551748123082672645471546625215351 | -455784408739144643218390591630709043653526955551748123082672645471546625215314 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=6 | zeta_Qw/n=6 | 3 | -324267431722017812575540585108601461831567646932486137034485838507279892335920 | -324267431722017812575540585108601461831567646932486137034485838507279892335882 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=7 | zeta_Qw/n=7 | 0 | -752079507381264697166686125133621709412660274070535741403165210747960148453864 | -752079507381264697166686125133621709412660274070535741403165210747960148453825 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=7 | zeta_Qw/n=7 | 1 | -601772428678196988224034526911713567159483796051777988616420154875010054529619 | -601772428678196988224034526911713567159483796051777988616420154875010054529582 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=7 | zeta_Qw/n=7 | 2 | -470360783745620837870794019917105167330264758333204424526254801447253335360705 | -470360783745620837870794019917105167330264758333204424526254801447253335360668 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=7 | zeta_Qw/n=7 | 3 | -339305004468440114633850174790177701403048831584122082036401286151589411581324 | -339305004468440114633850174790177701403048831584122082036401286151589411581286 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=8 | zeta_Qw/n=8 | 0 | -765745125494262436942050577304113306205574778981030582757977015896098874710037 | -765745125494262436942050577304113306205574778981030582757977015896098874709998 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=8 | zeta_Qw/n=8 | 1 | -615666822824710093518681536986965308348162557951138360565469687089244157354170 | -615666822824710093518681536986965308348162557951138360565469687089244157354133 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=8 | zeta_Qw/n=8 | 2 | -484501042184410173769483321523276312999395795799057095681834056695366237924084 | -484501042184410173769483321523276312999395795799057095681834056695366237924047 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=8 | zeta_Qw/n=8 | 3 | -353796430819908938064168459370865061494260057544653741439656085739638282992554 | -353796430819908938064168459370865061494260057544653741439656085739638282992516 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=9 | zeta_Qw/n=9 | 0 | -779106669221226553137016762526847655901141575254319782781379973435942645474680 | -779106669221226553137016762526847655901141575254319782781379973435942645474641 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=9 | zeta_Qw/n=9 | 1 | -629218177601656633637065037302786316172207065411894157545515932211804113358400 | -629218177601656633637065037302786316172207065411894157545515932211804113358363 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=9 | zeta_Qw/n=9 | 2 | -498247889959507853614934190741166950843146869207160391064832101396818064939703 | -498247889959507853614934190741166950843146869207160391064832101396818064939666 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=9 | zeta_Qw/n=9 | 3 | -367806569957813735015920856063070926086176225368726290776576268902240796362468 | -367806569957813735015920856063070926086176225368726290776576268902240796362430 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=10 | zeta_Qw/n=10 | 0 | -792187209933210257761862505462654070609061650733513056872894391025925909870884 | -792187209933210257761862505462654070609061650733513056872894391025925909870845 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=10 | zeta_Qw/n=10 | 1 | -642454804278839626809934021455359775735818112589807574884780474723244958762927 | -642454804278839626809934021455359775735818112589807574884780474723244958762890 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=10 | zeta_Qw/n=10 | 2 | -511637600723111273409119589100445297151374394121899902600612608593897259610933 | -511637600723111273409119589100445297151374394121899902600612608593897259610896 | 1 | 1 |
| jensen_quartics | zeta_Qw/n=10 | zeta_Qw/n=10 | 3 | -381388621374414468872831334568288469105129127174258500619937907306059166837227 | -381388621374414468872831334568288469105129127174258500619937907306059166837189 | 1 | 1 |

| trinomial | majorant ratio | terms used | series tail upper | root index |
|---|---|---|---|---|
| quartics-6 | 256/16875 | 40 | 771002365451705332140466841682191184/36387779966584585783877284288586119040229176893821586891922996578069434379931745837666312581859529018402099609375 | 0 |
| quartics-7 | 16/2187 | 34 | 668551127910252925362222275/21440084791342537285467645303881859735017510894492244535507429791470755385095333136209309571730640994304 | 0 |
| quartics-8 | 256/27 | outside | — | — |

</details>

