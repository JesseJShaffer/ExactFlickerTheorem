# Codex Gap Placement Batch 13

## Results

| Track | Finite result | Remaining arithmetic condition |
| --- | --- | --- |
| Legendre coalescence | Four grouping cutoffs clear all 112 shells. At the new decade the best grouped worst-shell ratio is 0.00000968. | Uniform physical placement of head mass is the input lost by the period-only bound. |
| Twin coalescence | The first common tested grouping exponent with strict decline in both placements and both width families is 0.46. | The standalone bilateral positivity threshold on the tested grid is 0.41. The 32-block fallback gives 0.38. |
| Terminal dense Legendre bank | The best residue choice clears the weighted concentration threshold on 20/128 shells. | Positive-hit occupancy and the conditional second moment explain the binding peaks. |
| Frozen-upper Goldbach slide | Phase lifting removes real per-owner capacity on nonresonant classes. The global certified pass count is zero across 21,772,803 distinct lags. | The resonant classes retain the baseline minimum. |

## T1 · Legendre head-block geometry and a period-only comparison

The carrier is the odd part of the open square shell. The common Batch 12 fourth-root head removes guarded small-divisor rays. For each shell coordinate `s`, the new cutoff is exactly `floor((s²)^(γ))` using an integer root. Dyadic conductor bands begin at the head cutoff `z` and stop at `s`. Inside each head block, the grouped producer counts the union of guarded hits through `Q` and charges each residual ray separately. A block with greater head mass than this capacity contains a survivor. Its two endpoints bound the gap through which any first deletion could merge the two adjacent intervals. At depth d, block b is the half-open ordinal interval [floor(bm/2ᵈ), floor((b+1)m/2ᵈ)). The CSV records both possible widths and their exact frequencies. All depths and band cuts are selected from these capacities.

Each entry below is the maximum of the optimal cap divided by `m(m+1)` over that scale's shells. Depth 19 is the inherited ceiling through the first five scales. The final row allows depths through 22. The period-only column uses the supplied head size, physical length and conductor periods. All comparisons use exact fractions.

| Scale | Shells | γ .35 | γ .40 | γ .43 | γ .45 | Period only |
| --- | --- | --- | --- | --- | --- | --- |
| 10000 | 24 | 0.01436405 | 0.01436405 | 0.01436405 | 0.01436405 | 1217.50 |
| 100000 | 24 | 0.01432636 | 0.01316665 | 0.01128775 | 0.01107446 | 9676.00 |
| 1000000 | 24 | 0.00565059 | 0.00411258 | 0.00376618 | 0.00349036 | 81039.50 |
| 10000000 | 24 | 0.00082231 | 0.00060205 | 0.00052307 | 0.00052268 | 696224.00 |
| 100000000 | 8 | 0.00011776 | 0.00007753 | 0.00007289 | 0.00006851 | 6088718.00 |
| 1000000000 | 8 | 0.00001568 | 0.00001346 | 0.00001027 | 0.00000968 | 54167522.00 |

At γ = .40 the quotient of adjacent worst-shell ratios gives the following finite exponents. The integer column is the largest tested hundredth strictly below the observed decay exponent for that decade. The four-fifths column compares `10000 R_next^5 < R_previous^5` exactly.

| From | To | R_next / R_previous | Hundredths | Four-fifths |
| --- | --- | --- | --- | --- |
| 10000 | 100000 | 0.91663957 | 3 | wall |
| 100000 | 1000000 | 0.31234796 | 50 | wall |
| 1000000 | 10000000 | 0.14639150 | 83 | yes |
| 10000000 | 100000000 | 0.12878240 | 89 | yes |
| 100000000 | 1000000000 | 0.17365543 | 76 | wall |

For the binding shell in each γ = .40 scale, `K` sums the allowed number of first kills across the selected conductor groups and `C̄` is their allowance-weighted mean per-kill cap. The exact factorization is `R = (K/m) C̄/(m+1)`. The table distinguishes head growth, event intensity and the squared-gap contribution.

| Scale | Shell | m | K | K/m | C̄ | Largest D at a cut |
| --- | --- | --- | --- | --- | --- | --- |
| 10000 | 10004 | 2408 | 1630 | 0.67691 | 51.119 | 19 |
| 100000 | 99988 | 19289 | 12840 | 0.66566 | 381.551 | 37 |
| 1000000 | 999989 | 161949 | 110729 | 0.68373 | 974.119 | 59 |
| 10000000 | 10000005 | 1392263 | 954620 | 0.68566 | 1222.482 | 63 |
| 100000000 | 100000002 | 12176753 | 8335525 | 0.68454 | 1379.166 | 69 |
| 1000000000 | 999999997 | 108332442 | 74260545 | 0.68549 | 2127.815 | 102 |

### Depth sensitivity at the new decade

| Depth ceiling | γ .35 | γ .40 | γ .43 | γ .45 |
| --- | --- | --- | --- | --- |
| 19 | 0.00053966 | 0.00053966 | 0.00053966 | 0.00053966 |
| 20 | 0.00013426 | 0.00013426 | 0.00013426 | 0.00013426 |
| 21 | 0.00004391 | 0.00003533 | 0.00003356 | 0.00003356 |
| 22 | 0.00001568 | 0.00001346 | 0.00001027 | 0.00000968 |

The first tested depth giving strict decline from the corresponding previous decade, by γ, is **0.35 → 21, 0.40 → 21, 0.43 → 21, 0.45 → 21**. For the four-fifths inequality the corresponding depths are **0.35 → 22, 0.40 → beyond grid, 0.43 → 22, 0.45 → 22**. The depth-19 ceiling holds all four ratios at 0.00053966. A head of about 108 million gives 206–207 positions per deepest block there. Deeper blocks measure how much of that ceiling comes from resolution. The depth extension repeats every depth-19 stage byte-equivalently as integer fields before admitting the finer results.

The selected terminal shell for γ = 0.45 is 1,000,000,002. At depth ceiling 22 its exact optimal ratio is **56806637554/5867637847711503**. The following rows are the selected cuts. Here `K_j` counts raw conductor incidences in the elementary band, and the CSV also gives `hi − lo`, the two possible head widths, the grouped capacity and the independent observed gain.

| From | Through | Raw K_j | Chosen depth | Occupied / blocks | D_j |
| --- | --- | --- | --- | --- | --- |
| 31622 | 63244 | 7052511 | 22 | 4194304/4194304 | 51 |
| 63244 | 126488 | 6635929 | 22 | 4194304/4194304 | 51 |
| 126488 | 252976 | 6260605 | 22 | 4194304/4194304 | 51 |
| 252976 | 505952 | 5924009 | 22 | 4194304/4194304 | 51 |
| 505952 | 1011904 | 5619321 | 22 | 4194304/4194304 | 51 |
| 1011904 | 2023808 | 5340261 | 22 | 4194304/4194304 | 51 |
| 2023808 | 4047616 | 5076984 | 22 | 4194304/4194304 | 51 |
| 4047616 | 8095232 | 4829291 | 22 | 4194304/4194304 | 51 |
| 8095232 | 16190464 | 4598353 | 22 | 4194304/4194304 | 51 |
| 16190464 | 32380928 | 4373357 | 22 | 4194304/4194304 | 51 |
| 32380928 | 64761856 | 4156680 | 22 | 4194304/4194304 | 51 |
| 64761856 | 129523712 | 3952061 | 22 | 4194304/4194304 | 51 |
| 129523712 | 259047424 | 3743523 | 22 | 4194303/4194304 | 76 |
| 259047424 | 518094848 | 3532217 | 22 | 4194300/4194304 | 77 |
| 518094848 | 1000000002 | 3160364 | 22 | 4194282/4194304 | 77 |

The period-only producer uses the largest possible physical span of a consecutive head block of given ordinal mass. At each depth, it sums `1+floor((length−1)/p)` over eligible periods. A global hit bound also gives a gap ceiling. Integer quotient grouping evaluates these sums without visiting shell slots. At the new decade the worst symbolic ratio is 54167522.00. The grid supplies a grouped geometric depth threshold and an unresolved period-only occupancy condition. A symbolic transfer can use a stronger bound for head mass in each physical subinterval or a lower bound on compulsory overlap.

## T2 · Twin cutoff and bilateral credit

All 16 cap windows use physical pairs `(6j−1,6j+1)`. The one-level variant groups through `floor(hi^γ)`. The two-level variant also groups the complementary tail as its own union and adds the two capacities. The numbers are maxima across placements at fixed width and scale. The final column checks each placement trajectory separately. The common-origin and disjoint α=.60 windows share their prescribed coordinates.

| α × 100 | Levels | γ × 100 | 10⁷ | 10⁸ | 10⁹ | 10¹⁰ | Strict in both |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 60 | 1 | 40 | 0.237087 | 0.193909 | 0.068988 | 0.073083 | rebound |
| 60 | 1 | 42 | 0.237087 | 0.193909 | 0.067122 | 0.058526 | yes |
| 60 | 1 | 44 | 0.237087 | 0.193909 | 0.064813 | 0.052445 | yes |
| 60 | 1 | 46 | 0.237087 | 0.193909 | 0.064813 | 0.044898 | yes |
| 60 | 1 | 48 | 0.237087 | 0.193909 | 0.064813 | 0.041196 | yes |
| 60 | 2 | 40 | 0.237087 | 0.193909 | 0.067806 | 0.073083 | rebound |
| 60 | 2 | 42 | 0.237087 | 0.193909 | 0.067122 | 0.056438 | yes |
| 60 | 2 | 44 | 0.237087 | 0.193909 | 0.064813 | 0.051449 | yes |
| 60 | 2 | 46 | 0.237087 | 0.193909 | 0.064813 | 0.044898 | yes |
| 60 | 2 | 48 | 0.237087 | 0.193909 | 0.064813 | 0.041196 | yes |
| 65 | 1 | 40 | 0.151164 | 0.108180 | 0.134809 | 0.262661 | rebound |
| 65 | 1 | 42 | 0.151164 | 0.093131 | 0.094985 | 0.136639 | rebound |
| 65 | 1 | 44 | 0.151164 | 0.093131 | 0.073950 | 0.089031 | rebound |
| 65 | 1 | 46 | 0.151164 | 0.077108 | 0.068964 | 0.055269 | yes |
| 65 | 1 | 48 | 0.151164 | 0.077108 | 0.042885 | 0.040722 | yes |
| 65 | 2 | 40 | 0.151164 | 0.108180 | 0.134809 | 0.177093 | rebound |
| 65 | 2 | 42 | 0.151164 | 0.093131 | 0.094985 | 0.115313 | rebound |
| 65 | 2 | 44 | 0.151164 | 0.093131 | 0.071600 | 0.085086 | rebound |
| 65 | 2 | 46 | 0.151164 | 0.077108 | 0.068964 | 0.055269 | yes |
| 65 | 2 | 48 | 0.151164 | 0.077108 | 0.042885 | 0.040722 | yes |

The first sampled γ for α=.60 is **.42**, and for α=.65 it is **.46** under both grouping schemes. The common grid threshold lies between the failing sampled .44 and passing sampled .46. At α=.65 and γ=.40, two-level grouping reduces the top-scale worst case from 0.262661 to 0.177093. The independent audit assigns each physical arm its disjoint least and greatest prime factors and reconstructs the exact first-kill spend from reverse neighbors.

The bilateral table covers 48 windows. Each cell gives **standalone passes / passes with the 32-block Fréchet fallback**, with strict positive H1 floor as the pass condition. The CRT construction assigns one least selected conductor pair per position. It removes the exact small wheel and charges the remaining head-veto rays within each product class.

| β × 100 | B=7 | B=11 | B=13 | B=17 | B=19 |
| --- | --- | --- | --- | --- | --- |
| 35 | 3/28 | 3/28 | 3/28 | 3/28 | 3/28 |
| 36 | 7/28 | 7/28 | 7/28 | 7/28 | 7/28 |
| 37 | 15/29 | 15/29 | 15/29 | 16/30 | 16/30 |
| 38 | 47/48 | 47/48 | 47/48 | 47/48 | 47/48 |
| 39 | 47/48 | 47/48 | 47/48 | 47/48 | 47/48 |
| 40 | 47/48 | 47/48 | 47/48 | 47/48 | 47/48 |
| 41 | 48/48 | 48/48 | 48/48 | 48/48 | 48/48 |
| 42 | 48/48 | 48/48 | 48/48 | 48/48 | 48/48 |

At β=.40, the binding window is `disjoint`, X=10,000,000, α=0.64. Its H1 term is -92, B=19 gives J_small=79 and a standalone floor of -13. Its Fréchet floor is 9. Across the grid the smallest independently verified difference `J_both − J_small` is 61. All 1,920 window–cutoff–wheel margins and both signed chirality contributions through the uncancelled sum are recoverable from the audit and CSV.

## T3 · Composite concentration in the terminal dense bank

Each of the 128 shells contributes the terminal dense cofactor band clipped to its arithmetic support. The partitions are fixed by physical coordinate before the audit, with one stratum for each odd residue and separate nonunit classes. Mod-6 also uses two, four or eight equal ordinal slices. The prospective producer obtains cofactor prime *counts* by a quotient-table recurrence on progressions. It reads the sealed multiplicity vector and uses its uncolored first and second moments. The independent cofactor sieve supplies the composite profile after freezing. The H1 hybrid retains the strongest applicable split, unsplit and earlier quantile floors on the same shell.

The table gives the largest weighted composite concentration at each scale. The Batch 12 column first selects the best quantile setting on each shell, then takes the scale maximum. The last column counts shells where at least one of the five partitions gives κ̃ below 2.5.

| Scale | Shells | B12 best quantile | Mod 30 | Mod 210 | Mod 6 × 2 | Mod 6 × 4 | Mod 6 × 8 | Below 2.5 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10000 | 24 | 25.9996 | 16.9158 | 2.8333 | 28.9230 | 19.1907 | 9.9029 | 20 |
| 100000 | 24 | 20.5929 | 22.3089 | 15.1183 | 21.7045 | 23.2016 | 21.0373 | 0 |
| 1000000 | 24 | 12.8854 | 13.4300 | 13.2445 | 13.1836 | 13.0976 | 13.0403 | 0 |
| 10000000 | 24 | 9.9807 | 10.4073 | 10.3969 | 10.1086 | 9.9988 | 10.0050 | 0 |
| 100000000 | 24 | 7.9566 | 8.4670 | 8.4659 | 8.0841 | 7.9859 | 7.9627 | 0 |
| 300000000 | 8 | 17.2668 | 17.6391 | 17.6376 | 17.3609 | 17.2893 | 17.2958 | 0 |

On shell 299,999,997 the unsplit κ is 17.63578, the best Batch 12 quantile κ̃ is 17.26677, and the Batch 13 measurements are as follows.

| Modulus | Dyadic depth | Weighted κ | Worst class κ | Nonunit composite hits |
| --- | --- | --- | --- | --- |
| 30 | 0 | 17.63571 | 18.10471 | 38960 |
| 210 | 0 | 17.63323 | 19.37052 | 45167 |
| 6 | 1 | 17.36093 | 38.41037 | 27868 |
| 6 | 2 | 17.28926 | 76.32979 | 27868 |
| 6 | 3 | 17.29585 | 155.94187 | 27868 |

The previous d=64, k=8 local peak occurs on the odd cofactors in **[11,076,285, 11,589,147)**. Of 224,862 composite coordinates, 2,244 carry hits, totaling 2,261. Its exact concentration factors as **3407/34 × 17820/17689 = 30356370/300713**. Across the whole terminal band the corresponding factors are 16.99204 and 1.03788. Inside the binding interval, Mod-210 nonunits occupy 139,206/224,862 composite positions and contribute 1,405/2,261 composite hits and 1,421/2,295 units of squared multiplicity. Across the terminal band the same nonunits occupy 738,501/1,191,822 composite positions. Their hit and squared-mass fractions are 45,167/72,944 and 48,765/78,734. Nonunit membership measures divisibility by a wheel prime. Complete smoothness of the cofactor would additionally require all its prime factors to lie in that wheel.

The three highest-multiplicity composite coordinates on the tracked terminal band, in the order (coordinate, hits, LPF), are `[[8876079, 3, 3], [8879763, 3, 3], [8885191, 3, 7]]`. The CSV and T3 audit give the eight highest by shell and the full class moments. The largest per-shell minimum over the residue choices is 17.28926 at shell 299,999,997. The new split raises the terminal band floor over its unsplit floor on 19/128 shells and raises the best prior whole-shell hybrid on 0/128. For the tracked shell the strongest whole-shell floor is 12,615,108, with 15,372,731 audited primes.

## T4 · Phase-resolved Goldbach slide

The physical modulus 4,620 has **2,310 even residues**, corresponding to **1,155 distinct odd-wheel veto classes** with two mod-4 lifts. Modulus 60,060 similarly has 30,030 even residues and 15,015 veto classes. Each lifted cell retains its Batch 11 eight-block donor minimum and loss envelope. The producer reconstructs both parent envelopes by carry-free convolution of the lower donor bank with the cubic rough and disjoint semiprime banks. This matched comparison isolates the phase-veto improvement. A rough semiprime `x` has a unique ordered factor pair `p ≤ q`. At t=11 or 13 its rejected projection is `x ≡ E (mod t)`, since the donor is `E−x`. The donor equal to t itself receives one exception. At `t | E`, the projected class is empty by roughness.

The first reduction is summed across owners in one odd veto period. The second weights that same per-owner reduction by the actual number of lags in each physical cell. The two moduli at 10! and 11! evaluate the same underlying lags.

| N | Physical modulus | Lags | One-period reduction | Lag-weighted reduction | Min safety | Residual to 1 | Above 1 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | 4620 | 151201 | 406552 | 53221908 | 0.01526710 | 0.98473290 | 0 |
| 10 | 60060 | 151201 | 8903473 | 89658150 | 0.01526710 | 0.98473290 | 0 |
| 11 | 4620 | 1663201 | 5396386 | 7770795840 | 0.00386494 | 0.99613506 | 0 |
| 11 | 60060 | 1663201 | 121982819 | 13511945259 | 0.00386494 | 0.99613506 | 0 |
| 12 | 4620 | 19958401 | 62949818 | 1087772855040 | 0.00128898 | 0.99871102 | 0 |

Here R denotes divisibility and N denotes a nonzero residue at the named prime.

| N | Modulus | Class | Lags | Safety floor | Above one |
| --- | --- | --- | --- | --- | --- |
| 10 | 4620 | 11N | 137456 | 0.01531832 | 0 |
| 10 | 4620 | 11R | 13745 | 0.01526710 | 0 |
| 10 | 60060 | 11N_13N | 126882 | 0.01547209 | 0 |
| 10 | 60060 | 11N_13R | 10574 | 0.01531832 | 0 |
| 10 | 60060 | 11R_13N | 12688 | 0.01529091 | 0 |
| 10 | 60060 | 11R_13R | 1057 | 0.01526710 | 0 |
| 11 | 4620 | 11N | 1512000 | 0.00392853 | 0 |
| 11 | 4620 | 11R | 151201 | 0.00386494 | 0 |
| 11 | 60060 | 11N_13N | 1395692 | 0.00407115 | 0 |
| 11 | 60060 | 11N_13R | 116308 | 0.00392853 | 0 |
| 11 | 60060 | 11R_13N | 139570 | 0.00388689 | 0 |
| 11 | 60060 | 11R_13R | 11631 | 0.00386494 | 0 |
| 12 | 4620 | 11N | 18144000 | 0.00136984 | 0 |
| 12 | 4620 | 11R | 1814401 | 0.00128898 | 0 |

The CSV gives exact rational safety and residuals by physical Mod-12 rail and resonance. The pairs E00/E06, E04/E10 and E02/E08 retain couplings W-+, W-- and W++ respectively. The eight cubic fixtures carry `(|W_win|,|P_low|,|P_up|,|A_miss|,|CC|,W,χ₄)` and satisfy `W+U=|F|` exactly. Across all actual lags the independently audited minimum PA-PA witness counts at 10!, 11! and 12! are 1943, 16061, 146682, respectively. The CSV includes the full slide’s six cardinalities and signed sums aggregated separately on all eighteen scale–rail combinations. The audit rebuilds physical LPF/GPF owners by segmented factorization and reconstructs the modular capacities by divisor inclusion–exclusion, independently of the prospective CRT transform.

## Custody and reproduction

Run `python3 -B b13_batch.py --execute` in this directory with the neighboring prior batches available. The runner uses Python, the existing NumPy installation resolved by the Batch 9 loader, and g++ with OpenMP and GMP. It compiles shared objects locally. The separate modes are `--prospective-only`, `--audit` and `--summarize`. The audit rebuilds all five receipts before opening any independent masks. The depth supplement belongs to T1. Elapsed seconds below cover the successful freeze, byte replay and independent checks. The T1 supplement shares the same independent shell traversal. Goldbach occupies **6.24%** of measured topic time. Every certificate and comparison uses integer or rational arithmetic. Rounded decimals are display values.

| Receipt | Seconds | SHA-256 |
| --- | --- | --- |
| t1 | 667.22 | `716c964c233ded3ebba40a9e49ef7ff418c554238ab6b4c979a4cb1a2cf5b425` |
| t1depth | 518.91 | `270193f3b263a0b2fa32ab62969e8c95881ba94358ee1eac4c7810bf9e10af6a` |
| t2 | 3.13 | `fc7873edd7690caf35b43ca456aed3eb60ee5e275fe91127cac2588e62cb0b53` |
| t3 | 37.10 | `7bb75fa17df522b10c80540ab9592f4e4ac9d0630072fa7a34ee99be06d28102` |
| t4 | 81.68 | `007890fb82fd42156d8fae82c9a184a48fb093490212cb41aa8310b6403c579f` |

The independent T1 audit covered 9,066,639,944 physical odd addresses. The 48 twin audits include pure paired witnesses, six OMC cardinalities, signed χ₄ and separate LPF, GPF and raw-incidence digests. The complete run recorded **zero soundness violations**.

[Arithmetic identities and G2.47 transfer](ARITHMETIC_IDENTITIES_Batch13.md) · [Exact summary CSV](batch13_summary.csv) · [Audit index](batch13_audit.json) · [Runner](b13_batch.py)
