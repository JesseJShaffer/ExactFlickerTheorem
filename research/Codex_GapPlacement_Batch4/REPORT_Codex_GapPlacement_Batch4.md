# Codex Gap Placement Batch 4

Every frozen prospective receipt rebuilt byte-for-byte with the same SHA-256 before the independent prime mask ran. The audits recorded **zero soundness violations**. All output files are in the Batch 4 directory. The exact identities and finite domains are recorded separately in [ARITHMETIC_IDENTITIES_Batch4.md](ARITHMETIC_IDENTITIES_Batch4.md). The family-by-family results are in [batch4_summary.csv](batch4_summary.csv).

| Topic | Main outcome | Custody |
|---|---|---|
| T1 Bitmap-Shear and ratchet | \(14!\) pairwise first positive at \(K=7\). Dense covariance positive on every tested \(13!\) and \(14!\) row | [Prospective](b4_t1_prospective.json) · [Audit](b4_t1_audit.json) |
| T2 Legendre shells | At \(S=10^8\), M4 gives 5,424,182 against minimum 5,425,250. Ambient dense fraction drops to 89.03% | [Prospective](b4_t2_prospective.json) · [Audit](b4_t2_audit.json) |
| T3 surviving-lane bake-off | Cubic \(R=2\) matches every center witness count. \(R=3\) retains at least 99.866% at \(10^8\) | [Prospective](b4_t3_prospective.json) · [Audit](b4_t3_audit.json) |

## T1 — Dense covariance through \(14!\)

The strict clip uses a complete frame at both widths through \(13!\) where the A.7 inequalities admit it. At \(14!\) it uses the full \(\Delta=5{,}040\) frame and 128 preselected, evenly spaced targets per rail at \(\Delta=40{,}320\). The wide slice includes each rail's first and last target. Each \(14!\) row uses \(K=0,\ldots,14\), with \(W_{\rm ext}=23{,}933{,}040\). The full six-cardinality OMC ledger and the oriented chiral sum are independently checked. The raw ray sizes remain separate from the LPF and GPF maps. The direct independent recomputation checks 222 source-covariance rows, including every rail at both \(14!\) widths. The measured \(14!\) replay build and its independent verification took 29.8 and 43.0 seconds respectively. Peak RSS for the full T1 audit was 1.03 GB.

| Anchor | \(\Delta\) | Tested targets | First positive tested \(K\) | Pairwise floor at that \(K\) | Minimum depth-three floor at \(K=0\) | Negative dense target-and-anchor rows |
|---|---:|---:|---:|---:|---:|---:|
| \(10!\) | 5,040 | 2,520 | 0 | 132 | 384 | 31 |
| \(11!\) | 5,040 | 2,520 | 2 | 903 | 1,658 | 32 |
| \(11!\) | 40,320 | 20,160 | 2 | 607 | 1,147 | 441 |
| \(12!\) | 5,040 | 2,520 | 2 | 100 | 3,915 | 4 |
| \(12!\) | 40,320 | 20,160 | 3 | 1,929 | 3,492 | 30 |
| \(13!\) | 5,040 | 2,520 | 4 | 1,338 | 12,696 | 0 |
| \(13!\) | 40,320 | 20,160 | 4 | 1,236 | 12,282 | 0 |
| \(14!\) | 5,040 | 2,520 | 7 | 3,550 | -14,808 | 0 |
| \(14!\) | 40,320 | 768 | 7 | 3,737 | -12,554 | 0 |

At \(14!\), depth three turns positive on all six rails with one anchor. The binding floors are 20,140 and 20,186 for the shorter and wider carriers. Pairwise \(K=7\) screens \(11,13,17,19,23,29,31\), so \(p_*=37\) and the certified cap is \(R=6\). The \(10!\) width \(70{,}620\) puts \(\Delta=40{,}320\) outside the strict A.7 condition. The ratchet uses its own small fixed bank for that width.

The covariance column is the minimum of \(C_{\rm dense}/(R|F|^2)\) across the tested targets and anchors, displayed as a percentage. The exact fractions and binding targets are in the receipts and CSV. At \(13!\), the corresponding minima across the rails are \(6053539/25898604050\) and \(15218570/904988789047\) at the two widths.

| \(14!\) family | Coupling | Dense min, 5,040 | \(K=7\) floor, 5,040 | Dense min, 40,320 slice | \(K=7\) floor, 40,320 slice |
|---|---|---:|---:|---:|---:|
| E00 | W-+ | 0.055878% | 7,653 | 0.061180% | 8,037 |
| E02 | W++ | 0.046276% | 3,550 | 0.054833% | 3,737 |
| E04 | W-- | 0.051399% | 3,751 | 0.052106% | 3,892 |
| E06 | W-+ | 0.028496% | 7,445 | 0.067257% | 7,645 |
| E08 | W++ | 0.058032% | 3,666 | 0.079240% | 3,885 |
| E10 | W-- | 0.032689% | 3,652 | 0.048762% | 3,811 |

Every strict row obeys exact equality between the normalized sum of the rough-dense main and dense covariance and the normalized unrounded BS-2 floor. The negative dense cases at \(10!\)–\(12!\) bound the scope of the empirical sign pattern. The rough-sparse *observed intersections* vanish under the all-scale proper-onset proof.

### Growing cutoff

All 120 growing-cutoff rows have nonnegative dense covariance. The cubic \(R=2\) rows have \(P_2=0\), an empty rough-dense pair set, and zero dense covariance. This gives exact equality of the BS-2 floor and \(W\). At \(R=3,4,5\) the dense covariances are strictly positive in the recorded rows.

| \(R\) | Mertens polynomial reference | \(M_{\rm dense}/(R|F|^2)\) at \(10^6\) | At \(10^8\) | Minimum BS-2 / \(W\) at \(10^8\) |
|---:|---:|---:|---:|---:|
| 2 | 0.6767 | 0.6094–0.6150 | 0.6050–0.6071 | 1 |
| 3 | 0.4670 | 0.4615–0.4813 | 0.4358–0.4376 | \(9702/9715\) |
| 4 | 0.2936 | 0.3024–0.3276 | 0.2885–0.2905 | \(119356/145725\) |
| 5 | 0.1428 | 0.1614–0.1864 | 0.1726–0.2003 | \(162751/291400\) |

These are finite ratios using actual clipped donor sizes, square onsets, and reference products. In particular the \(R=5\) sequence differs from a monotone approach to the polynomial reference. The exact normalization and distinct sparse reference are in the CSV.

### Jesse ratchet and phase moments

The fixed bank is the native lower primes in \([5,9999]\) throughout. The eight walks permute their complete even prefixes, with **zero shared external LPFs on 322,560 transitions**. Carry counts use the same upper coordinate and require both lower endpoints to lie in this bank. At \(\Delta=40{,}320\), the backward-twin, forward-twin and forward-cousin minima are respectively \((15,16,15)\), \((13,13,11)\), \((9,10,10)\), and \((8,7,7)\) at \(10!\)–\(13!\). At the wider width these are \((15,16,15)\), \((13,11,11)\), \((9,8,10)\), and \((8,7,7)\).

All unsplit step-12 series are supra-Poisson. At \(\Delta=40{,}320\), mod-35 gives 174, 168, 165 and 182 sub-Poisson children out of 210 at \(10!\)–\(13!\). The mod-385 refinements give 2,041, 1,916, 1,912 and 1,971 out of 2,310. Mod-35 remains **mixed** at \(12!\) and \(13!\), including the anchor child.

| Rail | Coupling | Mod-35 sub-Poisson children at \(12!\) | Phase-zero var/mean | Mod-35 sub-Poisson children at \(13!\) | Phase-zero var/mean |
|---|---|---:|---:|---:|---:|
| E00 | W-+ | 26/35 | 1.18243 | 26/35 | 1.13429 |
| E02 | W++ | 25/35 | 0.71850 | 35/35 | 0.73542 |
| E04 | W-- | 33/35 | 0.80773 | 31/35 | 0.61697 |
| E06 | W-+ | 23/35 | 0.77834 | 24/35 | 1.14247 |
| E08 | W++ | 24/35 | 0.88565 | 35/35 | 0.64538 |
| E10 | W-- | 34/35 | 0.92750 | 31/35 | 0.94639 |

The shallowest Mod-35 M4 floors at \(12!,13!\) are 40 and 36 at the shorter width, and 33 and 23 at the wider width. The corresponding shortest-width LS2 floors are \(-24\) and \(-18\). The receipt retains LS2, M4, the trio member series, and the independent trio-sum floors anchored on E00 and E06.

## T2 — Five matched Legendre bands

The C++17 segmented kernel uses OpenMP integer reductions and concurrent shell workers. The complete prospective, rebuild and audit sequence took **102.1 seconds** with **0.69 GB peak RSS**. The largest clip is \([9{,}999{,}997{,}600{,}000{,}145,\ 10{,}000{,}002{,}400{,}000{,}143]\), inside \(I_{215443}\). There are 130,292,385 exact primes across its 24 open shells. The ambient H1 threshold uses the ambient width and credits only actual edges inside this tested clip.

| Center \(S\) | Whole shells | Exact minimum | LS2 / min | M4 / min | Clip dense floor / exact | Ambient dense floor / exact | Odd proper powers |
|---:|---:|---:|---:|---:|---:|---:|---:|
| \(10^4\) | 24 | 1,049 | \(1021/1049\) | \(1045/1049\) | \(847/934\) | \(25411/26152\) | 0 |
| \(10^5\) | 24 | 8,553 | \(8365/8553\) | \(8492/8553\) | \(28303/34699\) | \(32902/34699\) | 0 |
| \(10^6\) | 24 | 72,082 | \(71651/72082\) | \(71983/72082\) | \(1312077/1737197\) | \(1598776/1737197\) | 0 |
| \(10^7\) | 24 | 619,260 | \(617613/619260\) | \(618859/619260\) | \(5405502/7444625\) | \(13439317/14889250\) | 0 |
| \(10^8\) | 24 | 5,425,250 | \(5420704/5425250\) | \(5424182/5425250\) | \(6203665/8686159\) | \(38665104/43430795\) | 0 |

The ambient fraction descends from about 97.17% to 89.03% across these matched clips. Batch 3's 56-shell \(S=10^7\) result was 90.25%, close to the present 24-shell 90.26%. The fourth-moment floor at \(S=10^8\) reaches about 99.98% of the exact minimum. All 120 shell masks matched the independent sieve. Every recorded open shell has unit square-root factor and an exact empty odd proper-power list. The prime contribution in its GRH14 jump is retained by physical endpoints, count, and exact mask digest.

## T3 — Common-target bake-off

For each scale the six shared targets are \(12\lfloor E_{\rm scale}/12\rfloor+f\), \(f=0,2,4,6,8,10\). All three lanes use the same odd half-carrier at the center before their prescribed screens. The prime-3 boundary contribution has its own source column. S1 records a pointwise floor, S2 a floor for the 60- or 96-site moment window, and S3 the cubic core ratio and the canonical margin with small self-corrections. S2 uses the same half-carrier at its center and the corresponding physical half at every stride-420 site.

At every scale \(R=2\) equals the center witness count, \(R=3\) is close to it, and \(R=4\) loses a larger fraction. At \(10^8\), the \(R=3\) certified shares range from 99.866% to 99.871% across the six rails. At the same scale the \(R=4\) shares are 81.905%–82.103%. S2 gives positive LS2 and M4 floors throughout the tested short windows. Its full-half windows remain supra-Poisson, including all six rails at \(10^8\). The cubic S3 core margin is positive at every center, while its normalized range falls from 0.7019–0.7219 at \(10^6\) to 0.6626–0.6638 at \(10^8\). The ratio rises slightly on some intermediate rails. The \(1-(\log2)^2\) comparison value is a separate model reference.

| \(10^8\)-scale rail | Coupling | Common exact \(W\) and \(R=2\) floor | S2 M4 / min, \(L=96\) | S3 \((PP-SS)/PP\) | Burau 30,030 local E07 passes |
|---|---|---:|---:|---:|---:|
| E00 | W-+ | 437,175 | \(356712/436891\) | \(144922/218581\) | 1,666/1,666 |
| E02 | W++ | 274,787 | \(222506/261853\) | \(182057/274781\) | 1,639/1,666 |
| E04 | W-- | 291,400 | \(221437/291081\) | \(193174/291389\) | 1,646/1,666 |
| E06 | W-+ | 464,621 | \(9346/11803\) | \(102677/154869\) | 1,666/1,666 |
| E08 | W++ | 247,582 | \(10663/13631\) | \(164330/247577\) | 1,611/1,666 |
| E10 | W-- | 218,966 | \(61852/72671\) | \(145100/218957\) | 1,592/1,666 |

For local Burau E07 the 2,310 tiles clear 11,934/12,990 at \(10^7\) and 117,973/129,876 at \(10^8\). The 30,030 tiles clear 978/1,002 and 9,820/9,996 respectively. All strict local passes have an independently checked PA–PA witness inside the tile. E00 and E06 clear every 30,030 tile at both scales. The full-carrier E08 test clears 0/6 at \(10^7\) and 6/6 at \(10^8\). The full-carrier E07 clears all six at both scales. This cohort gives a scale-dependent energy result and a coupling-dependent local max-gap result.

### GB-GUARD and the next target

- **02 and 07.** The growing cutoff controls a reciprocal-prime tail. The observed dense main, sparse reference and covariance are finite clipped quantities. The \(R=2\) lane makes the raw guarded debit an exact disjoint semiprime debit and has the strongest full-half finite margin in this batch.
- **05.** Local max gaps offer high but coupling-dependent coverage. The global energy gate exhibits both success and failure on the two tested large scales.
- **06.** Fixed 60/96-site moment windows give positive finite floors. The ratchet controls source persistence exactly, and sub-Poisson behavior depends on the bank, phase, and width.
- **01, 03 and 04.** The prior fixed-wheel, unweighted Parseval and one-dimensional semiprime guardrails remain the context of this comparison. The three lanes tested here use growing screens, exact moment input, or the cubic species ledger. [GB-GUARD tracker](../../Tracking/Goldbach_Unconditional_Theory_Tracker.md#L930)

The sharpest next target is an explicit clipped upper bound for the **\(R=2\) strike count \(U\)** relative to a positive lower bound on the retained \(F\). A strict inequality \(U\le (1-\eta)|F|\) with \(\eta>0\) would transfer directly to the full-half witnesses without an overlap budget. This isolates the distribution of the lower prime donors in the guarded first-owner residue classes and the exact square-onset boundary. The measured positivity of dense covariance at \(13!\)–\(14!\) and the larger-\(R\) Mertens models are separate research inputs. For Legendre, the dense-only fraction and the tight M4 floor identify the ambient sparse-edge debit as the next quantity to bound.

## Reproduction and custody

Use Python 3.12 with NumPy, C++17 with OpenMP, and libgmp for the packed convolutions. From this directory, run each pair in order.

    python3 -B b4_t1_crossing_and_ratchet.py --prospective-only
    python3 -B b4_t1_crossing_and_ratchet.py --audit
    python3 -B b4_t2_legendre_shells.py --prospective-only
    python3 -B b4_t2_legendre_shells.py --audit
    python3 -B b4_t3_lane_bakeoff.py --prospective-only
    python3 -B b4_t3_lane_bakeoff.py --audit

The owner sidecars freeze exact little-endian integer columns as concatenated zlib streams. Their physical coordinate, stride, schema and SHA-256 are in the topic JSON files. Decode each column with a fresh zlib decompressor in schema order and pass its unused bytes to the next column. The audit reconstructs those bytes and the receipt before calling the independent Eratosthenes mask. Regenerate the unified CSV after the three audits with the following invocation.

    python3 -B - <<'PYTHON'
    from b4_common import write_unified_summary
    print(write_unified_summary())
    PYTHON
