# Codex Gap Placement Batch 8

The Legendre cofactor audit recovered the exact sparse edge budget, which reached 11.5246% of the shell prime total at the largest scale. The exact \(11!\) Goldbach CRT grid showed that the signed tail can have either sign, while the coupled Buchstab-center certificate stayed positive on every factorial cell. The bilateral twin H1 floor was positive in all twelve windows with disjoint double-composite credit. The cubic energy receiver passed in seven wide twin windows and recorded a negative margin in all four single-shell windows.

| Receipt | Prospective SHA-256 | Final timed compute, s | Peak RSS, KiB |
|---|---|---:|---:|
| T1 | fe87821c213965b12a6628c768cfb51690ee0661adba92e4a16853e85328c461 | 164.618 | 973,440 |
| T2 | d38462e5626436aadd758587489cfe46ea366b29f94135a5e41612dfe1881b47 | 274.109 | 1,813,896 |
| T2 exact \(11!\) stride-420 grid | 7511f60886ac8c9546e4e4aebbb72f365e32b0cbf7c872e78bdc265739c8589a | 115.639 | 88,800 |
| T3 | 6ddcec3f7aca00bc1004a40a55d48167f5db8cb899b643055e9a9107071cbe0f | 1.557 | 92,260 |

All recorded prospective receipts rebuilt byte-for-byte before the independent audits. The audits recorded zero soundness violations. The final paired runs used 555.923 seconds of timed compute, with about 559 seconds wall time including serialization and interpreter overhead. The first T2 profiling run exceeded the RSS cap. The final T2 implementation releases CRT buffers before multiplication and streams the independent GPF digest. The [unified CSV](batch8_summary.csv) retains exact counts and directed endpoints, and the [arithmetic record](ARITHMETIC_IDENTITIES_Batch8.md) states the all-admissible identities separately.

## T1 · Legendre local cofactor density and exact sparse edges

At every tested shell, the aggregate dense Rosser–Schoenfeld hit model was below the measured dense count. Four individual bands at \(S=10^4\) overshot locally, all at \(K=1,616\). Their shells were \(9988,9991,9999,10010\). The exact rows are \((N,P,C_{\rm hit})=(15,1,945/404),(19,1,1197/404),(15,2,945/404),(12,1,189/101)\). This establishes the distinction between a complete dyadic interval prime-count lower bound and a lower bound on its weighted physical hits. The RS-only multiplicity cap returned zero dense credit in every tested band. The reported combined lower floor uses the model after a prospective check against the exact small-cofactor alphabet. [Rosser and Schoenfeld, Corollary 1](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

| \(S\) | Shells | Dense raw / rough | Sparse regime 2 raw / rough | Sparse regime 3 raw / rough | Combined checked floor / \(\pi\) |
|---:|---:|---:|---:|---:|---:|
| \(10^4\) | 24 | 20,306 / 6,591 | 5,695 / 0 | 1,197 / 741 | 89.9434% |
| \(10^5\) | 24 | 178,845 / 46,927 | 56,839 / 0 | 34,817 / 10,782 | 91.2582% |
| \(10^6\) | 24 | 1,678,648 / 363,619 | 574,362 / 0 | 513,669 / 138,421 | 92.2076% |
| \(10^7\) | 24 | 15,808,418 / 2,912,788 | 5,770,246 / 0 | 6,326,842 / 1,449,933 | 93.0025% |
| \(10^8\) | 24 | 148,756,739 / 23,805,088 | 57,888,400 / 0 | 72,159,016 / 14,297,073 | 93.7067% |
| \(3\cdot10^8\) | 8 | 145,656,506 / 21,921,230 | 57,935,058 / 0 | 75,844,469 / 14,170,097 | 93.9505% |

All other dense and sparse regime counts are zero. In particular, a semiprime \(pq\) with \(p<q\) meets the early rough screen, while its second square guard fails since \(q^2>pq\). Hence guarded regime 1 contributes zero identically to this pair bank. Regime 4 is empty by the fourth-root cap. With the exact dense cofactor budget as well, the combined receiver equals the complete prime count on all 128 shells. The signed dyadic phase term \(C_{\rm hit}-C_{\rm mult}\) was about \(+0.116215\) percentage points of the prime total at the smallest scale and \(-0.000547\) at the largest. All 128 shell masks agreed with the independent sieve. The optional \(S=10^9\) spot check was omitted because its projected staged late-conductor scan exceeded the 90-second allowance. [T1 audit](b8_t1_audit.json) · [T1 dyadic and regime CSV](b8_t1_summary.csv)

## T2 · Factorial energy, conductor species, and the \(9!\) ratchet

### Signed CRT energy

The full grids use every phase cell of stride 420 and 4,620 at \(11!\)–\(14!\), totaling 10,080 cells. There are 226 distinct \(2^{80}\) GMP convolution cells, including all 210 cells of the \(11!\) stride-420 grid and the two first E02 cells at \(14!\), one per stride. The other cells use directed source-collision enclosures based on exact small-modulus histograms and odd-lattice tail spacing. The broader intervals leave many signed tails undecided. Counts below combine the exact pass with the full-grid enclosures, using the exact result wherever both are present.

| Stride | Center | Proven nonpositive tail | Proven positive tail | Tail sign undecided | Positive coupled certificates |
|---:|---|---:|---:|---:|---:|
| 420 | Buchstab | 135 / 840 | 165 / 840 | 540 / 840 | 840 / 840 |
| 420 | Legacy CRT mean | 132 / 840 | 86 / 840 | 622 / 840 | 0 / 840 |
| 4,620 | Buchstab | 5,716 / 9,240 | 184 / 9,240 | 3,340 / 9,240 | 9,240 / 9,240 |
| 4,620 | Legacy CRT mean | 1,425 / 9,240 | 3 / 9,240 | 7,812 / 9,240 | 9,240 / 9,240 |

On the complete \(11!\) stride-420 exact grid, the Buchstab center gave 50 nonpositive tails out of 210 and a worst absolute tail/main ratio below 0.117878. Its minimum certified margin was 1,676, and all 210 passed even when adding the independently rounded upper endpoints. The same grid at the legacy center gave 127 nonpositive tails and worst ratio below 1.862873, with every 12-point cell missing its zero-avoidance threshold. At the selected \(14!\) E02 cells the legacy tails were strictly negative and absolute ratios were below 0.073090 at stride 420 and 0.348468 at stride 4,620. The corresponding Buchstab tails were positive. Across the full grids, provisional upper enclosures for the worst ratio reach 2.537 at the Buchstab center and 253.319 at the legacy center. These upper endpoints include enclosure width, and the CSV identifies each measurement method.

The minima of the coupled Buchstab witness margins are:

| Factorial | Stride 420 | Stride 4,620 |
|---:|---:|---:|
| \(11!\) | 1,676 | 2,170 |
| \(12!\) | 5,393 | 6,628 |
| \(13!\) | 32,931 | 40,904 |
| \(14!\) | 60,626 | 75,880 |

The coupled receiver computes the early energy and signed late correction from native guarded donor arithmetic. The ledger separately retains the weaker sum of independently rounded main, arc, tail, and late bounds. For example, the coarse \(14!\) stride-420 intervals give one positive certificate by that latter route while the coupled arithmetic gives 210. [T2 audit](b8_t2_audit.json) · [Complete \(11!\) grid audit](b8_t2_stride420_audit.json) · [Exact grid CSV](b8_t2_stride420_summary.csv)

### Valuation and conductor classes

Across all 42 full-half Goldbach targets, the nonresonant guarded strike census contains **8,047,976 linear semiprime hits and 1,156 square hits**, plus five resonant hits recorded independently. There were zero composite-cofactor hits on the physical cubic carrier. The ordered square increment accounts for about 2.363% of the summed one-sided energy. A small part of the squared deviation budget can therefore come from a much smaller incidence class. No square or semiprime contributes to PA–PA.

In the anchored phase experiment, the early-screened bank and its square clips are held at the first target of each rail. The changing upper phase produces genuine early-composite cofactors on raw rays. They stay separate from the linear PA-cofactor and square-bomb counts. At \(13!\) there are 23,196,641 linear hits, 15,298 square-valuation hits, and 78,331,260 composite-cofactor linear hits across the 2,520 phase lags. The latter class supplies most of the one-sided increment on this frozen bank. The physical evolving-\(F\) ledger keeps a separate cubic split.

| Factorial | Median histogram flatness | Maximum histogram flatness | Median Mod-12 signed contraction at fixed lag | Median Mod-12 contraction after pooling stride-420 lags |
|---:|---:|---:|---:|---:|
| \(11!\) | 0.07495 | 0.21115 | 0.07669 | 0.02228 |
| \(12!\) | 0.04645 | 0.16595 | 0.04467 | 0.01201 |
| \(13!\) | 0.02612 | 0.10338 | 0.02588 | 0.00713 |

The observed flattening of individual histograms reduces the maximum of each squared contribution. Cancellation across conductors concerns the signed sum. The two effects have distinct denominators, so the study measures them independently. The receipt keeps the separate Mod-30, Mod-420 and power-of-two band results, with exact squared flatness fractions and directed energy endpoints. [T2 CSV](b8_t2_summary.csv)

### \(9!\) near-horizon stress

The stress sweep used 60,000 consecutive even targets from \(131,681,774,402\) through \(131,681,894,400\). The 500 promotion targets were selected prospectively by ascending full \(W\), with no-R1, preferred \(W\), and physical \(E\) as tie-breaks. The table gives exact minima. The first two rows cover the entire sweep and the last row covers the selected targets.

| Clip | Targets | Full \(W\) | No-R1 \(W\) | Preferred \(W\) |
|---|---:|---:|---:|---:|
| \(8!\) aperture, \(\Delta=5040\) | 60,000 | 123 | 54 | 53 |
| One physical bisection, \(\Delta=2520\) | 60,000 | 146 | 67 | 65 |
| \(10!\) promotion | 500 | 1,456 | 693 | 693 |

On those same 500 addresses, the parent minima were \(123,56,54\), and the physical halves gave \(146,67,65\). All modes stayed positive. Each parent and half clip retained 119,784 \(+12/+420\) physical edges and 576 ordered prefix chains. The four-term ledger remained exact. Across the parent ordered lanes the median \(X/LR\) ranged from about 0.5494 to 0.5623, and the maximum net debit was below 0.889353. In the promoted subset the respective values were about 0.6244–0.6280 and below 0.851987. Per-lane and per-rail integer data, chiral OMC signs, owner digests, physical edge rows and prefix minima are retained in the receipt. [T2 prospective receipt](b8_t2_prospective.json)

## T3 · Twin cubic and bilateral fourth-root transfer

All 24 oriented cubic censuses have \(P_2=P_3=0\) and \(W=|F|-U\). Both orientations give a positive cubic energy margin in seven wide windows. The narrow \(L=200,000\) window at \(10^9\) and all four single square shells have negative energy margins. Across both orientations the finite safety factors range from about 0.0697 to 120.741, below the Batch 7 high-scale Goldbach comparator of roughly \(290\times\).

| Window | \(X\) | \(L\) | Exact twin count | Dense-only H1 with CC | Dense+sparse H1 with CC | Both cubic margins positive |
|---|---:|---:|---:|---:|---:|---|
| Wide | \(10^6\) | 200,000 | 1,430 | 1,426 | 1,426 | yes |
| Wide | \(10^6\) | 2,000,000 | 12,763 | 12,508 | 12,508 | yes |
| Wide | \(10^7\) | 200,000 | 1,042 | 1,042 | 1,042 | yes |
| Wide | \(10^7\) | 2,000,000 | 10,031 | 10,030 | 10,030 | yes |
| Wide | \(10^8\) | 200,000 | 802 | 710 | 802 | yes |
| Wide | \(10^8\) | 2,000,000 | 7,704 | 6,677 | 7,704 | yes |
| Wide | \(10^9\) | 200,000 | 603 | 504 | 603 | no |
| Wide | \(10^9\) | 2,000,000 | 6,093 | 5,053 | 6,093 | yes |
| Shell \(S=10^3\) | \(10^6\) | 2,000 | 17 | 17 | 17 | no |
| Shell \(S=10^4\) | \(10^8\) | 20,000 | 84 | 74 | 84 | no |
| Shell \(S=10^5\) | \(10^{10}\) | 200,000 | 521 | 401 | 521 | no |
| Shell \(S=3\cdot10^5\) | \(9\cdot10^{10}\) | 600,000 | 1,286 | 888 | 1,286 | no |

The bilateral receiver reaches the exact count in nine windows. Its version with the CC term removed is positive only on the smallest shell. With that term present, all twelve floors are positive. At \(S=3\cdot10^5\), sparse credit raises the floor from 888 to 1,286. The first two wide windows have finite within-band slack under the single cubic split, and the larger \(10^7\) wide window loses one count.

The signed \(\#149\) square image occupies just residues 3 and 21 modulo 30, giving eight immune unit lanes. Physical lower square strikes total zero. The physical upper arm contains 177 positive prime-square incidences across the tested windows, consistent with its ordinary square-capable residues. These measured upper strikes and the signed obstruction occupy different coordinates. [T3 audit](b8_t3_audit.json) · [Twin calibration CSV](b8_t3_summary.csv)

## Next Lean transfer

1. **H1 sparse cofactor receiver.** Compose the G2.39 modular hit indicator with the two square guards and the strict cofactor-primality interval. Prove the exact absence of guarded regime 1 and regime 4, and route the retained regime-3 credit through the existing H1 edge sum. The finite RS calibration points to a separate one-sided weighted-hit argument.
2. **Signed energy and cubic species.** Keep the conditioned expectation shared by main, arc, and tail. Add the ordered valuation increment identity and the distinct signed contraction measurement. The complete \(11!\) grid gives both signs, so a reusable receiver should accept either signed tail direction.
3. **Twin bilateral transfer.** Use two guarded H1 arms plus the disjoint CC LPF count. Attach the signed \(\#149\) immunity on its signed coordinates. The shell data shows which parts of the energy and H1 receivers scale differently.

## Reproduction

Run from the Batch 8 directory. The native kernels compile locally and the exact CRT contraction links GMP.

~~~sh
PY=/home/nothideokuze/VirtualFiles/venv/bin/python
"$PY" -B b8_batch.py --execute
~~~

Each topic script and the exact-grid supplement also have individual `--prospective-only` and `--audit` modes. An existing audited set can be consolidated with `b8_batch.py --summarize`.
