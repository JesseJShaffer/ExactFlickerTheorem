# Codex Gap Placement Batch 2

All three prospective receipts rebuilt byte-for-byte before the separate upper-arm sieves ran. The independent audits recorded **zero soundness violations**. The strongest scaling results were a seven-carrier H1 stitched prefix through \(10^8\), a lossless harmonic-depth criterion for the Stage-2 bridge, and positive mod-35 reset floors at \(\Delta=40{,}320\) on all six families at \(11!\) and \(12!\).

The all-scale statements and proofs, with the exact hypotheses for the edge cases, are in [Arithmetic identities](ARITHMETIC_IDENTITIES_Batch2.md). The per-family and per-coupling results are in [batch2_summary.csv](batch2_summary.csv).

| Topic | Frozen receipt | Independent audit |
|---|---|---|
| T1 reset and projections | [JSON](b2_t1_prospective.json) | [52,080 targets and 18,384 Gram cells](b2_t1_audit.json) |
| T2 crossover, Legendre, and stitching | [JSON](b2_t2_prospective.json) | [648 dense domains, 442 shell clips, seven carriers](b2_t2_audit.json) |
| T3 mixed radix, packing, and stencil | [JSON](b2_t3_prospective.json) | [24,051,072 harmonic pairs, 168,818 pole events, 53 brackets](b2_t3_audit.json) |

## T1 — Reset width and scaled projection

The strictly clipped H1 field was formed from integer divisor rays beginning at their proper square onsets. The lower donor convolution, the clipped stride-phase sum, and the Gram calculation use exact packed coefficients. In every recorded cell \(S_{\rm lo}=S\) and \(V_{\rm hi}=D(M)\), including zero variance in singleton or constant cells. The receipt records the period diagonal, shared-phase term, clipped remainder, and signed covariance separately. The companion Cauchy–Schwarz upper bound records the cost of discarding that sign. The lag-free calculation groups targets algebraically without a sequential lag scan and uses the complete clipped source through its square-root horizon.

| Anchor | Wide-band size | \(W_{\rm ext}\) | Past max gap \(g\) | Best tested unsplit \(\Delta\) | Mod-5 | Mod-35 | Mod-385 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(10!\) | 94,095 | 70,620 | 148 | 120 | 5,040 | 5,040 | 5,040 |
| \(11!\) | 466,147 | 381,252 | 210 | 120 | 5,040 | 40,320 | 40,320 |
| \(12!\) | 2,448,442 | 1,401,348 | 282 | 120 | 5,040 | 40,320 | 40,320 |
| \(13!\) | 13,533,201 | 11,049,996 | 354 | 120 | 5,040 | 5,040 | 5,040 |

The historical column is the published maximum over pairs completed by the anchor. All phased maxima exceed that historical G2 comparator and remain below the full \(W_{\rm ext}\) J1 comparator. The \(10!\) frame has \(3\Delta>W_{\rm ext}\) at \(40{,}320\). The \(13!\) run completed the three specified widths with 729,519, 729,309, and 728,037 lower donors respectively. These maxima describe the tested widths. [Published maximal-gap computation](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

| Family | Coupling | \(11!\) mod-5 | \(11!\) mod-35 | \(11!\) exact min | \(12!\) mod-5 | \(12!\) mod-35 | \(12!\) exact min |
|---|---|---:|---:|---:|---:|---:|---:|
| E00 | W-+ | -5,286 | 1,521 | 3,114 | -20,725 | 6,283 | 12,519 |
| E02 | W++ | -2,730 | 775 | 1,534 | -10,648 | 3,192 | 6,209 |
| E04 | W-- | -2,699 | 777 | 1,522 | -10,564 | 3,230 | 6,244 |
| E06 | W-+ | -5,265 | 1,588 | 3,104 | -21,009 | 6,288 | 12,540 |
| E08 | W++ | -2,716 | 787 | 1,515 | -10,710 | 3,278 | 6,182 |
| E10 | W-- | -2,692 | 774 | 1,527 | -10,372 | 3,194 | 6,245 |

The table uses \(\Delta=40{,}320\). Mod-35 has 96 targets per child and grants positive floors on all twelve rows. Mod-385 gives 8 or 9 per child and raises the weakest floor from 774 to 1,314 at \(11!\), and from 3,192 to 5,191 at \(12!\). At \(\Delta=720\), mod-35 and mod-385 give exact minima through singleton and two-target cells. At \(\Delta=5{,}040\), mod-385 has 350 singleton cells out of 385 per family. The larger-step mod-35 gain therefore persists across cells of 96 targets.

For the projection experiments the family mean comes from the eligible donor count on the mod-3 rail times the exact rough-wheel reference density. \(P_{\rm scaled}\) multiplies MK.2 by the fixed prospective \((2/3)\prod_{5\le p\le z}(p-1)/p\). \(P_{\rm Ram}\) uses each lower residue histogram and the \(c_p/(p-1)\) local exclusion mode, at all seven cutoffs \(5,7,11,13,35,210,385\). The signed second and fourth expansions closed exactly in all configurations.

| \(\Delta\) | Unweighted MK.2 \(D(B)/D(M)\) | Rough-scaled MK.2 \(D(B)/D(M)\) | Ramanujan \(D(B)/D(M)\) | H4 passes, scaled | H4 passes, Ramanujan | Direct signed fourth passes, families |
|---:|---:|---:|---:|---:|---:|---:|
| 120 | 8.60–54.70 | 0.411–1.317 | 0.264–2.906 | 24/24 | 54/168 | 24/24 |
| 720 | 7.62–24.32 | 0.129–0.212 | 0.969–1.785 | 0/24 | 0/168 | 24/24 |
| 5,040 | 0.459–1.970 | 0.341–0.391 | 1.136–1.528 | 0/24 | 0/168 | 20/24 |
| 40,320 | 0.304–0.383 | 0.791–0.796 | 1.251–1.497 | 0/12 | 0/84 | 0/12 |

H4's second transfer passes 19/24 on the scaled \(\Delta=120\) case and zero times at the other widths. The rough multiplier improves residual variance at 720 and 5,040 and gives back part of MK.2's variance reduction at 40,320. At \(\Delta=40{,}320\), the direct signed fourth test also gives zero passes. H1's phase children supply the positive reset certificate there.

## T2 — Dense incidence and worst gaps

Dense edge mass means guarded incidence with \(pq\le W\). The prospective floor keeps exact rough mass and exact single-strike mass, then credits dense guarded incidence only. Odd phase, square onset, and the early wheel can remove every hit of a nominally dense pair.

| Domain | Positive floors | Minimum fraction of true count | Endpoint dense mass | Endpoint exact count / floor |
|---|---:|---:|---:|---:|
| Wide \(20\le c\le464\) | 445/445 | \(20647/21305\) at \(c=441\) | \(11603/12951\) at \(c=464\) | \(46803/45455\) |
| Cubic \(1\le C\le200\), plus 300, 464, 1000 | 203/203 | \(16853/18097\) at \(C=1000\) | \(30441/40393\) at \(C=1000\) | \(144776/134824\) |

The dense contribution recovers the full count in 265 wide bands and 101 cubic shells. On the main wide checkpoints \(c=20,50,100,150,200,300,464\), the dense incidence totals are respectively \(38,128,630,1332,2400,5160,11603\). The last two encounter sparse mass of 171 and 1,348.

### Legendre block and GRH14 jump

| Center \(S\) | Whole shells | Least whole-shell count | LS2 floor | Fourth-moment floor |
|---:|---:|---:|---:|---:|
| 1,000 | 20 | 132 | 120 | 130 |
| 10,561 | 43 | 1,087 | 970 | 1,055 |
| 50,000 | 72 | 4,525 | 4,284 | 4,463 |
| 100,000 | 92 | 8,553 | 8,086 | 8,445 |
| 1,000,000 | 200 | 71,947 | 69,905 | 71,540 |

Each main band includes two boundary clips. The largest covers \([999{,}900{,}000{,}001,\ 1{,}000{,}300{,}030{,}000]\) and records 15,857,202 exact sawtooth conductor checks. Its shell entries preserve the physical clip, raw strike count, bipartite mass and exact residue checksums. The five main windows have unit odd-power factors on the open shells. An extra small block at \(S=11\) exercises odd-power jumps using \(5^3=125\) and \(2^7=128\) inside \((121,144)\). The square-root factor is one within each clipped open shell. The receipt represents each jump by its exact prime product over the certified physical interval and its explicit odd-power factor list.

### Stitched prefix through \(10^8\)

There are 464 physical clips and 463 seams. A seam belongs to a crossing pair when the seam coordinate is strictly after its left endpoint and at or before its right endpoint. The FI column counts earlier wheel-eligible candidates surviving the interior screen across all observed widths. The receipt also carries the subtotal for widths whose first start exceeds \(10^5\). Guarding both endpoints reduces the remaining count to zero on every carrier.

| Carrier | Crossing gaps | Max crossing width | Max interior width | FI remaining after interior | FI remaining after endpoint guards |
|---|---:|---:|---:|---:|---:|
| Odd | 463 | 102 | 220 | 354 | 0 |
| R+ mod 6 | 462 | 240 | 462 | 346 | 0 |
| R− mod 6 | 462 | 240 | 468 | 293 | 0 |
| R1 mod 12 | 462 | 408 | 780 | 247 | 0 |
| R5 mod 12 | 462 | 684 | 768 | 351 | 0 |
| R7 mod 12 | 462 | 552 | 840 | 218 | 0 |
| R11 mod 12 | 462 | 492 | 828 | 193 | 0 |

The first odd-carrier maximum is the consecutive pair \(47{,}326{,}693,\ 47{,}326{,}913\). The widest rail maximum in the table is 840 on R7 mod 12, first at \(69{,}893{,}107,\ 69{,}893{,}947\).

For the H5 Lean statement, the finite stitching invariant is an ordered partition, one common physical rail, endpoint options for each clipped block, and the local successive-gap maximum. The crossing maximum uses adjacent **nonempty** blocks, and endpoint options carry through empty clips. Add initial and terminal rail ticks for full-window occupancy and use the guarded endpoints for exact FI.

## T3 — Mixed radix, owner capacity, and record stencils

The harmonic gcd law closed on 24,051,072 tuples through \(M=20{,}000\), including 36,092 cases with \(a\parallel b\) and 4,006 cases that cancel both copies of \(a\) from \(ab\). The depth study covered 65,896 arithmetic mirrors at the six pivots ending at each of \(10^3,10^4,10^5\), using all four schedules in 263,584 schedule replays plus the sharp edge fixtures. The independently audited pole events comprise 31,157 on prime pairs and 137,661 on composite mirrors. The six centered-family distributions record the off-coupling \(3\mid b\) section separately. The exact law \(K(d)=b\) characterizes prime upper arms under the stated hypotheses. Smaller species bounds apply to \(K(b)\), with the surviving lower prime furnishing the sharp lift for \(K(d)\).

The packing uses the first target in each Mod-12 family at each factorial anchor. The six original Batch 1 targets were also replayed and reproduced their full \(2{,}310\)-tile floors of 21–49. The table compares the full H1/LPF floor to the conservative \(c\)-cut wheel-union floor at the first family targets. LPF and GPF distributions are recorded separately from raw edge incidence. The coarser clipped odd-stride bound at the \(c\)-cut gives zero positive floors across the tested tiles. The clipped cofactor wheel resolves every placement to a positive floor.

| Anchor | \(2{,}310\) full | \(2{,}310\) wheel \(c\)-cut | \(30{,}030\) full | \(30{,}030\) wheel \(c\)-cut |
|---|---:|---:|---:|---:|
| \(10!\) | 24–62 | 21–59 | 234–560 | 212–522 |
| \(11!\) | 19–49 | 19–46 | 184–471 | 171–433 |
| \(12!\) | 14–36 | 13–31 | 167–409 | 143–368 |

Selecting the first known backward prime in each Mod-210 residue class within distance \(2g\) of the supplied lower gap endpoint covers **33/33** Batch 1 fixtures and **53/53** even-width catalogue records through the final endpoint near \(2.61\times10^{12}\). It uses 1–32 donors and an observed span of 0–1,128. The receipt stores size, span, coverage and the OMC ledger by target rail. The rule uses the supplied width \(g\) and retrospective gap brackets are checked independently. Two transcribed catalogue coordinates were corrected after the initial bracket audit and all 53 brackets were then verified. [PrimePages maximal-gap catalogue](https://t5k.org/notes/GapsTable.html)

## Lean hardening order by verified scaling strength

1. **H5, stitched H1 prefix.** The seven \(10^8\) carriers, observed seam maxima, and endpoint FI checks support the finite stitching theorem. It can consume endpoint options and local maxima while reusing H1 within each clip.
2. **#151, mixed radix and harmonic depth.** The arithmetic recurrences and depth discriminator have all-scale proofs with explicit hypotheses. The wide finite replay supports hardening the four anchor schedules, exact \(e=1\) cancellation, and separation of the lower factor from the upper species capacity.
3. **H4b, signed clipped Gram reset.** The \(\Delta=40{,}320\) mod-35 result uses 96 targets per child and clears all 12 large-width rails. The unpartitioned second and fourth transfers have zero passes at the targeted larger widths. Formalize the clipped box, its signed Gram identity, and the finite phase transfer before pursuing a reduced-horizon bound or an all-scale positive margin.

## Replay

Use Python 3.12 and NumPy. T1 uses libgmp.so.10 for exact packed convolution. Run each of the three experiment entry points with **--prospective-only** and then with **--audit**. Each audit compares the complete rebuilt receipt to the frozen bytes before calling the independent Eratosthenes mask. Runtime and peak RSS are in the receipts. Catalogue records and the published historical comparator are fixed fixtures. The prospective source uses guarded arithmetic with known conductors. The independent upper-arm truth mask enters after replay equality.

After all three audits, regenerate the combined CSV from this folder with the following command.

    python3 -B - <<'PY'
    from b2_common import write_unified_summary
    print(write_unified_summary())
    PY
