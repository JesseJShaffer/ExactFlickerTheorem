# Prime subspecies and directed twin roles on the primorial waveform

**21 November 2026.** The five prime subfamilies, the two sides of a twin slot, and the two roles in a Goldbach sum give different information about the same physical address. Applying all three explains which first-incidence rankings survive the refinement and gives a three-target certificate on both residual examples in the first \(23\#\) copy.

## Definitions used for the replay

| Coordinate or label | Test at the actual integer |
| --- | --- |
| \(P_{\rm Lower}\) | The prime is 2, 3 or 5. |
| \(P_{R1},P_{R5},P_{R7},P_{R11}\) | The integer is prime, at least 7, and has that residue modulo 12. On \(p-1\), divisibility by 4 and 6 is respectively both, 4 only, 6 only, or neither. |
| Lower member of a twin pair | \(p\) and \(p+2\) are prime, the native predicate \(\mathrm{TwinAt}(p)\). |
| Upper member of a twin pair | \(p-2\) and \(p\) are prime. The prime 5 has both roles in \((3,5)\) and \((5,7)\). |
| Boundary donor and partner | In copy \(B=jW\), the donor is the known prime \(B-d\), the partner is \(i+d\), and the target is \(E=B+i\). The FTDM unordered winner uses the smaller endpoint. |

In a native twin slot \((6k-1,6k+1)\), odd \(k\) gives geometric rails \((R_5,R_7)\), and even \(k\) gives \((R_{11},R_1)\). Slot \(k=1\) has prime subfamilies \((P_{\rm Lower},P_{R7})\). The pair \((3,5)\) uses the general twin predicate. For an active prime on the minus side only a prime at \(p+2\) can make it a twin member. On the plus side only \(p-2\) can do so. Establish primality before reading an address as a prime subfamily. A composite can have a geometric unit rail. [Five subfamilies and the 5 bridge](../ExactSpecies/FourRailPrimeSpecies.lean#L12) · [Twin slot and general predicate](../TwinPrimes/TwinWaveFunctions.lean#L14) · [FTDM receiver](../Goldbach/Research/FlickerFTDMTransmission.lean#L400)

The current Markdown table correctly lists \(R_5+R_{11}\) under \(E_4\). Its boundary column uses \(\{2,3\}\) in places, while its closing note and the kernel use \(\{2,3,5\}\). For example \(14=3+11\) is an \(E_2\) boundary pair. The early evens \(4=2+2,\ 6=3+3,\ 8=3+5,\ 10=5+5\) retain their seed witnesses. [Historical table](../ExactSpecies/PrimeEvenSubfamilies.MD) · [Checked active sum table](../ExactSpecies/SixRail_EvenSpecies.lean#L72)

## First-incidence and OMC results

The 94 archived exact widths, eight high-scale examples, 61 exact widths from the locator and 20 locator records give **101 distinct endpoint pairs** after matching both coordinates. Four high-scale coordinates also occur in the 94-width file. The audit verified both endpoints and every interior at each coordinate. For large prime endpoints it factored \(p-1\), recursively certified its prime divisors and checked Lucas order witnesses. Interiors have a Fermat compositeness witness or a proper factor. This establishes consecutiveness at the listed coordinates. Earliest occurrence at the larger coordinates retains the provenance of the received record. [Endpoint, twin-role and model ledger](Build_Audits/Goldbach_Gap_Subspecies_2026-11-21.csv) · [Reproduction and certificate checks](Build_Audits/audit_goldbach_gap_subspecies.py)

For a gap \(p\to p+g\), subtract the starting residue from the ending residue. The 94 rows realize all 16 ordered active pairs. For these gaps \(g>2\), a left endpoint in a twin pair must be its upper member, and a right endpoint in a twin pair must be its lower member. A twin in the other direction would lie strictly inside the gap. Of the 94 rows, 72 have neither endpoint in a twin pair, 10 have only the start an upper member, 8 have only the end a lower member and 4 have both outside neighbors prime. All eight high-scale examples have neither role at either endpoint. [Directed gap theorem](../Goldbach/Research/PairedContinuation/TwinRoleWaveTransfer.lean#L17) · [Certified rows](Build_Audits/Goldbach_Gap_Subspecies_2026-11-21.csv)

For \(436{,}273{,}009\to436{,}273{,}291\), width \(282\), the ordered endpoint subfamilies are \(P_{R1}\to P_{R7}\). The neighbors just below these endpoints have factors 941 and 103, respectively. Both neighbors just above them are divisible by 3. The 22 composite survivors at cutoff 758 are distinct-factor semiprimes in ten ordered LPF/GPF subfamily combinations. The new survivor at distance 282 is a single \(P_{R7}\) prime. [Gap and owner replay](Build_Audits/audit_goldbach_gap_subspecies.py) · [Square-root completion and finite gap counts](Goldbach_Primorial_Wave_Stepping_2026-11-21.md#three-incoming-first-incidence-and-omc-packages)

### Which rankings depend on the subfamily

For each unit endpoint phase \(a\bmod W\), the two physical lifts \(a,a+W\bmod 2W\) differ by 6 modulo 12. Given the actual starting residue, select the matching lift. The ending residue follows by \(+g\). When \(3\nmid g\), requiring both endpoints to clear 3 already fixes the starting class modulo 3, so every admissible base phase has one matching lift. When \(3\mid g\), the two starting classes modulo 3 are interchanged by \(a\mapsto-a-g\bmod W\). Reversal \(t\mapsto g-t\) preserves the number of open interior offsets. Thus the entire interior-count distribution has the same normalized ranks after conditioning on the ordered endpoint rails. This was checked in **376** width/stage cells. For the two external prime clocks at a fixed \(a\), prescribing the parity of the copy index also leaves each phase modulo their odd product present exactly once in the doubled period. [Reflection of the open head](../Goldbach/Research/PairedContinuation/PrimorialWaveSubspecies.lean) · [Individual ranks](Build_Audits/Goldbach_Gap_Subspecies_2026-11-21.csv)

The distance from the **left endpoint** to a primorial boundary can change rank because reversal exchanges the endpoints. At \(W=210\), 22 of the 94 left-distance ranks change, including gap 282 from 0.0667 to 0.0333. Its interior rank remains 0.8000. Matching actual later occurrences supplies a further comparison. Each included width in the scan through two million has at least 20 eligible later occurrences and supplies at most 25 controls. The eligible widths change with the matching rule. [Matched-control rows](Build_Audits/Goldbach_Gap_Subspecies_Controls_2026-11-21.csv) · [Received control method](../research/5UP_Primorial_Wave_FirstIncidence_Research_v1_Package/5UP_Primorial_Wave_Gap_Phase_Research_v1.py#L176)

| Later events matched on | \(W=210\), widths and mean first-versus-later midrank | \(W=2310\), widths and mean |
| --- | ---: | ---: |
| Gap width | 32 · 0.5502 | 26 · 0.5404 |
| Width and ordered prime subfamilies | 27 · 0.5756 | 21 · 0.5314 |
| Width, ordered subfamilies and actual twin roles | 25 · 0.5534 | 19 · 0.5145 |

Restricting the original width-only controls to the 27 and 21 common widths gives 0.5748 and 0.5267. Restricting the family-matched controls to the 25 and 19 common widths of the final row gives 0.5760 and 0.5211. These are retrospective descriptive ranks.

### Exact owner counts by physical rail

The 305 primes in \([1{,}000{,}001,1{,}003{,}999]\) split across \(R_1,R_5,R_7,R_{11}\) as **80, 76, 74, 75**. At cutoff 71 all four duplicate owner charges occur on the physical \(R_5\) rail, at \(1{,}003{,}553=83\cdot107\cdot113\) and \(1{,}003{,}853=79\cdot97\cdot131\). At cutoff 100 the raw sum is exact separately on each rail. All 1,965 overlapping windows of 36 odd slots have a prime. The numbers of windows missing each individual subfamily are 348, 272, 306 and 376. In the locator's 68 bounded ledger rows, 65 have a known least prime factor, 34 of those belong to \(P_{\rm Lower}\). The bounded export supplies 21 greatest factors. Independent complete factorization resolves all 68 rows. The only prime addresses are 1,000,099 and 1,000,231, both active \(P_{R7}\) primes with no twin neighbor. The two separately ranked high-scale starts, 101,412,319,996,363,309,217 and 101,412,319,996,363,309,957, are composite with respective factors 493,513,879 and 159,899. Their proposed endpoints 1,854 units later have factors 23 and 17. [Completed factor ledger](Build_Audits/Goldbach_Locator_Subspecies_2026-11-21.csv) [Per-rail owner ledger](Build_Audits/Goldbach_Owner_Window_Subspecies_2026-11-21.csv) · [Selected-family owner identity](../Goldbach/Research/PairedContinuation/PrimorialWaveSubspecies.lean) · [Locator candidates](<../research/5UP_OMC_Squarorial_RecordGap_Locator_v2_Package (1)/5up_locator_v2_100k/phase_ranked_candidates.csv>)

## Goldbach sums on all six rails

The table counts **distinct targets** with a qualifying boundary donor at depth 4,003 in the entire \(19\#\) stage. Each rail contains **17,782,765** even targets. The twin columns require both summands to be active primes. A companion two units away may be a seed prime. Each target can contribute to both twin columns. [Counts on all six stages](Build_Audits/Goldbach_Boundary_Twin_Roles_2026-11-21.csv) · [Every ordered donor and partner subfamily](Build_Audits/Goldbach_Boundary_Subspecies_2026-11-21.csv)

| \(E\bmod12\) | Allowed unordered active residues | At least one actual twin member | Both actual twin members | Roles when both are twins |
| ---: | --- | ---: | ---: | --- |
| 0 | \(1+11,\ 5+7\) | 17,782,270 | 6,659,221 | one lower, one upper |
| 2 | \(1+1,\ 7+7\) | 17,699,287 | 6,644,382 | both upper |
| 4 | \(5+11\) | 17,702,112 | 6,660,048 | both lower |
| 6 | \(1+5,\ 7+11\) | 17,782,234 | 6,660,049 | one lower, one upper |
| 8 | \(1+7\) | 17,699,271 | 6,645,158 | both upper |
| 10 | \(5+5,\ 11+11\) | 17,701,933 | 6,659,219 | both lower |

On rails 4 and 10, both coprime-to-six arms are on the lower twin-slot geometry. The paired FTDM therefore excludes the pure pseudosquare species on both arms before primality is tested. Other composite species can still occupy these addresses. On the upper twin-slot side a square requires its physical value to be 1 modulo 24. [FTDM square exclusion](../Goldbach/Research/PairedContinuation/TwinRoleWaveTransfer.lean) · [Upper square confinement](../TwinPrimes/TwinMod24ParityExclusion.lean#L114)

Each of the 106,696,590 targets has an all-active representation. In 16 cases the first working donor gives partner 3 or 5. On \(E_4\), donors \(R_{11}\) with partner \(R_5\) miss 672 targets at this depth. The opposite orientation misses 332. Their union covers the rail. Requiring a genuine twin member in this bank covers 106,367,107 targets and leaves 329,483 for the other active primes. [Stage proof](../Goldbach/Research/PairedContinuation/PrimorialWaveStage19.lean#L67) · [Active-family theorem](../Goldbach/Research/PairedContinuation/PrimorialWaveSubspecies.lean) · [Arithmetic replay](Build_Audits/audit_goldbach_wave_subspecies.py)

## Two target-specific transfers in the first \(23\#\) copy

Freezing depth 4,003 and scanning \([223{,}092{,}870,446{,}185{,}740)\) leaves **nine** boundary-bank misses among 111,546,435 even targets. The moving anchor or prime midpoint covers seven. The remaining two are \(E_4\). At the first, the fourth preceding prime before the moving anchor gives \(317{,}395{,}079+113\), ordered donor/partner \(R_{11},R_5\). At the second, the third preceding prime gives \(361{,}497{,}329+83\), ordered \(R_5,R_{11}\). All four of those primes lack a twin neighbor. Increasing the boundary depth to 4,621 supplies a bank certificate for every target in this copy in the numerical replay. The contiguous Lean prefix reaches **223,092,868**. [All nine targets](Build_Audits/Goldbach_Held_Out_Subspecies_2026-11-21.csv) · [Two checked frozen-bank misses and their prime pairs](../Goldbach/Research/PairedContinuation/PrimorialWaveSubspecies.lean)

Using other Goldbach witnesses at the same targets gives actual lower twin members on both arms.

| Target | First twin pair | Second twin pair |
| ---: | ---: | ---: |
| 317,395,192 | (1,721, 1,723) | (317,393,471, 317,393,473) |
| 361,497,412 | (6,761, 6,763) | (361,490,651, 361,490,653) |

For \(\mathrm{TwinAt}(a)\) and \(\mathrm{TwinAt}(b)\), the four sums \(a+b,(a+2)+b,a+(b+2),(a+2)+(b+2)\) certify three consecutive even targets \(E,E+2,E+4\). The two middle placements are distinct for the displayed cases. Reading the same rectangle backwards gives a two-step descent from its upper corner. At a prescribed target outside such coverage, the exact donor/partner and square-root owner branch remains available. The all-size task is to exhibit one admitted branch at **each** remaining residual midpoint \(M\ge111{,}546{,}435\). [Native twin-to-FTDM theorem and checked starts](../Goldbach/Research/PairedContinuation/TwinRoleWaveTransfer.lean) · [Current specification](Goldbach_Spec_sheet_v03.md#prime-subspecies-twin-roles-and-primorial-stepping)
