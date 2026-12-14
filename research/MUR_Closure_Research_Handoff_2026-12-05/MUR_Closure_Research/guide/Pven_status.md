# Pven ownership, the V13 handoff and its finite reconstruction

**5 December 2026.** The last archived, checked release of this particular continuation is V12. The November handoff describes an uncompiled V13 draft, `NativePvenDisjointSpeciesBridge.lean`, and a finite Python diagnostic. Exact filename searches of the accessible saved files and linked Drive, along with a search of the research Page, did not recover the V13 Lean source, original Python script, original output JSON, or a V13 compilation and checker receipt. Related independently numbered research tracks have separate release histories. [MUR Coverage and Formal Closure](https://chatgpt.com/space/page_649332aca0948191b2483cff50176296) · [V12 verification record](https://chatgpt.com/library?file_id=libfile_dc7be77bdaac8191a900aad2bd0f2a71&account_id=personal)

The package supplies a new finite reconstruction in `diagnostics/pven_reconstruction/`. It calls the archived V12 Python functions for factorization, native RSC/classification, species birth and GPF bounds, and square-onset pulses. It recomputes the integer support for the same twelve physical rows and checks the original hashes of (i) all supported cofactors, (ii) all selected cofactors, and (iii) every V12 native key with its full list of physical members. All 36 hash comparisons passed. The original V12 script and data identities are pinned in the reconstruction. The separate Lean proof for this Pven-to-V12 connection remains open.

## Native inputs inspected

For each of the five files below, the source bytes matched the checksum reported by Drive. Their declarations were read in this packaging pass. The source links are the reference for their domains and hypotheses. No new compilation of these five module snapshots is recorded here.

| Native source | Relevant declarations and scope |
| --- | --- |
| [PvenDefinitions.lean](https://drive.google.com/file/d/1y7STkssA-qs4DBI0dUa7CZ5oFeDT7n9Y/view) | `disjointOwnedCompositePven N q` filters `[2,N]` by `q < m` and `unitYV4 m = q`. The strict inequality removes the prime head. `disjointOwnedCompositePven_partition` gives the prime complement after taking the composite-owner union through the square-root horizon. |
| [PvenFlickerFTDMBridge.lean](https://drive.google.com/file/d/1oGA2Ufuc9JGqSheMyQnCeCXjHHjoHpj4/view) | `mem_owned_iff` identifies a composite and its actual LPF on the physical interval. `window_lpfFiber_eq_owned` identifies that set with the FTDM local fiber. `chiLPF_pven_iff_prior_primorial_coset` gives the exact multiplier gate. `timed_pven_cofactor_species` derives a prime cofactor and the SQ_A or P_B branch on a rough, cube-screened timed carrier. |
| [PvenChannelPartition.lean](https://drive.google.com/file/d/1ZoA1es-iM8yuuMqSvhk8QouDNbN38CM-/view) | `rawPven_partition`, `firstOwner_eq_image`, and `firstOwner_eq_seed_insert_composites` distinguish raw hits, the first owner, earlier overlaps, the seed and the composite tail. `pven_progression_exact` reconstructs the native indexed RSC and Exact Species for the product. `candidateCofactors_owner_credits` gives exact disjoint removal by designated lower owner channels. |
| [OffsetTimingReciprocalWave.lean](https://drive.google.com/file/d/1R4RhVKbfQKg9hol_cX1yEfyUFQa4KTwd/view) | `hardMiddlePrimes` and `candidateCofactors` supply the upper source bank and reciprocal prime-cofactor window with physical lower-source test. |
| [CofactorScreenMargin.lean](https://drive.google.com/file/d/1B5Ojy1dT38evKyDigCCN6PNuAGhMRPGF/view) | `passesOwnerScreen_iff_avoids_pven_channels` is stated for endpoints from 2 through E. Under the upper cube screen `E < (z+1)^3` and the stated window bounds, `owner_margin_exact` identifies the signed screen margin with the true prime-pair count minus the surviving composite/composite slots. |

## Recovered finite result

For every supported cofactor $k$, write $E=2M$, $x=E-ℓk$, and $y=ℓk$. Let $p=\operatorname{LPF}(x)$, $s=\operatorname{LPF}(y)$, $t=x/p$, and $u=y/s$. The diagnostic checks $t,u>1$, $E=pt+su$, and both multiplier gates

\[
\gcd\!\left(t,\prod_{a<p,\ a\ \mathrm{prime}}a\right)
=\gcd\!\left(u,\prod_{a<s,\ a\ \mathrm{prime}}a\right)=1.
\]

It groups each full physical support by $(p,s)$. This alternative partition has 6,179 occupied cells across the twelve rows. It covers the same 19,643 supported addresses as V12. The V12 lower LPF, GPF and both full endpoint RSC records were retained for the hash comparisons. In particular, the smaller number of cells leaves the total obstruction count unchanged. Because the V12 tuple omits the actual upper LPF as a separate field, a quotient relationship between the two partitions before prime filtering would require a further proof.

| M | Row label ℓ | Integer support | Occupied (p,s) cells | Cells with multiple addresses | Largest cell | Pulse-selected |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2,097,153 | 1,451 | 366 | 163 | 48 | 47 | 152 |
| 2,097,153 | 1,453 | 384 | 176 | 51 | 47 | 157 |
| 2,097,153 | 1,459 | 373 | 172 | 52 | 44 | 149 |
| 2,097,154 | 1,451 | 377 | 159 | 44 | 48 | 75 |
| 2,097,154 | 1,453 | 380 | 163 | 42 | 48 | 73 |
| 2,097,154 | 1,459 | 362 | 143 | 41 | 47 | 72 |
| 111,546,646 | 10,567 | 2,925 | 824 | 233 | 352 | 455 |
| 111,546,646 | 10,589 | 2,910 | 816 | 231 | 350 | 441 |
| 111,546,646 | 10,597 | 2,884 | 799 | 223 | 349 | 459 |
| 111,546,648 | 10,567 | 2,913 | 928 | 248 | 271 | 907 |
| 111,546,648 | 10,589 | 2,889 | 916 | 258 | 268 | 919 |
| 111,546,648 | 10,597 | 2,880 | 920 | 248 | 271 | 901 |

The three pair-cell statistics in every row match the handoff. Across 71,544 physical addresses the integer support retains 19,643. Of those, 4,760 are selected, and 14,883 have an actual upper owner different from ℓ. At each supported address, an explicit check identifies $s=ℓ$ precisely with a cofactor pulse of one. For example, $M=2{,}097{,}153$, \(\ell=1{,}451\), and $k=1{,}457=31\cdot47$ yield \(x=2{,}080{,}199=11\cdot189{,}109\) and \(y=2{,}114{,}107=31\cdot68{,}197\). The upper owner is 31. Assigning the row label 1,451 as upper owner before checking the cofactor would misclassify this address.

### An owner-selector lemma for this window

There is a direct arithmetic explanation for the observed exact split. For a prime \(\ell\) and any cofactor with \(\ell\le k<\ell^2\),

\[
\operatorname{LPF}(\ell k)=\ell\quad\Longleftrightarrow\quad k\ \text{is prime}.
\]

If $k$ is prime, the order \(\ell\le k\) makes \(\ell\) the least prime divisor of the product. If $k$ is composite, it has a prime divisor at most \(\sqrt{k}<\ell\), which divides the product as well. On a prime row above the square horizon for $M-1$, \(\ell^2>M-1\). The physical upper clip gives \(k\le\lfloor(2M-3)/\ell\rfloor\le M-1\). These are exactly the guards used in the reconstruction. This derivation can be integrated in Lean as an equivalence on the existing V12 support and then composed with the exact cofactor pulse. As a result it singles out the first-owner fiber allowed by the established upper prime-cofactor test. Lower endpoints of arbitrary rank continue to contribute. No new Lean receipt accompanies this arithmetic derivation.

### Replay

From the extracted archive root with Python 3, run

```sh
python3 diagnostics/pven_reconstruction/pven_pairs.py --v12-dir releases/v12/Diagnostics --output pven_results_replay.json
```

The new `pven_results_replay.json` is deterministic and can be compared byte for byte with `diagnostics/pven_reconstruction/results.json`. The reconstruction uses Python's standard library. It checks the exact selected rows and does not require a Lean runtime or the original native kernel. Extending it into a bound for all remaining midpoints still requires control of simultaneous physical occupancy and strict surplus on an admissible prime bank.
