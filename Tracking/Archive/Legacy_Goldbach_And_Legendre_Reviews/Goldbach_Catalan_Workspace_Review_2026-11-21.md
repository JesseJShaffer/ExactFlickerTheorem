# Catalan workspaces and the fixed-target FTDM certificate

21 November 2026 · ExactFlickerTheorem · Goldbach research

The local archive already contained the CatalanResearch papers, a native quotient binding and the GoldbachSpeciesResearch crosswalk. The active project already had Catalan weights on both FTDM samples. The missing connection I found was T11's correlated first-owner count on a clipped Goldbach window. The new Lean module recovers the exact two-sided overlap from the physical pulses, proves the residual tail bound, and feeds the resulting lower bound to the prime-anchored MUR step. [Correlated owners in Lean](../Goldbach/Research/CatalanCorrelatedOwners.lean) · [Drive T11 theorem sheet](https://drive.google.com/file/d/1iHcQYhe5xJkqQfhxWtS3qWttXiMwSlb3/view)

## What was already imported

I listed the direct contents of all 13 folders in the linked Python Workspaces directory. I followed the CatalanResearch theorem sheets and run directories, CatalanRefocus, Catalan-Exact-Testing, the CF01–02 material in Flicker Review and the Step 2d/2e reviews in GoldbachSpeciesResearch. The local T11, T29, T30 and both Step 2 reviews match the Drive text after trimming surrounding whitespace. [Linked workspace](https://drive.google.com/drive/folders/1J8rWAKvCbeym-XY2q2cd2JvOPquYIAgC) · [CatalanResearch](https://drive.google.com/drive/folders/1WWo1wN4wSNk6CQ-dEdarem_SXOmwAO3B) · [Catalan-Exact-Testing](https://drive.google.com/drive/folders/14BI0RQY45_PBH4DDfk1HIeukTmPs76rm) · [Local T11 paper](../../PartialResearchData/MD-TXT-2/16_T11_CORRELATED_OWNER_CAPACITY_THEOREMS.md)

| Research line | What it contributes on this proof path |
| --- | --- |
| Signed weights and Exact Species | Lean already proves multiplicativity of \(\chi_4(n)/n^2\), the six-marker Euler identity, the primorial \(P_{n+1}\) recurrence and the product of the two reflected endpoint weights. MUR already reads both weights from its paired FTDM samples. [Signed weighting](../ExactSpecies/Catalan/CatalanWeightingFunctions.lean#L201) · [Six markers](../ExactSpecies/Catalan/AdditionalCatalan.lean#L601) · [Bilateral MUR](../Operations/MUR/MURsummation.lean#L476) |
| Catalan factorization trees | The local twin-bridge audit uses the integer Catalan number \(C_{\Omega(n)-1}\). A composite with least factor at least \(b\) and \(n<b^3\) has \(\Omega(n)=2\) and tree weight one. This explains the zero tree excess on that tail. [Research script](../../Python/research_mur_twin_bridge_e8_catalan.py) · [Lean theorem](../Goldbach/Research/MURPlacements.lean#L142) |
| T12 and T29–T31B | T12 puts the odd endpoint character on the squarefree core \(RC\) of \(RS^2C^3\). T29 pairs opposite signs among occupied roots in the same physical filter. An odd-square-only filter has all signs positive. T30 transports the quotient and remainder at a fixed divisor and rechecks the reflected owner after the move. The older TrackBC binding has occupation and character lemmas. [T12](https://drive.google.com/file/d/1M7rJnCHz5j0NX9uYrqkqMeYBfyVQ2RmM/view) · [T29](https://drive.google.com/file/d/1C_4KTRRtkfgx5soqCCqMs9QfIYw46JFs/view) · [T30](https://drive.google.com/file/d/1Wlz3if5OhASboChcTySVJnci4RF_qQ1a/view) · [Local binding](../../PartialResearchData/TrackBC_Recon/TrackBC_CatalanQuotientSourceBindings.lean) |
| CatalanRefocus | D7H assigns the joint LPF/GPF shell by \(n=g^e a\). The cumulative GPF increment is exactly the newly added shell. Its multiplicities count construction histories. The companion Goldbach memo identifies the fiber \(pq\mapsto p+q\) whose occupancy yields an additive witness. [D7H cofactor registry](https://drive.google.com/file/d/1DyWM2AuU8eyUKwZ1CKOSU2WjrLHswNUQ/view) · [Refocus Goldbach memo](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view) |
| CF01–CF08 | CF08's independent receipt checks 2,296 admitted positions across three prefix wheels. The exact Catalan projection coefficients are \(2/5,2/7,18/77\), and the complete signed paired sums have signs \(-,-,+\). The studied pair \((x,x+2)\) maps to radius one of \(E=2(x+1)\). Extending this result to another radius requires its own physical pairing. [CF08 findings](https://drive.google.com/file/d/1W9XORHkPd4XAUfwbhwa31fgZW6FBIAd4/view) · [Independent receipt](https://drive.google.com/file/d/1OPy8AQFfyjRnKtM4mjxP5aQzaz4mxy_Z/view) · [Goldbach crosswalk](https://drive.google.com/file/d/1f1yx6LGoW26BV8EbRXW3wCWSdN4Zfv_s/view) |

Two later receipts extend the scope reported in the older planning notes. T30's independent check covers 924 native replay cells, 36 held-out frames and 9,408 shear transfers. T31B records 4,500 frames and 7,426,801 active-root occurrences under four bounded smooth alphabets. Of those frames, 4,478 give a strict improvement in the recorded pairing bound. The like-for-like comparison uses 104 identical fixed anchors across all four cutoffs. These records establish results on the generated templates. They supply no count for an arbitrary Goldbach target. [T30 verification](https://drive.google.com/file/d/19FXlk61xs0veyktCz28cw-RzKaUuxZiO/view) · [T31B verification](https://drive.google.com/file/d/1xqT2V9clixjYjO27PFbB29eRLss9ybup/view) · [Matched comparison](https://drive.google.com/file/d/1Up2WGG58kKq2Q3DmN8EnQ8QXSF7GX-Dv/view)

## How T11 changes the count

For each candidate lower endpoint \(a\) in a finite window \(R\), read the full FTDM records at \(a\) and \(b=E-a\). Let \(L,U\) be the rows with a proper composite first owner through cutoff \(z\) on the respective sides. A depth-one source \(p\) enters the raw cell when \(p\mid a\) and \(p^2\le a\). This admits a squarefree product such as \(35\) at source \(5\), while preserving the prime seed \(5\). For the ordered sources \((p,q)\), remove the union of the earlier left and right strikes from that clipped raw cell. The resulting rows have exactly those two first owners. Summing over ordered cells gives \(|L\cap U|\), including \(p=q\). [Exact cell](../Goldbach/Research/CatalanCorrelatedOwners.lean#L80) · [Sum of cells on the receiver](../Goldbach/Research/CatalanCorrelatedOwners.lean#L131)

At \(E=120\), the raw \((5,5)\) cell consists of \(a=25,35,45,55\). The earlier source \(3\) strikes both \(45\) and its complement \(75\). T11's sum charges two veto incidences. Removing their union removes one slot and retains three. Summing all cells yields all 12 prime pairs as a certified lower bound. At \(E=28\), the separate wheel-seed correction retains the sole residual row \((3,25)\) when \(z=3\). Both examples are checked by the Lean kernel. [Equal-owner example](../Goldbach/Research/CatalanCorrelatedOwners.lean#L424) · [Seed example](../Goldbach/Research/CatalanCorrelatedOwners.lean#L436)

With \(H\) bounding both endpoints and selected wheel sources \(S\) drawn from the cutoff, T11 bounds the residual by counting wheel-seed rows and remaining square-onset strikes through \(\lfloor\sqrt H\rfloor\). This gives the computable floor
\[
 B=\max(0,\ |R|-|L\cup U|-T_{\mathrm{up}}).
\]
The evaluator can obtain every input from divisibility pulses. For \(E=2M\ge6\) the same floor gives \(K(M)\ge B/M^4\) for the project's positive Catalan prime-pair mass, since \(a(2M-a)\le M^2\). [Square-root tail](../Goldbach/Research/CatalanCorrelatedOwners.lean#L239) · [Pulse-only floor](../Goldbach/Research/CatalanCorrelatedOwners.lean#L352) · [Catalan mass bound](../Goldbach/Research/CatalanCorrelatedOwners.lean#L378)

## Numerical replay

The original T11 wheel uses \(S=\{3,5,7,11\}\). The middle floor below replaces its conservative overlap by the exact ordered-owner overlap while retaining its tail. The next column also uses all odd primes through \(z\) in the tail screen. The final column comes from an independent prime-pair census. The archived verification already stored the exact overlaps as cross-checks. [Archived T11 results](https://drive.google.com/file/d/1dSJGHtBB9Bu4UchbSRbgwtpIFCsY-usV/view) · [Original independent census](https://drive.google.com/file/d/1A2Na4efNa9ijeULoH90Rcd8PFlkXI-cg/view) · [Reproducible pulse calculation](../../Python/research_catalan_t11_joint_owners.py)

| \(E\) | \(z\) | T11 floor | Exact overlap, original wheel | Exact overlap, full cutoff wheel | Actual unordered pairs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 68 | 13 | 2 | 2 | 2 | 2 |
| 120 | 13 | 11 | 12 | 12 | 12 |
| 720 | 13 | 23 | 35 | 35 | 39 |
| 720 | 43 | 27 | 39 | 39 | 39 |
| 10,000 | 13 | 1 | 50 | 84 | 127 |
| 10,000 | 17 | 0 | 56 | 94 | 127 |
| 10,000 | 43 | 0 | 99 | 114 | 127 |
| 1,000,000 | 13 | 0 | 0 | 0 | 5,402 |
| 1,000,000 | 17 | 0 | 0 | 0 | 5,402 |
| 1,000,000 | 43 | 0 | 0 | 894 | 5,402 |

At one million and cutoff 43, the exact overlap is 126,026. The left and right cutoff counts are 179,085 and 179,173, so 17,767 of the 249,999 slots survive their union. The full cutoff wheel charges 13 seed rows and 16,860 later strike incidences. Subtraction gives \(17{,}767-16{,}873=894\). This calculation uses no preselected prime pair. From the NewMagik root, run `python3 -B Python/research_catalan_t11_joint_owners.py 1000000 43`. [Million-target record](https://drive.google.com/file/d/1DYl9_lhUcoqo9PPKfHQNCAhH4oqKION6/view)

All 15 archived target-and-cutoff combinations reproduced the original one-sided counts, exact overlap, capacity bounds and floors. A separate smallest-prime-factor sieve and direct cofactor division reproduced all 15 full-wheel tails. Direct trial division checked 1,929 small target-and-cutoff combinations through \(E=500\), covering all six even rails, small prime seeds and odd midpoints.

Lean 4.36.0 built the opt-in `GoldbachResearch` target and elaborated the new source with warnings treated as errors. All 20 research source files and the 125 local sources in this module's import closure matched the validation tree byte for byte. All 15 public theorem audits reported only `propext`, `Classical.choice` and `Quot.sound`. The Lean evaluator also returned \((50,84),(56,94),(99,114)\) at 10,000 for cutoffs 13, 17 and 43. The million-target figures above were evaluated in Python.

## Use on the residual MUR step

Apply the bilateral correction to the two-ended window before restricting to upper primes. If every chosen upper endpoint is already prime, \(U\) is empty and the bilateral cutoff overlap is zero. The earlier one-sided proper-Pven loss count is exact on that restriction. On a legal \(P_{n+1}\) step, the new Lean theorem instead bounds the number of distinct forward hits in the orientation that counts each unordered pair once. The new conditional capstone suffices if each residual composite offset above the checked prefix admits a positive pulse floor. Producing those window and cutoff choices for every such offset remains open. [One-sided Pven ledger](../Goldbach/Research/ForwardBitmapStepping.lean#L436) · [Oriented forward count](../Goldbach/Research/CatalanCorrelatedOwners.lean#L449) · [Conditional capstone](../Goldbach/Research/CatalanCorrelatedOwners.lean#L461)
