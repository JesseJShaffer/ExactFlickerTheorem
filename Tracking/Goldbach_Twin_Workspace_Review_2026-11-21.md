# Twin and Goldbach workspace review

21 November 2026 · ExactFlickerTheorem · Goldbach research

Holding the lower prime \(a\) fixed makes the two workspaces comparable. On the step \(E\to E+2\), the old upper endpoint \(u=E-a\) moves to \(u+2\). A retained Goldbach row has twin upper primes. A newly successful old row has a composite \(u\) and prime \(u+2\). The new Lean module keeps the full old FTDM owner and species on the latter rows and gives a computable lower bound for their contribution. [TwinPrimesv2 workspace](https://drive.google.com/drive/folders/170-B7iduPTtjAIR0em5-L-sCKIQtpDEv) · [GoldbachSpeciesResearch workspace](https://drive.google.com/drive/folders/1hfx39uwsLGJZiIhkm4iWkRTermgZXoXx) · [Transfer theorems](../Goldbach/Research/TwinGoldbachTransfer.lean)

## What transfers between the two problems

For \(E=2M\), every destination winner is counted once in one of three ways.

| Destination row | Condition at fixed lower address \(a\) |
|---|---|
| Retained | \(2\le a\le M\) and \(a,u,u+2\) are prime. |
| Released | \(2\le a\le M\), \(a,u+2\) are prime and \(u\) is composite. |
| New midpoint | \(a=M+1\) is prime, giving the diagonal pair. |

On a released row let \(q=\operatorname{lpf}(u)\), \(k=u/q\). The receiver gives \(qk=u\) and \(q^2\le u\). In cofactor coordinates the two *destination* addresses are \(E-qk\) and \(qk+2\). Distinct \(k\) on a fixed \(q\)-ray give distinct physical rows. The condition \(q\le\operatorname{lpf}(k)\) assigns each old composite to one ray and admits mixed powers and higher squarefree products. At any prime \(r\) striking the lower address, the raw upper pulse fires too exactly when \(r\mid E+2\). If \(q\mid E\), a prime lower address on that ray must equal \(q\). The proper square-onset test preserves this prime seed. [Receiver and cofactor bounds](../Goldbach/Research/TwinGoldbachTransfer.lean#L238) · [GSR stepping baseline](https://docs.google.com/document/d/1hWNNoLwY0_zmxQGRzYj_wERg3QtNVEcI/edit)

The rectangle product on a shared address advances by \(ha\) on a target step of size \(h\). On a two-unit release the old product \(a(E-a)\) has order \(\Omega\ne2\), while the new product \(a(E+2-a)\) has \(\Omega=2\). Lean proves the converse at each eligible lower prime. This connects the change in the FTDM row to a semiprime witness on the destination's own difference-of-squares curve. The term *semiprime old complement* below refers to \(u\). The *destination semiprime witness* is the product \(a(u+2)\). [Rectangle equivalence](../Goldbach/Research/TwinGoldbachTransfer.lean#L215) · [Track A ET4 contract](https://docs.google.com/document/d/19TgO6LLH_bbLX4U7Hb-KO2KLigrMqWip/edit) · [MUR parabolic semiprimes](../Goldbach/Research/MURPlacements.lean#L23)

## The 135 two-unit advances

Independent factorization verified the endpoints, original species categories, proper first owners, primality flags and rectangle product on all 5,508 physical rows for the 136 even targets from 30 to 300. The old and new pair totals, signed change and entrant-coordinate counts matched the archive on all 269 advances of sizes two and four. The two-unit subset gives the following counts. A coordinate is counted separately each time its target advances. [Original physical rows](https://drive.google.com/file/d/1lKLq_m4otdhdVhxJIbRfzfFCFZkrd3MU/view) · [Original advances](https://drive.google.com/file/d/1XeTCVCLvdi-quqKijqpZuTbgrWevhakP/view)

| Retained winners | Released old rows | New winning midpoints | Old winners lost | Advances retaining zero |
|---:|---:|---:|---:|---:|
| 307 | 770 | 29 | 781 | 30 |

Of the 770 releases, 393 old endpoints are products of two distinct primes. The other 377 comprise 319 higher composites with multiple prime divisors and 58 higher prime powers. By Exact Species the counts are 507 P_B, 126 P_SQ, 59 P_C, 37 C_A, 21 SQ_B and 20 SQ_SQ. The P_B count includes squarefree products of three primes. At \(68\to70\) every old winner is lost and the midpoint contributes zero. Owners 3 and 5 yield four and one destination winners respectively. The destination lower primes are \(3,11,17,23,29\). The row at 23 passes from \(45=3^2\cdot5\) to 47. [Worked cofactor certificate](../Goldbach/Research/TwinGoldbachTransfer.lean#L444)

We also tested a single rule that chooses every eligible old cofactor before reading the new primes. On each old-owner ray, apply the proper two-ended pulse bound and then add the ray bounds. With head cutoffs 2, 3, 5 and 7 the total numbers of certified releases were 524, 656, 755 and 770. At cutoff 2 the bound was already positive on all 30 advances with zero retention. At cutoff 7 it equalled the actual release count on each of the 135 advances, including the two with zero releases, at old targets 36 and 210. All cutoffs include the remaining sources through the physical square root. [Complete cofactor selection and release floor](../Goldbach/Research/TwinGoldbachTransfer.lean#L406)

**Prime-square releases on every even target.** If \(t\ge2\) and \(t^2+2\) is prime, then \(3\mid t\), since every nonzero square modulo 3 is 1. For prime \(t\) this forces \(t=3\). The native SQ_A release can therefore only be \(9\to11\). Lean gives the complete list of old \((E,a)\) as \((12,3),(14,5),(16,7)\). For any positive even exponent \(2m\), primality of \(p^{2m}+2\) likewise forces a prime base \(p=3\). Higher square species genuinely release. The census contains 21 instances of \(81\to83\) and 20 of \(225\to227\). [Square exclusion and exceptions](../Goldbach/Research/TwinGoldbachTransfer.lean#L250)

## A square-root bound on actual rows

For a finite coordinate set \(R\) with physical endpoint addresses \(f,g\) between 2 and \(H\), screen both addresses through source cutoff \(z\). Call the surviving rows \(V\). For each prime \(z<r\le\lfloor\sqrt H\rfloor\), let \(T_r\) contain those \(x\in V\) where \(r\) divides at least one endpoint at or above \(r^2\). A shared strike at the same source counts once. The exact number of pairs is \(\lvert V\setminus\bigcup_r T_r\rvert\). The lower bound
\[
B=\max\!\left(0,\ |V|-\sum_r |T_r|\right)
\]
uses only Flicker pulses at those physical addresses. Overlap between different tail sources can make the inequality strict. Lean places this count on twin starts \((x,x+2)\), Goldbach reflections \((a,E-a)\), the assigned \(P_{n+1}\) MUR step and each old-owner cofactor ray. The last bounds add across owners. When every surviving lower address lies below \(b^2\) and all remaining primes are at least \(b\), the tail sum reduces exactly to upper pulses. This formalizes the square-onset part of the outer-cone discussion on pp. 40–42 of the newly added conversation. [Tail identity and bounds](../Goldbach/Research/TwinGoldbachTransfer.lean#L41) · [Kernel Architecture Review, Part 1](../_a_NOTES/Conversations/Kernel%20Architecture%20Review-Part1.pdf)

| Carrier | \(z\) | Head survivors \(\lvert V\rvert\) | Later strike incidences | Certified \(B\) | Actual pairs |
|---|---:|---:|---:|---:|---:|
| Twin starts 501–700 on \(W=30\) | 5 | 19 | 17 | 2 | 6 |
| Same twin starts | 17 | 7 | 1 | 6 | 6 |
| Twin starts 1,000,000,001–1,000,000,100 on \(W=30\) | 43 | 4 | 4 | 0 | 1 |
| Same twin starts | 83 | 2 | 1 | 1 | 1 |
| Goldbach 10,000, full odd lower half | 43 | 167 | 41 | 126 | 127 |
| Goldbach 1,000,000, full odd lower half | 43 | 17,767 | 16,861 | 906 | 5,402 |

The surviving billion-window pair is \((1{,}000{,}000{,}007,1{,}000{,}000{,}009)\). The preceding Catalan full-wheel estimates at the two Goldbach targets were 114 and 894. For the twin pilot Lean's kernel checks both values of \(B\) in the table. Independent factorization supplied the incidence and pair counts and checked the larger windows. [R6 pilot](https://drive.google.com/file/d/1AbMJ7NED-GX9AuQ4_s_TNM3FY1u6NYky/view) · [R6 shifted billion run](https://drive.google.com/file/d/1W-A5mBXB8E7HJiQsrH4nQVU2f_0jzjBI/view) · [Previous Catalan bounds](Goldbach_Catalan_Workspace_Review_2026-11-21.md)

The archived R3 prime-cofactor mask transfers in its \(+2\) orientation, \(qk\equiv2\pmod3\). The \(qk-2\) orientation describes a different move. An independent replay of the \(q=1279,1283\) shared-rail study matched 1,117 event rows. Checking the original stages individually reproduced all 814 rail rows and all 1,628 rows split by center modulo 12, including the signed integer recurrence. There were 174 negative signed discrepancies and 39 failures of the proposed per-stage ceiling. For \(q=1279\), side L and \(r=41\), 5 of 154 remaining cofactors were hit, exceeding \(\lceil154/40\rceil=4\). After all earlier sources the partners split into 196 primes and 131 composites with owner above \(q\). The separate original billion-window R3 run skipped all 29 cofactor events at its owner cutoff of 127. The physical R6 count covers the full square-root horizon. [R3 ledger](https://docs.google.com/document/d/1PDQZFdXUc4M_o3vOTJrWa8-K7AHEpMUP/edit) · [Shared-rail data](https://drive.google.com/file/d/1b_GtfBuBZqg_0XNPLjHu-FBfqDVUzUQ6/view) · [Source-by-source stage records](https://drive.google.com/file/d/1FU2dPqgJPLtVjJhzIAq87LB0K0uZV5Ho/view) · [R3 replay receipt](https://drive.google.com/file/d/1SVRxeBMdr6REBOoT7_Y7M9Z4Do86O5s7/view) · [Original R3 cutoff](https://drive.google.com/file/d/1iIKfHi-Um87Scw1IpxyfEWz0UUjIunx7/view)

## GoldbachSpeciesResearch endpoint ledger

The ten published Step 5.1 research targets span all six even rails. The local 3, 5 and 7 gate retains a prime's own seed. Of 7,375 physical slots it admits 1,536. Their 583 winners comprise 581 strict and two diagonal pairs, at 5,006 and 5,666. The new CSV supplies the absent endpoint labels on all 953 admitted failures and also carries the winners as controls. It is a reconstruction of the ten published targets. The archive reports 2,998 prepared targets and supplies only the selected research output. [Step 5.1 source](https://docs.google.com/document/d/1HlM_d_sZF7jWP8P_jep2HKpaY2Ph1524/edit) · [Original sample](https://drive.google.com/file/d/1gBufRnpFY7SiWsqHVViIdjbS54BjmILW/view) · [Completed endpoint CSV](Goldbach_GSR_Species_Census_2026-11-21.csv)

| Lower composite only | Upper composite only | Both composite | Total failing rows |
|---:|---:|---:|---:|
| 284 | 450 | 219 | 953 |

Across the 1,172 composite endpoint occurrences, the exact species are P_B 1,077, SQ_A 54, P_SQ 33 and C_A 8. These are fixed-target observations. The transfer exclusion above concerns a square that becomes prime two places later. Each CSV row carries both first and greatest divisors, their respective cofactors, \(\Omega,\omega,R,S,C\), the exact and pseudo species, and the five-way subfamily when the endpoint is prime. The FTDM producer reads both physical addresses with the same pulse decoder used by the paired receiver. Independent trial factorization checked all 30 fields on every reconstructed row and the published per-target counts. There are 1,122 distinct endpoint integers. [Lean census](../Goldbach/Research/Reports/SpeciesCensus.lean) · [Pulse-decoder equality](../Goldbach/Research/PairedFTDMWave.lean#L225)

To reproduce the checked-in CSV from a built checkout of ExactFlickerTheorem, run

~~~sh
lake env lean --run Goldbach/Research/Reports/SpeciesCensus.lean \
  308 508 840 2440 2730 2786 4038 5006 5206 5666 > /tmp/goldbach-gsr.csv
sha256sum /tmp/goldbach-gsr.csv
~~~

The SHA-256 digest is `8c7d2d8871a7daee3a3865c1eefd9420b0579820a5e00dc646c2aae637eba976`.

The pinned Lean 4.36.0 kernel also checked 540 individual cofactor-floor values, four cutoffs on each of the 135 two-unit advances. Each value was independently calculated by factoring the old product to select the owner and factoring both destination endpoints to count proper source hits. The 28 new public theorems and the two existing lemmas made public for reuse have axiom dependencies contained in `propext`, `Classical.choice` and `Quot.sound`.

## Consequence for the proof

On a residual Goldbach step it suffices to force one retained twin row, one positive old-owner release bound, or the prime midpoint. The 30 zero-retention examples make the mixed-cofactor route relevant even in small windows. On the twin side a positive clipped floor certifies that particular interval. An all-target Goldbach argument still needs a branch that succeeds at every residual target. An unbounded twin-prime argument still needs a certified interval beyond every starting bound. [Destination bound](../Goldbach/Research/TwinGoldbachTransfer.lean#L425) · [Goldbach proof specification](Goldbach_Spec_sheet_v01.md) · [Twin R8 handoff](https://drive.google.com/file/d/1s0I2N1v4bW2d1um7mT5apXAFomlgSS7s/view)
