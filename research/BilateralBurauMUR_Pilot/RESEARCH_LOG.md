# Bilateral Burau and physical MUR pilot

## Question and carrier

Can the relative source phase predict a paired survivor before the final square-cutoff wave is assembled? We tested every even target from 840 through 1678, with 70 targets on each mod-12 rail. Both primorial charts use the same open lower-address tile $(210,420)$ and the same target reflection $a\mapsto E-a$. Seven additional open tiles of width 30 test the effects of clipping. Their internal boundary points are multiples of 30 and cannot be lower primes. All counts refer to this physical carrier.

For $a=x+Wj$, a source prime $q\nmid W$ fires on the lower and upper arms at copy residues $-xW^{-1}$ and $(E-x)W^{-1}$ modulo $q$. Their difference is $EW^{-1}$. For $q\mid W$ each arm has constant phase on the ray. The composite hit on an arm with value $n$ requires divisibility and $q^2\le n$. At $E=30, a=5$, both raw 5-phases fire, while only 25 receives a composite label from 5. The two arms always use the same physical address before coalescing gaps. [TwoSourceReplay.lean](../../Goldbach/Research/PairedContinuation/TwoSourceReplay.lean#L15)

## A floor available before the final joint count

Write $H_r$ for the union of the two proper arm-hit sets of source $r$ on the tile. After the selected head sources have fired, let $C$ be the remaining slots and $T$ the remaining source primes through the square cutoff. The integer

\[
F(C,T)=|C|-\sum_{r\in T}|C\cap H_r|
\]

is a lower bound for the final joint count by the union bound. Computing it uses individual future source rows and requires no union across those rows. Promoting one source $q\in T$ to the head gives the exact update

\[
F(C\setminus H_q,T\setminus\{q\})-F(C,T)
=\sum_{r\in T\setminus\{q\}} |C\cap H_q\cap H_r|.
\]

Removing the $q$-rows from $C$ cancels the old $q$ debit. Each remaining debit falls by the displayed intersection. This holds for arbitrary finite hit sets. The pilot checks the identity for the promotion from the 30 head to the 210 head on all 420 targets. Ordinary trial division independently checks the exact winning addresses and individual source masks. The receipt also records both six-cardinality conservation laws and the lower-arm mod-4 split for the parent tile.

| Parent-tile result | Head through 5 ($W=30$) | Head through 7 ($W=210$) |
|---|---:|---:|
| Targets certified by $F>0$ | 391 / 420 | 420 / 420 |
| Sum of $\max(0,F)$ | 1,970 | 3,479 |
| Sum of final gap-moment floors | 2,933 | 2,933 |
| Actual pair placements | 4,222 | 4,222 |

The first minimum of the 210 balance is at $E=1172$. Promotion of 7 raises the balance from $-2$ to $1$. The three credits occur at lower addresses 259 (7 on 259, 11 on 913), 301 (7 on 301, 13 on 871), and 241 (both 7 and 19 on 931). Independent evaluation gives the two pairs $313+859$ and $349+823$. The first two credits involve different arms. The last credit includes the square pulse $7^2\mid 931$.

| Target mod 12 | Pair placements | Sum of 210 source floors | Sum of gap floors |
|---:|---:|---:|---:|
| 0 | 1,053 | 869 | 723 |
| 2 | 502 | 396 | 358 |
| 4 | 551 | 471 | 398 |
| 6 | 1,057 | 875 | 706 |
| 8 | 505 | 397 | 363 |
| 10 | 554 | 471 | 385 |

## Energy and strike order

With two fixed boundary markers, $s$ interior joint survivors give $s+1$ positive gaps. For tile length $L$ and squared gap sum $Q$, Cauchy–Schwarz gives $s\ge\lceil L^2/Q\rceil-1$. The strict test $Q<L^2$ is equivalent to at least one interior survivor. On $(300,330)$ at $E=840$, the only pair is $317+523$. Its gaps are 17 and 13, so $Q=458<900$. At $E=842$ on this same clip, the two arms individually contain primes and have disjoint prime addresses. Across 2,940 short clips, 494 had no joint winner. [Anchored survival theorem](../../Goldbach/Research/PairedContinuation/Batch10CoalescenceTelescopeAndTrimmedH1Transfers.lean#L588)

Removing a live physical separator between gaps $d_1,d_2$ adds $2d_1d_2$ to $Q$. Every tile replay checked the sum of those gains against its final squared gap sum. Duplicate physical deletions spend zero. An arbitrary signed Burau word has a different energy recurrence. At $t=1$ the primorial stage includes replication by $q$, a braid contribution, and the merge contribution. The common-parameter Yang–Baxter rule exchanges the two length-three braid words. For the input $(1,1,1,1)$ at $t=1$, applying left then right gives $(2,1,-2,3)$ and right then left gives $(3,-2,1,2)$. The signed braid word therefore requires its own physical interpretation to infer occupancy. [Physical order invariance](../../Goldbach/Research/PairedContinuation/Batch10CoalescenceTelescopeAndTrimmedH1Transfers.lean#L451) · [Primorial energy recurrence](../../FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean#L467) · [Yang–Baxter law](../../FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean#L90)

## Scope and next proof target

The fixed pilot tile has an exact exhaustion example at $E=420!$. Every interior address $a$ divides $E$, and $E-a=a(E/a-1)$ has two factors greater than one. Thus a universal statement needs a moving or growing carrier or a choice of tiles. On such a carrier the next proof target is a sufficient lower bound on the actual credited intersections under successive source promotions, large enough to keep the balance positive on at least one eligible tile for each target.

## Reproduction

Run `python3 -B reproduce.py` in this directory. The script emits the deterministic JSON receipt. A second fresh execution can be checked with `python3 -B reproduce.py | cmp - receipt.json`. This audit reads the Lean declarations and exercises the arithmetic in Python. It does not rebuild Lean.
