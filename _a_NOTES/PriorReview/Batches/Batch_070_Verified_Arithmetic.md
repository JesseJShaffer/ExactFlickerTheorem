# Batch 070 — Aligned First-Owner Formalization and Exact Primorial Phase Transfer
**Date:** 2026-10-15  
**Project:** 5UP-MUR-Space / Track BC V70 / Track A factorial–primorial anchors / Track F Exact Species  
**Custody:** Read-only source evaluation; new source/code/evidence artifacts only; no kernel installation.

## Executive mathematical results

The new V70 staged Lean module defines the **source-aligned lower first-owner slots** by intersecting the pre-existing `v69LowerShieldSlot M z p` with repaired `v69ShieldedBiRoughShell M z` (`Q*`). The construction uses exact prime-owner divisibility, not a prerequisite decision that either endpoint is a Goldbach witness. Its proposed Lean theorem derives a Goldbach witness from a strict independently established bilateral capacity margin. The module has **3 definitions, 10 theorem declarations and no `sorry` or custom `axiom`**; **no local Lean build or receiving-host acceptance** occurred.

For physical M≥3 under the source-defined cube frontier and complete aligned first-owner coverage, the exact sector identity is:

```text
Q* = G + H + SP
B* = SP + SS
D* := Q* − H − B* = G − SS.
```

The staged Lean module proves inclusion `SP ⊆ aligned lower union` at the *proof-text* level and records the reverse composite-lower containment as an explicit parameter `hCover` for the exact B*=SP+SS theorem. Establishing and compiling `hCover` remains a named formalization task. Separately, the strict-margin-to-witness theorem does **not** require `hCover`: `|Q*| > H+B*` and `SP≤B*` suffice.

### New exact phase formula (fixed cutoff)

For z≥2, M>z, E=2M and P_z = ∏_{p≤z, p prime}p, define the admissible paired wheel residues A_z(E) by avoiding 0 and E modulo each p≤z. Let `Exc_z(E,M)` count prime lower endpoints p≤z that pass the mirrored upper proper screen. Then

```text
|A_z(E)| = ∏_{prime p≤z} [p−1 if p|E, else p−2]
Raw(M,z) = Σ_{a in A_z(E)} (floor((M−a)/P_z) − floor((T−1−a)/P_z)) + Exc_z(E,M)
T = max(3,z+1)
Raw(M+P_z,z) = Raw(M,z) + |A_z(2M)|.
```

The prime lower-endpoint exception is essential: `Pref_z(p)` permits p itself, even though p divides P_z; upper endpoints in this range are always >z. At a changed cutoff z′, the exact stage correction is `Δ=Raw(M+P_z,z)−Raw(M+P_z,z′)` and `Raw(M+P_z,z′)=Raw(M,z)+|A_z(2M)|−Δ`; Δ≥0 only for z′≥z. These are algebraic exact identities, not prime-density estimates.

### Finite validation, independent of all-target claims

* The earlier **4,998** midpoint records from Batch 069 were replayed without changing the CSV; each retains the exact signed D*=G−SS identity and a positive observed D*.
* **325** additional *selected*, nonconsecutive midpoints beyond 5,000 and through M=100,000 passed exact Q*/H/B*/G/SS consistency; minimum observed D* among this selected set was **80**, maximum **2102**; zero selected nonpositive cases.
* **490** exact primorial phase floor counts, **490** fixed-cutoff phase shifts, **490** signed stage corrections, **168** CRT paired-owner placements, and **14** factorial/primorial multiplier tests passed.
* A separate direct-modular secondary verifier, without using SPF, reconstructed Q*, H, and B* at **82** selected midpoints, inspecting **379,339** physical positions. Endpoint primality was used only after these capacity sets were determined to label G and SS.

At the individual stress target M=100,000 (E=200,000), `z=58`, `|Q*|=3,288`, `H=1,286`, `B*=956`, `G=1,417`, `SS=371`, and `D*=1,046`. This is a single exact finite configuration, not an estimate at infinity.

## Formal status and remaining closure

The installed main-chain I67 baseline, the source-reported V68 52/52 **staged** certificate, the uncompiled proposed V69A/B/C text, and the new **uncompiled V70** proof source are four separate statuses. V70 proposes no custom axioms; only the receiving host can establish whether every theorem elaborates and which kernel axioms the compiled theorems use.

The all-target arithmetic goal is a **new independently derived** absolute placement inequality `|Q*(M,z)| ≥ H(M,z,z)+B*(M,z)+1` at a legal cube cutoff z for every M≥3 (or an eventual theorem plus a finite base). Since D*=G−SS, replacing this with the identity G−SS≥1 without independently bounding the placed sectors would be circular. The primorial phase formula constructs exact sets, while the remaining work is an independent all-target inequality or an exact constructive obstruction argument.

## Source register
| Ref | Source | Surface | Locator | Role |
|---|---|---|---|---|
| S01 | TrackBC_V69AParabolaOmegaAndSquareHorizon-native.txt | Library | `file_00000000551881f5babbf63a908462a8` | Native omega, secant, square-root credit mask; source text, not a host receipt |
| S02 | TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt | Library | `file_00000000118c81fd9a38a48bc972bcce` | Repaired Q-star alignment, K, SP, H4 and exact conservation |
| S03 | TrackBC_V69CPrimeCofactorAndLowerShield.txt | Library | `file_00000000161c81f5b644877d2ac7b838` | Raw lower shield and cofactor slot interfaces; cubic lower-owner disjointness |
| S04 | V69 — Native Omega, Secant-Slope Chord & Bilateral Bi-Rough Closure Handoff.md | Library | `file_00000000ceb481f580656c3647b0878a` | V68 52/52 staged report and V69A-D proposed architecture, predecessor raw-shell wording |
| S05 | Batch_069_Verified_Arithmetic.md | Google Drive | [Open source](https://drive.google.com/file/d/1-kAxZDnHA22wh97gihS2ahPN7sB1BSsl/view) | Preceding independent 4998-midpoint aligned-first-owner ledger |
| S06 | Batch_068_Verified_Arithmetic.md | Google Drive | [Open source](https://drive.google.com/file/d/1R_a8-cP2Az-0GMtFb0kpjJVHiIqO2zJt/view) | Repaired Q-star finite arithmetic and source custody |
| S07 | 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md | Google Drive | [Open source](https://drive.google.com/file/d/1Tkn44ca98EgT9nycbnhd9SS21NuWuIN7/view) | Exact factorial reset and prime-derived period bridge |
| S08 | 5UP_Factorial_Primorial_Composite_Multiplier_Checkpoint_2026-10-02.md | Google Drive | [Open source](https://drive.google.com/file/d/1sdw8ry6h_1Ln-jws5hr5cixpWWhdApMx/view) | Gamma multiplier factorial/primorial relationship |
| S09 | 5UP_SpeciesBounds_Final_Arithmetic_Research_Report_2026-10-13.md | Google Drive | [Open source](https://drive.google.com/file/d/12amyG9SnTFhCwghP4Ck0FR6RUVKU6s-t/view) | Native finite species and physical carrier census |
| S10 | Native5iBERChain_B19_TrackF_Minimum_Product_Bounds_Native_Replacement_Handoff_2026-10-14.md | Google Drive | [Open source](https://drive.google.com/file/d/1bLv3nCkjfZ7wSQ-C_aBzWFM0swR4eUke/view) | Exact GPF/LPF product inequalities; source-reported existing V67 status |
| S11 | TrackBC_V70AlignedLowerOwnerCapacity.lean | New staged local source | `/mnt/data/TrackBC_V70AlignedLowerOwnerCapacity.lean` | New Lean module draft: 3 definitions, 10 theorem proofs; not compiled |
| S12 | _batch070_verify.py | New independent arithmetic source | `/mnt/data/_batch070_verify.py` | Exact SPF finite replay, prime residue formula, phase/anchor and CRT checks |
| S13 | _batch070_secondary.py | New independent arithmetic source | `/mnt/data/_batch070_secondary.py` | Independent trial-divisor, no SPF/endpoint oracle capacity construction |
| S14 | _batch070_results.json | New primary results | `/mnt/data/_batch070_results.json` | Finite result totals and regression parameters |
| S15 | _batch070_secondary_results.json | New secondary results | `/mnt/data/_batch070_secondary_results.json` | Independent validation ranges |
| S16 | _batch069_midpoint_ledger.csv | Earlier finite input | `/mnt/data/_batch069_midpoint_ledger.csv` | All 4998 preceding finite case counts, read only |

## Record class register
| Classification | Records |
|---|---:|
| Exact definition | 17 |
| Universal arithmetic identity | 24 |
| Proposed Lean interface | 13 |
| Conditional closure certificate | 8 |
| Independent finite arithmetic | 31 |
| Provenance / proof status | 7 |
| Explicit research objective | 6 |
| **Total** | **106** |

## Numbered source-indexed arithmetic records

### PR-070-001 — Physical midpoint coordinates
**Classification:** Exact definition
**Statement:** L=M−R, U=M+R; on the odd physical carrier L is odd, 3≤L≤M≤U, and L+U=2M.
**Hypotheses / scope:** M≥3; R∈v56PhysicalOffsets M
**Arithmetic derivation / reported evidence:** Direct definition with retained reflection.
**Method / project relationship:** Common cardinality universe
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-002 — Adaptive cubic prime cutoff
**Classification:** Exact definition
**Statement:** z(M)=⌊∛(2M−3)⌋, with z³≤2M−3<(z+1)³.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Integer cube-root floor.
**Method / project relationship:** Exactly two-factor depth under proper prefix screens
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-003 — Proper-divisor prefix predicate
**Classification:** Exact definition
**Statement:** Pref_z(n) means no prime p≤z satisfies p<n and p|n.
**Hypotheses / scope:** n≥2, z≥0
**Arithmetic derivation / reported evidence:** Properness retains the endpoint n=p as prime.
**Method / project relationship:** Distinguish prime-boundary exceptions from wheel residues
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-004 — Raw bilateral bi-rough carrier
**Classification:** Exact definition
**Statement:** Raw(M,z) is the physical L collection satisfying Pref_z(L) and Pref_z(2M−L).
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Both endpoint screens; no endpoint primality oracle.
**Method / project relationship:** Underlying wheel and exact species
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-005 — Square-active upper owner
**Classification:** Exact definition
**Statement:** q>z prime, q²≤U, q|U determines a candidate upper obstruction row.
**Hypotheses / scope:** U≥3
**Arithmetic derivation / reported evidence:** Prime owner/semiprime factor shell.
**Method / project relationship:** V68/V69 H upper ray
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-006 — Upper resonance alignment
**Classification:** Exact definition
**Statement:** For each square-active upper owner q dividing E, require L=q.
**Hypotheses / scope:** M≥3, L+U=E
**Arithmetic derivation / reported evidence:** V69 repaired target-divisor localization.
**Method / project relationship:** Excludes resonant SS false shield rows
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-007 — Repaired shielded shell Q-star
**Classification:** Exact definition
**Statement:** Q*(M,z)={L∈Raw: upper resonance aligned}.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Filter of raw shell.
**Method / project relationship:** Correct carrier rather than original unguarded bi-rough shell
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-008 — Raw-shell remainder K
**Classification:** Exact definition
**Statement:** K=Raw\Q*.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Exact complement relative to Raw.
**Method / project relationship:** Resonant omitted SS correction
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-009 — Native upper budget H
**Classification:** Exact definition
**Statement:** H is the sum of V69 q-shield slot cardinalities, with one square-active owner per upper composite on the cube frontier.
**Hypotheses / scope:** v68CubeFrontier M z for owner uniqueness
**Arithmetic derivation / reported evidence:** Source V69C cofactor and V69B shield identities.
**Method / project relationship:** Capacity, not raw density estimate
**Source:** S03 — TrackBC_V69CPrimeCofactorAndLowerShield.txt

### PR-070-010 — Unaligned lower budget B
**Classification:** Exact definition
**Statement:** B sums V69LowerShieldSlot(M,z,p) over z<p≤M.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Source q/LPF lower composite sieve.
**Method / project relationship:** May include raw-shell rows removed from Q-star
**Source:** S03 — TrackBC_V69CPrimeCofactorAndLowerShield.txt

### PR-070-011 — Aligned lower fiber
**Classification:** Exact definition
**Statement:** V70Slot(M,z,p)=v69LowerShieldSlot(M,z,p)∩Q*(M,z).
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Finite intersection; no endpoint-primality filter in construction.
**Method / project relationship:** Correct new lower-owner coordinate
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-012 — Aligned lower union
**Classification:** Exact definition
**Statement:** V70Union(M,z)=⋃_{z<p≤M}V70Slot(M,z,p).
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Finite biUnion of source-generated p-owner slots.
**Method / project relationship:** Canonical first-owner population
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-013 — Aligned lower budget B-star
**Classification:** Exact definition
**Statement:** B*(M,z)=Σ_{z<p≤M}|V70Slot(M,z,p)|.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Summed finite owner-slot cardinalities.
**Method / project relationship:** Refined lower capacity
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-014 — SP classified sector
**Classification:** Exact definition
**Statement:** SP={L∈Raw: lower composite and upper prime}.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Classification only; not capacity-definition prerequisite.
**Method / project relationship:** Lower-only complement loss
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-015 — SS classified sector
**Classification:** Exact definition
**Statement:** SS={L∈Q*: both endpoints composite}.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Exact physical four-factor sector.
**Method / project relationship:** Bilinear owner-capacity obstruction
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-016 — Signed aligned margin
**Classification:** Exact definition
**Statement:** D*=|Q*|−H−B* as an integer-valued difference.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Numerator is exact nonoracular finite cardinality expression.
**Method / project relationship:** Positive D* is a witness-floor certificate
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-017 — Primorial wheel phase
**Classification:** Exact definition
**Statement:** P_z=∏_{p≤z}p and A_z(E)={a mod P_z: a≠0 and a≠E mod p for all p≤z}.
**Hypotheses / scope:** z≥2; E even
**Arithmetic derivation / reported evidence:** CRT residue set, with one or two excluded classes per prime.
**Method / project relationship:** Fixed-cutoff exact wave/phase carrier
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-018 — Bilateral partition identity
**Classification:** Universal arithmetic identity
**Statement:** |Raw|=|Q*|+|K|.
**Hypotheses / scope:** All finite physical carriers
**Arithmetic derivation / reported evidence:** Q* and K partition Raw by the alignment predicate.
**Method / project relationship:** Exact correction, no omitted resonant rows
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-019 — Q-star conservation
**Classification:** Universal arithmetic identity
**Statement:** |Q*|=G+H+|SP|.
**Hypotheses / scope:** M≥3 and v68CubeFrontier(M,z)
**Arithmetic derivation / reported evidence:** V69B source theorem uses unique upper owner and complete sector partition.
**Method / project relationship:** Primary compensated witness ledger
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-020 — Aligned lower-owner count
**Classification:** Universal arithmetic identity
**Statement:** B*=|SP|+|SS|.
**Hypotheses / scope:** M≥3 and cube frontier; complete aligned first-owner fiber coverage
**Arithmetic derivation / reported evidence:** Composite-L in Q* has a unique square-active p>z, p∤E; fibers partition SP∪SS.
**Method / project relationship:** Exact capacity count, not density
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-021 — Refined signed witness identity
**Classification:** Universal arithmetic identity
**Statement:** D*=G−|SS| in ℤ.
**Hypotheses / scope:** Same cube and aligned lower-sector identities
**Arithmetic derivation / reported evidence:** Subtract H and SP+SS from Q*=G+H+SP.
**Method / project relationship:** V70 strict-margin target
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-022 — Aligned slots are raw slots
**Classification:** Universal arithmetic identity
**Statement:** V70Slot(M,z,p) ⊆ v69LowerShieldSlot(M,z,p).
**Hypotheses / scope:** All M,z,p
**Arithmetic derivation / reported evidence:** Intersection inclusion.
**Method / project relationship:** Immediate Lean capacity monotonicity
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-023 — Aligned budget decreases
**Classification:** Universal arithmetic identity
**Statement:** B*(M,z)≤B(M,z).
**Hypotheses / scope:** All M,z
**Arithmetic derivation / reported evidence:** Sum termwise smaller cardinalities.
**Method / project relationship:** Refinement improves the raw lower bound
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-024 — SP retained by alignment
**Classification:** Universal arithmetic identity
**Statement:** SP⊆Q*.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** A prime U has no square-active proper divisor; upper guard is vacuous.
**Method / project relationship:** Non-oracular capacity contains every SP row
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-025 — SP included in aligned union
**Classification:** Universal arithmetic identity
**Statement:** SP⊆V70Union(M,z).
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Source V69C SP⊆raw lower union, plus SP⊆Q*; intersect fibers.
**Method / project relationship:** Lean proof included in V70
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-026 — SP lower budget bound
**Classification:** Universal arithmetic identity
**Statement:** |SP|≤B*.
**Hypotheses / scope:** M≥3
**Arithmetic derivation / reported evidence:** Cardinality monotonicity and union-cardinality ≤ sum of fiber cards.
**Method / project relationship:** Conditional Goldbach strict-margin proof
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-027 — Upper semiprime owner uniqueness
**Classification:** Universal arithmetic identity
**Statement:** On the cube frontier every screened composite U equals qk with z<q≤k prime; square-active q is unique.
**Hypotheses / scope:** U< (z+1)^3, Pref_z(U)
**Arithmetic derivation / reported evidence:** A composite with ≥3 prime factors all >z exceeds the strict cube bound.
**Method / project relationship:** Exact Track BC cubic owner ledger
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-028 — Lower semiprime owner uniqueness
**Classification:** Universal arithmetic identity
**Statement:** On the lower cubic frontier a screened composite L=pℓ has a unique least/square-active owner p with z<p≤ℓ prime.
**Hypotheses / scope:** L≤M<(z+1)^3 and Pref_z(L)
**Arithmetic derivation / reported evidence:** Same factor depth argument, unique smallest factor.
**Method / project relationship:** Exact first-owner B-star, no overlap estimate
**Source:** S03 — TrackBC_V69CPrimeCofactorAndLowerShield.txt

### PR-070-029 — SS upper owner nonresonance
**Classification:** Universal arithmetic identity
**Statement:** Every SS row in Q* has q∤E for its square-active least upper owner q.
**Hypotheses / scope:** M≥3, v68CubeFrontier(M,z)
**Arithmetic derivation / reported evidence:** If q|E, alignment forces L=q, contradicting L composite.
**Method / project relationship:** Resonant SS omitted in K
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-030 — SP lower owner nonresonance
**Classification:** Universal arithmetic identity
**Statement:** Every SP row has p=minFac(L)∤E.
**Hypotheses / scope:** M≥3, L composite, U prime, L≤U
**Arithmetic derivation / reported evidence:** p|E and p|L imply p|U; then U=p while L≥p²>p, impossible.
**Method / project relationship:** V69C source nonresonance theorem
**Source:** S03 — TrackBC_V69CPrimeCofactorAndLowerShield.txt

### PR-070-031 — SS lower owner nonresonance
**Classification:** Universal arithmetic identity
**Statement:** Every SS row in Q* has p=minFac(L)∤E.
**Hypotheses / scope:** M≥3, lower/upper ordered semiprimes, cube frontier
**Arithmetic derivation / reported evidence:** If p|E, then p|U=qk. If p=q, upper resonance rejects L>p; if p=k, U=qp≥L=pℓ implies q≥ℓ≥p, forcing q=p; also rejected.
**Method / project relationship:** Completes aligned lower-owner coverage arithmetic
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-032 — Distinct first owners in SS
**Classification:** Universal arithmetic identity
**Statement:** For any SS row in Q*, its lower p and upper q owners satisfy p≠q.
**Hypotheses / scope:** Cube frontier, alignment
**Arithmetic derivation / reported evidence:** If p=q, p divides L and U and hence E, contradicting owner nonresonance.
**Method / project relationship:** Disjoint upper/lower CRT ray moduli
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-033 — Ordered H4 semiprime equation
**Classification:** Universal arithmetic identity
**Statement:** Each SS row admits L=pℓ, U=qk with primes z<p≤ℓ, z<q≤k and pℓ+qk=E.
**Hypotheses / scope:** Cube frontier, both endpoints composite
**Arithmetic derivation / reported evidence:** Unique least factor on both endpoints and reflection L+U=E.
**Method / project relationship:** V69B four-factor exact species
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-034 — CRT paired owner phase
**Classification:** Universal arithmetic identity
**Statement:** For different primes p,q and fixed E, there is exactly one L mod pq with L≡0 mod p and L≡E mod q.
**Hypotheses / scope:** p≠q primes
**Arithmetic derivation / reported evidence:** Chinese remainder theorem, coprimality of p and q.
**Method / project relationship:** Placed p/q obstruction waves
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-035 — CRT admissible residue population
**Classification:** Universal arithmetic identity
**Statement:** |A_z(E)|=∏_{p≤z,p prime}(p−1 if p|E else p−2).
**Hypotheses / scope:** z≥2; E even
**Arithmetic derivation / reported evidence:** CRT independent residues: remove 0 and E mod p, or only 0 when they coincide.
**Method / project relationship:** Exact wheel species without probability
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-036 — CRT floor class count
**Classification:** Universal arithmetic identity
**Statement:** For P>0, count of n in [T,M] with n≡a mod P is ⌊(M−a)/P⌋−⌊(T−1−a)/P⌋.
**Hypotheses / scope:** Integers T≤M and residue 0≤a<P
**Arithmetic derivation / reported evidence:** Count n=a+kP using integer floor division.
**Method / project relationship:** Finite phase placement exact in short windows
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-037 — Prime-endpoint exception
**Classification:** Universal arithmetic identity
**Statement:** Raw(M,z) includes L=p≤z prime exactly when gcd(E−p,P_z)=1 (provided E−p>z).
**Hypotheses / scope:** M>z≥2, E=2M
**Arithmetic derivation / reported evidence:** Proper-divisor screen exempts p itself, while upper U>z has no exemption.
**Method / project relationship:** Required correction to naive wheel count
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-038 — Exact raw primorial phase decomposition
**Classification:** Universal arithmetic identity
**Statement:** Raw(M,z)=Σ_{a∈A_z(E)} #{L∈[max(3,z+1),M]:L≡a mod P_z}+#{p≤z prime:3≤p≤M and gcd(E−p,P_z)=1}.
**Hypotheses / scope:** M>z≥2, E=2M
**Arithmetic derivation / reported evidence:** Interior wheel modulo P_z plus small-prime-L properness exceptions.
**Method / project relationship:** Oracle-free exact source cardinality
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-039 — Fixed-cutoff primorial phase transfer
**Classification:** Universal arithmetic identity
**Statement:** |Raw(M+P_z,z)|=|Raw(M,z)|+|A_z(2M)|.
**Hypotheses / scope:** M>z≥2, fixed z, E=2M
**Arithmetic derivation / reported evidence:** Each old L retains all modulo-p screenings when U gains 2P_z; one complete new P_z interval contributes every admissible residue once.
**Method / project relationship:** Deterministic period increment and wave ledger
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-040 — Adaptive cutoff compensation
**Classification:** Universal arithmetic identity
**Statement:** Raw(M+P_z,z′)=Raw(M,z)+|A_z(2M)|−Δ where Δ=Raw(M+P_z,z)−Raw(M+P_z,z′).
**Hypotheses / scope:** M>z≥2; any z′; Δ signed
**Arithmetic derivation / reported evidence:** Apply fixed-z period transport then replace z by z′ exactly; Δ≥0 when z′≥z.
**Method / project relationship:** Explicit frontier change; avoids assuming one fixed cube cutoff indefinitely
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-041 — Factorial/primorial multiplier
**Classification:** Universal arithmetic identity
**Statement:** n!=P_n Γ_n with Γ_n=∏_{2≤c≤n,c composite}c.
**Hypotheses / scope:** n≥2
**Arithmetic derivation / reported evidence:** Separate prime and composite factors of factorial.
**Method / project relationship:** Factorial anchors as magnified primorial waves
**Source:** S08 — 5UP_Factorial_Primorial_Composite_Multiplier_Checkpoint_2026-10-02.md

### PR-070-042 — v70AlignedLowerShieldSlot
**Classification:** Proposed Lean interface
**Statement:** Aligned source intersection for each lower first-owner p
**Hypotheses / scope:** Source draft only; imports proposed V69C; no host receipt
**Arithmetic derivation / reported evidence:** Term declared in TrackBC_V70AlignedLowerOwnerCapacity.lean; no sorry or custom axiom.
**Method / project relationship:** Staged new capacity definition
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-043 — v70AlignedLowerShieldUnion
**Classification:** Proposed Lean interface
**Statement:** Finite union of aligned p-owner source fibers
**Hypotheses / scope:** Source draft only; imports proposed V69C; no host receipt
**Arithmetic derivation / reported evidence:** Term declared in TrackBC_V70AlignedLowerOwnerCapacity.lean; no sorry or custom axiom.
**Method / project relationship:** Staged new capacity definition
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-044 — v70AlignedLowerShieldBudget
**Classification:** Proposed Lean interface
**Statement:** Sum of cardinalities over aligned source fibers
**Hypotheses / scope:** Source draft only; imports proposed V69C; no host receipt
**Arithmetic derivation / reported evidence:** Term declared in TrackBC_V70AlignedLowerOwnerCapacity.lean; no sorry or custom axiom.
**Method / project relationship:** Staged new capacity definition
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-045 — v70_alignedSlot_subset_raw
**Classification:** Proposed Lean interface
**Statement:** Aligned first-owner slot is included in the old raw lower shield
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-046 — v70_alignedBudget_le_rawBudget
**Classification:** Proposed Lean interface
**Statement:** Aligned budget is bounded by old raw budget
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-047 — v70_sp_subset_alignedUnion
**Classification:** Proposed Lean interface
**Statement:** Every SP pure lower loss row occurs in aligned lower-owner union
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-048 — v70_sp_card_le_alignedBudget
**Classification:** Proposed Lean interface
**Statement:** SP cardinality is bounded by aligned lower budget
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-049 — v70_alignedSlot_disjoint
**Classification:** Proposed Lean interface
**Statement:** Aligned lower-owner fibers are disjoint on lower cube frontier
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-050 — v70_alignedUnion_card_eq_budget
**Classification:** Proposed Lean interface
**Statement:** Aligned lower-owner union cardinality equals aligned budget on lower cube frontier
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-051 — v70_alignedUnion_subset_compositeLower
**Classification:** Proposed Lean interface
**Statement:** Aligned lower-owner union rows have composite lower endpoint
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-052 — v70_alignedBudget_eq_compositeLower_of_cover
**Classification:** Proposed Lean interface
**Statement:** Under named coverage hypothesis, aligned budget equals composite-lower Q-star population
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-053 — v70_aligned_credit_signed_identity_of_cover
**Classification:** Proposed Lean interface
**Statement:** Under named coverage hypothesis, exactly compensated V68 source credit identity
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-054 — v70_goldbach_nonempty_of_strict_aligned_margin
**Classification:** Proposed Lean interface
**Statement:** Under cube frontier and explicit strict Q-star margin, Goldbach witness exists
**Hypotheses / scope:** Source draft only; external V69 imports must compile; hypotheses appear in signature
**Arithmetic derivation / reported evidence:** Proof script included, no placeholders; no new compiled/accepted status claimed.
**Method / project relationship:** Mechanically checkable stage target
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-055 — Strict bilateral certificate
**Classification:** Conditional closure certificate
**Statement:** If H+B*<|Q*|, then G≥1 and hence a Goldbach pair exists.
**Hypotheses / scope:** M≥3, cube frontier, V69 exact Q-star conservation, SP≤B*
**Arithmetic derivation / reported evidence:** |Q*|=G+H+SP, and SP≤B*; strictness forces G>0.
**Method / project relationship:** Lean theorem staged in V70
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-056 — Quantified all-target sufficiency
**Classification:** Conditional closure certificate
**Statement:** If for every M≥3 there exists a cube-frontier z with |Q*(M,z)|≥H+B*+1, then every even E≥6 has an odd prime pair.
**Hypotheses / scope:** ∀M≥3, quantified strict arithmetic certificates
**Arithmetic derivation / reported evidence:** Apply strict bilateral certificate pointwise; E=4 is 2+2.
**Method / project relationship:** Explicit all-target independent premise
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-057 — Positive witness-floor margin
**Classification:** Conditional closure certificate
**Statement:** If H+B*+w≤|Q*| for w≥1, then G≥w.
**Hypotheses / scope:** M≥3, cube frontier, w integer
**Arithmetic derivation / reported evidence:** Exact Q-star conservation plus SP≤B* gives w≤G.
**Method / project relationship:** Non-relative absolute floor certificate
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-058 — V70 coverage closure
**Classification:** Conditional closure certificate
**Statement:** If every composite-L Q-star row lies in the aligned lower-owner union, B* equals |SP|+|SS|.
**Hypotheses / scope:** M≥3, cube frontier, hCover
**Arithmetic derivation / reported evidence:** Unique lower owner makes aligned slot sum disjoint; V69B composite-L partition.
**Method / project relationship:** Explicit Lean hCover gate to discharge
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-059 — Signed-margin witness reserve
**Classification:** Conditional closure certificate
**Statement:** If D*≥w≥1 and aligned sector identity holds, then G= D*+SS≥w+SS.
**Hypotheses / scope:** Cube frontier, hCover and strict integer margin
**Arithmetic derivation / reported evidence:** Rearrange exact D*=G−SS identity.
**Method / project relationship:** Separates witnessed floor from bilinear obstruction SS
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-060 — Wheel-based numerical certificate
**Classification:** Conditional closure certificate
**Statement:** If the exact wheel + endpoint boundary floor count for Raw, minus K,H,B* is ≥1, then a Goldbach witness exists.
**Hypotheses / scope:** M>z≥2, cube frontier, exact placed owner counts
**Arithmetic derivation / reported evidence:** Q*=Raw−K and strict bilateral certificate, no probabilistic averaging.
**Method / project relationship:** Absolute CRT source-to-witness gate
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-061 — Primorial stage-corrected transfer
**Classification:** Conditional closure certificate
**Statement:** A lower bound for the fixed-z gain |A_z(E)| together with an upper bound for new-stage strike Δ yields a lower bound on the adaptive Raw carrier gain.
**Hypotheses / scope:** z′≥z and M>z
**Arithmetic derivation / reported evidence:** Exact adaptive stage-transfer conservation with Δ≥0.
**Method / project relationship:** Placement-sensitive wave radius source floor
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-062 — Eventual plus finite gate
**Classification:** Conditional closure certificate
**Statement:** If all M<M0 are checked by exact arithmetic and every M≥M0 has a strict V70 capacity margin, Goldbach holds for every E≥6.
**Hypotheses / scope:** Explicit finite table and universal large-M inequalities
**Arithmetic derivation / reported evidence:** Partition ℕ by threshold M0.
**Method / project relationship:** Finite atlas joins genuinely universal placement proof
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-063 — Prior all-target midpoint replay
**Classification:** Independent finite arithmetic
**Statement:** 4,998 midpoints from M=3..5000 retain positive aligned margins and exact G−SS decomposition.
**Hypotheses / scope:** Batch069 complete finite ledger, E=6..10000
**Arithmetic derivation / reported evidence:** Read-only per-midpoint rows independently validate exact signed equation.
**Method / project relationship:** Existing bounded certificate reused
**Source:** S16 — _batch069_midpoint_ledger.csv

### PR-070-064 — Prior complete physical census
**Classification:** Independent finite arithmetic
**Statement:** 6,247,500 physical odd-pair positions were covered in Batch069.
**Hypotheses / scope:** M=3..5000
**Arithmetic derivation / reported evidence:** Σ floor((M−1)/2) with midpoint-parity endpoint.
**Method / project relationship:** Reference finite population
**Source:** S16 — _batch069_midpoint_ledger.csv

### PR-070-065 — New selected midpoint scan
**Classification:** Independent finite arithmetic
**Statement:** 325 selected midpoints strictly beyond 5000 (through 100000) had positive D*.
**Hypotheses / scope:** Selected stress set, not a continuous interval
**Arithmetic derivation / reported evidence:** Integer SPF row enumeration with direct ownership identities.
**Method / project relationship:** Additional finite horizon
**Source:** S12 — _batch070_verify.py

### PR-070-066 — New stress-window minimum margin
**Classification:** Independent finite arithmetic
**Statement:** Minimum D* among the 325 later selected midpoints = 80.
**Hypotheses / scope:** Exact selected finite stress set
**Arithmetic derivation / reported evidence:** Minimum over enumerated margins, no large-range interpolation.
**Method / project relationship:** Positive finite certificate
**Source:** S14 — _batch070_results.json

### PR-070-067 — New stress-window maximum margin
**Classification:** Independent finite arithmetic
**Statement:** Maximum D* among the selected later midpoints = 2102.
**Hypotheses / scope:** Selected late midpoints
**Arithmetic derivation / reported evidence:** Maximum over enumerated margins.
**Method / project relationship:** Bounded diagnostic
**Source:** S14 — _batch070_results.json

### PR-070-068 — Primary extended sample count
**Classification:** Independent finite arithmetic
**Statement:** 331 selected midpoints processed by the complete V70 owner-sector scanner.
**Hypotheses / scope:** Selected M up to 100000, including six prior-range regressions
**Arithmetic derivation / reported evidence:** Full direct SPF enumeration, no asymptotics.
**Method / project relationship:** Coverage metadata
**Source:** S12 — _batch070_verify.py

### PR-070-069 — SS owner nonresonance finite instances
**Classification:** Independent finite arithmetic
**Statement:** 39,529 SS placements verified with distinct, nonresonant first owners.
**Hypotheses / scope:** 331 selected midpoint windows
**Arithmetic derivation / reported evidence:** Each SS owner p/q satisfies p≠q, p∤E, q∤E.
**Method / project relationship:** Phase CRT disjointness regression
**Source:** S12 — _batch070_verify.py

### PR-070-070 — Wheel floor population tests
**Classification:** Independent finite arithmetic
**Statement:** 490 exact primorial phase counts matched raw bilateral sieve enumeration.
**Hypotheses / scope:** z∈{2,3,5,7,11}, 98 midpoint windows for each
**Arithmetic derivation / reported evidence:** CRT admissible residue count + floor formula + endpoint exception.
**Method / project relationship:** Exact source set formula
**Source:** S12 — _batch070_verify.py

### PR-070-071 — Prime-boundary correction totals
**Classification:** Independent finite arithmetic
**Statement:** 473 prime-L boundary exceptions counted across 490 wheel tests.
**Hypotheses / scope:** Selected wheel tests
**Arithmetic derivation / reported evidence:** Explicit p≤z properness exceptions included.
**Method / project relationship:** Corrects naive gcd-only wheel count
**Source:** S14 — _batch070_results.json

### PR-070-072 — Fixed-z primorial shifts
**Classification:** Independent finite arithmetic
**Statement:** 490 primorial M→M+P shifts matched gain |A_z(E)| exactly.
**Hypotheses / scope:** z∈{2,3,5,7,11}, M selected 20..5000
**Arithmetic derivation / reported evidence:** Direct new/old Raw comparison and CRT formula.
**Method / project relationship:** Exact wave shift
**Source:** S12 — _batch070_verify.py

### PR-070-073 — Adaptive cube-cutoff correction
**Classification:** Independent finite arithmetic
**Statement:** 490 stage-change corrections reconstructed adaptive Raw exactly.
**Hypotheses / scope:** Selected 490 phase shifts
**Arithmetic derivation / reported evidence:** Signed Δ exact, Δ≥0 only when z′≥z.
**Method / project relationship:** Protects against improper fixed-phase extrapolation
**Source:** S12 — _batch070_verify.py

### PR-070-074 — Paired CRT p/q placement
**Classification:** Independent finite arithmetic
**Statement:** 168 coprime paired-owner CRT systems had exactly one phase modulo pq.
**Hypotheses / scope:** p,q∈{5,7,11,13,17,19,23}, p≠q, four even E
**Arithmetic derivation / reported evidence:** Exhaustive modulo-pq residues.
**Method / project relationship:** Exact first-owner collision placement
**Source:** S12 — _batch070_verify.py

### PR-070-075 — Factorial multiplier regressions
**Classification:** Independent finite arithmetic
**Statement:** 14 factorial/primorial Γ_n relationships checked for n=2..15.
**Hypotheses / scope:** Finite anchor orders n=2..15
**Arithmetic derivation / reported evidence:** Exact products and five residual shifts each divisor d≤n.
**Method / project relationship:** Anchor phase bridge
**Source:** S12 — _batch070_verify.py

### PR-070-076 — Independent secondary midpoint set
**Classification:** Independent finite arithmetic
**Statement:** 82 selected midpoints checked with trial-generated primes and no SPF.
**Hypotheses / scope:** M between 25 and 22000 inclusive, deterministic sample
**Arithmetic derivation / reported evidence:** Separate direct modular p/q owner lists and source screens.
**Method / project relationship:** Secondary independent validation
**Source:** S13 — _batch070_secondary.py

### PR-070-077 — Independent secondary physical positions
**Classification:** Independent finite arithmetic
**Statement:** 379,339 physical positions independently checked for nonoracular Q*/H/B* membership.
**Hypotheses / scope:** 82 selected midpoints, M≤22000
**Arithmetic derivation / reported evidence:** Trial modulo screening; trial primality used only for outcomes.
**Method / project relationship:** Capacity-definition independence test
**Source:** S13 — _batch070_secondary.py

### PR-070-078 — M=25 resonant diagonal
**Classification:** Independent finite arithmetic
**Statement:** M=25,z=3,L=U=25 is in Raw but omitted from Q* by q=5|E and L≠q.
**Hypotheses / scope:** E=50, physical diagonal
**Arithmetic derivation / reported evidence:** Explicit composite resonance conflict.
**Method / project relationship:** Confirms alignment repair
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-079 — High-midpoint stress record M=5001
**Classification:** Independent finite arithmetic
**Statement:** M=5001, E=10002, z=21: |Q*|=396, H=136, B*=89, G=197, |SS|=26, D*=171.
**Hypotheses / scope:** One exact selected midpoint M=5001
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-080 — High-midpoint stress record M=5002
**Classification:** Independent finite arithmetic
**Statement:** M=5002, E=10004, z=21: |Q*|=184, H=64, B*=31, G=99, |SS|=10, D*=89.
**Hypotheses / scope:** One exact selected midpoint M=5002
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-081 — High-midpoint stress record M=6666
**Classification:** Independent finite arithmetic
**Statement:** M=6666, E=13332, z=23: |Q*|=525, H=181, B*=113, G=270, |SS|=39, D*=231.
**Hypotheses / scope:** One exact selected midpoint M=6666
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-082 — High-midpoint stress record M=10000
**Classification:** Independent finite arithmetic
**Statement:** M=10000, E=20000, z=27: |Q*|=477, H=171, B*=120, G=231, |SS|=45, D*=186.
**Hypotheses / scope:** One exact selected midpoint M=10000
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-083 — High-midpoint stress record M=20000
**Classification:** Independent finite arithmetic
**Statement:** M=20000, E=40000, z=34: |Q*|=831, H=299, B*=217, G=389, |SS|=74, D*=315.
**Hypotheses / scope:** One exact selected midpoint M=20000
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-084 — High-midpoint stress record M=50000
**Classification:** Independent finite arithmetic
**Statement:** M=50000, E=100000, z=46: |Q*|=1787, H=666, B*=479, G=810, |SS|=168, D*=642.
**Hypotheses / scope:** One exact selected midpoint M=50000
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-085 — High-midpoint stress record M=100000
**Classification:** Independent finite arithmetic
**Statement:** M=100000, E=200000, z=58: |Q*|=3288, H=1286, B*=956, G=1417, |SS|=371, D*=1046.
**Hypotheses / scope:** One exact selected midpoint M=100000
**Arithmetic derivation / reported evidence:** Integer enumeration independently confirms Q*−H−B*=G−SS; positivity finite.
**Method / project relationship:** Location-specific arithmetic regression
**Source:** S14 — _batch070_results.json

### PR-070-086 — Primorial wheel cutoff z=2
**Classification:** Independent finite arithmetic
**Statement:** P_z=2 with prime moduli [2]; exact raw-phase and shift identity verified in 98 windows.
**Hypotheses / scope:** z=2, 98 selected midpoints
**Arithmetic derivation / reported evidence:** CRT wheel residues plus small-prime endpoint correction; exact floor counts.
**Method / project relationship:** Fixed small modular-wave audit
**Source:** S14 — _batch070_results.json

### PR-070-087 — Primorial wheel cutoff z=3
**Classification:** Independent finite arithmetic
**Statement:** P_z=6 with prime moduli [2, 3]; exact raw-phase and shift identity verified in 98 windows.
**Hypotheses / scope:** z=3, 98 selected midpoints
**Arithmetic derivation / reported evidence:** CRT wheel residues plus small-prime endpoint correction; exact floor counts.
**Method / project relationship:** Fixed small modular-wave audit
**Source:** S14 — _batch070_results.json

### PR-070-088 — Primorial wheel cutoff z=5
**Classification:** Independent finite arithmetic
**Statement:** P_z=30 with prime moduli [2, 3, 5]; exact raw-phase and shift identity verified in 98 windows.
**Hypotheses / scope:** z=5, 98 selected midpoints
**Arithmetic derivation / reported evidence:** CRT wheel residues plus small-prime endpoint correction; exact floor counts.
**Method / project relationship:** Fixed small modular-wave audit
**Source:** S14 — _batch070_results.json

### PR-070-089 — Primorial wheel cutoff z=7
**Classification:** Independent finite arithmetic
**Statement:** P_z=210 with prime moduli [2, 3, 5, 7]; exact raw-phase and shift identity verified in 98 windows.
**Hypotheses / scope:** z=7, 98 selected midpoints
**Arithmetic derivation / reported evidence:** CRT wheel residues plus small-prime endpoint correction; exact floor counts.
**Method / project relationship:** Fixed small modular-wave audit
**Source:** S14 — _batch070_results.json

### PR-070-090 — Primorial wheel cutoff z=11
**Classification:** Independent finite arithmetic
**Statement:** P_z=2310 with prime moduli [2, 3, 5, 7, 11]; exact raw-phase and shift identity verified in 98 windows.
**Hypotheses / scope:** z=11, 98 selected midpoints
**Arithmetic derivation / reported evidence:** CRT wheel residues plus small-prime endpoint correction; exact floor counts.
**Method / project relationship:** Fixed small modular-wave audit
**Source:** S14 — _batch070_results.json

### PR-070-091 — Factorial anchor order n=2
**Classification:** Independent finite arithmetic
**Statement:** 2!= 2 = P_n 2 × Γ_n 1.
**Hypotheses / scope:** Finite anchor n=2
**Arithmetic derivation / reported evidence:** Direct integer multiplication; congruence shifts tested.
**Method / project relationship:** Small anchor control
**Source:** S14 — _batch070_results.json

### PR-070-092 — Factorial anchor order n=3
**Classification:** Independent finite arithmetic
**Statement:** 3!= 6 = P_n 6 × Γ_n 1.
**Hypotheses / scope:** Finite anchor n=3
**Arithmetic derivation / reported evidence:** Direct integer multiplication; congruence shifts tested.
**Method / project relationship:** Small anchor control
**Source:** S14 — _batch070_results.json

### PR-070-093 — Factorial anchor order n=5
**Classification:** Independent finite arithmetic
**Statement:** 5!= 120 = P_n 30 × Γ_n 4.
**Hypotheses / scope:** Finite anchor n=5
**Arithmetic derivation / reported evidence:** Direct integer multiplication; congruence shifts tested.
**Method / project relationship:** Small anchor control
**Source:** S14 — _batch070_results.json

### PR-070-094 — Installed I67 predecessor
**Classification:** Provenance / proof status
**Statement:** I67 source report provides reported main-chain base; not a V70 receipt.
**Hypotheses / scope:** Installed preceding project checkpoint
**Arithmetic derivation / reported evidence:** V69 handoff separates host I67 from staged V68.
**Method / project relationship:** Compilation status boundary
**Source:** S04 — V69 — Native Omega, Secant-Slope Chord & Bilateral Bi-Rough Closure Handoff.md

### PR-070-095 — Staged V68 prerequisite
**Classification:** Provenance / proof status
**Statement:** V68 5 modules/52 theorem audits are reported staged in the V69 handoff.
**Hypotheses / scope:** Source-reported receiving-host stages
**Arithmetic derivation / reported evidence:** No new run performed in Batch070.
**Method / project relationship:** Do not imply installed status
**Source:** S04 — V69 — Native Omega, Secant-Slope Chord & Bilateral Bi-Rough Closure Handoff.md

### PR-070-096 — V69B Q-star repaired source
**Classification:** Provenance / proof status
**Statement:** V69B defines Q*, K, exact cubic conservation in proposed Lean source text.
**Hypotheses / scope:** Library source snapshot
**Arithmetic derivation / reported evidence:** No fresh Lean build or axiom report obtained.
**Method / project relationship:** Source-level mathematical interface
**Source:** S02 — TrackBC_V69BShieldedBiRoughAndH4Bilinear.txt

### PR-070-097 — V69C lower-owner source
**Classification:** Provenance / proof status
**Statement:** V69C defines raw lower shield and proves source-level SP cover/disjointness interface.
**Hypotheses / scope:** Library proposed source text
**Arithmetic derivation / reported evidence:** Does not include refined aligned B*.
**Method / project relationship:** Correct provenance of new construction
**Source:** S03 — TrackBC_V69CPrimeCofactorAndLowerShield.txt

### PR-070-098 — V70 receiving-host state
**Classification:** Provenance / proof status
**Statement:** The new V70 Lean text has 3 noncomputable definitions and 10 theorem declarations; no sorry/custom axioms.
**Hypotheses / scope:** Staged standalone source, uncompiled
**Arithmetic derivation / reported evidence:** No Lean or lake executable in present container; proof acceptance remains unverified.
**Method / project relationship:** Installation handoff
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-099 — Dual verifier separation
**Classification:** Provenance / proof status
**Statement:** Primary SPF scanner and secondary direct-trial scanner are independent implementations.
**Hypotheses / scope:** Finite local audit only
**Arithmetic derivation / reported evidence:** Primary and secondary source files, exact run metadata and JSON outputs preserved.
**Method / project relationship:** Secondary validation requirement
**Source:** S12 — _batch070_verify.py

### PR-070-100 — Research data integrity
**Classification:** Provenance / proof status
**Statement:** All original Drive and Library sources read only. New V70 artifacts are separately versioned.
**Hypotheses / scope:** All Batch070 operations
**Arithmetic derivation / reported evidence:** No source modules installed/modified.
**Method / project relationship:** Source custody
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-101 — Discharge complete aligned lower-owner coverage
**Classification:** Explicit research objective
**Statement:** Prove every composite lower endpoint in Q* belongs to the V70 aligned first-owner union, via unique semiprime factors and target-divisor nonresonance.
**Hypotheses / scope:** M≥3 and cube frontier
**Arithmetic derivation / reported evidence:** Use z<p≤√L, p∤E for all composite L in Q*.
**Method / project relationship:** Critical Lean hCover bridge
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-102 — Receive V70 Lean in registered kernel
**Classification:** Explicit research objective
**Statement:** Stage V69B/C dependencies and compile V70 on receiving host; audit exact theorem statements and allowed kernel axioms.
**Hypotheses / scope:** I67/V68 environment, local build under resource cap
**Arithmetic derivation / reported evidence:** No installation before complete staging and axiom output verification.
**Method / project relationship:** Formal proof acceptance
**Source:** S11 — TrackBC_V70AlignedLowerOwnerCapacity.lean

### PR-070-103 — Formalize CRT wheel and prime boundary
**Classification:** Explicit research objective
**Statement:** Prove Raw wheel floor-sum equality including L=p≤z exception in Lean.
**Hypotheses / scope:** M>z≥2 and primorial P_z
**Arithmetic derivation / reported evidence:** Use finite residue CRT and interval count.
**Method / project relationship:** Exact source lower-bound engine
**Source:** S07 — 5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md

### PR-070-104 — Formalize fixed-z and adaptive shift
**Classification:** Explicit research objective
**Statement:** Prove Raw(M+P_z,z)=Raw(M,z)+|A_z(E)| and derive exact new-prime-stage correction at dynamic z(M).
**Hypotheses / scope:** All M>z≥2; stage-change z′ monotone as relevant
**Arithmetic derivation / reported evidence:** Finite bijection of retained L and new phase residues.
**Method / project relationship:** Placement-sensitive source transportation
**Source:** S08 — 5UP_Factorial_Primorial_Composite_Multiplier_Checkpoint_2026-10-02.md

### PR-070-105 — Derive strict all-target capacity inequality
**Classification:** Explicit research objective
**Statement:** Find independent floor/capacity estimates guaranteeing |Q*|≥H+B*+1 uniformly, or identify a valid finite limit.
**Hypotheses / scope:** All M≥3 beyond any validated finite base
**Arithmetic derivation / reported evidence:** Exact phase-aware arithmetic required, no pre-counting G or assumed density ratios.
**Method / project relationship:** Remaining Goldbach closure obligation
**Source:** S05 — Batch_069_Verified_Arithmetic.md

### PR-070-106 — Align ordered-factor CRT owner fibers
**Classification:** Explicit research objective
**Statement:** Connect distinct nonresonant SS owners to paired CRT residue phases and native Exact Species GPF/LPF cosets without multiplying unplaced incidences.
**Hypotheses / scope:** Cube frontier, physical L≤U, placed p/q
**Arithmetic derivation / reported evidence:** Use unique owner-factor slots and signed compensation.
**Method / project relationship:** Track C/F/BC synthesis
**Source:** S10 — Native5iBERChain_B19_TrackF_Minimum_Product_Bounds_Native_Replacement_Handoff_2026-10-14.md

## Reproducibility and proof boundaries

Run `python3 /mnt/data/_batch070_verify.py` and `python3 /mnt/data/_batch070_secondary.py` on an ordinary Python installation with the previously archived `_batch069_midpoint_ledger.csv`. The programs use standard-library exact integers, deterministic samples, and include assertion-based independent replays. The V70 `.lean` file is provided for receiving-host staging and `lake env lean` validation only; it must not be described as installed before a successful receiving-host build and `#print axioms` audit.

Original project sources and prior batch archives were not edited. The source roster captures the native handoff as project research evidence without turning a proposed inequality into an unconditional theorem.
