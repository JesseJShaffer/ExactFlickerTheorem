# 5UP–MUR–Space | Living Goldbach Countercase Theorem Registry — R001

**Phase I: mathematical foundation of the countercase.** Revision `R001` is a **new immutable snapshot** of a living registry. Subsequent R002, R003, ... add independently audited deltas and new snapshots; originals are never overwritten.

**Research order:** countercase mathematics → operations → sets and relationships → final arithmetic/Lean Set definitions. The later three stages are explicitly queued and do not masquerade as completed in R001.

**Registry SHA-256:** `2f4f8bc4ea6b1850dd17658515d1884ea6b0219372ae442309ffa02663512926`  
**Previous rebase architectural registry SHA-256:** `d6dc3fd4080d6e4b5a823609361b363faa678ff81a54e72b3a9c0d1b0006078a`  
**Entries:** 20 mathematical/conditional/status-bound statements; 8 stage-locked future work items.  
**Lean status:** No new Lean compilation this revision. V71 C10 staged host accepted, C11 not host accepted. KernelReview C7 is static source review only.

## 1. Mathematical foundation: countercase first

For `M≥3`, `E=2M` and `R_M={R:0≤R≤M−3, R≡M−1 (mod 2)}`, the native odd physical endpoints are `L=M−R` and `U=M+R`. The ordinary prime-pair countercase is defined independently of any capacity model:

\[\operatorname{Countercase}(E)\iff\neg\exists\,p,q\text{ primes},\ p+q=E.\]

The exact foundation is

\[\operatorname{Countercase}(2M)\iff\mathcal G_M=\varnothing\iff\mathcal B_M=\mathcal R_M.\]

The physical `E=4` base case is `2+2`; it is *not* incorporated into the odd `M≥3` carrier by changing definitions.

### Registry theorem records

#### GBC-MATH-0001 — Even-target countercase predicate

**Classification:** `DEFINITION` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** Countercase(E) :⇔ for all p,q∈ℕ, if Prime(p) and Prime(q) then p+q ≠ E.

**Reason / proof obligation:** A countercase is defined solely as the negation of prime-pair existence; not by an estimated capacity.

**Dependencies:** none.  **Sources:** `PR-SYN1`, `V71-C9`.

#### GBC-MATH-0002 — Canonical odd physical radius domain

**Classification:** `DEFINITION` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** R_M={R∈ℕ | R≤M−3 and R≡M−1 (mod 2)}; L_R=M−R; U_R=M+R.

**Reason / proof obligation:** The parity condition ensures both endpoints are odd; R≥0 and R≤M−3 ensure endpoints≥3.

**Dependencies:** none.  **Sources:** `PR-SYN1`, `PR-V69`, `KR-C7`.

#### GBC-MATH-0003 — Midpoint sum and physical parity

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** For R∈R_M: L_R+U_R=2M, 3≤L_R≤M≤U_R≤2M−3; L_R and U_R are odd.

**Reason / proof obligation:** Substitute L_R=M−R and U_R=M+R, then use radius bound and parity.

**Dependencies:** `GBC-MATH-0002`.  **Sources:** `PR-SYN1`, `PR-V69`.

#### GBC-MATH-0004 — Odd prime-pair physical bijection

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** {R∈R_M | Prime(L_R)∧Prime(U_R)} ↔ {(p,q) | Prime(p)∧Prime(q)∧3≤p≤q∧p+q=E}.

**Reason / proof obligation:** Forward sends R to (M−R,M+R); reverse maps ordered pair to R=M−p; parity and bounds follow from odd primes.

**Dependencies:** `GBC-MATH-0002`, `GBC-MATH-0003`.  **Sources:** `PR-SYN1`, `PR-V69`, `V71-C9`.

#### GBC-MATH-0005 — Physical witness and blocked partition

**Classification:** `DEFINITION` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** G_M={R∈R_M | Prime(L_R)∧Prime(U_R)}; B_M={R∈R_M | ¬(Prime(L_R)∧Prime(U_R))}.

**Reason / proof obligation:** Both sets explicitly use proper physical endpoints; source-prime/self-zero is not a composite obstruction.

**Dependencies:** `GBC-MATH-0002`, `GBC-MATH-0003`.  **Sources:** `PR-SYN1`, `PR-SYN2`.

#### GBC-MATH-0006 — Perfect Anti-Shield is witness emptiness

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** G_M=∅ ⇔ B_M=R_M ⇔ ∀R∈R_M, ¬(Prime(L_R)∧Prime(U_R)).

**Reason / proof obligation:** The blocked family is exactly the complement of the witness family within R_M.

**Dependencies:** `GBC-MATH-0005`.  **Sources:** `PR-SYN1`, `PR-SYN3`, `PR-V69`.

#### GBC-MATH-0007 — Countercase iff physical total blocking

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** Countercase(2M) ⇔ G_M=∅ ⇔ B_M=R_M.

**Reason / proof obligation:** Apply the odd-pair bijection, noting any prime pair of E≥6 must be odd: a pair with 2 implies the other is even ≥4 and not prime.

**Dependencies:** `GBC-MATH-0001`, `GBC-MATH-0004`, `GBC-MATH-0006`.  **Sources:** `V71-C9`, `PR-SYN1`.

#### GBC-MATH-0008 — Physical partition cardinal balance

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** |G_M|+|B_M|=|R_M|; |R_M|=floor((M−1)/2).

**Reason / proof obligation:** G and B are a disjoint finite partition; count the parity-constrained integers from 0 to M−3.

**Dependencies:** `GBC-MATH-0002`, `GBC-MATH-0005`.  **Sources:** `PR-SYN1`, `PR-V69`.

#### GBC-MATH-0009 — Strict physical capacity equivalence

**Classification:** `UNIVERSAL_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** |B_M|<|R_M| ⇔ |G_M|>0 ⇔ ¬Countercase(2M).

**Reason / proof obligation:** Use finite disjoint partition cardinality, plus countercase-to-witness equivalence.

**Dependencies:** `GBC-MATH-0007`, `GBC-MATH-0008`.  **Sources:** `PR-SYN1`, `PR-SYN2`.

#### GBC-MATH-0010 — Countercase excludes strict obstruction budget

**Classification:** `UNIVERSAL_CONDITIONAL` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** M ∈ ℕ, M≥3, E=2M (therefore E≥6 and even); 4=2+2 separately.

**Statement:** If B_M⊆C⊆R_M and |C|<|R_M|, then ¬Countercase(2M).

**Reason / proof obligation:** Inclusion gives |B_M|≤|C|; the strict budget and theorem GBC-MATH-0009 imply a witness. C must be independently defined.

**Dependencies:** `GBC-MATH-0009`.  **Sources:** `PR-SYN3`, `KR-C4`.

#### GBC-MATH-0011 — Base even target four

**Classification:** `FINITE_BASE_EXACT` · **Status:** `DERIVED_ELEMENTARY`.

**Domain:** E=4; M=2 is outside odd physical M≥3 domain.

**Statement:** 4=2+2 with Prime(2), so ¬Countercase(4).

**Reason / proof obligation:** Direct base case; do not enlarge the M≥3 odd radius carrier by fiat.

**Dependencies:** `GBC-MATH-0001`.  **Sources:** `V71-C9`, `PR-SYN1`.

#### GBC-MATH-0012 — Global countercase exclusion equivalence

**Classification:** `UNIVERSAL_CONDITIONAL` · **Status:** `DERIVED_LOGICAL_EQUIVALENCE`.

**Domain:** Every even E≥4.

**Statement:** (∀E≥4, Even(E)→¬Countercase(E)) ⇔ (∀E≥4, Even(E)→∃ prime p,q, p+q=E).

**Reason / proof obligation:** Expand the definition of Countercase under classical logic. This is an exact logical equivalence, not a proof of the premise.

**Dependencies:** `GBC-MATH-0001`, `GBC-MATH-0011`.  **Sources:** `V71-C9`, `PR-SYN3`.

#### GBC-MATH-0013 — Native V56 witness equivalence

**Classification:** `SOURCE_REPORTED_LEAN` · **Status:** `SOURCE_REPORTED_EXISTING; ADAPTER_NOT_COMPILED`.

**Domain:** M≥3; native UnitProgression/paired radius conventions.

**Statement:** The native Goldbach witness set is extensionally equivalent to the physical prime-pair radius set with the appropriate endpoint correspondence.

**Reason / proof obligation:** Check actual native radius/source conversion and theorem types before importing. Do not identify the Lean sets by guessed names.

**Dependencies:** `GBC-MATH-0004`, `GBC-MATH-0005`.  **Sources:** `PR-V69`, `KR-C7`, `V71-C9`.

**Native correspondence (verify signatures before Lean import):** `UnitProgression.goldbachSet`, `V56 physical witness offsets`, `TrackA_RestrictedFrame_v0_3_1`.

#### GBC-MATH-0014 — Source/tail physical obstruction balance

**Classification:** `SOURCE_REPORTED_LEAN` · **Status:** `SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING`.

**Domain:** M≥3, legal native cutoff z and same physical carrier.

**Statement:** G(M)+T(M,z)=S(M,z) with S=|v65cBaseSafe M z|, T=|v65cTailLoss M z|, G=|UnitProgression.goldbachSet M|.

**Reason / proof obligation:** Native L1 relation reported in the ProjectReview V69 audit; equality depends on exact same-carrier definitions.

**Dependencies:** `GBC-MATH-0013`.  **Sources:** `PR-V69`, `PR-SYN3`.

**Native correspondence (verify signatures before Lean import):** `v65cBaseSafe`, `v65cTailLoss`, `UnitProgression.goldbachSet`.

#### GBC-MATH-0015 — Prefix owner-mass balance

**Classification:** `SOURCE_REPORTED_LEAN` · **Status:** `STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN`.

**Domain:** M≥3 and legal processed odd-prime cutoff z; native TrackA prefix.

**Statement:** remainingOwnerMass M z + |goldbachSet M| = prefixReserve M z.

**Reason / proof obligation:** The source defines prefix reserve independently as a proper prime-filter survivor count and assigns unique first owners; strictness is not automatic.

**Dependencies:** `GBC-MATH-0013`.  **Sources:** `KR-C1`.

**Native correspondence (verify signatures before Lean import):** `TrackA_ExactPrefixOwnerLedger_v0_1_1.remainingOwnerMass`, `TrackA_ExactPrefixOwnerLedger_v0_1_1.prefixReserve`.

#### GBC-MATH-0016 — Native prefix strict-gap witness condition

**Classification:** `UNIVERSAL_CONDITIONAL` · **Status:** `STATIC_KERNEL_SOURCE_AUDITED; NEW_BUILD_NOT_RUN`.

**Domain:** M≥3, native proper-prefix definitions and legal cutoff z.

**Statement:** remainingOwnerMass M z < prefixReserve M z ⇔ |goldbachSet M|>0.

**Reason / proof obligation:** Rearrange GBC-MATH-0015 in natural-number cardinal arithmetic, keeping the underlying proof sources and same frame.

**Dependencies:** `GBC-MATH-0015`.  **Sources:** `KR-C1`, `KR-C7`.

**Native correspondence (verify signatures before Lean import):** `ownerMass_lt_prefix_iff_pp_pos`, `TrackA_ExactPrefixOwnerLedger_v0_1_1`.

#### GBC-MATH-0017 — Bilateral Q-star compensation ledger

**Classification:** `SOURCE_REPORTED_LEAN` · **Status:** `SOURCE_REPORTED_NATIVE; PINNED_REPLAY_PENDING`.

**Domain:** Legal V69/V70 cubically constrained midpoint/cutoff; coherent physical owner layers.

**Statement:** G(M)+H(M,z)+B*(M,z)=|Q*(M,z)|+J(M,z).

**Reason / proof obligation:** Exact bilateral source/first-owner/SS-credit accounting is reported from V69 sources. Do not substitute B111 collision counts for J without an explicit bridge.

**Dependencies:** `GBC-MATH-0013`.  **Sources:** `PR-V69`, `PR-SYN3`.

**Native correspondence (verify signatures before Lean import):** `V69B/C bilateral ledger`, `Q*`, `J SS intersection credit`.

#### GBC-MATH-0018 — Bilateral independent strict-margin certificate

**Classification:** `UNIVERSAL_CONDITIONAL` · **Status:** `CONDITIONAL_MATHEMATICAL_THEOREM; UNIFORM_PREMISE_OPEN`.

**Domain:** Legal V69/V70 same midpoint/cutoff; independent bounds q_floor,j_floor,b_cap.

**Statement:** If q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 then G(M)≥1.

**Reason / proof obligation:** Apply GBC-MATH-0017 and integer inequalities. The certificate floors/caps must not depend circularly on knowing a witness.

**Dependencies:** `GBC-MATH-0017`.  **Sources:** `PR-V69`, `V71-C10`.

**Native correspondence (verify signatures before Lean import):** `v69_absolute_goldbach_floor_of_bilateral_credit`, `V71 C10 native residue caps`, `V71 C11 planned carrier/credit floors`.

#### GBC-MATH-0019 — Exact signed target-advance conservation

**Classification:** `SOURCE_REPORTED_LEAN` · **Status:** `TRACKF_REGISTERED; TRACKA_STATIC_SOURCE_AUDITED`.

**Domain:** Finite physical row-index frames; next target E+2; valid frame transport.

**Statement:** |New|+|Lost|=|Old|+|Gained|+|Entrants| where transported populations and entrants are defined explicitly.

**Reason / proof obligation:** Existing Track F ESR6 and TrackA SignedTargetAdvance finite-set accounts use signed equalities; do not assume witnessed gains dominate without independent certificates.

**Dependencies:** `GBC-MATH-0004`.  **Sources:** `PR-SYN2`, `KR-C7`, `PR-INTAKE`.

**Native correspondence (verify signatures before Lean import):** `TrackF_ES_SignedPhysicalContinuance`, `TrackA_SignedTargetAdvance_v0_4_2.card_signed_advance`.

#### GBC-MATH-0020 — Countercase uniform exclusion remains open

**Classification:** `OPEN_PROOF_OBLIGATION` · **Status:** `OPEN_NOT_PROVED`.

**Domain:** Every M≥3.

**Statement:** Construct an independent, unconditional argument that |G_M|>0 (equivalently B_M≠R_M) for all M≥3.

**Reason / proof obligation:** Neither exact decomposition nor a finite census supplies this universal strict inequality. Candidate routes: native Wave/Prefix/Flicker transfer, signed physical target advance, independent V71 carrier floor and credit.

**Dependencies:** `GBC-MATH-0007`, `GBC-MATH-0009`, `GBC-MATH-0010`, `GBC-MATH-0018`, `GBC-MATH-0019`.  **Sources:** `PR-SYN3`, `PR-V69`, `PR-REBASE`, `V71-C10`.

## 2. Existing exact capacity ledgers are separate coordinate systems

The source/tail ledger `G+T=S`, the source prefix `remainingOwnerMass+G=prefixReserve`, and the bilateral ledger `G+H+B*=|Q*|+J` are **not** termwise interchangeable. Each has different carriers/credits. Future bridge theorems must provide explicit injections, partitions or bijections.

The B101–B118 CRT, physical-fiber and semiprime credits belong to a later relationships phase. R001 archives their source references but does not assert unproved set equality to native `J` or `B*`.

## 3. Living KernelReview cross-reference

| Review stream | Latest observed | Boundary |
|---|---|---|
| KernelReview | S02-08C7; 220/541 paths; Track A 63/145; Exact Prefix 14/14 | Source hash/declaration review, no fresh Lean build |
| V71 | C10 ProofFix1, 168 core + 4 consumer reports | Isolated host accepted, not installed |
| Next V71 | C11 raw carrier / resonant SS / credit floor plan | Planned, not accepted |
| R-series Native Grid/Wave | Rebase draft v1 | staged, uncompiled |

**Refresh rule:** At the start of each R-series batch, re-list `KernelReview` and the current dated `LedgerLog`; compare pinned source file IDs, declared theorem signatures, and actual host receipts. New review work is proposed for inclusion, not silently adopted.

## 4. Stage-locked work queue

| Queue ID | Future stage | Object | Status |
|---|---|---|---|
| `GBC-OP-0001` | OPERATIONS | Full modular signature grid and four directional transitions | `QUEUED_R002` |
| `GBC-OP-0002` | OPERATIONS | Factorial anchor, primorial quotient/residual WaveSet, Prefix admissibility | `QUEUED_R002` |
| `GBC-OP-0003` | OPERATIONS | N→N+1 support refinement and next-prime phase/first-owner transitions | `QUEUED_R002` |
| `GBC-OP-0004` | OPERATIONS | MUR reflection, signed shear, paired first-owner selection | `QUEUED_R002` |
| `GBC-REL-0001` | SETS_AND_RELATIONSHIPS | Equate mathematical witness/blocked/first-owner/Raw/Q*/J carriers with native Lean types via explicit bijections | `QUEUED_R003` |
| `GBC-REL-0002` | SETS_AND_RELATIONSHIPS | Map B101–B118 CRT, collision, and species populations to native physical carriers with boundaries and exceptions | `QUEUED_R003` |
| `GBC-FINAL-0001` | FINAL_ARITHMETIC_AND_SET_DEFINITIONS | Exact V71 midpoint/even countercase sets, membership and set-emptiness theorem | `QUEUED_R004` |
| `GBC-FINAL-0002` | FINAL_ARITHMETIC_AND_SET_DEFINITIONS | Lean package of independent all-even exclusion or certified counterexample; no open positivity assumption | `BLOCKED_ON_NEW_MATHEMATICS` |

## 5. Source references and evidence classes

| Source ID | Title | Evidence boundary | Link |
|---|---|---|---|
| `PR-SYN1` | ProjectReview 001–025 synthesis | derived secondary archive | [Drive](https://drive.google.com/file/d/1uv9PGj1o3HA7FwWgJkyDXvic9LBtCQaW/view) |
| `PR-SYN2` | ProjectReview 026–050 synthesis | derived secondary archive | [Drive](https://drive.google.com/file/d/1q630km_3eKWgOdLLPq7Ks2Q--TPCt-jk/view) |
| `PR-SYN3` | ProjectReview 051–075 synthesis | derived secondary archive | [Drive](https://drive.google.com/file/d/1FZnlYfT40IpZA_D0s7ic6yEmh3JDZ6s0/view) |
| `PR-V69` | ProjectReview V69 final closure review | read-only historical source text | [Drive](https://drive.google.com/file/d/14AzyTvzc7TYjAKgoMewCIp_b7t3HsqqO/view) |
| `PR-B111` | ProjectReview B111 physical edge census | finite arithmetic and universal identities | [Drive](https://drive.google.com/file/d/1WGY2bqAdIWefFlfb2DcF8HmnHZc9bS3X/view) |
| `PR-B118` | ProjectReview B118 theorem register | not host-compiled | [Drive](https://drive.google.com/file/d/1FEjb_WXk7CKcFrwKPSRZq5LeIW-2H5am/view) |
| `PR-REBASE` | Native Grid/Wave rebase checkpoint | uncompiled draft | [Drive](https://drive.google.com/file/d/1YycNvJuvOrugOM6DexLMGDfuqRQ04HVK/view) |
| `PR-INVENTORY` | LedgerLog original 467-source inventory | snapshot Oct 13 only | [Drive](https://drive.google.com/file/d/14mYOZCSoPLVFsV_CaBtsrxP-Zijm_RAa/view) |
| `PR-INTAKE` | LedgerLog post-manifest additional-source intake | 43 additional source IDs | [Drive](https://drive.google.com/file/d/1wpaLnqpvo8wwVBT2dly78hV0eYUgC3iV/view) |
| `PR-LL2` | LedgerLog2 missed-source audit | 94 curated source occurrences | [Drive](https://drive.google.com/file/d/1p7bR-4iq4tKMSgtrstDP2SqboBkMQ66J/view) |
| `KR-C1` | KernelReview S02-08C1 exact prefix and flicker | source-byte-audited; no new Lean compilation | [Drive](https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view) |
| `KR-C4` | KernelReview S02-08C4 physical capacity closure | source-byte-audited; no new Lean compilation | [Drive](https://drive.google.com/file/d/1XKTjQwMN0-NqXJoTJpF6_AXo7unONAGV/view) |
| `KR-C5` | KernelReview S02-08C5 primorial population and transfer | source-byte-audited; no new Lean compilation | [Drive](https://drive.google.com/file/d/1wdgoCSX2BcMKqxVWauwn1nVABAyyRrBx/view) |
| `KR-C6` | KernelReview S02-08C6 primorial signatures/species | source-byte-audited; no new Lean compilation | [Drive](https://drive.google.com/file/d/1W5uz0uWsD7IdfFobNvUQ4IL4A81avvUl/view) |
| `KR-C7` | KernelReview S02-08C7 restricted frame and signed advance | source-byte-audited; no new Lean compilation | [Drive](https://drive.google.com/file/d/1OF5INYOPIXzfVMUJrKQ8mtyTe0-720Rh/view) |
| `V71-C9` | V71 C9 even-target countercase source handoff | original report says awaiting host, later C10 parent establishes C9 accepted | [Drive](https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view) |
| `V71-C10` | V71 C10 host acceptance and C11 plan | C10 isolated host accepted 168 core 4 consumer, not installed | [Drive](https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view) |
| `WV-REF` | Full Modular Wave reference | arithmetic source definition | [Drive](https://drive.google.com/file/d/1UilCCiqmJx_RbFDhhMs7P8JDO3dvMuG7/view) |
| `WV-FLICKER` | Exact segment Flicker formulation | exact identities with conditional closure | [Drive](https://drive.google.com/file/d/12oSnec2mkpJekEZb2GyQcB-fQ26Tr0iE/view) |
| `WV-NEXTPRIME` | Next-prime cycle and multi-prime return | finite next-prime cycle acceptance distinct from Lean | [Drive](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view) |

## 6. Mandatory cross-reference procedure before each revision

1. Read the prior `Registry_Rxxx.json` and validate its SHA-256 against its published delta.
2. Re-check every dependency and look for a prior equivalent theorem ID **before** adding anything.
3. Refresh `KernelReview`, V71 host receipts, and unfinished `LedgerLog` contributions; classify each as source-audited, staged, accepted or installed.
4. Confirm mathematical domain, endpoint parity, source-prime exception, physical carrier, and cutoffs of all proposed additions.
5. Append new IDs and a machine-readable delta; do not mutate historical statements or previously accepted evidence.
6. Validate with independent mathematics when universal facts are new, pin generated hashes, publish a versioned MD/JSON pair and ZIP of reproduction scripts.

## 7. Next checkpoint gate — R002

Take `GBC-OP-0001` through `GBC-OP-0004`, and construct their exact operations on the **existing** theorem foundation. Do not introduce final `Set` APIs until stage IV after an independent relationships bridge. Record every reused Lean declaration and any missing adapters; avoid project-added axioms.

### Explicit closure-status boundary

`GBC-MATH-0020` remains open. Exact countercase definitions, balance identities, and source-reported kernel declarations do not establish nonexistence of a Goldbach countercase without a genuinely independent strict bound.
