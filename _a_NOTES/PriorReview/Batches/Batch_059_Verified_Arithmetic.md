# 5UP-MUR-Space — Batch 059 Verified Arithmetic Ledger

**Batch:** 059 — post-manifest Track F Exact Species and ESR1–ESR6 theorem extraction.
**Source basis:** October 13–14, 2026 LedgerLog; primary final registered-kernel report S01, accepted stages S02–S06 and deployment summary S07.
**Documentation convention:** affirmative source-preserving theorem statements, exact domain/hypotheses, formal source status, independent finite validation labelled by method. The accepted kernel evidence is source-reported; executable formal declarations and proofs are transcribed directly from S01 Appendix A.
**Archive relationship:** Batch 058 Track BC and physical capacity ledger, then Batch 059 Track F accepted species, capacity and signed continuation.

## Source register

| ID | LedgerLog date | Source file | Bytes | Google Drive source |
|---|---|---|---:|---|
| S01 | 2026-10-14 | `5UP_TrackF_ESR1-ESR6_Final_Research_and_Kernel_Report_2026-10-14.md` | 201,715 | [Source](https://drive.google.com/file/d/15K-2DhSaUubmS8lOIt9fsUr-kJ4NOeeB/view) |
| S02 | 2026-10-13 | `5UP_TrackF_ESR6_Registered_Kernel_Acceptance_2026-10-13.md` | 21,497 | [Source](https://drive.google.com/file/d/1prcN5N0Sc3C1p4FSvZ1mNpFqO_XvExVh/view) |
| S03 | 2026-10-13 | `5UP_TrackF_ESR5_Accepted_Arithmetic_Record_2026-10-13.md` | 28,273 | [Source](https://drive.google.com/file/d/1uq0IOH3lG3P6QY3mVqX7ud-ZdWpVfwTb/view) |
| S04 | 2026-10-13 | `5UP_TrackF_ESR4_Accepted_Arithmetic_Record_2026-10-13.md` | 36,268 | [Source](https://drive.google.com/file/d/1OyK-63pOSCvd-Q7ReS4UBzls4ttu_FKc/view) |
| S05 | 2026-10-13 | `5UP_TrackF_ESR3_Accepted_Arithmetic_Record_2026-10-13.md` | 46,568 | [Source](https://drive.google.com/file/d/1R7rIeiFf56y8v1MotEc_Sd_bBXhq496k/view) |
| S06 | 2026-10-13 | `5UP_TrackF_ESR2_Accepted_Arithmetic_Record_2026-10-13.md` | 37,189 | [Source](https://drive.google.com/file/d/130BEcluwb-sm83uvyEPDv7kLqu7S1HXZ/view) |
| S07 | 2026-10-14 | `5UP_TrackF_ESR6_KernelDeploy_v1_0_0_README.md` | 4,690 | [Source](https://drive.google.com/file/d/1g31eO_OCYX4jHR31rKM-xyH78GPddYaC/view) |

**Registered source files:** 7. **Total source bytes:** 376,200. The large S01 report alone contains the exact registry and complete accepted Lean source for all seven modules.

## Accepted report inventory and precise scope

| Module | Stage | Public accepted theorem reports | Primary source location |
|---|---|---:|---|
| `ESR1` | ESR1 | 49 | S01 §12; Appendix A.1 |
| `ESR2-A` | ESR2-A | 28 | S01 §12; Appendix A.2 |
| `ESR2-B` | ESR2-B | 17 | S01 §12; Appendix A.3 |
| `ESR3` | ESR3 | 61 | S01 §12; Appendix A.4 |
| `ESR4` | ESR4 | 48 | S01 §12; Appendix A.5 |
| `ESR5` | ESR5 | 28 | S01 §12; Appendix A.6 |
| `ESR6` | ESR6 | 29 | S01 §12; Appendix A.7 |
| **Total** | **ESR1–ESR6** | **260** | S01 §12 and Appendix A |

ESR2-A additionally uses two source-internal auxiliary proof lemmas: `prod_uniform_powers`, `exponent_le_two_pow`. The public theorem-report inventory contains 260 declarations. The fixed `primorial_30_depth_collision` arithmetic theorem retains its named exact integers; other source-parameterized results apply across their explicit Lean hypotheses. Registered receiving-host foundation reports use `propext`, `Classical.choice` and `Quot.sound`, as recorded by S01 and S02.

## Source-integrity arithmetic audit

The S01 Appendix A embedded Lean code fences were recovered as UTF-8 bytes with their terminal line feeds and compared by SHA-256 against the advertised accepted-module digests. The exact byte comparisons and remaining reconciliation tasks are as follows:

| Stage | Advertised accepted source SHA-256 | Recomputed UTF-8 fenced-source SHA-256 | Byte comparison |
|---|---|---|---|
| ESR1 | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | Match |
| ESR2-A | `14d32c1e76675d3b847086695b625d5de773489f9b3364a3132b1f2a88c81e30` | `2212dda66fbd5313399f1eefcad615cced9e2c6df7a5b5cbd470ea022052ed2a` | Reconciliation listed |
| ESR2-B | `0c5e223c70cf620e42b547c326e90b58fe1406f5c077e00f50adca9969cb322d` | `160165ef3db982c62e4cc09c4564e3798e163db777eae4cdb839be6c07e68350` | Reconciliation listed |
| ESR3 | `b580534d8dccfbdcb92be706216574eaa361649101059f66461122940bf93a43` | `b580534d8dccfbdcb92be706216574eaa361649101059f66461122940bf93a43` | Match |
| ESR4 | `0c88108fe16312d8f5e2a05c0d824dbe7b879e774d9e2b42b1db326d68e5f36a` | `0c88108fe16312d8f5e2a05c0d824dbe7b879e774d9e2b42b1db326d68e5f36a` | Match |
| ESR5 | `30eb699e713c3a71ee37e847a4ffd791f46a6d71cbd09826f04d0b01e22d4c84` | `30eb699e713c3a71ee37e847a4ffd791f46a6d71cbd09826f04d0b01e22d4c84` | Match |
| ESR6 | `812a729ce478df67dfb3b1e283d6574fce991a56b197ed917b1de6b5a09ed40b` | `812a729ce478df67dfb3b1e283d6574fce991a56b197ed917b1de6b5a09ed40b` | Match |

**Custody interpretation:** Five embedded module texts reproduce their advertised digest exactly. The two ESR2 embedded texts have the recomputed hashes shown above; the separately reported receiving-host acceptance and the S06 theorem inventory remain identified by their original host receipts. This source-level byte comparison supplies a reproducible reconciliation task for ESR2-A and ESR2-B against the primary accepted module archives.

## Independent finite audit register

- Independently enumerated native factor profiles: **2,999** integer inputs.
- Independently checked reflected source-preserving transport equations: **108,500** physical-radius/advance configurations.
- Independently checked signed finite-set exchange: **846** reproducible input configurations.
- Source-reported finite ESR1–ESR6 campaigns have their original exact bounds and populations in the numbered records below.

## Classification totals

| Classification | Records |
|---|---:|
| Source-reported accepted Lean theorem — universal under displayed hypotheses | 259 |
| Source-reported accepted Lean theorem — fixed exact certificate | 1 |
| Universal exact arithmetic / conditional identity | 17 |
| Source-reported formal validation / source-integrity check | 9 |
| Source-reported bounded exact arithmetic | 12 |
| Independently checked bounded arithmetic | 2 |
| **Total** | **300** |

## Numbered mathematical records

#### PR-059-001 — ESR1 — `mem_cutBoundaries`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_cutBoundaries {m x : ℕ} {cuts : Finset ℕ} (hx : x < m + 1) :
    (⟨x, hx⟩ : Fin (m + 1)) ∈ (cutBoundaries m cuts).boundaries ↔
      x = 0 ∨ x = m ∨ x ∈ cuts
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp [cutBoundaries]`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 1); S01 Appendix A.1

#### PR-059-002 — ESR1 — `cut_boundaries_image`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem cut_boundaries_image {m : ℕ} {cuts : Finset ℕ}
    (hcuts : cuts ⊆ Finset.Ico 1 m) :
    (cutBoundaries m cuts).boundaries.image (fun i : Fin (m + 1) => (i : ℕ)) =
      insert 0 (insert m cuts)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext x constructor`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 2); S01 Appendix A.1

#### PR-059-003 — ESR1 — `encode_decodeCuts`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem encode_decodeCuts {m : ℕ} {cuts : Finset ℕ}
    (hcuts : cuts ⊆ Finset.Ico 1 m) : encodeCuts (decodeCuts m cuts) = cuts
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hzero : 0 ∉ cuts := by intro h; have := Finset.mem_Ico.mp (hcuts h); omega`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 3); S01 Appendix A.1

#### PR-059-004 — ESR1 — `encodeCuts_subset`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem encodeCuts_subset {m : ℕ} (c : Composition m) :
    encodeCuts c ⊆ Finset.Ico 1 m
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro x hx obtain ⟨hxm, hx0⟩ := Finset.mem_erase.mp hx`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 4); S01 Appendix A.1

#### PR-059-005 — ESR1 — `decode_encodeCuts`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem decode_encodeCuts {m : ℕ} (c : Composition m) :
    decodeCuts m (encodeCuts c) = c
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hbound : cutBoundaries m (encodeCuts c) = c.toCompositionAsSet := by apply CompositionAsSet.ext`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 5); S01 Appendix A.1

#### PR-059-006 — ESR1 — `decodeCuts_length`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem decodeCuts_length {m : ℕ} {cuts : Finset ℕ}
    (hm : 0 < m) (hcuts : cuts ⊆ Finset.Ico 1 m) :
    (decodeCuts m cuts).length = cuts.card + 1
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hzero : 0 ∉ cuts := by intro h; have := Finset.mem_Ico.mp (hcuts h); omega`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 6); S01 Appendix A.1

#### PR-059-007 — ESR1 — `encodeCuts_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem encodeCuts_card {m : ℕ} (hm : 0 < m) (c : Composition m) :
    (encodeCuts c).card = c.length - 1
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := decodeCuts_length hm (encodeCuts_subset c) rw [decode_encodeCuts] at h`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 7); S01 Appendix A.1

#### PR-059-008 — ESR1 — `ordered_blocks_reconstruction`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem ordered_blocks_reconstruction (l : List ℕ) {k : ℕ} (h : l.length = k) :
    List.ofFn (fun i : Fin k => l.get ⟨i.val, by omega⟩) = l
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by subst k exact List.ofFn_get l`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 8); S01 Appendix A.1

#### PR-059-009 — ESR1 — `ordered_support_at_congr`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem ordered_support_at_congr (s t : Finset ℕ) {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (h : s = t) (i : Fin k) :
    ((s.orderIsoOfFin hs) i : ℕ) = ((t.orderIsoOfFin ht) i : ℕ)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by subst t rfl`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 9); S01 Appendix A.1

#### PR-059-010 — ESR1 — `native_support_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_support_card {n k : ℕ} (h : omega5UP n = k) :
    (nativePrimeSupport n).card = k
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `h /-- Canonical ordered support with positive exponent slots. -/`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 10); S01 Appendix A.1

#### PR-059-011 — ESR1 — `root_not_earlier`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem root_not_earlier (x : RealizationProfile p k m) : p ∉ x.earlier
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hs := (Finset.mem_powersetCard.mp x.earlier_mem).1 intro hp`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 11); S01 Appendix A.1

#### PR-059-012 — ESR1 — `earlier_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem earlier_card (x : RealizationProfile p k m) : x.earlier.card = k - 1
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(Finset.mem_powersetCard.mp x.earlier_mem).2`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 12); S01 Appendix A.1

#### PR-059-013 — ESR1 — `support_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem support_card (x : RealizationProfile p k m) : x.support.card = k
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [support, Finset.card_insert_of_notMem x.root_not_earlier, x.earlier_card] have := x.positive_length`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 13); S01 Appendix A.1

#### PR-059-014 — ESR1 — `support_prime`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem support_prime (x : RealizationProfile p k m) {q : ℕ}
    (hq : q ∈ x.support) : Nat.Prime q
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rcases Finset.mem_insert.mp hq with rfl | hq · exact x.root_prime`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 14); S01 Appendix A.1

#### PR-059-015 — ESR1 — `support_le_root`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem support_le_root (x : RealizationProfile p k m) {q : ℕ}
    (hq : q ∈ x.support) : q ≤ p
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rcases Finset.mem_insert.mp hq with rfl | hq · exact le_rfl`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 15); S01 Appendix A.1

#### PR-059-016 — ESR1 — `primeAt_mem`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem primeAt_mem (x : RealizationProfile p k m) (i : Fin k) :
    x.primeAt i ∈ x.support
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(x.support.orderIsoOfFin x.support_card i).property`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 16); S01 Appendix A.1

#### PR-059-017 — ESR1 — `primeAt_prime`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem primeAt_prime (x : RealizationProfile p k m) (i : Fin k) :
    Nat.Prime (x.primeAt i)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `x.support_prime (x.primeAt_mem i)`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 17); S01 Appendix A.1

#### PR-059-018 — ESR1 — `slot_pos`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem slot_pos (x : RealizationProfile p k m) (i : Fin k) : 0 < x.slot i
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by change 0 < x.allocation.blocksFun ((finCongr x.length_eq).symm i) have h := x.allocation.one_le_blocksFun ((finCongr x.length_eq).symm i)`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 18); S01 Appendix A.1

#### PR-059-019 — ESR1 — `slot_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem slot_sum (x : RealizationProfile p k m) : ∑ i : Fin k, x.slot i = m
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := Fintype.sum_equiv (finCongr x.length_eq).symm (fun i : Fin k => x.slot i) x.allocation.blocksFun (fun _ => rfl)`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 19); S01 Appendix A.1

#### PR-059-020 — ESR1 — `blocks_eq_ofFn_slot`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem blocks_eq_ofFn_slot (x : RealizationProfile p k m) :
    x.allocation.blocks = List.ofFn x.slot
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (ordered_blocks_reconstruction x.allocation.blocks x.length_eq).symm`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 20); S01 Appendix A.1

#### PR-059-021 — ESR1 — `factors_apply`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem factors_apply (x : RealizationProfile p k m) (q : ℕ) :
    x.factors q = x.exponentAt q
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `rfl`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 21); S01 Appendix A.1

#### PR-059-022 — ESR1 — `factors_support`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem factors_support (x : RealizationProfile p k m) : x.factors.support = x.support
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext q rw [Finsupp.mem_support_iff, x.factors_apply]`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 22); S01 Appendix A.1

#### PR-059-023 — ESR1 — `factors_primeAt`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem factors_primeAt (x : RealizationProfile p k m) (i : Fin k) :
    x.factors (x.primeAt i) = x.slot i
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [x.factors_apply] simp only [exponentAt, dif_pos (x.primeAt_mem i)]`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 23); S01 Appendix A.1

#### PR-059-024 — ESR1 — `realize_factorization`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_factorization (x : RealizationProfile p k m) :
    x.realize.factorization = x.factors
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Nat.prod_pow_factorization_eq_self intro q hq`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 24); S01 Appendix A.1

#### PR-059-025 — ESR1 — `realize_support`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_support (x : RealizationProfile p k m) :
    nativePrimeSupport x.realize = x.support
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [support_eq_primeFactors, ← Nat.support_factorization, x.realize_factorization, x.factors_support]`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 25); S01 Appendix A.1

#### PR-059-026 — ESR1 — `realize_two_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_two_le (x : RealizationProfile p k m) : 2 ≤ x.realize
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply two_le_n_of_mem_nativePrimeSupport (p := p) rw [x.realize_support]`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 26); S01 Appendix A.1

#### PR-059-027 — ESR1 — `realize_exponent`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_exponent (x : RealizationProfile p k m) {q : ℕ}
    (hq : q ∈ x.support) : nativeExponentValue x.realize q = x.exponentAt q
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hp := x.support_prime hq unfold nativeExponentValue`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 27); S01 Appendix A.1

#### PR-059-028 — ESR1 — `realize_slot`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_slot (x : RealizationProfile p k m) (i : Fin k) :
    nativeExponentValue x.realize (x.primeAt i) = x.slot i
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold nativeExponentValue rw [← Nat.factorization_def x.realize (x.primeAt_prime i),`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 28); S01 Appendix A.1

#### PR-059-029 — ESR1 — `realize_omega`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_omega (x : RealizationProfile p k m) : omega5UP x.realize = k
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [omega5UP, x.realize_support, x.support_card]`. S01 §12 registers this declaration at local stage index 29.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 29); S01 Appendix A.1

#### PR-059-030 — ESR1 — `realize_bigOmega`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_bigOmega (x : RealizationProfile p k m) : bigOmega5UP x.realize = m
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := Fintype.sum_equiv (x.support.orderIsoOfFin x.support_card).toEquiv (fun i : Fin k => x.slot i) (fun q : x.support => nativeExponentValue x.realize q)`. S01 §12 registers this declaration at local stage index 30.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 30); S01 Appendix A.1

#### PR-059-031 — ESR1 — `realize_gpf`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_gpf (x : RealizationProfile p k m) : nativeGreatestPrimeFactor x.realize = p
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Nat.le_antisymm · apply nativeGreatestPrimeFactor_le_of_bound x.realize_two_le`. S01 §12 registers this declaration at local stage index 31.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 31); S01 Appendix A.1

#### PR-059-032 — ESR1 — `realize_profile`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_profile (x : RealizationProfile p k m) :
    exponentProfile5UP x.realize = x.support.image (fun q => (q, x.exponentAt q))
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [exponentProfile5UP, x.realize_support] apply Finset.image_congr`. S01 §12 registers this declaration at local stage index 32.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 32); S01 Appendix A.1

#### PR-059-033 — ESR1 — `support_erase_root`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem support_erase_root (x : RealizationProfile p k m) : x.support.erase p = x.earlier
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp [support, x.root_not_earlier]`. S01 §12 registers this declaration at local stage index 33.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 33); S01 Appendix A.1

#### PR-059-034 — ESR1 — `realize_injective`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realize_injective : Function.Injective (realize (p
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `p) (k := k) (m := m)) := by intro x y h have hf : x.factors = y.factors := by`. S01 §12 registers this declaration at local stage index 34.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 34); S01 Appendix A.1

#### PR-059-035 — ESR1 — `encode_decodeChoice`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem encode_decodeChoice {p k m : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (hkm : k ≤ m) (c : SignatureChoice p k m) :
    encodeChoice (decodeChoice hp hk hkm c) = c
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Subtype.ext apply Prod.ext`. S01 §12 registers this declaration at local stage index 35.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 35); S01 Appendix A.1

#### PR-059-036 — ESR1 — `decode_encodeChoice`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem decode_encodeChoice {p k m : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (hkm : k ≤ m) (x : RealizationProfile p k m) :
    decodeChoice hp hk hkm (encodeChoice x) = x
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply RealizationProfile.ext · rfl`. S01 §12 registers this declaration at local stage index 36.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 36); S01 Appendix A.1

#### PR-059-037 — ESR1 — `realizeChoice_injective`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem realizeChoice_injective {p k m : ℕ} (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hkm : k ≤ m) : Function.Injective (realizeChoice hp hk hkm)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro c d h have hprof := RealizationProfile.realize_injective h`. S01 §12 registers this declaration at local stage index 37.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 37); S01 Appendix A.1

#### PR-059-038 — ESR1 — `nativeAllocation_length`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeAllocation_length {n k m : ℕ} (hω : omega5UP n = k)
    (hΩ : bigOmega5UP n = m) : (nativeAllocation hω hΩ).length = k
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp [nativeAllocation, Composition.length]`. S01 §12 registers this declaration at local stage index 38.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 38); S01 Appendix A.1

#### PR-059-039 — ESR1 — `nativeProfile_support`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeProfile_support {n p k m : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hg : nativeGreatestPrimeFactor n = p) (hω : omega5UP n = k)
    (hΩ : bigOmega5UP n = m) : (nativeProfile hn hp hk hg hω hΩ).support = nativePrimeSupport n
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hpmem : p ∈ nativePrimeSupport n := by rw [← hg]; exact nativeGreatestPrimeFactor_mem_support hn`. S01 §12 registers this declaration at local stage index 39.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 39); S01 Appendix A.1

#### PR-059-040 — ESR1 — `nativeProfile_slot`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeProfile_slot {n p k m : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hg : nativeGreatestPrimeFactor n = p) (hω : omega5UP n = k)
    (hΩ : bigOmega5UP n = m) (i : Fin k) :
    (nativeProfile hn hp hk hg hω hΩ).slot i =
      nativeExponentValue n ((nativeProfile hn hp hk hg hω hΩ).primeAt i)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by let x := nativeProfile hn hp hk hg hω hΩ have hAt := ordered_support_at_congr x.support (nativePrimeSupport n)`. S01 §12 registers this declaration at local stage index 40.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 40); S01 Appendix A.1

#### PR-059-041 — ESR1 — `nativeProfile_factors`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeProfile_factors {n p k m : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hg : nativeGreatestPrimeFactor n = p) (hω : omega5UP n = k)
    (hΩ : bigOmega5UP n = m) : (nativeProfile hn hp hk hg hω hΩ).factors = n.factorization
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by let x := nativeProfile hn hp hk hg hω hΩ have hs : x.support = nativePrimeSupport n := nativeProfile_support hn hp hk hg hω hΩ`. S01 §12 registers this declaration at local stage index 41.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 41); S01 Appendix A.1

#### PR-059-042 — ESR1 — `nativeProfile_realize`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeProfile_realize {n p k m : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hk : 1 ≤ k) (hg : nativeGreatestPrimeFactor n = p) (hω : omega5UP n = k)
    (hΩ : bigOmega5UP n = m) : (nativeProfile hn hp hk hg hω hΩ).realize = n
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold RealizationProfile.realize rw [nativeProfile_factors hn hp hk hg hω hΩ]`. S01 §12 registers this declaration at local stage index 42.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 42); S01 Appendix A.1

#### PR-059-043 — ESR1 — `nativeProfile_of_realization`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem nativeProfile_of_realization {p k m : ℕ} (x : RealizationProfile p k m) :
    nativeProfile x.realize_two_le x.root_prime (by have
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `x.positive_length; omega) x.realize_gpf x.realize_omega x.realize_bigOmega = x := by apply RealizationProfile.realize_injective`. S01 §12 registers this declaration at local stage index 43.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 43); S01 Appendix A.1

#### PR-059-044 — ESR1 — `signatureCarriers_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem signatureCarriers_card (p k m : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (signatureCarriers p k m hp hk hkm).card =
      (generatorCount p - 1).choose (k - 1) * (m - 1).choose (k - 1)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [signatureCarriers, Finset.card_image_of_injective _ (realizeChoice_injective hp hk hkm), Finset.card_attach, signatureChoices_card p k m hp]`. S01 §12 registers this declaration at local stage index 44.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 44); S01 Appendix A.1

#### PR-059-045 — ESR1 — `mem_signatureCarriers_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_signatureCarriers_iff {n p k m : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    n ∈ signatureCarriers p k m hp hk hkm ↔
      2 ≤ n ∧ nativeGreatestPrimeFactor n = p ∧ omega5UP n = k ∧ bigOmega5UP n = m
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by constructor · intro hn`. S01 §12 registers this declaration at local stage index 45.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 45); S01 Appendix A.1

#### PR-059-046 — ESR1 — `boundedNativeFamily_eq_filter`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem boundedNativeFamily_eq_filter (p k m H : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    boundedNativeFamily p k m H = (signatureCarriers p k m hp hk hkm).filter (fun n => n ≤ H)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext n simp only [boundedNativeFamily, Finset.mem_filter, Finset.mem_Icc, mem_signatureCarriers_iff]`. S01 §12 registers this declaration at local stage index 46.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 46); S01 Appendix A.1

#### PR-059-047 — ESR1 — `boundedNativeFamily_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem boundedNativeFamily_card_le (p k m H : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (boundedNativeFamily p k m H).card ≤
      (generatorCount p - 1).choose (k - 1) * (m - 1).choose (k - 1)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [boundedNativeFamily_eq_filter p k m H hp hk hkm, ← signatureCarriers_card p k m hp hk hkm] exact Finset.card_filter_le _ _`. S01 §12 registers this declaration at local stage index 47.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 47); S01 Appendix A.1

#### PR-059-048 — ESR1 — `boundedNativeFamily_empty_of_height_lt_root`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem boundedNativeFamily_empty_of_height_lt_root (p k m H : ℕ) (hH : H < p) :
    boundedNativeFamily p k m H = ∅
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.eq_empty_iff_forall_notMem.mpr intro n hn`. S01 §12 registers this declaration at local stage index 48.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 48); S01 Appendix A.1

#### PR-059-049 — ESR1 — `restrictedNativeFamily_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem restrictedNativeFamily_card_le (p k m H B : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (restrictedNativeFamily p k m H B).card ≤
      (generatorCount p - 1).choose (k - 1) * (m - 1).choose (k - 1)
```

**Hypotheses / scope:** All natural-number and finite-set inputs admitted by the displayed Lean binders; prime-root, support/cut and positivity predicates are retained exactly. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.1 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (Finset.card_filter_le _ _).trans (boundedNativeFamily_card_le p k m H hp hk hkm)`. S01 §12 registers this declaration at local stage index 49.

**Method / project relationship:** Track A A2 support/cut choices → labelled integer realizations, reconstruction, and exact support/multiplicity cardinality.

**Source:** S01 §12 (ESR1 theorem 49); S01 Appendix A.1

#### PR-059-050 — ESR2-A — `normalizedNativeShape_perm`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem normalizedNativeShape_perm (n : ℕ) :
    (normalizedNativeShape n).Perm (List.ofFn (sortedNativeExponent n))
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `List.mergeSort_perm _ _`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 1); S01 Appendix A.2 — S06 §6

#### PR-059-051 — ESR2-A — `normalizedNativeShape_length`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem normalizedNativeShape_length (n : ℕ) :
    (normalizedNativeShape n).length = omega5UP n
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simpa using (normalizedNativeShape_perm n).length_eq`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 2); S01 Appendix A.2 — S06 §6

#### PR-059-052 — ESR2-A — `normalizedNativeShape_descending`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem normalizedNativeShape_descending (n : ℕ) :
    (normalizedNativeShape n).SortedGE
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact List.sortedGE_mergeSort`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 3); S01 Appendix A.2 — S06 §6

#### PR-059-053 — ESR2-A — `sortedNativeExponent_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem sortedNativeExponent_sum (n : ℕ) :
    (List.ofFn (sortedNativeExponent n)).sum = bigOmega5UP n
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [List.sum_ofFn] unfold bigOmega5UP`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 4); S01 Appendix A.2 — S06 §6

#### PR-059-054 — ESR2-A — `normalizedNativeShape_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem normalizedNativeShape_sum (n : ℕ) :
    (normalizedNativeShape n).sum = bigOmega5UP n
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(normalizedNativeShape_perm n).sum_eq.trans (sortedNativeExponent_sum n)`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 5); S01 Appendix A.2 — S06 §6

#### PR-059-055 — ESR2-A — `normalizedNativeShape_positive`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem normalizedNativeShape_positive (n : ℕ) :
    ∀ a ∈ normalizedNativeShape n, 1 ≤ a
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro a ha have h := (normalizedNativeShape_perm n).mem_iff.mp ha`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 6); S01 Appendix A.2 — S06 §6

#### PR-059-056 — ESR2-A — `native_aggregate_floor`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_aggregate_floor {n b start : ℕ} (hn : 2 ≤ n)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    b ^ (bigOmega5UP n - omega5UP n) * primeBlockProduct start (omega5UP n) ≤ n
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hSum : (∑ p ∈ nativePrimeSupport n, (nativeExponentValue n p - 1)) = bigOmega5UP n - omega5UP n := by`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 7); S01 Appendix A.2 — S06 §6

#### PR-059-057 — ESR2-A — `native_depth_le_log_height`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_depth_le_log_height {n H b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    bigOmega5UP n ≤ Nat.log b H
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Nat.le_log_of_pow_le (by omega) ((uniform_floor_pow_le_carrier hn hFloor).trans hHeight) /-!`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 8); S01 Appendix A.2 — S06 §6

#### PR-059-058 — ESR2-A — `native_depth_le_height`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_depth_le_height {n H b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    bigOmega5UP n ≤ H
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hpow : b ^ bigOmega5UP n ≤ n := uniform_floor_pow_le_carrier hn hFloor`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 9); S01 Appendix A.2 — S06 §6

#### PR-059-059 — ESR2-A — `native_support_count_le_depth`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_support_count_le_depth (n : ℕ) :
    omega5UP n ≤ bigOmega5UP n
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by change (nativePrimeSupport n).card ≤ ∑ p ∈ nativePrimeSupport n, nativeExponentValue n p`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 10); S01 Appendix A.2 — S06 §6

#### PR-059-060 — ESR2-A — `boundedRootShapes_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem boundedRootShapes_card_le (H start r b : ℕ) :
    (boundedRootShapes H start r b).card ≤ (Nat.log b H + 1) * (Nat.log b H + 1)
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical calc`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 11); S01 Appendix A.2 — S06 §6

#### PR-059-061 — ESR2-A — `mem_boundedRootShapes_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_boundedRootShapes_iff {H start r b k m : ℕ} :
    (k, m) ∈ boundedRootShapes H start r b ↔
      k ≤ Nat.log b H ∧ m ≤ Nat.log b H ∧ 1 ≤ k ∧ k ≤ m ∧
      start + k ≤ r + 1 ∧ b ^ m ≤ H ∧
      primeAt r * primeBlockProduct start (k - 1) ≤ H
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical simp [boundedRootShapes, Finset.mem_filter, Finset.mem_product,`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 12); S01 Appendix A.2 — S06 §6

#### PR-059-062 — ESR2-A — `native_shape_mem_boundedRootShapes`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_shape_mem_boundedRootShapes
    {n H start r b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hOmega : bigOmega5UP n ≤ Nat.log b H := native_depth_le_log_height hn hHeight hb hFloor`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 13); S01 Appendix A.2 — S06 §6

#### PR-059-063 — ESR2-A — `not_mem_boundedRootShapes_of_depth`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem not_mem_boundedRootShapes_of_depth
    {H start r b k m : ℕ} (h : H < b ^ m) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro hm have hBound := (mem_boundedRootShapes_iff.mp hm).2.2.2.2.2.1`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 14); S01 Appendix A.2 — S06 §6

#### PR-059-064 — ESR2-A — `not_mem_boundedRootShapes_of_rank`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem not_mem_boundedRootShapes_of_rank
    {H start r b k m : ℕ} (h : r + 1 < start + k) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro hm have hRank := (mem_boundedRootShapes_iff.mp hm).2.2.2.2.1`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 15); S01 Appendix A.2 — S06 §6

#### PR-059-065 — ESR2-A — `not_mem_boundedRootShapes_of_minimum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem not_mem_boundedRootShapes_of_minimum
    {H start r b k m : ℕ}
    (h : H < primeAt r * primeBlockProduct start (k - 1)) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro hm have hMin := (mem_boundedRootShapes_iff.mp hm).2.2.2.2.2.2`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 16); S01 Appendix A.2 — S06 §6

#### PR-059-066 — ESR2-A — `native_shape_mem_two`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_shape_mem_two
    {n H start r : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r 2
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply native_shape_mem_boundedRootShapes hn hHeight (by omega) hRoot hEligible intro p hp`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 17); S01 Appendix A.2 — S06 §6

#### PR-059-067 — ESR2-A — `native_shape_mem_three`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_shape_mem_three
    {n H start r : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H) (hOdd : Odd n)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r 3
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply native_shape_mem_boundedRootShapes hn hHeight (by omega) hRoot hEligible intro p hp`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 18); S01 Appendix A.2 — S06 §6

#### PR-059-068 — ESR2-A — `native_signature_active_under_height`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_signature_active_under_height
    {n H start : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    nativeSignatureFloor n start ≤ H
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(native_signature_floor_le_carrier hn hEligible).trans hHeight /-- The stronger fixed-root labelled-exponent minimum is also necessary. -/`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 19); S01 Appendix A.2 — S06 §6

#### PR-059-069 — ESR2-A — `fixed_root_signature_active_under_height`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem fixed_root_signature_active_under_height
    {n H g start : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hg : g ∈ nativePrimeSupport n)
    (hEligible : ∀ p ∈ (nativePrimeSupport n).erase g, primeAt start ≤ p) :
    fixedRootSignatureFloor n g start ≤ H
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(fixed_root_signature_floor_le_carrier hn hg hEligible).trans hHeight /-- Aggregate support/multiplicity activation refines the root catalog. -/`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 20); S01 Appendix A.2 — S06 §6

#### PR-059-070 — ESR2-A — `activatedRootShapes_subset`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem activatedRootShapes_subset (H start r b : ℕ) :
    activatedRootShapes H start r b ⊆ boundedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.filter_subset _ _`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 21); S01 Appendix A.2 — S06 §6

#### PR-059-071 — ESR2-A — `activatedRootShapes_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem activatedRootShapes_card_le (H start r b : ℕ) :
    (activatedRootShapes H start r b).card ≤ (Nat.log b H + 1) ^ 2
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := (Finset.card_le_card (activatedRootShapes_subset H start r b)).trans (boundedRootShapes_card_le H start r b)`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 22); S01 Appendix A.2 — S06 §6

#### PR-059-072 — ESR2-A — `native_shape_mem_activatedRootShapes`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_shape_mem_activatedRootShapes {n H start r b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ activatedRootShapes H start r b
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical exact Finset.mem_filter.mpr`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 23); S01 Appendix A.2 — S06 §6

#### PR-059-073 — ESR2-A — `eligibleNativeFamily_eq_generated`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem eligibleNativeFamily_eq_generated (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    eligibleNativeFamily p k m H start b =
      generatedActivatedFamily p k m H start b hp hk hkm
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical ext n`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 24); S01 Appendix A.2 — S06 §6

#### PR-059-074 — ESR2-A — `eligibleNativeFamily_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem eligibleNativeFamily_card_le (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (eligibleNativeFamily p k m H start b).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k - 1) *
        (m - 1).choose (k - 1)
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (Finset.card_filter_le _ _).trans (SignatureRealization.boundedNativeFamily_card_le p k m H hp hk hkm)`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 25); S01 Appendix A.2 — S06 §6

#### PR-059-075 — ESR2-A — `eligibleNativeFamily_empty_of_inactive`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem eligibleNativeFamily_empty_of_inactive {H start r b k m : ℕ}
    (hb : 2 ≤ b) (hInactive : (k, m) ∉ activatedRootShapes H start r b) :
    eligibleNativeFamily (primeAt r) k m H start b = ∅
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical apply Finset.eq_empty_iff_forall_notMem.mpr`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 26); S01 Appendix A.2 — S06 §6

#### PR-059-076 — ESR2-A — `native_shape_mem_activatedSignatureCatalog`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_shape_mem_activatedSignatureCatalog {n p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hn : n ∈ eligibleNativeFamily p k m H start b) :
    normalizedNativeShape n ∈ activatedSignatureCatalog p k m H start b hp hk hkm
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical apply Finset.mem_image.mpr`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 27); S01 Appendix A.2 — S06 §6

#### PR-059-077 — ESR2-A — `activatedSignatureCatalog_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem activatedSignatureCatalog_card_le (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (activatedSignatureCatalog p k m H start b hp hk hkm).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k - 1) *
        (m - 1).choose (k - 1)
```

**Hypotheses / scope:** All supported natural-number height/root/depth inputs satisfying the displayed Lean hypotheses; each height-dependent catalog is finite. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.2 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by classical apply (Finset.card_image_le).trans`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** ESR1 labelled realizations → bounded native exponent-shape catalogs and eligible species-height activation.

**Source:** S01 §12 (ESR2-A theorem 28); S01 Appendix A.2 — S06 §6

#### PR-059-078 — ESR2-B — `quotient_residual_exact`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem quotient_residual_exact (n B : ℕ) :
    B * (n / B) + n % B = n
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n B)`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 1); S01 Appendix A.3 — S06 §6

#### PR-059-079 — ESR2-B — `power_visible_iff_zero_residue`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem power_visible_iff_zero_residue (n q a : ℕ) :
    q ^ a ∣ n ↔ n % (q ^ a) = 0
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact Nat.dvd_iff_mod_eq_zero`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 2); S01 Appendix A.3 — S06 §6

#### PR-059-080 — ESR2-B — `exact_power_frontier_iff_residues`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem exact_power_frontier_iff_residues (n q a : ℕ) :
    (q ^ a ∣ n ∧ ¬ q ^ (a + 1) ∣ n) ↔
      (n % (q ^ a) = 0 ∧ n % (q ^ (a + 1)) ≠ 0)
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [power_visible_iff_zero_residue]`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 3); S01 Appendix A.3 — S06 §6

#### PR-059-081 — ESR2-B — `anchor_residue_preserves_power`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem anchor_residue_preserves_power {n B q a : ℕ} (h : q ^ a ∣ B) :
    n % B % (q ^ a) = n % (q ^ a)
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Nat.mod_mod_of_dvd n h`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 4); S01 Appendix A.3 — S06 §6

#### PR-059-082 — ESR2-B — `anchor_power_dvd_iff_residue`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem anchor_power_dvd_iff_residue {n B q a : ℕ} (h : q ^ a ∣ B) :
    q ^ a ∣ n ↔ (n % B) % (q ^ a) = 0
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [anchor_residue_preserves_power h, power_visible_iff_zero_residue]`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 5); S01 Appendix A.3 — S06 §6

#### PR-059-083 — ESR2-B — `native_exponent_frontier_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_exponent_frontier_iff {n q a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) :
    nativeExponentValue n q = a ↔ q ^ a ∣ n ∧ ¬ q ^ (a + 1) ∣ n
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn, Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn]`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 6); S01 Appendix A.3 — S06 §6

#### PR-059-084 — ESR2-B — `native_exponent_iff_residues`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_exponent_iff_residues {n q a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) :
    nativeExponentValue n q = a ↔
      n % (q ^ a) = 0 ∧ n % (q ^ (a + 1)) ≠ 0
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [native_exponent_frontier_iff hp hn, exact_power_frontier_iff_residues]`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 7); S01 Appendix A.3 — S06 §6

#### PR-059-085 — ESR2-B — `visibleDepth_le_native`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem visibleDepth_le_native (n q B : ℕ) :
    visibleDepth n q B ≤ nativeExponentValue n q
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `min_le_left _ _`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 8); S01 Appendix A.3 — S06 §6

#### PR-059-086 — ESR2-B — `visibleDepth_le_anchor`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem visibleDepth_le_anchor (n q B : ℕ) :
    visibleDepth n q B ≤ nativeExponentValue B q
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `min_le_right _ _`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 9); S01 Appendix A.3 — S06 §6

#### PR-059-087 — ESR2-B — `visibleDepth_at_least_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem visibleDepth_at_least_iff {n q B a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) (hB : B ≠ 0) :
    a ≤ visibleDepth n q B ↔ q ^ a ∣ n ∧ q ^ a ∣ B
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [visibleDepth, le_min_iff, Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn, Nat.pow_dvd_iff_le_padicValNat hp.ne_one hB]`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 10); S01 Appendix A.3 — S06 §6

#### PR-059-088 — ESR2-B — `visibleDepth_eq_native_below_cap`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem visibleDepth_eq_native_below_cap {n q B : ℕ}
    (h : visibleDepth n q B < nativeExponentValue B q) :
    visibleDepth n q B = nativeExponentValue n q
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold visibleDepth at * omega`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 11); S01 Appendix A.3 — S06 §6

#### PR-059-089 — ESR2-B — `visibleDepth_eq_cap_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem visibleDepth_eq_cap_iff (n q B : ℕ) :
    visibleDepth n q B = nativeExponentValue B q ↔
      nativeExponentValue B q ≤ nativeExponentValue n q
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold visibleDepth omega`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 12); S01 Appendix A.3 — S06 §6

#### PR-059-090 — ESR2-B — `native_exponent_le_log_height`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem native_exponent_le_log_height {n q H : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) (hH : n ≤ H) :
    nativeExponentValue n q ≤ Nat.log q H
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hDvd : q ^ nativeExponentValue n q ∣ n := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mpr le_rfl`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 13); S01 Appendix A.3 — S06 §6

#### PR-059-091 — ESR2-B — `height_power_bracket`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem height_power_bracket {q H : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H) :
    q ^ Nat.log q H ≤ H ∧ H < q ^ (Nat.log q H + 1)
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact ⟨Nat.pow_log_le_self q (by omega), Nat.lt_pow_succ_log_self (by omega) H⟩`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 14); S01 Appendix A.3 — S06 §6

#### PR-059-092 — ESR2-B — `height_power_bracket_unique`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem height_power_bracket_unique {q H a : ℕ}
    (hLower : q ^ a ≤ H) (hUpper : H < q ^ (a + 1)) :
    a = Nat.log q H
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(Nat.log_eq_of_pow_le_of_lt_pow hLower hUpper).symm`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 15); S01 Appendix A.3 — S06 §6

#### PR-059-093 — ESR2-B — `bracket_quotient_residual`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem bracket_quotient_residual (q H : ℕ) :
    q ^ Nat.log q H * (H / q ^ Nat.log q H) + H % q ^ Nat.log q H = H
```

**Hypotheses / scope:** All natural-number prime-power, anchor, exponent and residue inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `quotient_residual_exact H (q ^ Nat.log q H) /-- Prefix primorial congruence alone does not recover deeper exponents. -/`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 16); S01 Appendix A.3 — S06 §6

#### PR-059-094 — ESR2-B — `primorial_30_depth_collision`

**Classification:** Source-reported accepted Lean theorem — fixed exact certificate

**Statement:** Exact source declaration:

```lean
theorem primorial_30_depth_collision :
    9 % 30 = 39 % 30 ∧ (3 : ℕ)^2 ∣ 9 ∧ ¬ (3 : ℕ)^2 ∣ 39
```

**Hypotheses / scope:** Fixed natural-number arithmetic instance; the exact integers and prime-power conditions appear in the declaration. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.3 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by norm_num`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** Native prime exponents → PrimeEX residue frontiers, anchor-visible depth and power-bracket coordinates.

**Source:** S01 §12 (ESR2-B theorem 17); S01 Appendix A.3 — S06 §6

#### PR-059-095 — ESR3 — `mem_pairRadii_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_pairRadii_iff {M R : ℕ} {CL CU : Finset ℕ} :
    R ∈ pairRadii M CL CU ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ CL ∧ upperEndpoint M R ∈ CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [pairRadii, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 1); S01 Appendix A.4 — S05 §7

#### PR-059-096 — ESR3 — `pairRadii_subset_physical`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_subset_physical (M : ℕ) (CL CU : Finset ℕ) :
    pairRadii M CL CU ⊆ FiveUP.midpointParitySpace M
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR exact (mem_pairRadii_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 2); S01 Appendix A.4 — S05 §7

#### PR-059-097 — ESR3 — `pairRadii_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_mono {M : ℕ} {CL CU DL DU : Finset ℕ}
    (hL : CL ⊆ DL) (hU : CU ⊆ DU) :
    pairRadii M CL CU ⊆ pairRadii M DL DU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨hp, hl, hu⟩ := mem_pairRadii_iff.mp hR`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 3); S01 Appendix A.4 — S05 §7

#### PR-059-098 — ESR3 — `pairRadii_empty_left`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_empty_left (M : ℕ) (CU : Finset ℕ) :
    pairRadii M ∅ CU = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.eq_empty_iff_forall_notMem.mpr intro R hR`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 4); S01 Appendix A.4 — S05 §7

#### PR-059-099 — ESR3 — `pairRadii_empty_right`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_empty_right (M : ℕ) (CL : Finset ℕ) :
    pairRadii M CL ∅ = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.eq_empty_iff_forall_notMem.mpr intro R hR`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 5); S01 Appendix A.4 — S05 §7

#### PR-059-100 — ESR3 — `pairRadii_disjoint_left`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_disjoint_left {M : ℕ} {CL CU DL DU : Finset ℕ}
    (h : Disjoint CL DL) : Disjoint (pairRadii M CL CU) (pairRadii M DL DU)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro R hR hS`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 6); S01 Appendix A.4 — S05 §7

#### PR-059-101 — ESR3 — `pairRadii_disjoint_right`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_disjoint_right {M : ℕ} {CL CU DL DU : Finset ℕ}
    (h : Disjoint CU DU) : Disjoint (pairRadii M CL CU) (pairRadii M DL DU)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro R hR hS`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 7); S01 Appendix A.4 — S05 §7

#### PR-059-102 — ESR3 — `leftCarriers_subset`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftCarriers_subset (M : ℕ) (CL CU : Finset ℕ) :
    leftCarriers M CL CU ⊆ CL
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro n hn obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hn`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 8); S01 Appendix A.4 — S05 §7

#### PR-059-103 — ESR3 — `rightCarriers_subset`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem rightCarriers_subset (M : ℕ) (CL CU : Finset ℕ) :
    rightCarriers M CL CU ⊆ CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro n hn obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hn`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 9); S01 Appendix A.4 — S05 §7

#### PR-059-104 — ESR3 — `leftCarriers_injOn`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftCarriers_injOn {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    Set.InjOn (lowerEndpoint M) (pairRadii M CL CU : Set ℕ)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR S hS heq have hr := physical_radius_le hM (mem_pairRadii_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 10); S01 Appendix A.4 — S05 §7

#### PR-059-105 — ESR3 — `rightCarriers_injOn`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem rightCarriers_injOn (M : ℕ) (CL CU : Finset ℕ) :
    Set.InjOn (upperEndpoint M) (pairRadii M CL CU : Set ℕ)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR S hS heq unfold upperEndpoint at heq`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 11); S01 Appendix A.4 — S05 §7

#### PR-059-106 — ESR3 — `leftCarriers_card_eq`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftCarriers_card_eq {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (leftCarriers M CL CU).card = (pairRadii M CL CU).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_image_of_injOn (leftCarriers_injOn hM CL CU)`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 12); S01 Appendix A.4 — S05 §7

#### PR-059-107 — ESR3 — `rightCarriers_card_eq`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem rightCarriers_card_eq (M : ℕ) (CL CU : Finset ℕ) :
    (rightCarriers M CL CU).card = (pairRadii M CL CU).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_image_of_injOn (rightCarriers_injOn M CL CU)`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 13); S01 Appendix A.4 — S05 §7

#### PR-059-108 — ESR3 — `pairRadii_card_le_left`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_le_left {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ CL.card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [← leftCarriers_card_eq hM CL CU] exact Finset.card_le_card (leftCarriers_subset M CL CU)`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 14); S01 Appendix A.4 — S05 §7

#### PR-059-109 — ESR3 — `pairRadii_card_le_right`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_le_right (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ CU.card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [← rightCarriers_card_eq M CL CU] exact Finset.card_le_card (rightCarriers_subset M CL CU)`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 15); S01 Appendix A.4 — S05 §7

#### PR-059-110 — ESR3 — `pairRadii_card_le_min`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_le_min {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ min CL.card CU.card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact le_min (pairRadii_card_le_left hM CL CU) (pairRadii_card_le_right M CL CU)`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 16); S01 Appendix A.4 — S05 §7

#### PR-059-111 — ESR3 — `pairRadii_card_le_physical`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_le_physical (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ (FiveUP.midpointParitySpace M).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (pairRadii_subset_physical M CL CU) /-- All physical upper endpoints fit in the explicit integer interval [3, 2M]. -/`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 17); S01 Appendix A.4 — S05 §7

#### PR-059-112 — ESR3 — `pairRadii_left_all_eq_physicalFamilyRadii`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_left_all_eq_physicalFamilyRadii {M : ℕ} (hM : 3 ≤ M)
    (CL : Finset ℕ) :
    pairRadii M CL (Finset.Icc 3 (2*M)) = physicalFamilyRadii M CL
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext R constructor`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 18); S01 Appendix A.4 — S05 §7

#### PR-059-113 — ESR3 — `admitted_pair_geometry`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_pair_geometry {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    3 ≤ lowerEndpoint M R ∧ lowerEndpoint M R ≤ upperEndpoint M R ∧
      lowerEndpoint M R + upperEndpoint M R = 2*M
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `physical_endpoint_geometry hM (mem_pairRadii_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 19); S01 Appendix A.4 — S05 §7

#### PR-059-114 — ESR3 — `admitted_pair_odd`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_pair_odd {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    Odd (lowerEndpoint M R) ∧ Odd (upperEndpoint M R)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `physical_endpoints_odd hM (mem_pairRadii_iff.mp hR).1 /-- A finite physical admission receives lower and upper certified species floors. -/`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 20); S01 Appendix A.4 — S05 §7

#### PR-059-115 — ESR3 — `pairRadii_subset_floorEnvelope`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_subset_floorEnvelope {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ}
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    pairRadii M CL CU ⊆ radiusFloorEnvelope M A B
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨hp, hl, hu⟩ := mem_pairRadii_iff.mp hR`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 21); S01 Appendix A.4 — S05 §7

#### PR-059-116 — ESR3 — `pairRadii_card_le_floorEnvelope`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_le_floorEnvelope {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ}
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    (pairRadii M CL CU).card ≤ (radiusFloorEnvelope M A B).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (pairRadii_subset_floorEnvelope hM hL hU)`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 22); S01 Appendix A.4 — S05 §7

#### PR-059-117 — ESR3 — `pairRadii_empty_of_floor_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_empty_of_floor_sum {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hSum : 2*M < A+B)
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    pairRadii M CL CU = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.eq_empty_iff_forall_notMem.mpr intro R hR`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 23); S01 Appendix A.4 — S05 §7

#### PR-059-118 — ESR3 — `pairRadii_empty_of_lower_floor`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_empty_of_lower_floor {M A : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hLarge : M < A)
    (hL : ∀ n ∈ CL, A ≤ n) : pairRadii M CL CU = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.eq_empty_iff_forall_notMem.mpr intro R hR`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 24); S01 Appendix A.4 — S05 §7

#### PR-059-119 — ESR3 — `reflectedProduct_formula`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem reflectedProduct_formula (M R : ℕ) :
    reflectedProduct M R = (M-R)*(M+R)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `rfl`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 25); S01 Appendix A.4 — S05 §7

#### PR-059-120 — ESR3 — `reflectedProduct_square`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem reflectedProduct_square {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    reflectedProduct M R + R^2 = M^2
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hr := physical_radius_le hM (mem_pairRadii_iff.mp hR).1 have hs : M - R + R = M := Nat.sub_add_cancel hr`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 26); S01 Appendix A.4 — S05 §7

#### PR-059-121 — ESR3 — `admitted_pair_unique_lower`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_pair_unique_lower {M R S : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hS : S ∈ pairRadii M CL CU)
    (heq : lowerEndpoint M R = lowerEndpoint M S) : R = S
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `leftCarriers_injOn hM CL CU hR hS heq`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 27); S01 Appendix A.4 — S05 §7

#### PR-059-122 — ESR3 — `admitted_pair_unique_upper`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_pair_unique_upper {M R S : ℕ}
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hS : S ∈ pairRadii M CL CU)
    (heq : upperEndpoint M R = upperEndpoint M S) : R = S
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `rightCarriers_injOn M CL CU hR hS heq /-- The native ESR2 fixed-root, support and depth family admitted at the lower side. -/`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 28); S01 Appendix A.4 — S05 §7

#### PR-059-123 — ESR3 — `mem_leftSignatureRadii_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_leftSignatureRadii_iff {M p k m H start b R : ℕ}
    {CU : Finset ℕ} :
    R ∈ leftSignatureRadii M p k m H start b CU ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ eligibleNativeFamily p k m H start b ∧
      upperEndpoint M R ∈ CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact mem_pairRadii_iff`. S01 §12 registers this declaration at local stage index 29.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 29); S01 Appendix A.4 — S05 §7

#### PR-059-124 — ESR3 — `mem_rightSignatureRadii_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_rightSignatureRadii_iff {M p k m H start b R : ℕ}
    {CL : Finset ℕ} :
    R ∈ rightSignatureRadii M p k m H start b CL ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ CL ∧
      upperEndpoint M R ∈ eligibleNativeFamily p k m H start b
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact mem_pairRadii_iff`. S01 §12 registers this declaration at local stage index 30.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 30); S01 Appendix A.4 — S05 §7

#### PR-059-125 — ESR3 — `leftSignatureRadii_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftSignatureRadii_card_le {M p k m H start b : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureRadii M p k m H start b CU).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (pairRadii_card_le_left hM _ _).trans (eligibleNativeFamily_card_le p k m H start b hp hk hkm)`. S01 §12 registers this declaration at local stage index 31.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 31); S01 Appendix A.4 — S05 §7

#### PR-059-126 — ESR3 — `rightSignatureRadii_card_le`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem rightSignatureRadii_card_le {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CL : Finset ℕ) :
    (rightSignatureRadii M p k m H start b CL).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (pairRadii_card_le_right M _ _).trans (eligibleNativeFamily_card_le p k m H start b hp hk hkm)`. S01 §12 registers this declaration at local stage index 32.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 32); S01 Appendix A.4 — S05 §7

#### PR-059-127 — ESR3 — `leftSignatureRadii_empty_of_inactive`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftSignatureRadii_empty_of_inactive {M H start r b k m : ℕ}
    (hb : 2 ≤ b) (hinactive : (k,m) ∉ activatedRootShapes H start r b)
    (CU : Finset ℕ) :
    leftSignatureRadii M (primeAt r) k m H start b CU = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [leftSignatureRadii, eligibleNativeFamily_empty_of_inactive hb hinactive]`. S01 §12 registers this declaration at local stage index 33.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 33); S01 Appendix A.4 — S05 §7

#### PR-059-128 — ESR3 — `rightSignatureRadii_empty_of_inactive`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem rightSignatureRadii_empty_of_inactive {M H start r b k m : ℕ}
    (hb : 2 ≤ b) (hinactive : (k,m) ∉ activatedRootShapes H start r b)
    (CL : Finset ℕ) :
    rightSignatureRadii M (primeAt r) k m H start b CL = ∅
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [rightSignatureRadii, eligibleNativeFamily_empty_of_inactive hb hinactive]`. S01 §12 registers this declaration at local stage index 34.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 34); S01 Appendix A.4 — S05 §7

#### PR-059-129 — ESR3 — `admitted_left_visibleDepth_threshold`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_left_visibleDepth_threshold {M R q B a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) (hB : B ≠ 0) :
    a ≤ visibleDepth (lowerEndpoint M R) q B ↔
      q^a ∣ lowerEndpoint M R ∧ q^a ∣ B
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hn : lowerEndpoint M R ≠ 0 := by have hg := admitted_pair_geometry hM hR`. S01 §12 registers this declaration at local stage index 35.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 35); S01 Appendix A.4 — S05 §7

#### PR-059-130 — ESR3 — `admitted_right_visibleDepth_threshold`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_right_visibleDepth_threshold {M R q B a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) (hB : B ≠ 0) :
    a ≤ visibleDepth (upperEndpoint M R) q B ↔
      q^a ∣ upperEndpoint M R ∧ q^a ∣ B
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hn : upperEndpoint M R ≠ 0 := by have hg := admitted_pair_geometry hM hR`. S01 §12 registers this declaration at local stage index 36.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 36); S01 Appendix A.4 — S05 §7

#### PR-059-131 — ESR3 — `admitted_left_exponent_residues`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_left_exponent_residues {M R q a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) :
    nativeExponentValue (lowerEndpoint M R) q = a ↔
      lowerEndpoint M R % (q^a) = 0 ∧
        lowerEndpoint M R % (q^(a+1)) ≠ 0
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hn : lowerEndpoint M R ≠ 0 := by have hg := admitted_pair_geometry hM hR`. S01 §12 registers this declaration at local stage index 37.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 37); S01 Appendix A.4 — S05 §7

#### PR-059-132 — ESR3 — `admitted_right_exponent_residues`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem admitted_right_exponent_residues {M R q a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) :
    nativeExponentValue (upperEndpoint M R) q = a ↔
      upperEndpoint M R % (q^a) = 0 ∧
        upperEndpoint M R % (q^(a+1)) ≠ 0
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hn : upperEndpoint M R ≠ 0 := by have hg := admitted_pair_geometry hM hR`. S01 §12 registers this declaration at local stage index 38.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 38); S01 Appendix A.4 — S05 §7

#### PR-059-133 — ESR3 — `leftSignatureShapeImage_subset_catalog`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftSignatureShapeImage_subset_catalog {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    leftSignatureShapeImage M p k m H start b CU ⊆
      activatedSignatureCatalog p k m H start b hp hk hkm
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro s hs obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hs`. S01 §12 registers this declaration at local stage index 39.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 39); S01 Appendix A.4 — S05 §7

#### PR-059-134 — ESR3 — `leftSignatureShapeImage_card_le_catalog`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftSignatureShapeImage_card_le_catalog {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureShapeImage M p k m H start b CU).card ≤
      (activatedSignatureCatalog p k m H start b hp hk hkm).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (leftSignatureShapeImage_subset_catalog hp hk hkm CU)`. S01 §12 registers this declaration at local stage index 40.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 40); S01 Appendix A.4 — S05 §7

#### PR-059-135 — ESR3 — `leftSignatureShapeImage_card_le_choices`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem leftSignatureShapeImage_card_le_choices {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureShapeImage M p k m H start b CU).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (leftSignatureShapeImage_card_le_catalog hp hk hkm CU).trans (activatedSignatureCatalog_card_le p k m H start b hp hk hkm)`. S01 §12 registers this declaration at local stage index 41.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 41); S01 Appendix A.4 — S05 §7

#### PR-059-136 — ESR3 — `mem_lowerGpfFiber_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_lowerGpfFiber_iff {M R g : ℕ} {CL CU : Finset ℕ} :
    R ∈ lowerGpfFiber M CL CU g ↔
      R ∈ pairRadii M CL CU ∧
        nativeGreatestPrimeFactor (lowerEndpoint M R) = g
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [lowerGpfFiber, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 42.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 42); S01 Appendix A.4 — S05 §7

#### PR-059-137 — ESR3 — `lowerGpfFiber_subset`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem lowerGpfFiber_subset (M g : ℕ) (CL CU : Finset ℕ) :
    lowerGpfFiber M CL CU g ⊆ pairRadii M CL CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR exact (mem_lowerGpfFiber_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 43.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 43); S01 Appendix A.4 — S05 §7

#### PR-059-138 — ESR3 — `lowerGpfFiber_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem lowerGpfFiber_disjoint {M g h : ℕ} (CL CU : Finset ℕ)
    (hne : g ≠ h) :
    Disjoint (lowerGpfFiber M CL CU g) (lowerGpfFiber M CL CU h)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro R hR hS`. S01 §12 registers this declaration at local stage index 44.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 44); S01 Appendix A.4 — S05 §7

#### PR-059-139 — ESR3 — `pairRadii_card_eq_lowerGpf_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairRadii_card_eq_lowerGpf_sum (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card =
      ∑ g ∈ (pairRadii M CL CU).image
        (fun R => nativeGreatestPrimeFactor (lowerEndpoint M R)),
        (lowerGpfFiber M CL CU g).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.card_eq_sum_card_fiberwise intro R hR`. S01 §12 registers this declaration at local stage index 45.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 45); S01 Appendix A.4 — S05 §7

#### PR-059-140 — ESR3 — `pair_residue_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_residue_sum {M R t : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % t + upperEndpoint M R % t) % t = (2*M) % t
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by calc (lowerEndpoint M R % t + upperEndpoint M R % t) % t =`. S01 §12 registers this declaration at local stage index 46.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 46); S01 Appendix A.4 — S05 §7

#### PR-059-141 — ESR3 — `pair_residue_mod_four`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_residue_mod_four {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % 4 + upperEndpoint M R % 4) % 4 = (2*M) % 4
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `pair_residue_sum hM hR`. S01 §12 registers this declaration at local stage index 47.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 47); S01 Appendix A.4 — S05 §7

#### PR-059-142 — ESR3 — `pair_residue_mod_twelve`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_residue_mod_twelve {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % 12 + upperEndpoint M R % 12) % 12 = (2*M) % 12
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `pair_residue_sum hM hR`. S01 §12 registers this declaration at local stage index 48.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 48); S01 Appendix A.4 — S05 §7

#### PR-059-143 — ESR3 — `pair_mod_four_zero_class`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_mod_four_zero_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (2*M) % 4 = 0 ↔
      (lowerEndpoint M R % 4 = 1 ∧ upperEndpoint M R % 4 = 3) ∨
      (lowerEndpoint M R % 4 = 3 ∧ upperEndpoint M R % 4 = 1)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hs := (admitted_pair_geometry hM hR).2.2 have ho := admitted_pair_odd hM hR`. S01 §12 registers this declaration at local stage index 49.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 49); S01 Appendix A.4 — S05 §7

#### PR-059-144 — ESR3 — `pair_mod_four_two_class`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_mod_four_two_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (2*M) % 4 = 2 ↔
      (lowerEndpoint M R % 4 = 1 ∧ upperEndpoint M R % 4 = 1) ∨
      (lowerEndpoint M R % 4 = 3 ∧ upperEndpoint M R % 4 = 3)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hs := (admitted_pair_geometry hM hR).2.2 have ho := admitted_pair_odd hM hR`. S01 §12 registers this declaration at local stage index 50.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 50); S01 Appendix A.4 — S05 §7

#### PR-059-145 — ESR3 — `pair_product_mod_four_of_zero_class`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_product_mod_four_of_zero_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hc : (2*M) % 4 = 0) : reflectedProduct M R % 4 = 3
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rcases (pair_mod_four_zero_class hM hR).mp hc with h | h · calc`. S01 §12 registers this declaration at local stage index 51.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 51); S01 Appendix A.4 — S05 §7

#### PR-059-146 — ESR3 — `pair_product_mod_four_of_two_class`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pair_product_mod_four_of_two_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hc : (2*M) % 4 = 2) : reflectedProduct M R % 4 = 1
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rcases (pair_mod_four_two_class hM hR).mp hc with h | h · calc`. S01 §12 registers this declaration at local stage index 52.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 52); S01 Appendix A.4 — S05 §7

#### PR-059-147 — ESR3 — `mem_placedSpeciesPairRadii_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_placedSpeciesPairRadii_iff {M R : ℕ}
    {ab : NamedArithmeticSpecies × NamedArithmeticSpecies} {CL CU : Finset ℕ} :
    R ∈ placedSpeciesPairRadii M ab CL CU ↔
      R ∈ speciesCell M ab ∧
      lowerEndpoint M R ∈ CL ∧ upperEndpoint M R ∈ CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [placedSpeciesPairRadii, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 53.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 53); S01 Appendix A.4 — S05 §7

#### PR-059-148 — ESR3 — `placedSpeciesPairRadii_subset_cell`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_subset_cell (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆ speciesCell M ab
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR exact (mem_placedSpeciesPairRadii_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 54.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 54); S01 Appendix A.4 — S05 §7

#### PR-059-149 — ESR3 — `placedSpeciesPairRadii_subset_pair`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_subset_pair (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆ pairRadii M CL CU
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨hs, hl, hu⟩ := mem_placedSpeciesPairRadii_iff.mp hR`. S01 §12 registers this declaration at local stage index 55.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 55); S01 Appendix A.4 — S05 §7

#### PR-059-150 — ESR3 — `placedSpeciesPairRadii_card_le_cell`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_card_le_cell (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ (speciesCell M ab).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (placedSpeciesPairRadii_subset_cell M ab CL CU)`. S01 §12 registers this declaration at local stage index 56.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 56); S01 Appendix A.4 — S05 §7

#### PR-059-151 — ESR3 — `placedSpeciesPairRadii_card_le_pair`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_card_le_pair (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ (pairRadii M CL CU).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (placedSpeciesPairRadii_subset_pair M ab CL CU)`. S01 §12 registers this declaration at local stage index 57.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 57); S01 Appendix A.4 — S05 §7

#### PR-059-152 — ESR3 — `placedSpeciesPairRadii_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_disjoint {M : ℕ}
    {ab cd : NamedArithmeticSpecies × NamedArithmeticSpecies} (hne : ab ≠ cd)
    (CL CU DL DU : Finset ℕ) :
    Disjoint (placedSpeciesPairRadii M ab CL CU)
      (placedSpeciesPairRadii M cd DL DU)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(speciesCell_disjoint_of_ne hne).mono (placedSpeciesPairRadii_subset_cell M ab CL CU) (placedSpeciesPairRadii_subset_cell M cd DL DU)`. S01 §12 registers this declaration at local stage index 58.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 58); S01 Appendix A.4 — S05 §7

#### PR-059-153 — ESR3 — `placedSpeciesPairRadii_card_le_min`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_card_le_min {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ min CL.card CU.card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(placedSpeciesPairRadii_card_le_pair M ab CL CU).trans (pairRadii_card_le_min hM CL CU)`. S01 §12 registers this declaration at local stage index 59.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 59); S01 Appendix A.4 — S05 §7

#### PR-059-154 — ESR3 — `placedSpeciesPairRadii_odd_floor_envelope`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_odd_floor_envelope {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆
      radiusFloorEnvelope M (oddSpeciesMinimum ab.1) (oddSpeciesMinimum ab.2)
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR have hs := (mem_placedSpeciesPairRadii_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 60.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 60); S01 Appendix A.4 — S05 §7

#### PR-059-155 — ESR3 — `placedSpeciesPairRadii_card_le_odd_envelope`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedSpeciesPairRadii_card_le_odd_envelope {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤
      (radiusFloorEnvelope M (oddSpeciesMinimum ab.1)
        (oddSpeciesMinimum ab.2)).card
```

**Hypotheses / scope:** All admissible midpoint, parity-space, endpoint-carrier, finite-filter, GPF and species inputs satisfying the displayed Lean hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.4 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (placedSpeciesPairRadii_odd_floor_envelope hM ab CL CU) end FiveUP.TrackF.ExactSpecies.PhysicalSignaturePlacementESR3`. S01 §12 registers this declaration at local stage index 61.

**Method / project relationship:** ESR1/ESR2 integer species → Track A physical midpoint/radius placement, GPF fibers, and reflected CRT residue families.

**Source:** S01 §12 (ESR3 theorem 61); S01 Appendix A.4 — S05 §7

#### PR-059-156 — ESR4 — `mem_properSupport_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_properSupport_iff {J : Finset ℕ} {n q : ℕ} :
    q ∈ properSupport J n ↔ q ∈ J ∧ v58PrimeProperStrike n q
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by constructor · intro h`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 1); S01 Appendix A.5 — S04 theorem record

#### PR-059-157 — ESR4 — `properSupport_subset_horizon`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_subset_horizon (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq exact (mem_properSupport_iff.mp hq).1`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 2); S01 Appendix A.5 — S04 theorem record

#### PR-059-158 — ESR4 — `properSupport_subset_native`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_subset_native (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ nativePrimeSupport n
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq exact (Finset.mem_filter.mp hq).1`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 3); S01 Appendix A.5 — S04 theorem record

#### PR-059-159 — ESR4 — `properSupport_member_prime`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_member_prime {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : Nat.Prime q
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(mem_properSupport_iff.mp hq).2.1`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 4); S01 Appendix A.5 — S04 theorem record

#### PR-059-160 — ESR4 — `properSupport_member_divides`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_member_divides {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q ∣ n
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(mem_properSupport_iff.mp hq).2.2.1`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 5); S01 Appendix A.5 — S04 theorem record

#### PR-059-161 — ESR4 — `properSupport_member_strict`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_member_strict {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q < n
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `(mem_properSupport_iff.mp hq).2.2.2`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 6); S01 Appendix A.5 — S04 theorem record

#### PR-059-162 — ESR4 — `properSupport_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K) (n : ℕ) :
    properSupport J n ⊆ properSupport K n
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq obtain ⟨hj, hp⟩ := mem_properSupport_iff.mp hq`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 7); S01 Appendix A.5 — S04 theorem record

#### PR-059-163 — ESR4 — `properSupport_card_le_horizon`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem properSupport_card_le_horizon (J : Finset ℕ) (n : ℕ) :
    (properSupport J n).card ≤ J.card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (properSupport_subset_horizon J n) /-- Distinct proper-prime support across both physical endpoints. -/`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 8); S01 Appendix A.5 — S04 theorem record

#### PR-059-164 — ESR4 — `mem_pairProperSupport_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_pairProperSupport_iff {M R q : ℕ} {J : Finset ℕ} :
    q ∈ pairProperSupport M R J ↔ q ∈ J ∧ v58RayProperStrike M R q
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by constructor · intro h`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 9); S01 Appendix A.5 — S04 theorem record

#### PR-059-165 — ESR4 — `pairProperSupport_subset_horizon`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairProperSupport_subset_horizon (M R : ℕ) (J : Finset ℕ) :
    pairProperSupport M R J ⊆ J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq exact (mem_pairProperSupport_iff.mp hq).1`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 10); S01 Appendix A.5 — S04 theorem record

#### PR-059-166 — ESR4 — `pairProperSupport_card_le_horizon`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairProperSupport_card_le_horizon (M R : ℕ) (J : Finset ℕ) :
    (pairProperSupport M R J).card ≤ J.card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (pairProperSupport_subset_horizon M R J)`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 11); S01 Appendix A.5 — S04 theorem record

#### PR-059-167 — ESR4 — `pairProperSupport_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairProperSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K)
    (M R : ℕ) : pairProperSupport M R J ⊆ pairProperSupport M R K
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq obtain ⟨hJ, hStrike⟩ := mem_pairProperSupport_iff.mp hq`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 12); S01 Appendix A.5 — S04 theorem record

#### PR-059-168 — ESR4 — `mem_stageIncidences_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_stageIncidences_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageIncidences M S J ↔
      (R,q) ∈ v58RawAntiShieldIncidences M ∧ R ∈ S ∧ q ∈ J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [stageIncidences, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 13); S01 Appendix A.5 — S04 theorem record

#### PR-059-169 — ESR4 — `stageIncidences_subset_raw`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageIncidences_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageIncidences M S J ⊆ v58RawAntiShieldIncidences M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro rq h exact (Finset.mem_filter.mp h).1`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 14); S01 Appendix A.5 — S04 theorem record

#### PR-059-170 — ESR4 — `stageIncidences_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageIncidences_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageIncidences M S J ⊆ stageIncidences M T K
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro rq h obtain ⟨hraw, hs, hj⟩ := Finset.mem_filter.mp h`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 15); S01 Appendix A.5 — S04 theorem record

#### PR-059-171 — ESR4 — `stageCovered_subset_carrier`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_subset_carrier (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ S
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨rq, h, heq⟩ := Finset.mem_image.mp hR`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 16); S01 Appendix A.5 — S04 theorem record

#### PR-059-172 — ESR4 — `stageCovered_subset_raw`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v58RawCoveredRays M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨rq, h, heq⟩ := Finset.mem_image.mp hR`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 17); S01 Appendix A.5 — S04 theorem record

#### PR-059-173 — ESR4 — `stageCovered_subset_physical`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_subset_physical (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v56PhysicalOffsets M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR obtain ⟨rq, h, heq⟩ := Finset.mem_image.mp hR`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 18); S01 Appendix A.5 — S04 theorem record

#### PR-059-174 — ESR4 — `stageCovered_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageCovered M S J ⊆ stageCovered M T K
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R h obtain ⟨rq, hrq, heq⟩ := Finset.mem_image.mp h`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 19); S01 Appendix A.5 — S04 theorem record

#### PR-059-175 — ESR4 — `mem_stageRayFiber_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_stageRayFiber_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageRayFiber M S J R ↔ (R,q) ∈ stageIncidences M S J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp [stageRayFiber]`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 20); S01 Appendix A.5 — S04 theorem record

#### PR-059-176 — ESR4 — `stageRayFiber_nonempty_iff_covered`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageRayFiber_nonempty_iff_covered (M : ℕ) (S J : Finset ℕ)
    (R : ℕ) :
    (stageRayFiber M S J R).Nonempty ↔ R ∈ stageCovered M S J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by constructor · rintro ⟨rq, hrq⟩`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 21); S01 Appendix A.5 — S04 theorem record

#### PR-059-177 — ESR4 — `stageRayFiber_card_pos`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageRayFiber_card_pos (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    1 ≤ (stageRayFiber M S J R).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact Finset.card_pos.mpr ((stageRayFiber_nonempty_iff_covered M S J R).mpr hR)`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 22); S01 Appendix A.5 — S04 theorem record

#### PR-059-178 — ESR4 — `stageRayFiber_one_plus_excess`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageRayFiber_one_plus_excess (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    (stageRayFiber M S J R).card =
      1 + ((stageRayFiber M S J R).card - 1)
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := stageRayFiber_card_pos M S J hR omega`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 23); S01 Appendix A.5 — S04 theorem record

#### PR-059-179 — ESR4 — `stage_raw_card_eq_fiber_sum`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stage_raw_card_eq_fiber_sum (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      ∑ R ∈ stageCovered M S J, (stageRayFiber M S J R).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold stageCovered stageRayFiber apply Finset.card_eq_sum_card_fiberwise`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 24); S01 Appendix A.5 — S04 theorem record

#### PR-059-180 — ESR4 — `stage_card_eq_covered_add_excess`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stage_card_eq_covered_add_excess (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      (stageCovered M S J).card + stageExcess M S J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by calc (stageIncidences M S J).card =`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 25); S01 Appendix A.5 — S04 theorem record

#### PR-059-181 — ESR4 — `stage_covered_card_le_raw`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stage_covered_card_le_raw (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ (stageIncidences M S J).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := stage_card_eq_covered_add_excess M S J omega`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 26); S01 Appendix A.5 — S04 theorem record

#### PR-059-182 — ESR4 — `stage_covered_card_le_carrier`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stage_covered_card_le_carrier (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ S.card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (stageCovered_subset_carrier M S J) /-- Equivalence between native endpoint proper support and full-stage raw strike. -/`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 27); S01 Appendix A.5 — S04 theorem record

#### PR-059-183 — ESR4 — `stage_incidence_iff_pairProperSupport`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stage_incidence_iff_pairProperSupport {M R q : ℕ} {S J : Finset ℕ}
    (hM : 3 ≤ M) (hS : R ∈ S) (hR : R ∈ v56PhysicalOffsets M) :
    (R,q) ∈ stageIncidences M S J ↔ q ∈ pairProperSupport M R J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by constructor · intro h`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 28); S01 Appendix A.5 — S04 theorem record

#### PR-059-184 — ESR4 — `full_stage_eq_raw`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_eq_raw (M : ℕ) :
    stageIncidences M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawAntiShieldIncidences M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.ext intro rq`. S01 §12 registers this declaration at local stage index 29.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 29); S01 Appendix A.5 — S04 theorem record

#### PR-059-185 — ESR4 — `full_stage_covered_eq_raw`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_covered_eq_raw (M : ℕ) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawCoveredRays M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold stageCovered v58RawCoveredRays rw [full_stage_eq_raw M]`. S01 §12 registers this declaration at local stage index 30.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 30); S01 Appendix A.5 — S04 theorem record

#### PR-059-186 — ESR4 — `full_stage_covered_eq_blocked`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_covered_eq_blocked (M : ℕ) (hM : 3 ≤ M) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58ProperBlockedOffsets M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [full_stage_covered_eq_raw M] exact v58_raw_projection_eq_proper M hM`. S01 §12 registers this declaration at local stage index 31.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 31); S01 Appendix A.5 — S04 theorem record

#### PR-059-187 — ESR4 — `full_stage_fiber_eq_v59`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_fiber_eq_v59 (M R : ℕ) :
    stageRayFiber M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) R =
      v59RawRayFiber M R
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold stageRayFiber v59RawRayFiber rw [full_stage_eq_raw M]`. S01 §12 registers this declaration at local stage index 32.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 32); S01 Appendix A.5 — S04 theorem record

#### PR-059-188 — ESR4 — `full_stage_excess_eq_v59c`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_excess_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v59cRedundancyExcess M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold stageExcess v59cRedundancyExcess rw [full_stage_covered_eq_blocked M hM]`. S01 §12 registers this declaration at local stage index 33.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 33); S01 Appendix A.5 — S04 theorem record

#### PR-059-189 — ESR4 — `full_stage_balance_eq_v59c`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem full_stage_balance_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    (v58RawAntiShieldIncidences M).card =
      (v58ProperBlockedOffsets M).card +
        stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M))
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [full_stage_excess_eq_v59c M hM] exact v59c_raw_eq_blocked_plus_excess M hM`. S01 §12 registers this declaration at local stage index 34.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 34); S01 Appendix A.5 — S04 theorem record

#### PR-059-190 — ESR4 — `stageIncidences_union`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageIncidences_union (M : ℕ) (S T J : Finset ℕ) :
    stageIncidences M (S ∪ T) J =
      stageIncidences M S J ∪ stageIncidences M T J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext rq simp only [stageIncidences, Finset.mem_union, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 35.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 35); S01 Appendix A.5 — S04 theorem record

#### PR-059-191 — ESR4 — `stageCovered_union`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_union (M : ℕ) (S T J : Finset ℕ) :
    stageCovered M (S ∪ T) J =
      stageCovered M S J ∪ stageCovered M T J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold stageCovered rw [stageIncidences_union, Finset.image_union]`. S01 §12 registers this declaration at local stage index 36.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 36); S01 Appendix A.5 — S04 theorem record

#### PR-059-192 — ESR4 — `stageIncidences_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageIncidences_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageIncidences M S J) (stageIncidences M T J)
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro rq hS hT`. S01 §12 registers this declaration at local stage index 37.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 37); S01 Appendix A.5 — S04 theorem record

#### PR-059-193 — ESR4 — `stageCovered_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageCovered M S J) (stageCovered M T J)
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro R hS hT`. S01 §12 registers this declaration at local stage index 38.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 38); S01 Appendix A.5 — S04 theorem record

#### PR-059-194 — ESR4 — `stageIncidences_card_union_of_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageIncidences_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageIncidences M (S ∪ T) J).card =
      (stageIncidences M S J).card + (stageIncidences M T J).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [stageIncidences_union] exact Finset.card_union_of_disjoint (stageIncidences_disjoint hST M J)`. S01 §12 registers this declaration at local stage index 39.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 39); S01 Appendix A.5 — S04 theorem record

#### PR-059-195 — ESR4 — `stageCovered_card_union_of_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageCovered_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageCovered M (S ∪ T) J).card =
      (stageCovered M S J).card + (stageCovered M T J).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [stageCovered_union] exact Finset.card_union_of_disjoint (stageCovered_disjoint hST M J)`. S01 §12 registers this declaration at local stage index 40.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 40); S01 Appendix A.5 — S04 theorem record

#### PR-059-196 — ESR4 — `stageExcess_union_of_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem stageExcess_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    stageExcess M (S ∪ T) J = stageExcess M S J + stageExcess M T J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h0 := stage_card_eq_covered_add_excess M (S ∪ T) J have h1 := stage_card_eq_covered_add_excess M S J`. S01 §12 registers this declaration at local stage index 41.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 41); S01 Appendix A.5 — S04 theorem record

#### PR-059-197 — ESR4 — `pairStageCovered_subset_pair`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairStageCovered_subset_pair (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageCovered M CL CU J ⊆ pairRadii M CL CU
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stageCovered_subset_carrier M (pairRadii M CL CU) J`. S01 §12 registers this declaration at local stage index 42.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 42); S01 Appendix A.5 — S04 theorem record

#### PR-059-198 — ESR4 — `pairStageCovered_card_le_pair`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairStageCovered_card_le_pair (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ (pairRadii M CL CU).card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stage_covered_card_le_carrier M (pairRadii M CL CU) J`. S01 §12 registers this declaration at local stage index 43.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 43); S01 Appendix A.5 — S04 theorem record

#### PR-059-199 — ESR4 — `pairStageCovered_card_le_min`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairStageCovered_card_le_min {M : ℕ} (hM : 3 ≤ M)
    (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ min CL.card CU.card
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (pairStageCovered_card_le_pair M CL CU J).trans (pairRadii_card_le_min hM CL CU)`. S01 §12 registers this declaration at local stage index 44.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 44); S01 Appendix A.5 — S04 theorem record

#### PR-059-200 — ESR4 — `pairStage_balance`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairStage_balance (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageIncidences M CL CU J).card =
      (pairStageCovered M CL CU J).card + pairStageExcess M CL CU J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stage_card_eq_covered_add_excess M (pairRadii M CL CU) J`. S01 §12 registers this declaration at local stage index 45.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 45); S01 Appendix A.5 — S04 theorem record

#### PR-059-201 — ESR4 — `pairStage_subset_full`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem pairStage_subset_full (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageIncidences M CL CU J ⊆ v58RawAntiShieldIncidences M
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stageIncidences_subset_raw M (pairRadii M CL CU) J`. S01 §12 registers this declaration at local stage index 46.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 46); S01 Appendix A.5 — S04 theorem record

#### PR-059-202 — ESR4 — `lowerGpf_stage_disjoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem lowerGpf_stage_disjoint {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    Disjoint (stageIncidences M (lowerGpfFiber M CL CU g) J)
      (stageIncidences M (lowerGpfFiber M CL CU h) J)
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stageIncidences_disjoint (lowerGpfFiber_disjoint CL CU hne) M J`. S01 §12 registers this declaration at local stage index 47.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 47); S01 Appendix A.5 — S04 theorem record

#### PR-059-203 — ESR4 — `lowerGpf_stage_excess_union`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem lowerGpf_stage_excess_union {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    stageExcess M (lowerGpfFiber M CL CU g ∪ lowerGpfFiber M CL CU h) J =
      stageExcess M (lowerGpfFiber M CL CU g) J +
        stageExcess M (lowerGpfFiber M CL CU h) J
```

**Hypotheses / scope:** All displayed finite physical radius/prime-horizon sets and proper-support/incidence keys under each theorem’s typed conditions. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.5 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact stageExcess_union_of_disjoint (lowerGpfFiber_disjoint CL CU hne) M J`. S01 §12 registers this declaration at local stage index 48.

**Method / project relationship:** ESR3 physical pairs + Track BC proper-prime incidence → exact distinct coverage and multiplicity-excess ledgers.

**Source:** S01 §12 (ESR4 theorem 48); S01 Appendix A.5 — S04 theorem record

#### PR-059-204 — ESR5 — `covered_card_eq_raw_sub_excess`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem covered_card_eq_raw_sub_excess (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card =
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := pairStage_balance M CL CU J omega`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 1); S01 Appendix A.6 — S03 theorem record

#### PR-059-205 — ESR5 — `mem_placedOwnerMultipliers_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_placedOwnerMultipliers_iff {M N D r q : ℕ}
    {S CL CU J : Finset ℕ} :
    q ∈ placedOwnerMultipliers M N D r S CL CU J ↔
      q ∈ ESBoundedOwnerMultipliers M N D r S ∧
        ∃ R ∈ pairStageCovered M CL CU J,
          upperEndpoint M R = q * r
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [placedOwnerMultipliers, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 2); S01 Appendix A.6 — S03 theorem record

#### PR-059-206 — ESR5 — `placedOwner_subset_accepted`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedOwner_subset_accepted (M N D r : ℕ) (S CL CU J : Finset ℕ) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      ESBoundedOwnerMultipliers M N D r S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq exact (mem_placedOwnerMultipliers_iff.mp hq).1`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 3); S01 Appendix A.6 — S03 theorem record

#### PR-059-207 — ESR5 — `placedOwner_card_le_accepted`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedOwner_card_le_accepted (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (ESBoundedOwnerMultipliers M N D r S).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (placedOwner_subset_accepted M N D r S CL CU J)`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 4); S01 Appendix A.6 — S03 theorem record

#### PR-059-208 — ESR5 — `placedOwner_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedOwner_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      placedOwnerMultipliers M N D r S DL DU K
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq obtain ⟨hOld,R,hR,hEq⟩ := mem_placedOwnerMultipliers_iff.mp hq`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 5); S01 Appendix A.6 — S03 theorem record

#### PR-059-209 — ESR5 — `placedOwner_card_mono`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedOwner_card_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (placedOwnerMultipliers M N D r S DL DU K).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `Finset.card_le_card (placedOwner_mono hCL hCU hJK) /-- A stage source certificate assigns every actual ordered prime source to a`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 6); S01 Appendix A.6 — S03 theorem record

#### PR-059-210 — ESR5 — `sourceCertificate_of_image`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem sourceCertificate_of_image (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : orderedPrimeCofactorSources M N r ⊆
      (placedOwnerMultipliers M N D r S CL CU J).image
        (fun q => 2 * M - q * r)) :
    SourceStageCertificate M N D r S CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro p hp obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp (h hp)`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 7); S01 Appendix A.6 — S03 theorem record

#### PR-059-211 — ESR5 — `sourceCertificate_of_placed_accepted_owners`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem sourceCertificate_of_placed_accepted_owners
    (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hPlace : ∀ q ∈ ESBoundedOwnerMultipliers M N D r S,
      (2*M-q*r) ∈ orderedPrimeCofactorSources M N r →
        ∃ R ∈ pairStageCovered M CL CU J,
          upperEndpoint M R = q*r) :
    SourceStageCertificate M N D r S CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro p hp have hImage := ES_ordered_owner_subset_bounded_image M N D r S hM hN hDN hp`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 8); S01 Appendix A.6 — S03 theorem record

#### PR-059-212 — ESR5 — `radiusCertificate_of_endpoint_placement`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem radiusCertificate_of_endpoint_placement (M N r : ℕ)
    (CL CU J : Finset ℕ)
    (h : ∀ p ∈ orderedPrimeCofactorSources M N r,
      ∃ R ∈ pairStageCovered M CL CU J, lowerEndpoint M R = p) :
    RadiusStageCertificate M N r CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro p hp obtain ⟨R,hR,hEq⟩ := h p hp`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 9); S01 Appendix A.6 — S03 theorem record

#### PR-059-213 — ESR5 — `placedOwner_reflection_injOn`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem placedOwner_reflection_injOn (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    Set.InjOn (fun q : ℕ => 2*M-q*r)
      (placedOwnerMultipliers M N D r S CL CU J : Set ℕ)
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro q hq t ht heq exact ES_bounded_reflection_injOn M N D r S`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 10); S01 Appendix A.6 — S03 theorem record

#### PR-059-214 — ESR5 — `source_card_le_placed_owner`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem source_card_le_placed_owner (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : SourceStageCertificate M N D r S CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hSub : orderedPrimeCofactorSources M N r ⊆ (placedOwnerMultipliers M N D r S CL CU J).image`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 11); S01 Appendix A.6 — S03 theorem record

#### PR-059-215 — ESR5 — `source_card_le_stage_covered`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem source_card_le_stage_covered (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageCovered M CL CU J).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hSub : orderedPrimeCofactorSources M N r ⊆ (pairStageCovered M CL CU J).image (lowerEndpoint M) := by`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 12); S01 Appendix A.6 — S03 theorem record

#### PR-059-216 — ESR5 — `source_card_le_raw_sub_excess`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem source_card_le_raw_sub_excess (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [← covered_card_eq_raw_sub_excess M CL CU J] exact source_card_le_stage_covered M N r CL CU J hM h`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 13); S01 Appendix A.6 — S03 theorem record

#### PR-059-217 — ESR5 — `refinedStageCost_le_ESBounded`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedStageCost_le_ESBounded (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ ESBoundedStageCost M N D r S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold refinedStageCost exact min_le_left _ _`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 14); S01 Appendix A.6 — S03 theorem record

#### PR-059-218 — ESR5 — `refinedStageCost_le_placed`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedStageCost_le_placed (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold refinedStageCost exact (min_le_right _ _).trans (min_le_left _ _)`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 15); S01 Appendix A.6 — S03 theorem record

#### PR-059-219 — ESR5 — `refinedStageCost_le_covered`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedStageCost_le_covered (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageCovered M CL CU J).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold refinedStageCost exact (min_le_right _ _).trans (min_le_right _ _)`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 16); S01 Appendix A.6 — S03 theorem record

#### PR-059-220 — ESR5 — `refinedStageCost_le_raw_sub_excess`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedStageCost_le_raw_sub_excess (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [← covered_card_eq_raw_sub_excess M CL CU J] exact refinedStageCost_le_covered M N D r S CL CU J`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 17); S01 Appendix A.6 — S03 theorem record

#### PR-059-221 — ESR5 — `refinedStageCost_le_factor`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedStageCost_le_factor (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ factorCappedStageCost M N D r S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (refinedStageCost_le_ESBounded M N D r S CL CU J).trans (ES_bounded_stage_le_factor_stage M N D r S)`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 18); S01 Appendix A.6 — S03 theorem record

#### PR-059-222 — ESR5 — `source_card_le_refinedStageCost`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem source_card_le_refinedStageCost (M N D r : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hr : r ∈ freshTailWindowGPFStages M N)
    (hSource : SourceStageCertificate M N D r S CL CU J)
    (hRadius : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      refinedStageCost M N D r S CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hOld := ES_owner_card_le_bounded_stage M N D r S hM hN hDN hr have hPlaced := source_card_le_placed_owner M N D r S CL CU J hSource`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 19); S01 Appendix A.6 — S03 theorem record

#### PR-059-223 — ESR5 — `refinedCapacity_le_ESBounded`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedCapacity_le_ESBounded (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ ESBoundedCapacity M N D S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold refinedCapacity ESBoundedCapacity apply Finset.sum_le_sum`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 20); S01 Appendix A.6 — S03 theorem record

#### PR-059-224 — ESR5 — `refinedCapacity_le_factor`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedCapacity_le_factor (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ factorCappedCapacity M N D S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact (refinedCapacity_le_ESBounded M N D S CL CU J).trans (ES_bounded_capacity_le_accepted M N D S)`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 21); S01 Appendix A.6 — S03 theorem record

#### PR-059-225 — ESR5 — `fresh_tail_card_le_refinedCapacity`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem fresh_tail_card_le_refinedCapacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    (freshTailBlocked M N).card ≤ refinedCapacity M N D S CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [freshTail_card_eq_sum_ordered_prime_cofactors M N hM hcut] unfold refinedCapacity`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 22); S01 Appendix A.6 — S03 theorem record

#### PR-059-226 — ESR5 — `refinedCapacity_add_credit`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedCapacity_add_credit (M N D : ℕ) (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      refinedEffectiveCredit M N D S CL CU J = ESBoundedCapacity M N D S
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := refinedCapacity_le_ESBounded M N D S CL CU J unfold refinedEffectiveCredit`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 23); S01 Appendix A.6 — S03 theorem record

#### PR-059-227 — ESR5 — `refinedCapacity_add_total_effective_credit`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedCapacity_add_total_effective_credit (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      (factorEffectiveCredit M N D S +
        ESActivationEffectiveCredit M N D S +
          refinedEffectiveCredit M N D S CL CU J) =
      resonanceCappedCapacity M N D
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := refinedCapacity_add_credit M N D S CL CU J have hOld := ES_bounded_capacity_add_existing_effective_credit M N D S`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 24); S01 Appendix A.6 — S03 theorem record

#### PR-059-228 — ESR5 — `refinedCapacity_native_lower_improves`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem refinedCapacity_native_lower_improves (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    es12c6Demand M N - ESBoundedCapacity M N D S ≤
      es12c6Demand M N - refinedCapacity M N D S CL CU J
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have h := refinedCapacity_le_ESBounded M N D S CL CU J omega`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 25); S01 Appendix A.6 — S03 theorem record

#### PR-059-229 — ESR5 — `goldbach_card_lower_of_refined_capacity`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem goldbach_card_lower_of_refined_capacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    es12c6Demand M N - refinedCapacity M N D S CL CU J ≤
      (UnitProgression.goldbachSet M).card
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact goldbach_card_lower_of_baseSafe_estimates hM (es12c6_demand_lower_bound M N hM hN hActive hcut)`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 26); S01 Appendix A.6 — S03 theorem record

#### PR-059-230 — ESR5 — `goldbach_of_refined_capacity_gap`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem goldbach_of_refined_capacity_gap (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J)
    (hGap : refinedCapacity M N D S CL CU J < es12c6Demand M N) :
    (UnitProgression.goldbachSet M).Nonempty
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.card_pos.mp have h := goldbach_card_lower_of_refined_capacity`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 27); S01 Appendix A.6 — S03 theorem record

#### PR-059-231 — ESR5 — `goldbach_of_refined_credit_gap`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem goldbach_of_refined_credit_gap (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J)
    (hGap : resonanceCappedCapacity M N D < es12c6Demand M N +
      factorEffectiveCredit M N D S +
      ESActivationEffectiveCredit M N D S +
      refinedEffectiveCredit M N D S CL CU J) :
    (UnitProgression.goldbachSet M).Nonempty
```

**Hypotheses / scope:** All native finite stage/source/capacity inputs under the explicitly stated source certificates and numerical-window hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.6 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply goldbach_of_refined_capacity_gap M N D S CL CU J hM hN hActive hDN hcut hCert`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** ESR4 stage coverage + ES12C6 demand → source-certified refined cost, effective credits and conditional Goldbach capacity.

**Source:** S01 §12 (ESR5 theorem 28); S01 Appendix A.6 — S03 theorem record

#### PR-059-232 — ESR6 — `card_sdiff_inter`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem card_sdiff_inter (A B : Finset ℕ) :
    (A \ B).card + (A ∩ B).card = A.card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hd : Disjoint (A \ B) (A ∩ B) := by apply Finset.disjoint_left.mpr`. S01 §12 registers this declaration at local stage index 1.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 1); S01 Appendix A.7 — S02 §5

#### PR-059-233 — ESR6 — `card_exchange`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem card_exchange (A B : Finset ℕ) :
    B.card + (A \ B).card = A.card + (B \ A).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hA := card_sdiff_inter A B have hB := card_sdiff_inter B A`. S01 §12 registers this declaration at local stage index 2.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 2); S01 Appendix A.7 — S02 §5

#### PR-059-234 — ESR6 — `transportedPopulation_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem transportedPopulation_card (A : Finset ℕ) (k : ℕ) :
    (transportedPopulation A k).card = A.card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by unfold transportedPopulation apply Finset.card_image_of_injOn`. S01 §12 registers this declaration at local stage index 3.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 3); S01 Appendix A.7 — S02 §5

#### PR-059-235 — ESR6 — `transportedPopulation_subset_carried`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem transportedPopulation_subset_carried (M k : ℕ) (A : Finset ℕ)
    (hA : A ⊆ physicalRadii M) :
    transportedPopulation A k ⊆ carriedRadii M k
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro T hT obtain ⟨R, hR, hEq⟩ := Finset.mem_image.mp hT`. S01 §12 registers this declaration at local stage index 4.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 4); S01 Appendix A.7 — S02 §5

#### PR-059-236 — ESR6 — `carriedPart_disjoint_entrantPart`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem carriedPart_disjoint_entrantPart (M k : ℕ) (B : Finset ℕ) :
    Disjoint (carriedPart M k B) (entrantPart M k B)
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.disjoint_left.mpr intro R hC hE`. S01 §12 registers this declaration at local stage index 5.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 5); S01 Appendix A.7 — S02 §5

#### PR-059-237 — ESR6 — `population_partition`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem population_partition (M k : ℕ) (B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B = carriedPart M k B ∪ entrantPart M k B
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by ext R constructor`. S01 §12 registers this declaration at local stage index 6.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 6); S01 Appendix A.7 — S02 §5

#### PR-059-238 — ESR6 — `population_card_split`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem population_card_split (M k : ℕ) (B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B.card = (carriedPart M k B).card + (entrantPart M k B).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by calc B.card = (carriedPart M k B ∪ entrantPart M k B).card :=`. S01 §12 registers this declaration at local stage index 7.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 7); S01 Appendix A.7 — S02 §5

#### PR-059-239 — ESR6 — `population_signed_balance`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem population_signed_balance (M k : ℕ) (A B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B.card + (populationLoss M k A B).card =
      A.card + (populationGain M k A B).card +
        (entrantPart M k B).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by have hSplit := population_card_split M k B hB have hExchange := card_exchange (transportedPopulation A k) (carriedPart M k B)`. S01 §12 registers this declaration at local stage index 8.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 8); S01 Appendix A.7 — S02 §5

#### PR-059-240 — ESR6 — `witness_subset_physical`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem witness_subset_physical (M : ℕ) :
    witnessRadii M ⊆ physicalRadii M
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR exact ((mem_witnessRadii_iff M R).mp hR).1`. S01 §12 registers this declaration at local stage index 9.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 9); S01 Appendix A.7 — S02 §5

#### PR-059-241 — ESR6 — `witness_signed_balance`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem witness_signed_balance (M k : ℕ) (hM : 3 ≤ M) :
    (witnessRadii (M + k)).card +
      (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card =
    (witnessRadii M).card +
      (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card +
      (entrantPart M k (witnessRadii (M + k))).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact population_signed_balance M k (witnessRadii M) (witnessRadii (M + k)) (witness_subset_physical (M + k))`. S01 §12 registers this declaration at local stage index 10.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 10); S01 Appendix A.7 — S02 §5

#### PR-059-242 — ESR6 — `witnessed_source_carried`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem witnessed_source_carried (M k : ℕ) :
    transportedPopulation (witnessRadii M) k ⊆ carriedRadii M k
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `transportedPopulation_subset_carried M k (witnessRadii M) (witness_subset_physical M)`. S01 §12 registers this declaration at local stage index 11.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 11); S01 Appendix A.7 — S02 §5

#### PR-059-243 — ESR6 — `witness_loss_bound`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem witness_loss_bound (M k : ℕ) :
    (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤
      (witnessRadii M).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by calc (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤`. S01 §12 registers this declaration at local stage index 12.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 12); S01 Appendix A.7 — S02 §5

#### PR-059-244 — ESR6 — `witness_gain_bound`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem witness_gain_bound (M k : ℕ) :
    (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card ≤
      (carriedPart M k (witnessRadii (M + k))).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.card_le_card intro R hR`. S01 §12 registers this declaration at local stage index 13.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 13); S01 Appendix A.7 — S02 §5

#### PR-059-245 — ESR6 — `next_witness_positive_of_signed_certificate`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem next_witness_positive_of_signed_certificate
    (M k gainFloor lossCeiling : ℕ) (hM : 3 ≤ M)
    (hGain : gainFloor ≤
      (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card +
        (entrantPart M k (witnessRadii (M + k))).card)
    (hLoss :
      (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤
        lossCeiling)
    (hNet : lossCeiling < (witnessRadii M).card + gainFloor) :
    (witnessRadii (M + k)).Nonempty
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by apply Finset.card_pos.mp have hb := witness_signed_balance M k hM`. S01 §12 registers this declaration at local stage index 14.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 14); S01 Appendix A.7 — S02 §5

#### PR-059-246 — ESR6 — `retained_lower_endpoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem retained_lower_endpoint (M R k : ℕ) (hRM : R ≤ M) :
    lowerEndpoint (M + k) (R + k) = lowerEndpoint M R
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `transport_lower M R k hRM /-- L3 advances the upper endpoint through the exact even shear. -/`. S01 §12 registers this declaration at local stage index 15.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 15); S01 Appendix A.7 — S02 §5

#### PR-059-247 — ESR6 — `advanced_upper_endpoint`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem advanced_upper_endpoint (M R k : ℕ) :
    upperEndpoint (M + k) (R + k) = upperEndpoint M R + 2 * k
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `transport_upper M R k /-- Product coordinate along a retained physical source. -/`. S01 §12 registers this declaration at local stage index 16.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 16); S01 Appendix A.7 — S02 §5

#### PR-059-248 — ESR6 — `carried_product_shear`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem carried_product_shear (M R k : ℕ) (hM : 3 ≤ M)
    (hR : R ∈ physicalRadii M) :
    productAt (M + k) (R + k) =
      productAt M R + 2 * k * lowerEndpoint M R
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `transport_product M R k hM hR /-- Proper lower support at every finite prime stage is source-preserved. -/`. S01 §12 registers this declaration at local stage index 17.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 17); S01 Appendix A.7 — S02 §5

#### PR-059-249 — ESR6 — `proper_lower_support_preserved`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem proper_lower_support_preserved (M R k : ℕ) (J : Finset ℕ)
    (hRM : R ≤ M) :
    properSupport J (lowerEndpoint (M + k) (R + k)) =
      properSupport J (lowerEndpoint M R)
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by change properSupport J (M + k - (R + k)) = properSupport J (M - R) have hTransport : M + k - (R + k) = M - R := by omega`. S01 §12 registers this declaration at local stage index 18.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 18); S01 Appendix A.7 — S02 §5

#### PR-059-250 — ESR6 — `proper_upper_support_aligned`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem proper_upper_support_aligned {M R k q : ℕ} {J : Finset ℕ}
    (hSupport : q ∈ properSupport J (upperEndpoint M R))
    (hq : q ∣ 2 * k) :
    q ∈ properSupport J (upperEndpoint (M + k) (R + k))
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by obtain ⟨hJ, hProper⟩ := mem_properSupport_iff.mp hSupport have hPhase := (FiveUP.TrackA.GeometricStrikeV091.properZeroPhase_iff_strike`. S01 §12 registers this declaration at local stage index 19.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 19); S01 Appendix A.7 — S02 §5

#### PR-059-251 — ESR6 — `aligned_stage_incidence_transport`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem aligned_stage_incidence_transport
    {M R q k : ℕ} {S T J : Finset ℕ}
    (hM : 3 ≤ M)
    (hInc : (R,q) ∈ stageIncidences M S J)
    (hq : q ∣ 2*k)
    (hT : R+k ∈ T) :
    (R+k,q) ∈ stageIncidences (M+k) T J
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by obtain ⟨hRaw, _hS, hJ⟩ := mem_stageIncidences_iff.mp hInc apply mem_stageIncidences_iff.mpr`. S01 §12 registers this declaration at local stage index 20.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 20); S01 Appendix A.7 — S02 §5

#### PR-059-252 — ESR6 — `transportedPairRadii_subset_new`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem transportedPairRadii_subset_new (M k : ℕ) (hM : 3 ≤ M)
    (CL CU : Finset ℕ) :
    transportedPairRadii M k CL CU ⊆
      pairRadii (M+k) CL (CU.image (fun U => U + 2*k))
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro T hT obtain ⟨R, hR, hEq⟩ := Finset.mem_image.mp hT`. S01 §12 registers this declaration at local stage index 21.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 21); S01 Appendix A.7 — S02 §5

#### PR-059-253 — ESR6 — `transportedPairRadii_card`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem transportedPairRadii_card (M k : ℕ) (CL CU : Finset ℕ) :
    (transportedPairRadii M k CL CU).card = (pairRadii M CL CU).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `transportedPopulation_card (pairRadii M CL CU) k /-- Each carried ESR3 species family satisfies the physical placement bound. -/`. S01 §12 registers this declaration at local stage index 22.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 22); S01 Appendix A.7 — S02 §5

#### PR-059-254 — ESR6 — `transportedPairRadii_card_le_new`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem transportedPairRadii_card_le_new (M k : ℕ) (hM : 3 ≤ M)
    (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤
      (pairRadii (M+k) CL (CU.image (fun U => U+2*k))).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by rw [← transportedPairRadii_card M k CL CU] exact Finset.card_le_card (transportedPairRadii_subset_new M k hM CL CU)`. S01 §12 registers this declaration at local stage index 23.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 23); S01 Appendix A.7 — S02 §5

#### PR-059-255 — ESR6 — `mem_witnessSpecies_iff`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem mem_witnessSpecies_iff {M R : ℕ} {P : ℕ → Prop} :
    R ∈ witnessSpecies M P ↔
      R ∈ witnessRadii M ∧ P (productAt M R)
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by simp only [witnessSpecies, Finset.mem_filter]`. S01 §12 registers this declaration at local stage index 24.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 24); S01 Appendix A.7 — S02 §5

#### PR-059-256 — ESR6 — `species_subset_physical`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem species_subset_physical (M : ℕ) (P : ℕ → Prop) :
    witnessSpecies M P ⊆ physicalRadii M
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by intro R hR exact witness_subset_physical M (mem_witnessSpecies_iff.mp hR).1`. S01 §12 registers this declaration at local stage index 25.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 25); S01 Appendix A.7 — S02 §5

#### PR-059-257 — ESR6 — `species_signed_balance`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem species_signed_balance (M k : ℕ) (P Q : ℕ → Prop) :
    (witnessSpecies (M+k) Q).card +
      (populationLoss M k (witnessSpecies M P) (witnessSpecies (M+k) Q)).card =
    (witnessSpecies M P).card +
      (populationGain M k (witnessSpecies M P) (witnessSpecies (M+k) Q)).card +
      (entrantPart M k (witnessSpecies (M+k) Q)).card
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact population_signed_balance M k (witnessSpecies M P) (witnessSpecies (M+k) Q) (species_subset_physical (M+k) Q)`. S01 §12 registers this declaration at local stage index 26.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 26); S01 Appendix A.7 — S02 §5

#### PR-059-258 — ESR6 — `species_source_product_shear`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem species_source_product_shear (M R k : ℕ) (hM : 3 ≤ M)
    (P : ℕ → Prop) (hR : R ∈ witnessSpecies M P) :
    productAt (M+k) (R+k) = productAt M R + 2*k*lowerEndpoint M R
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `by exact carried_product_shear M R k hM (species_subset_physical M P hR)`. S01 §12 registers this declaration at local stage index 27.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 27); S01 Appendix A.7 — S02 §5

#### PR-059-259 — ESR6 — `advanced_refined_capacity_le_old`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem advanced_refined_capacity_le_old (M k N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity (M+k) N D S CL CU J ≤ FiveUP.UnitModular.TrackC.ESBoundedCapacity (M+k) N D S
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `refinedCapacity_le_ESBounded (M+k) N D S CL CU J /-- ESR5's accepted effective-credit identity remains exact at any advance. -/`. S01 §12 registers this declaration at local stage index 28.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 28); S01 Appendix A.7 — S02 §5

#### PR-059-260 — ESR6 — `advanced_refined_credit_balance`

**Classification:** Source-reported accepted Lean theorem — universal under displayed hypotheses

**Statement:** Exact source declaration:

```lean
theorem advanced_refined_credit_balance (M k N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity (M+k) N D S CL CU J +
      refinedEffectiveCredit (M+k) N D S CL CU J =
        FiveUP.UnitModular.TrackC.ESBoundedCapacity (M+k) N D S
```

**Hypotheses / scope:** All admissible finite physical populations, midpoint advances, source/target species, gain/loss/entrant bounds and transport hypotheses. The Lean declaration above specifies the operative parameters and propositions.

**Arithmetic derivation / reported evidence:** S01 Appendix A.7 reproduces the Lean proof and the ordered foundation-audit declaration. The source proof begins `refinedCapacity_add_credit (M+k) N D S CL CU J end FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6`. S01 §12 registers this declaration at local stage index 29.

**Method / project relationship:** Track A L3/L4 source-preserving shear + ESR3/ESR4/ESR5 → exact signed physical and species witness continuation.

**Source:** S01 §12 (ESR6 theorem 29); S01 Appendix A.7 — S02 §5

#### PR-059-261 — Native profile reconstruction

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $n=\prod_{p\in\operatorname{nativePrimeSupport}(n)}p^{v_p(n)}$.

**Hypotheses / scope:** $n\ge2$.

**Arithmetic derivation / reported evidence:** Unique labelled prime factorization; S01 §2.

**Method / project relationship:** Native species definition underpinning ESR1 realization and ESR2 exponent-depth.

**Source:** S01 §2

#### PR-059-262 — Native support and multiplicity

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $\omega_{5UP}(n)=|S(n)|$ and $\Omega_{5UP}(n)=\sum_{p\in S(n)}v_p(n)$.

**Hypotheses / scope:** $n\ge2$, with $S(n)$ its finite native prime support.

**Arithmetic derivation / reported evidence:** Distinct supported primes and exponent multiplicity give the exact sum/count.

**Method / project relationship:** Typed distinction between species support and exponent depth.

**Source:** S01 §2

#### PR-059-263 — ESR1 choice cardinality

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $|\mathrm{signatureCarriers}(p,k,m)|=\binom{\operatorname{generatorCount}(p)-1}{k-1}\binom{m-1}{k-1}$.

**Hypotheses / scope:** Prime root $p$, $1\le k\le m$ and ESR1 admissible support/cut choice convention.

**Arithmetic derivation / reported evidence:** Select $k-1$ preceding support primes and $k-1$ internal positive composition cuts; ESR1 realization is injective.

**Method / project relationship:** Track A A2 selection → ESR1 integer species.

**Source:** S01 §3

#### PR-059-264 — ESR2 visible prime depth

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $V(n,q,B)=\min(v_q(n),v_q(B))$.

**Hypotheses / scope:** $n,B>0$; prime $q$ and ESR2 native exponent API.

**Arithmetic derivation / reported evidence:** Minimum of source and anchor valuations gives the visible depth.

**Method / project relationship:** PrimeEX modulus-depth coordinates.

**Source:** S01 §4; S06 §3.4

#### PR-059-265 — ESR2 power-frontier equivalence

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $a\le V(n,q,B)\iff q^a\mid n\ \wedge\ q^a\mid B$.

**Hypotheses / scope:** Prime $q$, $n,B>0$, $a\in\mathbb N$.

**Arithmetic derivation / reported evidence:** The minimum valuation exceeds $a$ exactly when each underlying exponent does.

**Method / project relationship:** Anchor and residual prime-power visibility.

**Source:** S01 §4; S06 §4.5

#### PR-059-266 — ESR2 residue transport

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $(n\bmod B)\bmod q^a=n\bmod q^a$.

**Hypotheses / scope:** $B>0$, $q^a\mid B$.

**Arithmetic derivation / reported evidence:** Reduction modulo an integer multiple preserves the finer residue.

**Method / project relationship:** PrimeEX and factorial/primorial anchor transport.

**Source:** S01 §4

#### PR-059-267 — Physical reflected sum and product

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $L=M-R,\ U=M+R,\ L+U=2M,\ LU+R^2=M^2$.

**Hypotheses / scope:** $M\ge3$ and $R$ in the physical parity carrier.

**Arithmetic derivation / reported evidence:** Expand and collect the two reflected factors.

**Method / project relationship:** Track A reflected geometry → ESR3 physically placed species.

**Source:** S01 §2,5

#### PR-059-268 — ESR3 endpoint-carrier injection bound

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $|\mathrm{pairRadii}(M,CL,CU)|\le\min(|CL|,|CU|)$.

**Hypotheses / scope:** $M\ge3$; finite endpoint sets $CL,CU$, physical parity/cutoff rules.

**Arithmetic derivation / reported evidence:** Both radius-to-lower and radius-to-upper endpoint maps are injective.

**Method / project relationship:** Two-sided physical species placement.

**Source:** S01 §5; S05 §2

#### PR-059-269 — ESR3 GPF owner-fiber total

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $|\mathrm{pairRadii}|=\sum_{g\in\mathrm{GPFImage}}|\mathrm{lowerGpfFiber}(g)|$.

**Hypotheses / scope:** Admitted finite pair family and its native lower-endpoint greatest-prime-factor image.

**Arithmetic derivation / reported evidence:** Canonical GPF labels partition the admitted pair radius family into disjoint fibers.

**Method / project relationship:** GPF decomposition for Track C physical-stage populations.

**Source:** S01 §5; S05 §3

#### PR-059-270 — ESR4 exact incidence coverage

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $|I_{M,S,J}|=|C_{M,S,J}|+X_{M,S,J}$.

**Hypotheses / scope:** Finite physical radius carrier $S$ and finite prime horizon $J$, with distinct $(R,q)$ incidence keys.

**Arithmetic derivation / reported evidence:** Sum each nonempty incidence fiber as $1+(|F(R)|-1)$.

**Method / project relationship:** BC V59C redundancy/excess and source-typed physical coverage.

**Source:** S01 §6; S04 §3

#### PR-059-271 — ESR5 refined stage cost

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $C_r^{(5)}=\min(C_r^{ES},|P_r|,|B_r|)$.

**Hypotheses / scope:** ESR5 native stage definitions and admitted multiplier/covered-radius populations.

**Arithmetic derivation / reported evidence:** The refined stage cost is the source-defined minimum of accepted capped cost and two actual placement populations.

**Method / project relationship:** GPF-stage certificate-driven refined capacity.

**Source:** S01 §7; S03 §2

#### PR-059-272 — ESR5 effective credit identity

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $C^{(5)}+E^{(5)}=\operatorname{ESBoundedCapacity}$.

**Hypotheses / scope:** ESR5 defined global refined capacity and effective credit on the same finite stage window.

**Arithmetic derivation / reported evidence:** Effective credit is the exact residual from the accepted capped source capacity.

**Method / project relationship:** Track F and Track C corrected capacity budget.

**Source:** S01 §7; S03 §2

#### PR-059-273 — ESR6 exact source-preserving shear

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $(M,R)\mapsto(M+k,R+k),\ L\mapsto L,\ U\mapsto U+2k,\ C\mapsto C+2kL$.

**Hypotheses / scope:** $M\ge3$, admitted source radius $R$ and $k\in\mathbb N$.

**Arithmetic derivation / reported evidence:** Substitution into the reflected endpoint and product definitions.

**Method / project relationship:** Track A L3 transport imported into ESR6 signed physical continuation.

**Source:** S01 §8; S02 §2

#### PR-059-274 — ESR6 signed population balance

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $|B|+|\mathrm{Loss}|=|A|+|\mathrm{Gain}|+|\mathrm{Entrant}|$.

**Hypotheses / scope:** Finite $A$ and $B\subseteq\mathrm{physicalRadii}(M+k)$, with ESR6 carried and entrant partitions.

**Arithmetic derivation / reported evidence:** Count the disjoint carried, gained, lost and entrant pieces and use injectivity of the radius translation.

**Method / project relationship:** ESR6 exact witness/species continuation.

**Source:** S01 §8; S02 §2

#### PR-059-275 — ESR5 Goldbach cardinality lower certificate

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $\operatorname{es12c6Demand}(M,N)-C^{(5)}\le|\operatorname{goldbachSet}(M)|$.

**Hypotheses / scope:** $M\ge3$, $N\ge2$, $N^2\le2M$, $D\le N$, $2M<(N+1)^3$, and native AllStageCertificates.

**Arithmetic derivation / reported evidence:** ES12C6 demand and the source/radius injection certify refined capacity control.

**Method / project relationship:** Track F ESR5 → Track A/BC physical Goldbach capacity interface.

**Source:** S01 §7; S03

#### PR-059-276 — ESR5 strict refined-capacity certificate

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $C^{(5)}<\operatorname{es12c6Demand}(M,N)\Longrightarrow\operatorname{goldbachSet}(M)\ne\varnothing$.

**Hypotheses / scope:** The ESR5 all-stage placement, cutoff/window and source-certificate hypotheses stated above.

**Arithmetic derivation / reported evidence:** Strict comparison with the accepted Goldbach cardinality lower certificate.

**Method / project relationship:** Conditional capacity channel available to Track BC.

**Source:** S01 §7; S03

#### PR-059-277 — ESR6 witness-advancement certificate

**Classification:** Universal exact arithmetic / conditional identity

**Statement:** $g\le|\mathrm{Gain}|+|\mathrm{Entrant}|,\ |\mathrm{Loss}|\le\ell,\ \ell<|\mathrm{witnessRadii}(M)|+g\implies\mathrm{witnessRadii}(M+k).\mathrm{Nonempty}$.

**Hypotheses / scope:** $M\ge3$, admissible $k$, exact ESR6 transported witness populations and independent supplied integers $g,\ell$.

**Arithmetic derivation / reported evidence:** Apply ESR6 signed balance and subtract the certified gain/loss numerical bounds.

**Method / project relationship:** Signed continuation channel complementary to ESR5 fixed-target capacity.

**Source:** S01 §8; S02 §5

#### PR-059-278 — ESR1 registered theorem acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 49 public ESR1 theorem reports in `TrackF_ES_SignatureChoiceRealization.lean`.

**Hypotheses / scope:** The reported accepted kernel deployment and source hash inventory.

**Arithmetic derivation / reported evidence:** S01 §1, §11 and Appendix A.1 provide 49 exact declarations and their source proofs.

**Method / project relationship:** Track A A2 labelled support and cut reconstruction.

**Source:** S01 §1,11; Appendix A.1

#### PR-059-279 — ESR2-A activated-signature acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 28 ESR2-A reports, with two auxiliary proof lemmas in the source.

**Hypotheses / scope:** Accepted ESR2-A source and its declared native height/root/depth hypotheses.

**Arithmetic derivation / reported evidence:** S01 §1,4,11; S06 identifies these 28 public reports and two auxiliary lemmas.

**Method / project relationship:** Finite activation catalog and native species depth.

**Source:** S01 §4,11; S06 §§1–2

#### PR-059-280 — ESR2-B exponent-depth acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 17 ESR2-B public theorem reports, including the named fixed 9/39 arithmetic certificate.

**Hypotheses / scope:** Accepted ESR2-B source and exact declared PrimeEX hypotheses.

**Arithmetic derivation / reported evidence:** S01 §1,4,11; S06 source-reported 17 accepted public declarations.

**Method / project relationship:** Anchor-visible exponent and residue coordinates.

**Source:** S01 §4,11; S06 §6

#### PR-059-281 — ESR3 physical-placement acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 61 ESR3 public theorem reports in the registered physical signature module.

**Hypotheses / scope:** Accepted ESR3 source and exact displayed hypotheses.

**Arithmetic derivation / reported evidence:** S01 §1,5,11; S05 reported host acceptance and ordered axiom foundations.

**Method / project relationship:** ESR2 integer signatures → physical pairs/GPF fibers.

**Source:** S01 §5,11; S05 §§1,7

#### PR-059-282 — ESR4 incidence/excess acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 48 ESR4 public theorem reports for proper support and finite incidence.

**Hypotheses / scope:** Accepted ESR4 source and exact displayed hypotheses.

**Arithmetic derivation / reported evidence:** S01 §1,6,11; S04 accepted arithmetic record and Lean report.

**Method / project relationship:** Track BC incidence accounting → ESR5 stage budgets.

**Source:** S01 §6,11; S04

#### PR-059-283 — ESR5 refined-capacity acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 28 ESR5 public theorem reports, with source- and radius-placement certificate hypotheses.

**Hypotheses / scope:** Accepted registered Track F source and native ES12C6 window contracts.

**Arithmetic derivation / reported evidence:** S01 §1,7,11 and S03 accepted arithmetic record.

**Method / project relationship:** Conditional refined Goldbach capacity and effective credits.

**Source:** S01 §7,11; S03

#### PR-059-284 — ESR6 registered-kernel acceptance

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 29 ESR6 ordered theorem foundation reports, accepted after registered receiving-kernel compilation.

**Hypotheses / scope:** Documented host receipt `20261014T070646958843Z`, Lean 4.35.0-rc3; accepted source hash.

**Arithmetic derivation / reported evidence:** S02 reports 29/29 audited foundations, registered build of 9,465 Lake jobs, and ESR6 source SHA-256.

**Method / project relationship:** Signed target continuation and source-preserving shear.

**Source:** S01 §11; S02 §§1–4; S07

#### PR-059-285 — Cumulative Track F acceptance ledger

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** 260 ESR1–ESR6 public reports in seven modules; historical ordered kernel total 1,302.

**Hypotheses / scope:** Historical report accounting: ESR0 baseline 1,042 plus 260 ESR1–ESR6 public declarations.

**Arithmetic derivation / reported evidence:** The sum 49+28+17+61+48+28+29=260 and 1,042+260=1,302.

**Method / project relationship:** Separate source-module and cumulative registered-kernel audit populations.

**Source:** S01 §1,11

#### PR-059-286 — Exact appendix/source SHA-256 reconciliation

**Classification:** Source-reported formal validation / source-integrity check

**Statement:** Five of seven embedded Appendix A Lean source texts reproduce their advertised accepted SHA-256; two ESR2 texts are listed with their exact recomputed digests for primary-source reconciliation.

**Hypotheses / scope:** The exact embedded Lean code fences of S01, UTF-8 with terminal line feed.

**Arithmetic derivation / reported evidence:** Hashes recomputed in this extraction using Python hashlib.sha256; see the source-integrity table above.

**Method / project relationship:** Full source custody for all ESR1–ESR6 code modules and formal claims.

**Source:** S01 §11 and Appendix A.1–A.7

#### PR-059-287 — ESR1 native enumeration

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 3,002 realized support/cut choices; 133 root-depth families; 1,197 height and 7,182 restricted comparisons.

**Hypotheses / scope:** Independent source-reported finite enumeration through integer 20,000; root primes 2,3,5,7,11,13 and multiplicity through 8.

**Arithmetic derivation / reported evidence:** Native-prime-support enumeration matched labelled choice reconstruction.

**Method / project relationship:** ESR1 exact support/cut realization.

**Source:** S01 §10

#### PR-059-288 — ESR2 bounded activation audit

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 9,999 integers $2\le n\le10,000$ with specified power, shift and anchor-depth cases.

**Hypotheses / scope:** Source-reported exact finite ESR2 validation populations.

**Arithmetic derivation / reported evidence:** Native support, factorization, exponent frontier and visible-anchor checks.

**Method / project relationship:** ESR2 activation and PrimeEX.

**Source:** S01 §10; S06 §5

#### PR-059-289 — ESR3 physical placement audit

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 1,998 midpoints $3\le M\le2000$; 999,000 physical radii; 248 filtered shells; 3 boundary shells.

**Hypotheses / scope:** ESR3 source-reported complete/selected finite physical validation domains.

**Arithmetic derivation / reported evidence:** Integer parity, reflected endpoints, products, residues, GPF and species filters were checked.

**Method / project relationship:** ESR3 physical native signature realization.

**Source:** S01 §10; S05

#### PR-059-290 — ESR4 exact proper support audit

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 1,998 midpoint shells $3\le M\le2000$, 999,000 physical radii, 15,500 independent oracle radius cases.

**Hypotheses / scope:** ESR4 source-reported finite arithmetic audit.

**Arithmetic derivation / reported evidence:** Separate SPF and divisibility oracles verified raw incidences, coverage and excess.

**Method / project relationship:** ESR4 exact incidence/overlap ledger.

**Source:** S01 §10; S04

#### PR-059-291 — ESR4 full-horizon incidence census

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 2,909,488 distinct raw $(R,q)$ incidences = 912,149 covered radii + 1,997,339 excess.

**Hypotheses / scope:** The complete finite population over $3\le M\le2000$, stage horizon as S01 §10.

**Arithmetic derivation / reported evidence:** Integer sum 912149+1997339=2909488.

**Method / project relationship:** Raw-owner overlap fidelity across physical carriers.

**Source:** S01 §10

#### PR-059-292 — ESR4 horizon-through-11 census

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 1,347,589 incidences = 823,531 covered + 524,058 excess.

**Hypotheses / scope:** The declared ESR4 prime-horizon cutoff through 11, summed over finite test shells.

**Arithmetic derivation / reported evidence:** Exact cardinal reconciliation 823531+524058=1347589.

**Method / project relationship:** CRT horizon owner budget and coverage.

**Source:** S01 §10

#### PR-059-293 — ESR5 refined placement audit

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 62,250 physical radii on $3\le M\le500$, 10,515 prime-lower/semiprime-upper placements and 8,942 GPF stage cases.

**Hypotheses / scope:** Source-reported finite ESR5 physical/stage populations.

**Arithmetic derivation / reported evidence:** Physical-source filters and GPF stage realization checked by exact finite integer arithmetic.

**Method / project relationship:** ESR5 refined capacity source/radius certificates.

**Source:** S01 §10; S03

#### PR-059-294 — ESR5 exact incidence/excess census

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 150,470 stage incidences = 54,029 covered radii + 96,441 excess.

**Hypotheses / scope:** Declared ESR5 tested stage census over $3\le M\le500$.

**Arithmetic derivation / reported evidence:** Exact finite cardinal arithmetic: 54029+96441=150470.

**Method / project relationship:** ESR4 incidence–excess transported into ESR5 counted stage costs.

**Source:** S01 §10; S03

#### PR-059-295 — ESR5 capped resonance controls

**Classification:** Source-reported bounded exact arithmetic

**Statement:** 175 resonant capped stage cases; largest tested distinct-source count within one stage equals 4.

**Hypotheses / scope:** Source-reported ESR5 finite fixture stages.

**Arithmetic derivation / reported evidence:** Native stage realizations and certified placement populations checked.

**Method / project relationship:** Resonance/overlap reduction inputs for Track C and BC.

**Source:** S01 §10; S03

#### PR-059-296 — ESR6 finite signed-continuation audit

**Classification:** Source-reported bounded exact arithmetic

**Statement:** Midpoints $3\le M\le250$ and advances $k\in\{0,1,2,3,5,7,11\}$: 1,736 generic, 1,736 witness, 1,736 species cases; 108,500 physical transport points.

**Hypotheses / scope:** Source-reported ESR6 finite test domain.

**Arithmetic derivation / reported evidence:** Signed partition, carried/entrant accounting and source-preserving shear verified.

**Method / project relationship:** Witness and species continuation across target advances.

**Source:** S01 §10; S02

#### PR-059-297 — ESR1 labelled support arithmetic fixture

**Classification:** Source-reported bounded exact arithmetic

**Statement:** $2^1\cdot3^2\cdot7^2=882$ and $2^2\cdot3^2\cdot7^1=252$; each has three supported primes and total multiplicity five.

**Hypotheses / scope:** Two displayed labelled exponent assignments on supported prime set $(2,3,7)$.

**Arithmetic derivation / reported evidence:** Direct exponentiation and multiplication.

**Method / project relationship:** Shows exact distinction between labelled exponent assignments and unlabelled shape.

**Source:** S01 §3,10

#### PR-059-298 — ESR2 fixed 9/39 modulus-depth fixture

**Classification:** Source-reported bounded exact arithmetic

**Statement:** $9\bmod30=39\bmod30=9$, with $v_3(9)=2$ and $v_3(39)=1$.

**Hypotheses / scope:** The named fixed integers 9,39 and prime 3, modulus 30.

**Arithmetic derivation / reported evidence:** Exact quotient/remainder and native prime factorization.

**Method / project relationship:** PrimeEX depth separates integers sharing a coarse modulus residue.

**Source:** S01 §4,10; S06 §5.2

#### PR-059-299 — Independent native factorization and shear replay

**Classification:** Independently checked bounded arithmetic

**Statement:** 2,999 integer factorization/profile instances and 108,500 reflected physical source-preserving transport instances matched the exact universal identities.

**Hypotheses / scope:** $2\le n\le3000$ for native factorization; $3\le M\le250$ for all physical radii and $k\in\{0,1,2,3,5,7,11\}$.

**Arithmetic derivation / reported evidence:** Direct integer factorization by trial division and physical parity/radius enumeration with independent Python assertions.

**Method / project relationship:** Independent arithmetic corroboration for ESR1–ESR3 and ESR6 geometry.

**Source:** S01 §§2–5,8; independent Batch 059 verification

#### PR-059-300 — Independent signed finite-population replay

**Classification:** Independently checked bounded arithmetic

**Statement:** 846 sampled finite transported-population configurations matched $|B|+|\mathrm{Loss}|=|A|+|\mathrm{Gain}|+|\mathrm{Entrant}|$.

**Hypotheses / scope:** $3\le M<50$, $k\in\{0,1,2,3,5,7\}$, three reproducible finite subsets per midpoint/advance using seed 59014.

**Arithmetic derivation / reported evidence:** Enumerate carried and entrant new-shell sets and compare exact cardinalities after translated old-source selection.

**Method / project relationship:** ESR6 source-preserving signed continuation regression.

**Source:** S01 §8; independent Batch 059 verification

## Source coverage and continuation

- S01 supplies the exact public declaration index for all 260 ESR1–ESR6 theorems and literal Lean proofs; S02–S06 preserve additional host acceptance and stage-specific finite evidence; S07 provides ESR6 registered deployment and source-custody controls.
- Track A A2 support/cut → ESR1 integer realization → ESR2 height/depth → ESR3 reflected physical placement → ESR4 proper incidence → ESR5 refined capacity → ESR6 signed physical continuation.
- The native conditional Goldbach interfaces consume independent lower-demand/upper-capacity, gain/loss, owner-stage and physical placement certificates specified in their Lean hypotheses.
- **Next proposed review:** Batch 060 — remaining Track F version catalog/README provenance and SpeciesBounds mathematical census, grouped by mathematical content and source inventory.
