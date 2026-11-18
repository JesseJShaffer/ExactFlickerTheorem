# 5UP–MUR–Space — Batch 079 Verified Arithmetic and Certificate Ledger

**Date:** 2026-10-15  |  **Review series:** Initial Testing / Unorganized Downloads  |  **Batch:** 079

**Scope:** Historical Initial Testing 0.72-exponent window receipt archives and independent source-to-summary reconciliation. Universal exact identities apply to every integer under their stated hypotheses; finite receipts carry their documented range and producer metadata. Original Drive files remain read-only.

## Executive mathematical results

- **53 source block files / 1,310 blocks:** 84,015,944 recorded consecutive even-target positions, from **1,000,000,002** through **1,168,031,888**.
- **52 mathematically complete 0.72-power windows** covering 82,967,368 even targets; one later, truly partial window stores 1,048,576 more even targets and has 637,882 additional targets to reach its full mathematical window.
- **28,460 witness samples / 56,920 primality instances:** every sampled addition and prime test passed two independent verifier implementations.
- **106 aggregate source status records** correspond to 52 completed anchors. The 56 “WindowGood (partial)” status occurrences refer to 27 complete odd-width windows and record an expected-count one short of the mathematical even population.
- **Storage/provenance:** Every source receipt retains its exact Drive ID and original raw-byte SHA-256; the 20,000-target pilot ledger has two mathematically identical records with different runtime measurements.

### Universal interval-count theorem

For any odd N and integer w≥0,

$$\#\{t\in\mathbb{Z}:N<t\le N+w,\ t\equiv0\pmod 2\}=\left\lceil\frac{w}{2}\right\rceil=\left\lfloor\frac{w+1}{2}\right\rfloor.$$

For the historical 0.72 exponent, the width is represented by an exact integer nth-root:

$$w_{.72}(N)=\lfloor N^{18/25}\rfloor,\qquad w^{25}\le N^{18}<(w+1)^{25}.$$

**Proof.** For odd N, the even targets are N+1,N+3,...,N+(2k−1). The largest integer k satisfying 2k−1≤w is ⌈w/2⌉. Raising nonnegative quantities to the twenty-fifth power preserves order, establishing the integer nth-root representation. These statements are universal exact arithmetic (“to infinity”).

### Finite witness vs block receipt levels

The raw block archives report a full producer-run witness search and empty stored failure lists over 84,015,944 target positions. Independent current-pass arithmetic rechecks **all 28,460 stored sampled witnesses**, together with all block intervals, cardinalities, probe metadata, and summary joins. The archived block hashes are retained as original metadata; a replay or per-target witness export provides the full target-level proof artifact for a Lean finite-base import.

## Original source file register — 53 block ledgers

| ID | Anchor N | Blocks | Even targets | Last even target | Completion | Raw SHA-256 prefix | Google Drive |
|---|---:|---:|---:|---:|---|---|---|
| S01 | 1,000,000,001 | 24 | 1,509,976 | 1,003,019,952 | complete | `874f82f4bdb1` | [Original](https://drive.google.com/file/d/1L83mP2iHIiNBeMAgRjLg6AYczTBkw_zt/view) |
| S02 | 1,003,019,953 | 24 | 1,513,258 | 1,006,046,468 | complete | `f7d04e3863fe` | [Original](https://drive.google.com/file/d/14d6z4Lt9nkR5AkVGdgXXV1I2SI8yUwSS/view) |
| S03 | 1,006,046,469 | 24 | 1,516,544 | 1,009,079,556 | complete | `b062c7693166` | [Original](https://drive.google.com/file/d/1zNI_PTSYsmwTwGxA8JTsfefa7_WIydWi/view) |
| S04 | 1,009,079,557 | 24 | 1,519,834 | 1,012,119,224 | complete | `acbfbd1a19c0` | [Original](https://drive.google.com/file/d/1GIgME9nrYvAS1wulas33PipuNeVCulTC/view) |
| S05 | 1,012,119,225 | 24 | 1,523,129 | 1,015,165,482 | complete | `27613a002f3b` | [Original](https://drive.google.com/file/d/1XAc8qvPxcI5fjrM8-aBRrgeGlOfWapjh/view) |
| S06 | 1,015,165,483 | 24 | 1,526,429 | 1,018,218,340 | complete | `9312d1b07d58` | [Original](https://drive.google.com/file/d/1qix0SfNTP7miVTKga2M_pbB1A6g0hDMc/view) |
| S07 | 1,018,218,341 | 24 | 1,529,732 | 1,021,277,804 | complete | `f40d3c4c342c` | [Original](https://drive.google.com/file/d/1owNRWvFkiWwWASWvbGtizwZwDHVYKww4/view) |
| S08 | 1,021,277,805 | 24 | 1,533,040 | 1,024,343,884 | complete | `20bc8a9dd30e` | [Original](https://drive.google.com/file/d/1mWRMHrD4mjINwJzotXzT7CnbmPgUC-7X/view) |
| S09 | 1,024,343,885 | 24 | 1,536,353 | 1,027,416,590 | complete | `038234c1f621` | [Original](https://drive.google.com/file/d/1O_vBTPYMUjawj5n43lXayedIPviMqrC8/view) |
| S10 | 1,027,416,591 | 24 | 1,539,670 | 1,030,495,930 | complete | `15bd21976759` | [Original](https://drive.google.com/file/d/1cyn90ZTIgsmlorNA4gtqI33UabUEYgcJ/view) |
| S11 | 1,030,495,931 | 24 | 1,542,991 | 1,033,581,912 | complete | `565b9a9f4df5` | [Original](https://drive.google.com/file/d/1V7FRjgNSJUUemEhMNgnsBd64sdBdNbHp/view) |
| S12 | 1,033,581,913 | 24 | 1,546,316 | 1,036,674,544 | complete | `7afc48f7d165` | [Original](https://drive.google.com/file/d/1BV4_1V24KyEtaJSHd5d6Th_0jEyQzMTl/view) |
| S13 | 1,036,674,545 | 24 | 1,549,646 | 1,039,773,836 | complete | `b4b4cd3a3b80` | [Original](https://drive.google.com/file/d/1EbEKVAUGCk5sh2-YvqUHffrGDG2tyXKD/view) |
| S14 | 1,039,773,837 | 24 | 1,552,980 | 1,042,879,796 | complete | `1b31406b13c6` | [Original](https://drive.google.com/file/d/1AVLis8WVJZlOHdTWofg2HGX4D6_TbLW8/view) |
| S15 | 1,042,879,797 | 24 | 1,556,319 | 1,045,992,434 | complete | `d63b198abfda` | [Original](https://drive.google.com/file/d/1eMEuiFJRVuar_XqEs1t7KjENLsaood8r/view) |
| S16 | 1,045,992,435 | 24 | 1,559,662 | 1,049,111,758 | complete | `af5aff61cdd9` | [Original](https://drive.google.com/file/d/1zFY5cuPC9uA3GhIjkel72y22Ighf_Z8Y/view) |
| S17 | 1,049,111,759 | 24 | 1,563,010 | 1,052,237,778 | complete | `741b19a09eef` | [Original](https://drive.google.com/file/d/1oFEU5eE0XxJCheS1BmC405YectKflsBH/view) |
| S18 | 1,052,237,779 | 24 | 1,566,362 | 1,055,370,502 | complete | `d94c6ed51b27` | [Original](https://drive.google.com/file/d/1_HWEHH4zj6jkbSNO3T924w4ZJsa94RBr/view) |
| S19 | 1,055,370,503 | 24 | 1,569,718 | 1,058,509,938 | complete | `54fd248b0de9` | [Original](https://drive.google.com/file/d/1wVqtBV04SWGWDK74-YT-QD0rv_CpA-SM/view) |
| S20 | 1,058,509,939 | 25 | 1,573,078 | 1,061,656,094 | complete | `eca79b7966ab` | [Original](https://drive.google.com/file/d/1d1msLKVxgurnj7u0bIGIiM-OGKM1T_W_/view) |
| S21 | 1,061,656,095 | 25 | 1,576,443 | 1,064,808,980 | complete | `849f2fcfc647` | [Original](https://drive.google.com/file/d/1_GRjGH0KK_D3meEPQfd9lM25NoRPnfv2/view) |
| S22 | 1,064,808,981 | 25 | 1,579,813 | 1,067,968,606 | complete | `dfbc6c569202` | [Original](https://drive.google.com/file/d/1zEFfHPe5F-qpnVDkaDjj00Iy2gImYT_1/view) |
| S23 | 1,067,968,607 | 25 | 1,583,187 | 1,071,134,980 | complete | `92ceff727f30` | [Original](https://drive.google.com/file/d/110IaoMnlOs3BFd1-y5DL0mcT1RoesIL3/view) |
| S24 | 1,071,134,981 | 25 | 1,586,565 | 1,074,308,110 | complete | `f18e6ae4cf04` | [Original](https://drive.google.com/file/d/1BlSNgMr8CM1lB2o4BjwEwBZE-VfXbmrV/view) |
| S25 | 1,074,308,111 | 25 | 1,589,947 | 1,077,488,004 | complete | `eae62b9bf085` | [Original](https://drive.google.com/file/d/1Y9xG8e-H38bABm24NcOD6_Zc2taZVkpH/view) |
| S26 | 1,077,488,005 | 25 | 1,593,335 | 1,080,674,674 | complete | `03f7487d5de7` | [Original](https://drive.google.com/file/d/1k-6iMEfKPEZ3QissC5egYryJTYCp7yWD/view) |
| S27 | 1,080,674,675 | 25 | 1,596,726 | 1,083,868,126 | complete | `55597792232a` | [Original](https://drive.google.com/file/d/1eavZBVdonjgAkoOlSGqMs0nymOgxBLpJ/view) |
| S28 | 1,083,868,127 | 25 | 1,600,122 | 1,087,068,370 | complete | `e1e34f14c913` | [Original](https://drive.google.com/file/d/11LIh4PLs8YpraCyfxIIjCOSYXvRXay0z/view) |
| S29 | 1,087,068,371 | 25 | 1,603,522 | 1,090,275,414 | complete | `87da9c175e9c` | [Original](https://drive.google.com/file/d/10L5UlgLkJTJMCqKKEw3KJ3xm2KTvpXmT/view) |
| S30 | 1,090,275,415 | 25 | 1,606,927 | 1,093,489,268 | complete | `6afff422919c` | [Original](https://drive.google.com/file/d/1dJjjZ4iNYIT4DA9jQbEFutW9mIsXlinh/view) |
| S31 | 1,093,489,269 | 25 | 1,610,336 | 1,096,709,940 | complete | `c18c237ada43` | [Original](https://drive.google.com/file/d/1YOdV5-LOgQs0fabB0X_JlRJm23P3iyLX/view) |
| S32 | 1,096,709,941 | 25 | 1,613,749 | 1,099,937,438 | complete | `fbe36915d4bb` | [Original](https://drive.google.com/file/d/1xloppYB06CmJBEU4TjwoUtHGxBsXl8DS/view) |
| S33 | 1,099,937,439 | 25 | 1,617,167 | 1,103,171,772 | complete | `48c9641dea47` | [Original](https://drive.google.com/file/d/19_k3p3ulAGFv9lZgT3Cobg0ZGUeV1VKR/view) |
| S34 | 1,103,171,773 | 25 | 1,620,590 | 1,106,412,952 | complete | `96471929fdb1` | [Original](https://drive.google.com/file/d/1Kw_jNyuRXcXQFuVv3FAicHJwxVb76-Je/view) |
| S35 | 1,106,412,953 | 25 | 1,624,016 | 1,109,660,984 | complete | `767735b42ca2` | [Original](https://drive.google.com/file/d/1P1b0fyYuu_4BOroiwo-32lyJ5pYoiooo/view) |
| S36 | 1,109,660,985 | 25 | 1,627,448 | 1,112,915,880 | complete | `0287b569041a` | [Original](https://drive.google.com/file/d/17uQxAIGK-PcwLzryT0YE6YgWb1sOMg_p/view) |
| S37 | 1,112,915,881 | 25 | 1,630,883 | 1,116,177,646 | complete | `5a96ebbdf41e` | [Original](https://drive.google.com/file/d/19GxGUNENibrkk_4RQRf8ljfIm7115gCd/view) |
| S38 | 1,116,177,647 | 25 | 1,634,323 | 1,119,446,292 | complete | `fe0a258c2987` | [Original](https://drive.google.com/file/d/13fZyDeHLz8inww2wbjLdwE8Zj5Tjkz4b/view) |
| S39 | 1,119,446,293 | 25 | 1,637,768 | 1,122,721,828 | complete | `14de628e3f8c` | [Original](https://drive.google.com/file/d/1djlCKp2M_THQ3RKwaG8spL29dBqsRDnY/view) |
| S40 | 1,122,721,829 | 26 | 1,641,217 | 1,126,004,262 | complete | `064927dd9333` | [Original](https://drive.google.com/file/d/1eCdVigKsiHf6nGLF9_HK4E8spTEAPSkZ/view) |
| S41 | 1,126,004,263 | 26 | 1,644,670 | 1,129,293,602 | complete | `7594c141a0f4` | [Original](https://drive.google.com/file/d/18-FQDOV7BEFvd5DFgJOtW5zR9_WCk4Q3/view) |
| S42 | 1,129,293,603 | 26 | 1,648,128 | 1,132,589,858 | complete | `6ddf8555a564` | [Original](https://drive.google.com/file/d/1bEhcdMb1ZgVmwE6HuohfNyKCyAjS4FAh/view) |
| S43 | 1,132,589,859 | 26 | 1,651,590 | 1,135,893,038 | complete | `83f38c451c01` | [Original](https://drive.google.com/file/d/1In2BYZ-bTLo_oupYsNm-qOaiAs2FrrkD/view) |
| S44 | 1,135,893,039 | 26 | 1,655,057 | 1,139,203,152 | complete | `fa8ba4277f6b` | [Original](https://drive.google.com/file/d/1S0yKtl-68gLBOVPH1dGLF5EW2QxCU7qt/view) |
| S45 | 1,139,203,153 | 26 | 1,658,528 | 1,142,520,208 | complete | `1a59fda31d85` | [Original](https://drive.google.com/file/d/1u2evDk9nQKK7HNpjJHWqeCpbyQMSOuA4/view) |
| S46 | 1,142,520,209 | 26 | 1,662,004 | 1,145,844,216 | complete | `7ef937eafddd` | [Original](https://drive.google.com/file/d/18wzMPBPIsTCt0qZfY9ezbuPmdpTtHt2h/view) |
| S47 | 1,145,844,217 | 26 | 1,665,484 | 1,149,175,184 | complete | `9398e5151544` | [Original](https://drive.google.com/file/d/1jXXEOVBRYyIaGYoctpJlPqbQCw9Yz-Oi/view) |
| S48 | 1,149,175,185 | 26 | 1,668,968 | 1,152,513,120 | complete | `0c08a8624b1b` | [Original](https://drive.google.com/file/d/1ilFP41hyqlduRj_l17CeeooiP9Zq9fQt/view) |
| S49 | 1,152,513,121 | 26 | 1,672,457 | 1,155,858,034 | complete | `7eaae24c1323` | [Original](https://drive.google.com/file/d/1enHF8ehALfBuZLgiBLQSdG2LlnsHW-8c/view) |
| S50 | 1,155,858,035 | 26 | 1,675,951 | 1,159,209,936 | complete | `6311ec7b4768` | [Original](https://drive.google.com/file/d/1vxRaI4AeFJ60X3jxwUvoTrCZHfULmD-m/view) |
| S51 | 1,159,209,937 | 26 | 1,679,449 | 1,162,568,834 | complete | `aa199550bb28` | [Original](https://drive.google.com/file/d/1FTPWLHrQItcNeOQshuSk8smXXaoUvukf/view) |
| S52 | 1,162,568,835 | 26 | 1,682,951 | 1,165,934,736 | complete | `4255c7a4a00f` | [Original](https://drive.google.com/file/d/1JV5OJuEgagMORto3fGo9CsC_AEMFwVqp/view) |
| S53 | 1,165,934,737 | 16 | 1,048,576 | 1,168,031,888 | partial | `8b2a40102eab` | [Original](https://drive.google.com/file/d/1u1UgaH7yc0-Oc09mfAJw9BM3z8-xcN0F/view) |

**Additional source S54:** historical aggregate [`certificates.jsonl`](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view), 107 rows, of which 106 cover 0.72 windows and one covers a 0.525 pilot.

**Additional source S55:** historical early [`window.1000000001_original_0p72.blocks.jsonl`](https://drive.google.com/file/d/1SQEUriI0Fq-5CudifZfmBlGitTa35tim/view), two mathematically identical pilot rows distinguished by recorded runtime.

**Contextual source:** [Batch 078](https://drive.google.com/file/d/16zhe_iQnllGFp7ePtmgXZnCWHRIAPqWn/view) reviewed the aggregate archive and the first/middle/final individual block excerpts; this batch completes the individual block-source inventory.

## Numbered verified mathematical records

### PR-079-001 — Universal exact arithmetic identity

**Statement:** For odd N and nonnegative width w, the number of even integers t with N < t ≤ N+w equals ceil(w/2) = (w+1)//2.

**Derivation or verification:** The even integers are N+1, N+3, ..., N+2k−1; count k whenever 2k−1≤w.

**Project relationship:** MUR physical parity initialization; finite-window cardinality; Lean boundary normalization.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-002 — Universal exact arithmetic identity

**Statement:** For odd N and odd width w, floor(w/2) undercounts the physical even-target population by exactly 1.

**Derivation or verification:** Write w=2k+1: the correct count is k+1, while floor(w/2)=k.

**Project relationship:** Repair of certificate summary status; V69D finite evidence gate.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-003 — Universal exact arithmetic identity

**Statement:** For odd N and even width w, floor(w/2) equals the physical even-target count.

**Derivation or verification:** Write w=2k. Even numbers are N+1 through N+2k−1, exactly k.

**Project relationship:** Exact target-count parity split for certificate files.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-004 — Universal exact arithmetic identity

**Statement:** For each positive integer N, floor(N^0.72) equals the unique integer h satisfying h^25≤N^18<(h+1)^25.

**Derivation or verification:** Use exponent 0.72=18/25 and the monotonicity of x↦x^25 on nonnegative integers.

**Project relationship:** Integer-only Lean expression for the historical 0.72 window endpoint.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-005 — Universal exact arithmetic identity

**Statement:** For every half-open interval [a,b) with even a, its even integer population is floor((b−a+1)/2).

**Derivation or verification:** Count even offsets a+2i<b, obtaining floor((b−a+1)/2).

**Project relationship:** Source block target-count reconstruction; parity-safe CRT interval projection.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-006 — Universal exact conditional theorem

**Statement:** If consecutive block intervals begin on even integers and their next starting point equals the previous exclusive end or its next even successor, their union covers every even integer in the combined span.

**Derivation or verification:** For every even t there is a unique enclosing interval; adjoining ends differ only by a skipped odd integer.

**Project relationship:** Finite-coverage and ET10 transport source continuity.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-007 — Universal exact conditional theorem

**Statement:** Given odd N, w=floor(N^(18/25)), and a collection of contiguous even-target blocks covering N+1 through N+w, the collection certifies the complete finite target window.

**Derivation or verification:** Apply exact interval counting and complete partition of all even targets.

**Project relationship:** V69D eventual-plus-finite receiver; prerequisites for transferring witness certificates.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-008 — Universal exact conditional theorem

**Statement:** A stored pair (t,p,q) with p+q=t, p and q prime, and p,q≥3 is an odd-prime Goldbach witness for that even t.

**Derivation or verification:** Substitute the primality and addition facts in the Goldbach witness definition.

**Project relationship:** Part A/MUR original-source and physical-carrier equivalence.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-009 — Universal exact conditional theorem

**Statement:** Every source block with empty failure list, complete enumeration by its producer, and trusted witness validation yields a finite WindowGood certificate over its recorded even-target interval.

**Derivation or verification:** The producer chooses a witness for each target; a checker verifies primality, arithmetic, and target membership.

**Project relationship:** Lean finite-base gate and proof-producing external computation interface.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-010 — Universal exact arithmetic identity

**Statement:** For two disjoint adjacent even-target blocks, the verified target count of their union equals the sum of their separate counts.

**Derivation or verification:** Finite disjoint set cardinality; overlap only at excluded half-open boundaries.

**Project relationship:** Aggregation of HPC Goldbach certifier block results.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-011 — Source-grounded finite fact

**Statement:** The 53 source archive files contain exactly 1,310 recorded block rows.

**Derivation or verification:** Independently parsed all original JSONL files; every row contains bounds, counts, stored hash, witness sample, and error list.

**Project relationship:** Certificate layer and source custody.

**Scope:** 53 files; 1,310 block records.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-012 — Source-grounded finite fact

**Statement:** The block ledger spans precisely 84,015,944 consecutive even target positions from 1,000,000,002 through 1,168,031,888.

**Derivation or verification:** Check consecutive half-open intervals and compare total length divided by 2 with all block counts.

**Project relationship:** V69D finite interval range audit; ET10 contiguous target argument.

**Scope:** Specific finite target interval.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-013 — Source-grounded finite fact

**Statement:** The first 52 source windows are complete at floor(N^0.72) and contain 82,967,368 consecutive even target positions.

**Derivation or verification:** Compute exact integer 25th roots of N^18, compare each last-exclusive b to N+floor(N^0.72)+1.

**Project relationship:** Finite-base handoff covering 52 anchor phases.

**Scope:** 52 complete windows.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-014 — Source-grounded finite fact

**Statement:** The 53rd archive stores 1,048,576 even-target rows and its full source window has 637,882 further even targets.

**Derivation or verification:** Exact width at N=1,165,934,737 has 1,686,458 even targets; subtract stored target count.

**Project relationship:** Resume/checkpoint boundary of high-range scan.

**Scope:** Last archive only.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-015 — Source-grounded finite fact

**Statement:** Source block metadata lists zero failures across all 1,310 block records.

**Derivation or verification:** Parse and check each failures=[] field in each source JSONL row.

**Project relationship:** Historical full scan receipt status.

**Scope:** Every source block.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-016 — Independently checked finite arithmetic

**Statement:** All 28,460 recorded block witness samples satisfy the Goldbach identity and both primality tests, yielding 56,920 independently checked prime factors.

**Derivation or verification:** Primary verifier uses SymPy primality; secondary uses a separate deterministic Miller–Rabin basis valid below 2^64.

**Project relationship:** Independent arithmetic sample receipt for Lean witnesses.

**Scope:** All 53 raw block files.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-017 — Independently checked finite arithmetic

**Statement:** Every source block has count equal to the parity-correct half-open arithmetic population.

**Derivation or verification:** Independently count evens with floor formula and a separate range(a,b,2) enumeration.

**Project relationship:** CRT physical placement and same-carrier count verification.

**Scope:** 1,310 source blocks.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-018 — Independently checked finite arithmetic

**Statement:** Every source block stores a 64-digit lowercase hexadecimal hash in its hash field.

**Derivation or verification:** Check SHA-256 digest encoding shape; preserve source-byte hashes in registry.

**Project relationship:** Audit custody of numerical certificates.

**Scope:** 1,310 stored hashes; original witness-stream recomputation is a separate task.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-019 — Independently checked finite arithmetic

**Statement:** For each checked witness sample, the partner sum, parity, positivity, endpoint range, and source maximum probe bound match their stored block.

**Derivation or verification:** Compare sample data with the enclosing [a,b) interval and max_key.

**Project relationship:** Physical MUR source/complement alignment.

**Scope:** 28,460 sample occurrences.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-020 — Independently checked finite arithmetic

**Statement:** All 53 archives join without missing even target positions; 27 cross-file joins bypass one odd integer by parity.

**Derivation or verification:** Require next first_even = previous exclusive boundary or previous boundary+1; verify global target count independently.

**Project relationship:** ET10 target translation and block partition.

**Scope:** 52 archive joins.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

### PR-079-021 — Independently checked finite arithmetic

**Statement:** The 106 historical aggregate 0.72 status records resolve to 52 distinct window anchors.

**Derivation or verification:** Group the 106 source summary entries by N and compare with the first 52 source block files.

**Project relationship:** Certificate deduplication; source-to-Lean proof intake.

**Scope:** Aggregate metadata archive.

**Source / evidence:** S01–S52 with aggregate source S54.

### PR-079-022 — Independently checked finite arithmetic

**Statement:** Among 106 aggregate status records, 56 use the source label WindowGood (partial), yet correspond to 27 mathematically complete source windows.

**Derivation or verification:** Each of those 27 windows has odd width and exact (w+1)//2 verified population; reconcile all summary verified counts with block totals.

**Project relationship:** Status refinement: complete target coverage for V69D bounded evidence.

**Scope:** 56 status occurrences; 27 unique anchors.

**Source / evidence:** S01–S52 with aggregate source S54.

### PR-079-023 — Independently checked finite arithmetic

**Statement:** The other 50 aggregate records use WindowGood with complete=True and exact expected target population.

**Derivation or verification:** Check even window width, stored source status, and recorded verified=target counts.

**Project relationship:** Consistency of existing complete status labels.

**Scope:** 50 metadata records.

**Source / evidence:** S01–S52 with aggregate source S54.

### PR-079-024 — Independently checked finite arithmetic

**Statement:** All 106 aggregate verified fields equal their corresponding raw 52-window block sums.

**Derivation or verification:** Independent integer-only reconstruction and lookup by anchor N; zero mismatches.

**Project relationship:** Reproducible bridge from raw source blocks to aggregated receipts.

**Scope:** 106 metadata rows.

**Source / evidence:** S01–S52 with aggregate source S54.

### PR-079-025 — Source-grounded finite fact

**Statement:** The separately stored pilot-window source contains two mathematically identical 20,000-target block records with slightly different recorded runtimes.

**Derivation or verification:** Compare each JSON key except seconds; timings are 0.872 and 0.870 seconds.

**Project relationship:** Run deduplication and provenance chronology.

**Scope:** Pilot window.1000000001 source.

**Source / evidence:** S55 pilot source.

### PR-079-026 — Universal exact conditional theorem

**Statement:** A complete finite family of disjoint adjacent WindowGood blocks gives WindowGood over their combined interval.

**Derivation or verification:** Proof by membership in exactly one block, then use the per-block Goldbach witness.

**Project relationship:** FiberSpace finite-base theorem synthesis.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-027 — Universal exact conditional theorem

**Statement:** For even E=2M≥6, the lower-half odd source coordinate x and reflected partner E−x give a unique unordered Goldbach pair when both are prime.

**Derivation or verification:** Choose x=min(p,q), observe 3≤x≤M and x odd; inversion is the same reflection.

**Project relationship:** MUR/OMC carrier bridge and V69 G counting.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-028 — Universal exact conditional theorem

**Statement:** For each physical carrier with the exact V69 identity G+H+B*=|Q*|+J, an independent strict bound |Q*|+J≥H+B*+1 forces G≥1.

**Derivation or verification:** Rearrange the exact identity and apply integer comparison.

**Project relationship:** V69D universal closure consumer; finite base and placement estimates.

**Scope:** All admissible inputs under the named hypotheses.

**Source / evidence:** Source-matched mathematics; exact formula or V69 project identity with stated hypotheses.

### PR-079-029 — Research integration target

**Statement:** Use the 52 completed 0.72 interval receipts and the 53rd partial receipt as an explicit finite-base interval manifest for the V69D eventual-plus-finite interface.

**Derivation or verification:** Construct a Lean data representation for target bounds, certified witnesses or trusted rerunnable verification, and immutable SHA source receipts.

**Project relationship:** Track F / BC finite base; V69D.

**Scope:** Implementation recommendation.

**Source / evidence:** Implementation handoff based on inspected sources and Batch 078 pending register.

### PR-079-030 — Research integration target

**Statement:** Build a deterministic complete-witness checker for every target in each archived block; preserve sampled witness verification and stored hashes as supplementary provenance.

**Derivation or verification:** Rerun the source deterministic search or reconstitute per-target witness tables, then check in Lean with native_decide/decide or a certified kernel procedure.

**Project relationship:** Fulfills the independent finite certificate artifact interface.

**Scope:** Implementation recommendation.

**Source / evidence:** Implementation handoff based on inspected sources and Batch 078 pending register.

### PR-079-031 — Research integration target

**Statement:** Carry the exact odd-width target-count lemma into the high-range Python certificate generator and Lean certificate import module.

**Derivation or verification:** Replace floor(w/2) with (w+1)//2 for odd source anchor N, and record computed limit N+floor(N^(18/25)).

**Project relationship:** Eliminates false partial flag and establishes canonical finite interval membership.

**Scope:** Implementation recommendation.

**Source / evidence:** Implementation handoff based on inspected sources and Batch 078 pending register.

### PR-079-032 — Research integration target

**Statement:** Preserve the 432,246,180-byte mixed-owner source as an indexed downstream data task, separate from the now reconciled window archive.

**Derivation or verification:** Transfer by split read-only chunks on a permitted host and compare joined hashes to the original; link to the smaller fully reviewed capacity ledgers in Batch 078.

**Project relationship:** Owner phase coverage and V69E placement bounds.

**Scope:** Pending large-source access.

**Source / evidence:** Primary individual source files S01–S53 (raw SHA-256 in source register).

## Source-status reconciliation and independent audit

| Audit | Exact checks passed | Method |
|---|---:|---|
| Independent primary | 238,480 | All source JSONL blocks, integer 25th-root endpoints, SymPy primality, aggregate matching |
| Independent secondary | 176,372 | Decimal exponent endpoints, Python range counts, separate 64-bit deterministic Miller–Rabin |
| **Total** | **414,852** | **Zero recorded audit failures** |

- Actual source window counts: 52 completed, 1 partial.
- Raw block rows: 1310; recorded failures across these rows: 0.
- Correct parity count for source anchor N odd: `(width + 1) // 2`, with width computed by an exact 25th root of N^18.
- Exact status change inventory: 56 aggregate row occurrences, 27 distinct anchors. The source labels and original bytes are retained in their historical form.
- Independent sampled prime tests: 28,460 first primes and 28,460 reflected partners; every tested factor is below 2^64.
- In the pilot repeat, identical mathematical fields accompany run times 0.872 and 0.870 seconds.

## FiberSpace and 5UP mathematical integration

**5UP Unit Procession / MUR:** The complete source-to-complement reflected pair p+(E−p)=E turns each verified sample into a zero-defect physical point; exact parity target counting is the natural physical interval domain.

**Track A / F (physical signed discrepancy):** The window data provide finite target populations and sample witnesses for comparing planned analytic lower bounds to observed target coverage. The distinction between a physical same-carrier count and a baseline CRT density estimate is preserved.

**Track B/C/BC (first owners and semiprime sectors):** The stored prime pairs are endpoint witnesses; owner-capacity calibration remains in the separate Batch 078 source tables, including the large mixed-owner data pending a split ingest.

**V69D (eventual-plus-finite):** The 52 completed ranges can be represented as a connected finite interval list with exact arithmetic endpoints. The V69D finite-base consumer can accept a kernel-verifiable per-target witness certificate or a trusted independently proved finite enumeration lemma for that interval. A complete per-target witness export is the next implementation input.

**V69E strict margin:** The all-target inequality q_floor+j_floor≥b_cap+1 is the independent placement research objective; the certificate archive provides extensive finite calibration and exact boundary regression tests.

## Recommended next actions

1. **Promote parity width arithmetic:** formalize `w^25≤N^18<(w+1)^25` and the physical target count `(w+1)//2` in the Lean certificate importer; preserve 27 source status-relabel examples as regression inputs.
2. **Produce complete finite evidence:** rerun or export per-target witnesses for the 84,015,944-target recorded interval in restartable chunks, verify with independently certified prime checkers, and produce Lean consumable interval membership receipts.
3. **Resume final 0.72 window:** at N=1,165,934,737, continue after E=1,168,031,888 for the remaining 637,882 even targets through the full even endpoint.
4. **Review remaining Initial Testing sources:** complete other historical code, log and metadata artifacts; maintain the 432 MB mixed-owner owner-load file as a chunk-transfer task.
5. **Cross-track handoff:** append Batch 079 corrected finite certificate identities to the existing V69 closure report while preserving earlier batch archives as immutable evidence.

## Custody and output policy

- Input folder: `5UP-MUR-Space/Working/Initial Testing/MetaData-OldREsults-Certificates and such` (Drive); all reads were read-only.
- Output folder: `5UP-MUR-Space/Working/ProjectReview/InitialTesting_UnorganizedDownloads_Review`, separate from the LedgerLog `Batches` archive.
- Every individual source file has a SHA-256, original metadata size, original Drive file ID and mathematical coverage status in `Batch_079_Block_Source_Registry.json`.
- Independent verifier source and audit JSON are included in the companion ZIP. No heavy full-window recomputation was performed.

