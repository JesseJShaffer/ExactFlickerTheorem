# Batch 091 — Source-Preserving Mathematical Audit

**Scope:** Initial Testing / Unit Procession results ledger; Development.zip; historical 1e9 block receipt; supporting source code.  
**Date:** 2026-10-15/16 UTC working session.  
**Source custody:** originals read-only, SHA-256 anchored in `Batch_091_Source_Registry.json`. This report is new and does not overwrite research data.  
**Relation to prior review:** Batches 076–090. B091 emphasizes entire LPF shape ledger, square-root fracture semantics, diagonal CRT counter, and development archive. The billion-run receipt is cited only as a cross-check, not independently re-executed.

## Verification at a glance

| Item | Scope and independently tested result |
|---|---|
| Primary checks | **12,854,440**, zero failures |
| Secondary independent checks | **64,883**, zero failures |
| Combined | **12,919,323 checks** |
| Full Unit Procession ledger | **49,998** even targets, E=6..100,000 |
| Recorded layer partitions | **499,980** cutoff-layer records, all algebraically checked |
| Independently replayed full LPF cutoff sets | **206** targets × 10 cutoffs |
| Sum of Goldbach representations | **25,366,982** unordered odd pairs |
| Original telemetry roundtrip | **10,000,000** byte-equal 4dp records, separate non-number-theory evidence |
| Source reported billion-run blocks | **120** blocks / **500,049,998** even targets, structural manifest audit only |
| Development archive | **14** hashed non-directory members, ZIP CRC test passed |

### Principal exact theorem: cutoff-sensitive LPF fracture

For even E≥6, define the half-carrier A(E) = {a : a odd, 3≤a≤E/2} and b=E−a. For a cutoff B, mark a split blocked exactly if *one composite endpoint* has LPF at most B. Then disjointly

\[ S_B(E) = G(E) \sqcup D_B(E), \qquad |S_B(E)|=|G(E)|+|D_B(E)|. \]

Here G(E) comprises true prime-prime pairs, D_B(E) comprises composite-contaminated survivors. At B≥floor(sqrt(E−3)), D_B(E)=∅ for the physical odd half-carrier, because every composite endpoint lies between 3 and E−3 and therefore has a prime factor ≤floor(sqrt(E−3)). This is a **mathematical identity**, not an all-target guarantee G(E)>0.

The historical Development `candidate_fracture_identity.py` instead sets B=floor(sqrt E) and demands **lpf(a)>B and lpf(E−a)>B** without a proper-composite exception. That filter discards both small primes and all composites. Consequently its reported |D|=0 is tautological, and its F is the true prime-pair subset surviving that filter, **not all Goldbach pairs**. At E=100 there are 12 *ordered* odd prime pairs, of which only 10 survive its >10 cutoff.

### Principal exact theorem: strict-half diagonal correction

An unordered odd-prime count on a closed half carrier includes a=E/2 when E/2 is an odd prime. The historical `The CRT Modular Splitter.py` code uses `range(2, E//2)` (the right endpoint excluded). Therefore

\[G_{\mathrm{strict}}(E) = G_{\mathrm{closed}}(E) - \mathbf{1}_{\operatorname{Prime}(E/2)\;\land\;E/2>2}.\]

No overcount or contradictory prime-density assumption is required to repair this endpoint discrepancy. Separately, the classic unconditional four-divisor subfamily is E=8 or E=2p with p odd prime; it has witness 3+5 or p+p, respectively.

### Scope and computational qualifications

The primary count oracle is a sieve plus FFT convolution using rounded integral counts with observed float error < 10^-5; an independent SPF/trial-division oracle directly enumerated **1499** distributed even targets. The primary audit reads and checks **every source JSONL row** and every reported layer fracture; it also independently re-enumerates all survivor positions for 206 selected targets. The original 100-million-prime / 1-billion-target producer was **not** re-executed. The 10-million-record compression equality verifies round-trip for **four-decimal-place strings only**, not all floating point numbers. No inference to an unconditional Goldbach proof is drawn from finite data.

## Original Drive source custody

| ID | Source | Bytes | SHA-256 prefix |
|---|---|---:|---|
| S01 | [unit_procession_results.jsonl](https://drive.google.com/file/d/1709ZulmQ_j_4rB18Y75SeZ-ARPyRnOS9/view) | 181,862,845 | `baae7550f8af9c61…` |
| S02 | [unit_procession_summary.csv](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view) | 2,183,665 | `705ca070450d573b…` |
| S03 | [unit_procession_run_summary.json](https://drive.google.com/file/d/1dH8iDyliXEcljQQKe-X94P5gHsCvefx6/view) | 1,303 | `ce029f482d654c6d…` |
| S04 | [unit_procession_verification.json](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view) | 7,735 | `47a21ab7257f13b0…` |
| S05 | [goldbach_1e9.jsonl](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view) | 10,028 | `dd46fdfab5d87a29…` |
| S06 | [Development.zip](https://drive.google.com/file/d/1tSuo9RjRlDQx1Qnpkpyo1N1vi0cBNZjs/view) | 121,625,509 | `92f4a59efb7d8bef…` |
| S07 | [unit_procession_mk2.py](https://drive.google.com/file/d/1v9PJzBkVEGz66oUqGSyF25DrJdR8JerL/view) | 15,640 | `a7642044131a739e…` |

Individual `Development.zip` member checksums, CRC-32s, and file lengths appear in the JSON registry. The ZIP contains randomized *telemetry* proof-of-concept data, not Goldbach pair certificates. Two source CSV members contain identical 10-million-record byte streams. All source members remain intact.

## Numbered mathematical and engineering findings

#### PR-091-001 — Original interval completeness
**Status:** Finite independently verified  
**Sources:** S01, S02  
Every even target from E=6 to E=100,000 appears once, in order: 49,998 distinct targets; CSV and JSONL agree.

#### PR-091-002 — Source-representation agreement
**Status:** Finite independently verified  
**Sources:** S01, S02  
Each CSV prime-pair representation count agrees with an independently generated odd-prime FFT convolution with its diagonal adjustment.

#### PR-091-003 — Prime table population
**Status:** Finite independently verified  
**Sources:** S03  
A fresh sieve gives pi(100,000)=9,592, consistent with the historical source summary.

#### PR-091-004 — Composite table population
**Status:** Finite independently verified  
**Sources:** S03  
Exactly 90,407 composites occur in 4 through 100,000, matching the original prime-square-ceiling population.

#### PR-091-005 — Full finite pair count
**Status:** Finite independently verified  
**Sources:** S01, S02  
Summing the 49,998 independent half-domain Goldbach counts yields 25,366,982 unordered odd-prime pair representations.

#### PR-091-006 — Mean finite pair count
**Status:** Finite independently verified  
**Sources:** S03  
25,366,982/49,998 = 507.359934397...; the original rounded mean was 507.3599344.

#### PR-091-007 — Maximum representation count
**Status:** Finite independently verified  
**Sources:** S03  
The finite peak in E≤100,000 is 2,168 unordered odd-prime pairs at E=99,330.

#### PR-091-008 — Minimum representation count
**Status:** Finite independently verified  
**Sources:** S03  
For the inclusive test range E≥6 the minimum is 1 at E=6 (3+3).

#### PR-091-009 — Hardest first-witness low endpoint
**Status:** Finite independently verified  
**Sources:** S03  
Among all 49,998 finite targets the largest minimum left-prime endpoint is 293 at E=63,274, giving 293+62,981.

#### PR-091-010 — First-match midpoint-distance extreme
**Status:** Finite independently verified  
**Sources:** S03  
The largest midpoint distance of the earliest ascending-left-prime witness is 49,994 at E=99,994 (3+99,991). It is NOT the minimum balanced-witness radius K_min.

#### PR-091-011 — Finite covered-target claim
**Status:** Finite independently verified  
**Sources:** S01, S03  
Every recorded E from 6 through 100,000 has at least one odd-prime witness, independently recovered by convolution and spot-check direct enumeration.

#### PR-091-012 — Earliest witness minimality
**Status:** Finite independently verified  
**Sources:** S01, S02  
For every source first_witness=(a,E-a), the two factors are independently prime and no smaller odd left-prime endpoint is a witness.

#### PR-091-013 — Unit Procession coordinates
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S07  
For n≥2, X(n)=n, Y(n)=lpf(n), Z(n)=n/lpf(n) and X=Y·Z. This is an exact number-theoretic coordinate identity.

#### PR-091-014 — Prime boundary
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S07  
For n≥2, Z(n)=1 if and only if n is prime. It is essential to exclude n=1.

#### PR-091-015 — Complementary nonnegative defect
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S07  
For odd a,b≥3, Z(a)+Z(b)-2≥0, vanishing exactly when both endpoints are prime.

#### PR-091-016 — Total cutoff-layer archive
**Status:** Finite independently verified  
**Sources:** S01  
There are 499,980 layer records: 10 specified LPF cutoffs at each of 49,998 even targets.

#### PR-091-017 — Cutoff-sensitive exact fracture identity
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S01, S07  
At any LPF cutoff B using proper composite-owner strikes, survivor count equals Goldbach pairs plus unresolved composite-contaminated survivors.

#### PR-091-018 — All recorded layer fractures verified
**Status:** Finite independently verified  
**Sources:** S01  
For all 499,980 layer records, survivors=goldbach_survivors+unresolved_composite_survivors. No mismatches.

#### PR-091-019 — Monotonicity and fraction fields
**Status:** Finite independently verified  
**Sources:** S01  
At each target the surviving count is nonincreasing with B, and the recorded coverage fraction equals 1-survivors/candidate_splits within rounding tolerance.

#### PR-091-020 — Direct LPF layer replay
**Status:** Finite independently verified  
**Sources:** S01  
For 206 independently selected even targets, all ten layers were recomputed from exact LPF and prime oracles, including each unresolved-composite count.

#### PR-091-021 — Mirrored prime-resonance count
**Status:** Finite independently verified  
**Sources:** S03  
The collapsed-layer count agrees with the count of primes p≤floor(sqrt(E−3)) that divide E; prime 2 must be included.

#### PR-091-022 — Mean collapsed layers
**Status:** Finite independently verified  
**Sources:** S03  
The audited average is 2.430497219888... collapsed prime layers per target, matching the source rounded 2.43049722.

#### PR-091-023 — Prime-square LPF ceiling
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S07  
For composite n≥4 and p the largest prime ≤floor(sqrt n), lpf(n)≤p. The prime-square p² is the first LPF-p-owned composite.

#### PR-091-024 — Prime-square check scope
**Status:** Finite independently verified  
**Sources:** S03  
The recorded finite source checks cover the 90,407 composites in [4,100,000]; the universal statement is justified separately by elementary factorization.

#### PR-091-025 — Correct four-divisor classification
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S04  
For even E≥6 with exactly four positive divisors, either E=8 or E=2p for an odd prime p.

#### PR-091-026 — Unconditional additive witness in subfamily
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S04  
The Goldbach witness is 3+5 for E=8, and p+p for E=2p with odd p prime. E=8 is the necessary prime-cube exception to E/2 being prime.

#### PR-091-027 — Finite four-divisor population
**Status:** Finite independently verified  
**Sources:** S04  
Original source reports 41,538 such even E≤1,000,000; independent check in [6,100,000] finds 5,133.

#### PR-091-028 — Exact local CRT survivor count
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S06  
For an odd prime p, paired residues r and E−r forbid two positions unless p∣E, when they merge into one; local allowed count is p−2 or p−1.

#### PR-091-029 — Exact wheel over 2,3,5,7,11
**Status:** Finite independently verified  
**Sources:** S06  
For P=2,310, direct enumeration agrees with the product of local survivor counts for each even E=6,8,…,498.

#### PR-091-030 — CRT full-period versus physical-window distinction
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S06  
The exact wheel count is periodic. Transferring to a physical half-carrier requires its translated interval-prefix count; the period product is not that prefix count.

#### PR-091-031 — Square-root cutoff exhausts composite LPF
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
The source candidate_fracture_identity.py sets y=floor(sqrt E). Any 2≤a≤E−2 with lpf(a)>y must be prime, because composite lpf(a)≤floor(sqrt a)≤y.

#### PR-091-032 — Fracture term identically zero
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
Therefore the source-defined rough set C consists only of prime-prime pairs with both primes >y; source-defined D=|C|−|F| is identically zero, not an estimate of composite overlap.

#### PR-091-033 — The cutoff excludes real witnesses
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
At E=100, the ordered true-prime-pair set has 12 entries, but the square-root-cutoff rough set retains 10 and excludes 3+97 and 97+3.

#### PR-091-034 — Verified fracture test domain
**Status:** Finite independently verified  
**Sources:** S06  
For all even E=6..2,000, independent SPF counts confirm D=0 and C=F restricted to both endpoints >floor(sqrt E).

#### PR-091-035 — Correct repair for V69
**Status:** Handoff / conditional theorem interface  
**Sources:** S06, S01  
Use a smaller rough cutoff to retain composite survivors, and include a separate exception term for genuine prime-pair endpoints at or below the selected cutoff.

#### PR-091-036 — Strict-half exclusion
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
The CRT splitter enumerates left endpoints in [2,E/2), excluding the diagonal a=E/2, so it does not count p+p when E=2p.

#### PR-091-037 — Finite diagonal omission census
**Status:** Finite independently verified  
**Sources:** S06  
The strict-half scan misses one valid representation at each E=2p with odd prime p; in even E=6..2,000 that happens at 167 targets.

#### PR-091-038 — Exact strict-half repair
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S06  
With otherwise correct prime predicates, G_strict(E)=G_half(E)−1_{E/2 is an odd prime}; explicitly include the midpoint when it is an odd prime.

#### PR-091-039 — Archived 1e9 target blocks
**Status:** Original-source report only  
**Sources:** S05  
The original goldbach_1e9.jsonl reports 120 contiguous half-open blocks, 500,049,998 even-target positions, no source-recorded failures, and maximum first-prime probe 1,789. This is not an independent re-run of all targets.

#### PR-091-040 — Structural block consistency
**Status:** Finite independently verified  
**Sources:** S05  
Every block count matches its half-open even interval; adjacent blocks meet exactly, including the last upper endpoint 1,000,100,001 which is odd and exclusive.

#### PR-091-041 — Complete ZIP member inventory
**Status:** Archive-data integrity check  
**Sources:** S06  
The source ZIP contains 15 directory entries including one directory, comprising 11 Python files, two CSV files and one binary packing file; all members passed CRC testing and are individually hashed.

#### PR-091-042 — Telemetry roundtrip equality
**Status:** Archive-data integrity check  
**Sources:** S06  
The source has 10,000,000 four-decimal telemetry records. Original and restored CSV byte streams match in full and have the same independently computed SHA-256 digest.

#### PR-091-043 — Packed telemetry footprint
**Status:** Archive-data integrity check  
**Sources:** S06  
A 40,000,000-byte packed Int32 file contains one four-byte integer per telemetry record; the source CSV strings occupy 93,905,213 bytes each.

#### PR-091-044 — Quantization is not arbitrary-float losslessness
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
Float→round(10^4·x)→Int32→float restores four-decimal input, but maps 0.00006→0.0001 and 2.123456→2.1235. Thus not lossless for arbitrary floating-point values.

#### PR-091-045 — Int32 representable-range restriction
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
At decimal scale w=4 the safe signed input magnitude is ~214,748.3647. Converting x=300,000 to Int32 overflows; the observed NumPy restoration is −214,748.3648 with a warning.

#### PR-091-046 — Boolean bitpacking exactness
**Status:** Universal mathematical identity (direct proof)  
**Sources:** S06  
For binary {0,1} states, packbits/unpackbits with original length is an exact 8-to-1 byte representation (unlike lossy float quantization).

#### PR-091-047 — Chunk output retention
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
The hpc_memory.py processor retains each transformed chunk in a list then concatenates all chunks; input chunking alone does not make its total result memory constant.

#### PR-091-048 — Cube-root tensor bound counterexamples
**Status:** Source-definition flaw independently demonstrated  
**Sources:** S06  
The 5up_tensor_probe.py variant tests relative_error≤E^(−1/3). At E=1,000, 10,000, and 100,000 the observed relative errors ~2.469, 2.752, 3.172 all exceed the respective bounds.

#### PR-091-049 — Definition mismatch in density comparison
**Status:** Handoff / conditional theorem interface  
**Sources:** S06  
The historical tensor compares a cube-root-sieved rough survivor count to C2·E/(log E)^2, so the error is not a pure prime-pair discrepancy without converting both populations to the same carrier.

#### PR-091-050 — Lean cutoff-sensitive fracture theorem
**Status:** Handoff / conditional theorem interface  
**Sources:** S01, S07  
Prove for every E,B: roughSurvivorSet(E,B) = GoldbachPairs(E) ∪ unresolvedCompositeSet(E,B), disjoint, with a separate formula for any excluded genuine prime endpoints.

#### PR-091-051 — Lean diagonal inclusion lemma
**Status:** Handoff / conditional theorem interface  
**Sources:** S01, S06  
Unify strict-half and closed-half counters through the indicator 1_{Prime(E/2) ∧ odd(E/2)}. Treat E=8 / E=2p base cases explicitly.

#### PR-091-052 — Finite-to-universal boundary
**Status:** Handoff / conditional theorem interface  
**Sources:** S01, S03  
The 49,998-target ledger validates exact definitions and data fields, but is not an all-target inequality. The V69 receiving proof needs an independently derived strict bound on composite capacity or signed placement slack.

#### PR-091-053 — Retain first-owner and resonance separation
**Status:** Handoff / conditional theorem interface  
**Sources:** S01, S06  
Avoid treating raw CRT strikes as exclusive LPF owners; stage overlaps, prime self-divisor exclusions, and full-period physical interval transfer must remain explicit.

#### PR-091-054 — K_min distinct from first witness
**Status:** Handoff / conditional theorem interface  
**Sources:** S01, S02  
The source first_a is the smallest left endpoint, not the minimum distance from the midpoint. Neither quantity should silently substitute for the other in Track F window lemmas.

#### PR-091-055 — Finite proof-certificate scope
**Status:** Handoff / conditional theorem interface  
**Sources:** S04, S05  
The historical up-to-1e9 block manifest has consistent interval structure but lacks complete independently checked witnesses for every target in this batch. Source-reported high-range coverage remains distinguishable from proof certificates.


## Formalization route into FiberSpace V69

**Lemma L1 — physical carrier.** Fix E≥6 even, odd 3≤a≤E/2, b=E−a. Establish a concrete bijection from half-carrier offsets to physical pairs and define proper composite owners, never using raw divisibility by a prime endpoint as composite evidence.

**Lemma L2 — unique LPF classification.** For composite endpoint x, its smallest prime divisor is uniquely defined. The union over owner generators accounts for exactly all composite-contaminated splits; exact owner slices are disjoint when assigned the first obstructing prime.

**Lemma L3 — cutoff fracture with prime-endpoint exception.** Prove S_B(E)=G(E)⊔D_B(E) for *proper composite strikes*. If a raw divisibility sieve is used instead, add excluded genuine prime pairs explicitly, reproducing the B089 repair. Distinguish this theorem from `candidate_fracture_identity`'s overaggressive B=floor(sqrt E) filter.

**Lemma L4 — full LPF certification horizon.** For odd half pairs, the larger endpoint ≤E−3, so H(E)=floor(sqrt(E−3)) suffices as a universal proper-obstruction horizon. In midpoint coordinates E=2M this is H(M)=floor(sqrt(2M−3)).

**Lemma L5 — CRT and endpoint strictness.** Count forbidden residue collisions exactly by whether p∣E; translate complete periods to the physical interval; include the a=E/2 diagonal in the closed carrier. Keep the four-divisor E=8 and E=2p cases separately available.

**Lemma L6 — independent quantitative capacity gate.** On the same carrier, establish a strict independent upper bound for the composite survivor/owner capacity (or strict positive signed slack) to infer G(E)≥1. The exact identities in L1–L5 provide the conversion, but by themselves do not supply this strict all-target bound.

## Reproduction

```bash
python3 Batch_091_Primary_Audit.py --root /path/to/source_files --out primary.json
python3 Batch_091_Secondary_Audit.py --root /path/to/source_files --out secondary.json
```

The scripts expect the seven source objects listed above as immutable files with the registry's local filenames. Both scripts are packed in the audit ZIP alongside their actual JSON outputs. The archive deliberately excludes the 182MB original JSONL and 122MB development ZIP, which remain available by original Drive links.

## Archive disposition and unreviewed adjacent data

B091 independently validates the complete 49,998-target historical Unit Procession ledger; the separate 432MB `cube_depth_mixed_owner_loads.csv` remains subject to the 256MiB single-fetch connector limit and was not read. High-range producer claims and other prior batch findings retain their original verification scopes. No Google Drive original was modified or replaced.
