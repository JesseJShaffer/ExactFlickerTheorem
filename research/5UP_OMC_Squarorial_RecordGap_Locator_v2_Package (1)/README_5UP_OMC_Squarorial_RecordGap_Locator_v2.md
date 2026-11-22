# 5UP / OMC / MUR Bounded Record-Gap Locator — v2

Status: local research prototype, 2026-11-12. **No world-record discovery is claimed.** Python 3.10+, standard library only. Core scan is native mod-30 quotient/strike geometry, not a generic full-integer byte sieve. It shares modular occupancy logic with sieve methods, so computational accuracy and speed require empirical comparison.

## Mathematical sources in `NewKernel/ES_Zeros`

- `SquareRootReciprocityAndShearWaveMap.lean`: `semiprime_qr_lpf_gpf`, `early_interference_lpf_inherited`, `gpf_only_above_sqrt_frontier`, `quotient_band_reciprocal_modulus_interval`, `InJointLPFGPFFiber`.
- `ExactLPFGPFMatrixLedger.lean`: `jointOwnerShell`, `lpfOwnerRow`, `gpfOwnerCol`, `lpf_gpf_matrix_fubini_conservation`.
- `Step57A_ExactSpeciesOrderingAndGPFToLPFLedger_v1.lean`: `SpeciesMapCell` with `lpfOwner`, `upCofactor`, `gpfGen`, and exact diagonal/off-diagonal GPF shell partition.

Their definitions motivate the two axes in this script: physical placement by LPF, combinatorial source by GPF. The Python script is a computational prototype, **not a Lean-generated executable** or a proof port.

## Operations

1. **Recursive native prime-owner bootstrap** through quotient/ray masks with square-onset activation.
2. **OMC occupancy byte** for eight coprime residues mod 30, four MUR mirrored residue pairs, optional 1001-byte mod-30030 phase template, and bounded owner-ray stamping. Owners only strike at or beyond their square onset.
3. **Primorial/squarorial coordinate rebase** `n = Y*W² + J*W + a` with `0<=J,a<W`. No `W²`-size array or expansion is necessary.
4. **Exact full scan** to finite bound, logging (a) strict new record heights and (b) first occurrences **of every observed gap width** independently of record status.
5. **High-coordinate phase ranking** using prior-window score `D_q(p,G)`, the number of unstruck odd positions in `(p,p+G]` after all prime-owner rows `<=q`. No next-prime information is used. The starting `p` is a *candidate* until separately certified prime.
6. **Optional bounded LPF/GPF audit**, applied only after ranking: factor shortlisted odd corridor slots with small owners `<=q`. When residual `r < (q+1)^2`, it is provably prime after all owners `<=q` were tested. Only then are exact GPF, `n/GPF(n)` quotient band, `R*S²*C³`, and indexed `P_k/SQ_j/C_l` emitted. Other slots carry explicit partial LPF and unresolved cofactor labels.

### Important distinction about a “large GPF cap”

`--owner-cutoff` is a maximum **small prime owner examined**, not an upper bound on the actual GPF of each integer. A proper composite multiple `n=m*g` with prime `g>sqrt(n)` is GPF-only at that `g` and inherits its LPF from `m` (when `m>=2` and `m<g`). Thus large GPFs are compatible with a bounded small-owner design. Where neither a bounded owner nor a fully resolved quotient is available, the script records a remaining unknown; it does not relabel it prime.

## Commands

Place the two `.py` files together and run:

```bash
python3 test_5UP_OMC_Squarorial_RecordGap_Locator_v2.py
```

Exact scan to 2 million (finite **first-occurrence** results, both categories):

```bash
python3 5UP_OMC_Squarorial_RecordGap_Locator_v2.py \
  --mode records --end 2000000 --tile-wheels 30000 \
  --output-dir gap_exact_2m
```

Research phase sweep near the published record-85 scale (`~10^20`) using a larger owner cutoff:

```bash
python3 5UP_OMC_Squarorial_RecordGap_Locator_v2.py \
  --mode rank \
  --start 101412319996363309000 \
  --end 101412319996363310000 \
  --target-gap 1854 --owner-cutoff 100000 \
  --tile-wheels 20000 --top 20 \
  --output-dir gap_rank_high
```

To add the bounded LPF/GPF factor ledger to a small number of shortlisted corridors:

```bash
python3 5UP_OMC_Squarorial_RecordGap_Locator_v2.py \
  --mode rank --start 1000000 --end 1004000 \
  --target-gap 34 --owner-cutoff 97 --top 8 --audit-top 4 \
  --output-dir gap_rank_with_gpf
```

`--audit-top 0` (default) leaves the high-performance ranking pass free of per-candidate factorization work. Expanding `--owner-cutoff`, tile size and the searched range changes runtime dramatically; memory and throughput require actual profiling.

## Output files

- `exact_local_first_occurrence_records.csv`: strict new maximum gap heights in a complete finite scan.
- `exact_first_occurrences_by_width.csv`: earliest occurrence of **each observed width** in the same complete finite scan (includes gaps 10, 12, 16, etc.).
- `phase_ranked_candidates.csv`: provisional starts ranked by Dq, with `prime_endpoints_certified=False` and `first_occurrence_certified=False`.
- `lpf_gpf_bounded_ledger.csv`: per-slot exact or partial owner/cofactor data for `--audit-top`.
- `lpf_gpf_bounded_summary.csv`: aggregate closure and unresolved-slot accounting.
- `run_summary.json`: range, cutoff, owner population, and certification limitations.

## What is needed for a **record-quality first occurrence** near `10^20`

- A higher-throughput Rust/C/AVX2 port of the bounded OMC wheel, with independently checked parity against this Python reference and persistent checkpointed ledgers.
- Fully certified prime endpoints; exact proof that no prime lies strictly between them. The bounded mask alone can certify each struck slot composite, but unstruck positions need an exact resolver.
- For a globally **first-occurrence** claim, an exhaustive lower-range search (or a rigorously accepted first-occurrence database that covers the earlier range). Finding a gap larger than the current published record is exciting, but the word “maximal” requires verification of the historical interval.
- Test candidate-selection merit against a held-out corpus, not only the 85 published records: prior phase features are heuristics until validated by prospective searches.

Do not misinterpret a `D_q=0` score: it certifies a composite corridor of the nominated width, **conditional on `p` being prime**. If `D_q>0`, the corridor contains unresolved odd positions that might be prime. In both cases, the next prime must be determined before reporting the gap's true length.

## Validation completed in this package

- Independent arithmetic tests for the native owner bootstrap, mirrored MUR ray masks at positions to `10^20`, 15 first strict records, exact squarorial rebase, prior-window Dq score, and bounded LPF/GPF factorization; six test families passed.
- Finite scan through `2,000,000` reproduces the first 20 strict maximal-gap records ending with `1,357,201 -> 1,357,333` (gap 132).
- A separate targeted 1000-integer range around `1.01412 * 10^20`, `--owner-cutoff 100000`, gave candidate Dq scores 61 and 73. These are **not reported prime gaps or first occurrences**.

