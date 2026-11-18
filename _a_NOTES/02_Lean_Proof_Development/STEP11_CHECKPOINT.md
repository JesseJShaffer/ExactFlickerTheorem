# 5iBER AI Step 11 — Streamed Layer-Bundle Owner Checkpoint

## Kernel mechanics carried forward

- Owner code `0` is reserved for no owner.
- Full candidate incidence is retained before selecting an owner.
- Owner selection is deterministic minimum measured complete latency under the policy.
- `resident_best`, `compressed_stream_best`, and `storage_owner` remain distinct.
- Cases are benchmarked one at a time to preserve bounded-memory streaming behavior.

## Aggregate

- Cases: **21**
- Total BF16 source bytes: **58,982,400**
- Total Babel bytes: **41,642,946**
- Total equal-granularity block-zlib payload bytes: **46,873,071**
- Babel storage gain vs block-zlib payload: **11.158%**
- Sum resident GEMV latency: **180.423 ms**
- Sum block-zlib GEMV latency: **526.722 ms**
- Sum Babel staged latency: **449.216 ms**
- Sum Babel direct latency: **380.331 ms**
- Direct / block-zlib bundle speedup: **1.3849×**
- Direct / Babel-staged bundle speedup: **1.1811×**

### Owner counts

- `compressed_stream_best`: `{'babel_direct': 21}`
- `resident_best`: `{'resident_raw': 21}`
- `storage_owner`: `{'babel': 21}`

## Per-layer

| Layer | Cases | Block-zlib ms | Babel staged ms | Babel direct ms | Direct speedup vs block-zlib | Babel bytes | Block-zlib bytes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 7 | 175.363 | 149.892 | 126.731 | 1.3837× | 13,914,486 | 15,646,446 |
| 16 | 7 | 175.391 | 149.872 | 127.077 | 1.3802× | 13,881,107 | 15,624,731 |
| 31 | 7 | 175.969 | 149.452 | 126.523 | 1.3908× | 13,847,353 | 15,601,894 |

## Interpretation

- This is still an isolated linear-layer bundle benchmark, not a complete transformer forward pass.
- A consistent compressed-stream owner across early/middle/late layers supports integrating the winner into a concrete linear-layer runtime.
- Resident raw BF16 is expected to remain fastest while the working set comfortably fits RAM; that is a separate policy, not a failure of the streamed representation.
- Primorial parapets remain unpromoted unless they improve a measured runtime/storage policy.
