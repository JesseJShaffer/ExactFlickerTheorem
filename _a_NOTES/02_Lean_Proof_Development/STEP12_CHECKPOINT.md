# 5iBER AI Step 12 — Streamed Linear Runtime Checkpoint

## Acceptance
- Directory entries: **21**
- Compressed runtime owners: **{'babel_direct': 21}**
- Exact GEMV verification: **PASS**
- Full Step11 incidence retained in sidecar: **YES**
- Runtime directory lookup: fixed 64-byte entries; tensor entry `i` is at `64 + 64*i`.

## Compressed-stream runtime
- Sum streamed latency: **400.753 ms**
- Sum field-compute latency: **399.631 ms**
- Prior Step11 direct-kernel sum: **380.331 ms**
- Stream / compute overhead: **1.122 ms**
- Compute / Step11 ratio: **1.0507×**

## Resident reference
- Sum resident streamed latency: **182.867 ms**
- Sum resident compute latency: **181.891 ms**

## Storage policy
- Babel bytes across the 21 tested tensors: **41,642,946**
- Equal-granularity block-zlib payload bytes: **46,873,071**
- Babel storage gain: **11.158%**

## Latest 5iBER research incorporated
- Hot runtime metadata is not entropy-coded. It uses fixed arithmetic-addressed entries so lookup does not require decoding earlier records.
- Runtime and storage ownership remain separate.
- Owner code `0` remains reserved; full candidate incidence is preserved outside the owner projection.
- CL12 contextual BF16 coding is reserved as owner code `5` for a future cold/storage candidate. It is not promoted into the hot runtime because the uploaded CL12 tensor results were run against RC21 and no native runtime-decode measurement exists yet.
- Primorial/coprime/grid arms remain planner candidates for structural indexes and sidecars; they are not forced into tensor arithmetic without a measured win.

## Boundary
Step 12 is an executable streamed linear-projection runtime. It does not yet implement attention, RoPE, softmax, nonlinear MLP gating, residual connections, or a complete transformer forward pass.
