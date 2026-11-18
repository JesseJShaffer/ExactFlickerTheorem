# 5iBER AI Step 12 — Streamed Linear Runtime Checkpoint

## Acceptance
- Directory entries available: **21**
- Runtime entries selected: **7**
- Runtime scope: **filtered subset: tensor_ids=[7, 8, 9, 10, 11, 12, 13]**
- Selected layers: **[16]**
- Compressed runtime owners: **{'babel_direct': 7}**
- Exact GEMV verification: **PASS**
- Full Step11 incidence retained in sidecar: **YES**
- Runtime directory lookup: fixed 64-byte entries; tensor entry `i` is at `64 + 64*i`.

## Compressed-stream runtime
- Sum streamed latency: **133.607 ms**
- Sum field-compute latency: **133.200 ms**
- Matching Step11 direct-kernel sum for the same selected tensors: **127.077 ms**
- Stream / compute overhead: **0.407 ms (0.306%)**
- Compute / matching Step11 ratio: **1.0482×**

## Resident reference
- Sum resident streamed latency: **60.670 ms**
- Sum resident compute latency: **60.312 ms**
- Resident stream / compute overhead: **0.357 ms (0.593%)**

## Selected-subset storage policy
- Babel bytes for selected tensors: **13,881,107**
- Equal-granularity block-zlib payload bytes for selected tensors: **15,624,731**
- Babel storage gain on selected subset: **11.159%**

## Full-directory storage policy
- Babel bytes across all 21 directory tensors: **41,642,946**
- Equal-granularity block-zlib payload bytes across all directory tensors: **46,873,071**
- Babel storage gain across full directory: **11.158%**

## Latest 5iBER research incorporated
- Hot runtime metadata is not entropy-coded. It uses fixed arithmetic-addressed entries so lookup does not require decoding earlier records.
- Runtime and storage ownership remain separate.
- Owner code `0` remains reserved; full candidate incidence is preserved outside the owner projection.
- CL12 contextual BF16 coding is reserved as owner code `5` for a future cold/storage candidate. It is not promoted into the hot runtime because the uploaded CL12 tensor results were run against RC21 and no native runtime-decode measurement exists yet.
- Primorial/coprime/grid arms remain planner candidates for structural indexes and sidecars; they are not forced into tensor arithmetic without a measured win.

## Boundary
Step 12 is an executable streamed linear-projection runtime. It does not yet implement attention, RoPE, softmax, nonlinear MLP gating, residual connections, or a complete transformer forward pass.
