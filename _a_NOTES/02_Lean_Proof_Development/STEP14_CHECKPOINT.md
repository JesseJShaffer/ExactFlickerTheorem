# 5iBER AI Step 14 — Full Traversal + Persistent KV Checkpoint

## Scope

- Layers: **32**
- Projection tensors: **224**
- Prefill tokens: **8**
- Decode tokens: **1**
- Repeats: **2**

## Exactness

- Final hidden state exact match: **PASS**
- Entire persistent K/V cache exact match: **PASS**

## Warm runtime

| Policy | Prefill total ms | Prefill linear ms | Decode total ms | Decode linear ms | KV bytes | Max RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| resident | 10969.882 | 10954.412 | 1962.801 | 1960.340 | 737,280 | 14,344 |
| compressed | 13330.306 | 13314.749 | 4436.086 | 4433.625 | 737,280 | 14,344 |

## Ratios

- Compressed / resident prefill latency: **1.2152×**
- Compressed / resident decode latency: **2.2601×**

## Weight storage

- Exact BF16 projection bytes: **629,145,600**
- Babel projection bytes: **443,535,854**
- Equal-32KiB block-zlib payload bytes: **499,500,535**
- Babel gain vs block-zlib payload: **11.204%**

## Policy note

Step11 sampled layers 0/16/31 established babel_direct as compressed_stream_best there; Step14 tests full-model extrapolation as one end-to-end policy rather than claiming per-tensor owner benchmarking for all layers.

## Boundary

- This traverses all transformer layers with persistent per-layer K/V caches using deterministic synthetic input embeddings.
- It does not yet execute the tokenizer, embedding table, final RMSNorm, LM head, or sampling.
- Step14 tests Babel-direct as one full-model compressed policy. It does not claim a separately benchmarked per-tensor owner winner for all 224 projections.

## Evict-hint appendix

- Compressed evict / warm prefill: **1.1110×**
- Resident evict / warm prefill: **1.0450×**
