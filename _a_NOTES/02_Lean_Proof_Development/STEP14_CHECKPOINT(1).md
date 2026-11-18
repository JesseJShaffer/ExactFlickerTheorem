# 5iBER AI Step 14 — Full Traversal + Persistent KV Checkpoint

## Scope

- Layers: **32**
- Projection tensors: **224**
- Prefill tokens: **16**
- Decode tokens: **2**
- Repeats: **2**

## Exactness

- Final hidden state exact match: **PASS**
- Entire persistent K/V cache exact match: **PASS**

## Warm runtime

| Policy | Prefill total ms | Prefill linear ms | Decode total ms | Decode linear ms | KV bytes | Max RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| resident | 38256.581 | 38221.611 | 4013.527 | 4007.164 | 1,474,560 | 14,312 |
| compressed | 39641.821 | 39606.628 | 9120.524 | 9114.286 | 1,474,560 | 14,312 |

## Ratios

- Compressed / resident prefill latency: **1.0362×**
- Compressed / resident decode latency: **2.2724×**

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
