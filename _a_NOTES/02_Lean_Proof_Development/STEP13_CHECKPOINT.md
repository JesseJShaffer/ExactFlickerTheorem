# 5iBER AI Step 13 — Transformer Layer Checkpoint

## Geometry

- Layer: **16**
- Sequence length: **16**
- Hidden / intermediate: **960 / 2560**
- Q heads / KV heads / head dim: **15 / 5 / 64**
- RoPE theta: **100000.0**
- RMSNorm epsilon: **1e-05**

## Exactness

- All policy/mode outputs exactly match the resident-warm reference: **PASS**

## End-to-end layer timing

| Policy | I/O state | Total ms | Linear ms | Attention ms | Other math ms | Prefetch ms | Max diff | Max RSS KiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| compressed | evict_hint | 1151.431 | 1150.391 | 0.171 | 0.869 | 0.000 | 0 | 13,852 |
| compressed | warm | 1131.592 | 1130.518 | 0.170 | 0.903 | 0.000 | 0 | 13,852 |
| compressed | prefetch | 1134.964 | 1133.943 | 0.169 | 0.852 | 0.723 | 0 | 13,852 |
| resident | evict_hint | 1129.026 | 1128.013 | 0.171 | 0.842 | 0.000 | 0 | 13,852 |
| resident | warm | 1110.449 | 1109.419 | 0.169 | 0.861 | 0.000 | 0 | 13,852 |
| resident | prefetch | 1103.419 | 1102.298 | 0.168 | 0.953 | 0.680 | 0 | 13,852 |

## Primary comparisons

- Warm compressed / warm resident latency ratio: **1.0190×**
- Prefetched compressed / warm compressed ratio: **1.0030×**
- Evict-hint compressed / warm compressed ratio: **1.0175×**
- Warm compressed linear fraction: **99.91%**
- Warm compressed attention fraction: **0.02%**

## Executed layer graph

```text
input
  -> RMSNorm
  -> Q/K/V projections
  -> RoPE
  -> causal grouped-query attention + softmax
  -> O projection
  -> residual
  -> RMSNorm
  -> gate + up projections
  -> SiLU(gate) * up
  -> down projection
  -> residual
```

## Interpretation boundary

- The Babel path consumes projection weights directly from sign/exponent/mantissa planes; it does not materialize full BF16 projection tensors.
- Norm weights remain tiny exact BF16 vectors shared by both policies in this version.
- `evict_hint` is a best-effort page-cache hint, not a guaranteed physical cold-disk experiment.
- `prefetch` charges the explicit page-touch time separately and also includes it in total latency.
- This is one complete transformer layer with deterministic synthetic activations. It is not yet tokenization, embeddings, 32-layer inference, KV-cache generation, or LM-head sampling.
