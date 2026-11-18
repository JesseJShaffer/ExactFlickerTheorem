# 5iBER AI Step 10 — Full-Tensor GEMV Checkpoint

## Scope

Real full BF16 SmolLM2 projection tensors are benchmarked with the same deterministic activation vector.
The 32 KiB Babel strong-keep geometry remains fixed; no primorial parapet candidate is promoted in this step.

## Results

| Tensor | Shape | Babel vs block-zlib storage | Block-zlib ms | Babel staged ms | Babel direct ms | Direct speedup vs block-zlib | Direct speedup vs staged |
|---|---:|---:|---:|---:|---:|---:|---:|
| `self_attn_q_proj_weight` | 960×960 | +10.275% | 16.759 | 14.603 | 12.058 | 1.3899× | 1.2110× |
| `mlp_up_proj_weight` | 2560×960 | +11.237% | 43.427 | 37.059 | 31.277 | 1.3885× | 1.1849× |
| `mlp_down_proj_weight` | 960×2560 | +11.251% | 43.849 | 37.284 | 31.611 | 1.3871× | 1.1795× |

## Correctness

Every case requires exact floating GEMV output equality (`max_abs_diff = 0`) against resident raw BF16 before timing is accepted.

## Interpretation

- `resident raw BF16` remains the reference ceiling when the full tensor is already resident.
- `block-zlib` represents an equal-granularity compressed-stream baseline.
- `Babel staged` reconstructs a BF16 keep before arithmetic.
- `Babel direct` consumes sign/exponent/mantissa planes and performs GEMV without writing a reconstructed BF16 staging buffer.
- A consistent Babel-direct win across real projection shapes is evidence that the Step 9 field-compute benefit scales beyond the synthetic flat stream.
- This is still a CPU microkernel benchmark, not end-to-end transformer inference.
