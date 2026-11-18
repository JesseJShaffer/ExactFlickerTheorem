# 5iBER AI Structural Profiler — Step 4 Sample Checkpoint

- Source sample SHA-256: `5d9979cd0c0e1f7245492051ecb70adae25d253611466827709dbbf9f51faa65`
- Source sample bytes: 6,188,800
- Tensor catalog count: 290
- Layers observed: 32

## Verified

- All analyzed predictor transforms are exactly invertible on the measured samples.
- Metrics are payload-only sample measurements; Step 5 must charge predictor/owner metadata.
- Negative `delta_vs_raw_zlib9_pct` means the residual compressed smaller than the raw target payload.

## Previous-layer same-role candidates

Measured candidates that improved compressed payload:
- `post_attention_layernorm.weight` / `sub16`: -21.33% vs raw zlib9
- `post_attention_layernorm.weight` / `xor16`: -11.28% vs raw zlib9
- `input_layernorm.weight` / `sub16`: -6.01% vs raw zlib9

Measured candidates that did not improve payload:
- `mlp.up_proj.weight` / `sub16`: +3.48%
- `mlp.down_proj.weight` / `sub16`: +3.45%
- `mlp.gate_proj.weight` / `sub16`: +3.43%
- `self_attn.o_proj.weight` / `sub16`: +3.36%
- `self_attn.q_proj.weight` / `xor16`: +3.26%
- `self_attn.v_proj.weight` / `sub16`: +3.20%
- `self_attn.q_proj.weight` / `sub16`: +3.16%
- `self_attn.k_proj.weight` / `sub16`: +3.16%
- `self_attn.k_proj.weight` / `xor16`: +3.15%
- `self_attn.o_proj.weight` / `xor16`: +3.06%
- `mlp.gate_proj.weight` / `xor16`: +2.99%
- `self_attn.v_proj.weight` / `xor16`: +2.93%

## Previous-row candidates

- `model.embed_tokens.weight` / `sub16`: -2.58% vs raw zlib9
- `model.embed_tokens.weight` / `xor16`: -1.27% vs raw zlib9

## Interpretation

- Do not generalize one predictor across tensor roles.
- Layernorm behavior is structurally different from dense projection weights.
- Predictor promotion is deferred until metadata-inclusive first-owner accounting in Step 5.
