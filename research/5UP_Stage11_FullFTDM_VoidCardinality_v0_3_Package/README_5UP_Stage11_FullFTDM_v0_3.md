# 5UP Stage 11 — Full FTDM Void Cardinality v0.3

Research bridge between the compiled Stage 11 kernel (#125, #128) and the prior spatial-temporal v0.2 engine.

## Run

```bash
python3 test_5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py
python3 5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py \
  --shells 36 177 316 6715 9489 10000 50000 \
  --wheel 210 --cells 8 --audit \
  --export-void-coordinates --export-prime-positions \
  --general-window 2 1000 \
  --out-dir stage11_ftdm_cardinality
```

- `--audit` runs an independent segmented prime sieve **after** the FTDM count. It is not used to choose Void coordinates or build channel hits.
- Full FTDM owner evaluation is required for *exact* cardinality. Partial owner stages retain rigorous lower/upper cardinality brackets.
- `--cells` sets a predetermined equal-width physical shell partition. The per-cell cardinality identity is exact regardless of this choice.
- `--wheel` controls wave-frame length and prospective cofactor bound only; actual prime counts do not depend on it. Valid options: 2,6,30,210,2310,30030,510510, with largest prime factor <= S.
- Python uses the original native `P(n+1)` source and the existing v0.2 `build_field`. Both files are bundled.

The optional `--general-window A B` computes the full proper-shadow polynomial outside square shells, retaining genuine multi-hit coefficients and preserving the prime-birth coordinates.

The script prints complete FTDM counts, exports the wave frame/rail/owner ledgers, and has 13 passing tests. A Lean bridge candidate is included but has **not** been compiled. No universal Legendre/G6 positivity result is asserted.
