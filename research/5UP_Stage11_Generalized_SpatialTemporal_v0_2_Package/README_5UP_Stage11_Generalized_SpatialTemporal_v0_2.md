# Stage 11 Generalized Spatial x Temporal Void Capacity — v0.2

This package contains:

- `5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py`: self-contained analysis engine importing the unchanged 5UP P(n+1) source.
- `5UP_FirstIncidence_ExactOwner_Research_v1.py`: the original project's P(n+1) prime source.
- `test_5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py`: 13 regression families, including oracle-leakage and million-scale depth checks.
- `LegendreSpatialTemporalVoidCapacity_v0_2_UNCOMPILED.lean`: **research Lean proof candidate**, not Lean-kernel-certified.
- `5UP_Stage11_Generalized_SpatialTemporal_VoidCapacity_Findings_v0_2.md`: complete mathematical definitions, proofs, scope and numerical findings.
- `results/`: reproducible precomputed CSV and JSON for consecutive 5,000-shell W210 audit, 300 additional shells, and high-scale samples.

Install: Ubuntu Python 3.10+; standard library only. No external Python packages required. Copy files to the same directory and run tests first.

```bash
python3 test_5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py
python3 5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py \
  --range-start 5001 --range-end 5100 --wheels 210 \
  --max-depth 8 --min-cell-width 64 --owner-limit 16 \
  --audit-witness --out-dir v0_2_check
```

**What is generalized:** exact local cofactor-wheel upper bounds, spatial additivity, temporal margin release, and constructive prime witness extraction for *any* positive cell at *any* owner stage. **What is not proved:** the universal existence of a positive cell with a specified nontrivial finite-depth/phase bound for every S. That is the Stage 11 open Gate G6.

This package leaves the existing kernel untouched. No installed Lean build was performed here.
