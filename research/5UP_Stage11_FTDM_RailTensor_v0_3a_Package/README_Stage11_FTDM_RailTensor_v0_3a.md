# Stage 11 v0.3a — FTDM Four-Rail Capacity and Half-Shell Certificates

This package builds on the exact Stage 11 v0.3 FTDM cardinality engine to produce **prospective positive prime-cardinality certificates per mod12 rail** before evaluating the full higher-owner bank.

Run the 16-test Python suite:

```bash
python3 test_5UP_Stage11_FTDM_RailTensor_v0_3a.py
```

Reproduce the source/cofactor tensor, exact periodic floor caps, rail/physical-cell cardinalities and ordered owner margins:

```bash
python3 5UP_Stage11_FTDM_RailTensor_Capacity_v0_3a.py \
  --shells 36 177 316 6715 9489 10000 50000 \
  --wheels 210 30030 510510 --cells 8 --audit \
  --out-dir rail_tensor_results
```

Reproduce the independent **515-shell W210 rail-or-half-shell certification**, using the prior v0.1b frontier CSV (also bundled). The previous CSV selects the 515 initially inconclusive shells; the script then recomputes their rough sets and all rail capacity bounds from scratch:

```bash
python3 5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py \
  --frontier-csv w210_frontier_all_shells.csv \
  --wheel 210 --max-depth 1 --out-dir rail_half_frontier
```

To compute any standalone shell without relying on the previous frontier:

```bash
python3 5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py \
  --shells 6715 8529 9489 10000 \
  --wheel 210 --max-depth 1 --out-dir standalone_shells
```

**Core theorem:** On cube-root-rough square-shell cells, `pi_a(J) >= rough_a(J) − prospective_cofactor_capacity_W,a(J)`. The capacity can be calculated exactly by a period-`2W` residue prefix, and the four individual margins add to the whole-cell margin. This implication is mathematical and parameterized. The claim that one of eight rail/half-shell margins must be strictly positive for **every** S is not proved.

The original project `5UP_FirstIncidence_ExactOwner_Research_v1.py`, v0.2 capacity engine and v0.3 FTDM engine are included as source dependencies. No project kernel files are modified.
