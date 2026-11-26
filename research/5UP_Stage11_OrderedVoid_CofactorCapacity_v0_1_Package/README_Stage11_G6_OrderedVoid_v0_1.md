# 5UP Stage 11 — Ordered Void Cofactor-Wheel Capacity v0.1

This research package tests a new **finite sufficient Legendre certificate** built on the current `ExactFlickerTheorem` Stage 11 source. It preserves the native P(n+1) prime generator, source-owner waves, cuberoot three-band partition, Mod-4 rail labels and distinct anchor metadata.

Files: main Python experiment, nine test families, original native prime generator, uncompiled candidate Lean module, mathematical findings, and two experiment folders (consecutive S=33..5000 and selected higher shells). The folders contain CSV/JSON stage margins, owner release histories and cofactor capacities.

The cofactor cap `U_W(q,S)` counts **all wheel-coprime cofactor coordinates**, not just prime cofactors. It therefore provides a noncircular upper bound on actual distinct-prime semiprime owners. A positive `|R_z| - sum U_W` proves a prime lies in that complete square shell.

From this directory:

```bash
python3 test_5UP_Stage11_OrderedVoid_CofactorCapacity_v0_1.py
python3 5UP_Stage11_OrderedVoid_CofactorCapacity_v0_1.py \
  --range-start 33 --range-end 5000 \
  --output-dir stage11_g6_cofactor_results
```

Requires Python 3.10+; only standard-library dependencies. Optional separate independent audit in the research used sympy; not required for ordinary runs.

`LegendreOrderedVoidCofactorWheelCapacity_v0_1.lean` is a **proposed Lean bridge**, not a compiled or admitted theorem in the project. Copy into the `LegendreClosure` folder with the suffix removed and check with `lake env lean` before integration. The script does not itself certify the universal Stage 11 G6 hypothesis.
