# T5 → C4 Direct Validation

This package targets the accepted **C4 Fix2** kernel surface.

It deliberately respects the current compatibility boundary:

- public `murhpc-api-v1`: health/Bézout/paired arithmetic only;
- C2b owner masks: direct Lean imports;
- C3b finite queries/cofactor-cardinality bridge: direct Lean imports;
- C4 SignedQR/Shear: direct Lean imports.

The owner/query/Shear smoke operation names are acceptance-harness surfaces,
not public JSON API operations.

## 1. Verify the current kernel surface

Copy `TwinFlickerT5C4SurfaceAudit.lean` into the project root and run:

```bash
cd ~/Fork/FiberSpaceCombined
lake env lean TwinFlickerT5C4SurfaceAudit.lean
```

This checks that the C2b/C3b/C4 and TrackC declarations used by the next
formalization step are all present in the current checkout.

## 2. C4-direct T5 residue audit — sample

From an environment containing the accepted `murhpc_api` wheel:

```bash
python3 t5_c4_shear_batch_audit.py \
  --project ~/Fork/FiberSpaceCombined \
  --mask-stages ~/Documents/Working/StrikeviewPro/TEsting/Working/Theory/HideoKuze/5UP-Mod-Space/TwinFlicker_T5_Cofactor/cofactor_mask_stages.csv \
  --samples 512 \
  --seed 8308598048494833638 \
  --backend interpreter \
  --output-dir TwinFlicker_T5_C4_Direct_512
```

The script:

1. asks the accepted Lean service for the Bézout certificate of every selected
   `(q, ell)` pair;
2. verifies the T5 ledger residues against that certificate;
3. generates ordinary Lean theorem statements specializing C4
   `ShearWave.inversePhase` to:
   - `q*p - 2`, whose forbidden cofactor class is `+2*q^-1 mod ell`;
   - `q*p + 2`, whose forbidden cofactor class is `-2*q^-1 mod ell`;
4. invokes `lake env lean` on the generated theorem batch;
5. rejects any generated proof body containing `sorry`, `admit`,
   `decide`, or `native_decide`.

## 3. Full T5 mask ledger

After the 512-row sample passes:

```bash
python3 t5_c4_shear_batch_audit.py \
  --project ~/Fork/FiberSpaceCombined \
  --mask-stages ~/Documents/Working/StrikeviewPro/TEsting/Working/Theory/HideoKuze/5UP-Mod-Space/TwinFlicker_T5_Cofactor/cofactor_mask_stages.csv \
  --samples 0 \
  --seed 8308598048494833638 \
  --backend interpreter \
  --output-dir TwinFlicker_T5_C4_Direct_FULL
```

`--samples 0` means all rows. Duplicate `(q,ell,residue)` cases are collapsed
before Lean proof generation, while conflicting duplicates cause failure.

## 4. What this proves/checks

For every generated case, Lean checks:

```text
q*u + ell*v = 1
inversePhase ell u 0 0 q (-2) 0 = forbidden_minus
inversePhase ell u 0 0 q ( 2) 0 = forbidden_plus
ell | q*forbidden_minus - 2
ell | q*forbidden_plus  + 2
```

The C4 specialization is exact because:

```text
waveValue 0 0 q (-2) p = q*p - 2
waveValue 0 0 q ( 2) p = q*p + 2
```

Thus this is a direct kernel validation of the T5 cofactor forbidden-residue
geometry, not merely a Python modular-inverse comparison.

## 5. What remains distinct

Do **not** identify this raw cofactor-residue strike with first ownership.

The accepted next stack is:

```text
C4 inverse cofactor phase
    -> C2b smaller-prime / owner mask
    -> C3b finite owner-prefix query
    -> QueryFiber cofactor-cardinality equality
    -> T5 finite occupancy discrepancy J_ell
```

That distinction is important for the next formal `TwinFlickerCofactorMask.lean`
module.
