# R017 complete reproducibility / independent replay

The `v2` ZIP retains all immutable R001–R017 registry JSONs, the R014–R017 mathematical dependency scripts, R017 source/audit scripts and output checks. Every member except the manifest has a SHA-256 recorded inside the archive and verified after packaging. It is an audit record, not a Lean compiler acceptance certificate.

## Replay from a temporary root

1. Extract archive into a writable directory, preserving the relative paths such as `r014_work/r014_math.py`, `r015_work/r015_math.py`, `r016_work/r016_math.py`, `r017_work/audit_r017.py` and `5up_registry_r017/...`.
2. These original research scripts embed the shared research root `/mnt/data`. In an isolated copy (not in the archived originals), replace that prefix in the `.py` files with the extraction directory path. The source hashes in the manifest apply to the **original** scripts, before this host adaptation. Do not edit ancestor theorem JSONs.
3. From the extraction directory, run `python r017_work/audit_r017.py`, `python r017_work/independent_r017.py`, and `python r017_work/validate_r017.py`, after ensuring Python 3.10+ is available. All generated audit files may be written to a new run directory if adapting scripts further.
4. The certificate code imports prior arithmetic helper routines but does **not** import a Goldbach witness oracle. Separate trial-division oracles are only used to check outputs.
5. Lean source `5UP_R017_ProductPacking_Resonance_Seventh_Adapter_Draft.lean` is staged and must be compiled in a compatible Mathlib/FiberSpace host to claim acceptance. No imported axioms have been replayed in this environment.

**Warning:** `R017_Registry_Integrity.json` validates the original pinned archive registries and current R017 fields; don't assume rerun results establish a universal Goldbach margin. This research remains OPEN beyond the finite audited range.
