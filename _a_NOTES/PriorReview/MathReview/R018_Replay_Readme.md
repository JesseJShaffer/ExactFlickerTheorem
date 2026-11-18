# R018 isolated replay — reproducibility and source audit

Archive contents include the exact R001–R018 registry JSON ancestry, all R018 mathematical/audit/builder/validator scripts, complete finite certificate data, the independent trial-division oracle, the staged Lean definition file, the source-index evidence ledger and the R019 checkpoint. A SHA-256 manifest checks every content member except the manifest itself. External original Lean kernel source bytes are **not** bundled; their read-only Drive custody links and digests are in the reviewed source registers.

Extract to an **isolated scratch folder** to avoid changing `/mnt/data` or installed kernel files:

```bash
mkdir -p /tmp/5up-r018-replay
unzip -q 5UP_Goldbach_Registry_R018_Reproducibility_and_Source_Audit.zip -d /tmp/5up-r018-replay
export FIVEUP_BASE=/tmp/5up-r018-replay
python3 "$FIVEUP_BASE/r018_work/audit_r018.py"
python3 "$FIVEUP_BASE/r018_work/independent_r018.py"
python3 "$FIVEUP_BASE/r018_work/build_r018.py"
python3 "$FIVEUP_BASE/r018_work/validate_r018.py"
```

The primary arithmetic never selects Goldbach witnesses; its separate trial-prime count is a **post-calculation audit** only. The independent oracle explicitly enumerates finite physical endpoints, unlike the CRT algorithm. The fixed-cutoff no-go uses divergence of the prime reciprocal series, not a claim of a Goldbach counterexample. The Lean file is uncompiled and no source files in any FiberSpace kernel were changed.
