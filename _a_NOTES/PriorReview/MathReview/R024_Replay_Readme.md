# R024 reproducibility — mathematical audit, not kernel acceptance

This versioned archive contains R019C–R024 complete living registry JSON snapshots and all R024 certificate scripts, source/capacity grids, primary and independent audit reports, theorem handoff, staged Lean source, and R025 checkpoint. The R023 parent source/capacity CSV, R021 source baseline CSV, and R022 cofactor CRT capacity CSV are included as immutable ancestry data.

To replay in a compatible local Python 3.10+ environment, preserve relative folders (`r024_work`, `r023_work`, `r021_work` and `5up_registry_*`). The original scripts refer to `/mnt/data`; in an isolated extraction copy you may replace this prefix by your local extraction root, without editing the manifest-controlled sources. Run the scripts `r024_source_sixfold.py`, `r024_interval_source_capacity.py`, `r024_independent.py`, `r024_threshold.py`, and `validate_r024.py` in that order. `r024_source_sixfold.py` uses a light prime sieve up to max(E)/2 and should remain comfortably below the established 8GiB budget.

The primary certificate routine never tests both complementary Goldbach endpoints for primality. The **independent** `r024_independent.py` does so solely to verify the finite `S−U=PP−SS` identity. The source-sixfold operator is applied to the unscreened lower-prime source pool, not to already accepted screened sources.

The partial-source interval and complete upper rough-semiprime capacity are independent physical populations. Their signed difference is a universal conditional Goldbach certificate when positive. The 14 verified positive target samples and the unfiltered PNT/Mertens asymptotic coefficient are separate evidence classes. The coupled phase discrepancy bound needed for an all-even proof remains OPEN.

The Lean source is a staged draft. No Lean compiler, `.olean`, or `#print axioms` receipt was created in this runtime. Original predecessors, Google Drive files and installed FiberSpace kernels are untouched.
