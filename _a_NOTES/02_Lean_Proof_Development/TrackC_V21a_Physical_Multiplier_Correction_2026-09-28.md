# Track C v21a: injectivity proof correction

The user's v21 manifest reports `physical_multiplier_compile_status=1`. The image theorem compiled with only standard axioms. At line 89, `omega` could not connect its opaque representation of `(fun q => 2*M-q*r) q'` with the multiplication term `q'*r`. The later cardinality and capacity theorems therefore reported `sorryAx` and must not be used from that run.

V21a changes just the injectivity proof: `change 2 * M - q * r = 2 * M - q' * r at hEq` makes the equality's two subtraction terms explicit before `omega` uses the bounds `q*r ≤ 2*M-2` and `q'*r ≤ 2*M-2`. The positive prime `r` then cancels from `q*r=q'*r`.

The V21 source was otherwise unchanged. The existing V20 stage is imported directly, and the root kernel is not edited.

```bash
bash run_trackc_physical_multiplier_v21a_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner records a new run ID, source and dependency hashes, compile status, and a build log. A successful result must show `physical_multiplier_compile_status=0` and no `sorryAx` in any of the four printed axiom lists.
