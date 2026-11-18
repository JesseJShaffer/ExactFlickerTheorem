# Track C V23a: repair of two prime lower-bound steps

The V23 run `trackc-source-sieve-saturation-v23-20260928T100739Z` reported two `omega` failures, at lines 45 and 79. In both cases the goal was `s ≠ 1` and the context contained `Nat.Prime s`, but `omega` had not been given `2 ≤ s`. V23a explicitly supplies `hsPrime.two_le` in both proofs. No definitions or theorem statements changed.

The V23 axiom lists contained `sorryAx` because the file failed to compile. The V23a run must report status 0 and axiom lists without `sorryAx` before its theorems can be treated as verified.

Run from this package's directory:

```bash
bash run_trackc_source_sieve_saturation_v23a_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the successful V22 stage, stages a fresh V23a run, and records the kernel baseline checksum before and after. Send the log and manifest for review.
