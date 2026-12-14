# MUR V10 Native Clock and Species Hardening

This is an incremental source and evidence package for the existing ExactFlickerTheorem Lean 4.36.0 workspace. It contains only four new proof modules, verification evidence and scripts, a focused native-source review, a compact integer diagnostic, and the update report. It does not contain a copy of the native kernel, predecessor sources, PDF archives or a Lean distribution.

Read [UPDATE.md](UPDATE.md) for the mathematical construction, numerical result, explicit assumptions and remaining obligations. Read [Verification/V10Verification.json](Verification/V10Verification.json) for exact source hashes and verification outcomes.

## Import order

1. `Goldbach.Research.PairedContinuation.NativePhaseClockFibers`
2. `Goldbach.Research.PairedContinuation.NativeClockGroupedAdmission`
3. `Goldbach.Research.PairedContinuation.NativeSpeciesSelectedObstruction`
4. `Goldbach.Research.PairedContinuation.NativeHardenedAdmissionSchedule`

Place the four source files under their supplied module paths in the pinned existing workspace with the V6–V9 dependencies already available. The terminal schedule module imports the needed branches.

## Evidence

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055`.
- 61 public theorems and 16 public definitions, all audited.
- Warning-as-error compilation and separate `leanchecker` replay of each new module, plus joint imports.
- Permitted foundations only: `propext`, `Classical.choice`, `Quot.sound`.
- No prohibited token/raw-substring or continuous-carrier/import hits in the four new proof files.
- The inherited literal whole-dependency text limitation remains explicitly open.

`Verification/replay_v10.py --help` documents the portable replay command and required existing workspace. The wrapper is syntax checked; the supplied module receipts record the actual compile and kernel-replay commands used. It was not run redundantly after the four recorded replays.

The optional diagnostic runs with standard Python:

```bash
python Diagnostics/native_clock_pair_row.py
```

It computes native-clock arithmetic and a separate physical crosscheck, not a Lean numeral proof. Its one-row result is 132→306, bounded by actual grouped floor327 and exact novelty341. The strict global cardinal margin is still a premise of the receiver.

A separate compiler-object delta is retained for continuation. It is a cache checkpoint, not a substitute for source or proof evidence, and is intentionally outside this proof package.
