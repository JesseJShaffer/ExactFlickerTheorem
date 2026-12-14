# MUR Native Grouped Phase Bounds v8

An additive Lean 4.36 proof package for the existing ExactFlickerTheorem workspace.

Read **UPDATE.md** for the mathematical results, numerical evidence, source scope, and unresolved closure obligations. **Verification/V8Verification.json** is the combined machine-readable evidence record.

## Contents

- Five new proof modules under `Goldbach/Research/PairedContinuation/`.
- Strict compile, foundations and separate module-replay logs, plus a joint-import check.
- Frozen predecessor verification receipts and a discrete import-delta record.
- A compact two-row integer diagnostic, kept separate from Lean evidence.
- Portable replay tooling. No native kernel, PDF archive, or compiler distribution is included.

## Required environment

Use Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the pinned Mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055` and the existing native project. The v6 `GroupedCreditAdmission` and `PureDiscreteFrameRatchetAndRatEnergy` modules and all four v7 native grouped square-horizon modules must be available and built.

The preceding deliverables remain separate:

- [v6 supplement](https://chatgpt.com/library?file_id=libfile_798b0e9e5c3081919ee002862076544a&account_id=personal)
- [v7 native grouped square-horizon package](https://chatgpt.com/library?file_id=libfile_715141da5dd48191bc82988bd7a9617b&account_id=personal)

From this package directory, run:

```bash
python Verification/replay_v8.py --project-root /path/to/ExactFlickerTheorem
```

The helper checks the Lean commit and new source hashes, obtains the existing Lake environment, and uses one selected unified object root for compilation, foundation audits and replay. `--object-root` supports an already-populated unified cache. The default is the project's own `.lake/build/lib/lean`. Original run receipts preserve their observed command paths; the portable helper supplies the relocation path.

The separately saved base and delta project-object caches are optional continuity aids. They validate pinned sources and object hashes and contain no compiler distributions or duplicate native source. They are not part of this proof ZIP and do not replace the required project environment.

## Evidence boundary

There is no claimed universal Goldbach strict-margin proof, historical capstone repair, or complete legacy decoder/invariant integration. The five new proof modules satisfy their source, length, compile and foundation gates. The inherited literal whole-dependency text prohibition remains unresolved in the predecessor/native/toolchain evidence. A module's separate replay is against its imported environment, not a fresh replay of all transitive imports.
