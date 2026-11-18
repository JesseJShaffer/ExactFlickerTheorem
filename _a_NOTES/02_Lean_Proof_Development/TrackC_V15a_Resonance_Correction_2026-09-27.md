# Track C V15a: resonance proof repair

The submitted V15 run reports `resonance_compile_status=1`. At line 38,
Lean could not use `change` to unfold membership in
`gpfCosetSources`. Because that theorem did not compile, its
dependents printed `sorryAx`; this is not a successful kernel result.
The nonresonant source exclusion did print only the standard axioms.

V15a changes that proof step to explicitly simplify the definition:

```lean
simp only [gpfCosetSources, Finset.mem_filter]
```

All mathematical statements and later proof steps are unchanged. The
runner stages the revised source as `TrackC_ResonantPrimeSourceBudget.lean`
under a new `trackc-resonance-v15a-*` run directory; it imports the
successful V14 build directly, so it does not depend on the failed
V15 output. Its shell syntax has been checked here; Lean compilation
still requires the local checkout.

The uploaded `FiberSpace-Sept27_TrackC_v3` folder was located. Its
`MURZeroFiberBaseSafeCapacity.lean` has SHA-256
`8802f3d648a952198985c1be6114b9b0ea6a817871adc8fe292e2facb0f36c3c`,
matching the root-module SHA before and after the submitted V15 run.
This comparison covers the root module, not every file in the folder.

Extract the bundle beside the other Track C scripts, then run:

```bash
bash run_trackc_resonance_v15a_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

Check `resonance_compile_status=0` and the `#print axioms` lines in the
new build output. The mathematical obstacle after this repair remains
the nonresonant physical cosets, particularly targets with no
resonant tail stages.
