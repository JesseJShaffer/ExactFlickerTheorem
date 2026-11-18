# 5UP TrackB TB-O2 — Overlap / Semiprime Bridge v0.3.0

This package advances the accepted TB-O1 overlap-credit module.

## Placement

The theorem source installs to:

```text
TrackF/ExactSpecies/TrackF_ES12_OverlapCreditSpeciesBridge.lean
```

This is intentional. Track C already depends on the Track B zero-fiber stack,
so importing Track C back into Track B core would reverse the organized
dependency direction and risk a cycle.

The new bridge is therefore a **downstream integration theorem** used to feed
the TrackB closure certificate.

## Main object

```text
freshTailDistinctSemiprimeCredit M N
```

is the set of fresh-tail sources whose canonical reflected complement

```text
y = q * r, q <= r
```

has:

```text
q < r
r <= sqrt(2*M)
```

Thus it excludes prime squares and retains only distinct semiprimes whose
second prime factor remains inside the active divisor horizon.

## Main theorem

Under the cube cutoff:

```text
freshTailDistinctSemiprimeCredit M N
  ⊆ freshTailOverlapSources M N
```

Hence:

```text
card(freshTailDistinctSemiprimeCredit M N)
  <= filteredTailT2 M N
```

This turns the ES12C weighted-semiprime structure into a rigorous lower bound
on the exact TrackB overlap credit.

## Run

```bash
cd ~/Downloads
unzip -o 5UP_TrackB_OverlapSpeciesBridge_v0_3_0.zip
cd 5UP_TrackB_OverlapSpeciesBridge_v0_3_0

python3 install_trackb_overlap_species_bridge.py   ~/Fork/FiberSpaceCombined   --install --build
```

Return the generated `build-results/<stamp>/summary.json` and `01-build.log`.

The installer:

- respects the organized folder layout;
- refuses to overwrite a different existing source;
- registers a dedicated Lean library;
- does not add the module to `defaultTargets`;
- does not modify `FiberSpaceCombined.lean` or `FiberSpaceTrackF.lean`;
- rolls back a new source and lakefile registration if the build fails.
