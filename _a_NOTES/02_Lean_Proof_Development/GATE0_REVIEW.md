# Track A Gate 0 — Verified snapshot and interface alignment

**Date:** 2026-10-11 (America/Phoenix)  
**Working reference:** `FiberSpace-Oct10_CMB_ES_EX_A_BC_v3`  
**Status:** Source/receipt review completed against the retrieved snapshot and uploaded host-stage archives. **The actual host Gate 0 must still be executed** using the supplied read-only script; the local fixture test is not a host acceptance result.

## Snapshot evidence

- `lakefile.toml` reference SHA-256 `a65235d65d38bf5d7fe2bddd0c3b78730081a64fd81b0c03d2ea04ef18ead31e`. Four prior Track A versions (v0.1.1, v0.2.1, v0.3.1, v0.4.2) and native Track F ES modules are Lake libraries. v0.5.1 and v0.6.0 are **not** installed Lake targets in this snapshot.
- Uploaded host v0.5.1 manifest: **staged compilation passed, 14/14 axiom audits**, source `a0598f6eeb96c331eb4135273d57b8e016feec700f735e9b05ec55f4f1508dbe`.
- Uploaded host v0.6.0 manifest: **staged compilation passed, 19/19 axiom audits**; population source `50dc633aaba090096491e6bcbb6aa1feb2894999e307acb0eeaab56d4cd19403`; bridge source `a284857547c1eccca7b599bff7ef1695e89625e182ad8dd14cc153e41b676f84`.
- All uploaded `#print axioms` inventories contain only `Quot.sound`, `propext`, and `choice`; v0.5.1 and v0.6.0 reported no `sorryAx`. This is **verified from the uploaded stage manifests**, not a new Lean compilation.
- Source-byte hashes checked for installed v0.1.1 through v0.4.2, Track F bounded physical counts, ES12C6, PEX8, MURHPC Domain/PairedDomain/Enumeration/RayBridge, Track F physical-cell activation, and umbrella module. Expected values are in `gate0_pins.json`.

## Exact type/coordinate map

| Mathematical object | Existing Lean interface | Exact status / Gate A1 obligation |
|---|---|---|
| Even target `E=2M`, `M≥3` | `MURHPC.Target { M, lower_bound }`; `Target.value := 2*M` | Reuse exactly; `E=4` not part of this domain. |
| Physical row index `i` | `i < MURHPC.rowCount t`; `rowCount := (M-1)/2` | `J ⊆ Finset.range (rowCount t)` via `RestrictedFrameV031.FrameValid`. |
| Radius `R` | `offsetAt t i := (M+1)%2 + 2*i`; `OddRadius t R` | Exact row/radius equivalence in `MURHPCPairedDomain`; diagonal `R=0` possible when `M` odd. |
| Endpoints and product | `lowerEndpoint t R := M-R`; `upperEndpoint t R := M+R`; `MURProductWitnessV051.physicalProduct` | Physical proof supplies `C=M²-R²`, `6M-9≤C≤M²`; prime diagonal is retained. |
| Primorial reference | `PrimorialPopulationV060.primorialPrimes p`, `primorialFrame p` | `p` should be prime as required by generator-fiber theorems. **`p` is not the prefix cutoff `z`.** |
| Wave quotient and residual `(b,r)` | `FlickerPhysicalBridgeV060.waveLower W b r := b*W+r`; `clippedWaveRows t W b` uses `r ∈ Finset.range W` | Valid clipped `L` has `3≤L≤M` and odd parity; `R=M-L`. **`b` is not the physical row index `i`.** |
| Proper paired-prefix cutoff `z` | `ExactPlacedPrefixV021.processedStages t z`; `RestrictedFrameV031.prefixRows t z J` | `processedStages` contains the relevant odd generators `≤z`; no automatic equality to a primorial generator list. |
| Disjoint first-owner obstruction | `RestrictedFrameV031.ownerRows t z q J`, `ownerMass t z J` | Restricted to exactly the same `J` as prefix and prime-pair rows. `q` is owner prime, not Wave block index. |
| Prime-pair rows | `RestrictedFrameV031.ppRows t J` | `ownerMass t z J + card(ppRows t J) = card(prefixRows t z J)`. Strict noncoverage iff prime pair exists. |
| Native ES product species | `NamedArithmeticSpecies`, `speciesCell`, `CellActivation.oddSpeciesMinimum`, `BoundedCounts.refinedCellBound` | Reuse; distinguish Role A (product of prime endpoints) from Role B (composite endpoint of semiprime species). |
| ES12C6 parameters | `es12c6Demand M N`, `factorCappedCapacity M N D S` | Requires `M≥3`, `N≥2`, `N²≤2M`, `D≤N`, `2M<(N+1)³` for cited strict criterion. **No proved bijection to `prefixRows t z J` yet.** |
| PrimeEX exponents | `PEX8_PrimeEXDepthCertified` under `FiveUP.UnitModular.PrimeEX` | Native depth source is available; a fixed-GPF `ω/Ω` species bridge requires an explicit theorem, not a relabel. |

## Four motions that must remain distinct

1. Primorial block motion `b→b+1` at fixed `t, W`: repeating lower-generator residues, physically clipped; higher-owner/primality occupancy can change.
2. Primorial support extension `P_n#→P_(n+1)#`: changes the mask, block width and first-owner generator inventory.
3. Even-target advance `t.M→t.M+1` (`E→E+2`): use v0.4.2 signed row-index transfer; does not equal block motion.
4. Factorial-to-primorial projection `A=ΓW`: a factorial wave step moves `Γ` primorial blocks, preserving full lift coordinate. This is an additional bridge, not native adjacent primorial Flicker.

## Mapping not yet proved (A1/A3–A5 obligations)

- Full primorial residue first-divisor partition → native `RestrictedFrameV031.ownerRows` on a physically clipped `J` with the exact `z` cutoff.
- Raw divisibility phase → **proper** owner classification, including prime-self equality and `q²` frontier activation.
- Fixed-GPF semiprime fiber → actual finite block species and the constant-sum Goldbach witness subset.
- Paired, target-dependent phase counts → clipped first-owner effective obstruction capacity on the *same* physical row set.
- Native `baseSafeSources M N` / ES12C6 `factorCappedCapacity` → Track A row/cutoff restrictions. No window theorem is inherited automatically.

**Gate 0 clearance criterion:** exact source pins, stage receipts, registrations, and source declarations match host. This does **not** mean any open mapping above is proved; instead it identifies where A1 must start. Any changed kernel file must be reviewed and repinned **before** continuing. No automatic override or installation is provided.
