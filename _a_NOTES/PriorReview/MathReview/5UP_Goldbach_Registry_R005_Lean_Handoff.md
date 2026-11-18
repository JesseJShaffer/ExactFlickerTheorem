# R005 — Native Lean Replay and Signed Carrier Bridge Handoff

**Execution status:** mathematical identities derived and independently bounded-audited. **No Lean compiler installed in this execution environment. No host compilation, importing consumer, or axiom replay was performed in R005.** Previous V71 host receipts are source-linked separately.

## Parent protection

- Immutable R004 JSON SHA-256: `b81ed84bffd9e81fac4a64066eb510816b5763310eb53910afb4a41d0d04151f`.
- R005 appends `GBC-R005-0001` through `GBC-R005-0021` to 120 untouched predecessor theorem entries. No historical status is changed.
- Do not edit installed `FiberSpaceCombined`, V70 or source custody files; this is a standalone staged source and handoff.

## Exact mathematical bridge

Use the actual native `goldbachOffsetSpace M` frame `Finset.Icc 0 (M-2)` for `M≥3`. Define

```lean
O := (goldbachOffsetSpace M).filter (fun R => Odd (M - R))
X := (goldbachOffsetSpace M).filter (fun R => ¬ Odd (M - R))
h R := goldbachObstructionMultiplicity M R
```

The omitted `X` rows have even lower source `a=M-R`. If `a≥4`, the lower endpoint is composite; if `a=2` then upper `2M-2≥4` is composite. Apply the native `FiveUP.goldbachObstructionMultiplicity_eq_zero_iff_primes` (under `R+2≤M`) to derive `0<h R`. With `R(T)=Σ_T(h−1)` and `I(T)=Σ_T h`, prove `|X|+R(X)=I(X)`. This gives `|F|+R(F)−I(F)=|O|+R(O)−I(O)` with **integer subtraction**, and equivalence of the strict capacity inequalities with Nat addition. Do not separately identify `I(F)` with `I(O)`.

## Native declarations to reuse verbatim

1. `FiveUP.goldbachOffsetSpace`, `FiveUP.goldbachObstructionMultiplicity_eq_zero_iff_primes`, `FiveUP.goldbachZeroMultiplicitySet_card_eq_goldbachSet_card`: source-reviewed `GoldbachMultiplicity.lean`, `GoldbachCardinality.lean`, S02-08D2.
2. `FiveUP.goldbach_incidence_balance_explicit`, `FiveUP.totalIncidence`, `FiveUP.totalRedundancy`: source-reviewed `IncidenceIdentity.lean`, S02-08D3.
3. `FiveUP.goldbachSet_card_pos_iff_incidence_lt_capacity`: source-reviewed `GoldbachSurplusCriterion.lean`, S02-08D2.
4. Exact native MUR, Prefix, Wave, first-owner interfaces from `TrackA_ExactPrefixOwnerLedger_v0_1_1`, `TrackA_FlickerPhysicalBridge_v0_6_0`, and `PairedFirstOwnerBridge.lean`, reviewed S02-08C1 and F4.
5. `UnitProgression.goldbachSet`, V71 C9 `v71GoldbachCountercaseSet`, `v71EvenGoldbachCountercaseSet`, and V71 C12 accepted aligned Raw/Q*/J footprint. Use the actual verified module path, not an invented import alias.
6. Track A `FiberSpaceUnconditional.lean` still retains an `h_bridge` anchorwise inequality. The source module title is not a proof of unconditional Goldbach; preserve that premise.

## Compilation order (on the user's actual FiberSpace host)

1. Compile the small generic `FiveUP.R005Draft.positive_rows_cancel` source with Mathlib; issue its two `#print axioms` queries.
2. Verify actual full native declaration signatures and import routing via the pinned V70/isolated C12 kernel snapshot; use a fresh additive consumer module.
3. Prove positive multiplicity for excluded even-source rows from the native prime-iff-zero theorem and the parity argument.
4. Prove `Finset` disjoint partition, I/R sum identities and natural-addition surplus equivalence. Then prove set-level bridge to R004/V71 C9 countercase APIs using explicit target 4 handling.
5. Require compiling downstream consumers, expected axiom reports with only standard foundations, source hashes and a host-issued acceptance receipt. Mark all source-reviewed results static until actually replayed.
6. The all-even strict-margin theorem is **still open**. C12 is isolated host accepted (214 core, 5 consumer), C13 ProofFix1 awaits actual host acceptance (expected 234 core and 6 consumer); neither should be silently substituted for an all-midpoint margin.

Resource guard for the host: two Lean threads, run ≤570 s, process-group PSS ≤7.5 GiB, free-host RAM ≥1 GiB. Use the existing guarded host runner. The helper below supplies a time limit but **does not by itself certify PSS**.

```bash
cd ~/Fork/FiberSpaceCombined
LEAN_NUM_THREADS=2 timeout --signal=TERM --kill-after=5s 570s \
  lake env lean /path/to/5UP_R005_SignedCarrier_Adapter_Draft.lean \
  2>&1 | tee r005-lean-generic-replay.log
```

If the host's custom routing prevents import, stop and inspect the registered path; do not overwrite existing source routes.
