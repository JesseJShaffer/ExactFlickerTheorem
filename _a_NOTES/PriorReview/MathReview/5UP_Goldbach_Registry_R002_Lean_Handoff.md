# R002 Lean developer handoff — Operations and exact geometry adapters

**Status:** mathematical operations reconciled; proposed theorem interfaces **not compiled in R002**. Do not mutate receiving V70, V71 or Track A/B/C/F sources. Keep the existing staged namespace `FiveUP.NativeGridWaveDraft` separate.

## Objective and imports to inspect first

Preserve the authentic kernel interfaces from:
- `TrackA_ExactPlacedPrefix_v0_2_1`, `TrackA_ExactPrefixOwnerLedger_v0_1_1`, `TrackA_FlickerPhysicalBridge_v0_6_0` (KernelReview S02-08C1).
- `TrackA_PrimorialPopulation_v0_6_0`, `TrackA_PrimorialOwnerPopulation_v0_7_0`, `TrackA_PrimorialBlockTransfer_v0_7_0` (C5).
- `TrackA_RestrictedFrame_v0_3_1`, `TrackA_SignedTargetAdvance_v0_4_2` (C7).
- Existing Track F signed physical continuation (source-reported ESR6 acceptance), V71 C9/C10 source and consumer receipts.

Do not assume full paths or namespaces from display filenames. Inspect the native declarations in pinned source before introducing an adapter.

## Required theorem interfaces (mathematical types; actual Lean names only after import resolution)

1. **FMS:** Euclidean uniqueness and up/down/left/right/diagonal guarded transition theorems, including quotient carries (`GBC-OP-0001..0007`).
2. **Anchored decomposition:** `x=j*A+c*P+r`, `0<=c<Gamma`, `0<=r<P`, round-trip with the absolute FMS state (`GBC-OP-0008..0010`).
3. **Prefix:** `gcd(x,P)=1 ↔ gcd(r,P)=1`; prime- and composite-step factorial support update, one forbidden next-prime lift (`GBC-OP-0011..0014`). Never assert that Prefix-safe implies prime.
4. **Next-prime Wave:** unique `j mod p` strike clock, proper LPF first-owner property preserving `x>p` source-prime guard (`GBC-OP-0015..0016`).
5. **Flicker:** exact q-period, complete-cycle conservation, `Gamma=aq+rho` split, inherited/frontier owner partition and signed OMC transfer (`GBC-OP-0017..0023`). Keep raw strike sets distinct from first-owner sets.
6. **MUR:** on the *same typed physical carrier*, reflect `x↦E-x`, map one Wave shift `(x,y)↦(x+A,y-A)` with endpoint guards, and distinct target +2 transport; use native restricted-row/ESR carrier names (`GBC-OP-0024..0027`).
7. **Physical Wave–Shear:** exact `B=kd+h` and residue occupancy `k + 1[gamma<h]`, with `B` the **actual clipped interval**, including `B=R_{q,s}-q` for the B118 generic branch (`GBC-OP-0028..0034`).
8. **No unproved aggregate theorem:** do not import or assume `GBC-OP-0035` as an established uniform error bound. R002 contains explicit adversarial *counterexamples* to the unqualified strengthening.

## Acceptance checklist

- Source-level names and term types resolved in targeted receiving V70/V71 snapshot.
- Two complete importing consumers, one FMS/Wave, one MUR/first-owner/Physical CRT, rather than declaration-only smoke tests.
- Fresh Lean compilation and foundation-only `#print axioms` for every exported theorem; no project-added axioms, `sorry` or hidden positivity assumption.
- Independent finite oracle agrees but **does not replace** Lean or universal proof.
- Log module hashes, Lake source routing, import location, V71 parent identity, host PSS and installation flag; staging does not imply main-chain acceptance.

## Controlling files

- Living registry R002 JSON + delta; parent R001 SHA pinned in both.
- S02-08D1 KernelReview source-review status 226/541, NOT host replay.
- Latest host-accepted isolated V71 C10; C11 is pending unless a new acceptance receipt is produced.
