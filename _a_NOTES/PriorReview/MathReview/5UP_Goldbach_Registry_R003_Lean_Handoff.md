# R003 — Native Lean sets and carrier-relationship handoff

**Status: STAGED SPECIFICATIONS / EXISTING SOURCE REUSE. No R003 Lean compilation or installation.**

## Receiving assumptions and naming policy

- Start from the same pinned kernel snapshot as the native APIs. V71 C10 is HOST_ACCEPTED isolated staging, not main-chain installed.
- Reuse `UnitProgression.goldbachSet`, `FiveUP.goldbachZeroMultiplicitySet`, `FiveUP.goldbachObstructionMultiplicity`, Track A `prefixSet`, `prefixReserve`, and the V70 `Raw`, `Q*`, `K`, `J` definitions. Do not create shadow definitions that simply rename them.
- In all specifications, `M≥3` means odd-pair physical carrier `R_M`; `M=2` supports 2+2 separately. The native `goldbachOffsetSpace M` is wider; use parity and complement transport.
- Preserve native literal module/namespace paths by checking imports and compiling; the strings below are conceptual proof obligations, not build-tested Lean declarations.

## Ordered theorem interfaces

### L03-01: finite odd physical radius / lower-source equivalence
Introduce `physicalOddRadii M` and `physicalOddSources M` as `Finset` (or reuse existing equivalents); prove `Finset.image (fun R => M-R) physicalOddRadii = physicalOddSources`, plus `InjOn` and parity/endpoint lemmas. Sources REL-0001, REL-0002.

### L03-02: native zero-multiplicity witness transport
Use existing `FiveUP.image_goldbachZeroMultiplicitySet_eq_goldbachSet`, `FiveUP.goldbachReflection_injOn`, `FiveUP.goldbachZeroMultiplicitySet_card_eq_goldbachSet_card`; prove full-native-witness to odd-MUR-witness equivalence for M>=3. Special E=4 witness is 2+2. REL-0003, REL-0004, REL-0033.

### L03-03: raw offset frame parity filter and complement incidence
Do NOT substitute `goldbachOffsetSpace M` for odd radii: the source native cardinal offset frame is M−1 while physical odd source cardinal is floor((M−1)/2). Establish `raw_frame = odd_frames ∪ complement` and exact incidence sum on both. REL-0033/0034.

### L03-04: proper divisor and source-self exception
Define `ProperHit p n := Nat.Prime p ∧ p ∣ n ∧ p < n`. Prove prime iff no proper hit for n>=2; show `gcd(n,primorial)` mask is stronger than no proper hit when n is a prime support point. REL-0006, REL-0016/0017.

### L03-05: bilateral proper blocker union and first owner
Prove `blocked = lowerHit ∪ upperHit`; choose a deterministic endpoint/LPF owner with tie-left, then disjoint owner fibers and finite mass balance. Connect to native TrackA owner ledger through an explicitly typed adapter, not definitional equality. REL-0008..0015.

### L03-06: physical clipped factorial Wave and MUR embedding
For `A=N!` and `W=primorial(N)` provide `x=jA+cW+r`, `x` odd within [3,M], plus an exact `x↦M−x` physical map and Wave-set partition. Preserve original gcd conditional mask as a separate predicate. REL-0018..0020.

### L03-07: native Raw/Q*/J and collision carriers
Replay V70/V71 Raw=Q* ⊎ K and bilateral G+H+B*=|Q*|+J only at same target and cutoff; for B111 owner triples prove physical key image into B_M, preserve q=s and s|E exceptional guards. Equality of B111 occupied image with entire native budget is NOT available. REL-0024..0030.

### L03-08: Goldbach countercase set API for R004
After the above bridges, use V71 C9 midpoint countercase Set and even-target Set, with E=4 special branch; prove countercase iff blocked covers physical carrier and iff native witness set empty. Keep a universal strict margin as an external theorem premise, not an added axiom. REL-0031..0034.

## Audit and acceptance checklist

- Compile in a staging module importing the accepted native paths; verify all `#print axioms` reports permit only standard foundations.
- Reject any proof that assumes `card nativeOffsetSpace = card oddPhysicalRadii`, identifies a gcd Prefix with proper physical sieve, or treats generic B118 Raw as native Q*/J.
- Require stable theorem ID comments `GBC-REL-....` on each bridging declaration, clear location/namespace proof, and source hash pins.
- No host acceptance was attempted or inferred in R003.
