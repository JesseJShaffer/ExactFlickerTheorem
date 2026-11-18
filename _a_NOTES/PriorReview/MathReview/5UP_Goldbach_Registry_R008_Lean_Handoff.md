# R008 Lean handoff — full odd physical carrier, four-cell credit, and typed native bridge

**Status:** Mathematics verified independently on finite targets; the new R008 Lean adapter is **definitions-only and not compiled**. Do not report host acceptance, add axioms, or install to the main kernel.

## Source-of-truth and inheritance

- Parent living theorem registry: R007 SHA-256 `23c12ee22bb24c933f6e9702b93892e372b1fd5191e98d8deafdd9c35a845cc6`.
- Current R008 registry: `5UP_Goldbach_Living_Theorem_Registry_R008.json`, SHA-256 recorded in R008 Delta and Validation.
- Existing native core: `FiveUP.goldbachOffsetSpace`, `FiveUP.goldbachZeroMultiplicitySet`, `FiveUP.goldbachSet`, `FiveUP.finalOddSurvivors`, `FiveUP.physical_telescope_eq_goldbach_card`, `FiveUP.PairedFirstOwner`, `FiveUP.pairedFirstOwnerSet`, with the source-defined domain guards.
- Accepted V71 C12 ProofFix1: 17 staged modules, 214 core and five consumer foundation-checked reports; installed=false.
- V71 C13 ProofFix1: **pending host acceptance**, 20 theorem candidates and a separate consumer; do not import as accepted until host receipt.
- `KernelReview` S02-08G4: read-only 269/541 source paths; Track A 112/145; last `Telescope_and_Reductions` 16/16; no new compilation.

## Critical mathematical identity

For `M≥3`, `E=2*M`, `A_M=Finset.Icc 3 M` filtered odd, and `P(x) := Nat.Prime x`, `Q(x) := Nat.Prime (2*M-x)`, prove the four cells `PP`, `PC`, `CP`, `CC` are disjoint and cover `A_M`. Then prove in `ℤ`:

`((primePrime M).card : ℤ) = (oddCarrier M).card - (sourceComposite M).card - (upperComposite M).card + (compositeComposite M).card`.

Next prove `sourcePrime M ⊆ prefixSafe M b` and, with `X=prefixLowerComposite`, `Y=prefixUpperComposite`, `J*=prefixDoubleComposite`:

`((primePrime M).card : ℤ) = (prefixSafe M b).card - X.card - Y.card + J*.card`.

For `J ⊆ J*`, `Xcap≥X.card`, `Ucap≥Y.card`, prove the signed lower certificate

`((prefixSafe M b).card : ℤ) - Xcap - Ucap + J.card ≤ (primePrime M).card`.

Use `Int` signed subtraction throughout. Do **not** silently substitute Nat truncated subtraction for the signed ledger.

## Native credit crosswalk prerequisites (R009 gates)

1. Inspect source signatures of the **actual** V71 C12 Raw, Q*, K, boundary/prime recovery, and C13 J before writing any crosswalk theorem. Record the exact `M,z`, common-period, cubic-frontier and cutoff arguments.
2. For every counted native coordinate `R`, prove `L=M-R ∈ oddCarrier M`, with parity, upper endpoint, clipped interval and proper-prime-self guards. Preserve the native `Raw = Q* ⊔ K` only where the source gives that identity.
3. For every guarded C13 credit row prove `L∈compositeComposite M`. Under owner primes `p>z` and `b≤z`, prove `L∈prefixSafe M b`; conclude its image lies in `prefixDoubleComposite M b`. This is an injection of **counted** native J rows, not `J=D_z` and not an equality to the entire overlap.
4. Use C13 owner-pair disjointness only after its cubic guard and host acceptance. Preserve square/square, square/mixed, mixed/square and mixed/mixed as a partition *within* C13 credits, distinct from PP/PC/CP/CC.
5. For upper-owner shadow caps on Prefix, count raw proper q-divisibility in the physical interval and bound the distinct union; the **prime-source resonant one-hit theorem cannot be used for the whole Prefix**. Regression: E=18,q=3,b=0 has lower hits 3 and 9.
6. Regression: at E=234,z=6,b=5, lower=91 and upper=143 form arithmetic double-semiprimes, but the C13 handoff documents TailClear exclusion. Do not assume C13 J equals the arithmetic candidate set.
7. Connect the resulting signed lower reserve to V71's existing bilateral capacity envelope, with independent floors/caps, never taking `|GoldbachSet|>0` as an input to positivity.

## Host gate and integrity

Stage separately, without changing current `FiberSpaceCombined` source. Two Lean threads, 570-second budget, process-group PSS≤7.5 GiB, at least 1 GiB host reserve. Verify actual import routing before staged installation; the combined kernel has custom source routing. Require completed compilation, an importing consumer, complete `#print axioms` reports showing only permitted foundations (`propext`, `Classical.choice`, `Quot.sound`), byte-hash receipt, and no `sorry` or custom `axiom`. The definitions-only R008 adapter is not accepted until that run returns verified artifacts.

**Open global mathematical obligation:** obtain independently constructed `Xcap(E,b)`, `Ucap(E,b)`, `Jfloor(E,b,z)` and prove `|T_b| − Xcap − Ucap + Jfloor > 0` for all admissible even targets beyond a proved finite threshold. No such universal inequality is claimed here.
