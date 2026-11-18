# R009 Lean handoff — two-sided physical processed-owner reserve

**Status:** Exact finite-set mathematics constructed and independently bounded-tested. **New R009 Lean file is staged and NOT COMPILED.** Existing V71 C12 ProofFix1 is host-accepted in isolated staging; C13 ProofFix1 is source-prepared and no host acceptance receipt was found in the checked daily ledger. Do not modify any existing kernel sources or overwrite Google Drive research files.

## Parent and evidence

- Immutable R008 parent SHA-256: `782ccb675dacebc8064e2dc21bf0753bbfafd4fb862f429bac9c61781d4b884d`.
- R009 registry IDs `GBC-R009-0001` through `GBC-R009-0028`, inheriting all prior 237 records. Verify the R009 hash from `R009_Validation.json` before any future change.
- Native Track A review G4: `LPFSliceDefectIdentity`, `LPFTelescope`, `LPFUniformGapReduction`, `LPFUniformGapSplit` (read-only), total 269/541 carried-forward source paths. G3 records actual unshifted physical telescope = native `goldbachSet` cardinality. Do not identify shifted phase functions with unshifted native physical counts.
- Native V71 C12 carrier restoration `CarrierFloor12 = CarrierFloor11 + BoundaryFloor + PrimeRecovery` is host-accepted staged, not installed. C13 20-theorem proposed disjoint semiprime credit package is awaiting host-checked ProofFix1 acceptance.

## R009 exact mathematics and definitions

Take `E=2*M`, `M>=3`, odd lower carrier `3<=x<=M`, mirror `u=E-x` and proper source-safe Prefix `T_b`. Define

`L_p = {x in T_b | Nat.Prime p, p<x, p∣x}`, `p` odd prime with `p*p<=M`;

`U_q = {x in T_b | Nat.Prime q, q<E-x, q∣E-x}`, `q` odd prime with `q*q<=E-3`.

For physical owner stage bounds `cl,cu`, take `LD=⋃_{p<=cl}L_p`, `UD=⋃_{q<=cu}U_q`, and `R=T_b\(LD∪UD)`. Then

`R.card = T_b.card - LD.card - UD.card + (LD∩UD).card` over **Int**, never Nat-truncated subtraction.

`Ltail=Σ_{p>cl}|R∩L_p|` and `Utail=Σ_{q>cu}|R∩U_q|`. Every composite endpoint among residual rows is covered by an unprocessed proper prime factor. Therefore

`B_two=(R.card:Int)-(Ltail:Int)-(Utail:Int) <= (UnitProgression.goldbachSet M).card`.

For `cl<=cl'`, `cu<=cu'`, the bound is nondecreasing. For `b<=b'`, under this complete lower owner horizon and proper-divisor self-rescue, the bound is also nondecreasing. Full stages compute the exact primality-survival cardinality, not necessarily positivity.

## Ordered Lean proof tasks

1. **Compile definitions in isolation.** The staged file `5UP_R009_TwoSided_PhysicalOwner_Adapter_Draft.lean` is Mathlib-first and uses its own namespace `FiveUP.R009Draft`. Retain all host source-routing checks. No custom `axiom`, `sorry` or `admit`.
2. **Prove finite union identities** `LD⊆T_b`, `UD⊆T_b`, `J_processed=LD∩UD⊆CC`, and signed residual inclusion–exclusion.
3. **Prove proper-divisor cover** for a composite odd endpoint ≥3 using native `Nat.minFac` or an existing prime-factor theorem. Match the lower horizon `Nat.sqrt M` and the upper horizon `Nat.sqrt (2*M-3)` separately.
4. **Prove residual cover and union cardinal cap**, then `B_two≤goldbachSet.card` using native `finalOddSurvivors_card_eq_goldbach` or a proven reflection/bijection, not a postulated new equality. Preserve `3≤M`, parity and endpoint self-prime exceptions.
5. **Prove stage monotonicity** by a single new-hit cancellation: the new hit removed from `R` cancels its own retired tail charge, and every other remaining tail hit loses only elements.
6. **Prove Prefix monotonicity**, because every x removed from T_b when increasing b is a *composite lower* coordinate: it is either already in LD or else contributes at least 1 to the unprocessed lower tail. Stronger residue-distribution assumptions are unnecessary for this claim.
7. **Prove unique two-sided owner-pair disjointness** on `LD∩UD`, with strict proper divisors. Match native `FiveUP.PairedFirstOwner` only after checking the actual namespace and parity/cutoff/owner definition.
8. **Bridge C12 and C13 guarded memberships.** Inspect exact host source signatures. Map native radius `r` to `x=M-r`; show odd physical clipping, x and E−x proper composite conditions, same cutoff z and owner bounds, period, cubic and TailClear. For C13 owner primes `p<=cl, q<=cu` and `b<=z`, prove a counted C13 row injects into `J_processed`. Do not claim all `J_processed` are native C13 credits. Do not identify native Raw, Q*, or K with an abstract Prefix. Source-prepared C13 is not host-accepted.
9. **Final closure consumer (conditional):** if independently constructed functions `b(M),cl(M),cu(M)` satisfy `B_two(2*M,b(M),cl(M),cu(M))≥1` for every `M≥M0`, and a separate finite interval is certified, then use native countercase set emptiness theorem. The needed universal strict inequality is **NOT PROVED**.

## Source-typed regressions

- E=18: resonant q=3 hits both x=3 and x=9 on the unrestricted odd carrier; a prime-source singleton rule does not apply to Raw/Prefix.
- E=234: L=91=7·13, upper 143=11·13; processed owner pair (7,11) may certify this double composite, but native C13 `TailClear` handoff specifically excludes the row. Do not equate them.
- E=50000 b=5 cl=cu=11: signed B_two=-612. This disproves universal strict positivity for that parameter policy, not Goldbach.

## Suggested host acceptance gate

Use a new isolated staged directory, **never** overwrite the installed combined kernel. Two Lean threads, ≤570 seconds, ≤7.5 GiB process-group PSS, ≥1 GiB RAM reserve. Require exact module import paths, compiled .olean artifacts, all theorem `#print axioms` reports (only `propext`, `Classical.choice`, `Quot.sound`), at least one importing downstream consumer, original-source and registry SHA checks, complete run ZIP and log. Report separately: source staged; host compiled; consumer compiled; inherited axiom replayed; mainline installed.
