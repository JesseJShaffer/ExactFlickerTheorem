# MUR native grouped square horizon receiver

25 November 2026

The grouped-credit telescope now connects to the actual full-rank native owner carrier, an internally constructed square-horizon stage for every midpoint at least 26, and native FTDM prime-source records with both endpoint pulses equal to one. The receiver still requires the displayed strict cardinal margin. This release closes the carrier and receiver integration steps; it does not prove that margin for every remaining target.

## Verified additions

| Module | Lines | Public theorems | Purpose |
|---|---:|---:|---|
| `NativeGroupedCarrierBridge.lean` | 137 | 9 | Exact image, cardinality and bijection between reciprocal cofactors and the native `disjointOwnedCompositePven` layer, including an arbitrary mod-12 cofactor filter. |
| `ConcreteGroupedCofactorLedger.lean` | 388 | 28 | Concrete joint rows, inherited caps, proper credits, exact lost-donor coproduct, finite grouped telescope, and earlier-owner clearance supplied by donor membership. |
| `CanonicalSquareHorizonCapacity.lean` | 313 | 13 | Canonical native stage, justified final-source semiprime reduction, exact prime-cofactor capacity, failure injection and resonant zero branch. |
| `GroupedSquareHorizonReceiver.lean` | 155 | 8 | Actual consecutive-prime admission, terminal and finite-path receivers, a pure PA–PA witness, and native grid-localized FTDM sources and pulses. |

There are **58 public theorems and 18 public definitions**. All 76 public declarations were audited. Each main module compiled with Lean 4.36.0 and `-DwarningAsError=true`; each passed a separate `leanchecker` replay against its imported environment. The complete commands, source hashes, exit codes and logs are in `Verification/V7Verification.json` and the adjacent per-module receipts. This checker run is not a fresh replay of all imported declarations or an external independent kernel.

## Physical carrier and retained bounds

Put `E = 2M`. The upper supply is the actual finite set of primes in `(M, 2M−3]`, with exact cardinality `π(2M−3)−π(M)`. For each prime lower owner `p`, the owned cofactor row consists of every natural cofactor `k` satisfying:

```math
p\le k,\qquad 3\le pk\le M-1,\qquad \operatorname{LPF}(pk)=p.
```

Equivalently, its reciprocal interval runs from `max(p, ceil(3/p))` through `floor((M−1)/p)`. The cofactor is not required to be prime. Multiplication by `p` gives an exact bijection to the kernel's first-owned composite Pven layer clipped to the same physical interval.

For owners at least five, the joint row also retains the native unit cofactor residues compatible with a unit upper donor at the actual target residue modulo 12. The filter uses `{1,5,7,11}` and the equation `(s + (p mod 12) r) mod 12 = E mod 12`. The lower-owner gate excludes factors two and three from the whole cofactor, regardless of its rank. For low owners, the whole owned row remains available.

The inherited cap is retained exactly. For owners below five it is the actual prime-aligned cofactor cardinality. For owners at least five it is the minimum of the full owned count and the exact clipped collision-slot count. The latter is the same finite slot count counted by the earlier shifted-clock formula; no complete-period density is substituted for the clipped window. Source three therefore keeps its exact aligned count. Source two is excluded from the loss-owner sum because it divides the even target.

For a prime credit source `r`, a proper credit has both `r*r ≤ E−p*k` and `r ∣ E−p*k`. Such a reflection is composite, so removing the union of these credits cannot remove an actual upper prime donor. Overlapping sources are merged before subtraction.

### The high-owner headroom correction vanishes

Let `J_p` be the concrete joint row, `U_p(Q)` its uncredited remainder and `b_p` its inherited cap. The new source proves, for every `p ≥ 5`:

```math
|U_p(Q)|\le |J_p|\le b_p,
\qquad
[|U_p(Q)|-b_p]_+=0,
\qquad
\min(b_p,|U_p(Q)|)=|U_p(Q)|.
```

Consequently the generic headroom-adjusted admission gain specializes to the grouped floor itself on these rows. This does not assert `b_p = |J_p|`; it proves the needed inequality. For a low prime owner, the retained exact cap stays equal to the actual aligned count under every certified prime-source bank. This is an exact finite cardinality statement, not a new uniform estimate for that low-source count.

The main declarations are `concrete_high_gain_eq_floor`, `concrete_low_cap_eq_aligned`, and `concrete_grouped_path_telescope`.

## Exact donor accounting and the last source

The earlier owners are all prime `p ≤ sqrt(M−1)` with `p < q` and `p ∤ 2M`. The physical loss row contains upper primes whose lower reflection is composite with LPF equal to `p`. Different owners are disjoint, and `g = 2M−p*k` identifies each such donor with exactly one aligned cofactor. Thus the earlier-loss sum is an exact coproduct, not a union bound.

Remove these earlier losses from the upper prime bank to obtain `D_M(q)`. Membership in this actual donor set proves the complete proper-divisor clearance condition: every prime divisor `p < q` of its lower reflection must equal that reflection. The prime-self exception is preserved. No new clearance assumption is inserted into the final grouped receiver.

For every `M ≥ 26`, `canonicalSquareHorizonPrime M` selects the largest prime `q` whose square fits `M−1`. The module constructs an actual `PnPlusOneEvolutionStep` using the preceding primorial and the consecutive next prime `r`, proving:

```math
5\le q,\qquad q^2\le M-1<r^2.
```

Only inside the composite-failure branch do proper clearance and the native next-prime clamp reduce the lower reflection to `q*k` with `k` prime and `q ≤ k ≤ floor((M−1)/q)`. All earlier rows retain arbitrary cofactor rank. The exact final-source capacity is:

```math
K_q(M)=\pi\!\left(\left\lfloor\frac{M-1}{q}\right\rfloor\right)-\pi(q-1),
\qquad
\widehat K_q(M)=
\begin{cases}
0,&q\mid 2M,\\
K_q(M),&q\nmid 2M.
\end{cases}
```

The map `g ↦ (2M−g)/q` injects actual failed donors into the native `finalPrimeCofactors` catalog. When `q` divides the target, such a failure would force the upper prime donor to equal the lower owner, which contradicts the physical bounds. The zero branch is therefore proved.

## The exact remaining inequality

Write `B_M(Q)` for the sum of concrete grouped row caps over the earlier owners, and `T_M(Q,path)` for the finite path's grouped gains. The telescope and physical supply ledger prove:

```math
B_M(Q_{\mathrm{final}})+T_M(Q_{\mathrm{init}},\mathrm{path})
\le B_M(Q_{\mathrm{init}}),
\qquad
|D_M(q)|+B_M(Q)\ge \pi(2M-3)-\pi(M).
```

The receiver is now fully proved from the following explicit strict arithmetic premise:

```math
B_M(Q_{\mathrm{init}})+\widehat K_q(M)
<\pi(2M-3)-\pi(M)+T_M(Q_{\mathrm{init}},\mathrm{path}).
```

Its conclusion is a physical prime pair `a+g=2M`, with `3 ≤ a < M < g`. The equivalent terminal form is `B_M(Q_final)+Khat_q(M) < π(2M−3)−π(M)`.

The general finite path only requires its admitted sources to be prime; it need not be a consecutive-prime schedule. `concrete_native_grouped_cap_step` separately specializes the physical grouped floor to the actual native `s.p_next → s.p_after` transition and the native `derivedGeneratorFinset` banks.

## Native FTDM endpoint connection

`concrete_grouped_path_native_ftdm_pair` concludes that, for every positive coordinate anchor `A`, there are native `FTDMPrimeSource A` records `L` and `R`. Their physical values sum to `2M`, satisfy the lower/upper inequalities above, and both satisfy:

```math
\operatorname{tdmEndpointPulse}(\lfloor\sqrt{2M}\rfloor,L.p)=1,
\qquad
\operatorname{tdmEndpointPulse}(\lfloor\sqrt{2M}\rfloor,R.p)=1.
```

The records use the kernel's actual `toGridCoord` and inverse law, preserving physical quotient/remainder addresses. Their primality proofs inhabit the native `UnifiedPrimeCarrier`. The pulse result uses the kernel's square-complete endpoint theorem. This establishes the native endpoint interface from the grouped margin. It does not claim a new equality to the legacy `frameWinners` or `species14` decoder, or a new proof of the entire OMC/chiral ledger. Those broader interfaces are not imported into this addition.

## Current source and hygiene status

All **90 required native modules** were retrieved from the supplied current Drive kernel and matched byte for byte against the sources used in this build: zero differences and zero unverified native dependencies. Their exact URLs, sizes, hashes and comparison results are recorded in `Verification/CurrentKernelCompatibility.json`. The selected 90 native modules and two required frozen v6 modules compiled successfully. The v6 source files retain their previously verified hashes.

The new source files contain none of the prohibited tokens, including in comments, and have `set_option autoImplicit false`. Each is below 800 lines. The standard-foundation audit contains only `propext`, `Classical.choice` and `Quot.sound`. The import-closure check is recorded in `Verification/DiscreteImportClosure.json`.

**The literal whole-dependency token contract is still not satisfied.** The selected native source closure has nine prohibited-word occurrences, all in comments and none executable. The pinned standard Lean/Mathlib source also prevents a literal ban covering every transitive source; that existing v6 limitation has not been relabeled as a pass. Native source bytes were preserved. The optional legacy frame chain contains actual older tactic use and was kept out of the new dependency path. Proof validity, new-source hygiene and literal whole-dependency hygiene remain separate checks.

The namespace is `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`. The package contains only the four additions, concise documentation, exact receipts/logs and a small verification script. It contains no duplicate native kernel, runtime, old v6 source bundle or PDFs.

## Open obligations and next proof sequence

1. **Produce the strict margin.** Derive a lower bound for the actual phase-pinned grouped gains sufficient for the displayed inequality, with original-phase tails, reciprocal clipping and source-three contribution intact. Exact placement and primality fidelity alone do not prove that inequality.
2. **Choose and prove a growing admission schedule.** Use native consecutive-prime promotion to define the schedule, then prove quantitative growth for the physical rows. Fixed reflected banks through 31 and the ungrouped raw-veto subtraction are not the continuation path.
3. **Connect renewal across frames.** Supply the full release/block/entry/exit balance and any costs of increasing the owner horizon. The growing-width obstruction remains a necessary constraint; unbounded width alone is not a survival theorem.
4. **Complete the full invariant and capstone connection.** Preserve the six-cardinality OMC identities, both chiral endpoint signs, anchor families and ratchet data when linking the endpoint witness into the final decoder. No cancellation of the chiral endpoint product is used here.

The latest exact upper-semiprime-band source is useful after its cubic roughness guard and still retains its ambient-overcount term. The current rational-energy and normalized-Abel results retain their strict-margin inputs; the rational Euler-product surplus is not a bound for the actual PA–PA cardinality. These findings are recorded in `Verification/CurrentSupplierCrosswalk.json`.

The historical reported log for `ESZeros_FinalClosure_TopDown_v0_1_0_4_filled.lean` identifies `full_MUR_success` as depending on `sorryAx`, while `tdmSuccessBool_eq_true_iff_nonempty` used only standard foundations. That exact capstone body and dependency chain have not been repaired by this work. All 58 new theorems pass their own dependency audit, but this does not retroactively certify that historical declaration.

## Replay in the current project

Keep the current native project and the frozen v6 `GroupedCreditAdmission.lean` and `PureDiscreteFrameRatchetAndRatEnergy.lean` in the same Lean 4.36.0 project, pinned to Mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055`. Add the four new files at their supplied relative paths. Compile in the order native carrier bridge, canonical capacity, concrete ledger, grouped receiver. The object search root must resolve all these `Goldbach` modules together.

`Verification/verify_continuation.py` accepts `--lean`, `--leanchecker` and `--object-root` and uses the caller's existing `LEAN_PATH`. It recompiles the four additions with strict warnings, audits every public declaration and runs separate module replays. It does not fetch, copy or modify the native kernel.
