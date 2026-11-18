---
title: "5UP TwinPrimesv2 — R8 Formal Research-to-Lean Handoff"
date: "2026-10-13"
branch: "Twin Prime Proof Strategy v2, Part A"
workspace: "~/Development/TwinPrimesv2/"
status: "HANDOFF_COMPLETE; GLOBAL_UNIQUE_LOSS_INEQUALITY_OPEN; LEAN_HOST_COMPILATION_PENDING"
---

# R8 — Finite identities, exact definitions and isolated all-H obligation

## 1. Decision and formal goal

R8 accepts **a precise unresolved inequality with a checked dependency map** as the handoff endpoint allowed by the October 12 R8 research roadmap. R0–R7 finite empirical and oracle audits have passed their declared finite checks; they **do not prove** the all-H theorem. The primary Lean path remains L8 (finite prime-cofactor occupancy) → L9 (independent all-H owner-loss bound/positive margin) → L10 (unconditional Twin Prime theorem).

The desired unconditional statement is:

```lean
theorem twin_primes_infinite :
    ∀ H : ℕ, ∃ p : ℕ, H < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)
```

**Not proved in this package.** The provided `R8_FormalBridge.lean` is an *additive staged source*, not part of the existing native kernel. Its conditional theorem uses explicitly named hypotheses on the independently bounded unique-loss function; these have not been discharged.

**Host-verification caveat:** no Lean/lake binary is available in this handoff runtime. The Lean source has not been claimed compiled here. The host must perform `lake env lean` and `#print axioms`, and preserve actual logs. Python tests validate package and receipt integrity, not Lean type correctness.

## 2. Locked coordinate conventions and admissible carrier

Fix prime support `P≥3`, with `W = ∏_{p prime, p≤P} p`, `Γ` P-smooth and `B=ΓW`. For integer segment index `j≥0` and full slot `0≤u<B`, define lower endpoint `x=jB+u`, upper endpoint `y=x+2`, center `m=x+1`. Define support-safe candidate `x` by

\[\gcd(x,W)=\gcd(x+2,W)=1.\]

For a closed physical lower-endpoint interval `I=[a,b]`, let

\[A_W(I)=\{x\in\mathbb N:a\le x\le b,\ \gcd(x,W)=\gcd(x+2,W)=1\}.\]

\[T_W(I)=\{x\in A_W(I):\operatorname{Prime}(x)\wedge\operatorname{Prime}(x+2)\}.\]

\[F_W(I)=A_W(I)\setminus T_W(I).\]

The exact finite partition, independent of any counting approximation, is

\[A_W(I)=T_W(I)\mathbin{\dot\cup}F_W(I),\qquad |A_W(I)|=|T_W(I)|+|F_W(I)|.\]

This is a classification by actual primality. To transfer it to independently generated **owner** counts, the native Lean path must additionally prove the prime/composite `ProperPrimeObstructed` equivalence (for valid endpoints `x≥2`) and disjoint first-owner fibers through the physical square-root horizon. Prime equality `q=x` is not an obstruction.

For twin pairs with `x>3`, center `m≡0 mod 6`, and admissible mod-12 center classes are 0 and 6. Mod-4 orientation is recorded separately; the `Γ=1` versus `Γ=2` phase-swap rule is not collapsed.

## 3. Precise sufficient global theorem

A **window selector** consists of integer functions `a(H),b(H)` with `H<a(H)≤b(H)` for every `H∈ℕ`; the interval contains lower endpoints, not centers or even Goldbach targets. A **separate independent loss envelope** `U(H)` must satisfy

\[\forall H,\quad |F_W([a(H),b(H)])|\le U(H)<|A_W([a(H),b(H)])|.\tag{R8-GLOBAL-MARGIN}\]

The left inequality must be proved using structural owner/capacity information that is independently available **before** observing primality of surviving pairs. The right inequality must follow for every H under the specified `P`, `Γ`, physical-bound and square-root-frontier hypotheses. From the finite partition, the result is

\[|T_W(I(H))|=|A_W(I(H))|-|F_W(I(H))|>0.\]

Choose `p∈T_W(I(H))`; since `p≥a(H)>H`, obtain `H<p`, `Prime p`, and `Prime(p+2)`.

`R8_FormalBridge.lean` stages this conditional extraction as `allH_twin_of_independent_unique_loss_bound`; `hUpper` and `hStrict` are *proof hypotheses*, not installed theorems or hidden axioms. The script's bridge is valid if those hypotheses are supplied, but this package supplies **no instance** of them.

**Additional native interface obligations:** connect `Failed` (defined using actual twin predicates) with first-owner cover sets using a theorem under `x≥5`, `6∣W`, `P`-smoothness and the square-root horizon; define a bound from structural data and verify it does not read the final twin labels. The independent provenance condition cannot be deduced from the mere existence of a numerical function `U`.

## 4. Exact signed recurrence as a reusable Lean target

At a fixed first-owner `q` with prime cofactor `p≥q`, earlier prime `P<ℓ<q`, side orientation and physical clipping, let `C_-` count admitted prime cofactors before this mask, `M_ℓ` the count in the unique forbidden nonzero residue, `C_+ = C_-−M_ℓ`, and

\[J_\ell=C_--(\ell-1)M_\ell=(\ell-1)C_+-(\ell-2)C_-.\]

With `A_new=(ℓ−2)A_old`, `B_new=(ℓ−1)B_old` and `E_old=B_old C_-−A_old C_0`, one obtains the exact identity

\[E_{new}=(\ell-2)E_{old}+B_{old}J_\ell.\]

The staged Lean bridge includes signed identities over `ℤ`; finite prime-cofactor set-to-count transfer remains a separate L5/L6 native-interface obligation. Neither identity forces `J_ℓ≥0`. In fact, the finite counterexamples below reject such an unconditional uniform-occupancy assumption.

## 5. Evidence ledger — source archives and finite receipts

Source ZIPs, individual summary JSON names, SHA-256 digests and exact status strings are in `validation/SOURCE_RECEIPTS.json`; the ZIPs themselves are **not duplicated** in the R8 add-on. The R8 verifier supports checking these source files by explicit optional `--source` arguments. No synthetic re-runs are substituted for the user's archived receipts.

| Stage | Reproduced finite finding | Global status |
|---|---|---|
| R0/R1/R2 | Original NextPrime V3 N5–N10 hashes and 26/26 tests; new TwinPrimesv2 9/9 tests; physical/owner/class audit; cube-cutoff cofactor identities | Finite coverage only |
| R3 | 8/8 tests; 1,117 shared q=1279,1283 events, 2,442 stage rows, complete earlier-prime stages; 29-event replay partial | Universal prime-cofactor occupancy **OPEN** |
| R4 | 12/12 tests; small 108=75+33 and billion 108=105+3; unique owner loss not raw repeated strikes; R3 transfer complete for shared rails | Global first-owner loss **OPEN** |
| R5 | 20/20 tests; complete 7/11/77, 7/11/13/77/91/143/1001 finite raw-mask return audits; 34,362 matched 3-prime comparisons | Global survivor-return contraction **OPEN** |
| R6 | 20/20 tests; [540,779] 24 candidates, 5 actual twins, CRT-only lower ≥2; [510,749] 24, 6, CRT ≥2; billion windows CRT bound 0 despite 3 actual twins | All-H positive margin **OPEN** |
| R7 | 24/24 tests; 140 window configurations, 1,593 candidate occurrences, 225 twin occurrences, 57 nonempty zero-twin configurations | Counterexample audit complete; global proof **OPEN** |

R3 shared rail partition: `1117 = 790` opposite endpoints struck by earlier owners `+ 196` opposite primes `+ 131` later-owner composites. Since the original `q·p` endpoints are composite, these **are not 196 twin pairs**.

R4 billion joint run: 108 candidate pairs, 105 unique failed candidates, 3 actual twins, with 333 raw strike incidences. Exact physical count and a priori obstruction ceiling are different objects.

## 6. Known invalid upgrades and adversarial witnesses

1. **Uniform prime-cofactor residue ceiling fails.** In shared owner rail `q=1279`, left side, `ℓ=41`, `C_-=154`, `M_ℓ=5 > ceil(154/40)=4`, hence `J_ℓ=-46`. The shared study recorded 39 unsplit-stage ceiling violations. This candidate cannot be promoted into L8.
2. **Full-period CRT positivity does not imply finite-interval twin positivity.** Full raw-mask period has product `∏(q−2)` capacity, whereas R7 found 57 test configurations with structurally admissible candidates but no realized twin pair.
3. **Raw return does not imply prime-pair return.** Three-prime period 1001 in R5 retained 26 shared raw-unstruck slots but twin survivors changed 20→4; overall there were 7,359 changed twin indicators in the 34,362 three-prime matches.
4. **CRT union upper bound is not sufficiently sharp in tested high ranges.** The billion joint R6 interval `[999999960,1000001039]` had structural 108, observed twins 3, but CRT-only lower 0. A second `[1000000001,1000001000]` interval had 101, observed 3, CRT lower 0.
5. **A fixed short-window guarantee is false.** R7 distinguishes zero-twin windows from the all-H existential interval-selector statement. Even many larger windows do not prove the quantified selector theorem.
6. **The 29-event R3 replay is incomplete for earlier primes.** It remains `PASS_PARTIAL_EARLIER_STAGES`, not a full obstruction certificate.

## 7. Dependency chain and native Lean reception

The earlier accepted C1/C2/C3b/C4 and `TwinFlickerT5KernelAudit.lean` are historical source references, not imports automatically validated by this add-on. Confirm actual current file paths/definition signatures with the chosen pinned kernel before importing them. R8 source imports only `Mathlib` to minimize drift.

| Formal path | Native theorem needed | Current R8 status |
|---|---|---|
| L1–L3 | Matched physical carrier, external two-phase masks, CRT and clipped prefix count | Exact identities; import-map verification needed |
| L4 | Proper owner↔composite iff, proper prime-self guard, canonical disjoint owners | Exact finite audits; native bridge still to check |
| L5 | Cube-cutoff semiprime prime-cofactor rail bijection with endpoint clipping | Finite confirmation; quantified Lean map proof required |
| L6 | Proper one-residue prime-cofactor occupancy and T5 set/count equations | Signed algebra staged; native set/count mapping needed |
| L7 | Next-prime/shear return with higher-owner and square-frontier corrections | Finite raw returns and exact transfer; global sign estimate absent |
| **L8** | **All-stage deterministic a priori occupancy bound on prime cofactors** | **OPEN** |
| **L9** | **Global strict independent unique-loss envelope U(H)<Q(H)** | **OPEN** |
| **L10** | Unconditional all-H Twin Prime theorem, full axiom/source/build audit | **NOT CLAIMED** |

No new source files are inserted into the active kernel by this ZIP. `lean/R8_FormalBridge.lean` can be checked independently from the host using `lake env lean`, with actual compiler output and `#print axioms` reports retained.

## 8. R8 acceptance and stopping point

- **R8 mathematical contract handoff: COMPLETE**: exact definitions, conditional theorem, minimal hypotheses, signed recurrence, explicit counterexamples, finite regression archive refs and dependency graph recorded.
- **R8 source packaging/unit integrity:** validated using local Python checks and clean ZIP extraction.
- **R8 Lean host acceptance: PENDING**; no Lean compiler is present in the artifact-creation runtime. Compiling the conditional bridge is a separate acceptance step and will not close L8/L9 by itself.
- **Unconditional all-H theorem: OPEN.** The precise missing step is a globally proved, non-circular, unique-first-owner loss envelope for an explicit physical selector beyond every H.

**Next mathematical gate** (not implemented here): establish and prove an L8 population bound strong enough to derive the L9 strict owner-loss inequality. Additional experiments, bounds, source changes or kernel installation require separate user approval.
