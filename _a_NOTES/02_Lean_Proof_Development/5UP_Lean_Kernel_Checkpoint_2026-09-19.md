# 5UP Lean Kernel Checkpoint

**Checkpoint date:** 2026-09-19  
**Project:** 5UP / MUR Goldbach formalization  
**Pinned toolchain in the submitted snapshot:** `leanprover/lean4:v4.35.0-rc2`  
**Mathlib revision:** `a218e50f981942cba4fd060faff7cae680805062`  
**Overall status:** **substantial formal infrastructure is present, but the submitted all-target build is not yet green and the final uniform survival inequality remains open.**

## 1. Evidence reviewed

This checkpoint is based on the two supplied artifacts:

| Artifact | Purpose | Size | SHA-256 |
|---|---|---:|---|
| `Pasted text(20260919-012047).txt` | Full submitted `lake build` console output | 33,398 bytes / 476 lines | `b3fd629f116f767120ec4ade6086ab8d99006a860659350c24ceefd393efca6d` |
| `combined.txt` | Consolidated project-source snapshot, including Lean files, Lake configuration, manifest, and toolchain | 910,055 bytes / 23,816 lines | `445ccf3d7eedc8dde94f9b2ff97840b31440197c1efd5f1ed6a670e52468d1e7` |

Although the command was described as `tail -q *.txt > combined.txt`, the supplied `combined.txt` contains complete-looking, filename-delimited source sections rather than merely ten-line tails. It contains 106 sections: 102 `.lean` files plus `FinalBoss-ForReal-Questionmark.txt`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`.

## 2. Executive status

### Build state

The submitted `lake build` **failed** at one target:

```text
Step1CoordinateAudit.lean:1:0: failed to read file
.lake/build/lib/lean/Decide.olean, incompatible header
```

The run used Lean `v4.35.0-rc2`. The failure is consistent with a stale `.olean` produced by another Lean version, or with a fragile import of a generated/stale module. It is not evidence that a mathematical proof in `Step1CoordinateAudit.lean` is false. It does, however, prevent this snapshot from being called an all-target successful build.

The same run explicitly reported 30 project modules as built, including:

- `LPFMidpointParitySpace`
- `LPFPrimeAnchorTranslation`
- `LPFStageTwoParityReduction`
- `LocalSurplus` and `IncidenceIdentity`
- the residue, overlap, and triple-CRT modules rebuilt in that run
- the sliding coverage chain from `LPFSlidingCoverageExact` through `LPFSlidingCoverageEarlierPrimeCanonical`

The Lake job graph reached `9136` jobs, but the terminal result was `error: build failed` because of `Step1CoordinateAudit`.

### Source/target registration state

| Item | Count | Note |
|---|---:|---|
| Lean source sections in `combined.txt` | 102 | Complete source snapshot count |
| Registered `[[lean_lib]]` targets | 101 | Every source except `LPFOddStageSurvivors.lean` |
| `defaultTargets` | 99 | `CorrectionProductPrefix` and `LPFSlidingCoverageCreditLedger` are registered but not roots |
| Present but unregistered | 1 | `LPFOddStageSurvivors.lean` |

Therefore, the odd-stage survivor file is **source-present but not aggregate-build-verified** in this checkpoint.

### Placeholder and axiom status

A text scan of the supplied source found no proof use of:

- `sorry`
- `admit`
- project-declared `axiom`
- `native_decide`
- `by decide` / `exact decide`

The build emitted 45 `#print axioms` results for selected theorems. None contained `sorryAx`; the reported dependencies were the ordinary Mathlib/Lean dependencies `propext`, `choice`, and `Quot.sound` (with some theorems needing only a subset).

This is strong evidence that the audited compiled theorems are placeholder-free. It is not yet a complete all-target axiom certificate because the aggregate build failed and not every theorem is printed by an axiom audit.

The build also emitted 58 nonfatal warning lines. They concern deprecated `if_pos`/`if_neg` names, unused or unreachable tactics, unused variables, sequencing style, and a `letI` style suggestion. No warning shown is a mathematical soundness failure.

## 3. What the Lean development proves now

The formal development has successfully separated exact finite identities from the unresolved global estimate. The current architecture is:

```mermaid
flowchart TD
    A["Coordinate and prime bridge"] --> B["Paired obstruction geometry"]
    B --> C["Incidence and cardinality identities"]
    C --> D["Least-prime obstruction partition"]
    D --> E["Overlap, multiplicity, and signed ledgers"]
    E --> F["Sliding first-loss and reserve identities"]
    F --> G["Conditional Goldbach extraction"]
    G --> H["Open: uniform strict survival bound"]
```

### 3.1 Coordinate and prime bridge

`UnitProgression.lean` defines the inverse-procession coordinates

```text
Z_inv n = Nat.minFac n
Y_inv n = n / Nat.minFac n
```

and proves, on the domain `2 ≤ n`, that the cofactor-one plane is exactly primality:

```text
isUnit_inv n ↔ Nat.Prime n
```

It also supplies the canonical finite candidate space, Goldbach pair set, prime-generator set, and density vocabulary reused downstream.

### 3.2 Paired obstruction geometry

`PairedObstruction.lean` and its supporting modules formalize the midpoint-offset model. An offset is successful exactly when neither reflected endpoint has an active small-prime obstruction. This makes the finite obstruction multiplicity a certificate for primality of both endpoints.

The physical target represented by midpoint `M` is the even number `2M`. The valid offset domain has exact cardinality `M - 1` for `M ≥ 2`.

### 3.3 Exact incidence and Goldbach cardinality

`IncidenceIdentity.lean`, `GoldbachMultiplicity.lean`, `GoldbachCardinality.lean`, and `GoldbachSurplusCriterion.lean` establish exact finite identities connecting:

- candidate capacity;
- total obstruction incidence;
- all-order redundancy;
- zero-obstruction offsets; and
- the physical `goldbachSet`.

The current terminal incidence criterion is exact:

```text
0 < (goldbachSet M).card
  ↔ goldbachTotalIncidence M
      < (M - 1) + goldbachTotalRedundancy M
```

From that strict inequality, Lean extracts primes `p` and `q` satisfying

```text
p + q = 2 * M.
```

This extraction theorem is unconditional **given the displayed inequality**. The missing work is proving that inequality uniformly, not converting a surviving offset into a Goldbach pair.

### 3.4 Least-prime-factor ownership

`LPFPairedPartition.lean` defines `lpfSlice M p`, assigning every obstructed offset to its least active obstructing prime. Lean proves:

- distinct LPF slices are pairwise disjoint;
- their union is exactly the bad-offset set; and
- the bad-set cardinality is the sum of LPF-slice cardinalities.

The resulting exact reduction is:

```text
∑ p ∈ primeGenerators M, (lpfSlice M p).card < M - 1
  → 0 < (goldbachSet M).card.
```

This is a genuine pigeonhole reduction. It does not yet prove the strict sum bound.

### 3.5 Defect, overlap, and multiplicity ledgers

The LPF residue, overlap, and triple modules replace heuristic independence with exact finite accounting. The compiled/source graph includes:

- exact paired residue counts and interval errors;
- prior-overlap cells indexed by earlier generators;
- pair/triple cancellation identities;
- endpoint correction bounds;
- CRT residue-union counts;
- owner-first reindexing; and
- signed defect/budget identities.

`LPFSignedOverlapBudget.lean` packages the exact budget as adverse mass minus favorable complete-pair credit. `LPFUniformGapReduction.lean` then defines a single exact retention gap and proves

```text
0 ≤ lpfUniformRetentionGap M
  ↔ 13 * lpfSignedOverlapBudget M
      ≤ 3 * correlatedGoldbachMain M.
```

For `M ≥ 131`, nonnegativity of this gap implies a nonempty Goldbach set. The formal implication is present; uniform nonnegativity is not.

`LPFUniformGapSplit.lean` further proves that two component inequalities are sufficient:

```text
65 * #(primeGenerators M) ≤ correlatedGoldbachMain M
5 * totalPriorOverlapDeficit M ≤ correlatedGoldbachMain M.
```

The file deliberately leaves both inequalities as hypotheses.

### 3.6 Sliding coverage and first-loss formulation

The sliding-window branch makes the remaining obstruction budget more concrete.

`LPFSlidingCoverageStageLoss.lean` proves the pointwise and stagewise identity

```text
raw demand + nested demand = pair credit + first-hit loss.
```

It identifies `slidingStageFirstLoss` exactly with the weighted LPF-owner mass. For window length one:

```text
∑ stage first losses = ∑ LPF slice cardinalities.
```

Therefore:

```text
∑ p, slidingStageFirstLoss M 1 p < M - 1
  → 0 < (goldbachSet M).card.
```

`LPFSlidingCoverageReserve.lean` proves the exact capacity decomposition

```text
total first-hit loss + successful coverage = L * (M - L),
```

and identifies reserve after a cutoff with tail loss plus successful coverage. This gives another exact closing interface:

```text
tail loss < reserve → a Goldbach pair exists.
```

The square, odd, and earlier-prime modules then prove progressively sharper **upper-bound interfaces**:

- square-constrained multiplier bound;
- odd-square refinement;
- earlier-prime-free refinement;
- periodicity of the earlier-prime-free predicate;
- exact full-period plus incomplete-remainder decomposition; and
- phase-independent canonical-block cardinality.

The terminal theorem in this branch remains conditional on a strict tail-versus-reserve estimate. Periodicity and canonical blocks organize the finite count; they do not by themselves prove the needed strict inequality.

### 3.7 Midpoint parity rebase

`LPFMidpointParitySpace.lean` compiled and proves that the parity-valid offset space is exactly

```text
K ≤ M - 3 ∧ K % 2 ≠ M % 2,
```

with exact cardinality

```text
(midpointParitySpace M).card = (M - 1) / 2.
```

It also proves the forward and inverse translations between parity offsets and odd lower candidates.

`LPFStageTwoParityReduction.lean` compiled and proves that strict obstruction by `p = 2` is exactly the even-lower-candidate condition, so

```text
stageTwoSurvivors M = midpointParitySpace M,
```

with

```text
#stageTwoSurvivors = (M - 1) / 2
#removed-at-2      = M / 2.
```

This is a completed exact rebase: subsequent prime stages can work only on the parity-valid half-space.

### 3.8 Odd-prime stage source present, but not integrated

`LPFOddStageSurvivors.lean` is present in the supplied source snapshot. It defines:

- `oddPrimeGenerators`;
- `nuOdd M p`, equal to one when `p ∣ M` and two otherwise;
- strict hits at an odd-prime stage;
- survivors before and after a stage;
- new hits and prior hits; and
- the exact set/cardinality transition.

Its intended key facts include:

```text
p ∣ 2*M ↔ p ∣ M                    -- for odd prime p
survivorsBeforeOdd M 3 = stageTwoSurvivors M
#survivorsAfter = #survivorsBefore - #stageNewHits
stageNewHits ∪ stagePriorHits = stageStrictHits.
```

However, the file is absent from both `[[lean_lib]]` and `defaultTargets`. The submitted aggregate build therefore supplies no compilation or axiom-audit result for it. It must be treated as a prepared next module, not as part of the current green kernel.

### 3.9 Prime-anchor translation

`LPFPrimeAnchorTranslation.lean` compiled. Given an extremal successful pair

```text
P1 + P2 = E,
```

keeping `P1` fixed and replacing `P2` by each odd prime anchor `q ≤ P1` yields a certified pair for target `P1 + q`. Lean proves the signed translation

```text
P1 + q = E + q - P2
```

in integer coordinates and proves that the number of additional targets is the anchor-set cardinality minus one.

This is a valid row-incidence/translation theorem. It does **not** prove that the translated targets cover every even number, that translations from different rows are disjoint, or that an extremal pair exists for every target. Those would require separate coverage or induction lemmas.

## 4. What is not proved yet

The kernel does not currently contain an unconditional theorem asserting Goldbach for every even integer.

The exact missing mathematical content can be stated through several equivalent or sufficient interfaces already formalized:

1. **Incidence surplus:** total obstruction incidence is strictly below capacity plus redundancy.
2. **LPF ownership:** the sum of least-obstruction slice sizes is strictly below `M - 1`.
3. **First-loss budget:** cumulative stage-first loss is strictly below `M - 1`.
4. **Reserve comparison:** the remaining tail loss is strictly below the reserve after a cutoff.
5. **Uniform retention gap:** `lpfUniformRetentionGap M ≥ 0` for all required `M`.
6. **Component route:** prove both the generator-cardinality and prior-overlap component bounds.

The completed formal work shows how any one of these bounds closes the proof. It does not yet supply the independent uniform number-theoretic estimate.

Finite computational observations, FFT counts, component-gate transitions, stagewise discrepancy experiments, and large verified search ranges remain research evidence unless imported as fully checked finite certificates. They must not be used as universal Lean premises.

## 5. Immediate repair required before new mathematics

The next checkpoint should begin by restoring one clean, reproducible all-target build.

### 5.1 Resolve `Step1CoordinateAudit`

`Step1CoordinateAudit.lean` contains:

```lean
import UnitProgression
import Decide
```

and refers to `MUR_Phase6_Decide.Y_coord` and `.Z_coord`. No source section defining that namespace appears in the supplied snapshot; only the reference appears. The existing `Decide.olean` may therefore be a stale artifact on which the audit accidentally depends.

Before deleting build products, determine whether an actual source module exists:

```bash
find . -maxdepth 3 -type f \( -name 'Decide.lean' -o -name '*Phase6*Decide*.lean' \) -print
rg -n 'namespace MUR_Phase6_Decide|def Y_coord|def Z_coord' --glob '*.lean' .
```

Then choose one of these repairs:

- If the source exists, import that exact source module and rebuild it under `v4.35.0-rc2`.
- If the source does not exist, remove the stale `import Decide` dependency and either delete the obsolete compatibility example or replace it with an audit of the current canonical coordinate API.

After the source dependency is corrected, remove stale build artifacts and rebuild:

```bash
lake clean
lake build
```

Acceptance criterion: the command ends with `Build completed successfully` and no failed target list.

### 5.2 Integrate the odd-stage file

Add `LPFOddStageSurvivors` to `lakefile.toml` as a `[[lean_lib]]` and preferably to `defaultTargets`. Then run:

```bash
lake build LPFOddStageSurvivors
lake build
```

Acceptance criteria:

- all four existing `#print axioms` checks produce no `sorryAx`;
- the whole project remains green; and
- the exact odd-stage transition theorems are available to downstream modules by import, not merely present as an unregistered source file.

### 5.3 Record a reproducibility manifest

For the next formal checkpoint, record:

```bash
lean --version
lake --version
sha256sum lean-toolchain lake-manifest.json lakefile.toml
lake build 2>&1 | tee lake-build-YYYYMMDD-HHMMSS.txt
```

The build log should be accompanied by an explicit placeholder scan and selected `#print axioms` output.

## 6. Recommended next proof modules

Once the build is green, the shortest coherent continuation is the parity-rebased odd-stage route.

### Step 1 — `LPFOddStageDiscrepancy.lean`

Work in `ℤ` for signed differences. Define the exact stage discrepancy

```text
Δ_p = p * (# new hits at p) - ν_p * (# survivors before p),
```

where `ν_p = 1` if `p ∣ M` and `2` otherwise. Prove the exact recurrence

```text
p * S_after = (p - ν_p) * S_before - Δ_p
```

after appropriate integer coercions.

This module should contain no estimate. Its job is to expose exactly how far the finite stage count differs from the ideal local fraction.

### Step 2 — `LPFOddStagePhaseSplit.lean`

First prove that new hits and prior hits are disjoint, strengthening the existing union theorem into a cardinality identity. Then split the discrepancy into:

- a raw residue-phase term for all strict hits; and
- a prior-overlap correction for hits already removed by earlier odd primes.

The target identity is a signed equality of the form

```text
stage discrepancy = phase error - prior-overlap discrepancy.
```

This is where the existing CRT, earlier-prime periodicity, canonical-block, and prior-overlap ledgers should be reused.

### Step 3 — `LPFParityNormalizedTelescoping.lean`

Sort the odd active generators and telescope the exact stage recurrences. Keep all finite cardinalities integral as long as possible; introduce rational or real normalization only after the integer identity is proved.

The output should be an exact formula for the final survivor count consisting of:

- the parity-space initial capacity;
- the ideal odd-prime retention product; and
- a fully explicit cumulative discrepancy term.

### Step 4 — `LPFParityRetentionEquiv.lean`

Prove the exact conversion between retention normalized on the original offset space and retention normalized on the parity-reduced space. Separate the odd-`M` and even-`M` cardinality cases instead of relying on decimal approximations.

This module should state precisely what odd-space lower bound is sufficient to discharge the already-compiled full-space `3/13` or `13/3` interfaces.

### Step 5 — Prove the independent discrepancy bound

This is the main mathematical frontier. The required result should control the cumulative signed phase/prior-overlap discrepancy strongly enough that at least one parity-valid offset survives every odd active prime.

Promising existing infrastructure to reuse:

- exact earlier-prime-free periodicity;
- canonical phase-block cardinality;
- incomplete-remainder bounds;
- square/odd-square endpoint restrictions;
- LPF single-owner structure and owner-first reindexing; and
- complete-pair versus nested-triple cancellation.

The theorem must be uniform in `M`; a finite trend, average density, or periodicity statement without a strict remainder estimate is insufficient.

### Step 6 — Final assembly and finite base range

After the uniform large-`M` theorem is proved:

1. connect it to one existing terminal extraction theorem;
2. close the finite range below the analytic/combinatorial threshold with explicit certificates;
3. state a clean theorem for every even target in the project domain; and
4. run a final all-target and axiom audit.

## 7. Future-state kernel

The intended future kernel should have the following properties:

| Area | Future acceptance state |
|---|---|
| Toolchain | One pinned stable/RC Lean version; no cross-version `.olean` artifacts |
| Build | `lake build` succeeds from a clean tree |
| Registration | Every proof source is a registered library; all core files are default targets |
| Soundness audit | No `sorry`, `admit`, project axioms, `native_decide`, or `sorryAx` |
| Coordinates | One canonical API; no dependency on missing compatibility modules |
| Parity stage | `p = 2` removed exactly; all later stages defined on `midpointParitySpace` |
| Odd stages | Exact stage recurrence and phase/prior split compiled |
| Global count | Exact telescoping identity with an explicit signed discrepancy |
| Quantitative closure | Uniform discrepancy/survival bound proved, not experimentally assumed |
| Base cases | Complete finite certificate below the uniform threshold |
| Final theorem | Unconditional existence of primes summing to every even target in scope |

## 8. Recommended next action

Do **not** start the next inequality module until the kernel is reproducibly green. The immediate sequence should be:

1. locate or remove the stale `Decide` compatibility dependency;
2. clean and complete the all-target build;
3. register and build `LPFOddStageSurvivors.lean`;
4. checkpoint the successful build and axiom audit; and only then
5. implement `LPFOddStageDiscrepancy.lean`.

That ordering gives a trustworthy boundary: every later quantitative theorem will rest on a clean, compiled parity-stage foundation rather than on an unregistered source file or an incompatible cached object.

