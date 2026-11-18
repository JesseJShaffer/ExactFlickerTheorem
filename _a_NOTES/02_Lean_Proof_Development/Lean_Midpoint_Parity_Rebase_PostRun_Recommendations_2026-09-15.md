# 5UP Lean Recommendations — Midpoint Parity Rebase Post-Run

**Checkpoint date:** 2026-09-15  
**Checkpoint:** Parity Rebase 02 — Post-Run  
**Status:** Finite audit successful; formal fork is now justified.

---

## 1. Audit result

The midpoint parity-rebase audit completed on the existing 34-target stagewise ledger:

```text
Targets audited:                    34
Odd-stage rows:                     4,215
Identity failures:                  0
Threshold-equivalence failures:     0
Targets crossing parity threshold: 0
Worst parity budget usage:         0.787958734253 at M=496, p=31
```

This does **not** prove an unbounded defect envelope. It does verify that the proposed parity rebase is exactly compatible with the existing finite stagewise system.

---

## 2. Formal architecture decision

Proceed with a dedicated Lean fork implementing the parity-rebased midpoint candidate space.

Recommended order:

```text
1. LPFMidpointParitySpace.lean
2. LPFStageTwoParityReduction.lean
3. LPFOddStageSurvivors.lean
4. LPFOddStageDiscrepancy.lean
5. LPFOddStagePhaseSplit.lean
6. LPFParityNormalizedTelescoping.lean
7. LPFParityRetentionEquiv.lean
```

The first two modules should be implemented before porting the full stagewise discrepancy stack.

---

## 3. Canonical midpoint parity space

For `M >= 3`, define midpoint offsets `K` satisfying

```text
0 <= K
K <= M-3
K % 2 != M % 2.
```

Equivalently use lower candidates

```text
x=M-K
```

with

```text
2 <= x
x <= M
Odd x.
```

The cardinality theorem should be

```text
#midpointParitySpace M = (M-1)/2
```

using natural-number floor division.

Suggested theorem names:

```text
midpointParitySpace
mem_midpointParitySpace_iff
card_midpointParitySpace
midpointParity_to_lowerCandidate
lowerCandidate_to_midpointParity
```

---

## 4. Stage-two quotient theorem

The current full candidate set is

```text
{x | 2 <= x ∧ x <= M}.
```

The existing p=2 stage should be replaced by a theorem proving that its survivors are exactly the odd lower candidates.

Suggested theorem family:

```text
twoStrictObstruction_iff_even
stageTwoSurvivors_eq_midpointParity
card_stageTwoSurvivors
stageTwo_removed_card
```

For `E=2M>4`, the lower endpoint `x=2` is not a Goldbach witness because the reflected endpoint `2M-2` is even and exceeds 2.

This endpoint fact should be explicit, not buried in automation.

---

## 5. Odd-prime generator simplification

For odd prime `p`:

```text
p ∣ 2*M ↔ p ∣ M.
```

Define

```text
nuOdd M p := if p ∣ M then 1 else 2.
```

Then the exact stage discrepancy is

```text
stageDeltaOddNum M p
  := p * #(stageNewHitsOdd M p)
     - nuOdd M p * #(survivorsBeforeOdd M p).
```

Prove

```text
p * S_after
=
(p - nuOdd M p) * S_before
- stageDeltaOddNum M p.
```

---

## 6. Parity-rebased phase/prior split

The finite audit recomputed strict hits on the odd lattice, rather than reusing full-lattice counts.

Define:

```text
stageStrictHitsOdd M p
stagePriorHitsOdd M p
stagePhaseOddNum M p
stagePriorDiscrepancyOddNum M p
```

with

```text
phaseOddNum
  = p*T_odd - nuOdd*Codd

priorOddNum
  = p*P_odd - nuOdd*B_odd.
```

Target:

```text
stageDeltaOddNum
=
stagePhaseOddNum
-
stagePriorDiscrepancyOddNum.
```

Because parity plus a residue modulo odd `p` becomes one residue modulo `2p`, this is a natural place for CRT lemmas.

---

## 7. Exact normalization bridge

Let

```text
C     = M-1
Codd  = (M-1)/2
A2    = C/2
alpha = Codd/A2.
```

Prove:

```text
alpha = 1
```

when `Odd M`, and

```text
alpha = (M-2)/(M-1)
```

when `Even M`.

For all later odd stages prove:

```text
Aodd = alpha * Afull
```

and

```text
rhoFull = 1-alpha + alpha*rhoOdd.
```

Avoid floating-point definitions in Lean. Keep cardinalities in `Nat`, exact ratios in `Rat` or appropriately cast `ℚ/ℝ`.

---

## 8. Exact retention equivalence

The original target

```text
rhoFull <= 3/13
```

is exactly equivalent to

```text
rhoOdd <= tauOdd M.
```

where

```text
tauOdd M =
  if Odd M then
    3/13
  else
    (3*M-16)/(13*(M-2)).
```

Suggested theorem:

```text
parityRetention_iff_fullRetention
```

This theorem is algebraic and should not depend on any empirical ledger.

---

## 9. What the finite maximum means

The observed finite maximum

```text
0.787958734253 at M=496, p=31
```

is a diagnostic only.

Do **not** formulate a Lean theorem such as

```text
parityBudget <= 0.788
```

unless it is separately proved symbolically.

The next theorem-discovery target remains the survivor-conditioned odd-prime prior-overlap term.

---

## 10. Midpoint / extremis coordinate discipline

Preserve two distinct coordinates:

```text
Midpoint:
P1=M-Kmid
P2=M+Kmid

Extremis:
P1=Kext
P2=E-Kext

Same pair:
Kext=M-Kmid.
```

For the later Partition Procession, use exact rational/integer mirrored anchors rather than floating point.

---

## 11. Proof-audit commands

After every module:

```bash
lake build <Module>
lake build
rg -n '^\s*axiom\b|(:=|exact)\s+sorry\b|\bsorryAx\b|\badmit\b' --glob '*.lean' .
```

For critical results:

```lean
#print axioms FiveUP.<critical_theorem>
```

No empirical CSV result is part of the proof.

---

## 12. Next checkpoint trigger

Create the next dated Lean recommendation Markdown after:

- `LPFMidpointParitySpace.lean` compiles,
- `LPFStageTwoParityReduction.lean` compiles,
- and their critical theorems report acceptable `#print axioms`.

At that point decide whether to port the entire stagewise stack to the odd lattice or keep the existing full-lattice modules as compatibility wrappers.
