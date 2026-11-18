# 5UP Lean Recommendations — Midpoint Parity Rebase

**Checkpoint date:** 2026-09-15  
**Checkpoint:** Parity Rebase 01  
**Status:** Research/formalization recommendation. No change to the reference Lean tree yet.

## Research decision

Rebase the midpoint MUR candidate system onto the exact parity-valid lattice before processing odd prime generators.

For `E=2M` and midpoint offset `K`,

```text
P1 = M-K
P2 = M+K.
```

For `E>4`, a prime pair is odd+odd, hence

```text
K mod 2 != M mod 2.
```

Equivalently, the lower endpoint `x=M-K` is odd.

The canonical midpoint offset space is therefore

```text
0 <= K <= M-3
K mod 2 != M mod 2.
```

Its cardinality is

```text
Codd(M) = floor((M-1)/2).
```

The old p=2 stage should become a proved initialization lemma rather than an ordinary stage in the final odd-prime recurrence.

## Exact bridge to the existing formulation

The existing full candidate capacity is

```text
C=M-1.
```

After the p=2 stage,

```text
S2=Codd.
A2=C/2.
```

Define

```text
alpha=Codd/A2=2*Codd/(M-1).
```

Then

```text
alpha=1
```

for odd `M`, while

```text
alpha=(M-2)/(M-1)
```

for even `M`.

For all later odd-prime stages,

```text
Aodd=alpha*Afull
```

and

```text
rhoFull=1-alpha+alpha*rhoOdd.
```

Thus the old target

```text
rhoFull <= 3/13
```

is exactly equivalent to

```text
rhoOdd <= tauOdd(M),
```

where

```text
tauOdd(M)=3/13
```

for odd `M`, and

```text
tauOdd(M)=(3M-16)/(13(M-2))
```

for even `M`.

## Odd-prime stage recurrence

For odd prime `p`,

```text
p ∣ 2M ↔ p ∣ M.
```

Hence

```text
nuOdd M p = if p ∣ M then 1 else 2.
```

Use the exact recurrence

```text
deltaNum=p*H-nuOdd*S_before

p*S_after=(p-nuOdd)*S_before-deltaNum.
```

## Parity-rebased phase/prior split

Do not reuse the old full-lattice `Strict_Hit_Count`.

Recompute strict hits on the parity-valid lattice:

```text
T_odd = strict odd-lattice p-hits
P_odd = T_odd-H
B_odd = Codd-S_before

phaseOddNum=p*T_odd-nuOdd*Codd
priorOddNum=p*P_odd-nuOdd*B_odd.
```

Target exact identity:

```text
deltaNum=phaseOddNum-priorOddNum.
```

Because oddness and a residue class modulo odd `p` combine by CRT into one residue class modulo `2p`, this parity-restricted count is elementary and Lean-friendly.

## Recommended Lean module order

1. `LPFMidpointParitySpace.lean`
2. `LPFStageTwoParityReduction.lean`
3. `LPFOddStageSurvivors.lean`
4. `LPFOddStageDiscrepancy.lean`
5. `LPFOddStagePhaseSplit.lean`
6. `LPFParityNormalizedTelescoping.lean`
7. `LPFParityRetentionEquiv.lean`

Do not fork the main proof branch until the finite parity audit returns zero identity failures and zero threshold-equivalence failures.

## Partition Procession note

Keep midpoint and extremis coordinates distinct.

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

The uploaded Partition Procession also permits mirrored fractional anchors. Extend parity reduction to those anchors only after the midpoint rebase has been formalized.

## Proof discipline

After every Lean module:

```text
lake build <Module>
lake build
rg -n '^\s*axiom\b|(:=|exact)\s+sorry\b|\bsorryAx\b|\badmit\b' --glob '*.lean' .
#print axioms FiveUP.<critical_theorem>
```

No empirical CSV maximum, fitted envelope, `sorry`, `admit`, project axiom, `native_decide`, or unbounded `decide` may substitute for the infinite argument.

## Next checkpoint trigger

Create the next dated Lean recommendation Markdown after reviewing the output of:

```text
mur_midpoint_parity_rebase_audit.py
```

The next checkpoint should decide whether the parity-rebased phase/prior ledger is sufficiently cleaner to replace the current full-lattice stage modules.
