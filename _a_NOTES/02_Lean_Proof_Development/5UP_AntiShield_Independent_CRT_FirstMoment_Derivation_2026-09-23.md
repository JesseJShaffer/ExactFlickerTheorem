# 5UP / MUR — Independent Anti-Shield Upper Bound: Base Wheel + Tail CRT First Moment

**Date:** 2026-09-23  
**Branch:** FiberSpace-Sept23_V2-PostMerge / Gate G assessment / reinforced Unit Procession  
**Status:** Mathematical derivation and Lean theorem specification. **No new Lean file or global strict inequality has been compiled or proved here.**

## 1. Keep the pinned physical candidate universe

Fix midpoint `M >= 3`, target `2*M`, and a stage-label cutoff `c` (not a factorial magnitude pillar). Let

- `P = midpointParitySpace M`, the canonical offsets representing the pairs `(M-R,M+R)`.
- `Q = antiShieldBaseStages M c`, `T = antiShieldTailStages M c` (both from V4-derived `modularOddStages M`).
- `H_p = {R in P : modularProperPaired M p R}`, a **strict** physical hit.
- `A_p = {R in P : (M-R) % p = 0 OR (M+R) % p = 0}`, a **raw** zero-remainder hit.
- `C = antiShieldBaseOffsets M c = P \ ⋃_{q∈Q} H_q`.
- `L = antiShieldTailBlockedOffsets M c = C ∩ ⋃_{p∈T} H_p`.
- `F = antiShieldFinalOffsets M c`.

The existing compiled ledger gives `|C| = |L| + |F|`; the existing capacity gate proves that any **independently established** `|L| ≤ B < |C|` produces an actual Goldbach pair. No step below counts `F`, tests whether a candidate is prime, or uses `|L|` to define `B`.

## 2. Separate base raw avoidance from strict endpoint corrections

Define the *raw-safe base wheel population*

`H = {R ∈ P : ∀ q∈Q, R∉A_q}`.

Define the *base endpoint-exception population* (independent of final survivors)

`D = ⋃_{q∈Q} (A_q \ H_q)`.

Here `H_q` in the subtraction is the strict hit at stage `q`, not the raw-safe set `H`. The notation is deliberately different in Lean (`rawSafeBase`, `strictHit`, `baseEndpointCorrections`). Since every strict hit is a raw hit, `A_q\H_q` is precisely raw-but-not-strict, retaining endpoint equality. No deletion of prime diagonal endpoints is permitted.

**Lemma 1:** `H ⊆ C ⊆ H ∪ D` and `H ∩ D = ∅`.

*Proof:* Raw avoidance implies strict avoidance. If `R∈C\H`, some base stage has a raw hit, but its strict hit is false (because `R∈C`); hence `R∈D`. All members of `D` have at least one base raw hit, whereas `H` has none. In particular, `|H| ≤ |C|` is an independent lower bound, and `U := H ∪ D` is an independent, possibly enlarged, cover of all base survivors.

## 3. First-moment bound on distinct conditional tail eliminations

For each tail stage `p ∈ T` define the **external** raw envelope

`V_p = U ∩ A_p`.

Define the budget

`B_1(M,c) := ∑_{p∈T} |V_p|`.

**Theorem 2 (independent first-moment Anti-Shield bound):**

`|L| ≤ |⋃_{p∈T}V_p| ≤ B_1(M,c)`.

*Proof:* For each `R∈L`, there is a tail `p` with a **strict** hit, so also a raw hit `R∈A_p`. The base-survivor assumption gives `R∈C⊆U`. Thus `R∈V_p`. The second inequality is the finite union bound, and does not assume independent prime events. This bound does not use `F`, prime-pair membership, or even the precise base-survivor set `C` in its defining expression.

**Corollary 3 (phase-resolved strict test):**

`B_1(M,c) < |H|  ==>  |F| > 0  ==>  goldbachSet M is nonempty`.

This uses the proved inequalities `|L|≤B_1`, `|H|≤|C|`, and the previously compiled `|C|=|L|+|F|`. It is *stronger as an input condition* than `B_1 < |C|` because `H` may omit actual base survivors that arise from protected endpoint equality. It is also completely independent of the final count.

## 4. Compute `B_1` from base-wheel residues + CRT, not by scanning final survivors

Write `W = 2 * ∏_{q∈Q}q` and `L_max=M-3`. Stage labels are derived primes, so the distinct odd base factors are pairwise coprime, and any tail stage `p>c` is coprime to `W`. Let

`G(M,c) = {a∈{0,...,W-1} : a % 2 != M % 2 AND ∀q∈Q, a % q != M % q AND a % q != (-M) % q}`.

Here `(-M) % q` means the natural representative of `-M` modulo `q`, not truncated natural subtraction. Then `H = {R∈[0,L_max] : R mod W ∈ G(M,c)}` under the existing canonical midpoint parity lemma. This characterization is purely modular, independent of the final survivor predicate. (For all targets, retain the exact `P` definition if the parity lemma's `M≥3` precondition has not yet been established in the local import graph.)

For coprime positive moduli `W,p`, let `r(a,b;W,p)` be the unique CRT residue in `[0,W*p)` solving `R≡a (mod W)`, `R≡b (mod p)`. The count in `[0,L_max]` is

`N(L_max; W,p;a,b) = 0`, if `r > L_max`; otherwise

`N(L_max; W,p;a,b) = 1 + floor((L_max-r)/(W*p))`.

Set `b_+(p)=M mod p`, `b_-(p)=(-M) mod p`. Raw endpoint divisibility means `R mod p` is in `{b_+,b_-}`. Hence

`|H∩A_p| = Σ_{a∈G} Σ_{b∈{b_+,b_-} (as a SET)} N(L_max;W,p;a,b)`.

The set clause is essential when `p|M`, because the two signed residues then coincide and must be counted ONCE. The correction contribution is `|(D\H)∩A_p|=|D∩A_p|` because `H∩D=∅`. Consequently,

`B_1(M,c) = Σ_{p∈T} [Σ_{a∈G} Σ_{b∈{b_+,b_-}} N(L_max;W,p;a,b) + |D∩A_p|]`.

This is a finite sum of **exact modular residue counts** plus explicitly retained strict-endpoint exceptions. It does not enumerate final matched pairs. Base stages and tail stages are derived from V4 integer first ownership rather than preselected as prime input. The factor `W` can be taken as a finite product of stage labels, and existing `crtCombinedResidue`, `residueIntervalCount`, `LPFAffineCosetResidues`, and `LPFAffineIntersectionCounts` may be reused after a namespace/API check.

## 5. Concrete nonvacuous certification: target 60

Take `M=30`, `2*M=60`, and cutoff `c=3`. Active odd stages through `floor(sqrt 60)=7` are `3,5,7`. Thus `Q={3}`, `T={5,7}`. The physical offsets are the odd numbers `1,3,...,27` (14 offsets).

Base raw-safe offsets (odd, not 0 modulo 3) are

`H={1,5,7,11,13,17,19,23,25}`: `|H|=9`.

For this target the stage-3 raw hits are all strict because the upper endpoint `30+R` is divisible by 3 and greater than 3, so `D=∅`.

- `H∩A_5={5,25}`: size 2.
- `H∩A_7={5,19,23}`: size 3; `R=23` is a raw but non-strict stage-7 hit, because `30-23=7`, while `30+23=53` is not divisible by 7.

Therefore `B_1=2+3=5 < 9=|H| ≤ |C|`; hence the pre-existing capacity gate certifies `|F|≥4`, without counting the final pairs or asserting that the two tail sets are disjoint. In fact their common raw offset `R=5` makes the first moment intentionally nonsharp. This is a **finite witness** that the independent budget can be strict; it is NOT a proof of strictness for every midpoint.

## 6. Better-than-first-moment bound (next stage)

Let `V_p=U∩A_p` and define their finite intersection sums:

`S_1=Σ_p |V_p|`, `S_2=Σ_{p<q}|V_p∩V_q|`, `S_3=Σ_{p<q<r}|V_p∩V_q∩V_r|`.

Finite third-order Bonferroni gives

`|L|≤|⋃V_p|≤S_1-S_2+S_3`.

One may use `B=min(S_1,S_1-S_2+S_3)` (with subtraction established as a natural-number equality or performed in `ℤ` before proving nonnegativity). All intersections can be computed by CRT modulo `W*p*q*r`, with stage-collision and `p|M` residue degeneracies explicitly handled. A raw bound is only an upper bound on strict losses: it deliberately retains false positives rather than silently dropping endpoint corrections.

This is a genuine improvement path when multiple tail hits cause significant overlap. However a uniform proof of `B(M,c)<|H|` (or `<|C|`) still requires a new **phase/location estimate**. Neither finite union bounds nor exact first-owner partition alone supplies that inequality for all `M`.

## 7. Lean implementation, reusing merged branches

1. `AntiShieldRawBaseEnvelope.lean`: define `rawSafeBase`, `baseEndpointCorrections`, `externalBaseEnvelope`; prove `rawSafeBase ⊆ antiShieldBaseOffsets ⊆ externalBaseEnvelope` and `rawSafeBase` disjoint `baseEndpointCorrections`. Import `AntiShieldBaseTailLedger` and `UnitModularMURAdapter`; do not change existing constructors.
2. `AntiShieldTailRawFirstMoment.lean`: define `tailRawEnvelope`, `tailRawFirstMoment`; prove the subset/finite-union bound `tailBlocked.card ≤ B_1`, then the `B_1 < rawSafeBase.card` implication to existing `antiShield_goldbach_nonempty_of_capacity` or directly to the existing ledger; **do not create a capacity certificate whose slots are the exact tail-loss set**.
3. `AntiShieldCRTResidueCapacity.lean`: prove raw-safe membership iff membership in the good `W` residues, show stage coprimality, express each `|H∩A_p|` by exact `residueIntervalCount`, and count `D` independently. Preserve the diagonal `p=M-R` and signed-residue collisions.
4. `AntiShieldBonferroniTail3.lean`: prove third-order upper bound, specialize to CRT double/triple intersections, and state the sharpened strict criterion.
5. `AntiShieldPhaseNonSaturation.lean`: **open proof-critical mathematical task**: establish a cutoff/window placement and an explicit strict inequality uniformly, or separate a fully certified finite range and proved large-target regime. Keep `K_min` and `L(P)` distinct and handle `E=2P_n` diagonal separately.

**Proof-audit conditions:** unchanged physical midpoint universe, no preselected prime list in constructor, strict obstruction versus raw divisibility distinct, endpoint/equality corrections preserved, no new `sorry`/axioms/`native_decide` proof escapes, successful local `lake build`, and `#print axioms` on the new bridge/strict-certification statements.
