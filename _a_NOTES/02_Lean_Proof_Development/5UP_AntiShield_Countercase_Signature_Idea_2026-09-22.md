# 5UP-MUR-Space — Anti-Shield / Goldbach Countercase Idea

**Date:** 2026-09-22 (user-local)  
**Record kind:** Mathematical idea and next-step handoff; copy-only LedgerLog entry  
**Branches:** Goldbach Countercase Analysis → Complementary Procession / OMC → V4 UnitModular and Gate G → signature-structural Track S; Track B factorial/primorial Anti-Shield is related but distinct.  
**Research goal:** State the saturated countercase first and derive an arithmetic condition inconsistent with it, or construct and certify a counterexample. A strict nonsaturation inequality is one possible outcome, not a mandatory form for the discovery phase.

## 0. Source and status discipline

This is a synthesis of recoverable prior-conversation context and the dated archived records, **not a claim that an unabridged transcript titled `Goldbach Countercase Analysis` was retrieved verbatim**. That conversation's recalled countercase and diagonal/strict-graph ideas are identified as *historical discussion*. The 2026-09-16 `Omega_Modular_Complement_Conversation_Record_2026-09-16 (1).md` and `COUNTERCASE_OBSTRUCTION_FORMALIZATION.md` anchor the formal counterclaim; the 2026-09-22 structural-tangent checkpoint, Track B v2 and complementary owner–cofactor outline supply later refinements. Additional local Lean builds after the uploads are not certified by this note.

Distinguish **exact arithmetic identity**, **reported compilation**, **finite observation**, **conjectural structural mechanism**, and **universal theorem obligation**. Preserve original files and the primary physical MUR/Lean proof spine; this file does not mark it superseded.

## 1. Director's original countercase framing

The complementary/OMC branch did not begin by asking for another empirical Goldbach pair count. It asks what **every** candidate-complement fiber must look like for an even number with no Goldbach decomposition: all admissible prime sources must encounter a certified composite complement. The complete obstruction state is the object to define, generate, stress-test, and attempt to make arithmetically inconsistent.

The branch's representation is a dependent family indexed by `(E,p)`, not one scalar point identified by `E` alone:

- cardinal target `E`, prime source `p`, complement `c=E-p`;
- full quotient/remainder modular signature of `c`, optional prime-power valuations and aggregate `Omega(c)`;
- the proper obstruction-owner set and its least owner, with a cofactor certificate.

`Omega(c)` records factor-count depth but does not determine the full factor/owner signature. Retain quotient, remainder, valuation, cofactor, and both endpoint identities when exploring simultaneous obstruction.

## 2. Canonical counterclaim and strict/diagonal equivalent

For even `E >= 4`, define canonical unordered prime sources

`P_E = {p prime : 2 <= p <= E/2}`, `c_E(p)=E-p`, and

`O_E(p) = {q prime : 2 <= q <= floor(sqrt(c_E(p))), q divides c_E(p)}`.

For `c_E(p)>=2`, the following are exact:

`O_E(p) = empty  <=>  c_E(p) is prime`, and
`O_E(p) != empty <=> c_E(p) is composite`.

Let `A(E)={p in P_E : O_E(p) != empty}`. The **saturated countercase** is

`A(E)=P_E`, equivalently `forall p in P_E, O_E(p) != empty`.

The 2026-09-16 strict convention for `E=2M >= 10` instead takes

`P_E^strict={p odd prime : 3 <= p < M}`, `K(E)=|P_E^strict|`,
`D(E)=1` if `M` is prime, otherwise `0`, and
`U(E)=|union_q A_q(E)|` with `A_q(E)={p in P_E^strict : p == E (mod q)}` over the relevant odd prime owners.

Its exact countercase condition is `D(E)=0 and U(E)=K(E)`; the corresponding nonsaturation target is `D(E)+K(E)-U(E)>=1` for each even `E>=10`. These strict and canonical conventions are equivalent **when their domains and diagonal treatment are matched**. `E=4=2+2` is a small diagonal case; for even `E>=6`, source `p=2` has an even composite complement and may be omitted from the odd strict population.

Do not confuse the canonical prime-source population with Gate G's full parity-valid *physical* paired candidate population. Their owner histograms are not generally equal.

## 3. Full modular signature and complementary arithmetic

Define the entry at integer divisor `d>=2` by

`Sig_d(n)=(Q_d(n),R_d(n))`, `n=d Q_d(n)+R_d(n)`, `0<=R_d(n)<d`.

The native full signature of `n>=2` uses `d=2..n`; for addition/subtraction compare at the **same divisor index**, extending entries beyond a shorter operand's native range when necessary. Quotient carry and borrow must not be lost:

`Q_d(a+b)=Q_d(a)+Q_d(b)+floor((R_d(a)+R_d(b))/d)`;
`R_d(a+b)=(R_d(a)+R_d(b)) mod d`;
`R_d(E-a)=(R_d(E)-R_d(a)) mod d`;
`Q_d(E-a)=Q_d(E)-Q_d(a)-1_{R_d(E)<R_d(a)}`.

For multiplication,

`R_d(ab)=(R_d(a)R_d(b)) mod d`;
`Q_d(ab)=d Q_d(a)Q_d(b)+Q_d(a)R_d(b)+Q_d(b)R_d(a)+floor(R_d(a)R_d(b)/d)`.

A prime `n` has no zero-residual entry at any proper divisor `2<=d<n`, and its terminal self-entry is always `(1,0)` at `d=n`. A composite has an earlier zero. This applies to **each prime endpoint individually**; the self-entry exception is not confined to the midpoint (`12=5+7` has `5 mod 5=0`). Checking proper divisors through `floor(sqrt(n))` suffices to determine composite status.

For `c=E-p`, the central identity is

`d divides c  <=>  R_d(p)=R_d(E)`.

Thus the proper first-collision operator

`lambda_E(p) = min {d : 2<=d<=floor(sqrt(E-p)), R_d(p)=R_d(E)}`

is defined exactly when `E-p` is composite, and then equals `lpf(E-p)`. A prime complement has no such proper collision, even though it has a terminal self-zero. The operator works with all-integer V4 stages and can be identified with the existing least-owner construction.

## 4. Three different uses of “shield” — preserve the distinction

1. **Local target shield:** at odd prime modulus `q`, `E mod q = 0`. The split `a+b=E` has only one forbidden local *proper-obstruction* residue for source `a`, namely `0`; there are `q-1` allowed residues. For prime source `p!=q`, `q` cannot divide `E-p`.
2. **Local anti-shield phase:** `E mod q != 0`; residues `a=0` and `a=E mod q` are distinct forbidden local proper-obstruction classes; there are `q-2` locally allowed residues. Properness/self-entry exceptions must be handled when endpoints equal a modulus.
3. **Complete Anti-Shield / Anti-Goldbach state:** **every eligible prime-source complement** has *some* proper collision, potentially under different owners. This global saturation is not the same as having many local `q-2` phases.

For any finite collection of odd primes `q>=3`, each local anti-shield modulus retains at least one class (`q-2>=1`); CRT combines retained classes into at least one class modulo their product. Hence a proposed proof cannot assert that the unrestricted finite odd-prime CRT lattice becomes empty merely by multiplying `q-2` counts. The open issue is **physical placement, simultaneous prime-source identity, proper first ownership, and whether a compatible class intersects the finite eligible interval**.

For `E=2M`, odd endpoints `2u+1` and `2v+1` satisfy `u+v=M-1` by the divisor-2 carry. This constrains the additive geometry but does not distinguish prime from composite endpoints without higher signature entries.

## 5. Owner/cofactor and forward-shadow bridge from the older countercase work

At a fixed target and strict prime source, every composite complement has the canonical certificate

`E-p = q z`, `q=lpf(E-p)`, `z>=q`, and `lpf(z)>=q` when `z>1`.

The forward-shadow form, with odd source prime `p` and odd owner prime `q`, is

`Sh(p,q)={even E : E>2p, E == p+q (mod 2q), (E-p)/q >= 3}`.

For fixed `E`, the inverse slice is `A_q(E)={p in P_E^strict : p == E (mod q)}`; they express the **same incidence in opposite orientations**, with the proper endpoint/quotient conditions retained. The historical “quotient-gap 1 versus >=2” observation is exactly the distinction between a prime self-entry and a composite `q*z`, not a separate global Goldbach conclusion.

When `q|E` and `p` is prime, `q|(E-p)` implies `p=q`. A target prime factor can obstruct only its **own source** by that same factor; its source complement can still be composite. If two distinct target-prime factors are required as simultaneous owners of one prime source, their intersection is empty. These coalesced-owner and CRT-intersection constraints are the 2026-09-16 countercase branch's exact structural exclusions.

For a hypothetical completely saturated strict target, the operator `T_E(p)=lambda_E(p)` maps eligible odd prime sources into eligible odd prime-source labels: `T_E(p)` is odd prime and `<M` by the square-root bound. A finite total map has cycles, but this is **not itself a contradiction**: for `E=68`, `T_68(3)=5` and `T_68(5)=3`. Search for restrictions on *complete* owner/cofactor configurations, not merely acyclicity of this map.

The historical strict dual-M1 graph and diagonal `E=2P`/`S=P` boundary constitute a different transition graph; do not transfer its empirically observed acyclicity to `T_E` or silently reuse the historical proposed coverage-span lemma `L(p)>=2(q-p)-2` as a proved fact.

## 6. Relation to Track B factorial/primorial Anti-Shield

Track B v2 uses indexed primorial `A_n=P_n#`, its numerical factorial bracket `k!<A_n<(k+1)!`, and the same target seen from lower and upper coordinates:

`A_n=k!+x=(k+1)!-y`, `x+y=k*k!`;
`E-p=L+(x_E-p)=U-(y_E+p)` for the factorial bracket of the **actual** target `E`.

For shifted primorial multiples `E=m A_n+Delta` and base prime `q|A_n`, `E-p == Delta-p (mod q)`. At `Delta=0`, the base-prime target shield recurs, but total Goldbach counts, later-owner incidence, intervals, factorial brackets, and quotient bands need not repeat. Factorial/primorial forward and reverse descriptions of one complement must not be counted as two independent eliminations. A new lemma would need to constrain **placement or ownership**, not merely prove two equivalent modular expressions.

Historical Track B finite surveys and primorial phase-transfer runs are exploratory evidence, not universal bounds. Use small exact adversarial cases before huge-anchor scans.

## 7. Proposed signature-structural work package (Step 0 → theorem search)

**S0 — provenance and branch pin:** Identify latest locally compiled branch modules before duplicating a theorem. Primary snapshot: `FiberSpace-Sept22_V8_2`; additive branch `~/FiberSpace_GateG`. Earlier records report Gate G 9,013 jobs, common integration 9,014, owner-overlap bridge 9,028, and arithmetic pair matching 9,029. These are *reported historical checkpoints*, not a claim about all later unuploaded builds. Work in a copy; no overwrite, no `lake update`.

**S1 — arithmetic bridge:** Prove aligned signature carry/borrow and proper-first-collision `lambda_E(p)=lpf(E-p)` in the current namespaces. Reuse existing arithmetic pair matching, V4 first-owner and owner/cofactor definitions. Proposed module name (only if not already present): `UnitModularSignatureComplementBridge.lean`.

**S2 — canonical/strict/physical restriction:** Explicitly map prime-source OMC first owners to the corresponding actual endpoint owner's physical obstruction. Retain canonical `(E,p)`, strict/diagonal split, small `E=4`, and `p=q` self-factor exclusions. Never equate source-only owner counts with full Gate G `New_p` counts.

**S3 — simultaneous compatibility:** Under complete Anti-Shield, study `T_E`, complete owner/cofactor fibers and cross-divisor carry/borrow constraints. Candidate independent lemmata: target-divisor/coalescence restrictions, constraints on square-boundary transitions, quotient-band placement and first-owner cofactor order, or a properly formulated minimal-counterexample descent. State the exact implication and test for hidden witness/known-survivor dependence.

**S4 — alternative quantitative consumer:** If a discovered structural lemma controls genuinely new first-owner mass or tail capacity, feed it to the same-window Gate G signed-discrepancy route. Preserve `K_min` versus `L(P)` and separate physical/OMC populations. An inequality is an option, not a premise of Track S.

**S5 — falsification and certification:** Test `E=4,6,12,20,68`, diagonal `E=2p`, prime factors `q|E`, powers of two, primorial offsets and CRT-incomplete short windows. Any proposed owner-cycle-exclusion is already falsified by `E=68`. Log both positive and negative tests, independent prime certificates, run IDs, and theorem assumptions. Prefer small countermodels before wide surveys. On Lean builds retain complete logs, imported version hashes, `#print axioms`, and no project `sorry/admit/native_decide/axiom`.

## 8. Precise deliverable / research question

For every hypothetical saturated even target `E`, all prime sources `p` would satisfy

`E=p+T_E(p)*z_p`, `T_E(p)=lpf(E-p)`, `z_p>=T_E(p)`,

with complete quotient/residual compatibility across **one fixed `E`** and all sources. Find a **separately established arithmetic constraint** on these simultaneous relations that either (a) contradicts saturation or (b) yields an independent uniform new-owner/tail-capacity control. Do not define the desired constraint using the already-known set of surviving Goldbach pairs.

## Source trail (records reviewed)

- `Omega_Modular_Complement_Conversation_Record_2026-09-16 (1).md` — https://drive.google.com/file/d/1GWZrOBMeMj5cQ2SsRPkGONBeP5fZKNU1/view
- `COUNTERCASE_OBSTRUCTION_FORMALIZATION.md` — https://drive.google.com/file/d/17LZmh9VbeaY14yZz7rYFnuA6Uw4BTbkK/view
- `5UP_MUR_Modular_Signature_Structural_Tangent_Checkpoint_2026-09-22.md` — https://drive.google.com/file/d/1eCaZSZOcZsPi-4815zwOIxrhFbECUi7W/view
- `5UP_TrackB_Factorial_Bracket_AntiShield_v2_2026-09-22.md` — https://drive.google.com/file/d/1AAOchEM2B7uN9l3ULiDp2ht8zU7yzTGZ/view
- `5UP_Complementary_OwnerCofactor_Lean_Outline_2026-09-22.md` — https://drive.google.com/file/d/1mc4FH89AygGxjcI8MwSyZEw8VnT-hGg_/view
- `5UP_FiberSpace_V8_2_Lean_Map_2026-09-22.md` — https://drive.google.com/file/d/1qJhu3ItPWsundfibjaSOXkLvXNfqYsfm/view
