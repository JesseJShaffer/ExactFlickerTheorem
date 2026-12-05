# MUR native grouped phase bounds and selected-tail ledger — v8

25 November 2026

## Result and scope

This continuation supplies unconditional finite lower certificates for grouped admission on the actual native cofactor carrier, constructs a growing consecutive-prime source schedule, and connects the certificates to an actual decrease in the native earlier-owner budget. It also identifies that budget's exact excess as a single selected double-composite tail, with no repeated charge across lower owners.

The quantitative work preserves the original phase, both reciprocal clips, the reflected proper-square onset, exact low-owner treatment, and arbitrary lower cofactor rank. A short-period veto refinement addresses the concrete failure of a coarse period-tail estimate and preserves the existing bound by a proved nonregression inequality.

The universal strict cardinal margin is still open. A growing source bank and a valid finite lower certificate do not by themselves show that the certificate is sufficiently large. The new exact ledger identifies the two remaining terms to control: the selected composite tail and slack in the final-source capacity estimate.

## Verified modules

| Module | Lines | Public theorems | Public definitions |
|---|---:|---:|---:|
| `GroupedPhaseGainBounds.lean` | 300 | 20 | 5 |
| `ReducedGroupedPeriodAndSchedule.lean` | 291 | 22 | 6 |
| `ConcreteGroupedTailLedger.lean` | 514 | 24 | 7 |
| `NativeReducedAdmissionSchedule.lean` | 181 | 13 | 3 |
| `ShortPeriodVetoRefinement.lean` | 294 | 19 | 6 |
| **Total** | **1580** | **98** | **27** |

All new proof files use `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`, disable implicit variables, and remain below 800 lines. The package contains the new source modules, verification evidence, this update, and compact numerical diagnostics. It contains no duplicate native kernel, PDF archive, or compiler distribution.

## 1. Exact physical row and mixed-period lower bound

For even target \(E=2M\), lower owner \(p\), reflected admission \(r\), and physical lower interval \([L,U]\), retain the exact cofactor address and length

\[
a=\max\left(p,\left\lceil L/p\right\rceil\right),\qquad
b=\min\left(\left\lfloor U/p\right\rfloor,
             \left\lfloor(E-r^2)/p\right\rfloor\right),\qquad
n=[b+1-a]_+.
\]

The square expression is used under \(r^2\le E\); the concrete certificate is zero above that square horizon. The phase predicate retains the native mod-12 gate, all earlier lower-owner exclusions, the reflected \(r\)-strike, and the grouped reflected veto block. These gates describe the same physical grouped survivor set as the preceding construction.

For a periodic predicate \(f\), a positive sufficient period \(P\), and the actual starting address \(a\), write

\[
A=\#\{0\le i<P:f(a+i)\},\quad
c=\lfloor n/P\rfloor,\quad h=n\bmod P.
\]

The new checked bounds are

\[
cA+[A-(P-h)]_+
\le \#\{0\le i<n:f(a+i)\}
\le cA+\min(h,A).
\]

The lower tail bound follows because the omitted suffix contains only \(P-h\) positions. The exact identity remains available:

\[
\#\{0\le i<n:f(a+i)\}=cA+
\#\{0\le i<h:f(a+i)\}.
\]

For each remaining source \(t\), its veto predicate receives its own sufficient period \(P_t=\operatorname{lcm}(P,t)\). If \(L_G\) is the grouped survivor lower bound and \(U_t\) the corresponding veto upper bound, then

\[
\left[L_G-\sum_t U_t\right]_+
\le F_{p,r,B}.
\]

This theorem has no positive-margin premise. It is valid when its value is zero. `GroupedPhaseGainBounds.lean` also gives the exact mixed-period identity and proves that an empty reciprocal interval contributes zero.

For a common period, the exact identity separates a complete-cycle surplus from its original-phase remainder. A nonpositive complete-cycle surplus leaves at most the grouped raw tail; a strict defect eventually exhausts that tail. These are proved limitations of the bound, not assumptions of favorable phase.

## 2. Reduced periods and exact removal of inert vetoes

The sufficient period does not require a separate outer-owner factor \(p\). The proved reduced choice is

\[
P_{\mathrm{red}}=
\operatorname{lcm}\!\left(12,
\operatorname{lcm}\!\left(r,
\operatorname{lcm}(W_L,W_B)\right)\right).
\]

It divides the earlier complete period for the same wheel blocks. This is a sufficient-period claim; no minimal-period claim is made.

Under the native nonresonance condition \(p\nmid E\), two kinds of reflected vetoes are proved empty on the physical lower-owner row:

- the outer owner itself, \(t=p\);
- an earlier lower owner \(t\in L\) with \(t\mid E\).

The active block therefore is

\[
B_{\mathrm{act}}=
\{t\in B:t\ne p\ \land\ \neg(t\in L\land t\mid E)\}.
\]

The phase predicate, grouped survivor set, and full grouped admission floor are unchanged by this erasure. Removed sources that appear in the residual sum contribute zero. The smaller wheel is used only after these exact equalities have been proved.

## 3. Short-period upper bounds for remaining vetoes

The coarse mixed-period bound can lose a positive physical floor when a remaining veto's full wheel period is larger than the entire cofactor window. The refinement bounds that same veto by a second, simpler periodic superset: keep the native mod-12 gate, the reflected \(r\)-strike, and the \(t\)-strike, while omitting the lower-wheel and grouped-block exclusions only from the upper-bound set.

This superset has sufficient period

\[
P_t^{\mathrm{short}}=
\operatorname{lcm}(\operatorname{lcm}(12,r),t).
\]

Pointwise inclusion proves the upper bound. Taking the minimum with the existing full-wheel veto bound gives

\[
U_t^{\mathrm{refined}}=
\min(U_t^{\mathrm{full}},U_t^{\mathrm{short}}),\qquad
\left[L_G-\sum_t U_t^{\mathrm{full}}\right]_+
\le
\left[L_G-\sum_t U_t^{\mathrm{refined}}\right]_+
\le F_{p,r,B}.
\]

The actual carrier and its ownership conditions remain intact. Only an upper envelope for a subtracted veto count is relaxed, and taking the minimum prevents regression from the preceding bound. This is finite counting with exact integer periods and original addresses; no density substitution is used.

## 4. Constructive growing native schedule and budget decrease

Starting from any prime seed at least three, `nextReflectedPrime` uses the native existence and uniqueness theorem for the consecutive next prime. `growingReflectedNativeStep` constructs every `PnPlusOneEvolutionStep`, including its preceding primorial and adjacency facts. The resulting sources satisfy

\[
r_n\ge r_0+n.
\]

Thus no fixed cutoff contains this schedule. The native banks obey the exact identities

\[
Q_n=\operatorname{PrimesThrough}(r_n),\qquad
Q_{n+1}=Q_n\cup\{r_{n+1}\},\qquad
\operatorname{EarlierPrimeSources}(r_{n+1})=Q_n.
\]

For each actual native step, the certified row gain is bounded by the physical row-cap decrease. Summation uses the existing `concreteEarlierOwners` set, extracting its prime and nonresonance facts from membership. High-owner headroom is zero by the previously checked concrete intersection lemma. Low owners retain their exact inherited count and contribute a zero gain certificate.

Every finite connected prefix satisfies

\[
\mathcal B_M(q,Q_n)+\sum_{i<n}\sum_{p\in\operatorname{EarlierOwners}(M,q)}
\underline G_{p,i}\le\mathcal B_M(q,Q_0).
\]

The source schedule, the owner cutoff, and the block-selection policy are distinct parameters. Choosing the whole current bank as the grouped block gives one specified growing-block policy without an extra block-containment premise. This proves a valid policy, not that this policy optimizes the finite lower certificate.

At a fixed target, certificate increments vanish beyond \(r^2>2M\). The unbounded source schedule does not imply unlimited credit for one finite frame.

## 5. Exact selected tail and final-source slack

Let \(\mathcal L_M(q)\) be the actual earlier-owner losses from the upper prime bank. The new ledger proves, for every certified prime credit bank \(Q\),

\[
\mathcal B_M(q,Q)=|\mathcal L_M(q)|+|T_M(q,Q)|.
\]

Here \(T\) is precisely the uncredited composite excess. Reflected images from different lower LPF owners are disjoint, so a physical upper address is counted once across all lower owners.

For a complete reflected bank through \(u\ge q\), the exact tail membership conditions are

\[
M<g\le2M-3,\quad g\text{ composite},\quad u<\operatorname{LPF}(g),
\]

\[
2M-g\text{ composite},\quad
5\le\operatorname{LPF}(2M-g)<q.
\]

Nonresonance and the native joint mod-12 compatibility follow from these physical owner conditions. They are not additional hypotheses of the tail characterization. Bank growth removes exactly the upper LPF slices through the new cutoff:

\[
T(M,q,u)=\{g\in T(M,q,q):u<\operatorname{LPF}(g)\}.
\]

Consequently, if \(u\ge\lfloor\sqrt{2M-3}\rfloor\) as well as \(u\ge q\), then

\[
T(M,q,u)=\varnothing,\qquad
\mathcal B_M(q,Q(u))=|\mathcal L_M(q)|.
\]

At the canonical lower square horizon, the selected upper composites are semiprimes. This is now proved directly: with \(\ell=\operatorname{LPF}(g)\) and \(k=g/\ell\), a composite quotient would force \(\ell^3\le g\), contradicting the proved next-prime cube bound. Lower reflections still retain arbitrary factor rank.

The exact selected upper catalog uses prime \(\ell>q\) and prime cofactors in the reciprocal window

\[
\max\!\left(\ell,\left\lfloor M/\ell\right\rfloor+1\right)
\le k\le\left\lfloor(2M-3)/\ell\right\rfloor,
\]

retaining the actual lower-reflection filter above. The upper LPF rows are disjoint. Removing the lower-reflection filter gives the proved fallback bound

\[
|T|\le\sum_{\substack{\ell\text{ prime}\\q<\ell\le\sqrt{2M-3}}}
\left[
\pi\!\left(\left\lfloor(2M-3)/\ell\right\rfloor\right)
-\pi\!\left(\max(\ell,\lfloor M/\ell\rfloor+1)-1\right)
\right].
\]

The exact selected sum is stronger than this ambient fallback because it retains both physical owners.

Finally, let \(D\) be the actual promotion donors, \(F\subseteq D\) their actual final-source failures, \(W=D\setminus F\) the successful prime pairs, and \(\widehat K\) the guarded last-source catalog bound. The checked equivalence is

\[
\mathcal B+\widehat K<\pi(2M-3)-\pi(M)
\quad\Longleftrightarrow\quad
|T|+(\widehat K-|F|)<|W|.
\]

The subtraction is an ordinary nonnegative slack because the native theorem already proves \(|F|\le\widehat K\). This equivalence identifies the exact costs hidden by the old budget inequality. It is a diagnosis of the remaining strict comparison, not a proof that its right side holds. Even after full credit saturation, the success count must exceed unused final-source capacity.

## 6. Focused diagnostic

The compact diagnostic evaluates two rows at one requested beyond-anchor midpoint. It does not repeat the four-target fixed-bank scan. It uses exact integer arithmetic and finite enumeration, independently compares the original physical row with the active-block phase row, and records every original-phase tail.

For both rows, M=2,097,153, E=4,194,306, r=31, and B={2,3,5,7}.

| Lower owner | Reduced period | Exact grouped floor | Initial certificate | Refined certificate | Exact LPF novelty |
|---|---:|---:|---:|---:|---:|
| 5 | 2,604 | 2,487 | 2,400 | **2,400** | 2,674 |
| 13 | 143,220 | 482 | 0 | **148** | 500 |

At p=13 the grouped base count is 678=1×600+78. The initial certificate keeps 600 but subtracts an upper veto sum of 2,520, so it truncates to zero. The short-period refinement lowers that upper sum to 452 and yields 600−452=148. At p=5 the refined result preserves the preceding 2,400-credit certificate.

These integer evaluations are numerical evidence, separate from the general Lean theorems. No concrete numeral certificate or universal strict margin is claimed from them. The retained script and JSON make the evaluation reproducible.

## 7. Current-source comparison

Four focused files were retrieved from the supplied current kernel and source-inspected again; their SHA-256 values match the preceding v7 inspection. They were not freshly compiled as part of this focused comparison. The separate 90-source native build and its prior current-kernel provenance record remain explicitly distinguished from these source inspections.

| Source | Relevant result and limitation |
|---|---|
| [V39 semiprime bands](https://drive.google.com/file/d/195nYBm4pbBeNl5IxzaL7dmmVosjz6x-I/view?usp=drivesdk) | Exact reciprocal LPF bands and a cubic reflection bridge retain the ambient overcount. They do not establish a universal strict supply margin. |
| [Bitmap/shear crossing credit](https://drive.google.com/file/d/1s9uk1FEFK9_nO18h-Lx1xPQcV1gHgtwD/view?usp=drivesdk) | Ordered unions and crossing corrections retain intersections. The prime-pair receiver requires a positive crossing expression. |
| [Odd-carrier Abel transfers](https://drive.google.com/file/d/1Y_T_b5YpZ9Bbil3bcAiz8qbylHak5PHw/view?usp=drivesdk) | The resonant cap and normalized receiver retain cubic, source-coverage, prefix-envelope, and terminal-margin premises. |
| [Singular-series archive](https://drive.google.com/file/d/1_HL-mpbtqpiQo0gyjIOVhin_HswckU5U/view?usp=drivesdk) | The 13/10 theorem compares explicit rational Euler-product models. Transferring it to physical prime-pair counts still requires an error bound. |

## 8. Verification and boundaries

All five modules compiled under Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with `-DwarningAsError=true`. All 125 public declarations (98 theorems and 27 definitions) passed their foundation audit, and every module passed a separate `leanchecker` replay against its imported environment. The reported foundation union is exactly `{propext, Classical.choice, Quot.sound}`. No stronger independent-kernel or fresh whole-transitive-tree replay claim is made.

The five proof sources have no prohibited complete tokens or raw substrings, including comments. The import-delta record retains the established discrete closure: no analysis, real-number, or complex-number module is introduced. Required foundation-query audit scripts are distinguished from proof modules and contain no custom declarations.

The literal whole-dependency text contract remains unfulfilled by inherited native comment occurrences and standard-toolchain sources, as documented in the earlier verification record. The new source cleanliness and successful proof audits do not erase that inherited limitation; this package is not described as a 100% whole-dependency contract pass.

The exact evidence is in `Verification/V8Verification.json` and the per-module receipts and logs. The portable `Verification/replay_v8.py` checks the pinned Lean version and new-source hashes, then recompiles and replays the additions in an existing native project. It requires the pinned Mathlib environment and the previously delivered v6/v7 overlays to be available and built. This is an additive proof package, not a duplicate distribution of those dependencies. A separate reusable compiled-project checkpoint preserves the already-restored objects without adding native source copies to this deliverable.

The supplied historical `full_MUR_success` log reports a `sorryAx` dependency. Its exact capstone body and full dependency chain have not been recovered and repaired by this continuation. The new declarations' successful foundation audits do not certify that historical declaration.

The native FTDM endpoint receiver remains available from v7. This continuation supplies stronger finite inputs to its cardinality premise. It does not complete the legacy `frameWinners`/species decoder identification or the entire OMC6/chiral invariant integration. Both endpoint chiral signs remain required. Existing frame transport, rational energy, anchor, and full-wave results retain their prior status.

## 9. Next proof target

The next quantitative target is to control the selected double-composite tail and final-source catalog slack together across a target-dependent growing schedule.

1. Extend the short-window veto envelope where the base survivor period still exceeds the whole physical row. Preserve original addresses and take minima with every stronger existing upper bound.
2. Refine the final-source catalog using the actual reciprocal cofactor interval and compatible native residue gates, proving a new upper capacity no larger than the present guarded \(K_q(M)\).
3. Establish a uniform strict comparison after combining the certified native gain with the selected-tail and capacity-slack bounds. State the anchor range and every required finite-prefix certificate explicitly.
4. Feed that proved comparison through the existing square-horizon/FTDM receiver, then discharge the remaining full invariant and historical capstone obligations.

The newly verified results complete the finite bound, constructive schedule, and exact tail-accounting stages. Uniform strict positivity remains the substantive closure problem.
