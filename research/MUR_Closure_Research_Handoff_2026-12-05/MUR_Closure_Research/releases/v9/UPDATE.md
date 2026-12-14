# MUR screened capacity and short windows — V9

**Research date: 25 November 2026, America/Phoenix.**

V9 adds four pure-discrete proof modules containing **68 public theorems and 16 public definitions**. All 84 public declarations passed foundation audits. Strict Lean 4.36.0 compilation, separate `leanchecker` replay, and a combined import check passed. The new results sharpen the final-source capacity, recover positive grouped-gain certificates when the full wheel period exceeds the physical window, and combine the earlier tail and final slack into one disjoint physical remainder.

The terminal receiver remains conditional on a strict cardinal inequality. **V9 does not prove the uniform Goldbach margin or repair the historical `full_MUR_success` declaration.** The numerical examples below are exact finite diagnostics, separate from the Lean proof evidence.

## 1. Delivered modules and evidence

All four source files are under `Goldbach/Research/PairedContinuation/` and use namespace `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`.

| Module | Lines | Public theorems | Public definitions | Main contribution |
|---|---:|---:|---:|---|
| `PhaseRestrictedFinalCapacity.lean` | 400 | 20 | 4 | Bounded prime screens on the exact final cofactor window; exact actual-failure/slack decomposition; symbolic singleton discharge |
| `ShortWindowGroupedSurvival.lean` | 455 | 22 | 10 | Partial lower-wheel corrections, stronger veto envelopes, nonregression and the native finite telescope |
| `JointScreenedObstruction.lean` | 299 | 18 | 2 | Disjoint joint excess, selected reciprocal catalog and exact budget removal by upper LPF rows |
| `JointScreenedClosureReceiver.lean` | 189 | 8 | 0 | Stronger conditional physical-pair receiver, pure PA–PA membership and native FTDM endpoint encoding |

`Verification/V9Verification.json` records the declaration inventory, source hashes, strict compile commands, log hashes, foundations, compiler objects and scope of replay. Each module also has its own receipt, foundation log and kernel log. `Verification/DeltaDiscreteImportClosure.json` records four new modules, three hash-matched predecessor/implicit boundaries and **zero new external imports** outside the inherited discrete closure.

## 2. Physical notation

Let \(E=2M\), with \(M\ge26\), and let

\[
q=\max\{p:p\text{ prime},\ p^2\le M-1\}.
\]

The upper prime supply is

\[
S(M)=\pi(2M-3)-\pi(M).
\]

Write \(L\) for the actual earlier-owner losses, \(D\) for the native promotion donors left after those losses, \(F\subseteq D\) for the actual final-source failures, and \(W\subseteq D\) for the actual successes. In this document, \(\lvert W\rvert\) counts pairs with \(3\le a<M<g\), \(a+g=2M\); the diagonal branch is separate. The existing native partitions give

\[
S=|L|+|D|=|L|+|F|+|W|.
\]

Let \(\mathcal B_M(q,Q)\) denote the native earlier grouped capacity at reflected credit bank \(Q\). Bank growth and final screening may use different prime sets; the joint-remainder identities below specialize to a common complete bank.

## 3. A sharper final-source capacity

For a finite screen \(T\), retain exactly the native prime cofactors

\[
q\le k\le\left\lfloor\frac{M-1}{q}\right\rfloor,
\qquad k\text{ prime},
\]

whose reflected address \(g=2M-qk\) lies on a native mod-12 unit rail and avoids every source in \(T\):

\[
g\bmod12\in\{1,5,7,11\},\qquad
\forall t\in T,\ t\nmid g.
\]

The catalog is empty when \(q\mid2M\). Its cardinality is \(K_{\rm phase}(M,q,T)\). This preserves the native reciprocal upper clip and ordered prime cofactor condition.

The module proves

\[
|F|\le K_{\rm phase}(M,q,T)\le\widehat K_q(M),
\]

provided every \(t\in T\) is prime and \(t\le M\). This bound on the screen is necessary for the proof: an actual upper prime donor \(g>M\) cannot equal one of the screened sources. Enlarging \(T\) decreases both the catalog and its cardinality.

At the canonical square horizon, the stronger exact identity is

\[
K_{\rm phase}(M,q,T)=|F|+|Z_T|,
\]

where \(Z_T\) is the injective image of surviving catalog cofactors whose upper reflection is composite. The generic slack \(Z_T\) retains arbitrary upper factor rank. Upper semiprimality is only derived later, after a complete common screen supplies the required roughness and native cube guard.

### Symbolic singleton discharge

The existing native singleton theorem applies when the next prime after \(q\) is \(r\) and

\[
q^2\le M-1<qr.
\]

The final prime-cofactor catalog is then exactly \(\{q\}\). V9 proves that its screened capacity is zero if a screen source divides \(2M-q^2\), or if that reflected square address fails the unit-rail condition. These are symbolic rules for all inputs satisfying their stated arithmetic hypotheses; they do not assume a favorable supply count.

Principal declarations: `phaseRestrictedFinalCapacity_le_guarded`, `canonical_phase_capacity_eq_failures_add_slack`, `canonical_phase_slack_image_at_cutoff`, `phaseRestrictedFinalCapacity_zero_of_singleton_hit` and `phaseRestrictedFinalCapacity_zero_of_singleton_off_rail`.

## 4. Positive lower bounds when a full wheel is too long

All counts in this construction use the same finite physical cofactor window, with its original starting phase. The lower and upper estimates retain that start and length as well as their displayed periods.

Let \(f\) be the full grouped phase mask. Retain only a lower-wheel subset \(L_0\subseteq L\), obtaining a larger mask \(g\). Cover the omitted lower sources \(L\setminus L_0\) by finite groups \(D_j\). V9 proves the finite correction

\[
\left[
\operatorname{Lower}(g;P_0)
-\sum_j\operatorname{Upper}(g\cap\operatorname{Hit}(D_j);P_j)
\right]_+
\le \#f.
\]

Every correction group has its own sufficient period. The theorem explicitly proves the set containment, periodicity and coverage requirements. An automatic policy retains all lower sources through a chosen cutoff and covers the omissions by singleton groups; the general API also permits grouped omissions.

The final lower estimate takes the maximum of this corrected estimate and the old full-wheel estimate. Each remaining reflected veto takes the minimum of three valid upper estimates: the full-period bound, the V8 bare short-period bound, and the new partial-wheel bound. Therefore

\[
G_{\rm V8}\le G_{\rm V9}\le F_{p,r,B}\le |D_{p,r}|.
\]

Here the last term counts the actual new reflected-LPF credit class. The left inequality is unconditional nonregression. The correctness inequalities require the proved structural source-containment, coverage and physical-row hypotheses, but no positive-margin premise. The physical connection preserves the original start phase, reciprocal upper clip, reflected proper-square onset and the actual grouped block. Earlier lower-owner cofactors retain arbitrary rank.

The aggregate theorem feeds the stronger gains directly into the native consecutive-prime schedule:

\[
\mathcal B_M(q,Q_n)+\mathcal G_{\rm V9}(n)
\le\mathcal B_M(q,Q_0).
\]

This is a bound on the actual capacity decrease. It is not a density approximation. The improved certificate may still be zero on other rows; one positive row does not control all owners or all targets.

Principal declarations: `phaseGroupedCorrectionLower_le_count`, `groupedPartialWheelBound_le_floor`, `concreteRefinedRowGain_le_shortWindow`, `concreteGrowingRefinedGain_le_shortWindow`, `concrete_growing_short_window_telescope` and `concrete_growing_singleton_short_telescope`.

## 5. One disjoint joint remainder

Let \(Q(u)\) be the complete native prime bank through \(u\), with \(q\le u\le M\). Define

\[
J_u=\left\{g:\begin{array}{l}
M<g\le2M-3,\quad g\text{ composite},\quad\operatorname{LPF}(g)>u,\\
2M-g\text{ composite},\quad5\le\operatorname{LPF}(2M-g)\le q
\end{array}\right\}.
\]

This is the selected composite excess, not the entire physical MUR obstruction. The earlier tail has lower owner strictly below \(q\); the final slack has lower owner exactly \(q\). Their images are disjoint and their union is \(J_u\). Consequently V9 proves

\[
\boxed{\mathcal B_M(q,Q(u))+K_{\rm phase}(M,q,Q(u))
=|L|+|F|+|J_u|.}
\]

Combining this with the supply partition yields the exact comparison

\[
\boxed{\mathcal B_M(q,Q(u))+K_{\rm phase}(M,q,Q(u))<S
\iff |J_u|<|W|.}
\]

This identifies all excess in the two budgets without double-counting a physical address. It does not supply an independent lower bound for \(\lvert W\rvert\).

### Exact reciprocal rows and bank removal

The native cube horizon implies that every upper composite in \(J_u\) is an ordered semiprime \(g=\ell k\). Its prime cofactor lies in

\[
\max\!\left(\ell,\left\lfloor\frac M\ell\right\rfloor+1\right)
\le k\le\left\lfloor\frac{2M-3}{\ell}\right\rfloor.
\]

The exact catalog retains the lower-reflection condition

\[
2M-\ell k\text{ composite},\qquad
5\le\operatorname{LPF}(2M-\ell k)\le q.
\]

Distinct upper LPF rows are disjoint. Thus \(\lvert J_u\rvert\) is exactly the sum of these selected cofactor counts over prime \(\ell>u\) through the upper square horizon. Dropping the lower filter gives a valid, generally weaker reciprocal prime-count upper bound.

For \(q\le u\le v\le M\), the exact joint-budget decrease is

\[
\begin{aligned}
&\mathcal B_M(q,Q(v))+K_{\rm phase}(M,q,Q(v))\\
&\quad+\sum_{\substack{\ell\text{ prime}\\u<\ell\le v\\\ell^2\le2M-3}}
\#\{\text{selected cofactors in the reciprocal row of }\ell\}\\
&=\mathcal B_M(q,Q(u))+K_{\rm phase}(M,q,Q(u)).
\end{aligned}
\]

The sum equals \(\lvert J_u\rvert-\lvert J_v\rvert\). At \(u\ge\lfloor\sqrt{2M-3}\rfloor\), \(J_u=\varnothing\). **Saturation removes all overcount; the resulting strict comparison is still exactly \(\lvert W\rvert>0\).** Saturation alone therefore does not establish a new prime pair.

Principal declarations: `canonical_joint_eq_tail_union_final_slack`, `canonical_tail_disjoint_final_slack`, `canonical_joint_budget_balance`, `canonical_joint_margin_iff`, `canonical_joint_card_eq_selected_reciprocal_sum` and `canonical_joint_budget_drop_eq_reciprocal_rows`.

## 6. Focused finite diagnostics

The two scripts in `Diagnostics/` use exact integer enumeration with Python and NumPy. Their JSON outputs are diagnostic evidence, not Lean numeral certificates. They are intentionally limited to one midpoint and one problematic short-window row.

### Final screen and joint excess at M = 2,097,153

Here \(E=4,194,306\), \(q=1447\) and the next prime is \(1451\). The final reciprocal interval is \(1447\le k\le1449\), so the sole prime cofactor is \(k=1447\). Its upper reflection is

\[
2M-q^2=2,100,497=7\cdot101\cdot2971.
\]

It passes the mod-12 unit gate but fails the screen containing \(7\). The final capacity falls from **1 to 0**. This is a final-source screen; the common global credit banks below begin at \(q=1447\), so the calculation does not revive the rejected fixed-small-bank lane.

| Actual finite quantity | Count |
|---|---:|
| Upper prime supply \(S\) | 140,336 |
| Earlier-owner losses \(\lvert L\rvert\) | 112,289 |
| Promotion donors \(\lvert D\rvert\) | 28,047 |
| Final failures \(\lvert F\rvert\) | 0 |
| Successful physical pairs \(\lvert W\rvert\) | 28,047 |

| Common cutoff \(u\) | Earlier tail | Final slack | Joint excess \(\lvert J_u\rvert\) | \(S-\mathcal B-K_{\rm phase}\) |
|---|---:|---:|---:|---:|
| 1447 | 5,785 | 0 | 5,785 | 22,262 |
| 1451 | 5,633 | 0 | 5,633 | 22,414 |
| 1601 | 2,841 | 0 | 2,841 | 25,206 |
| 1801 | 734 | 0 | 734 | 27,313 |
| 2003 | 23 | 0 | 23 | 28,024 |
| 2047 | 0 | 0 | 0 | 28,047 |

At \(u=q\), the earlier capacity is \(118,074=112,289+5,785\). The old guarded final capacity gave margin \(22,261\); screening improves it to \(22,262\). This target already had a positive exact finite canonical-bank margin. The ambient reciprocal semiprime catalog has 7,283 entries, whereas the exact selected catalog has 5,785: retaining the lower-owner filter removes 1,498 ambient entries.

The generic upper slack must allow the rank-three reflected address above. Semiprime reduction is justified only after the complete common screen reaches the canonical roughness threshold.

### Short-window row: p = 17, r = 31

Use the same \(M\), grouped block \(B=\{2,3,5,7\}\), retained lower sources through \(7\), and omission groups \(\{11\},\{13\}\).

| Quantity | Exact diagnostic value |
|---|---:|
| Physical cofactor interval | \(17\ldots123,361\) |
| Interval length | 123,345 |
| Full-wheel period | 1,861,860 |
| Partial-wheel period | 13,020 |
| V8 certificate | 0 |
| Partial base lower estimate | 540 |
| Omission upper correction | \(60+60=120\) |
| Corrected grouped lower estimate | 420 |
| Refined remaining-veto upper sum | 288 |
| V9 certificate | **132** |
| Exact grouped floor | 327 |
| Exact reflected-LPF novelty | 341 |

Thus \(0<132\le327\le341\). This is an independent lower certificate for a row capacity decrease. **The 132 must not be added again to the endpoint margin computed at common cutoff 1447:** that bank already includes source 31. It belongs in a telescope starting before that admission.

## 7. Connection to native promotion and FTDM

For any valid final screen \(T\), the strengthened terminal condition is

\[
\mathcal B_M(q,Q_n)+K_{\rm phase}(M,q,T)<S(M).
\]

The finite telescope supplies it from

\[
\mathcal B_M(q,Q_0)+K_{\rm phase}(M,q,T)
<S(M)+\mathcal G_{\rm V9}(n).
\]

The receiver proves the existence of actual primes \(a,g\) with \(a+g=2M\) and \(3\le a<M<g\). It places \(a\) in the native pure PA–PA winner carrier. For any native grid anchor \(A\ge1\), it constructs two `FTDMPrimeSource A` records with valid grid reconstruction and proves both `tdmEndpointPulse` values equal one at the certified square horizon.

V9 proves that every preceding V8 guarded-capacity/refined-gain margin remains sufficient for the stronger comparison. The coordinate and pulse result is an actual native endpoint connection. Full legacy decoder integration and the OMC6/chiral interface are separate obligations; V9 does not claim to discharge them.

## 8. Verification scope and unresolved obligations

| Item | Status |
|---|---|
| Four new source files below 800 lines, requested namespace, explicit-variable setting | Verified |
| Strict compile; all 84 public foundation queries; separate checker for each module | Passed |
| Foundation dependencies | Exactly the permitted union `{propext, Classical.choice, Quot.sound}` |
| New proof-source prohibited tokens and raw substrings, including comments | Zero matches |
| New continuous import/carrier checks | Zero matches; import delta inherits the existing discrete closure |
| Combined import compatibility | Passed |
| Frozen native and V6–V8 source rebuild or re-audit | Not repeated; predecessor evidence is explicitly inherited |
| Numeral values in the two diagnostics | Exact finite computations; not newly proved numeral theorems in Lean |
| Uniform strict surplus over all remaining targets | Open |
| Full OMC6/chiral and legacy demodulator integration | Open |
| Historical `full_MUR_success` / reported `sorryAx` chain | Unrepaired; no retroactive certification |
| Literal ban across all transitive native/toolchain text | Not satisfied; inherited native comments and toolchain occurrences remain recorded |

The successful proof checks must not be described as satisfaction of the literal whole-dependency text contract. Required foundation-query files are separated from proof sources; they introduce no custom logical assumptions. The package contains no duplicate native kernel, PDF archive, Lean distribution, Mathlib tree or predecessor object files.

The existing first-owner and native carrier definitions were used without replacing the all-rank lower ownership ledger. No chiral product was canceled. The older ratchet, factorial/K-orial/squarorial and growing-wave results remain in their dated records; this continuation does not provide a new combined theorem for all eight project invariants.

## 9. Next substantive target

The next step is an arithmetic supplier for a specified growing policy, rather than another conditional receiver. Choose explicit functions for the schedule length, grouped block, retained lower cutoff and final screen, then derive independent bounds

\[
\mathcal B(Q_0)\le\overline B_0,\qquad
K_{\rm phase}(T)\le\overline K_T,\qquad
\underline S\le S,\qquad
\underline G\le\mathcal G_{\rm V9}.
\]

The decisive obligation is to **prove**

\[
\boxed{\overline B_0(M)+\overline K_T(M)+1
\le\underline S(M)+\underline G(M)}
\]

on an explicit anchor range and its proposed continuation.

A focused supporting sequence is:

1. Derive collision-aware local-factor formulas for the partial-wheel period masses already used in V9. Lower and reflected forbidden residues coincide when the source divides \(2M\); count distinct prohibited residues, not nominal exclusions.
2. Derive a product-difference formula for a grouped omission union, preserving its phase and physical clips. Keep resonant sources and the ordering of outer/admitted primes explicit.
3. Select a target-dependent policy and bound the total omission and remaining-veto penalties across all actual earlier owners. A fixed retained wheel and the isolated positive row do not supply this estimate.
4. Use the project's anchor/coset bisection to prove the displayed strict block surplus and its continuation, then apply the already checked physical/FTDM receiver.

The count identities alone do not prove this inequality. Increasing a common bank to the full upper horizon removes the error term, but leaves the independent success-existence obligation unchanged. This distinction is preserved in the ledger and verification JSON.
