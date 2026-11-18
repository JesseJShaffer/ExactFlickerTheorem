# Batch 118 — Exact Boundary-Bit CRT Dispersion and Adaptive Physical Tail Certificates

**Project:** 5UP-MUR-Space · Strong Goldbach · Tracks A/B/C/BC/F · continuation of B101–B117.  
**Checkpoint date:** 2026-10-16 America/Phoenix (UTC evidence recorded separately).  
**Evidence classes:** UNIVERSAL—TO INFINITY · UNIVERSAL CONDITIONAL—TO INFINITY · FINITE CERTIFICATE · SOURCE CUSTODY · LEAN HANDOFF.  
**Preservation:** Existing LedgerLog, KernelReview, B116/B117, and Lean source files are read-only; B118 produces new versioned files.  
**Lean status:** B118 theorem handoff is **proposed**. The accepted V71 C10 stage has its own separate host receipts. No B118 host Lean compilation is claimed.

## 1. Goal, operation and mathematical domain

The long-term target is an unconditional Goldbach pair witness for every even E≥4, through an independently established all-even strict capacity inequality and Lean confirmation. B118 advances the **finite exact residual CRT placement bound**, not an assertion that the all-even inequality has already been proved.

Fix even E≥6. Let M=E/2, z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={s prime:z<s≤H}. The B116/B117 transposed generic owner count has integer short-owner candidates z<q≤H and odd multipliers q<r≤H; an external long owner is s∈Q, s∤E, s∤q with t=(E−qr)/s>H. The fully supported generic count retains only prime q; the partial sieve envelope includes composite q and credits exact prime-factor species.

B117 defines an uncredited composite population C(E;v,b,c), consisting of the v-rough short-owner candidates whose square, mixed-semiprime, or selected 3-prime-factor species has not already received a disjoint credit. The current B118 theorem applies to this finite population and, independently, to every individual physical CRT interval satisfying its displayed hypotheses.

## 2. Main universal theorem: exact boundary-bit occupancy

For each nonresonant pair (q,s), put C=E−s(H+1). If C≤0, there are no admissible roots. Otherwise put

- R=min(H,floor(C/q)) and L=R−q; if R≤q the owner contribution is zero.
- m=2s and β the unique odd residue modulo m satisfying qβ≡E (mod s), defined because gcd(q,s)=1.
- L=km+h, 0≤h<m, and γ=(β−q−1) mod m.

Then

\[\boxed{N_{q,s}=\left\lfloor\frac{R-\beta}{m}\right\rfloor-\left\lfloor\frac{q-\beta}{m}\right\rfloor=k+\mathbf1_{\gamma<h}.}\]

Proof: every complete block of m consecutive integers contributes exactly one root. The h residual integers starting at q+km+1 contain the odd root precisely when its residue offset γ is less than h. This retains signed endpoints and the empty-interval branch.

The exact phase-free loss is one Boolean bit:

\[\boxed{\left\lceil\frac{L}{m}\right\rceil-N_{q,s}=\mathbf1_{h>0\ \land\ \gamma\ge h}.}\]

Hence the aggregate discrepancy between a phase-free ceiling and exact occupancy is the **integer count of missed partial-wheel placements**, never an assumed density correction.

## 3. Hybrid finite-phase certificate and stopping rule

For the uncredited composite q species, let J(E;v,b,c) denote the finite set of eligible generic (q,s) phases. Select any S⊆J whose roots are evaluated exactly; retain the conservative phase-free ceiling for the other phases. Define

\[U_{118}^{\rm tail}(S)=\sum_{j\in S}N_j+\sum_{j\in J\setminus S}\left\lceil\frac{L_j}{m_j}\right\rceil.\]

Universally,

\[\boxed{\sum_{j\in J}N_j\le U_{118}^{\rm tail}(S)\le U_{118}^{\rm tail}(\varnothing),}\]

and U(S) is monotone nonincreasing as S grows. The exact slack U(S)−Σ_J N counts the missed partial phases in J\\S. Under the inherited B117 capacity identity and its full geometric/exceptional/compensation hypotheses, replacing the residual upper bound by U(S) yields a valid, never weaker *conditional* strict Goldbach capacity certificate. This does not import an unproved carrier floor.

**Certified early-stop algorithm:** order the finite phases by (s,q) or another fixed deterministic rule. Start with the phase-free residual ceiling. Replace a selected phase's ceiling by its exact 0/1-boundary count, decrement the upper bound by that phase's proven slack, and stop when the inherited strict margin becomes ≥1. If no such stop occurs, the procedure returns the full exact residual population after exhausting the finite J. Termination is finite for each fixed E; a globally successful strict margin is not asserted by termination alone.

## 4. Independent raw odd-carrier arithmetic bridge

The unsieved odd half-carrier A_E={a odd:z<a≤M}, when z≤M, has exact cardinal

\[\boxed{|A_E|=\left\lfloor\frac{M+1}{2}\right\rfloor-\left\lfloor\frac{z+1}{2}\right\rfloor.}\]

For a fixed cubic cutoff z(E+4)=z(E), |A_(E+4)|−|A_E|=1. These are universal **unsieved-carrier** statements, not independent lower floors for the native C10/C11 Q* or J populations. Any native Raw/Q*/J bridge must prove exact injections and preserve prime-self cases.

## 5. Finite audit results

The following margins use the inherited *external-only* baseline and are not Lean host results:

| Even E | u | v | b | c | Residual phase slots | Phase-free cap | Exact residual | Phase-free margin | Exact margin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 0 | 73 | 29 | 125 | 138 | 76 | -50 | +12 |
| 100,000 | 5 | 2 | 73 | 29 | 155 | 183 | 95 | +289 | +377 |
| 1,000,000 | 9 | 3 | 73 | 29 | 112 | 129 | 53 | +1774 | +1850 |
| 2,000,000 | 11 | 3 | 73 | 29 | 319 | 412 | 237 | +2856 | +3031 |
| 5,000,000 | 12 | 3 | 73 | 29 | 1234 | 1682 | 967 | +3762 | +4477 |
| 10,000,000 | 14 | 3 | 73 | 29 | 3209 | 4565 | 2696 | +5595 | +7464 |
| 56,000,002 | 29 | 7 | 73 | 29 | 266 | 279 | 107 | +100 | +272 |

For E=56,000,002 at u=29,v=7,b=73,c=29, 266 eligible phase slots contribute 14 complete cycles and 93 boundary hits, hence 107 exact placements. The phase-free cap is 279. Evaluating the first 63 phases (ascending s, then q) gives cap 247 and margin +132; first 127 gives cap 207 and margin +172; all 266 give cap 107 and margin +272. With no evaluated phases the margin is already +100.

For E=10,000, the phase-free upper bound 138 gives margin −50, while the full exact residual 76 gives +12. The **first 110 of 125 ascending-(s,q) phases** suffice to lower the bound to 87 and obtain margin **+1**. This is a finite constructive early-stop certificate.

The independent divisor-first oracle checked 44 residual q-owner weights over seven targets with **2,870,188** explicit integer-factor divisor trials, without modular inverses or signed floors. Independently, every even E=6,8,…,2000 was checked: **998 targets** and **35,707 literal (E,q,s) interval comparisons** between the direct odd-r scan and the integer boundary-bit formula, all passed. The mixed exact/phasefree ledger contains 63 verified configurations.

## 6. LedgerLog and parallel Lean research status

- **V71 C10 ProofFix1:** the October 16 daily LedgerLog host acceptance records 168/168 permitted-foundation core and four consumer theorem reports, 15 source files and 19 successful stages, staged with installed=false. [Host acceptance / C11 plan](https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view).
- **V71 C11:** the latest daily ledger describes Raw carrier lower floor, resonant SS remainder cap and native J credit lower floor as **planned**, not accepted. No C11 host receipt was visible in the checked daily folder at package preparation.
- **Track F ESR6:** [registered and accepted](https://drive.google.com/file/d/1prcN5N0Sc3C1p4FSvZ1mNpFqO_XvExVh/view); signed finite-population gain/loss and guarded continuance available as separate installed Lean interfaces.
- **Track A source reviews:** [S02-08C1 exact prefix](https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view), [08C2 secant/inverse](https://drive.google.com/file/d/10KmaEnGEcU2O0pjrTwLMNCe4pdpDkRJK/view), [08C3 MUR product](https://drive.google.com/file/d/1VOKc9pvNMhPtIjOpnyI9ebuPip097Y6q/view), and **new** [08C4 physical-capacity closure review](https://drive.google.com/file/d/1XKTjQwMN0-NqXJoTJpF6_AXo7unONAGV/view). The newest 08C4 review verifies byte-identical V67/V69/V70 source copies and identifies exact partition credits and conditional capacity-to-Goldbach interfaces. Its review **did not rerun Lean**. This is independent from C10 host acceptance.
- **Prior V67 FIX5 repair and LedgerLog2 V49–V60:** preserve their historical status until a new host receipt establishes a changed acceptance state. Do not confuse source verification with compilation.

## 7. Original 50 findings and theorem classifications

### PR-118-001 — CRT inverse residue

**UNIVERSAL—TO INFINITY** · For s an odd prime with gcd(q,s)=1, q r≡E (mod s) has exactly one residue r (mod s).

*Reason / evidence:* Multiplication by q is a bijection in ZMod s.

### PR-118-002 — Unique odd lift

**UNIVERSAL—TO INFINITY** · Exactly one of a and a+s is odd for every residue representative 0≤a<s.

*Reason / evidence:* s is odd, so adding s reverses parity.

### PR-118-003 — Odd phase period

**UNIVERSAL—TO INFINITY** · Odd solutions of q r≡E (mod s) occupy one residue β modulo 2s.

*Reason / evidence:* Use the unique odd lift and CRT for coprime moduli s and 2.

### PR-118-004 — Physical upper endpoint

**UNIVERSAL—TO INFINITY** · For q>0, s>0, t=(E−qr)/s>H forces r≤floor((E−s(H+1))/q).

*Reason / evidence:* Integers satisfy t≥H+1; rearrange the inequality.

### PR-118-005 — Physical clipped interval

**UNIVERSAL—TO INFINITY** · Admissible odd multiplier r in the external generic branch lies in q<r≤R=min(H,floor((E−s(H+1))/q)).

*Reason / evidence:* Combine short-owner ordering q<r≤H and the long-cofactor inequality.

### PR-118-006 — Empty physical interval

**UNIVERSAL—TO INFINITY** · If E−s(H+1)≤0 or R≤q, the physical CRT multiplier count is zero.

*Reason / evidence:* The interval (q,R] is empty.

### PR-118-007 — Exact signed-floor CRT count

**UNIVERSAL—TO INFINITY** · On q<r≤R, the odd residue β modulo m=2s has count floor((R−β)/m)−floor((q−β)/m).

*Reason / evidence:* Subtract the arithmetic progression prefix counts in the two closed upper prefixes.

### PR-118-008 — Euclidean length split

**UNIVERSAL—TO INFINITY** · For L=R−q>0, there are unique k,h with L=km+h and 0≤h<m.

*Reason / evidence:* Euclidean division for positive modulus m.

### PR-118-009 — Positive boundary offset

**UNIVERSAL—TO INFINITY** · γ=(β−q−1) mod m is an integer in [0,m−1].

*Reason / evidence:* Definition of canonical Euclidean remainder.

### PR-118-010 — Complete-wheel occupancy

**UNIVERSAL—TO INFINITY** · Every block of m consecutive integers contains one member of residue β modulo m.

*Reason / evidence:* Residue classes partition each length-m block bijectively.

### PR-118-011 — Boundary-bit occupancy

**UNIVERSAL—TO INFINITY** · The last h positions in the length-L interval contain the root if and only if γ<h.

*Reason / evidence:* Index positions from r=q+1 through q+h; the first root offset is γ.

### PR-118-012 — Exact integer phase decomposition

**UNIVERSAL—TO INFINITY** · For L>0, N(q,s)=k+1[γ<h].

*Reason / evidence:* Partition (q,R] into k complete m-blocks plus the residual h-block.

### PR-118-013 — Nonnegative CRT count

**UNIVERSAL—TO INFINITY** · N(q,s) is an integer ≥0.

*Reason / evidence:* k≥0 and the boundary indicator is Boolean.

### PR-118-014 — Cycle count lower bound

**UNIVERSAL—TO INFINITY** · k≤N(q,s).

*Reason / evidence:* Boundary indicator is nonnegative.

### PR-118-015 — Phase-free cycle upper bound

**UNIVERSAL—TO INFINITY** · N(q,s)≤k+1[h>0]=ceil(L/m).

*Reason / evidence:* At most one root can lie in the nonempty partial block.

### PR-118-016 — Boundary ceiling equality

**UNIVERSAL—TO INFINITY** · ceil(L/m)=k+1[h>0].

*Reason / evidence:* Euclidean division and 0≤h<m.

### PR-118-017 — Exact binary phase slack

**UNIVERSAL—TO INFINITY** · ceil(L/m)−N(q,s)=1[h>0 and γ≥h].

*Reason / evidence:* Subtract the two Boolean indicators for the residual block.

### PR-118-018 — One-bit defect bound

**UNIVERSAL—TO INFINITY** · Each local phase-free slack is either zero or one.

*Reason / evidence:* Previous exact slack indicator.

### PR-118-019 — Aggregate complete-cycle identity

**UNIVERSAL—TO INFINITY** · For any finite eligible phase set J, Σ_J N=Σ_J k+Σ_J 1[γ<h].

*Reason / evidence:* Finite summation of the local exact identity.

### PR-118-020 — Aggregate phase-free slack identity

**UNIVERSAL—TO INFINITY** · For J, Σ_J ceil(L/m)−Σ_J N equals the number of partial-wheel misses.

*Reason / evidence:* Sum the nonnegative local binary slack identity.

### PR-118-021 — Aggregate phase-free ceiling

**UNIVERSAL—TO INFINITY** · Σ_J N≤Σ_J ceil(L/m).

*Reason / evidence:* Termwise nonnegative local slack.

### PR-118-022 — Hybrid phase-subset ceiling

**UNIVERSAL—TO INFINITY** · For any S⊆J, U(S)=Σ_(j∈S) N_j+Σ_(j∈J\S) ceil(L_j/m_j) bounds Σ_J N_j from above.

*Reason / evidence:* Separate the exact-evaluated phases and individually majorize the remainder.

### PR-118-023 — Hybrid end values

**UNIVERSAL—TO INFINITY** · U(∅)=Σ_J ceil(L/m) and U(J)=Σ_J N.

*Reason / evidence:* Substitute the empty and full phase subsets.

### PR-118-024 — Hybrid monotonicity

**UNIVERSAL—TO INFINITY** · If S⊆T⊆J, then U(T)≤U(S).

*Reason / evidence:* Every newly exact-evaluated phase replaces a valid ceiling by its no-larger exact count.

### PR-118-025 — Hybrid improvement budget

**UNIVERSAL—TO INFINITY** · U(S)−Σ_J N is exactly the count of missed partial-wheel phases in J\S.

*Reason / evidence:* Restrict the binary slack identity to unevaluated phases.

### PR-118-026 — Prefix monotonicity

**UNIVERSAL—TO INFINITY** · Enumerating phases in any fixed order, each additional exact phase weakly decreases U and weakly increases the certified margin.

*Reason / evidence:* A nested phase sequence is a nested-subset application of hybrid monotonicity.

### PR-118-027 — Sound early-stop certificate

**UNIVERSAL—TO INFINITY** · If an inherited strict positive-capacity calculation uses U(S) and yields margin≥1, further phase enumeration is unnecessary for that target.

*Reason / evidence:* U(S) majorizes the residual, so the conditional positive-capacity implication is already satisfied.

### PR-118-028 — Residual weighted interface

**UNIVERSAL—TO INFINITY** · For the B117 uncredited composite short-owner set C(E;v,b,c), residual weight is Σ_(q∈C)Σ_(s eligible) N(q,s).

*Reason / evidence:* This is the B116 owner-weight definition restricted to the uncredited disjoint species.

### PR-118-029 — Hybrid refinement of B117 tail

**UNIVERSAL—TO INFINITY** · Replacing the B117 residual phase-free ceiling with U(S) yields no greater residual cap and the same inherited external-owner lower margin.

*Reason / evidence:* Use the local upper bound and inherited signed compensation identity; no change to native endpoint filters.

### PR-118-030 — Arithmetic physical odd carrier

**UNIVERSAL—TO INFINITY** · For z≤M=E/2, the number of odd integers a with z<a≤M is floor((M+1)/2)−floor((z+1)/2).

*Reason / evidence:* Subtract odd-prefix counts in [1,M] and [1,z].

### PR-118-031 — Fixed-cutoff four-step carrier advance

**UNIVERSAL—TO INFINITY** · For even E with z(E+4)=z(E), the unsieved odd half-carrier increases by exactly one position when E grows to E+4.

*Reason / evidence:* M increases by two and odd-prefix count gains exactly one; cutoff subtraction unchanged.

### PR-118-032 — Phase-density defect is signed

**UNIVERSAL—TO INFINITY** · N−L/m equals 1[γ<h]−h/m and lies strictly between −1 and 1.

*Reason / evidence:* Insert L=km+h in the exact boundary-bit equation.

### PR-118-033 — No mean sign inference

**UNIVERSAL—TO INFINITY** · Without extra hypotheses the signed phase defect may be positive, zero, or negative.

*Reason / evidence:* The formula has variable γ and h; choices with hits and misses exhibit both signs.

### PR-118-034 — Explicit small-period finite oracle

**UNIVERSAL—TO INFINITY** · For bounded H, each β and γ is computable by finite modular arithmetic without a period-sized array.

*Reason / evidence:* Invert q modulo s and use Euclidean arithmetic with m=2s.

### PR-118-035 — Bounded-computation arithmetic proof interface

**UNIVERSAL—TO INFINITY** · A certificate recording q,s,R,β,k,h,γ and bit can be checked by integer modular and inequality arithmetic alone.

*Reason / evidence:* Check congruence, odd parity, Euclidean division, γ and Boolean order; then use the exact phase theorem.

### PR-118-036 — Phase decomposition stable under full-block extension

**UNIVERSAL—TO INFINITY** · With fixed q,s,β and lower endpoint, extending the upper endpoint by a multiple j*m adds exactly j roots.

*Reason / evidence:* Every new complete wheel block contributes precisely one root, provided the comparison is an interval-arithmetic extension.

### PR-118-037 — Conditionally positive half-carrier

**UNIVERSAL CONDITIONAL—TO INFINITY** · Under B117 inherited compensated-capacity premises, L2−K−[generic cap from exact credited species plus hybrid residual]+F−R+Cext>0 implies G(E)>0.

*Reason / evidence:* B117 supplies the universal conditional certificate; the hybrid residual is a valid smaller or equal upper bound.

### PR-118-038 — Conditional all-target closure interface

**UNIVERSAL CONDITIONAL—TO INFINITY** · If specified cutoffs/frontiers, independently proved lower floors, upper envelopes, and hybrid phase choices satisfy the strict positive margin for every even E≥E0, then all those targets have a prime-pair witness.

*Reason / evidence:* Universal specialization of the capacity implication; finite complements must be checked separately.

### PR-118-039 — Seven selected stress targets

**FINITE CERTIFICATE** · All seven inherited B117 large even targets were re-audited with the exact binary decomposition.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-040 — Forty-four residual short owners

**FINITE CERTIFICATE** · The selected B117 frontiers yield 44 active residual q-owner records, with independent exact q-weight comparisons.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-041 — Literal divisor oracle

**FINITE CERTIFICATE** · A divisor-based independent algorithm performed 2,870,188 integer divisor trials and matched all 44 residual q-owner weights.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-042 — Small exhaustive target coverage

**FINITE CERTIFICATE** · All 998 even E from 6 through 2000 passed direct integer CRT phase-versus-boundary-bit comparison.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-043 — Small exact phase comparisons

**FINITE CERTIFICATE** · 35,707 independent (E,q,s) phase cases matched exact direct r enumeration.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-044 — Six immediate phase-free certificates

**FINITE CERTIFICATE** · The phase-free residual ceiling gives positive margin for six of the seven selected large targets.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-045 — 56-million exact wheels

**FINITE CERTIFICATE** · At E=56,000,002, 266 residual phase slots contain 14 full cycles and 93 boundary hits, totaling 107 placements.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-046 — 10,000 early-stop certificate

**FINITE CERTIFICATE** · At E=10,000, the first 110 of 125 ascending-s phases suffice for a margin +1; the full exact margin is +12.

*Reason / evidence:* Reproducible B118 primary and independent oracle CSV/JSON evidence; only the stated bounded domain is certified.

### PR-118-047 — Immutable parent chain

**SOURCE CUSTODY** · The B116/B117 sources were read-only, B118 scripts and outputs are new and versioned.

*Reason / evidence:* Source metadata or explicitly proposed formalization scope.

### PR-118-048 — Source hash registry

**SOURCE CUSTODY** · All included scripts, evidence CSVs and report drafts receive SHA-256 hashes in the reproducibility registry.

*Reason / evidence:* Source metadata or explicitly proposed formalization scope.

### PR-118-049 — Lean proposed status

**LEAN HANDOFF** · B118 Lean theorem targets are proposed handoff specifications; no host Lean build or new axiom audit was run.

*Reason / evidence:* Source metadata or explicitly proposed formalization scope.

### PR-118-050 — Strict-global-gap remains an objective

**LEAN HANDOFF** · The B118 identities do not assert an all-even positive margin; C11 independent native floors and a global discrepancy estimate remain closure gates.

*Reason / evidence:* Source metadata or explicitly proposed formalization scope.

## 8. Closure gates and Batch 119 handoff

1. **Uniform missed-partial-phase count:** obtain a non-enumerative lower bound on the aggregate missed wheel-boundary bits across the actual moving physical CRT phases (or an equivalent rigorous upper bound on aggregate CRT occupancy). Raw equidistribution heuristics are not sufficient.
2. **Constructive frontiers:** select target-only u(E),v(E),b(E),c(E) and a bounded phase subset S(E) with an explicit analytic U_max(E), rather than requiring complete factor/prime enumeration.
3. **Native arithmetic bridge:** reconcile the exact B118 generic-owner placements and physical odd half-carrier with C10 placed residues, C11 Raw/Q*/J floors and upper/lower same-prime exceptions. Formalize injections/inequalities instead of asserting equality of different populations.
4. **Independent floors and strict margin:** prove all-target lower carrier/credit floors and a strict L_min>U_max beyond explicit E0, plus finite complement and E=4.
5. **Lean acceptance:** stage B118 lemma implementations in a separate module after the accepted V71 chain and require host builds, complete axiom rosters, importing consumer proof checks and protected-source hashes. **No final Goldbach proof is claimed at this checkpoint.**

## 9. Reproducibility and source custody

Included source scripts: `b118_phase_hybrid.py`, `b118_independent_divisor_oracle.py`, `b118_small_phase_oracle.py`, `b118_prefix_10000.py`, `b118_prefix_stop.py`, and this document builder. Audit ledgers, predecessor snapshots, theorem findings JSON, hash registry, and run outputs are packaged read-only with this version. Preserve the earlier B101–B117 files and C10 acceptance receipts unchanged.
