# Batch 015 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md` — Batch 015
**Source dates:** 2026-09-23 through 2026-09-25
**Extraction date:** 2026-10-13
**Evidence convention:** Elementary arithmetic derivations are stated for their displayed domains; finite numerical results carry their specified finite populations; Lean compilation and theorem declarations are attributed to the source-reported checkpoint and named build.

## Source register

| Source | LedgerLog file | Type | Manifest bytes |
|---|---|---|---:|
| S01 | [`5UP_Shield_AntiShield_PostMerge_Conversation_Checkpoint_2026-09-23.md`](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view) | MD | 16,417 |
| S02 | [`5UP_AntiShield_Independent_CRT_FirstMoment_Derivation_2026-09-23.md`](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view) | MD | 9,382 |
| S03 | [`5UP_PostMerge_Review_AntiShield_Lean_Path_2026-09-23.md`](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view) | MD | 15,041 |
| S04 | [`5UP_Lean_Path_Rigor_Checked_Rev2_2026-09-24.md`](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view) | MD | 17,001 |
| S05 | [`5UP_Lean_Path_Updated_2026-09-24.md`](https://drive.google.com/file/d/10IrvcumwB9CPnl8pq_WJacf3mhtPkgQC/view) | MD | 11,188 |
| S06 | [`5UP_Shield_Hole_PostMerge_Checkpoint_2026-09-24.md`](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view) | MD | 13,638 |
| S07 | [`5UP_TrackB_Revised_Lean_Path_Nested_Anchors_2026-09-25.md`](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view) | MD | 7,017 |
| S08 | [`5UP_Nested_Anchor_Counter_Exponent_Phase_IDEA_2026-09-25.json`](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view) | JSON | 8,164 |
| S09 | [`5UP_Nested_Anchor_Counter_Exponent_Phase_System_2026-09-25.md`](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view) | MD | 15,835 |
| S10 | [`5UP_TrackB_Phase_Compatibility_IDEA_2026-09-25.json`](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view) | JSON | 8,101 |
| S11 | [`5UP_Math_Ideas_2026-09-25_OwnerCutoff_SquareGap.json`](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view) | JSON | 6,628 |
| S12 | [`5UP_TrackB_Phase_Compatibility_Checkpoint_2026-09-25.md`](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view) | MD | 20,761 |

## Verification and notation

- **Physical:** \(E=2M\), \(R\) is a midpoint-parity-valid offset, and \((x,y)=(M-R,M+R)\).
- **Stage:** \(q,p,r\) indicate prime modulus/owner labels according to the stated local scope; \(N,c\) indicate cutoff parameters.
- **Shield:** Target prime divisor phase, prime-source exclusion, and exponent valuation are typed separately from the complete all-blocked countercase.
- **Anti-Shield:** \(C\) is base survivors, \(L\) is distinct conditional tail losses, and \(F\) is final survivors in Section C. In Sections F–G, \(\mathcal R_{M,N}\) is the physical canonical CRT ray, \(\mathcal S_{M,N}\) is admissible tail slots, and \(\mathcal S^{\mathrm{phase}}_{M,N}\) is their phase-compatible subpopulation.
- **Arithmetic levels:** “Source-reported Lean theorem” identifies declarations and compilation evidence as recorded in the September 23–25 source files; “Arithmetic derivation” denotes a mathematical implication justified in the record; “Finite exact arithmetic” denotes the specified checked instance.

## Numbered verified records


### A. Physical candidate geometry and local Shield phases

#### PR-015-001 — Complementary midpoint pair
**Identity/result.** \(x=M-R,\ y=M+R,\ x+y=2M\).
**Scope.** Integer midpoint \(M\) and physically admitted offset \(R\).
**Evidence.** Adding the two endpoint coordinates cancels the offset.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view), [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-002 — Physical parity range
**Identity/result.** \(0\le R\le M-3\), with \(R\bmod2\ne M\bmod2\).
**Scope.** Physical \(\operatorname{midpointParitySpace}(M)\), \(M\ge3\).
**Evidence.** The source-defined parity restriction yields odd endpoints at least 3.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-003 — Lower raw offset ray
**Identity/result.** \(q\mid(M-R)\iff R\equiv M\pmod q\).
**Scope.** Positive integer modulus \(q\).
**Evidence.** Subtracting \(M\) and changing signs preserves congruence.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-004 — Upper raw offset ray
**Identity/result.** \(q\mid(M+R)\iff R\equiv -M\pmod q\).
**Scope.** Positive integer modulus \(q\).
**Evidence.** The upper-endpoint divisibility relation has a reverse residue class.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-005 — Ray collision criterion
**Identity/result.** \(M\equiv-M\pmod q\iff q\mid2M\).
**Scope.** Positive integer modulus \(q\).
**Evidence.** Equality of the two ray representatives is equivalent to divisibility of their difference.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-006 — Odd-prime collision simplification
**Identity/result.** \(q\mid2M\iff q\mid M\), for odd prime \(q\).
**Scope.** Odd prime \(q\).
**Evidence.** Coprimality of \(q\) with 2 cancels the factor 2.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-007 — Target Shield forbidden-class count
**Identity/result.** \(E\equiv0\pmod q\Rightarrow |\{0,E\bmod q\}|=1\), leaving \(q-1\) raw classes.
**Scope.** Odd prime \(q\), integer target \(E\), raw two-endpoint divisibility.
**Evidence.** Both forbidden residues coincide at zero target phase.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-008 — Local Anti-Shield forbidden-class count
**Identity/result.** \(E\not\equiv0\pmod q\Rightarrow |\{0,E\bmod q\}|=2\), leaving \(q-2\) raw classes.
**Scope.** Odd prime \(q\), integer target \(E\), raw two-endpoint divisibility.
**Evidence.** The zero and target residues are distinct.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-009 — Shield exclusion for distinct prime source
**Identity/result.** \(q\mid E\land \operatorname{Prime}(p)\land p\ne q\Rightarrow q\nmid(E-p)\).
**Scope.** Prime \(p,q\); integer target \(E\ge p\).
**Evidence.** A common divisor of \(E\) and \(E-p\) divides their difference \(p\); prime divisibility forces \(p=q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-010 — Self-source divisibility equivalence
**Identity/result.** \(q\mid E\land\operatorname{Prime}(p)\Rightarrow [q\mid(E-p)\iff p=q]\).
**Scope.** Prime \(p,q\); integer target \(E\ge p\).
**Evidence.** The forward implication uses prime divisibility; the reverse implication uses \(q\mid E\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-011 — Prime diagonal terminal entry
**Identity/result.** \(E=2q,\ p=q\Rightarrow E-p=q\) is prime.
**Scope.** Prime \(q\).
**Evidence.** The complementary endpoint equals its modulus and has quotient–remainder coordinate \((1,0)\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-012 — Proper obstruction criterion
**Identity/result.** \(q\mid x\land1<q<x\) is a proper divisor of \(x\).
**Scope.** Endpoint \(x\ge2\), prime \(q\).
**Evidence.** A strict divisor smaller than its endpoint certifies compositeness.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-013 — Parity-restricted ray return
**Identity/result.** \(R\equiv a\pmod q\) and \(R\equiv c\pmod2\) determine one class modulo \(2q\).
**Scope.** Odd prime \(q\), fixed parity \(c\).
**Evidence.** CRT on coprime moduli 2 and \(q\) gives period \(2q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-014 — Shield square-cutoff owner exclusion
**Identity/result.** \(q\mid E,\ p\ne q,\ \operatorname{Prime}(p)\Rightarrow q\notin O_E(p)\).
**Scope.** \(O_E(p)\) contains proper prime complement divisors through \(\lfloor\sqrt{E-p}
floor\).
**Evidence.** The Shield exclusion implies the divisor test fails at \(q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-015 — Shield-hole composite least-factor threshold
**Identity/result.** \((\forall q\le P,\ \operatorname{Prime}(q)\Rightarrow q\mid E)\land\operatorname{Prime}(p)\land p>P\land y=E-p\land\operatorname{Composite}(y)\Rightarrow\operatorname{lpf}(y)\ge P^{+}\).
**Scope.** The quantified q range is prime; P^{+} is the first prime strictly greater than P; y>=4.
**Evidence.** Every prime divisor q<=P is a target Shield prime and distinct from p, so it is excluded from the complement; its least prime divisor lies above P.
**Evidence class.** Arithmetic derivation.
**Sources.** [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-016 — Conditional Shield-hole prime forcing
**Identity/result.** \((\forall q\le P,\operatorname{Prime}(q)\Rightarrow q\mid E)\land\operatorname{Prime}(p)\land P<p\le E/2\land y=E-p\ge2\land y<(P^{+})^2\Rightarrow\operatorname{Prime}(y)\).
**Scope.** Even target E>=6, prime source p, cutoff P, next prime P^{+}.
**Evidence.** A composite y would factor into two integers each at least its least prime factor P^{+}, giving y>=(P^{+})^2.
**Evidence class.** Arithmetic derivation.
**Sources.** [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).


### B. Full modular signatures, primorial phases, and first ownership

#### PR-015-017 — Quotient–remainder representation
**Identity/result.** \(n=dQ_d(n)+R_d(n),\quad 0\le R_d(n)<d\).
**Scope.** Integer \(n\ge0\), positive modulus \(d\).
**Evidence.** Euclidean division supplies a unique quotient and remainder.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-018 — Complement remainder transport
**Identity/result.** \(R_d(E-x)=(R_d(E)-R_d(x))\bmod d\).
**Scope.** Integers \(E\ge x\ge0\), positive \(d\); modular subtraction interpreted in integers.
**Evidence.** Reduce \(E-x\) modulo the same modulus.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view).

#### PR-015-019 — Complement quotient borrow
**Identity/result.** \(Q_d(E-x)=Q_d(E)-Q_d(x)-\mathbf1_{R_d(E)<R_d(x)}\).
**Scope.** Integers \(E\ge x\ge0\), positive \(d\).
**Evidence.** Subtract Euclidean decompositions; a negative remainder difference borrows one modulus.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view).

#### PR-015-020 — First proper complement collision
**Identity/result.** \(\lambda_E(p)=\min\{d:2\le d\le\lfloor\sqrt{E-p}\rfloor,\ R_d(E)=R_d(p)\}\).
**Scope.** Prime source \(p\), composite complement \(E-p\ge4\).
**Evidence.** The modular equality is equivalent to \(d\mid(E-p)\); the least qualifying divisor is the least prime factor.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-021 — First-collision owner equals LPF
**Identity/result.** \(\lambda_E(p)=\operatorname{lpf}(E-p)\).
**Scope.** Prime \(p\), composite \(E-p\).
**Evidence.** Every composite has a prime divisor at most its square root; least divisors are prime.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-022 — Source-only countercase owner assignment
**Identity/result.** \(\forall p\in P_E:\ O_E(p)\ne\varnothing\) assigns a proper complement owner to every eligible prime source.
**Scope.** \(P_E=\{p\text{ prime}:2\le p\le E/2\}\); the selected oriented source population is retained.
**Evidence.** This is the source-defined exact saturated-owner predicate, expressed through proper prime divisibility.
**Evidence class.** Defined conditional state.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-023 — Finite owner-map cycle at target 68
**Identity/result.** \(68-3=65=5\cdot13,\quad68-5=63=3\cdot21\); hence \(T_{68}(3)=5,\ T_{68}(5)=3\).
**Scope.** Finite target \(E=68\), sources 3 and 5.
**Evidence.** The least prime factors are 5 and 3 respectively, giving a directed two-cycle.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-024 — Primorial reset with shift
**Identity/result.** \(q\mid A_n\Rightarrow mA_n+\Delta\equiv\Delta\pmod q\).
**Scope.** Indexed primorial \(A_n\), integer \(m\ge1\), shift \(\Delta\), base prime \(q\mid A_n\).
**Evidence.** The multiple \(mA_n\) is zero modulo \(q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-025 — Primorial shifted complement phase
**Identity/result.** \(q\mid(mA_n+\Delta-p)\iff p\equiv\Delta\pmod q\).
**Scope.** Base prime \(q\mid A_n\), integer candidate \(p\).
**Evidence.** Subtract the source from the shifted reset identity.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-026 — Primorial vertical valuation
**Identity/result.** \(v_q(mA_n)=1+v_q(m)\).
**Scope.** Square-free indexed primorial \(A_n\), base prime \(q\mid A_n\), positive \(m\).
**Evidence.** Additivity of prime valuation and \(v_q(A_n)=1\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-027 — Target-divisor owner-set intersection
**Identity/result.** \(O_E(p)\cap\{q\text{ prime}:q\mid E\}\subseteq\{p\}\).
**Scope.** Prime source \(p\) and prime proper-divisor owner set \(O_E(p)\).
**Evidence.** Every shared target/complement divisor divides the source prime.
**Evidence class.** Arithmetic derivation.
**Sources.** [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-028 — Factorial and primorial phase transport
**Identity/result.** \(A=L+x=U-y\Rightarrow A-p=L+(x-p)=U-(y+p)\).
**Scope.** Numerical factorial bracket \(L<A<U\), integer source \(p\).
**Evidence.** Subtract \(p\) from both exact integer reconstructions.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).


### C. Independent base-wheel / tail first-moment accounting

#### PR-015-029 — Strict paired hit inclusion
**Identity/result.** \(H_q\subseteq A_q\).
**Scope.** Physical stage \(q\); \(H_q\) strict paired obstructions and \(A_q\) raw divisibility hits.
**Evidence.** Proper divisor incidence entails raw divisor incidence.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-030 — Base-survivor population
**Identity/result.** \(C=P\setminus\bigcup_{q\in Q}H_q\).
**Scope.** Fixed physical domain \(P=\operatorname{midpointParitySpace}(M)\), active base stages \(Q\).
**Evidence.** This is the source-defined complement of base-stage proper obstruction.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-031 — Raw-safe base population
**Identity/result.** \(H=\{R\in P:\forall q\in Q,\ R\notin A_q\}\).
**Scope.** Same midpoint, cutoff, and active base stages as \(C\).
**Evidence.** This population is formed using raw residue tests.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-032 — Base endpoint-correction population
**Identity/result.** \(D=\bigcup_{q\in Q}(A_q\setminus H_q)\).
**Scope.** Base stages \(Q\) and physical domain \(P\).
**Evidence.** This set retains raw zero incidences occurring outside the strict proper-hit set.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-033 — Raw-safe inclusion
**Identity/result.** \(H\subseteq C\).
**Scope.** Same physical domain and base stages.
**Evidence.** Avoidance of every raw base hit implies avoidance of each strict base hit.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-034 — Base-survivor envelope inclusion
**Identity/result.** \(C\subseteq H\cup D\).
**Scope.** Same physical domain and base stages.
**Evidence.** A strict base survivor with a raw hit at stage \(q\) lies in \(A_q\setminus H_q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-035 — Raw-safe and correction disjointness
**Identity/result.** \(H\cap D=\varnothing\).
**Scope.** Same physical domain and base stages.
**Evidence.** Each correction lies in at least one raw hit; every raw-safe offset avoids every raw hit.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-036 — Independent envelope cardinal bounds
**Identity/result.** \(|H|\le|C|\le|H\cup D|\).
**Scope.** Finite populations as defined above.
**Evidence.** Apply finite cardinal monotonicity to the two inclusions.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-037 — Conditional tail loss set
**Identity/result.** \(L=C\cap\bigcup_{p\in T}H_p\).
**Scope.** Active tail-stage set \(T\), base survivors \(C\).
**Evidence.** This is strict tail obstruction conditioned on base survival.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-038 — Final exact base/tail ledger
**Identity/result.** \(|C|=|L|+|F|\).
**Scope.** Finite physical domain and source-defined final survivors \(F=C\setminus L\).
**Evidence.** The two subsets are disjoint and partition the base survivors; source reports a prior compiled Gate G ledger.
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-039 — External tail raw envelopes
**Identity/result.** \(V_p=(H\cup D)\cap A_p\),\quad p\in T.
**Scope.** Raw-safe base set \(H\), base corrections \(D\), tail raw rays \(A_p\).
**Evidence.** Each envelope uses external modular and endpoint data.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-040 — Conditional tail-cover inclusion
**Identity/result.** \(L\subseteq\bigcup_{p\in T}V_p\).
**Scope.** Physical base survivors, active tail stages, strict hit implies raw hit.
**Evidence.** Combine \(C\subseteq H\cup D\) with the selected strict tail incidence.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-041 — First-moment tail bound
**Identity/result.** \(|L|\le\big|\bigcup_{p\in T}V_p\big|\le\sum_{p\in T}|V_p|=:B_1(M,c)\).
**Scope.** Finite active tail-stage set and fixed midpoint/cutoff.
**Evidence.** First inequality follows from inclusion; second is the finite union bound.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-042 — Independent strict first-moment capacity implication
**Identity/result.** \(B_1(M,c)<|H|\Longrightarrow|F|\ge|H|-B_1(M,c)>0\).
**Scope.** Same physical base/tail/final partition.
**Evidence.** Combine \(|C|\ge|H|\), \(|L|\le B_1\), and \(|F|=|C|-|L|\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view).

#### PR-015-043 — Raw-safe wheel modulus
**Identity/result.** \(W=2\prod_{q\in Q}q\).
**Scope.** Distinct odd-prime base stages \(Q\), parity-valid physical offsets.
**Evidence.** Parity and base-prime congruences have pairwise-coprime moduli.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-044 — Raw-safe wheel residue classification
**Identity/result.** \(H=\{R:0\le R\le M-3,\ R\bmod W\in G(M,c)\}\).
**Scope.** \(M\ge3\); \(G(M,c)\) consists of the parity-valid residues avoiding \(\pm M\) modulo each \(q\in Q\).
**Evidence.** CRT periodicity and the physical parity characterization identify the raw-safe population.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-045 — Distinct signed tail ray set
**Identity/result.** \(\{b_+(p),b_-(p)\}=\{M\bmod p,(-M)\bmod p\}\).
**Scope.** Odd prime tail stage \(p\); the braces denote a set of distinct residues.
**Evidence.** Its cardinality equals one when \(p\mid M\) and two when \(p
mid M\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-046 — CRT interval class counting formula
**Identity/result.** \(N(K;W,p;a,b)=\mathbf1_{r\le K}\left(1+\left\lfloor\frac{K-r}{Wp}\right\rfloor\right)\), where \(r\in[0,Wp)\) is the unique CRT residue.
**Scope.** \(\gcd(W,p)=1\), \(K\ge0\); on \(r>K\) define the count as zero.
**Evidence.** A residue class contributes exactly the terms \(r+jWp\le K\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-047 — Exact raw-safe tail incidence count
**Identity/result.** \(|H\cap A_p|=\sum_{a\in G(M,c)}\sum_{b\in\{b_+(p),b_-(p)\}}N(M-3;W,p;a,b)\).
**Scope.** Tail prime \(p\) coprime to the base wheel \(W\), \(M\ge3\).
**Evidence.** Distinct CRT pairs specify disjoint residue classes; each is counted on the physical interval.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-048 — First-moment CRT-and-exception expansion
**Identity/result.** \(B_1=\sum_{p\in T}\big(|H\cap A_p|+|D\cap A_p|\big)\).
**Scope.** \(H\cap D=\varnothing\), \(V_p=(H\cup D)\cap A_p\).
**Evidence.** Distribute intersections over a disjoint union and sum the cardinalities.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-049 — Third-order finite tail upper bound
**Identity/result.** \(|L|\le S_1-S_2+S_3\), where \(S_j\) sums cardinalities of distinct \(j\)-fold intersections of the finite \(V_p\) family.
**Scope.** Finite tail-stage set, all terms interpreted as integer cardinal arithmetic.
**Evidence.** The third-order Bonferroni inequality upper-bounds the union containing \(L\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).


### D. Finite exact example at target 60

#### PR-015-050 — Physical midpoint and stage sets
**Identity/result.** \(M=30,\ E=60,\ c=3,\ P=\{1,3,5,\ldots,27\},\ Q=\{3\},\ T=\{5,7\}\).
**Scope.** Exactly the source example \(E=60\); active odd stages through \(\lfloor\sqrt{60}
floor=7\).
**Evidence.** The parity domain comprises 14 odd offsets; cutoff 3 separates base from tail.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view).

#### PR-015-051 — Raw-safe offsets at 60
**Identity/result.** \(H=\{1,5,7,11,13,17,19,23,25\}\), so \(|H|=9\).
**Scope.** \(E=60\), \(Q=\{3\}\).
**Evidence.** Retain odd offsets in [1,27] avoiding the stage-3 raw ray.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-052 — Zero endpoint corrections at base stage 3
**Identity/result.** \(D=\varnothing\).
**Scope.** \(E=60\), cutoff \(c=3\).
**Evidence.** The stage-3 raw hits all qualify as proper upper-endpoint hits.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-053 — Raw stage-5 envelope at 60
**Identity/result.** \(H\cap A_5=\{5,25\}\), of cardinality 2.
**Scope.** \(E=60\), \(Q=\{3\}\).
**Evidence.** Direct residues of \(30\pm R\) modulo 5 on the nine raw-safe offsets.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-054 — Raw stage-7 envelope at 60
**Identity/result.** \(H\cap A_7=\{5,19,23\}\), of cardinality 3.
**Scope.** \(E=60\), \(Q=\{3\}\).
**Evidence.** Direct residues of \(30\pm R\) modulo 7.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-055 — Stage-7 terminal self-entry at 60
**Identity/result.** \(R=23\Rightarrow30-R=7,\quad30+R=53\).
**Scope.** \(E=60\), stage 7, offset 23.
**Evidence.** The lower stage-7 division is the endpoint self-entry, so the hit is raw and outside the strict proper-hit set.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-056 — Strict first-moment finite certificate at 60
**Identity/result.** \(B_1(30,3)=2+3=5<9=|H|\).
**Scope.** The nine raw-safe offsets and the two tail envelopes above.
**Evidence.** The independent first-moment inequality yields \(|F|\ge9-5=4\).
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).

#### PR-015-057 — Tail raw-envelope intersection at 60
**Identity/result.** \(5\in(H\cap A_5)\cap(H\cap A_7)\).
**Scope.** \(E=60\), cutoff 3.
**Evidence.** Offset 5 contributes to both raw tail incidences, explicitly exhibiting their overlap.
**Evidence class.** Finite exact arithmetic.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).


### E. Arithmetic ownership, finite set matching, and reported Lean audits

#### PR-015-058 — Unit Procession factor/cofactor
**Identity/result.** \(U(n)=(n,\operatorname{lpf}(n),n/\operatorname{lpf}(n))\).
**Scope.** Integer \(n\ge2\).
**Evidence.** The source preserves the Unit XYZ coordinate convention.
**Evidence class.** Source-defined coordinate.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-059 — Joint-owner endpoint factorization
**Identity/result.** \((x,y)=(pz,qw),\qquad pz+qw=2M\).
**Scope.** Physical pair with endpoint first-owner labels \(p,q\) and cofactors \(z,w\).
**Evidence.** Apply factor/cofactor decomposition separately to each endpoint and add the endpoints.
**Evidence class.** Arithmetic derivation.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-060 — Cofactor-one matched-pair criterion
**Identity/result.** \((x,y)\in\operatorname{MatchedPairs}\iff z=1\land w=1\), for an existing joint-owner cell member.
**Scope.** Valid joint-owner cell member in the reported Gate G finite physical domain.
**Evidence.** A first-owned positive integer is prime exactly when its cofactor is 1; source reports theorem `jointOwnerPair_matched_iff_both_cofactors_one`.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-061 — Exact base–tail–final partition
**Identity/result.** \(K_{\rm base}(M,c)=T_{\rm tail}(M,c)+G(M)\).
**Scope.** The strict finite physical Gate G population under the source-defined stage split.
**Evidence.** The source reports compiled `AntiShieldBaseTailLedger` and `AntiShieldCapacityGate` components.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-062 — Gate G abstract capacity closure
**Identity/result.** \(T_{\rm tail}\le B<K_{\rm base}\Longrightarrow G(M)>0\).
**Scope.** Same finite population and cutoff; \(B\) is an independently established numerical capacity.
**Evidence.** Subtract the tail bound from the exact ledger.
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view), [S06](https://drive.google.com/file/d/1Zq7m1qrvJCjPcF6Wik9qRXI3fsLKlY7a/view).

#### PR-015-063 — Post-merge primary build receipt
**Identity/result.** \(\texttt{Build completed successfully (9353 jobs)}\).
**Scope.** Dated `FiberSpace-Sept23_V2-PostMerge` build log reported by S01 and S03.
**Evidence.** The sources enumerate the active Gate G and AntiShield modules in the recorded compilation.
**Evidence class.** Source-reported local Lean build.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-064 — September 23 finite repository inventory
**Identity/result.** 226\text{ direct root items},\quad209\text{ Lean source files},\quad201\text{ registered build targets.}
**Scope.** Source inventory of `FiberSpace-Sept23_V2-PostMerge` at the review checkpoint.
**Evidence.** Recorded root and lakefile target inventory; counts are snapshot-scoped.
**Evidence class.** Finite inventory audit.
**Sources.** [S01](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view), [S03](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

#### PR-015-065 — September 24 repaired baseline build receipt
**Identity/result.** \(\texttt{Build completed successfully (9394 jobs)}\).
**Scope.** Repaired V3_2 / Sept24 main kernel reported by the user in the checked chronology.
**Evidence.** S04 records this as user-reported full local compilation.
**Evidence class.** Source-reported local Lean build.
**Sources.** [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view), [S05](https://drive.google.com/file/d/10IrvcumwB9CPnl8pq_WJacf3mhtPkgQC/view).

#### PR-015-066 — Selected Lean theorem/axiom audit count
**Identity/result.** 85\text{ selected existing-kernel theorem/axiom checks; reported axioms }\{\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\}.
**Scope.** September 24 selected interface audit in the source report.
**Evidence.** The count and axiom union are recorded for the selected interfaces.
**Evidence class.** Source-reported selected Lean audit.
**Sources.** [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view).

#### PR-015-067 — Modular signature arithmetic equality
**Identity/result.** \(\operatorname{decode}(Q_d(n),R_d(n))=n\) and canonical re-encoding recovers \((Q_d(n),R_d(n))\).
**Scope.** Canonical quotient–remainder encoding with positive \(d\).
**Evidence.** The September 24 kernel operations source review reports decode/re-encode and normalization contracts.
**Evidence class.** Arithmetic / source-reported interface.
**Sources.** [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view), [S05](https://drive.google.com/file/d/10IrvcumwB9CPnl8pq_WJacf3mhtPkgQC/view).

#### PR-015-068 — Prime-source strict-hit bridge
**Identity/result.** \(\operatorname{IsFirstOwner}(M+R,q)\land\text{admitted stage}\land\text{composite complement}\Rightarrow\text{strict physical hit at }q\).
**Scope.** Source-defined restricted prime-source image, proper endpoint and stage hypotheses.
**Evidence.** S04 records the compiled `UnitModularPrimeSourcePhysicalBridge` interface and its owner-to-hit implication.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S04](https://drive.google.com/file/d/1aIRG30FN1A3_7F6tbPqmLrTm7djx-oQ8/view).


### F. Track B all-blocked reduction and independent finite capacity

#### PR-015-069 — Exact all-blocked predicate
**Identity/result.** \(\operatorname{AntiShieldAllBlocked}(M,N)\iff\operatorname{antiShieldFinalOffsets}(M,N)=\varnothing\).
**Scope.** Source-defined midpoint \(M\), base cutoff \(N\).
**Evidence.** Empty final-survivor population is the Track B countercase state.
**Evidence class.** Source-defined conditional state.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-070 — Countercase base-survivor saturation
**Identity/result.** \(\operatorname{AllBlocked}(M,N)\Rightarrow C=L\).
**Scope.** Source-defined base survivors \(C\), tail-blocked \(L\), and final \(F\).
**Evidence.** Use the disjoint partition \(C=L\sqcup F\) and the empty final set.
**Evidence class.** Arithmetic derivation.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-071 — Paired-safe primorial CRT ray
**Identity/result.** \(X_k=kP_N+a_{M,N}\), with \(a_{M,N}=\operatorname{pairedPrimorialCRTResidue}(2M,N)\).
**Scope.** \(P_N=\operatorname{antiShieldPrimorialBase}(N)\); \(X_k\) admitted to the physical ray as source-defined.
**Evidence.** All ray points share the fixed base-prime CRT remainder \(a_{M,N}\).
**Evidence class.** Source-defined finite ray.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-072 — Canonical ray-to-midpoint conversion
**Identity/result.** \(R_k=M-X_k\).
**Scope.** Physically placed canonical ray point \(X_k\le M\).
**Evidence.** The paired endpoints become \(X_k\) and \(2M-X_k\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-073 — Base-prime ray avoidance
**Identity/result.** \(X_k\equiv a_{M,N}\pmod p\) for every active base prime \(p\le N\).
**Scope.** Paired-safe CRT residue and physical placement.
**Evidence.** The ray inherits the chosen forbidden-residue-avoiding phase.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-074 — Countercase forces tail coverage on ray
**Identity/result.** \(\operatorname{AllBlocked}\land R\in\mathcal R_{M,N}\Rightarrow R\in\operatorname{antiShieldTailBlockedOffsets}(M,N)\).
**Scope.** Reported Track B ray reduction and physical canonical ray population.
**Evidence.** Base-safe ray members are base survivors; under the countercase they lie in tail-blocked offsets.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-075 — Selected tail-stage cutoff
**Identity/result.** \(r>N\) for a selected tail owner \(r\).
**Scope.** Tail loss of a physically placed canonical ray member and source-defined active stage split.
**Evidence.** By the definition of tail stages, the chosen owner exceeds the base cutoff.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-076 — Tail-slot coordinate
**Identity/result.** \(s=(\text{side},r,z),\quad x=rz,\ z\ge2\).
**Scope.** Admissible strict endpoint first owner \(r\), cofactor \(z\), Boolean side.
**Evidence.** `AntiShieldCountercaseTailSlot` retains exact factorization of the obstructed endpoint.
**Evidence class.** Source-reported Lean structure.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-077 — Tail slot reconstructs physical offset
**Identity/result.** \((\text{side},r,z)\mapsto R\) uniquely on admissible physical tail slots.
**Scope.** Fixed midpoint and source-defined endpoint side; \(x=rz\).
**Evidence.** For lower side use \(R=M-rz\); for upper side use \(R=rz-M\), under physical bounds.
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-078 — All-blocked ray-to-slot injection
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow\mathcal R_{M,N}\hookrightarrow\mathcal S_{M,N}\).
**Scope.** Physically placed canonical ray offsets and admissible strict tail slots.
**Evidence.** Reported `AntiShieldCountercaseRayInjection` selects one tail obstruction per ray member; slot reconstruction gives injectivity.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-079 — Slot cardinality bound
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow|\mathcal R_{M,N}|\le|\mathcal S_{M,N}|\).
**Scope.** Finite ray population and finite slot envelope.
**Evidence.** An injection of finite sets bounds source cardinality by target cardinality.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-080 — Strict slot capacity
**Identity/result.** \(C_{\mathrm{slot}}(M,N)=|\mathcal S_{M,N}|\).
**Scope.** Finite admissible tail slot family, independent of the observed final survivors.
**Evidence.** This is the source-defined slot capacity.
**Evidence class.** Definition.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-081 — Tagged fiber capacity
**Identity/result.** \(C_{\mathrm{fiber}}(M)=|\operatorname{taggedOwnerExponentFiber}(2M)|\).
**Scope.** Source-defined ambient tagged owner/exponent universe.
**Evidence.** This is the separately bounded fiber capacity.
**Evidence class.** Definition.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-082 — Raw first-moment capacity
**Identity/result.** \(C_{\mathrm{raw}}(M,N)=\operatorname{tailRawFirstMoment}(M,N)\).
**Scope.** Fixed physical base/tail split.
**Evidence.** This is the separately defined CRT/raw-incidence capacity.
**Evidence class.** Definition.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-083 — Combined three-capacity minimum
**Identity/result.** \(C_B(M,N)=\min(C_{\rm slot},C_{\rm fiber},C_{\rm raw})\).
**Scope.** Three capacities as defined in the reported Track B kernel.
**Evidence.** Take the minimum of independently valid upper bounds on the same finite ray population.
**Evidence class.** Source-reported Lean construction.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-084 — Combined countercase capacity inequality
**Identity/result.** \(\operatorname{AllBlocked}(M,N)\Rightarrow|\mathcal R_{M,N}|\le C_B(M,N)\).
**Scope.** Source-defined Track B domain and admissible cutoff.
**Evidence.** S12 reports the compiled `AntiShieldCountercaseTailCapacity` reduction.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-085 — Conditional all-blocked exclusion
**Identity/result.** \(C_B(M,N)<|\mathcal R_{M,N}|\Rightarrow\neg\operatorname{AllBlocked}(M,N)\).
**Scope.** Finite ray / combined capacity condition under the source-defined physical hypotheses.
**Evidence.** A strict upper bound contradicts the injection consequence of all-blocked.
**Evidence class.** Source-reported Lean conditional theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-086 — Conditional matched-pair conclusion
**Identity/result.** \(C_B(M,N)<|\mathcal R_{M,N}|\Rightarrow\operatorname{goldbachSet}(M).\operatorname{Nonempty}\).
**Scope.** Physical midpoint \(M\ge3\), admissible cutoff and reported Gate G transfer hypotheses.
**Evidence.** S12 reports `AntiShieldCountercaseImpossible` plus the final-survivor-to-prime-pair bridge.
**Evidence class.** Source-reported Lean conditional theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).


### G. Primorial/factorial phase compatibility and square-regime restrictions

#### PR-015-087 — Phase-compatible lower endpoint
**Identity/result.** \(3\le X\le M\ \land\ \forall p\in\operatorname{BasePrimes}(N),\ X\equiv a_{M,N}\pmod p\).
**Scope.** Physical lower endpoint implied by an admissible tail slot.
**Evidence.** This is the canonical CRT ray phase predicate used by the compiled compatibility module.
**Evidence class.** Source-defined predicate.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-088 — Factorial remainder projects to base prime
**Identity/result.** \(p\mid F\Rightarrow X\bmod p=(X\bmod F)\bmod p\).
**Scope.** Positive factorial modulus \(F=\lfloor\sqrt{2M}
floor!\), supported base prime \(p\).
**Evidence.** Reduction modulo a multiple of \(p\) preserves the residue modulo \(p\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-089 — Physical factorial phase equivalence
**Identity/result.** \(\operatorname{PrimorialPhaseCompatible}\iff\operatorname{FactorialPhaseCompatible}\).
**Scope.** Reported kernel hypothesis \(N\le\lfloor\sqrt{2M}
floor\) with valid physical slot.
**Evidence.** All base primes \(p\le N\) divide \(\lfloor\sqrt{2M}
floor!\), so their residues are equivalent to the factorial remainder.
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-090 — Phase-compatible tail slot subset
**Identity/result.** \(\mathcal S^{\rm phase}_{M,N}\subseteq\mathcal S_{M,N}\).
**Scope.** Source-defined phase filter on the ambient strict tail slot set.
**Evidence.** Filtering a finite set by additional congruences gives a subset.
**Evidence class.** Source-reported Lean set relation.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-091 — Phase-refined countercase injection
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow\mathcal R_{M,N}\hookrightarrow\mathcal S^{\rm phase}_{M,N}\).
**Scope.** Compiled phase module; fixed canonical ray and source-defined slot semantics.
**Evidence.** The selected tail slot inherits the lower endpoint’s exact canonical CRT residues.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-092 — Phase-compatible cardinality inequality
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow|\mathcal R_{M,N}|\le|\mathcal S^{\rm phase}_{M,N}|\).
**Scope.** Source-defined finite physical ray and phase-compatible slots.
**Evidence.** Apply finite-cardinality monotonicity to the reported injection.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-093 — Refined phase capacity
**Identity/result.** \(C_{\rm phase}(M,N)=\min\big(C_B(M,N),|\mathcal S^{\rm phase}_{M,N}|\big)\).
**Scope.** Combined capacity and phase-filtered slot population.
**Evidence.** Minimum of two bounds on the same ray population.
**Evidence class.** Source-reported Lean construction.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-094 — Phase capacity under countercase
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow|\mathcal R_{M,N}|\le C_{\rm phase}(M,N)\).
**Scope.** Physical hypotheses in `AntiShieldCountercasePhaseCompatibility`.
**Evidence.** Source reports successful local Lean compilation of phase-refined injection and minimum bound.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-095 — Conditional strict phase-capacity closure
**Identity/result.** \(C_{\rm phase}(M,N)<|\mathcal R_{M,N}|\Rightarrow\operatorname{goldbachSet}(M).\operatorname{Nonempty}\).
**Scope.** Physical midpoint and cutoff conditions accepted by the reported kernel.
**Evidence.** Strict inequality contradicts the all-blocked capacity theorem and activates the existing Gate G survivor bridge.
**Evidence class.** Source-reported Lean conditional theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-096 — Square-gap primality alternative
**Identity/result.** \(x\ge2\land\forall p\le N\,(\operatorname{Prime}(p)\Rightarrow p\nmid x)\Rightarrow[\operatorname{Prime}(x)\lor (N+1)^2\le x]\).
**Scope.** Integer \(x\ge2\), prime stage cutoff \(N\ge1\).
**Evidence.** A composite has two factors each at least its least prime divisor, which exceeds \(N\).
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-097 — Small paired-safe endpoint prime forcing
**Identity/result.** \(x<(N+1)^2\land x\ge2\land\text{base-prime avoidance}\Rightarrow\operatorname{Prime}(x)\).
**Scope.** Endpoint satisfies paired-safe base-prime avoidance.
**Evidence.** Select the first branch of the square-gap alternative under the strict size condition.
**Evidence class.** Arithmetic / source-reported Lean.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-098 — All-blocked square-regime alternative
**Identity/result.** \(\operatorname{AllBlocked}\land R\in\mathcal R_{M,N}\Rightarrow[(N+1)^2\le L\lor (N+1)^2\le U]\).
**Scope.** Reported physically placed paired-safe ray endpoints \(L,U\).
**Evidence.** S11 and S12 report local Lean compilation of `AntiShieldAllBlockedSquareRegimes`.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-099 — Lower-small square regime
**Identity/result.** \(L<(N+1)^2\land\operatorname{AllBlocked}\Rightarrow[\operatorname{Prime}(L)\land\operatorname{Composite}(U)\land(N+1)^2\le U]\).
**Scope.** Physically placed paired-safe ray, \(L\ge2\), all-blocked.
**Evidence.** The square-gap lemma makes \(L\) prime; all-blocked requires an obstruction on \(U\); the square-gap alternative makes \(U\) square-large.
**Evidence class.** Source-reported Lean theorem.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view).

#### PR-015-100 — Two-composite first-owner square sum
**Identity/result.** \(x=pz,\ y=qw,\ p\le z,\ q\le w\Rightarrow p^2+q^2\le x+y=2M\).
**Scope.** Both endpoints composite, \(p,q\) least prime factors, \(z,w\) complementary cofactors.
**Evidence.** Least-prime-factor property yields \(p\le z\) and \(q\le w\); multiply and add.
**Evidence class.** Arithmetic derivation from cited cofactor geometry.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view).

#### PR-015-101 — September 25 V1_3 phase compilation receipt
**Identity/result.** \(\texttt{AntiShieldCountercasePhaseCompatibility.lean}:\ 9072\text{ successful jobs}\).
**Scope.** User-reported local compilation in the September 25 Track B checkpoint.
**Evidence.** The named module and job count are recorded in both S10 and S12.
**Evidence class.** Source-reported local Lean build.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-102 — September 25 square-regime compilation receipt
**Identity/result.** \(\texttt{AntiShieldAllBlockedSquareRegimes.lean}:\ 9056\text{ successful jobs}\).
**Scope.** Source-recorded compilation under `FiberSpace-Sept25_V1_2`.
**Evidence.** S11 attributes standard printed foundations \(\{\texttt{propext},\texttt{choice},\texttt{Quot.sound}\}\).
**Evidence class.** Source-reported local Lean build.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view).


### H. Nested quotient counters and generative exponent phases

#### PR-015-103 — Complete coordinate reconstructs number
**Identity/result.** \(X=QB+r\),\quad0\le r<B.
**Scope.** Positive base \(B\), canonical Euclidean quotient \(Q\), remainder \(r\).
**Evidence.** Euclidean division reconstructs exactly the represented integer.
**Evidence class.** Exact arithmetic identity.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-104 — Complete coordinate rebases all moduli
**Identity/result.** \(X\bmod d=(QB+r)\bmod d\).
**Scope.** Full \((Q,r)_B\) and any modulus \(d\ge1\).
**Evidence.** Reconstruct \(X\) and reduce at the new modulus.
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-105 — Additive remainder propagation
**Identity/result.** \((X+t)\bmod B=(r+t)\bmod B\).
**Scope.** Integers \(X,t\) with \(X+t\ge0\), base \(B>0\); signed modular arithmetic for negative \(t\).
**Evidence.** Substitute \(X=QB+r\) and reduce modulo \(B\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-106 — Additive quotient propagation
**Identity/result.** \(\left\lfloor\frac{X+t}{B}\right\rfloor=Q+\left\lfloor\frac{r+t}{B}\right\rfloor\).
**Scope.** Integers \(X,t,Q,r\), base \(B>0\), with signed floor division.
**Evidence.** Separate the integer term \(Q\) from Euclidean division.
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-107 — Zero-anchor divisor-phase propagation
**Identity/result.** \(B\mid A\land d\mid B\Rightarrow(A+t)\bmod d=t\bmod d\).
**Scope.** Positive integer modulus \(d\), arbitrary signed translation interpreted modulo \(d\).
**Evidence.** Transitivity of divisibility shows \(d\mid A\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-108 — Generic nested-base rebase
**Identity/result.** \(B'=cB,\ X=qB+r,\ q=cQ+s\Rightarrow X=QB'+(sB+r)\).
**Scope.** \(B,c\ge1\), \(0\le r<B\), \(0\le s<c\).
**Evidence.** Distribute \((cQ+s)B+r\) and collect \(cB\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-109 — Nested remainder interval
**Identity/result.** \(0\le sB+r<cB\).
**Scope.** \(B,c\ge1\), \(0\le s<c\), \(0\le r<B\).
**Evidence.** Bound the largest remainder by \((c-1)B+(B-1)<cB\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-110 — Nested quotient formula
**Identity/result.** \(Q=\lfloor q/c\rfloor,\quad s=q\bmod c,\quad r'=(q\bmod c)B+r\).
**Scope.** Same generic nested-base hypotheses.
**Evidence.** Apply Euclidean division to the lower-base quotient \(q\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-111 — Indexed primorial successor odometer
**Identity/result.** \(P_{n+1}^{\#}=p_{n+1}P_n^{\#},\quad r_{n+1}=(q\bmod p_{n+1})P_n^{\#}+r_n\).
**Scope.** Indexed successive primorial levels and lower coordinate \(X=qP_n^{\#}+r_n\).
**Evidence.** Specialize generic rebase to multiplier \(c=p_{n+1}\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-112 — Factorial successor odometer
**Identity/result.** \((n+1)!=(n+1)n!,\quad r_{n+1}=(q\bmod(n+1))n!+r_n\).
**Scope.** Factorial levels and lower coordinate \(X=qn!+r_n\).
**Evidence.** Specialize generic rebase to multiplier \(c=n+1\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-113 — Generative exponent affine coordinate
**Identity/result.** \(X_e=MB^e+C\).
**Scope.** Integers \(M,C\), base \(B\ge2\), exponent \(e\ge1\).
**Evidence.** This is the project’s generative exponent representation.
**Evidence class.** Source-defined coordinate.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-114 — Generative exponent residue
**Identity/result.** \(X_e\bmod d=\big((M\bmod d)(B^e\bmod d)+(C\bmod d)\big)\bmod d\).
**Scope.** Positive modulus \(d\), generative affine state.
**Evidence.** Use multiplicative and additive compatibility of remainders.
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-115 — Locked base-divisor exponent phase
**Identity/result.** \(p\mid B\land e\ge1\Rightarrow X_e\equiv C\pmod p\).
**Scope.** Prime \(p\), positive generative exponent \(e\).
**Evidence.** \(p\mid B^e\) removes the multiplicative term.
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-116 — Exponent-family lower zero avoidance
**Identity/result.** \(p\mid B\land C\not\equiv0\pmod p\Rightarrow\forall e\ge1,\ p\nmid X_e\).
**Scope.** Prime \(p\), base divisor, fixed offset \(C\).
**Evidence.** The locked residue equals the nonzero offset residue at all positive exponents.
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-117 — Exponent-family paired base avoidance
**Identity/result.** \(p\mid B\land C\not\equiv0\pmod p\land C\not\equiv T\pmod p\Rightarrow p\nmid X_e\land p\nmid(T-X_e)\).
**Scope.** Target \(T\ge X_e\), prime \(p\mid B\), all positive exponents.
**Evidence.** The two complementary zero residues are 0 and \(T\bmod p\); the locked \(C\) avoids both.
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-118 — Finite coprime-prime exponent orbit
**Identity/result.** \(p\nmid B\Rightarrow B^{e+\operatorname{ord}_p(B)}\equiv B^e\pmod p\).
**Scope.** Prime \(p\), integer \(B\), exponent \(e\ge0\).
**Evidence.** Invertibility modulo \(p\) gives a finite multiplicative order.
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-119 — Finite exponent period divides p minus one
**Identity/result.** \(\operatorname{ord}_p(B)\mid(p-1)\).
**Scope.** Prime \(p\), \(p
mid B\).
**Evidence.** The order divides the multiplicative group size by Lagrange’s theorem.
**Evidence class.** Arithmetic derivation.
**Sources.** [S08](https://drive.google.com/file/d/17Xe3LY6SRUe913eOmCw3gxklZOVYmTrt/view), [S09](https://drive.google.com/file/d/1mXW5KcX_QuH4yBkATdLwKAoQ82_aqoON/view).

#### PR-015-120 — Primorial positive-exponent subray
**Identity/result.** \(a+k(P_N)^e\equiv a\pmod{P_N}\), for \(e\ge1\).
**Scope.** Positive primorial base \(P_N\) and integer \(k\).
**Evidence.** Every positive power is a multiple of the base, so the residue remains \(a\).
**Evidence class.** Exact arithmetic identity.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-121 — Nested ray inclusion
**Identity/result.** \(\{a+k(P_N)^e:k\in\mathbb Z\}\subseteq\{a+jP_N:j\in\mathbb Z\}\).
**Scope.** Integer primorial \(P_N>0\), exponent \(e\ge1\).
**Evidence.** Set \(j=k(P_N)^{e-1}\).
**Evidence class.** Arithmetic derivation.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).


### I. Finite Bonferroni multiplicity and upper-bound transfer

#### PR-015-122 — Proper tail-stage ray hit set
**Identity/result.** \(A_q^{\rm ray}=\{R\in\mathcal R_{M,N}:\operatorname{modularProperPaired}(M,q,R)\}\).
**Scope.** Fixed physical canonical ray and active distinct tail prime stage \(q>N\).
**Evidence.** This is the source’s proper obstruction set for the finite ray.
**Evidence class.** Source-defined finite set.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-123 — All-blocked ray as union of strict hits
**Identity/result.** \(\operatorname{AllBlocked}\Rightarrow\mathcal R_{M,N}=\bigcup_{q\in T}A_q^{\rm ray}\).
**Scope.** Canonical paired-safe physical ray, active full tail-stage inventory.
**Evidence.** Every ray member is tail-blocked in the countercase reduction.
**Evidence class.** Source-reported conditional arithmetic.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-124 — Tail-stage obstruction multiplicity
**Identity/result.** \(d(R)=|\{q\in T:R\in A_q^{\rm ray}\}|\).
**Scope.** Distinct proper tail prime stages \(T\).
**Evidence.** Multiplicity counts actual distinct stage hits for a physical ray member.
**Evidence class.** Definition.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-125 — Cube cutoff bounds tail factors per endpoint
**Identity/result.** \(2M<(N+1)^3\Rightarrow\#\{q>N:q\text{ distinct prime},q\mid x\}\le2\).
**Scope.** Endpoint \(2\le x\le2M\); tail primes \(q>N\).
**Evidence.** Three distinct such primes would multiply to at least \((N+1)^3\), exceeding the endpoint.
**Evidence class.** Arithmetic derivation from cited cutoff.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-126 — Paired tail multiplicity at most four
**Identity/result.** \(2M<(N+1)^3\Rightarrow d(R)\le4\).
**Scope.** Both endpoints \(x,y\le2M\); proper tail-stage hits on either endpoint.
**Evidence.** At most two distinct tail primes divide each endpoint, so their union contains at most four stages.
**Evidence class.** Arithmetic derivation from cited cutoff.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-127 — Exact fourth-order union cardinality at depth four
**Identity/result.** \(d(R)\le4\ \forall R\Rightarrow\left|\bigcup_{q\in T}A_q^{\rm ray}\right|=T_1-T_2+T_3-T_4\).
**Scope.** Finite tail stage family; \(T_j\) denotes the sum of distinct \(j\)-fold intersection cardinalities.
**Evidence.** Each point of multiplicity \(d\le4\) contributes \(d-\binom d2+\binom d3-\binom d4=1\).
**Evidence class.** Arithmetic derivation from cited multiplicity.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-128 — Third-order Bonferroni upper envelope
**Identity/result.** \(\left|\bigcup_{q\in T}A_q^{\rm ray}\right|\le T_1-T_2+T_3\).
**Scope.** Finite strict tail stage family, with intersection sums in integer arithmetic.
**Evidence.** Third-order Bonferroni bounds the finite union.
**Evidence class.** Arithmetic derivation.
**Sources.** [S02](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view), [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view).

#### PR-015-129 — Strict union-capacity conditional exclusion
**Identity/result.** \(T_1-T_2+T_3<|\mathcal R_{M,N}|\Rightarrow\neg\operatorname{AllBlocked}(M,N)\).
**Scope.** Under the physically matched ray and proper tail hit sets.
**Evidence.** Combine the all-blocked union equality with the Bonferroni upper bound.
**Evidence class.** Conditional arithmetic implication.
**Sources.** [S07](https://drive.google.com/file/d/1SpHav9v-d4DmGOE-m3THEYktfGwh1Ubr/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).


### J. Dated verification snapshots and theorem-dependency evidence

#### PR-015-130 — September 25 V1_2 kernel build snapshot
**Identity/result.** \(\texttt{FiberSpace-Sept25_V1_2}:\ 9434\text{ reported full-build jobs}\).
**Scope.** Source S11 authoritative snapshot at the dated checkpoint.
**Evidence.** The JSON captures the reported job count and existing `UnitModularJointOwnerCofactorGap` theorem family.
**Evidence class.** Source-reported local Lean build.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view).

#### PR-015-131 — Source-reported existing cofactor-gap theorem family
**Identity/result.** \(\texttt{firstOwned_cofactor_gap},\ \texttt{jointOwnerPair_four_cofactor_regimes},\ \texttt{jointOwner_large_square_forces_prime_endpoint}\).
**Scope.** `FiberSpace-Sept25_V1_2` interface reported in S11.
**Evidence.** The source enumerates these exact theorem names as reusable kernel declarations.
**Evidence class.** Source-reported Lean theorem inventory.
**Sources.** [S11](https://drive.google.com/file/d/1EOtLJFRPcoxqRuoZ3HB9AxfytWGFegvI/view).

#### PR-015-132 — September 25 Track B terminal axiom display
**Identity/result.** \(\{\texttt{propext},\texttt{choice},\texttt{Quot.sound}\}\).
**Scope.** Printed axiom lists for named compiled Track B declarations in S10 and S12.
**Evidence.** The source records standard Lean/Mathlib foundations for these displayed checks.
**Evidence class.** Source-reported selected Lean audit.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

#### PR-015-133 — Track B compiled module count
**Identity/result.** 8\text{ user-reported locally compiled Track B modules through the phase-compatibility module.}
**Scope.** The eight explicitly named files in the S12 build-status table.
**Evidence.** The reported sequence covers ray reduction, owner structure, population, tail slot, injection, capacity, conditional closure, and phase compatibility.
**Evidence class.** Source-reported local Lean inventory.
**Sources.** [S10](https://drive.google.com/file/d/1ED3C9iWjq8aUVeFHC-UUEVekbK3PF9Zy/view), [S12](https://drive.google.com/file/d/1d32UkxYG0RMlG4x2pj_6dcvXRY0rN8bV/view).

## Source and result coverage

- Ledger manifest source population: **12 of 12** files; **9 Markdown and 3 JSON**.
- Extracted records: **133** (PR-015-001 through PR-015-133).
- All 12 source files were read as source text or decoded JSON. Mathematical statements carry individual source links and stated scopes.
- Result labels and evidence classes preserve the difference between universal arithmetic, specified finite calculations, source-reported Lean acceptance, and conditional proof interfaces.

**Evidence boundary:** The reported local Lean builds apply to their dated source snapshots and cited theorem declarations. The finite target-60 verification applies to the explicitly enumerated physical offsets. The conditional strict-capacity statements apply under their displayed arithmetic hypotheses.
