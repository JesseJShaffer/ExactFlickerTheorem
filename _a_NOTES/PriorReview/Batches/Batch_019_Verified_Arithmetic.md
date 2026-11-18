# Batch 019 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space · **Review batch:** 019 of 057 · **Dates:** 2026-10-01 through 2026-10-02
**Manifest:** 12 assigned MD sources, 163,313 manifest bytes. **Record policy:** arithmetic identities with explicit hypotheses, exact finite counts, and independent finite enumeration. Source-reported proposals are represented only through their established mathematical identities.

## Source register

| ID | Manifest source | Source file | Role |
|---|---|---|---|
| S01 | [Drive source](https://drive.google.com/file/d/1C2wTI25OMn0vcFrEdpLnPAxf5ZKhHxKr/view) | `5UP_Q3_Quotient_Band_Analysis_2026-10-01.md` | Q=3 quotient-band arithmetic |
| S02 | [Drive source](https://drive.google.com/file/d/1M1sYeKiZDKOxYcPSw9zk9du730VBacQs/view) | `5UP_Modulo_Grid_Q2_Additive_Pair_Band_2026-10-01.md` | Q=2 additive-pair band |
| S03 | [Drive source](https://drive.google.com/file/d/1-fQBBjKw-ZmM8GuvEUaxhSAry13GP-qa/view) | `5UP_Q2_Quotient_Band_KL_Goldbach_Geometry_Checkpoint_2026-10-01.md` | 15-byte archive stub: `please remove` |
| S04 | [Drive source](https://drive.google.com/file/d/1Hb0YXtHCI6L0Ik7vH6tKlomUUEkvgmWu/view) | `5UP_CANONICAL_K_DEFINITION_CORRECTION_2026-10-01.md` | October 1 canonical-K notation lock |
| S05 | [Drive source](https://drive.google.com/file/d/1CNz-wYGsxAitxZAy3IZllFocWxzCNOa8/view) | `5UP_Upper_Lighthouse_Reciprocal_Goldbach_Signature_Checkpoint_2026-10-01.md` | Upper Lighthouse and reciprocal pair signatures |
| S06 | [Drive source](https://drive.google.com/file/d/1KjE1xWpsmEtEDzeMHNfFGCXjuH-vkIjH/view) | `5UP_Lighthouse_Wave_Segment_Future_Layer_Checkpoint_2026-10-01.md` | Factorial Lighthouse and Future Layer |
| S07 | [Drive source](https://drive.google.com/file/d/15WM7MThb-8UCvCXpQdvNlGRX79Gcy4m0/view) | `Wave Segment Flicker Test Plan - staging.md` | Staging copy of Flicker test plan |
| S08 | [Drive source](https://drive.google.com/file/d/1i8IVZUpXggmSjXtHApHu6bsFm1ZBNSEX/view) | `5UP_Wave_Segment_Flicker_Test_Plan_2026-10-02.md` | LedgerLog copy of Flicker test plan |
| S09 | [Drive source](https://drive.google.com/file/d/1ef957_O5yvFnqYxjye5ki_JKOuAsQFe9/view) | `5UP_Segment_to_Segment_Flicker_Exact_Formulations_Update_2026-10-02.md` | Exact single-prime raw-shadow and OMC formulas |
| S10 | [Drive source](https://drive.google.com/file/d/1pY6dywE_UWh6vxmY6qQBkHPumqEk9qmA/view) | `5UP_Segment_to_Segment_Flicker_Dynamics_Checkpoint_2026-10-02.md` | Segment-to-segment realized bitmap and owner calculus |
| S11 | [Drive source](https://drive.google.com/file/d/1D-wQH4vgS5dGK_eoIHI-UpjdSpEqU_EA/view) | `5UP_Factorial_Primorial_Composite_Multiplier_Checkpoint_2026-10-02.md` | Factorial–primorial composite multiplier |
| S12 | [Drive source](https://drive.google.com/file/d/1_7HQMsyD3XRlmnQfnaT6GTxVJErIeROA/view) | `5UP_MUR_K_Notation_FactorPair_MiddleFactors_Update_2026-10-02.md` | October 2 G/R notation and complementary factors |

**Source provenance:** S03 is the exact 15-byte `please remove` archival stub. S07 and S08 are byte-identical copies, both with SHA-256 `50ab0671f82dc8ecb6224f84863a3cad88529aeb5d5d12dc1566ebd185911198`; mathematical formulas extracted from their shared text are sourced jointly. The 2026-10-01 notation convention uses canonical full separation `K`; the 2026-10-02 addendum recommends `G=K` and midpoint radius `R=G/2` in newer Track A/MUR documents.

## Review conventions

- **Universal arithmetic:** integer identities proved by division, divisor properties, inclusion–exclusion, or finite-set partition principles.
- **Conditional arithmetic:** complete hypotheses included in the record scope.
- **Finite calculation:** supplied numerical witnesses supported by integer reconstruction.
- **Independent finite enumeration:** bounded Python exact-integer tests whose population is specified in the record.
- **Physical paired MUR:** full physical pair domain and owner convention retained explicitly; one-sided raw `H_q` counts are kept distinct from first-owner `D_q` counts.

## 01. Full Modular Signature and quotient-band geometry

### PR-019-001 — For every positive modulus m, x=Qm+r with Q=floor(x/m) and 0<=r<m.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Euclidean division supplies a unique quotient and residue.
**Sources:** S01,S02.

### PR-019-002 — The quotient-q band is characterized by qm<=x<(q+1)m.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Multiply q<=x/m<q+1 by m>0.
**Sources:** S01,S02.

### PR-019-003 — Equivalently, x/(q+1)<m<=x/q.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Rearrange the positive bounds for m.
**Sources:** S01,S02.

### PR-019-004 — C_q(x)=floor(x/q)-floor(x/(q+1)).

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Count the positive integer moduli in the half-open interval (x/(q+1),x/q].
**Sources:** S01,S02.

### PR-019-005 — C_2(x)=floor(x/2)-floor(x/3).

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Specialize the general count to q=2.
**Sources:** S02.

### PR-019-006 — C_3(x)=floor(x/3)-floor(x/4).

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Specialize the general count to q=3.
**Sources:** S01.

### PR-019-007 — In a fixed row x, the quotient-q residues are r_m=x-qm.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Substitute the quotient-q identity into Euclidean division.
**Sources:** S01,S02.

### PR-019-008 — Within the quotient-q band, r_(m+1)-r_m=-q for adjacent supported moduli.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Subtract x-q(m+1) from x-qm, retaining both moduli in the same band.
**Sources:** S01,S02.

### PR-019-009 — In the Q=2 band, adjacent-modulus residue difference equals -2.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Set q=2.
**Sources:** S02.

### PR-019-010 — In the Q=3 band, adjacent-modulus residue difference equals -3.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Set q=3.
**Sources:** S01.

### PR-019-011 — A modulus m remains inside quotient band q precisely on the integer-row strip qm<=x<(q+1)m.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Hold m fixed and rearrange q=floor(x/m).
**Sources:** S01,S02.

### PR-019-012 — C_q(x)-C_q(x-1)=1_(q|x)-1_((q+1)|x), for x>=1.

**Classification:** Universal arithmetic. **Scope:** Integers x>=1; quotient q>=1.
**Derivation / verification:** Use floor(x/d)-floor((x-1)/d)=1_(d|x).
**Sources:** S01,S02.

### PR-019-013 — The first-difference pattern has period q(q+1).

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Divisibility indicators have periods q and q+1, with coprime consecutive moduli.
**Sources:** S01,S02.

### PR-019-014 — C_q(x)=x/[q(q+1)]+O(1) for fixed q and positive x.

**Classification:** Universal arithmetic. **Scope:** Integers x>=0 and modulus m>=1; quotient q>=1.
**Derivation / verification:** Write each floor as real input plus an error in (-1,0].
**Sources:** S01,S02.

### PR-019-015 — For Q=2 and x=20, the cells at m=7,8,9,10 have residuals 6,4,2,0.

**Classification:** Universal arithmetic. **Scope:** Finite calculation x=20, m in {7,8,9,10}.
**Derivation / verification:** Directly compute 20-2m for the four supported moduli.
**Sources:** S02.

### PR-019-016 — For Q=3 and x=34, the supported integer moduli are 9,10,11.

**Classification:** Universal arithmetic. **Scope:** Finite calculation x=34.
**Derivation / verification:** 34/4=8.5 and 34/3 is between 11 and 12.
**Sources:** S01.

## 02. Canonical separation, reciprocal cells, and Goldbach bands

### PR-019-017 — K=a-b and R=K/2 are respectively full endpoint separation and midpoint radius.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** This is the October 1 canonical project convention; its midpoint relation follows from (a+b)/2=M.
**Sources:** S04.

### PR-019-018 — a=M+K/2 and b=M-K/2.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Solve the simultaneous sum/difference equations E=a+b and K=a-b.
**Sources:** S01,S02,S04.

### PR-019-019 — E=2b+K.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Substitute a=b+K into E=a+b.
**Sources:** S01,S02,S04.

### PR-019-020 — E=2a-K.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Substitute b=a-K into E=a+b.
**Sources:** S01,S02,S04.

### PR-019-021 — For the lower endpoint b, write E=Qb+r with 0<=r<b; then a=(Q-1)b+r.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Subtract b from E=Qb+r.
**Sources:** S01,S02,S04.

### PR-019-022 — The canonical full gap satisfies K=(Q-2)b+r.

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Subtract b from a=(Q-1)b+r.
**Sources:** S01,S02,S04.

### PR-019-023 — At Q=2, r=K.

**Classification:** Conditional arithmetic. **Scope:** Lower endpoint b>0 with E=2b+r and 0<=r<b.
**Derivation / verification:** Set Q=2 in K=(Q-2)b+r; retains band condition 0<=K<b.
**Sources:** S02,S04.

### PR-019-024 — At Q=3, K=b+r.

**Classification:** Conditional arithmetic. **Scope:** Lower endpoint b>0 with E=3b+r and 0<=r<b.
**Derivation / verification:** Set Q=3 in the general gap identity.
**Sources:** S01.

### PR-019-025 — At Q=4, K=2b+r.

**Classification:** Conditional arithmetic. **Scope:** Lower endpoint b>0 with E=4b+r and 0<=r<b.
**Derivation / verification:** Set Q=4.
**Sources:** S01.

### PR-019-026 — In Q=2, the lower cell (2,K) at modulus b proposes the pair (b,b+K).

**Classification:** Conditional arithmetic. **Scope:** Integer b>=2, 0<=K<b and E=2b+K.
**Derivation / verification:** Reconstruct E=2b+K=b+(b+K).
**Sources:** S02,S04.

### PR-019-027 — In Q=3, the lower cell (3,r) at modulus b proposes the pair (b,2b+r).

**Classification:** Conditional arithmetic. **Scope:** Integer b>=2, 0<=r<b and E=3b+r.
**Derivation / verification:** Reconstruct E=3b+r=b+(2b+r).
**Sources:** S01.

### PR-019-028 — For any a>b>=1 with E=a+b, Mod(a)(E)=(1,b).

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** Since 0<b<a, Euclidean division by a has quotient 1, residue b.
**Sources:** S01,S02,S04,S05.

### PR-019-029 — Mod(b)(a)=(Q-1,r) and Mod(b)(E)=(Q,r).

**Classification:** Conditional arithmetic. **Scope:** E=a+b; b>0; E=Qb+r; 0<=r<b; Q>=2.
**Derivation / verification:** Subtract one complete b period from E to obtain a with residual r.
**Sources:** S01,S05.

### PR-019-030 — Mod(a)(b)=(0,b) and Mod(a)(E)=(1,b).

**Classification:** Conditional arithmetic. **Scope:** E=a+b even; a>b>=2; K=a-b; M=E/2.
**Derivation / verification:** The smaller endpoint b lies below modulus a and adding a increments the quotient.
**Sources:** S05.

### PR-019-031 — The reciprocal Q=2 cells are (2,K)_b and (1,b)_a.

**Classification:** Conditional arithmetic. **Scope:** E=a+b, a>b>=2, E=2b+K and 0<=K<b.
**Derivation / verification:** Apply both division identities with Q=2.
**Sources:** S02,S04.

### PR-019-032 — The reciprocal Q=3 cells are (3,r)_b and (1,b)_a.

**Classification:** Conditional arithmetic. **Scope:** E=a+b, a>b>=2, E=3b+r and 0<=r<b.
**Derivation / verification:** Apply both division identities with Q=3.
**Sources:** S01.

### PR-019-033 — Q=2 on the lower endpoint is equivalent to 0<=K<E/3.

**Classification:** Conditional arithmetic. **Scope:** E=a+b, a>=b>0, K=a-b.
**Derivation / verification:** Substitute b=(E-K)/2 into E/3<b<=E/2.
**Sources:** S01,S02.

### PR-019-034 — Q=3 on the lower endpoint is equivalent to E/3<=K<E/2.

**Classification:** Conditional arithmetic. **Scope:** E=a+b, a>=b>0, K=a-b.
**Derivation / verification:** Substitute b=(E-K)/2 into E/4<b<=E/3.
**Sources:** S01.

### PR-019-035 — The condition for near-midpoint Q=2 reciprocal transport is K<b, equivalently a<2b.

**Classification:** Conditional arithmetic. **Scope:** E=a+b, a>b>=2.
**Derivation / verification:** From a=b+K and r=K<b.
**Sources:** S04,S05.

### PR-019-036 — Writing a=M+R,b=M-R, the Q=2 condition K<b is equivalent to 3R<M.

**Classification:** Conditional arithmetic. **Scope:** M>R>=0, E=2M.
**Derivation / verification:** Use K=2R and b=M-R to obtain 2R<M-R.
**Sources:** S05.

### PR-019-037 — For E=20, (a,b)=(13,7) gives K=6,R=3, Mod(7)(20)=(2,6), Mod(13)(20)=(1,7).

**Classification:** Conditional arithmetic. **Scope:** Finite example E=20.
**Derivation / verification:** Verify 7+13=20 and the two divisions.
**Sources:** S02,S04.

### PR-019-038 — For E=34, (a,b)=(23,11) gives K=12, Mod(11)(34)=(3,1), Mod(11)(23)=(2,1), Mod(23)(34)=(1,11).

**Classification:** Conditional arithmetic. **Scope:** Finite example E=34.
**Derivation / verification:** Compute 34=3*11+1, 23=2*11+1, 34=1*23+11.
**Sources:** S01.

## 03. Lighthouse, shifted diagonal, and future-owner horizon

### PR-019-039 — For A/2<m<=A, Mod(m)(A)=(1,A-m).

**Classification:** Universal or conditional arithmetic. **Scope:** A=N! with integer N>=2; positive modulus m; compatible stated bounds.
**Derivation / verification:** The inequalities m<=A<2m force quotient 1.
**Sources:** S05.

### PR-019-040 — At the boundary m=A/2 with even A, Mod(m)(A)=(2,0).

**Classification:** Universal or conditional arithmetic. **Scope:** A even; m=A/2.
**Derivation / verification:** Substitute A=2m.
**Sources:** S05.

### PR-019-041 — A zero cell (Q,0) at divisor m of A satisfies Q=A/m.

**Classification:** Universal or conditional arithmetic. **Scope:** A=N! with integer N>=2; positive modulus m; compatible stated bounds.
**Derivation / verification:** Euclidean remainder zero gives A=Qm.
**Sources:** S05.

### PR-019-042 — For sqrt(A)<=m<=A/2 and m|A, the complementary factor A/m satisfies 2<=A/m<=sqrt(A).

**Classification:** Universal or conditional arithmetic. **Scope:** A>=4; m positive divisor of A in stated band.
**Derivation / verification:** Use m<=A/2 and m>=sqrt(A).
**Sources:** S05.

### PR-019-043 — The shear (x,m)->(x+t,m+t) preserves c=x-m.

**Classification:** Universal or conditional arithmetic. **Scope:** Integers x,m,t with m+t>0.
**Derivation / verification:** Cancel the common displacement t in the difference.
**Sources:** S05,S06.

### PR-019-044 — Along the diagonal x=d+c, Mod(d)(x)=(1+floor(c/d),c mod d).

**Classification:** Universal or conditional arithmetic. **Scope:** Integers c>=0,d>=1.
**Derivation / verification:** Divide x=d+c by d; quotient contributes 1+floor(c/d).
**Sources:** S05.

### PR-019-045 — The shifted diagonal has a zero at modulus d exactly when d|c.

**Classification:** Universal or conditional arithmetic. **Scope:** Integers c>=0,d>=1.
**Derivation / verification:** The residual is c mod d.
**Sources:** S05,S06.

### PR-019-046 — For a top-band cell at (A,m) with r=A-m, its Up-Left diagonal has invariant r.

**Classification:** Universal or conditional arithmetic. **Scope:** A>=m>=1.
**Derivation / verification:** Evaluate c=A-m.
**Sources:** S05.

### PR-019-047 — For d>r>=0, the diagonal state is (1,r).

**Classification:** Universal or conditional arithmetic. **Scope:** Integers d>r>=0.
**Derivation / verification:** The quotient floor(r/d)=0 and residue r mod d=r.
**Sources:** S05.

### PR-019-048 — For integer r>=1, the diagonal state at d=r is (2,0).

**Classification:** Universal or conditional arithmetic. **Scope:** Integer r>=1.
**Derivation / verification:** At x=2r with modulus r the quotient is 2 and remainder zero.
**Sources:** S05.

### PR-019-049 — For composite r>1, the first zero among 2<=d<r is d=minFac(r).

**Classification:** Universal or conditional arithmetic. **Scope:** Composite integer r>=4.
**Derivation / verification:** Positive proper divisors of a composite have least member equal to its least prime factor.
**Sources:** S05.

### PR-019-050 — For A=N!, every 2<=m<=N divides A.

**Classification:** Universal or conditional arithmetic. **Scope:** A=N! with integer N>=2; positive modulus m; compatible stated bounds.
**Derivation / verification:** Each m occurs as one factorial factor.
**Sources:** S06.

### PR-019-051 — For t in [0,A) and 2<=m<=N, (A+t) mod m=t mod m.

**Classification:** Universal or conditional arithmetic. **Scope:** A=N!, N>=2, 0<=t<A, 2<=m<=N.
**Derivation / verification:** Reduce A+t modulo m using m|A.
**Sources:** S06.

### PR-019-052 — The factorial segment [jA,(j+1)A) has the same lower residue vector at offset t for every j>=0.

**Classification:** Universal or conditional arithmetic. **Scope:** A=N!, j>=0, 0<=t<A, 2<=m<=N.
**Derivation / verification:** Because m|A, (jA+t) mod m=t mod m.
**Sources:** S06,S09,S10.

### PR-019-053 — For A=N!, the midpoint of [A,2A] is 3A/2.

**Classification:** Universal or conditional arithmetic. **Scope:** A=N! even.
**Derivation / verification:** Average A and 2A.
**Sources:** S06.

### PR-019-054 — The reflection of a relative offset t inside [A,2A] is A-t.

**Classification:** Universal or conditional arithmetic. **Scope:** 0<=t<=A.
**Derivation / verification:** Their sum equals the segment length A.
**Sources:** S06.

### PR-019-055 — For x>=2, a composite N-void V_N(x) has least prime factor >N.

**Classification:** Universal or conditional arithmetic. **Scope:** x composite; V_N(x): forall primes q<=N, q does not divide x.
**Derivation / verification:** V_N(x) excludes every prime q<=N from dividing x.
**Sources:** S06.

### PR-019-056 — Every composite x>=4 has a prime divisor q<=sqrt(x).

**Classification:** Universal or conditional arithmetic. **Scope:** A=N! with integer N>=2; positive modulus m; compatible stated bounds.
**Derivation / verification:** In x=ab with 2<=a<=b, choose a prime divisor of a.
**Sources:** S06.

### PR-019-057 — A composite N-void x has an active owner in N<q<=sqrt(x).

**Classification:** Universal or conditional arithmetic. **Scope:** x composite; V_N(x).
**Derivation / verification:** Combine the previous two statements.
**Sources:** S06.

### PR-019-058 — If p is prime with A<p<2A, its next raw p-multiple 2p satisfies 2p>2A.

**Classification:** Universal or conditional arithmetic. **Scope:** A>=1, p prime with A<p<2A.
**Derivation / verification:** Multiply p>A by 2.
**Sources:** S06.

### PR-019-059 — For prime p, the smallest composite integer with LPF p is p^2.

**Classification:** Universal or conditional arithmetic. **Scope:** p prime.
**Derivation / verification:** Every composite owned by p has form pt with t>=p; p^2 achieves equality.
**Sources:** S06.

### PR-019-060 — For p prime, multiples kp with 2<=k<p have a prime divisor <p.

**Classification:** Universal or conditional arithmetic. **Scope:** p prime, 2<=k<p.
**Derivation / verification:** Choose a prime divisor of k.
**Sources:** S06.

### PR-019-061 — A labeled FMS cell (m,Q,r) reconstructs x=Qm+r.

**Classification:** Universal or conditional arithmetic. **Scope:** m>=1, 0<=r<m.
**Derivation / verification:** Euclidean coordinate definition.
**Sources:** S06.

### PR-019-062 — At fixed factorial anchor A and offset t, the entire lower residual vector is determined by (A,t,N).

**Classification:** Universal or conditional arithmetic. **Scope:** A=N!, 0<=t<A, 2<=m<=N.
**Derivation / verification:** Use the simultaneous translation identity at every supported modulus.
**Sources:** S06.

### PR-019-063 — If x=Qm+r, the diagonal invariant is c=(Q-1)m+r.

**Classification:** Universal or conditional arithmetic. **Scope:** m>=1, Q>=1, 0<=r<m.
**Derivation / verification:** Subtract m from x=Qm+r.
**Sources:** S06.

## 04. Complementary factors, midpoint geometry, and MUR synchronization

### PR-019-064 — If d|X, the complementary integer e=X/d satisfies de=X and e|X.

**Classification:** Universal or conditional arithmetic. **Scope:** Positive integers X,d with d|X; other restrictions stated locally.
**Derivation / verification:** The definition of divisibility supplies X=de.
**Sources:** S12.

### PR-019-065 — The factor-pair mapping d->X/d is an involution on the positive divisors of X.

**Classification:** Universal or conditional arithmetic. **Scope:** X>=1; positive d|X.
**Derivation / verification:** Apply the same division twice: X/(X/d)=d.
**Sources:** S12.

### PR-019-066 — Every positive divisor pair d,e of X with de=X satisfies min(d,e)<=sqrt(X)<=max(d,e).

**Classification:** Universal or conditional arithmetic. **Scope:** X>=1, d,e>=1, de=X.
**Derivation / verification:** If both factors exceeded sqrt(X), their product would exceed X.
**Sources:** S12.

### PR-019-067 — For composite X, LPF(X) is the least divisor greater than 1.

**Classification:** Universal or conditional arithmetic. **Scope:** Composite X>=4.
**Derivation / verification:** Any least nontrivial divisor must be prime.
**Sources:** S12.

### PR-019-068 — For composite X, X/LPF(X) is the greatest proper positive divisor.

**Classification:** Universal or conditional arithmetic. **Scope:** Composite X>=4.
**Derivation / verification:** Every proper divisor d>1 has d>=LPF(X), so X/d<=X/LPF(X).
**Sources:** S12.

### PR-019-069 — For even composite X, (2,X/2) is its least/greatest nontrivial factor pair.

**Classification:** Universal or conditional arithmetic. **Scope:** Even composite X>=4.
**Derivation / verification:** LPF(X)=2.
**Sources:** S12.

### PR-019-070 — X>=2 is prime precisely when every 2<=d<=sqrt(X) fails to divide X.

**Classification:** Universal or conditional arithmetic. **Scope:** X integer >=2.
**Derivation / verification:** A composite has a factor at most its square root; a prime has only unit/self divisors.
**Sources:** S12.

### PR-019-071 — For a semiprime X=pq with primes p<=q, the LPF/cofactor coordinates are (p,q).

**Classification:** Universal or conditional arithmetic. **Scope:** p,q primes, p<=q.
**Derivation / verification:** The least prime factor of pq is p and the quotient is q.
**Sources:** S12.

### PR-019-072 — For the square X=p^2, the LPF/cofactor pair meets at p=sqrt(X).

**Classification:** Universal or conditional arithmetic. **Scope:** p prime.
**Derivation / verification:** Divide p^2 by p.
**Sources:** S12.

### PR-019-073 — For E=2M and endpoints M-R,M+R, their full gap is G=2R.

**Classification:** Universal or conditional arithmetic. **Scope:** M>=R>=0.
**Derivation / verification:** Subtract the lower endpoint from the upper endpoint.
**Sources:** S12.

### PR-019-074 — For C=(M-R)(M+R), C=M^2-R^2.

**Classification:** Universal or conditional arithmetic. **Scope:** M>=R>=0.
**Derivation / verification:** Apply difference of squares.
**Sources:** S12.

### PR-019-075 — With E=2M and G=2R, 4C+G^2=E^2.

**Classification:** Universal or conditional arithmetic. **Scope:** M>=R>=0.
**Derivation / verification:** Multiply C=M^2-R^2 by 4 and add (2R)^2.
**Sources:** S12.

### PR-019-076 — A prime q divides either M-R or M+R precisely when R is congruent to +M or -M modulo q.

**Classification:** Universal or conditional arithmetic. **Scope:** q prime, M>=R>=0.
**Derivation / verification:** Solve each divisibility congruence for R.
**Sources:** S12.

### PR-019-077 — For odd prime q, the two radius zero classes coincide exactly when q|E.

**Classification:** Universal or conditional arithmetic. **Scope:** q odd prime, E=2M.
**Derivation / verification:** They coincide iff 2M is zero modulo q; 2 is invertible for odd q.
**Sources:** S12.

### PR-019-078 — For odd prime q, the number of distinct forbidden radius classes is 1 if q|E and 2 otherwise.

**Classification:** Universal or conditional arithmetic. **Scope:** q odd prime, E=2M.
**Derivation / verification:** Count residues {+M,-M} modulo q.
**Sources:** S12.

### PR-019-079 — The complete-period fraction of allowed radius classes at odd q is 1-nu_q(E)/q.

**Classification:** Universal or conditional arithmetic. **Scope:** q odd prime, E=2M.
**Derivation / verification:** There are q residue classes and nu_q(E) forbidden classes.
**Sources:** S12.

### PR-019-080 — For E=N! with N>=3 and odd prime q<=N, q|M=E/2.

**Classification:** Universal or conditional arithmetic. **Scope:** E=N!, N>=3, M=N!/2, q odd prime <=N.
**Derivation / verification:** Because q|N! and q is coprime to 2, q divides N!/2.
**Sources:** S12.

### PR-019-081 — For those factorial target prime fibers, q|(M-R) iff q|(M+R).

**Classification:** Universal or conditional arithmetic. **Scope:** E=N!, N>=3, q odd prime <=N.
**Derivation / verification:** Both endpoint residues equal -R and +R with q|M.
**Sources:** S12.

## 05. Composite multiplier and exact primorial lift counts

### PR-019-082 — A=W*Gamma.

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Gamma is defined as the exact integer quotient A/W.
**Sources:** S11,S09,S10.

### PR-019-083 — Gamma=product of composite integers c with 4<=c<=N.

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Factor N! as the product of prime terms times the composite terms.
**Sources:** S11,S09,S10.

### PR-019-084 — Gamma=product_(prime p<=N) p^(v_p(N!)-1).

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Subtract the squarefree primorial valuation one from each factorial valuation.
**Sources:** S11,S09,S10.

### PR-019-085 — v_p(N!)=sum_(k>=1) floor(N/p^k), for prime p<=N.

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Count factorial factors contributing each p-power.
**Sources:** S11.

### PR-019-086 — At prime N, Gamma_N=Gamma_(N-1).

**Classification:** Universal arithmetic. **Scope:** Prime integer N>=3.
**Derivation / verification:** N enters N! and primorial W with matching factor N.
**Sources:** S11.

### PR-019-087 — At composite N, Gamma_N=N*Gamma_(N-1).

**Classification:** Universal arithmetic. **Scope:** Composite integer N>=4.
**Derivation / verification:** Factorial gains factor N while the prime-support product is fixed.
**Sources:** S11.

### PR-019-088 — Every [jA,(j+1)A) partitions into Gamma complete W-blocks.

**Classification:** Universal arithmetic. **Scope:** N>=2, j>=0.
**Derivation / verification:** A=Gamma W and the intervals [jA+kW,jA+(k+1)W) partition it.
**Sources:** S11,S10.

### PR-019-089 — The structural PrefixFilter B_W(r)=1 iff gcd(r,W)=1 has phi(W) allowed classes in each W-period.

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Euler totient counts the reduced residue classes.
**Sources:** S11,S09,S10.

### PR-019-090 — Every factorial WaveSet has Q_A=Gamma*phi(W)=A*phi(W)/W allowed offsets.

**Classification:** Universal arithmetic. **Scope:** Integer cutoff N>=2; A=N!, W=product of primes p<=N, Gamma=A/W.
**Derivation / verification:** Sum Gamma identical reduced-residue periods.
**Sources:** S09,S10,S11.

### PR-019-091 — For each reduced residue a modulo W, the supported offsets a+kW with 0<=k<Gamma give exactly Gamma lifts.

**Classification:** Universal arithmetic. **Scope:** 0<=a<W; gcd(a,W)=1.
**Derivation / verification:** Take one representative per W-block.
**Sources:** S09,S10,S11.

### PR-019-092 — For a higher prime q>N, gcd(q,W)=gcd(q,A)=1.

**Classification:** Universal arithmetic. **Scope:** q prime, q>N.
**Derivation / verification:** q exceeds every prime factor of W and N!.
**Sources:** S09,S10,S11.

### PR-019-093 — At a fixed reduced residue a, the congruence q|(jA+a+kW) selects exactly one k class modulo q.

**Classification:** Universal arithmetic. **Scope:** q>N prime; 0<=a<W, gcd(a,W)=1; j>=0.
**Derivation / verification:** Invert W modulo the prime q.
**Sources:** S09,S10,S11.

### PR-019-094 — Among Gamma consecutive lift indices, that q-class occurs floor(Gamma/q) or ceil(Gamma/q) times.

**Classification:** Universal arithmetic. **Scope:** q>N prime; fixed reduced residue and j>=0.
**Derivation / verification:** Write Gamma=aq+rho and count the incomplete period.
**Sources:** S09,S10,S11.

### PR-019-095 — The raw q-shadow per WaveSet has a phase-independent full-block bulk floor(Gamma/q)*phi(W).

**Classification:** Universal arithmetic. **Scope:** q>N prime.
**Derivation / verification:** Each reduced residue contributes floor(Gamma/q) complete hits.
**Sources:** S09,S11.

### PR-019-096 — For N=5, (A,W,Gamma,phi(W),Q_A)=(120,30,4,8,32).

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=5.
**Derivation / verification:** Compute 5!, 2*3*5, and phi(30)=8.
**Sources:** S11,S07,S08.

### PR-019-097 — For N=7, (A,W,Gamma,phi(W),Q_A)=(5040,210,24,48,1152).

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=7.
**Derivation / verification:** Compute 7!/210=24 and phi(210)=48.
**Sources:** S07,S08.

### PR-019-098 — For N=8, (A,W,Gamma,phi(W),Q_A)=(40320,210,192,48,9216).

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=8.
**Derivation / verification:** Compute 8!/210=192 and 192*48=9216.
**Sources:** S07,S08.

### PR-019-099 — For N=9, (A,W,Gamma,phi(W),Q_A)=(362880,210,1728,48,82944).

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=9.
**Derivation / verification:** Compute 9!/210=1728 and 1728*48=82944.
**Sources:** S07,S08.

### PR-019-100 — For N=10, (A,W,Gamma)=(3628800,210,17280).

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=10.
**Derivation / verification:** Prime-support product is 210 and 10!/210=17280.
**Sources:** S11,S07,S08.

### PR-019-101 — For N=11, Gamma_11=Gamma_10=17280 while W_11=2310.

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=11.
**Derivation / verification:** Apply the prime recurrence at 11.
**Sources:** S11,S07,S08.

### PR-019-102 — For N=12, Gamma_12=207360 while W_12=2310.

**Classification:** Universal arithmetic. **Scope:** Finite arithmetic N=12.
**Derivation / verification:** Apply the composite recurrence Gamma_12=12*Gamma_11.
**Sources:** S11,S07,S08.

## 06. Exact higher-prime raw-shadow phase and remainder flicker

### PR-019-103 — A relative channel r is q-struck in segment j iff q|(jA+r).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Definition of a q-divisibility incidence.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-104 — For fixed relative r, q|(jA+r) iff j congruent to -r*A^(-1) modulo q.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Invert A modulo q using gcd(A,q)=1.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-105 — Each fixed relative channel has one raw q-strike per q consecutive segment indices.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Exactly one residue class j modulo q solves the phase equation.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-106 — H_q(j)=sum_(0<=r<A, gcd(r,W)=1) 1_(q|(jA+r)).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** This is the finite exact raw-shadow count by relative offset.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-107 — C_W(x)=sum_(d|W) mu(d)*floor(x/d) for integer x>=0.

**Classification:** Universal arithmetic. **Scope:** x>=0, W squarefree positive.
**Derivation / verification:** Use 1_(gcd(t,W)=1)=sum_(d|gcd(t,W))mu(d) and interchange sums.
**Sources:** S09.

### PR-019-108 — For nonnegative j, H_q(j)=C_W(floor(((j+1)A-1)/q))-C_W(floor((jA-1)/q)).

**Classification:** Universal arithmetic. **Scope:** j>=1; q>N prime; A>=2.
**Derivation / verification:** Count t with jA<=qt<(j+1)A, and use gcd(qt,W)=gcd(t,W).
**Sources:** S09.

### PR-019-109 — For j=0, H_q(0)=C_W(floor((A-1)/q)).

**Classification:** Universal arithmetic. **Scope:** j=0; q>N prime.
**Derivation / verification:** The lower endpoint is zero and t begins at 1 for coprime counting.
**Sources:** S09.

### PR-019-110 — H_q(j+q)=H_q(j).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Translate segment by qA; q-divisibility is unchanged and W divides A.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-111 — sum_(s=0..q-1) H_q(j+s)=Q_A.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Every reduced relative channel appears exactly once at a q-struck segment index per q-block.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-112 — The raw q-shadow cycle average is Q_A/q.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Divide the exact cycle sum by q.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-113 — Writing Gamma=a_q*q+rho_q, 0<=rho_q<q, gives a_q=floor(Gamma/q) and rho_q=Gamma mod q.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Apply division with remainder to Gamma.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-114 — H_q(j)=a_q*phi(W)+E_q(j), with integer 0<=E_q(j)<=phi(W).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Each reduced W-channel receives a_q or a_q+1 hits among Gamma lifts.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-115 — sum_(s=0..q-1) E_q(j+s)=rho_q*phi(W).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Subtract q*a_q*phi(W) from the raw cycle conservation law.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-116 — The raw q-shadow has the uniform bounds a_q*phi(W)<=H_q(j)<=(a_q+1)*phi(W).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Bound the E_q remainder between zero and phi(W).
**Sources:** S09,S10,S11,S07,S08.

### PR-019-117 — |H_q(j+1)-H_q(j)|<=phi(W).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Each allowed W-channel hit count changes by at most one between segments.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-118 — |H_q(j+1)-H_q(j)|/Q_A<=1/Gamma=W/A.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Divide the previous bound by Gamma*phi(W)>0.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-119 — Delta H_q(j)=H_q(j+1)-H_q(j)=E_q(j+1)-E_q(j).

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** The full-cycle bulk a_q*phi(W) cancels from adjacent segment counts.
**Sources:** S09,S10,S11,S07,S08.

### PR-019-120 — The residue E_q(j) has period dividing q.

**Classification:** Universal arithmetic. **Scope:** N>=2; A=N!, W=N#, Gamma=A/W; j>=0; q>N prime; B_W denotes coprimality to W.
**Derivation / verification:** Subtract the constant a_q*phi(W) from the q-periodic H_q(j).
**Sources:** S09,S10,S11,S07,S08.

### PR-019-121 — For N=5, q=7, the raw H_q(j) values over j=0,...,6 are (5,4,5,4,5,4,5).

**Classification:** Universal arithmetic. **Scope:** Independent finite enumeration N=5,q=7,j=0,...,6.
**Derivation / verification:** Direct enumeration of the 32 reduced W=30 channels and their q-strikes.
**Sources:** S09,S07,S08.

### PR-019-122 — For N=5, q=7, the seven counts sum to 32=Q_A.

**Classification:** Universal arithmetic. **Scope:** Independent finite enumeration N=5,q=7.
**Derivation / verification:** 5+4+5+4+5+4+5=32.
**Sources:** S09,S07,S08.

### PR-019-123 — For N=5, q=11, the raw H_q(j) values over j=0,...,10 are (2,4,3,3,3,2,3,3,3,4,2).

**Classification:** Universal arithmetic. **Scope:** Independent finite enumeration N=5,q=11.
**Derivation / verification:** Direct enumeration of the 32 reduced channels; sum is 32.
**Sources:** S09,S07,S08.

## 07. Realized segment bitmap, turnover and prime fraction

### PR-019-124 — S_j={r in [0,A):gcd(r,W)=1 and jA+r prime}.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Definition of the realized one-sided prime bitmap.
**Sources:** S10,S07,S08.

### PR-019-125 — P_j=|S_j| and F_j=Q_A-P_j.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Partition the Q_A structurally allowed slots into prime-realized and composite-realized slots.
**Sources:** S10,S07,S08.

### PR-019-126 — f_j=F_j/Q_A=1-P_j/Q_A.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Normalize the preceding finite partition.
**Sources:** S10,S07,S08.

### PR-019-127 — F_(j+1)-F_j=P_j-P_(j+1).

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Cancel the shared Q_A in the adjacent differences.
**Sources:** S10,S07,S08.

### PR-019-128 — Delta f_j=(P_j-P_(j+1))/Q_A.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Divide the preceding equation by Q_A.
**Sources:** S10,S07,S08.

### PR-019-129 — L_j=|S_j\S_(j+1)| and R_j=|S_(j+1)\S_j| define loss and recovery counts.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Finite set differences identify channels whose primality bits change.
**Sources:** S10,S07,S08.

### PR-019-130 — P_(j+1)-P_j=R_j-L_j.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Decompose each bitmap into its intersection and one-sided difference.
**Sources:** S10,S07,S08.

### PR-019-131 — Delta f_j=(L_j-R_j)/Q_A.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Substitute the loss/recovery decomposition into net drift.
**Sources:** S10,S07,S08.

### PR-019-132 — |S_j triangle S_(j+1)|=L_j+R_j.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** The symmetric difference is the disjoint union of the two one-sided differences.
**Sources:** S10,S07,S08.

### PR-019-133 — chi_j=(L_j+R_j)/Q_A is the normalized bitmap turnover.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Normalize the symmetric-difference cardinality.
**Sources:** S10,S07,S08.

### PR-019-134 — chi_j>=|Delta f_j|.

**Classification:** Exact finite-set arithmetic. **Scope:** Factorial segment length A=N!, Q_A constant; S_j subset of reduced relative offsets.
**Derivation / verification:** Apply the triangle inequality |L-R|<=L+R.
**Sources:** S10,S07,S08.

### PR-019-135 — If L_j=R_j>0, the net drift equals 0 while turnover equals 2L_j/Q_A>0.

**Classification:** Exact finite-set arithmetic. **Scope:** Finite bitmaps S_j,S_(j+1) with loss L_j=R_j>0.
**Derivation / verification:** Evaluate both formulas under the stated equal-loss/equal-recovery hypothesis.
**Sources:** S10,S07,S08.

## 08. First-owner mass, square frontiers, and segment transfer

### PR-019-136 — A composite x has LPF q precisely when x=qt with t>=q and every prime p<q fails to divide t.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** x composite, q prime.
**Derivation / verification:** Factor x by q and use the definition of its least prime factor.
**Sources:** S09.

### PR-019-137 — D_q(j)=#{t: jA<=qt<(j+1)A, t>=q, minFac(t)>=q}.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** q>N prime; minFac(t) for positive t>=q.
**Derivation / verification:** Count the q-owned composites using the equivalent cofactor criterion.
**Sources:** S09.

### PR-019-138 — An LPF q owner appears only at composite x>=q^2.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Use x=qt with t>=q.
**Sources:** S09,S10,S06.

### PR-019-139 — A segment admitting q-owned composites must satisfy q^2<(j+1)A.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Any member x is below the right endpoint and at least q^2.
**Sources:** S09,S10,S06.

### PR-019-140 — The active first-owner prime set in WaveSet j is contained in {q:q^2<(j+1)A}.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Apply the previous inequality to each active q.
**Sources:** S09,S10,S06.

### PR-019-141 — D_j=sum_(active primes q>N) D_q(j) is an exact count of eligible composites owned beyond W.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Unique least-prime-factor ownership partitions the base-safe composite population.
**Sources:** S09,S10,S06.

### PR-019-142 — T_j=D_(j+1)-D_j=sum_q[D_q(j+1)-D_q(j)] after extending the finitely supported q-sums by zeros.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Exchange finite sums and subtract.
**Sources:** S09,S10,S06.

### PR-019-143 — The frontier of q-square first activation between consecutive segment starts is jA<=q^2<(j+1)A.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** This is exact membership of q^2 in the half-open segment.
**Sources:** S09,S10,S06.

### PR-019-144 — The corresponding real frontier interval is sqrt(jA)<=q<sqrt((j+1)A).

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Take nonnegative square roots of the inequalities.
**Sources:** S09,S10,S06.

### PR-019-145 — The frontier real width equals sqrt(A)/(sqrt(j+1)+sqrt(j)).

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Rationalize sqrt(A)(sqrt(j+1)-sqrt(j)).
**Sources:** S09,S10,S06.

### PR-019-146 — For fixed A>0, the frontier real width decreases as j increases.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** The denominator sqrt(j+1)+sqrt(j) increases.
**Sources:** S09,S10,S06.

### PR-019-147 — The frontier prime count equals #{q prime: jA<=q^2<(j+1)A}.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** Enumerate the primes in the exact square-cutoff interval; endpoints stay half-open.
**Sources:** S09,S10,S06.

### PR-019-148 — If j+1<A, every active q satisfies q<A.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** N>=2; A=N!, q>N prime, segment [jA,(j+1)A).
**Derivation / verification:** The active bound q<sqrt((j+1)A)<A follows from j+1<A.
**Sources:** S09,S10,S06.

### PR-019-149 — For A<=x<A^2 and composite x, LPF(x)<A.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** A>=2 and composite x with A<=x<A^2.
**Derivation / verification:** LPF(x)<=sqrt(x)<A.
**Sources:** S09,S10.

### PR-019-150 — For semiprime x=qr with prime q<=r, LPF(x)=q and GPF(x)=r.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** q,r primes, q<=r.
**Derivation / verification:** A product of two primes has exactly those prime factors.
**Sources:** S09,S06.

### PR-019-151 — For nth prime r=p_n, the mixed semiprimes p_i*r with i<n are n-1 distinct products; r^2 adds the square.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** r=p_n, indexed n>=1.
**Derivation / verification:** The n-1 preceding primes each yield one distinct mixed factorization; the square is a further product.
**Sources:** S09,S06.

### PR-019-152 — For Goldbach paired endpoints L=M-R,U=M+R, L*U=M^2-R^2.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** M>=R>=0.
**Derivation / verification:** Difference of squares.
**Sources:** S09.

### PR-019-153 — The paired base-safe radius condition gcd(L,W)=gcd(U,W)=1 is equivalent to gcd(M^2-R^2,W)=1.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** M>=R>=0, W positive.
**Derivation / verification:** An integer is coprime to W iff each factor is coprime to W.
**Sources:** S09.

### PR-019-154 — The q-minimum-owner disjoint assignment on paired base-safe cells yields D(E;W)=sum_q |D_q(E;W)|.

**Classification:** Conditional arithmetic / exact finite counting. **Scope:** Fixed finite paired physical domain, base-safe L,U, and deterministic first-owner tie rule.
**Derivation / verification:** Assign every blocked paired position to the minimum active first-owner stage, with a fixed tie convention.
**Sources:** S09.

## 09. Conditional margin propagation and finite owner-capacity calculus

### PR-019-155 — M_(j+1)-M_j=(A_(j+1)-A_j)-(D_(j+1)-D_j).

**Classification:** Conditional algebra. **Scope:** Finite paired candidate masses A_j and owner counts D_j with 0<=D_j<=A_j; margin M_j=A_j-D_j.
**Derivation / verification:** Subtract the two definitions M_i=A_i-D_i.
**Sources:** S09,S10,S07,S08.

### PR-019-156 — If M_j>0 and D_(j+1)-D_j<A_(j+1)-A_j+M_j, then M_(j+1)>0.

**Classification:** Conditional algebra. **Scope:** Finite paired candidate masses A_j and owner counts D_j with 0<=D_j<=A_j; margin M_j=A_j-D_j.
**Derivation / verification:** Rearrange the hypothesis to A_(j+1)-D_(j+1)>0.
**Sources:** S09,S10,S07,S08.

### PR-019-157 — If A_(j+1)=A_j and T_j=D_(j+1)-D_j<M_j, then M_(j+1)>0.

**Classification:** Conditional algebra. **Scope:** Finite paired candidate masses A_j and owner counts D_j with 0<=D_j<=A_j; margin M_j=A_j-D_j.
**Derivation / verification:** Specialize the preceding implication to equal capacities.
**Sources:** S09,S10,S07,S08.

### PR-019-158 — If M_j=A_j-D_j>0 for finite A_j,D_j with D_j<=A_j, the survivor count A_j-D_j is positive.

**Classification:** Conditional algebra. **Scope:** Finite paired candidate masses A_j and owner counts D_j with 0<=D_j<=A_j; margin M_j=A_j-D_j.
**Derivation / verification:** Disjoint owner partition leaves exactly the complementary number of candidate cells.
**Sources:** S09,S10,S07,S08.

### PR-019-159 — The one-sided raw shadow H_q(j) includes every q-divisible reduced slot; the first-owner count D_q(j) is bounded by H_q(j).

**Classification:** Conditional algebra. **Scope:** Positive q>N; q-owned first-owner fibers defined within same WaveSet.
**Derivation / verification:** First-owner incidence is a subset of raw incidence.
**Sources:** S09.

### PR-019-160 — The raw union count is at most the sum of individual raw q-shadow counts across a finite q inventory.

**Classification:** Conditional algebra. **Scope:** Fixed finite q inventory and finite candidate universe.
**Derivation / verification:** Each union member contributes to at least one incidence summand.
**Sources:** S09,S10.

### PR-019-161 — The disjoint first-owner union count equals the sum of the first-owner fiber counts.

**Classification:** Conditional algebra. **Scope:** Fixed finite eligible owner family and deterministic ownership rule.
**Derivation / verification:** Unique owner labels make pairwise intersections empty.
**Sources:** S09,S10.

### PR-019-162 — The difference between raw incidence mass and unique first-owner union mass is the exact repeated-incidence excess.

**Classification:** Conditional algebra. **Scope:** Finite q family; raw incidence multiplicity defined at every covered cell.
**Derivation / verification:** Sum pointwise multiplicity minus 1 for each covered position.
**Sources:** S09,S10.

## 10. Independent finite verification receipts

### PR-019-163 — For all integer x from 1 through 1000 and q from 1 through 20, the enumerated modulus count equals floor(x/q)-floor(x/(q+1)).

**Classification:** Independent finite exact enumeration. **Scope:** 20,000 finite (x,q) cases.
**Derivation / verification:** Enumerated m=1,...,x and tested floor(x/m)=q against the floor-difference formula.
**Sources:** S01,S02.

### PR-019-164 — For N in {5,7,8,9}, tested higher primes q in the first five primes exceeding N satisfy H_q(j+q)=H_q(j) for every j=0,...,q.

**Classification:** Independent finite exact enumeration. **Scope:** 20 tested (N,q) pairs, segment indices 0 through 2q.
**Derivation / verification:** Directly scanned all 0<=r<N! with gcd(r,N#)=1 for two q-cycles.
**Sources:** S09,S10,S07,S08.

### PR-019-165 — For those 20 tested (N,q) cases, sum_(j=0..q-1)H_q(j)=Gamma_N*phi(N#).

**Classification:** Independent finite exact enumeration. **Scope:** 20 finite (N,q) checks.
**Derivation / verification:** Summed enumerated per-segment raw strike counts and compared with exact conditional population.
**Sources:** S09,S07,S08.

### PR-019-166 — For those 20 tested (N,q) cases, H_q(j)=floor(Gamma_N/q)*phi(W)+E_q(j) with 0<=E_q(j)<=phi(W).

**Classification:** Independent finite exact enumeration. **Scope:** 20 finite (N,q) checks.
**Derivation / verification:** Enumerated H and computed the bulk/remainder decomposition.
**Sources:** S09,S07,S08.

### PR-019-167 — For those 20 tested (N,q) cases, the q-cycle remainder sum equals (Gamma_N mod q)*phi(W).

**Classification:** Independent finite exact enumeration. **Scope:** 20 finite (N,q) checks.
**Derivation / verification:** Subtracted the constant bulk from all cycle counts.
**Sources:** S09,S07,S08.

### PR-019-168 — For those 20 tested (N,q) cases, every adjacent difference obeys |H_q(j+1)-H_q(j)|<=phi(W).

**Classification:** Independent finite exact enumeration. **Scope:** 20 finite (N,q) checks.
**Derivation / verification:** Computed differences across both enumerated cycles.
**Sources:** S09,S07,S08.

## Verification and source-scope closure

**Independent bounded tests:** 20,000 `(x,q)` quotient-band cases (`1<=x<=1000`, `1<=q<=20`); 20 `(N,q)` shadow-cycle combinations (`N=5,7,8,9` and the first five primes greater than `N`), each tested through `j=0,...,2q` with exact integer arithmetic.

**Structural interfaces:** An exact raw `q`-strike cycle and the corresponding OMC least-prime-factor owner count are distinct counts. The stated positive-margin propagation implications are conditional algebraic results, and the WaveSet test plan is a reproducible experiment specification. The archive preserves the separation of Full Modular Signature quotient-band cells, prime-source complement points, the physical MUR pair universe, and the Track A future-WaveSet transfer problem.

**Lean evidence:** The assigned sources for this batch document mathematical identities and proposed experiment/formalization paths; mathematical proof classifications here rest on the displayed arithmetic derivations and independent finite checks rather than an attributed new module build.

**Record total:** 168. **Source count:** 12. **Manifest allocation:** 163,313 bytes.
