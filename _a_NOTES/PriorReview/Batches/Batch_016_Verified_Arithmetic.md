# Batch 016 — Verified Arithmetic and Theorem Records

**LedgerLog manifest batch:** 016 · **Source dates:** 2026-09-25 to 2026-09-26 · **Assigned sources:** 12 · **Manifest size:** 112,328 bytes

**Evidence conventions.** *Arithmetic identity* denotes a statement verified by the displayed elementary derivation and hypotheses. *Conditional* denotes a result valid when its stated antecedents hold. *Source-reported Lean theorem/build* denotes the exact dated compilation or theorem account in the assigned checkpoint. *Exact finite arithmetic* denotes the stated numerical input and domain. The last dated source determines the scope of the September 26 zero-fiber period and tail-depth statements.

## Source register

| Ref | Date | Assigned source | File type |
|---|---|---|---|
| S01 | 2026-09-25 | [5UP_Lean_Path_Checkpoint_2026-09-25_OwnerCutoff_SquareGap.md](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view) | MD |
| S02 | 2026-09-25 | [5UP_LeanLedger_Update_FiberSpace-Sept25_V1_3_2026-09-25.json](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view) | JSON |
| S03 | 2026-09-25 | [5UP_LeanLedger_Update_FiberSpace-Sept25_V1_3_2026-09-25.md](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view) | MD |
| S04 | 2026-09-25 | [5UP_TrackB_Countercase_Ray_IDEA_2026-09-25.json](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view) | JSON |
| S05 | 2026-09-25 | [5UP_TrackB_Countercase_Ray_Lean_Path_2026-09-25.md](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view) | MD |
| S06 | 2026-09-25 | [5UP_Math_Ideas_Primorial_AntiShield_2026-09-25.json](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view) | JSON |
| S07 | 2026-09-25 | [5UP_Ledger_Checkpoint_Primorial_AntiShield_2026-09-25.md](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view) | MD |
| S08 | 2026-09-25 | [5UP_Arbitrary_Anchor_Bracket_IDEA_2026-09-25.json](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view) | JSON |
| S09 | 2026-09-25 | [5UP_Arbitrary_Anchor_Bracket_Lean_Path_2026-09-25.md](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view) | MD |
| S10 | 2026-09-25 | [Modular_Signature_Full_Text_Audit_v1_2026-09-25.md](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view) | MD |
| S11 | 2026-09-26 | [5UP_MUR_Zero_Fiber_Idea_2026-09-26_V4.json](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view) | JSON |
| S12 | 2026-09-26 | [5UP_MUR_Zero_Fiber_Conversation_2026-09-26_V4.md](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view) | MD |

## Definitions and domains

- All divisors and modular bases in the elementary `Nat` formulas are positive; signed reflections can equivalently be interpreted in congruence classes or `ZMod`.
- $E=2M$ is an even Goldbach target with $M\ge3$ in the stated physical half-domain; $L=M-R$ and $U=M+R$ are endpoints.
- For paired-safe primorial rays take $N\ge2$. $P_N=\prod_{p\le N,\ p\ \mathrm{prime}}p$ is the prime-cutoff primorial; $a_{M,N}$ is the paired-safe canonical CRT residue when selected as in the sources.
- $q$ denotes a quotient when paired with $(B,r)$, and a prime when used as a divisor/owner subscript; $Q_d$ denotes the Euclidean quotient at modulus $d$.
- $\operatorname{AntiShieldAllBlocked}(M,N)$ is the source-defined hypothetical finite all-blocked condition; its consequences are recorded with that hypothesis.
- $T_j$ in finite inclusion–exclusion denotes the sum of cardinalities of all $j$-fold intersections in the explicitly named family. All alternating cardinality formulas are integer identities.


## I. Quotient–remainder and arbitrary-anchor arithmetic

### PR-016-001 — Euclidean coordinate reconstruction

**Statement.** For integers $A\ge0$, $d\ge1$, write $Q_d(A)=\lfloor A/d\rfloor$ and $r_d(A)=A\bmod d$. Then $A=dQ_d(A)+r_d(A)$ with $0\le r_d(A)<d$.

**Derivation / evidence.** Euclidean division with positive divisor $d$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view), [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-002 — Single labelled coordinate reconstructs the integer

**Statement.** For a known $d\ge1$, $(Q_d(A),r_d(A))=(q,r)$ determines $A=dq+r$.

**Derivation / evidence.** Substitution into the unique Euclidean decomposition.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-003 — Rebase between arbitrary moduli

**Statement.** For $d,m\ge1$, the coordinate $(Q_d(A),r_d(A))=(q,r)$ determines $A\bmod m=(dq+r)\bmod m$ and $Q_m(A)=\lfloor(dq+r)/m\rfloor$.

**Derivation / evidence.** Reconstruct $A$ and perform Euclidean division by $m$.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-004 — Half-open bracket

**Statement.** For $A\ge0$, $B\ge1$, $q=\lfloor A/B\rfloor$: $qB\le A<(q+1)B$.

**Derivation / evidence.** Write $A=qB+r$, $0\le r<B$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-005 — Reverse bracket distance

**Statement.** For $A=qB+r$ and $0\le r<B$, set $s=(q+1)B-A$. Then $s=B-r$ and $r+s=B$.

**Derivation / evidence.** Subtract the reconstruction equality from $(q+1)B$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-006 — Anchor phase for divisors of a base

**Statement.** For $A\ge0$, $d,B\ge1$ with $d\mid B$, $A\bmod d=(A\bmod B)\bmod d$.

**Derivation / evidence.** The difference $A-(A\bmod B)$ is a multiple of $B$ and therefore of $d$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-007 — Additive phase walk

**Statement.** For $A,t\ge0$, $d\mid B$, $d,B\ge1$: $(A+t)\bmod d=((A\bmod B)+t)\bmod d$.

**Derivation / evidence.** Apply the divisor-phase congruence and add $t$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-008 — Zero-anchor translation

**Statement.** For $A=kB$, $d\mid B$, $k,t\ge0$: $(A+t)\bmod d=t\bmod d$.

**Derivation / evidence.** $d$ divides $kB$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-009 — General anchor block phase

**Statement.** For $A,k,t\ge0$ and $d\ge1$, $(kA+t)\bmod d=(k(A\bmod d)+t)\bmod d$.

**Derivation / evidence.** $A\equiv A\bmod d\pmod d$; multiply by $k$ and add $t$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-010 — General anchor block-index period

**Statement.** For $d\ge1$, the sequence $r_k=(kA+t)\bmod d$ has least positive period $h_d=d/\gcd(A,d)$.

**Derivation / evidence.** A shift by $h$ preserves phase exactly when $d\mid hA$; the least positive such $h$ is $d/\gcd(A,d)$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-011 — Nested quotient-counter rebase

**Statement.** For $B,c\ge1$, $X=qB+r$, $0\le r<B$, and $q=cQ+s$, $0\le s<c$, one has $X=Q(cB)+(sB+r)$ and $0\le sB+r<cB$.

**Derivation / evidence.** Substitute $q=cQ+s$; the remainder upper bound follows from $s\le c-1$ and $r\le B-1$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-012 — Addition with carry

**Statement.** For $d\ge1$, $a=dq_a+r_a$, $b=dq_b+r_b$, $0\le r_a,r_b<d$, define $c=\lfloor(r_a+r_b)/d\rfloor\in\{0,1\}$. Then $QR_d(a+b)=(q_a+q_b+c,(r_a+r_b)\bmod d)$.

**Derivation / evidence.** Add the two Euclidean expansions and divide the residual sum by $d$.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).

### PR-016-013 — Successor rollover

**Statement.** For $d\ge2$ and $QR_d(n)=(q,r)$: if $r<d-1$, then $QR_d(n+1)=(q,r+1)$; if $r=d-1$, then $QR_d(n+1)=(q+1,0)$.

**Derivation / evidence.** Add $1$ to $dq+r$ and carry precisely at $r=d-1$.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).

### PR-016-014 — Shifted first modulo class

**Statement.** For $x=A+t$ and $d\ge1$, $d\mid x\iff t\equiv-A\pmod d$.

**Derivation / evidence.** Reduce $A+t$ modulo $d$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-015 — Reflected endpoint class

**Statement.** For target $E$, $x=A+t$ and $d\ge1$, $d\mid(E-x)\iff t\equiv E-A\pmod d$.

**Derivation / evidence.** Rearrange $E-A-t\equiv0\pmod d$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-016 — Coincidence of reflected zero classes

**Statement.** For $d\ge1$, the two classes $t\equiv-A\pmod d$ and $t\equiv E-A\pmod d$ coincide exactly when $d\mid E$.

**Derivation / evidence.** The two residue values differ by $E$ modulo $d$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-017 — Two endpoint zero residues

**Statement.** For $x+y=E$ and $d\ge1$, $x\bmod d=0$ exactly when $x\equiv0\pmod d$; $y\bmod d=0$ exactly when $x\equiv E\pmod d$.

**Derivation / evidence.** Use $y=E-x$ to transport the complement residue.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-018 — Arithmetic shadow and proper divisor

**Statement.** For integer $k\ge2$, let $S_k=\{kt:t\ge2\}$. For $n\ge2$, $n$ is prime exactly when $n\in\{2,3,\dots\}\setminus\bigcup_{2\le k<n}S_k$.

**Derivation / evidence.** A composite $n$ has a proper factor $k\ge2$ and cofactor $t\ge2$; such a factorization characterizes composites.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).

### PR-016-019 — Prime full-signature shape

**Statement.** For a prime $P$, $QR_p(P)$ at prime-indexed $p<P$ has a positive residue; $QR_P(P)=(1,0)$; and $QR_p(P)=(0,P)$ for prime-indexed $p>P$.

**Derivation / evidence.** Use prime divisibility for smaller $p$, direct division at $p=P$, and $P<p$ for larger $p$.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).


## II. Factorial, primorial, CRT orbit, and wavelength identities

### PR-016-020 — Factorial support

**Statement.** For integers $n\ge1$ and $1\le d\le n$, $d\mid n!$.

**Derivation / evidence.** $d$ is a factor of the factorial product.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-021 — Factorial coordinate at a supported modulus

**Statement.** For $1\le d\le n$, $QR_d(n!)=(n!/d,0)$.

**Derivation / evidence.** Factorial support makes the quotient exact and remainder zero.

**Scope:** Arithmetic identity. **Sources:** [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-022 — Factorial control of lower phases

**Statement.** For $1\le d\le n$ and $A\ge0$, $A\bmod d=(A\bmod n!)\bmod d$.

**Derivation / evidence.** Apply arbitrary-base divisor-phase transport with $B=n!$.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-023 — Factorial phase of a forward walk

**Statement.** For $1\le d\le n$, $(A+t)\bmod d=((A\bmod n!)+t)\bmod d$.

**Derivation / evidence.** Apply addition to the factorial phase reduction.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-024 — Factorial successor odometer

**Statement.** For $n\ge1$, $X=q(n!)+r$, $0\le r<n!$, $q=(n+1)Q+s$, $0\le s<n+1$, one has $X=Q(n+1)!+[s(n!)+r]$.

**Derivation / evidence.** Use $(n+1)!=(n+1)n!$ in the nested-counter rebase.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-025 — Prime-product successor odometer

**Statement.** For consecutive indexed prime products $P_{j+1}=p_{j+1}P_j$, $X=qP_j+r$ with $q=p_{j+1}Q+s$ yields $X=QP_{j+1}+(sP_j+r)$.

**Derivation / evidence.** Apply the nested-counter formula with $c=p_{j+1}$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-026 — Shared gcd phase of two anchor bases

**Statement.** For $F,P\ge1$, $g=\gcd(F,P)$ and $A\ge0$, $(A\bmod F)\bmod g=(A\bmod P)\bmod g=A\bmod g$.

**Derivation / evidence.** The gcd divides both bases.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-027 — CRT common-phase necessity

**Statement.** For positive $F,P$ and congruences $x\equiv a\pmod F$, $x\equiv b\pmod P$, solvability implies $a\equiv b\pmod{\gcd(F,P)}$.

**Derivation / evidence.** Reduce both congruences modulo the gcd.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-028 — Generalized two-modulus CRT compatibility

**Statement.** For positive $F,P$, the pair of congruences $x\equiv a\pmod F$, $x\equiv b\pmod P$ is solvable exactly when $a\equiv b\pmod{\gcd(F,P)}$; the solution is unique modulo $\operatorname{lcm}(F,P)$.

**Derivation / evidence.** Bezout reduction of the difference equation and uniqueness of simultaneous periods.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-029 — Residue-inventory period

**Statement.** For a fixed finite set $D$ of positive moduli, the vector $R_D(x)=(x\bmod d)_{d\in D}$ has least positive period $L_D=\operatorname{lcm}(D)$, with $\operatorname{lcm}(\varnothing)=1$.

**Derivation / evidence.** A translation by $h>0$ fixes each coordinate exactly when every $d\in D$ divides $h$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-030 — Full-modulus residue period

**Statement.** For fixed $n\ge2$, $D_n=\{2,\ldots,n\}$ has least residue-vector period $\operatorname{lcm}(2,\ldots,n)$.

**Derivation / evidence.** Specialize the finite-inventory period theorem.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-031 — Factorial as a complete common period

**Statement.** For $n\ge2$, $\operatorname{lcm}(2,\ldots,n)\mid n!$, so translation by $n!$ preserves the entire fixed-inventory remainder vector.

**Derivation / evidence.** Every index $2\le d\le n$ divides $n!$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-032 — Prime-inventory CRT period

**Statement.** For a finite set $P$ of distinct primes, $R_P$ has least period $\prod_{p\in P}p$. In particular, primes $p\le n$ yield the primorial $n\#$.

**Derivation / evidence.** Distinct primes are pairwise coprime; their lcm is their product.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-033 — Joint block-index period for an arbitrary anchor

**Statement.** For a fixed finite positive-modulus inventory $D$, $A\ge0$, and $L=\operatorname{lcm}(D)$, the vector $R_D(kA+t)$ has least positive block-index period $H=L/\gcd(A,L)=\operatorname{lcm}_{d\in D}[d/\gcd(A,d)]$.

**Derivation / evidence.** All coordinate phases return exactly when $L\mid hA$; solve the least positive $h$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-034 — Factorial block-index period

**Statement.** For $A=n!$ and $D\subseteq\{2,\ldots,n\}$, $H_D(A)=1$.

**Derivation / evidence.** Each inventory modulus divides $A$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-035 — Primorial block-index period

**Statement.** For $A=\prod_{p\in P}p$ and inventory $D=P$, $H_D(A)=1$.

**Derivation / evidence.** Every prime modulus divides its primorial product.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-036 — Fixed factorial wavelength remainder

**Statement.** For $n\ge2$, $2\le d\le n$, $k\ge0$, and $0\le t<n!$, $r_d(kn!+t)=t\bmod d$.

**Derivation / evidence.** $d\mid n!$ implies $kn!\equiv0\pmod d$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-037 — Fixed factorial wavelength quotient

**Statement.** For $n\ge2$, $2\le d\le n$, $k\ge0$, and $0\le t<n!$, $Q_d(kn!+t)=k(n!/d)+\lfloor t/d\rfloor$.

**Derivation / evidence.** Divide the exact equality $kn!+t=d[k(n!/d)]+t$ by $d$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-038 — Affine translation between factorial blocks

**Statement.** For each $2\le d\le n$, shifting an integer from block $[kn!,(k+1)n!)$ by one factorial width increases its quotient by $n!/d$ and preserves its remainder.

**Derivation / evidence.** Subtract the formulas for adjacent $k$ values.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-039 — Fixed-inventory example

**Statement.** For $D=\{2,3,4\}$, $L_D=12$ and $4!=24=2L_D$; for prime inventory $\{2,3\}$, $L=6$.

**Derivation / evidence.** Compute $\operatorname{lcm}(2,3,4)=12$, $\operatorname{lcm}(2,3)=6$.

**Scope:** Exact finite arithmetic. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-040 — Aligned prime-product reduction

**Statement.** For a positive modulus $P\mid F$, $A\bmod P=(A\bmod F)\bmod P$; $(A+t)\bmod P=((A\bmod F)+t)\bmod P$.

**Derivation / evidence.** Both identities are divisor-phase transport.

**Scope:** Arithmetic identity. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-041 — Reported factorial–prime-product inclusion

**Statement.** At the September 25 `FactorialPrimeProductNestedPhase.lean` checkpoint, the named theorem gives $\operatorname{phaseBridgePrimeProduct}(n)\mid n!$.

**Derivation / evidence.** Source-reported Lean compilation: 8,970 jobs for the named module.

**Scope:** Source-reported Lean theorem. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-042 — Reported physical CRT product identification

**Statement.** At the September 25 `FactorialPhysicalCRTPhaseBridge.lean` checkpoint, $\operatorname{phaseBridgePrimeProduct}(\lfloor\sqrt{2M}\rfloor)=\operatorname{crtOrbitPeriod}(\operatorname{primeGenerators}(M))$.

**Derivation / evidence.** Source-reported Lean compilation: 9,002 jobs for the named module.

**Scope:** Source-reported Lean theorem. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-043 — Reported physical CRT period divides factorial

**Statement.** Under the same checkpoint definitions, $\operatorname{crtOrbitPeriod}(\operatorname{primeGenerators}(M))\mid(\lfloor\sqrt{2M}\rfloor)!$.

**Derivation / evidence.** Substitute the physical prime-product identity into the verified nested-phase divisibility theorem; both module builds are reported.

**Scope:** Source-reported Lean-derived consequence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-044 — Reported factorial recovery of physical CRT residue

**Statement.** Let $F=(\lfloor\sqrt{2M}\rfloor)!$ and $P=\operatorname{crtOrbitPeriod}(\operatorname{primeGenerators}(M))$. Then $A\bmod P=(A\bmod F)\bmod P$.

**Derivation / evidence.** The checkpoint reports $P\mid F$; apply divisor-phase transport.

**Scope:** Source-reported Lean-derived consequence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).


## III. Primorial safe rays and square-cutoff geometry

### PR-016-045 — Primorial ray residue

**Statement.** For $P_N=\prod_{p\le N,\ p\ \mathrm{prime}}p$, $X_k=kP_N+a$, and each prime $p\le N$, $X_k\equiv a\pmod p$.

**Derivation / evidence.** Each supported $p$ divides $P_N$.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-046 — Single-endpoint base-prime avoidance

**Statement.** For $p\le N$ prime, $a\bmod p\ne0$ implies $p\nmid(kP_N+a)$ for all $k\ge0$.

**Derivation / evidence.** The ray residue at $p$ is $a\bmod p$.

**Scope:** Arithmetic identity. **Sources:** [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-047 — Complement base-prime avoidance

**Statement.** For target $E$, $p\le N$ prime, $a\not\equiv E\pmod p$ implies $p\nmid[E-(kP_N+a)]$ whenever the complement is a nonnegative integer.

**Derivation / evidence.** Reduce the complement modulo $p$.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-048 — Paired-safe residue criterion

**Statement.** For each $p\le N$ prime, a residue $a$ is paired-safe for target $E$ exactly when $a\not\equiv0,E\pmod p$.

**Derivation / evidence.** These are precisely the two divisibility residues of the source and reflected endpoint.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-049 — Local paired-safe choice for even targets

**Statement.** For even $E$, the local choices $a_2=1$ and, at each odd prime $p$, $a_p=2$ when $E\equiv1\pmod p$, and $a_p=1$ otherwise, satisfy $a_p\not\equiv0,E\pmod p$.

**Derivation / evidence.** At $p=2$, even $E$ has residue $0$; at odd $p$, the chosen $1$ or $2$ avoids both excluded values.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-050 — Global paired-safe CRT residue

**Statement.** For even $E$ and a finite prime inventory $P_N$, the local paired-safe choices determine a unique residue $a\in[0,P_N)$ satisfying each $a\equiv a_p\pmod p$.

**Derivation / evidence.** Finite CRT for pairwise coprime prime moduli.

**Scope:** Arithmetic identity. **Sources:** [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-051 — Physical ray placement coordinates

**Statement.** For $E=2M$, a ray point $X=kP_N+a$ in the interval $3\le X\le M$ has physical offset $R=M-X$ and endpoints $(M-R,M+R)=(X,2M-X)$.

**Derivation / evidence.** Substitute $R=M-X$; the stipulated interval yields physically bounded endpoints.

**Scope:** Conditional physical arithmetic. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-052 — Physical offset parity from paired safety

**Statement.** For even $E=2M$, the paired-safe congruence $X\equiv1\pmod2$ yields $R=M-X\not\equiv M\pmod2$.

**Derivation / evidence.** Subtract an odd $X$ from $M$.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-053 — Canonical ray base safety

**Statement.** For $3\le X=kP_N+a\le M$ and paired-safe $a$, the pair $(X,2M-X)$ avoids divisibility by each base prime $p\le N$, and $R=M-X$ belongs to the project’s base-survivor population under its reported physical stage bridge.

**Derivation / evidence.** Apply paired-safe residues to both endpoints; the cited Track B module connects this arithmetic to physical base-offset membership.

**Scope:** Source-stated physical-bridge implication. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-054 — Least-factor cutoff from prime avoidance

**Statement.** For $X\ge2$, if every prime $p\le N$ fails to divide $X$, then $N<\operatorname{minFac}(X)$.

**Derivation / evidence.** The least prime factor of $X$ is itself a prime divisor of $X$.

**Scope:** Arithmetic identity. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-055 — Square-barrier dichotomy

**Statement.** For $X\ge2$, if every prime $p\le N$ avoids dividing $X$, then $\operatorname{Prime}(X)\ \lor\ (N+1)^2\le X$.

**Derivation / evidence.** For composite $X$, $\operatorname{minFac}(X)^2\le X$ and $\operatorname{minFac}(X)\ge N+1$.

**Scope:** Universal arithmetic; source reports Lean-compiled theorem. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-056 — Prime forcing below the square barrier

**Statement.** If $X\ge2$, all primes $p\le N$ avoid $X$, and $X<(N+1)^2$, then $\operatorname{Prime}(X)$.

**Derivation / evidence.** Eliminate the square-large alternative of the dichotomy.

**Scope:** Arithmetic identity. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-057 — Paired square-barrier alternatives

**Statement.** For a paired-safe physically placed ray point $X$, each of $X$ and $2M-X$ is either prime or at least $(N+1)^2$, provided both endpoints are at least $2$.

**Derivation / evidence.** Apply the square-barrier dichotomy independently to the two paired-safe endpoints.

**Scope:** Arithmetic identity. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-058 — All-blocked square regime

**Statement.** For $M\ge3$, a physically placed paired-safe ray point under $\operatorname{AntiShieldAllBlocked}(M,N)$ satisfies $(N+1)^2\le X\ \lor\ (N+1)^2\le2M-X$.

**Derivation / evidence.** Each square-small base-safe endpoint is prime; under the all-blocked hypothesis at least one endpoint is composite.

**Scope:** Conditional; source reports Lean-compiled theorem, 9,056-job focused build. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-059 — Small lower endpoint case

**Statement.** Under the preceding hypotheses and $X<(N+1)^2$, $\operatorname{Prime}(X)$, the complement $2M-X$ is composite, and $(N+1)^2\le2M-X$.

**Derivation / evidence.** Square barrier forces lower primality, and all-blocked classifies the remaining upper endpoint.

**Scope:** Conditional; source reports Lean-compiled theorem. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-060 — Small upper endpoint case

**Statement.** Under the preceding hypotheses and $2M-X<(N+1)^2$, the upper endpoint is prime and the lower endpoint is composite with $X\ge(N+1)^2$.

**Derivation / evidence.** Apply the symmetric paired-safe square-barrier and all-blocked classification.

**Scope:** Conditional; source reports Lean-compiled theorem. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-061 — Primorial-plus-one counterexample

**Statement.** For the primorial through the prime $13$, $13\#=2\cdot3\cdot5\cdot7\cdot11\cdot13=30030$ and $13\#+1=30031=59\cdot509$.

**Derivation / evidence.** Direct integer multiplication; this is a composite integer avoiding prime factors through $13$.

**Scope:** Exact finite arithmetic. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-062 — Primorial plus one least-factor cutoff

**Statement.** For $P_N=\prod_{p\le N,\ p\ \mathrm{prime}}p$, $P_N+1\equiv1\pmod p$ for every prime $p\le N$.

**Derivation / evidence.** All supported primes divide $P_N$.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).


## IV. Physical MUR owner/cofactor and countercase reduction

### PR-016-063 — Midpoint endpoint sum

**Statement.** For $0\le R\le M$, the ordered endpoints $L=M-R$, $U=M+R$ satisfy $L+U=2M$.

**Derivation / evidence.** Add the two expressions.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-064 — Joint owner/cofactor factorization

**Statement.** For physical endpoints with first owners $p,q$ and corresponding cofactors $z,w$, $(L,U)=(pz,qw)$ and $pz+qw=2M$.

**Derivation / evidence.** Each integer equals its least-prime-factor owner times its quotient; add the endpoints.

**Scope:** Universal for properly typed endpoint first ownership. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-065 — Prime lower endpoint/cofactor equivalence

**Statement.** For a positive endpoint $L=pz\ge2$ whose $p$ is its first prime owner, $\operatorname{Prime}(L)\iff z=1$.

**Derivation / evidence.** If $L$ is prime then its least prime factor is $L$; if $z=1$, $L=p$ is prime.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-066 — Prime upper endpoint/cofactor equivalence

**Statement.** For $U=qw\ge2$ with first prime owner $q$, $\operatorname{Prime}(U)\iff w=1$.

**Derivation / evidence.** The least-factor/cofactor characterization applied to $U$.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-067 — Two-prime matching signature

**Statement.** For a physical joint-owner cell member, both endpoints are prime exactly when $z=w=1$.

**Derivation / evidence.** Conjoin the lower and upper prime/cofactor equivalences.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-068 — Composite first-owner cofactor bound

**Statement.** If $x\ge4$ is composite, $p=\operatorname{minFac}(x)$ and $x=pz$, then $2\le p\le z$ and $p^2\le x$.

**Derivation / evidence.** Minimality of $p$ among prime factors implies $p\le x/p=z$.

**Scope:** Arithmetic identity. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-069 — Both-composite owner-square budget

**Statement.** If $pz+qw=2M$ and both endpoints are composite with $p\le z$, $q\le w$, then $p^2+q^2\le2M$.

**Derivation / evidence.** Add $p^2\le pz$ and $q^2\le qw$.

**Scope:** Arithmetic identity. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-070 — Base survivor and final survivor partition

**Statement.** For a fixed physical base cutoff and the established Anti-Shield sets, $C=\operatorname{BaseOffsets}$ is the disjoint union of conditional strict tail losses $T$ and final survivors $G$; hence $|C|=|T|+|G|$.

**Derivation / evidence.** Every base survivor either receives a strict active tail obstruction or remains a final survivor; the source reports the compiled base/tail ledger.

**Scope:** Source-reported Lean finite-set accounting. **Sources:** [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-071 — All-blocked implies tail coverage

**Statement.** Under $\operatorname{AntiShieldAllBlocked}(M,N)$, every physical base-survivor offset belongs to the strict tail-loss population.

**Derivation / evidence.** Final survivor emptiness within the disjoint base/tail/final partition.

**Scope:** Conditional; source-reported Lean structural result. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-072 — First tail stage exceeds cutoff

**Statement.** If $R$ is a tail loss selected from the established tail inventory above $N$, its least active tail stage $r$ satisfies $r>N$.

**Derivation / evidence.** The tail inventory is indexed strictly above the base cutoff.

**Scope:** Conditional on stage membership. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-073 — First paired blocker in lower-composite/upper-prime case

**Statement.** For an actual strict paired tail loss with $(L,U)=(pz,q)$, $z\ge2$ and upper cofactor $w=1$, the first paired blocker is $p$.

**Derivation / evidence.** The upper prime endpoint has only terminal self-ownership; the lower composite endpoint’s first proper prime owner is $p$.

**Scope:** Source-reported Lean owner classification under the physical stage inventory. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-074 — First paired blocker in lower-prime/upper-composite case

**Statement.** For an actual strict paired tail loss with $(L,U)=(p,qw)$, $w\ge2$ and lower cofactor $z=1$, the first paired blocker is $q$.

**Derivation / evidence.** The upper composite endpoint supplies the first proper prime owner $q$; the lower prime endpoint has its terminal arithmetic ownership.

**Scope:** Source-reported Lean owner classification under the physical stage inventory. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-075 — First paired blocker in both-composite case

**Statement.** For a physical tail loss with $(L,U)=(pz,qw)$, $z,w\ge2$ and complete active stage coverage, the first paired blocker is $\min(p,q)$.

**Derivation / evidence.** The earliest proper owner across the two composite endpoints is their minimum first prime owner.

**Scope:** Source-reported Lean owner classification under complete stage coverage. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-076 — Tail owner above cutoff: one composite endpoint

**Statement.** For an all-blocked physically placed canonical base-safe ray member, the unique composite endpoint’s first owner equals the selected strict tail stage and exceeds $N$.

**Derivation / evidence.** Apply all-blocked base-to-tail membership, then the one-composite first blocker characterization.

**Scope:** Conditional mathematical consequence; owner-cutoff module was draft in S01. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-077 — Tail owners above cutoff: two composite endpoints

**Statement.** For an all-blocked base-safe physical pair with two composite endpoints, $N<\min(p,q)$, where $p,q$ are the endpoint first owners.

**Derivation / evidence.** Base safety eliminates base-prime divisors; each composite first owner is a prime divisor and hence exceeds the base cutoff.

**Scope:** Conditional arithmetic; stated as an owner-cutoff formalization target in S01. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-078 — Prime–composite all-blocked alternatives

**Statement.** For a physical base candidate under all-blocked, the cofactor state lies in exactly one of $(z=1,w\ge2)$, $(z\ge2,w=1)$, or $(z\ge2,w\ge2)$.

**Derivation / evidence.** Each cofactor is a positive integer and the final pair has at least one composite endpoint under all-blocked.

**Scope:** Conditional; source reports compiled `AntiShieldPrimeComplementStructure`, 9,052 jobs. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-079 — Lower-prime complementary product

**Statement.** Under the lower-prime/upper-composite case, $2M-p=qw$ where $p=M-R$ is prime and $q$ is the upper composite endpoint’s first owner.

**Derivation / evidence.** Use $pz+qw=2M$ and $z=1$.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-080 — Upper-prime complementary product

**Statement.** Under the lower-composite/upper-prime case, $2M-q=pz$ where $q=M+R$ is prime and $p$ owns the lower composite endpoint.

**Derivation / evidence.** Use $pz+qw=2M$ and $w=1$.

**Scope:** Arithmetic identity. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-081 — Finite canonical ray population

**Statement.** For fixed midpoint $M$ and cutoff $N$, $\mathcal R_{M,N}=\{R\in\operatorname{midpointParitySpace}(M):\exists k\ge0,\ M-R=kP_N+a_{M,N}\}$ is finite.

**Derivation / evidence.** It is a subset of the finite physical midpoint-parity interval.

**Scope:** Arithmetic identity. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-082 — Canonical ray-to-tail implication

**Statement.** For the source-stated physical bridge and $\operatorname{AntiShieldAllBlocked}(M,N)$, $\mathcal R_{M,N}\subseteq\operatorname{antiShieldTailBlockedOffsets}(M,N)$.

**Derivation / evidence.** The paired-safe ray is base-safe, and all-blocked makes every base survivor a tail loss.

**Scope:** Conditional; earlier Sept. 25 ray modules were drafts in S05. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-083 — Ray-to-admissible-slot injection cardinality

**Statement.** If every $R\in\mathcal R_{M,N}$ has an assigned admissible tail slot and distinct offsets yield distinct slots, then $|\mathcal R_{M,N}|\le|\mathcal S_{M,N}|$.

**Derivation / evidence.** Injective map between finite sets gives the cardinality inequality.

**Scope:** Conditional finite-set theorem; subsequent Track B compilation reported in Batch 015. **Sources:** [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-084 — Countercase strict-capacity closure

**Statement.** For $M\ge3$, if all-blocked forces $|\mathcal R_{M,N}|\le C(M,N)$ and an independently established inequality gives $C(M,N)<|\mathcal R_{M,N}|$, then $\operatorname{antiShieldFinalOffsets}(M,N)$ is nonempty.

**Derivation / evidence.** A finite cardinal cannot be at most and strictly greater than the same bound; negate all-blocked.

**Scope:** Conditional finite arithmetic / source-reported Lean closure interface. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).

### PR-016-085 — Final offset/Goldbach cardinal bridge

**Statement.** Within the established physical Gate-G candidate semantics, a surviving final physical offset determines a prime pair summing to $2M$ and hence a member of $\operatorname{goldbachSet}(M)$.

**Derivation / evidence.** The final survivor definition imposes prime endpoints and the midpoint sum identity.

**Scope:** Conditional existing physical bridge. **Sources:** [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view), [S04](https://drive.google.com/file/d/1XbNG4lw9YX50RQXY97s9AUagpX66ieEN/view), [S05](https://drive.google.com/file/d/1I4xM6opMXsS17ytQTLUSWKDL3MWTvJfc/view).


## V. Periodic bracket capacity and finite count identities

### PR-016-086 — Periodic block cardinal identity

**Statement.** For $B\ge1$, a $B$-periodic predicate $P(x)$ on nonnegative integers and $N=qB+r$, $0\le r<B$, $\sum_{0\le x<N}\mathbf1_{P(x)}=q\sum_{0\le x<B}\mathbf1_{P(x)}+\sum_{0\le x<r}\mathbf1_{P(x)}$.

**Derivation / evidence.** Partition $[0,N)$ into $q$ complete blocks and one final length-$r$ segment; periodicity preserves each full-block count.

**Scope:** Arithmetic identity. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-087 — Period divisibility transference

**Statement.** If $P$ has period $B$ and $m$ is a positive multiple of $B$, then $P$ has period $m$.

**Derivation / evidence.** Repeatedly apply the translation invariance $P(x+B)\iff P(x)$.

**Scope:** Arithmetic identity. **Sources:** [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-088 — Phase-sensitive raw-block capacity arithmetic

**Statement.** For nonnegative full-block, partial-block and endpoint costs, the expression $qC_{\rm full}+C_{\rm partial}(r)+C_{\rm endpoint}$ is an exact sum of three specified finite arithmetic components.

**Derivation / evidence.** Definition of the bracket capacity profile; the periodic counting theorem supplies the first two components when their incidence predicate is $B$-periodic.

**Scope:** Defined capacity expression. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-089 — Conditional bracket Goldbach certificate

**Statement.** If $|T|\le B_1\le B_{\rm bracket}<|H|\le|C|$ and $|C|=|T|+|G|$, then $|G|\ge1$ and the physical Goldbach pair set is nonempty.

**Derivation / evidence.** From $|T|<|C|$ and the disjoint cardinal ledger, $|G|=|C|-|T|>0$.

**Scope:** Conditional exact finite-set implication. **Sources:** [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-090 — Raw-safe first-moment gate

**Statement.** For a physical raw-safe base set $H$, conditional tail-loss set $T$, and independently counted raw-tail first moment $B_1$, the hypotheses $|T|\le B_1<|H|\le|C|$ yield $|G|>0$ via $|C|=|T|+|G|$.

**Derivation / evidence.** Combine inequalities and the exact disjoint ledger.

**Scope:** Conditional exact finite arithmetic. **Sources:** [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view), [S08](https://drive.google.com/file/d/1oypn6rgXJheTDIKzF2uldi-c9Kn6TL1R/view), [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view).

### PR-016-091 — Reported physical CRT capacity period

**Statement.** In `AntiShieldPhysicalCRTCapacityProfile.lean`, the reported capacity profile uses the period $\operatorname{crtOrbitPeriod}(\operatorname{primeGenerators}(M))$ and the factorial normal-form phase $(A\bmod F)\bmod P$, with $F=(\lfloor\sqrt{2M}\rfloor)!$, $P\mid F$.

**Derivation / evidence.** Source reports isolated compilation of the capacity profile at 9,065 jobs.

**Scope:** Source-reported Lean definitions and build. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-092 — Normalized base/phase projected count

**Statement.** For $P\mid F$, two anchors $A_1,A_2$ with $A_1\equiv A_2\pmod F$ have identical residues modulo $P$.

**Derivation / evidence.** Reduce the factorial congruence modulo the divisor $P$.

**Scope:** Arithmetic identity. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).


## VI. MUR zero fibers and precise complement sieve

### PR-016-093 — Prime-source half-domain

**Statement.** For an even $E=2M\ge6$, define $C_E=\{p:2\le p\le M,\ \operatorname{Prime}(p)\}$. This is the finite source-prime population.

**Derivation / evidence.** Finite interval restriction with primality predicate.

**Scope:** Exact set definition. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-094 — Complement zero fiber

**Statement.** For prime $q$ with $q^2\le E$, define $B_{E,q}=\{p\in C_E:p\equiv E\pmod q\}$. Then $p\in B_{E,q}\iff q\mid(E-p)$.

**Derivation / evidence.** Congruence transport of the complement $E-p$.

**Scope:** Exact set equivalence. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-095 — Complement survivor set

**Statement.** With $D_E=\{q\ \mathrm{prime}:q^2\le E\}$, set $S_E=C_E\setminus\bigcup_{q\in D_E}B_{E,q}$. For $p\in C_E$, $p\in S_E\iff \operatorname{Prime}(E-p)$.

**Derivation / evidence.** Here $E-p\ge M\ge3$; each composite complement has a prime divisor $q\le\sqrt{E-p}\le\sqrt E$, and each prime complement avoids all $q$ with $q^2\le E-p$. For $q^2>E-p$ a prime complement $E-p=q$ could satisfy $q\mid E-p$ when $q^2\le E$; since $q=E-p\ge M$ and $E=2M$, $q^2>E$ for $M\ge3$, so the terminal prime is outside $D_E$.

**Scope:** Exact complement-sieve equivalence. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-096 — Source complement cover identity

**Statement.** For $E=2M\ge6$, $C_E=S_E\sqcup\bigl(C_E\cap\bigcup_{q\in D_E}B_{E,q}\bigr)$, and $S_E=\varnothing\iff C_E=\bigcup_{q\in D_E}B_{E,q}$.

**Derivation / evidence.** A finite set partitions into members in a union and its relative complement.

**Scope:** Exact finite-set identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-097 — First proper complement owner

**Statement.** For $p\in C_E$ with composite complement $c=E-p$, the least prime factor $q=\operatorname{minFac}(c)$ is the unique earliest proper prime divisor of $c$ and satisfies $q^2\le c$.

**Derivation / evidence.** Least-prime-factor minimality and the standard composite square-root divisor bound.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-098 — Source first-owner partition

**Statement.** For the same $E$, define $O_{E,q}=\{p\in C_E:E-p\text{ composite},\ \operatorname{minFac}(E-p)=q\}$. Then $C_E=S_E\sqcup\bigsqcup_q O_{E,q}$, where $q$ ranges over primes with $q^2\le E$.

**Derivation / evidence.** Every composite complement has one least prime factor; prime complements lie in $S_E$.

**Scope:** Exact finite-set partition. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-099 — Physical proper lower zero fiber

**Statement.** For a physical integer pair $(x,E-x)$, $q$ prime, the proper lower zero condition $q\mid x$ and $q^2\le x$ certifies a composite lower endpoint.

**Derivation / evidence.** Write $x=qz$ and $z\ge q\ge2$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-100 — Physical proper upper zero fiber

**Statement.** For a physical integer pair $(x,E-x)$, $q$ prime, the proper upper zero condition $q\mid(E-x)$ and $q^2\le E-x$ certifies a composite upper endpoint.

**Derivation / evidence.** Write $E-x=qz$ and $z\ge q\ge2$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-101 — Proper paired zero fiber

**Statement.** For prime $q$ define $Z_q(E)=\{x:(q\mid x\land q^2\le x)\lor(q\mid(E-x)\land q^2\le E-x)\}$. Every member has at least one composite endpoint.

**Derivation / evidence.** Each branch is a proper zero certificate from the preceding two results.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-102 — Anchor representation of reflected fiber

**Statement.** For $x=kA+t$ and positive modulus $q$, $q\mid(E-x)\iff(k(A\bmod q)+t)\bmod q=E\bmod q$.

**Derivation / evidence.** Apply the arbitrary-anchor phase formula and the complement zero-fiber congruence.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-103 — Parity-compatible reflected pair

**Statement.** For even $E=2M$, odd source $x$ produces odd complement $E-x$; its midpoint offset $R=M-x$ has parity opposite to $M$.

**Derivation / evidence.** Even minus odd is odd, and $M-R=x$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-104 — Mirror involution

**Statement.** For $E\ge0$ and $x\in[0,E]$, reflection $\rho_E(x)=E-x$ satisfies $\rho_E(\rho_E(x))=x$.

**Derivation / evidence.** Direct subtraction within the specified interval.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).


## VII. Tail-depth cutoff and exact Bonferroni scope

### PR-016-105 — Cube cutoff excludes triple large factors

**Statement.** For $N\ge0$ and $x<(N+1)^3$, $x$ has at most two prime factors $q>N$, counted with multiplicity.

**Derivation / evidence.** Three such factors have product at least $(N+1)^3$, which divides and hence is bounded by $x$.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-106 — Distinct tail-divisor depth bound

**Statement.** For $x<(N+1)^3$, the number of distinct prime divisors $q>N$ of $x$ is at most two.

**Derivation / evidence.** Distinct divisors contribute distinct factors to the prime factorization; apply the cube cutoff.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-107 — Prime-source upper-tail multiplicity

**Statement.** For $E<(N+1)^3$, $p\in C_{E,N}:=\{p\in C_E: \forall q\le N\ (q\ \mathrm{prime}\Rightarrow q\nmid(E-p))\}$, the complement $E-p$ belongs to at most two distinct upper tail zero fibers indexed by primes $q>N$.

**Derivation / evidence.** $E-p<E<(N+1)^3$; apply distinct tail-divisor bound.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-108 — Exact second-order tail union

**Statement.** For the finite base-safe prime-source universe $C_{E,N}$ under $E<(N+1)^3$, set $A_q=C_{E,N}\cap B_{E,q}$ for prime $q>N$ with $q^2\le E$. Then $|\bigcup_{q>N}A_q|=T_1-T_2$, where $T_1=\sum_q|A_q|$ and $T_2=\sum_{q<r}|A_q\cap A_r|$.

**Derivation / evidence.** Each member has incidence multiplicity $0$, $1$, or $2$; the weight $m-\binom m2$ equals $1$ at $m=1,2$ and $0$ at $m=0$.

**Scope:** Exact finite identity under cube cutoff and base-safe source domain. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-109 — Two-endpoint tail-incidence bound

**Statement.** For $E<(N+1)^3$ and a physical pair $(x,E-x)$ with both endpoints in $[0,E]$, at most four distinct tail primes $q>N$ divide at least one of the endpoints.

**Derivation / evidence.** Each endpoint is less than $(N+1)^3$ and has at most two distinct tail prime divisors.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-110 — Exact fourth-order paired tail union

**Statement.** For a finite paired physical population $P_E$ under $E<(N+1)^3$, let $A_q$ be its tail-only proper zero-fiber sets at primes $q>N$. Then $|\bigcup_{q>N}A_q|=T_1-T_2+T_3-T_4$, with $T_j=\sum_{q_1<\cdots<q_j}|A_{q_1}\cap\cdots\cap A_{q_j}|$.

**Derivation / evidence.** Every physical member lies in at most four indexed tail sets; for incidence $m\le4$, $\sum_{j=1}^4(-1)^{j+1}\binom mj=\mathbf1_{m\ge1}$.

**Scope:** Exact finite identity under cube cutoff, physical population and tail-only fibers. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-111 — First-owner layers are disjoint

**Statement.** For a composite-complement source population, the subsets labelled by the complement’s least prime factor are pairwise disjoint.

**Derivation / evidence.** Each positive composite integer has a unique least prime factor.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-112 — First-owner saturation cardinality

**Statement.** For the first-owner partition $C_E=S_E\sqcup\bigsqcup_qO_{E,q}$, $|C_E|=|S_E|+\sum_q|O_{E,q}|$.

**Derivation / evidence.** Take cardinalities of a disjoint finite union.

**Scope:** Arithmetic identity. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-113 — Exact high-order intersection inclusion–exclusion

**Statement.** For any finite family $\{A_q\}$ of finite sets, the union cardinality is $\sum_{\varnothing\ne J}(-1)^{|J|+1}|\bigcap_{q\in J}A_q|$.

**Derivation / evidence.** Apply pointwise binomial cancellation for the number of sets containing each element.

**Scope:** Arithmetic identity. **Sources:** [S09](https://drive.google.com/file/d/1bBw5NSoK0nrEnCK4IVJut8JInkrd4tFI/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).


## VIII. Explicit finite arithmetic checks

### PR-016-114 — Five distinct small-prime zero fibers

**Statement.** For $N=25$, $E=15044$, $M=7522$ and prime source $p=29$, the complement is $E-p=15015=3\cdot5\cdot7\cdot11\cdot13$, so $p$ belongs to five distinct fibers $B_{E,3},B_{E,5},B_{E,7},B_{E,11},B_{E,13}$.

**Derivation / evidence.** Multiply the five primes to obtain 15015 and add 29 to obtain 15044.

**Scope:** Exact finite counterexample to an unqualified fourth-order full-fiber truncation. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-115 — Cube cutoff in five-fiber example

**Statement.** For $N=25$, $15044<26^3=17576$ while the five distinct fiber indices $3,5,7,11,13$ are all $\le25$.

**Derivation / evidence.** Direct comparison; the counted five fibers belong to the base range.

**Scope:** Exact finite arithmetic. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-116 — Base-safe source membership in the five-fiber example

**Statement.** With $N=25$, $p=29$ and $E=15044$, $p\in C_E$ and $p\in\bigcup_{q\le25}B_{E,q}$; in particular it belongs to the base-obstructed part of the source population.

**Derivation / evidence.** $29$ is prime and $29\le7522$, while every displayed factor $3,5,7,11,13$ divides $E-p$.

**Scope:** Exact finite population classification. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-117 — Modular-coordinate numeric reconstruction

**Statement.** For $(d,Q,r)=(5,5,3)$, $A=28$. Its modulus-6 coordinate is $(4,4)$ and modulus-7 coordinate is $(4,0)$.

**Derivation / evidence.** $5\cdot5+3=28=6\cdot4+4=7\cdot4+0$.

**Scope:** Exact finite arithmetic. **Sources:** [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-118 — Factorial reflected safe pair example

**Statement.** For $A=5!=120$ and displacement $1$, the reflected endpoints $119=7\cdot17$ and $121=11^2$ avoid base primes $2$, $3$, and $5$.

**Derivation / evidence.** Factorizations give least prime factors $7$ and $11$.

**Scope:** Exact finite arithmetic. **Sources:** [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

### PR-016-119 — Prime counting correction through 2236

**Statement.** The number of primes $p\le2236$ is $\pi(2236)=331$.

**Derivation / evidence.** Independent deterministic enumeration of primes through $\lfloor\sqrt{5{,}000{,}000}
floor=2236$.

**Scope:** Exact finite arithmetic. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).

### PR-016-120 — Prime-gap intervening composite count

**Statement.** For consecutive primes $p<q$ and gap $g=q-p$, the open interval $(p,q)$ contains exactly $g-1$ integers, all composite.

**Derivation / evidence.** There are $q-p-1$ integers strictly between consecutive primes.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).

### PR-016-121 — Consecutive composite factorial run

**Statement.** For any $m\ge2$, the integers $(m+1)!+2,\ldots,(m+1)!+(m+1)$ are composite.

**Derivation / evidence.** For each $2\le j\le m+1$, the term $(m+1)!+j$ is divisible by $j$ and greater than $j$.

**Scope:** Arithmetic identity. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view).


## IX. Dated formal-build evidence and theorem surfaces

### PR-016-122 — September 25 inherited full-kernel build

**Statement.** The `FiberSpace-Sept25_V1_3` LeanLedger checkpoint identifies the inherited `lakeBuild-Sept25_V1_2.txt` as containing `Build completed successfully (9434 jobs)`.

**Derivation / evidence.** Reported dated full-build log for V1_2 lineage; the snapshot designation is V1_3.

**Scope:** Dated source-reported build evidence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-123 — September 25 prime-product nested-phase build

**Statement.** `FactorialPrimeProductNestedPhase.lean` has a source-reported successful isolated build of 8,970 jobs, associated with exact factorial/prime-product phase-recovery theorems.

**Derivation / evidence.** September 25 V1_3 LeanLedger MD and JSON agree on the module and count.

**Scope:** Dated source-reported build evidence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-124 — September 25 physical CRT phase-bridge build

**Statement.** `FactorialPhysicalCRTPhaseBridge.lean` has a source-reported successful isolated build of 9,002 jobs, associated with the physical CRT period identification.

**Derivation / evidence.** September 25 V1_3 LeanLedger MD and JSON agree on the module and count.

**Scope:** Dated source-reported build evidence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-125 — September 25 physical CRT profile build

**Statement.** `AntiShieldPhysicalCRTCapacityProfile.lean` has a source-reported successful isolated build of 9,065 jobs.

**Derivation / evidence.** September 25 V1_3 LeanLedger MD and JSON agree on the module and count.

**Scope:** Dated source-reported build evidence. **Sources:** [S02](https://drive.google.com/file/d/11TnHexy2oHQfgU5ICmj3wwXcbuWYIMkG/view), [S03](https://drive.google.com/file/d/1vDaLSKPiJAMcBjVwOh2j0dpGbT9K9kMT/view).

### PR-016-126 — September 25 square-gap build

**Statement.** `AntiShieldPrimorialSquareGap.lean` has source-reported successful compilation and displayed axiom dependencies $[\mathrm{propext},\mathrm{choice},\mathrm{Quot.sound}]$.

**Derivation / evidence.** September 25 owner-cutoff checkpoint lists the module and printed axiom profile.

**Scope:** Dated source-reported build evidence. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view).

### PR-016-127 — September 25 all-blocked square-regime build

**Statement.** `AntiShieldAllBlockedSquareRegimes.lean` has a source-reported successful 9,056-job focused build and displayed axiom dependencies $[\mathrm{propext},\mathrm{choice},\mathrm{Quot.sound}]$.

**Derivation / evidence.** September 25 owner-cutoff checkpoint records the repaired theorem and build.

**Scope:** Dated source-reported build evidence. **Sources:** [S01](https://drive.google.com/file/d/1aqV3X0gQ7kUY5ridMZj4-UpkSz3h9OV-/view).

### PR-016-128 — September 25 complement-structure build

**Statement.** `AntiShieldPrimeComplementStructure.lean` has a source-reported successful 9,052-job focused build for `FiveUP.UnitModular.antiShieldAllBlocked_primeComplement_structure`, with displayed axiom dependencies $[\mathrm{propext},\mathrm{choice},\mathrm{Quot.sound}]$.

**Derivation / evidence.** September 25 primorial Anti-Shield checkpoint gives the theorem name and build excerpt.

**Scope:** Dated source-reported build evidence. **Sources:** [S06](https://drive.google.com/file/d/1Q8ruehPmladA_RjEq3woUNx7ljs89740/view), [S07](https://drive.google.com/file/d/17zqTGmv_OaR6F71XlORcrr5c8QRQDAvb/view).

### PR-016-129 — September 26 zero-fiber arithmetic review

**Statement.** The `5UP_MUR_Zero_Fiber_Conversation_2026-09-26_V4.md` checkpoint presents the tail-depth cutoff with separate source-prime and paired-physical populations and checks the five-fiber arithmetic example $29+15015=15044$.

**Derivation / evidence.** Source records the V4 scope correction and finite numerical multiplication.

**Scope:** Dated source-reported mathematical review. **Sources:** [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).


## X. Independent bounded arithmetic verification

### PR-016-130 — Finite complement sieve and tail-incidence verification

**Statement.** For each even target $E\in\{6,8,\ldots,600\}$ and each prime source $2\le p\le E/2$, direct computation confirms the source-survivor equivalence $p\in S_E\iff\operatorname{Prime}(E-p)$. For every such $E$ and cutoff integer $N\in\{2,\ldots,17\}$ satisfying $E<(N+1)^3$, each integer endpoint $1\le x<E$ has at most two distinct prime divisors greater than $N$, and the combined two-endpoint prime-index set has cardinality at most four.

**Derivation / evidence.** Independent deterministic exact-integer enumeration checked **10,386** prime-source complement classifications, **3,607** eligible $(E,N)$ regimes, and **1,010,625** physical endpoint positions. The sieve results were compared against exact prime testing; the tail-factor limits were checked against prime factorizations. The corresponding universal statements follow from the displayed elementary proofs in sections VI–VII.

**Scope:** Independent bounded integer verification, $6\le E\le600$, even $E$; $2\le N\le17$ under the cube cutoff. **Sources:** [S10](https://drive.google.com/file/d/1JxHgXZpITBFcOQRiPGNsfyRTzQWbo4bs/view), [S11](https://drive.google.com/file/d/1Apnq-LBV-tcyfD_sLd13O-elI2GCFqCN/view), [S12](https://drive.google.com/file/d/1CpsfG1COKLFQPBlRCskjwrkcmk4MTG_2/view).

## Batch record boundaries

The universal arithmetic entries are quantified by their displayed hypotheses. The September 25 Lean entries retain their dated module names, focused-build counts and source-reported evidence level. The September 26 zero-fiber identities use the corrected fixed-inventory period, the declared source-prime or physical universe, and the specified tail cutoff. The finite arithmetic examples apply to their displayed integers.
