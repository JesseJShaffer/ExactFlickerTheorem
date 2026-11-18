# Batch 009 — Verified Arithmetic and Theorem Records

**Project:** 5UP / MUR — ProjectReview  
**Batch:** 009 / 057  
**LedgerLog date:** 2026-09-21  
**Assigned input:** 12 source files, 157,550 inventory bytes; eight Markdown and four JSON  
**Record rule:** Affirmative, scope-specific statements with explicit variables, complete hypotheses, algebraic derivations, and traceable source IDs.

## 1. Source register

- **S01** (JSON): [5UP_Exponential_Modular_Space_Ideas_2026-09-21.json](https://drive.google.com/file/d/14BGC9BfYsCKd7vH2AUGx_SBg5h6jDUdH/view)
- **S02** (MD): [5UP_Exponential_Modular_Space_Conversation_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1RE6CEzRJh60keZvBng-QQ4gDAQODw5t4/view)
- **S03** (MD): [5UP_5iBER_Terminal_Full_Modular_Partial_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1uMRbeD7vpi28O-gEquT_pQfwo1sj-4eG/view)
- **S04** (MD): [5UP_5iBER_Ledger_Checkpoint_2026-09-21_8979.md](https://drive.google.com/file/d/1h7YuKYJzFRjskiCt1cS7A8MsJBXmlnI9/view)
- **S05** (MD): [5UP_5iBER_Affine_Modular_Scale_Research_Note_2026-09-21.md](https://drive.google.com/file/d/1oF1CjFxiFUbNDR59WHOZsPPXyLPWt4ZF/view)
- **S06** (JSON): [5UP_LedgerLog_INDEX.json](https://drive.google.com/file/d/1BvFDRliTBrxSveSQaJtgTDjz8Cnnvds8/view)
- **S07** (MD): [5UP_LedgerLog_INDEX.md](https://drive.google.com/file/d/1ORgzSZKwnkgrCQSeiNylLdqZAjhk-_fL/view)
- **S08** (JSON): [5UP_Late_Prime_Discussion_Analysis.json](https://drive.google.com/file/d/1CnBjQA9idvA-GkgRQSN4y3y4sUEzJsiF/view)
- **S09** (MD): [5UP_Late_Prime_Discussion_Analysis.md](https://drive.google.com/file/d/1jF3TVr-XD_9NFOkNM3TmjYO_FoHuI--y/view)
- **S10** (JSON): [5UP_MUR_19UP_Research_Cluster_Index_2026-09-21.json](https://drive.google.com/file/d/1FGwKQv6IPX02i8iEffHh1g6HNuDmV_0e/view)
- **S11** (MD): [5UP_MUR_FiberSpace_19UP_Dependency_and_Research_Map_2026-09-21.md](https://drive.google.com/file/d/1_dYzGF7lARAZnxgIy2YYFMQm3bRjGksJ/view)
- **S12** (MD): [5UP_5iBER_Research_Architecture_v3_Coset_OMC_2026-09-21.md](https://drive.google.com/file/d/1e6Ncyw4gN375BdaUB45d5pKcrQui1GMp/view)

## 2. Variable dictionary and arithmetic universes

### 2.1 Affine scale and modular signature

| Symbol | Definition and admissible domain |
|---|---|
| \(n,N,N_e\) | Nonnegative integer being encoded; \(N_e=aB^e+C\) in the affine scale family |
| \(a\) | **Affine integer coefficient**, \(a\ge1\), called \(M\) in S01/S02/S05. It is distinct from the Goldbach midpoint \(M\) below |
| \(B\) | Integer scale base \(B\ge2\); may equal a squarefree primorial |
| \(e,j\) | Nonnegative exponent / quotient-iteration depth; \(e\ge1\) for the scaled affine layers |
| \(C\) | Integer affine offset, commonly \(0\le C<B\) |
| \(m\) | Positive **modulus** in full quotient/remainder signatures; distinct from affine coefficient \(a\) |
| \(Q_m(N)\) | Euclidean quotient \(\lfloor N/m\rfloor\) |
| \(R_m(N)\) | Euclidean remainder \(N\bmod m\), satisfying \(0\le R_m(N)<m\) |
| \(Q_B^{(j)}(N)\) | \(j\)-fold base-\(B\) quotient, starting at \(N\) |
| \(F_N(m)\) | Full modular state \((Q_m(N),R_m(N))\), with \(1\le m\le N\) for the canonical positive-modulus signature |
| \(q\) in quotient-band formulas | Positive integer **quotient value** \(q=\lfloor N/m\rfloor\), distinct from the prime denominator \(q\) in §2.3 |
| \(r\) | Prime modulus in the affine strike formula; \(\operatorname{ord}_r(B)\) is the multiplicative order of \(B\bmod r\) when \(r\nmid B\) |
| \(v_r(n)\) | Exponent of prime \(r\) dividing positive integer \(n\) |

### 2.2 Physical paired-obstruction / FiberSpace variables

| Symbol | Definition |
|---|---|
| \(E=2M\) | Fixed even Goldbach target and integer midpoint \(M\); this \(M\) is **not** affine coefficient \(a\) |
| \(R\) | Physical midpoint offset, with endpoints \(M-R\) and \(M+R\); distinct from Euclidean remainder \(R_m(N)\) |
| \(\Omega_M\) | Finite parity-valid physical offset carrier following the exact prime-2 reduction |
| \(p\) | Odd physical obstruction-stage prime, distinct from affine modulus \(m\) and prime-denominator \(q\) |
| \(B_p(M)\) | Proper paired-obstruction set at stage \(p\) on carrier \(\Omega_M\) |
| \(U_{<p},U_{\le p}\) | Cardinalities of the cumulative proper-obstruction unions before and through stage \(p\) |
| \(S_p=C_{p^-}\) | Physical candidate count immediately before stage \(p\) |
| \(N_p\) | Genuinely new physical first-owner hits at stage \(p\) |
| \(\nu_p(M)\) | Number of distinct raw forbidden midpoint residues \(\{M,-M\}\bmod p\), equal to 1 or 2 for odd \(p\) |
| \(\delta_p\) or \(\Delta_p\) | Integer stage discrepancy \(pN_p-\nu_p(M)S_p\) |
| \(\mathcal R_p\) | Rational stage residual \(\Delta_p/p\) |
| \(A_{\rm phys}(M), D_{\rm phys}(M)\) | FiberSpace physical ideal mass and weighted signed discrepancy; named \(A(M),D(M)\) in the original sources |
| \(T_t\) | Order-\(t\) inclusion–exclusion truncation on the **same** finite physical carrier |
| \(\operatorname{Ker}_p\) | Kernel of additive reduction \(\mathbb Z/P\mathbb Z\to\mathbb Z/p\mathbb Z\) for CRT product \(P\) |
| \(\epsilon(p)\) | Choice of sign in \(\{-1,+1\}\) for a paired CRT branch |

### 2.3 OMC and 19UP prime-denominator family

| Symbol | Definition |
|---|---|
| \(s\) | Prime OMC source \(2\le s\le M\) under a declared source convention |
| \(c_E(s)\) | Complement \(E-s\), with active owner-prime set \(O_E(s)\) |
| \(r\) in OMC | A proper **prime factor** of \(c_E(s)\), with \(r^2\le c_E(s)\) in the exact square-root owner convention |
| \(q\) in 19UP | Odd **prime denominator**, distinct from the quotient-band index \(q\) above |
| \(k\) | Prime-denominator fracture numerator, \(1\le k\le(q-1)/2\) |
| \(\rho=k/q\) | Rational fracture offset from one half of the target |
| \(R^*_{q,k}\) | Rational midpoint displacement \(2kM/q\) associated with fracture \(\rho\) |
| \(A_{q,k}^{\pm}\) | Rational-anchor **floor coordinates**, distinct from \(A_{\rm phys}\) and affine coefficient \(a\) |
| \(K_{\min}(E,\rho)\) | Least witness distance from a chosen rational anchor, where a witness exists |

### 2.4 Generic incidence-count namespace

For a finite candidate set \(X\) and an integer-valued incidence multiplicity \(h(x)\ge0\):

\[
A_{\rm card}=|X|,\quad I=\sum_{x\in X}h(x),\quad
R_{\rm red}=\sum_{x\in X}\max(h(x)-1,0),\quad
G=|\{x\in X:h(x)=0\}|.
\]

Here \(R_{\rm red}\) is a **redundancy count**, distinct from physical radius \(R\) and Euclidean remainder \(R_m\). Every listed count refers to the same finite set \(X\).

---
## 3. Extracted mathematical statements

### PR-009-001 — Affine modular residue reconstruction

**Classification:** Universal exact modular identity  

**Statement and hypotheses.** For integers \(a\ge0,B\ge2,e\ge0,C\ge0,m\ge1\), set \(N_e=aB^e+C\). Then
\[\boxed{R_m(N_e)=((a\bmod m)(B^e\bmod m)+C)\bmod m}.\]

**Proof / evidence.** Reduce the affine identity modulo the positive modulus.

**Scope:** All indicated nonnegative affine inputs and positive moduli.  
**Sources:** S01, S02 §1, S05 §5.

### PR-009-002 — Full affine quotient transport

**Classification:** Universal exact quotient identity  

**Statement and hypotheses.** Under PR-009-001, write \(a=mq+r\), \(0\le r<m\). Then
\[\boxed{Q_m(aB^e+C)=qB^e+\left\lfloor\frac{rB^e+C}{m}\right\rfloor}.\]
The complementary remainder equals \((rB^e+C)\bmod m\).

**Proof / evidence.** Substitute \(a=mq+r\) into \(aB^e+C\) and use Euclidean division.

**Scope:** Every positive modulus and all nonnegative affine parameters.  
**Sources:** S01, S02 §1, S05 §6.

### PR-009-003 — Exact affine exponent recurrence

**Classification:** Universal exact integer and modular recurrence  

**Statement and hypotheses.** At fixed \(a,B,C\), \(N_e=aB^e+C\) satisfies
\[\boxed{N_{e+1}=BN_e+(1-B)C}.\]
The residue sequence \(x_e=N_e\bmod m\) therefore satisfies \(x_{e+1}\equiv Bx_e+(1-B)C\pmod m\).

**Proof / evidence.** Expand \(B(aB^e+C)+(1-B)C=aB^{e+1}+C\).

**Scope:** Every integer exponent \(e\ge0\) and positive modulus \(m\).  
**Sources:** S01, S02 §2.

### PR-009-004 — Centered multiplicative orbit

**Classification:** Universal exact affine conjugacy  

**Statement and hypotheses.** Let \(y_e=(N_e-C)\bmod m\). Then
\[\boxed{y_{e+1}\equiv By_e\pmod m}.\]

**Proof / evidence.** Subtract \(C\) from PR-009-003 and reduce modulo \(m\).

**Scope:** Every positive modulus \(m\) and integer exponent \(e\ge0\).  
**Sources:** S01, S02 §2.

### PR-009-005 — Pure exponent periodicity under coprime modulus

**Classification:** Universal finite-group theorem  

**Statement and hypotheses.** For \(\gcd(B,m)=1\) and \(m\ge2\), the sequence \(B^e\bmod m\) has period \(\operatorname{ord}_m(B)\). Thus \(N_e\bmod m\) repeats with a period dividing \(\operatorname{ord}_m(B)\).

**Proof / evidence.** \(B\) is a unit in the finite group \((\mathbb Z/m\mathbb Z)^\times\), whose cyclic subgroup generated by \(B\) has the stated order.

**Scope:** Coprime positive modulus and base \(B\), with integer exponents \(e\ge0\).  
**Sources:** S01, S02 §3.1, S05 §8.

### PR-009-006 — Prime-power locking threshold

**Classification:** Universal exact valuation theorem  

**Statement and hypotheses.** Fix a prime \(r\mid B\), a positive affine coefficient \(a\), and \(t\ge1\). Then
\[v_r(aB^e)=v_r(a)+e\,v_r(B).\]
Consequently \(aB^e+C\equiv C\pmod {r^t}\) for every
\[\boxed{e\ge\max\!\left(0,\left\lceil\frac{t-v_r(a)}{v_r(B)}\right\rceil\right)}.\]

**Proof / evidence.** Prime valuations add under multiplication; the displayed exponent makes \(r^t\mid aB^e\).

**Scope:** Positive \(a,B\); prime \(r\mid B\), integer \(t\ge1\), exponent \(e\ge0\).  
**Sources:** S01, S02 §3.2.

### PR-009-007 — Coefficient-independent locking threshold

**Classification:** Universal sufficient congruence threshold  

**Statement and hypotheses.** For positive coefficient \(a\), prime \(r\mid B\), and \(t\ge1\),
\[\boxed{e\ge\left\lceil\frac{t}{v_r(B)}\right\rceil\Longrightarrow aB^e+C\equiv C\pmod{r^t}}.\]

**Proof / evidence.** For all positive \(a\), \(v_r(a)\ge0\); apply PR-009-006.

**Scope:** Every prime-power component whose prime divides \(B\).  
**Sources:** S01, S02 §3.2, S03 §2.

### PR-009-008 — Eventually periodic affine residues for mixed moduli

**Classification:** Universal exact finite CRT consequence  

**Statement and hypotheses.** Let \(m=\prod_{r^t\Vert m}r^t\). After the shared-prime components \(r\mid B\) attain their locking thresholds, the affine residue sequence \(N_e\bmod m\) is periodic with a period dividing the least common multiple of \(\operatorname{ord}_{r^t}(B)\) over factors \(r\nmid B\).

**Proof / evidence.** Apply PR-009-006 to each shared-prime component; use PR-009-005 for coprime components and combine the components with CRT. For an empty coprime family use period 1.

**Scope:** Every fixed integer modulus \(m\ge2\), base \(B\ge2\), and positive \(a\).  
**Sources:** S01, S02 §3.3, S03 §2.

### PR-009-009 — Fixed-exponent coefficient permutation

**Classification:** Universal exact finite-field bijection  

**Statement and hypotheses.** If \(r\) is prime and \(r\nmid B\), the map
\[a\bmod r\longmapsto(aB^e+C)\bmod r\]
permutes all \(r\) residue classes for every fixed \(e,C\).

**Proof / evidence.** Multiply by the unit \(B^e\bmod r\) then translate by \(C\).

**Scope:** Every prime \(r\nmid B\), fixed integer \(e\ge0\), \(C\).  
**Sources:** S01, S02 §4, S05 §8.

### PR-009-010 — Exponent-axis strike progression

**Classification:** Universal conditional congruence theorem  

**Statement and hypotheses.** Let \(r\) be prime with \(r\nmid Ba\). Then
\[r\mid aB^e+C\iff B^e\equiv-Ca^{-1}\pmod r.\]
When \(-Ca^{-1}\) belongs to \(\langle B\rangle\subset(\mathbb Z/r\mathbb Z)^\times\), the struck exponent indices form
\[\boxed{e\equiv e_0\pmod{\operatorname{ord}_r(B)}}\]
for a uniquely determined residue \(e_0\).

**Proof / evidence.** Rearrange the divisibility congruence and multiply by \(a^{-1}\); membership in the cyclic subgroup gives an exponent class.

**Scope:** Prime \(r\nmid Ba\), exponents \(e\ge0\).  
**Sources:** S01, S02 §5.

### PR-009-011 — Exponent-axis reflected complement strike

**Classification:** Universal conditional congruence theorem  

**Statement and hypotheses.** At fixed even \(E\), with \(s_e=aB^e+C\) and prime \(r\nmid Ba\),
\[\boxed{r\mid(E-s_e)\iff B^e\equiv(E-C)a^{-1}\pmod r}.\]
When the right side is in \(\langle B\rangle\), the solution exponents constitute one residue class modulo \(\operatorname{ord}_r(B)\).

**Proof / evidence.** Use \(aB^e\equiv E-C\pmod r\) and invert \(a\).

**Scope:** Every qualifying affine source and complement and prime \(r\nmid Ba\).  
**Sources:** S01, S02 §5–6, S05 §9.

### PR-009-012 — Exponent-indexed paired midpoint phases

**Classification:** Universal exact paired-modular equivalence  

**Statement and hypotheses.** Fix even \(E=2M\) and define **radius** \(R_e=aB^e+C\). For odd prime \(r\nmid Ba\),
\[r\mid(M-R_e)\ \lor\ r\mid(M+R_e)\]
is equivalent to at least one of the two exponent congruences
\[\boxed{B^e\equiv(\pm M-C)a^{-1}\pmod r}.\]

**Proof / evidence.** Each endpoint-divisibility condition is \(R_e\equiv\pm M\pmod r\); substitute the affine radius and invert \(a\).

**Scope:** Fixed physical midpoint, odd prime \(r\nmid Ba\), exponents with a valid physical radius.  
**Sources:** S02 §6.

### PR-009-013 — Fixed-exponent paired coefficient phases

**Classification:** Universal exact paired congruence  

**Statement and hypotheses.** Under PR-009-012, the struck coefficient residues at fixed exponent are
\[\boxed{a\equiv(\pm M-C)B^{-e}\pmod r}.\]

**Proof / evidence.** Invert \(B^e\) in \(aB^e+C\equiv\pm M\pmod r\).

**Scope:** Odd prime stage \(r\nmid B\), fixed exponent \(e\), valid physical radius carrier.  
**Sources:** S02 §6.

### PR-009-014 — Recursive quotient iteration

**Classification:** Universal exact Euclidean quotient law  

**Statement and hypotheses.** For \(B\ge2\), \(N\ge0\), let \(Q_B^{(0)}(N)=N\) and \(Q_B^{(j+1)}(N)=\lfloor Q_B^{(j)}(N)/B\rfloor\). Then
\[\boxed{Q_B^{(j)}(N)=\left\lfloor\frac{N}{B^j}\right\rfloor}\qquad(j\ge0).\]

**Proof / evidence.** Induct using \(\lfloor\lfloor x/B^jfloor/Bfloor=\lfloor x/B^{j+1}floor\) for nonnegative integers.

**Scope:** Every nonnegative integer and nonnegative iteration depth.  
**Sources:** S01, S02 §10–11.

### PR-009-015 — Quotient residuals as base digits

**Classification:** Universal exact base-representation identity  

**Statement and hypotheses.** Define \(d_j(N)=Q_B^{(j)}(N)\bmod B\). Then
\[\boxed{N=\sum_{j=0}^{J-1}d_j(N)B^j+B^JQ_B^{(J)}(N)}\qquad(J\ge0).\]
For \(B^J>N\), the final quotient is zero, giving the finite base-\(B\) digit expansion.

**Proof / evidence.** Apply Euclidean division \(Q_B^{(j)}(N)=B Q_B^{(j+1)}(N)+d_j(N)\) and telescope.

**Scope:** Every integer \(B\ge2,N\ge0,J\ge0\).  
**Sources:** S01, S02 §10.

### PR-009-016 — Exact pure multiplicative exponent depth

**Classification:** Universal arithmetic equivalence  

**Statement and hypotheses.** For \(N=aB^e>0\) with \(B\ge2\), \(a\ge1\), and \(B\nmid a\),
\[\boxed{e=\max\{j\ge0:B^j\mid N\}}.\]
Equivalently, \(d_0(N)=\cdots=d_{e-1}(N)=0\), and \(d_e(N)=a\bmod B\ne0\).

**Proof / evidence.** \(B^e\mid N\); divisibility by \(B^{e+1}\) is equivalent to \(B\mid a\). Successive quotient residues display the same divisibility chain.

**Scope:** Every positive pure-scale integer with canonical coefficient \(B\nmid a\).  
**Sources:** S01, S02 §11.

### PR-009-017 — Affine offset and canonical quotient-depth recovery

**Classification:** Universal exact affine reconstruction  

**Statement and hypotheses.** Let \(N=aB^e+C\), \(B\ge2\), \(e\ge1\), \(a\ge1\), \(B\nmid a\), and \(0\le C<B\). Then
\[\boxed{N\bmod B=C},\quad
\boxed{Q_B(N)=aB^{e-1}}.\]
The quotient \(Q_B(N)\) has exactly \(e-1\) initial base-\(B\) zero residual digits; its next residue equals \(a\bmod B\ne0\).

**Proof / evidence.** The offset is the first remainder; the quotient removes \(C\) and one factor \(B\), after which PR-009-016 applies.

**Scope:** Canonical positive scaled affine representations.  
**Sources:** S01, S02 §12.

### PR-009-018 — Horizontal prime-power versus vertical quotient zeros

**Classification:** Universal exact congruence equivalence  

**Statement and hypotheses.** For \(N\ge0\), \(B\ge2\), and \(j\ge1\),
\[\boxed{N\bmod B^j=0\iff d_0(N)=\cdots=d_{j-1}(N)=0}.\]

**Proof / evidence.** Apply PR-009-015 and reduce modulo \(B^j\); uniqueness of digits makes each of the first \(j\) digits zero exactly when \(B^j\mid N\).

**Scope:** Every positive integer exponent depth and nonnegative integer \(N\).  
**Sources:** S01, S02 §13.

### PR-009-019 — Prime-valuation formula for arbitrary base exponent

**Classification:** Universal exact divisibility theorem  

**Statement and hypotheses.** If \(N\ge1\) and \(B=\prod_{r\mid B}r^{a_r}\ge2\), then
\[\boxed{\max\{j\ge0:B^j\mid N\}=\min_{r\mid B}\left\lfloor\frac{v_r(N)}{a_r}\right\rfloor}.\]
For squarefree \(B\), this equals \(\min_{r\mid B}v_r(N)\).

**Proof / evidence.** The divisibility condition \(B^j\mid N\) is equivalent to \(j a_r\le v_r(N)\) for every prime divisor \(r\) of \(B\).

**Scope:** Every positive integer \(N\) and base \(B\ge2\).  
**Sources:** S01, S02 §13, S05 §4.

### PR-009-020 — Canonical Full Modular terminal anchor

**Classification:** Universal Euclidean division  

**Statement and hypotheses.** For \(N\ge1\), define \(F_N(m)=(\lfloor N/m\rfloor,N\bmod m)\) for \(1\le m\le N\). Then
\[\boxed{F_N(N)=(1,0)}.\]

**Proof / evidence.** Divide \(N\) by itself.

**Scope:** Every positive integer \(N\).  
**Sources:** S01, S02 §7, S03 §3.

### PR-009-021 — Full Modular quotient-one tail

**Classification:** Universal exact signature shape  

**Statement and hypotheses.** For \(N\ge1\) and integer \(m\) satisfying \(N/2<m\le N\),
\[\boxed{F_N(m)=(1,N-m)}.\]
Writing \(d=N-m\), the terminally aligned region obeys \(F_N(N-d)=(1,d)\).

**Proof / evidence.** The quotient is one throughout that interval, so the remainder is \(N-m\).

**Scope:** Every positive integer and integer modulus within its upper half.  
**Sources:** S01, S02 §7, S03 §4.

### PR-009-022 — Complete quotient-band endpoints

**Classification:** Universal exact interval characterization  

**Statement and hypotheses.** For \(N\ge1\), quotient value \(1\le q\le N\), and modulus \(1\le m\le N\),
\[\boxed{\lfloor N/m\rfloor=q\iff
\left\lfloor\frac{N}{q+1}\right\rfloor+1\le m\le
\left\lfloor\frac Nq\right\rfloor}.\]

**Proof / evidence.** The double inequality \(q\le N/m<q+1\) is equivalent to \(N/(q+1)<m\le N/q\); take integer endpoints.

**Scope:** Every positive integer \(N\), quotient level \(1\le q\le N\).  
**Sources:** S01, S02 §7, S03 §5.

### PR-009-023 — Quotient-band cardinality

**Classification:** Universal exact floor-count identity  

**Statement and hypotheses.** For \(N\ge1\) and integer \(q\ge1\), the number of moduli \(m\) with \(\lfloor N/m\rfloor=q\) is
\[\boxed{L_q(N)=\left\lfloor\frac Nq\right\rfloor-\left\lfloor\frac{N}{q+1}\right\rfloor}.\]

**Proof / evidence.** Count the consecutive integers between the band endpoints from PR-009-022.

**Scope:** Every positive integer \(N\) and quotient band \(q\ge1\); for \(q>N\), the cardinality is zero.  
**Sources:** S01, S02 §7, S03 §5.

### PR-009-024 — Linear residual progression within each quotient band

**Classification:** Universal exact arithmetic  

**Statement and hypotheses.** Within a quotient-\(q\) band, \(N=qm+R_m(N)\) yields \(R_m(N)=N-qm\). If adjacent admissible moduli are \(m\) and \(m-1\), then
\[\boxed{R_{m-1}(N)-R_m(N)=q}.\]

**Proof / evidence.** Subtract the two linear residual expressions at constant quotient \(q\).

**Scope:** Every quotient band with at least two adjacent moduli.  
**Sources:** S02 §7, S03 §5.

### PR-009-025 — Largest proper divisor and first terminal zero

**Classification:** Universal exact factor theorem  

**Statement and hypotheses.** For a composite integer \(N\ge4\) and least prime factor \(\ell=\operatorname{LPF}(N)\), the largest proper positive divisor is \(N/\ell\). Therefore the largest modulus \(m<N\) satisfying \(N\bmod m=0\) is \(N/\ell\), at normalized terminal location
\[\boxed{m/N=1/\ell}.\]

**Proof / evidence.** Every proper divisor is \(N/d\) with \(d\ge\ell\); maximality occurs when \(d=\ell\).

**Scope:** Every composite positive integer.  
**Sources:** S01, S02 §8, S08, S09 §24.

### PR-009-026 — Prime LPF/cofactor roughness

**Classification:** Universal exact factor classification  

**Statement and hypotheses.** For composite \(N=\ell z\), with \(\ell=\operatorname{LPF}(N)\), every prime factor of \(z\) is at least \(\ell\); consequently \(z\ge\ell\).

**Proof / evidence.** A prime factor below \(\ell\) of the cofactor would divide \(N\), contradicting minimality of \(\ell\).

**Scope:** Every composite natural integer.  
**Sources:** S08, S09 §24.

### PR-009-027 — Unit Procession primality equivalence

**Classification:** Universal exact equivalence  

**Statement and hypotheses.** For \(N\ge2\) and \(\ell=\operatorname{LPF}(N)\),
\[\boxed{N/\ell=1\iff N\text{ is prime}}.\]

**Proof / evidence.** The quotient equals 1 precisely when \(N=\ell\), a prime; every prime is its own least prime factor.

**Scope:** Every integer \(N\ge2\).  
**Sources:** S08, S09 §1–2.

### PR-009-028 — Paired midpoint local-ray count

**Classification:** Universal exact modular theorem  

**Statement and hypotheses.** For even \(E=2M\), odd prime \(p\), and offset \(R\), the raw paired forbidden residues are \(R\equiv M,-M\pmod p\), with
\[\boxed{\nu_p(M)=\begin{cases}1,&p\mid M,\\2,&p\nmid M.\end{cases}}\]

**Proof / evidence.** The roots coincide exactly when \(2M\equiv0\pmod p\); for odd prime \(p\) this is equivalent to \(p\mid M\).

**Scope:** All integer midpoints and odd prime moduli, on the raw residue stage.  
**Sources:** S08, S09 §6–7, S11 §6, S12 §9.2.

### PR-009-029 — Complete-period CRT survivor count

**Classification:** Universal exact finite CRT product  

**Statement and hypotheses.** For a finite set \(\mathcal P\) of distinct odd primes, let \(P=\prod_{p\in\mathcal P}p\). The number of residues \(R\bmod P\) avoiding \(\pm M\) at every \(p\in\mathcal P\) is
\[\boxed{\prod_{p\in\mathcal P}(p-\nu_p(M))}.\]

**Proof / evidence.** CRT identifies residues modulo \(P\) with the independent residue coordinates modulo each \(p\); \(p-
u_p(M)\) choices remain in each factor.

**Scope:** Every finite family of distinct odd primes and integer midpoint.  
**Sources:** S08, S09 §9 and §21, S12 §9.4.

### PR-009-030 — No-collision complete-period baseline

**Classification:** Universal exact finite-wheel extremal inequality  

**Statement and hypotheses.** Under PR-009-029,
\[\boxed{\prod_{p\in\mathcal P}(p-\nu_p(M))\ge\prod_{p\in\mathcal P}(p-2)}.\]
Equality holds for \(\gcd(M,P)=1\); in particular every midpoint \(M=2^a\), \(a\ge0\), has this baseline capacity.

**Proof / evidence.** Every local factor equals \(p-1\) when \(p\mid M\) and \(p-2\) otherwise.

**Scope:** All finite odd-prime wheels and positive integer midpoints.  
**Sources:** S08, S09 §8–9.

### PR-009-031 — Exact primorial resonance multiplier

**Classification:** Universal finite-wheel rational product  

**Statement and hypotheses.** For the same wheel and midpoint, relative to the coprime baseline the survivor-class multiplier is
\[\boxed{\prod_{\substack{p\in\mathcal P\\p\mid M}}\frac{p-1}{p-2}}.\]

**Proof / evidence.** Divide the product of PR-009-029 by the baseline product of PR-009-030 and cancel the factors with \(p\nmid M\).

**Scope:** Finite family of distinct odd primes.  
**Sources:** S08, S09 §9.

### PR-009-032 — Local paired correction factor

**Classification:** Universal exact rational identity  

**Statement and hypotheses.** For an odd prime \(p\ge3\),
\[\boxed{\frac{(p-2)/p}{((p-1)/p)^2}=\frac{p(p-2)}{(p-1)^2}=1-\frac{1}{(p-1)^2}}.\]

**Proof / evidence.** Expand \((p-1)^2=p^2-2p+1=p(p-2)+1\).

**Scope:** Every odd prime \(p\).  
**Sources:** S08, S09 §10.

### PR-009-033 — Four endpoint-status partition

**Classification:** Universal exact finite-set identity  

**Statement and hypotheses.** Let \(X\) be a finite candidate set of paired positive endpoints \((L_x,U_x)\), both at least 2. Partition it into \(PP,PC,CP,CC\), according to prime/composite status of left/right endpoints. Then
\[\boxed{|X|=PP+PC+CP+CC}.\]
If \(C_L=CP+CC\) and \(C_R=PC+CC\), then
\[\boxed{PP=|X|-C_L-C_R+CC}.\]

**Proof / evidence.** The four pair classes form a disjoint partition; substitute the two composite-side counts.

**Scope:** Every finite set of integer endpoint pairs with endpoints at least 2.  
**Sources:** S08, S09 §14.

### PR-009-034 — Exact incidence/redundancy conservation

**Classification:** Universal exact finite combinatorial identity  

**Statement and hypotheses.** For the §2.4 finite incidence carrier,
\[\boxed{G+I=A_{\rm card}+R_{\rm red}}.\]
Equivalently \(G=A_{\rm card}-I+R_{\rm red}\).

**Proof / evidence.** For each \(h\ge0\), \(1_{h=0}+h=1+\max(h-1,0)\). Sum over \(x\in X\).

**Scope:** Every finite candidate space and integer obstruction multiplicities.  
**Sources:** S08, S09 §15–17.

### PR-009-035 — Strict positive-survivor incidence certificate

**Classification:** General conditional finite arithmetic theorem  

**Statement and hypotheses.** With the terms of PR-009-034,
\[\boxed{A_{\rm card}+R_{\rm red}\ge I+1\Longrightarrow G\ge1}.\]

**Proof / evidence.** Apply the integer-valued identity \(G+I=A_{m card}+R_{m red}\).

**Scope:** Every finite candidate carrier with integer incidence counts.  
**Sources:** S08, S09 §17.

### PR-009-036 — LPF pair-owner multiplicity

**Classification:** Universal exact endpoint-owner property  

**Statement and hypotheses.** Assign a unique least prime factor to each **composite** endpoint and no owner to each prime endpoint. For each candidate pair, the number of canonical endpoint owner assignments belongs to \(\{0,1,2\}\), equal respectively to the number of composite endpoints.

**Proof / evidence.** Every composite integer has a unique least prime factor. Add the two endpoint-compositeness indicators.

**Scope:** Every endpoint pair with integers at least 2.  
**Sources:** S08, S09 §13–14.

### PR-009-037 — Paired proper-obstruction primality criterion

**Classification:** Universal exact arithmetic equivalence  

**Statement and hypotheses.** For positive integers \(L,U\ge2\), define a proper prime strike as a prime \(p\) dividing \(L\) or \(U\) with \(p<L\) or \(p<U\) for its struck endpoint. Then
\[\boxed{(L,U)\text{ is prime-prime}\iff\text{the pair has zero proper prime strikes}}.\]

**Proof / evidence.** Every composite integer has a proper prime factor; every prime has precisely itself as its positive prime divisor.

**Scope:** All pairs of positive integers at least 2.  
**Sources:** S08, S09 §18, S12 §7.

### PR-009-038 — Square-root completeness of obstruction certification

**Classification:** Universal exact conditional primality criterion  

**Statement and hypotheses.** For \(2\le x\le K\) and a prime inventory containing every prime \(p\le\lfloor\sqrt K\rfloor\), the integer \(x\) is prime exactly when it has zero **proper** prime obstructions in that inventory.

**Proof / evidence.** A composite has a prime divisor at most \(\sqrt x\le\sqrt K\), and that divisor is proper. A prime has no proper prime factor.

**Scope:** All integers \(2\le x\le K\), with a complete inventory through the square-root boundary.  
**Sources:** S08, S09 §19–20, S12 §6.

### PR-009-039 — Physical parity-space cardinality

**Classification:** Source-reported accepted Lean identity  

**Statement and hypotheses.** For the FiberSpace parity-valid offset carrier \(\Omega_M\) defined after the stage-two parity reduction, the source reports
\[\boxed{|\Omega_M|=\left\lfloor\frac{M-1}{2}\right\rfloor}.\]

**Proof / evidence.** S04 identifies the parity-space and stage-two modules, and the cumulative first-owner checkpoint uses this cardinality as the carrier total.

**Scope:** FiberSpace midpoint-parity definition and accepted Lean checkpoint at 8,979 jobs.  
**Sources:** S04 §1–2, S10, S11 §2.

### PR-009-040 — Exact cumulative proper-owner union

**Classification:** Source-reported Lean acceptance and universal finite-set decomposition  

**Statement and hypotheses.** On \(\Omega_M\), let \(U_{<p}\) count candidates with a proper owner prime below \(p\), and let \(N_p\) count newly first-owned candidates at \(p\). Then
\[\boxed{U_{\le p}=U_{<p}+N_p},\qquad
\boxed{U_{<p}+S_p=|\Omega_M|}.\]

**Proof / evidence.** New owner sets are disjoint from the prior owner union; its complement is the pre-stage survivor set. S04 records the corresponding Lean bridge as compiled.

**Scope:** Accepted FiberSpace physical owner-union declarations, same parity-valid carrier and properness convention.  
**Sources:** S04 §1–2, S10, S12 §7.

### PR-009-041 — First-owner cardinality theorem

**Classification:** Source-reported accepted Lean theorem  

**Statement and hypotheses.** For every active odd physical prime stage \(p\), the reported Lean theorem relates the first-owner set to the exact new-hit count:
\[\boxed{N_p=|\operatorname{pairedFirstOwnerSet}(M,p)|}.\]

**Proof / evidence.** S04’s 8,978-job `PairedFirstOwnerBridge.lean` success and 8,979-job `LPFPhysicalOwnerUnion.lean` success record the theorem and its cumulative-union link.

**Scope:** Specified FiberSpace Lean kernel and active physical odd stages.  
**Sources:** S04 §1–2, S12 §7.

### PR-009-042 — Exact integer physical-stage residual

**Classification:** Source-reported physical stage identity  

**Statement and hypotheses.** For odd stage \(p\), pre-stage survivors \(S_p\), new proper first-owner hits \(N_p\), and raw-ray count \(\nu_p(M)\), define
\[\boxed{\Delta_p=pN_p-\nu_p(M)S_p},\quad
\boxed{\mathcal R_p=N_p-\frac{\nu_p(M)}pS_p=\frac{\Delta_p}{p}}.\]

**Proof / evidence.** Multiply the rational first-owner deviation by \(p\). The source carries these as the `LPFOddStageDiscrepancy` accounting variables.

**Scope:** Every specified physical stage for the same parity-valid carrier.  
**Sources:** S04 §2, S10, S11 §2–3, S12 §5.

### PR-009-043 — Exact physical telescope and strict witness condition

**Classification:** Source-reported accepted Lean equivalence  

**Statement and hypotheses.** Let \(G_M=|\operatorname{goldbachSet}(M)|\), \(A_{\rm phys}(M)\) its physical ideal mass, and \(D_{\rm phys}(M)\) its weighted discrepancy as defined in FiberSpace. The source reports
\[\boxed{G_M=A_{\rm phys}(M)-D_{\rm phys}(M)},\qquad
\boxed{G_M>0\iff D_{\rm phys}(M)<A_{\rm phys}(M)}.\]

**Proof / evidence.** The source-reported `LPFExactTelescope` and `LPFPhysicalDiscrepancy` identify physical survivors with Goldbach witnesses and telescope the stages.

**Scope:** Every midpoint satisfying the terminal FiberSpace module hypotheses.  
**Sources:** S04 §3, S10, S11 §2, S12 §4.

### PR-009-044 — Physical first-owner Bonferroni stage inequality

**Classification:** Universal exact finite-set inequality  

**Statement and hypotheses.** Let \(T_{4,<p}\) denote order-4 inclusion–exclusion on owner events before \(p\), and \(T_{5,\le p}\) order-5 inclusion–exclusion through \(p\), with both taken over **the same physical carrier**. Then
\[\boxed{N_p+T_{4,<p}\le T_{5,\le p}}.\]

**Proof / evidence.** Even-order Bonferroni gives \(T_{4,<p}\le U_{<p}\). Odd-order Bonferroni gives \(U_{\le p}\le T_{5,\le p}\). Use PR-009-040.

**Scope:** Every finite physical owner system with these intersection truncations.  
**Sources:** S04 §5, S12 §8.

### PR-009-045 — Signed stage bound from Bonferroni

**Classification:** Universal exact conditional inequality  

**Statement and hypotheses.** Under PR-009-044, after interpreting the truncations in the integers,
\[\boxed{\Delta_p\le p(T_{5,\le p}-T_{4,<p})-\nu_p(M)S_p}.\]

**Proof / evidence.** From PR-009-044, \(N_p\le T_5-T_4\); multiply by positive \(p\) and substitute the definition of \(\Delta_p\).

**Scope:** Every stage and matched finite-carrier truncation with integer-valued counts.  
**Sources:** S12 §8.

### PR-009-046 — Additive-coset paired obstruction description

**Classification:** Universal exact modular coset identity  

**Statement and hypotheses.** Let \(\mathcal P\) be a finite set of odd primes, \(P=\prod_{p\in\mathcal P}p\), and \(G_P=\mathbb Z/P\mathbb Z\). For \(p\in\mathcal P\), let \(\operatorname{Ker}_p\) be the kernel of reduction to \(\mathbb Z/p\mathbb Z\). The raw paired forbidden set is
\[\boxed{\mathcal A_p(M)=(M+\operatorname{Ker}_p)\cup(-M+\operatorname{Ker}_p)}.\]

**Proof / evidence.** Each affine coset is exactly the corresponding congruence class \(R\equiv\pm M\pmod p\).

**Scope:** Every finite odd-prime CRT modulus and midpoint \(M\), on raw modular residues.  
**Sources:** S12 §9.1–9.2.

### PR-009-047 — Coset collision equivalence

**Classification:** Universal exact kernel characterization  

**Statement and hypotheses.** Under PR-009-046,
\[\boxed{M+\operatorname{Ker}_p=-M+\operatorname{Ker}_p\iff p\mid2M}.\]
For odd \(p\), this is equivalent to \(p\mid M\).

**Proof / evidence.** Two cosets of a common subgroup coincide exactly when their representatives differ by a kernel element; the difference is \(2M\).

**Scope:** Finite odd-prime CRT group, every integer midpoint.  
**Sources:** S12 §9.2.

### PR-009-048 — Sign-indexed CRT intersection cell cardinality

**Classification:** Universal exact CRT coset theorem  

**Statement and hypotheses.** Let \(J\subseteq\mathcal P\) and choose signs \(\epsilon:J\to\{-1,+1\}\). The set
\[\mathcal C_{J,\epsilon}(M)=\{R\bmod P:R\equiv\epsilon(p)M\pmod p\text{ for all }p\in J\}\]
is a coset of \(\operatorname{Ker}_J=\bigcap_{p\in J}\operatorname{Ker}_p\), with
\[\boxed{|\mathcal C_{J,\epsilon}(M)|=|\operatorname{Ker}_J|=\frac{P}{\prod_{p\in J}p}}.\]

**Proof / evidence.** The CRT map is surjective on independently specified prime coordinates; each fixed-coordinate fiber has the stated product of unused coordinate sizes.

**Scope:** Finite squarefree product \(P\), any subset \(J\) and sign assignment.  
**Sources:** S12 §9.4.

### PR-009-049 — Exact complete-block and remainder count

**Classification:** Universal exact periodic-set identity  

**Statement and hypotheses.** Let \(F\subseteq\mathbb Z/P\mathbb Z\) be any periodic class selection and let \(I=\{a,a+1,\dots,a+L-1\}\) with \(L=tP+b\), \(0\le b<P\). Then
\[\boxed{|\{n\in I:n\bmod P\in F\}|=t|F|+|\{0\le j<b:(a+tP+j)\bmod P\in F\}|}.\]

**Proof / evidence.** Partition the interval into \(t\) complete consecutive \(P\)-blocks and the final \(b\)-element block. Each complete block represents every residue once.

**Scope:** All positive periods \(P\), finite intervals and residue selections.  
**Sources:** S12 §10; exact count derived from the defined CRT periodicity.

### PR-009-050 — Complete odd-prime denominator phase family

**Classification:** Universal exact quotient-by-sign bijection  

**Statement and hypotheses.** Let \(q\ge3\) be odd prime, \(M\in\mathbb Z\), and assume \(q\nmid M\). For \(1\le k\le(q-1)/2\), the sets of residue classes
\[\boxed{\{\pm2kM\bmod q\}}\]
are pairwise distinct and enumerate the \((q-1)/2\) classes in \((\mathbb Z/q\mathbb Z)^\times/\{\pm1\}\).

**Proof / evidence.** Since \(2M\) is invertible modulo \(q\), multiplication by \(2M\) permutes nonzero residues; the representatives \(k\) from 1 to \((q-1)/2\) select each sign pair once.

**Scope:** All odd prime denominators and midpoints coprime to them.  
**Sources:** S10, S11 §6, S12 §11.2.

### PR-009-051 — Prime-denominator phase collapse

**Classification:** Universal exact modular arithmetic  

**Statement and hypotheses.** For odd prime \(q\), midpoint \(M\) divisible by \(q\), and any \(1\le k\le(q-1)/2\),
\[\boxed{2kM\equiv0\pmod q}.\]

**Proof / evidence.** The factor \(M\) is divisible by \(q\).

**Scope:** Every odd prime denominator dividing the midpoint.  
**Sources:** S10, S11 §6.2, S12 §11.2.

### PR-009-052 — Prime-denominator one-cell anchor defect

**Classification:** Universal exact floor theorem  

**Statement and hypotheses.** Let \(E=2M\), \(M\ge1\), and \(q\) odd prime with \(1\le k\le(q-1)/2\). Define
\[A^-_{q,k}=\left\lfloor\frac{(q-2k)M}{q}\right\rfloor,\qquad A^+_{q,k}=\left\lfloor\frac{(q+2k)M}{q}\right\rfloor.\]
Then
\[\boxed{2M-(A^-_{q,k}+A^+_{q,k})=\begin{cases}0,&q\mid M,\\1,&q\nmid M,\end{cases}=\nu_q(M)-1}.\]

**Proof / evidence.** Write \(kM/q=t+\theta\). The two floor arguments are \(M\pm 2kM/q\); their sum of floors is \(2M\) when \(2kM/q\) is integral and \(2M-1\) otherwise. Since \(q\) is odd prime and \(1\le k<q\), integrality occurs precisely when \(q\mid M\).

**Scope:** Every odd prime-denominator fracture in its stated half-family.  
**Sources:** S10, S11 §7, S12 §11.3.

### PR-009-053 — Outermost prime fracture meets forbidden paired phase

**Classification:** Universal exact congruence  

**Statement and hypotheses.** For odd prime \(q\), \(k=(q-1)/2\), and midpoint \(M\),
\[\boxed{2kM\equiv-M\pmod q},\qquad \rho_{\rm edge}=\frac{q-1}{2q}.\]

**Proof / evidence.** \(2k=q-1\equiv-1\pmod q\).

**Scope:** Every odd prime denominator and integer midpoint.  
**Sources:** S10, S11 §8, S12 §11.2.

### PR-009-054 — Partition rational-center complement identity

**Classification:** Universal exact rational arithmetic  

**Statement and hypotheses.** For \(E=2M\) and rational \(\rho=k/q\) with \(0\le\rho<1/2\), define \(M_1=(1/2-\rho)E\) and \(M_2=(1/2+\rho)E\). Then
\[\boxed{M_1+M_2=E},\qquad \boxed{M-M_1=\frac{2kM}{q}=R^*_{q,k}}.\]

**Proof / evidence.** Add the two center expressions and substitute \(E=2M\).

**Scope:** All rational fractures with the displayed bounds.  
**Sources:** S10, S11 §5, S12 §11.2.

### PR-009-055 — Canonical Lean bridge acceptance ledger

**Classification:** Source-reported finite formal acceptance record  

**Statement and hypotheses.** S04 reports successful Lean builds: `PrimeDenominatorAnchor.lean` (8,950 jobs), `PrimeDenominatorPairedPhase.lean` (8,951), `PartitionAnchorCollision.lean` (8,965), `PartitionMidpointBridge.lean` (8,952), `PairedFirstOwnerBridge.lean` (8,978), and `LPFPhysicalOwnerUnion.lean` (8,979). The cited `#print axioms` reports list the foundations `propext`, `choice`, and `Quot.sound`, and the successful final reports record zero `sorryAx` occurrences.

**Proof / evidence.** The dated September 21 checkpoint supplies module names, build-job counts and the accepted-axiom audit summary; §2–3 identify the exact first-owner and physical-telescope interfaces.

**Scope:** Named modules in the source-reported 8,979-job September 21 kernel checkpoint.  
**Sources:** S04 §1; S06–S07 track an earlier three-module stage; S10–S12 track the formal dependency chain.

---

## 4. Integrated mathematical record index

| System | Result IDs | Carrier / scope |
|---|---|---|
| Affine exponent and modular recurrence | PR-009-001–013 | All admissible affine inputs, coprime and shared-prime modulus cases |
| Quotient tower, exponent depth and terminal modular bands | PR-009-014–025 | Exact integer quotient/remainder signature, positive scale base |
| LPF, local-ray CRT, incidence and strict obstruction | PR-009-026–038 | Composite integers, finite paired carriers, complete prime-stage inventories |
| Physical Lean telescope, cumulative owners and Bonferroni | PR-009-039–045 | Same parity-valid physical universe; source-reported formal acceptance |
| Additive affine cosets and CRT block decomposition | PR-009-046–049 | Complete odd-prime CRT modulus; exact finite interval remainder |
| Prime-denominator Partition bridge | PR-009-050–054 | Odd-prime denominators and exact rational anchors |
| Reported Lean build/axiom record | PR-009-055 | September 21 FiberSpace source-reported acceptance ledger |

### Source-bound evidence

**Exact arithmetic:** All universal modular, floor, valuation, finite-set, CRT and rational-anchor identities above are accompanied by direct derivations.

**Reported Lean formalization:** S04 records the six named modules, their build-job totals, the first-owner cardinality and cumulative owner-union interfaces, and the accepted axiom audit. These fields refer to the stated September 21 kernel snapshot.

**Architecture provenance:** S06/S07 hold the initial LedgerLog preservation and early module index; S10/S11/S12 preserve the typed source/physical carrier distinction and the normalized notation; S01/S08/S10 are machine-readable concept and dependency registries.

**Scope of mathematical formulas:** Full-period CRT counts use complete residue periods; finite physical survivor and first-owner quantities use the declared parity-valid midpoint carrier; prime-source OMC quantities use the explicitly selected prime-source subset.

**End of Batch 009.**
