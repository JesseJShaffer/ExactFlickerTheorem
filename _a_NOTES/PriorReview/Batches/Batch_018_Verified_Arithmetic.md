# Batch 018 — Verified Arithmetic and Theorem Records

**Project:** 5UP-MUR-Space / ProjectReview / LedgerLog
**Manifest batch:** 018 of 057
**Source window:** 2026-09-29 through 2026-10-01
**Assigned sources:** 12 Markdown files; 136,031 manifest bytes
**Evidence convention:** Universally derived arithmetic, conditional mathematics, source-reported Lean compilation, source-reported finite numerical results, and independently checked finite examples are identified per record.

## Source register

| ID | Dated source | Format | Manifest bytes |
|---|---|---|---:|
| S01 | [5iBER_AI_Legacy_Hardware_POC_Plan_2026-09-29.md](https://drive.google.com/file/d/1QQNLIJVFFMLMP2LT01sd68kOn4C066p2/view) (2026-09-29) | MD | 17,622 |
| S02 | [5UP_Take_Prompt_Brief_Checkpoint_2026-09-30.md](https://drive.google.com/file/d/1GnhwI3h1g0wCDBd77NVdjf78hTZgGHs6/view) (2026-09-30) | MD | 16,615 |
| S03 | [5UP_Lighthouse_Geometric_Goldbach_Checkpoint_2026-09-30.md](https://drive.google.com/file/d/1PIULonXur4Um8MkqaGXzYF_Hmcyxz-uu/view) (2026-09-30) | MD | 17,283 |
| S04 | [5UP_Goldbach_Shear_Projection_Test_2026-09-30.md](https://drive.google.com/file/d/1Io-vikTbRutzLmTPKfq3Hg6Ex4KCO7Sq/view) (2026-09-30) | MD | 11,968 |
| S05 | [5UP_Full_Modular_Lighthouse_Diagonal_Shear_Conversation_2026-09-30.md](https://drive.google.com/file/d/14KEXUQkquUdNTr7JQPInESRKc6CZn-Kv/view) (2026-09-30) | MD | 21,996 |
| S06 | [FiberSpace_HPC_V6_Checkpoint_2026-09-30.md](https://drive.google.com/file/d/1kbr9CPd8dEKyNGBWNQ3JBR7B6TgSZouP/view) (2026-09-30) | MD | 4,344 |
| S07 | [5UP_TrackC_Diagonal_Zero_Trace_2026-09-30.md](https://drive.google.com/file/d/1_7aog25MNcHeKgGr30DZexV9voCEbRx5/view) (2026-09-30) | MD | 7,758 |
| S08 | [I want to talk about modular.MD](https://drive.google.com/file/d/1uFCECMKUBsKd4HrixwNu6ZTWb7IX6C-6/view) (2026-09-30) | MD | 3,844 |
| S09 | [the_geometry_of_modular_signatures_the_omc_fiber_space.md](https://drive.google.com/file/d/1vaPKhDL43LWLj9cjttQVEOS6o8qBI0-6/view) (2026-09-30) | MD | 4,318 |
| S10 | [5UP_Zero_Phase_Anchor_2026-09-29.md](https://drive.google.com/file/d/1ZeailnIaZQ3OKNbHNbtNMf37SY0mtpko/view) (2026-09-30) | MD | 8,499 |
| S11 | [5iBER_AI_POC_Conventional_Baseline_Checkpoint_2026-09-30.md](https://drive.google.com/file/d/1I81vVnvbCJMN0HblEsIUIiqIEYUmu-uz/view) (2026-09-30) | MD | 14,564 |
| S12 | [5UP_Quotient_Band_Population_Q2_Q3_2026-10-01.md](https://drive.google.com/file/d/1ptRpmY679mTJJeHePZzrSMnRnwE6Ub0X/view) (2026-10-01) | MD | 7,220 |

## Symbols and domain conventions

- $N,x,n,A$ denote nonnegative integer values or anchors; $m,d,q$ denote positive moduli as specified in each record. The raw modular cell is $(Q_m(N),r_m(N))$ with $N=mQ_m(N)+r_m(N)$.
- $E=2M$ denotes an even Goldbach target; $K$ denotes the physical midpoint offset and the endpoints are $M-K$ and $M+K$.
- $W_D$ is a finite prime wheel; $L_D$ is the least simultaneous residue period for a fixed full-modulus inventory. $C_q(x)$ is the population of positive moduli in quotient band $q$ at row $x$.
- For Track C, $A=\operatorname{baseSafeSources}(M,N)$, $U_N$ is the source-sieved owner capacity and $C_D=\operatorname{wheelFloorCapacity}(M,N,D)$, following source S02.
- The symbol $Q$ in the Full Modular Signature is a quotient field. A cofactor interpretation is attached to a divisor/first-owner zero cell under its stated hypotheses.

## Numbered records


## A. Full modular signature and diagonal quotient geometry

### PR-018-001 — Complete quotient/remainder coordinate
**Record:** For $m>0$, $N=mQ_m(N)+r_m(N)$ with $Q_m(N)=\lfloor N/m\rfloor$ and $0\le r_m(N)<m$.
**Scope:** Integers $N\ge0$; positive integer modulus $m$.
**Evidence:** Universal arithmetic. Euclidean division.
**Sources:** S03, S05, S07, S08, S09, S12.

### PR-018-002 — Labelled coordinate reconstruction
**Record:** The labelled triple $(m,Q,r)$ reconstructs $N=mQ+r$.
**Scope:** Positive $m$ and canonical remainder $0\le r<m$.
**Evidence:** Universal arithmetic. Direct substitution into Euclidean division.
**Sources:** S03, S07, S08.

### PR-018-003 — Full and prime modular signatures
**Record:** The Full Modular Signature uses every declared positive modulus; the Prime Modular Signature is its projection onto prime-indexed moduli.
**Scope:** An integer $N$ and specified modulus inventory.
**Evidence:** Universal arithmetic. Domain restriction of the same quotient/remainder function.
**Sources:** S03, S04, S05.

### PR-018-004 — Raw and reverse remainder
**Record:** The raw remainder is $r=N\bmod m$; the reverse-to-zero offset is $d=(m-r)\bmod m$.
**Scope:** Positive modulus $m$.
**Evidence:** Universal arithmetic. Modulo definitions, with $d=0$ precisely when $r=0$.
**Sources:** S03, S09.

### PR-018-005 — Zero-residual divisor criterion
**Record:** $r_m(N)=0\iff m\mid N$.
**Scope:** Positive modulus $m$.
**Evidence:** Universal arithmetic. Definition of divisibility and remainder.
**Sources:** S03, S07, S09.

### PR-018-006 — Fixed-quotient ray
**Record:** $N=Qm+r$ with fixed $Q,r$ yields a lattice ray advancing by $(\Delta m,\Delta N)=(1,Q)$.
**Scope:** All lattice cells satisfying $0\le r<m$, with modulus increment preserving that bound.
**Evidence:** Universal arithmetic. Substitute $m+1$ into $Qm+r$.
**Sources:** S03, S08, S09.

### PR-018-007 — Ray slope and phase
**Record:** A fixed $(Q,r)$ ray has slope $Q=\Delta N/\Delta m$ in equally scaled axes; $r$ is its intercept.
**Scope:** Integer lattice with horizontal modulus axis and vertical integer axis.
**Evidence:** Universal arithmetic. Linear equation $N=Qm+r$.
**Sources:** S03, S09.

### PR-018-008 — Zero-ray geometry
**Record:** The zero-residual ray in quotient family $Q$ is $N=Qm$; each $r>0$ gives a parallel ray.
**Scope:** Canonical cells $m>r\ge0$.
**Evidence:** Universal arithmetic. Set $r=0$ in the ray equation.
**Sources:** S03, S09.

### PR-018-009 — Quotient wedge
**Record:** $Q_m(N)=q\iff qm\le N<(q+1)m$.
**Scope:** Positive modulus $m$; $q\ge0$.
**Evidence:** Universal arithmetic. Floor quotient characterization.
**Sources:** S03, S12.

### PR-018-010 — Down-right difference invariant
**Record:** The lattice move $(N,m)\mapsto(N+1,m+1)$ preserves $N-m=C$.
**Scope:** Positive integer modulus and valid successor cell.
**Evidence:** Universal arithmetic. $(N+1)-(m+1)=N-m$.
**Sources:** S03, S05, S07, S08.

### PR-018-011 — Down-left sum invariant
**Record:** The move $(N,m)\mapsto(N+1,m-1)$ preserves $N+m=E$.
**Scope:** Initial modulus $m\ge2$.
**Evidence:** Universal arithmetic. $(N+1)+(m-1)=N+m$.
**Sources:** S03.

### PR-018-012 — Constant-sum counterpart
**Record:** If $E=a+b$, then $(a,b)$ and $(b,a)$ are on the same constant-sum shear $N+m=E$.
**Scope:** Integer endpoints $a,b\ge0$.
**Evidence:** Universal arithmetic. Commutativity of addition.
**Sources:** S03.

### PR-018-013 — Unit down-right residual formula
**Record:** $N+1=Q(m+1)+r-(Q-1)$ whenever $N=Qm+r$.
**Scope:** Positive $m$; arbitrary canonical $(Q,r)$ at the starting cell.
**Evidence:** Universal arithmetic. Expand $Q(m+1)=Qm+Q$.
**Sources:** S03, S08.

### PR-018-014 — Stable-quotient down-right transition
**Record:** If $r\ge Q-1$, then the down-right successor has the same quotient $Q$ and remainder $r-(Q-1)$.
**Scope:** Integers $m\ge1$, $Q\ge1$, $Q-1\le r<m$.
**Evidence:** Universal arithmetic. The new remainder lies in $[0,m+1)$, so Euclidean normal form is valid.
**Sources:** S03, S08.

### PR-018-015 — Quotient-one diagonal phase
**Record:** At $Q=1$, the down-right transition retains the remainder $r$.
**Scope:** Starting $Q=1$, $0\le r<m$.
**Evidence:** Universal arithmetic. The transition decrement is $Q-1=0$.
**Sources:** S03, S08.

### PR-018-016 — Quotient-two diagonal phase
**Record:** At $Q=2$ and $r\ge1$, one down-right step gives remainder $r-1$ with unchanged quotient.
**Scope:** Starting $Q=2$, $1\le r<m$.
**Evidence:** Universal arithmetic. Stable-quotient transition with decrement $1$.
**Sources:** S03, S08.

### PR-018-017 — Quotient-three diagonal phase
**Record:** At $Q=3$ and $r\ge2$, one down-right step gives remainder $r-2$ with unchanged quotient.
**Scope:** Starting $Q=3$, $2\le r<m$.
**Evidence:** Universal arithmetic. Stable-quotient transition with decrement $2$.
**Sources:** S03, S08.

### PR-018-018 — Diagonal closed form
**Record:** For $c\ge0,m\ge1$, $\operatorname{Diag}_c(m)=\operatorname{QR}(m+c,m)=(1+\lfloor c/m\rfloor,c\bmod m)$.
**Scope:** Nonnegative difference $c$ and positive modulus $m$.
**Evidence:** Universal arithmetic. $m+c=m(1+\lfloor c/m\rfloor)+(c\bmod m)$.
**Sources:** S03, S05, S07.

### PR-018-019 — Diagonal zero-divisor equivalence
**Record:** $\operatorname{Diag}_c(m).r=0\iff m\mid c$.
**Scope:** Positive $m$, nonnegative $c$.
**Evidence:** Universal arithmetic. Its remainder is $c\bmod m$.
**Sources:** S03, S05, S07.

### PR-018-020 — Diagonal cofactor decoding
**Record:** At a diagonal zero cell $m\mid c$, the coordinate quotient satisfies $Q-1=c/m$.
**Scope:** Positive $m$ dividing $c$.
**Evidence:** Universal arithmetic. $Q=1+\lfloor c/m\rfloor$.
**Sources:** S07, S05.

### PR-018-021 — Least proper diagonal zero
**Record:** For composite $c\ge4$, the first diagonal zero at an integer modulus $m\ge2$ occurs at $m=\operatorname{minFac}(c)$; its cofactor is $Q-1$.
**Scope:** Composite positive integer $c$.
**Evidence:** Universal arithmetic. The least positive divisor at least $2$ is the least prime factor.
**Sources:** S07, S03.

### PR-018-022 — Prime terminal diagonal zero
**Record:** For prime $c$, the first zero at modulus $m\ge2$ is $m=c$ with coordinate $(2,0)$.
**Scope:** Prime integer $c\ge2$.
**Evidence:** Universal arithmetic. A prime has exactly the positive divisors $1,c$; evaluate the diagonal formula at $m=c$.
**Sources:** S07.

### PR-018-023 — Composite diagonal early zero
**Record:** For composite $c\ge4$, at least one zero cell has $2\le m<c$; its first zero is at $\operatorname{minFac}(c)$.
**Scope:** Composite integer $c$.
**Evidence:** Universal arithmetic. The least prime factor is a proper divisor.
**Sources:** S07.

### PR-018-024 — Square activation in diagonal coordinates
**Record:** For composite $c=qr$ with $q=\operatorname{minFac}(c)$, $q\le r=Q-1$ at the owner zero, hence $Q\ge q+1$ and $q^2\le c$.
**Scope:** Composite $c$, least prime factor $q$.
**Evidence:** Universal arithmetic. Least-prime-factor cofactor bound $q\le c/q$.
**Sources:** S07, S10.

### PR-018-025 — Square equality in diagonal coordinates
**Record:** $Q=q+1\iff r=q\iff c=q^2$ at the first-owner diagonal zero cell.
**Scope:** Composite $c=qr$, $q=\operatorname{minFac}(c)$.
**Evidence:** Universal arithmetic. From $Q-1=r$ and $c=qr$.
**Sources:** S07.

### PR-018-026 — Diagonal first-hit radius
**Record:** For $m_0\ge2$, if $d_{\min}=\min\{d\ge m_0:d\mid c\}$ exists, its diagonal first-hit displacement is $d_{\min}-m_0$.
**Scope:** Positive $c$ with at least one eligible divisor.
**Evidence:** Universal arithmetic. Definition of first eligible zero position.
**Sources:** S07.

### PR-018-027 — Composite first-hit radius from two
**Record:** For composite $c\ge4$, scanning from modulus $2$ gives $R_{\mathrm{hit}}=\operatorname{minFac}(c)-2$.
**Scope:** Composite $c$.
**Evidence:** Universal arithmetic. Substitute the first modulus $m_0=2$ and least owner.
**Sources:** S07.

### PR-018-028 — Diagonal worked example
**Record:** For $c=15$, $\operatorname{Diag}_{15}(3)=(6,0)$, $\operatorname{Diag}_{15}(5)=(4,0)$ and $\operatorname{Diag}_{15}(15)=(2,0)$.
**Scope:** Explicit integer $c=15$.
**Evidence:** Exact finite example. $15=3\cdot5$ and closed-form diagonal QR.
**Sources:** S07.

### PR-018-029 — Ordered-owner equation from diagonal
**Record:** $2M=p+qr$ and $q\mid(2M-p)$ give $\operatorname{Diag}_{2M-p}(q)=(r+1,0)$ and $2M=p+q(Q-1)$.
**Scope:** $M,p,q,r\in\mathbb N$, $q>0$, $2M=p+qr$.
**Evidence:** Universal arithmetic. Apply the diagonal closed form to $2M-p=qr$.
**Sources:** S07, S02.


## B. Zero-phase anchors, factorial lighthouse and reflected coordinates

### PR-018-030 — Anchor-relative phase
**Record:** $\rho_A(N;m)=(N-A)\bmod m$ gives $\rho_A(A;m)=0$.
**Scope:** Integer $N,A$ and modulus $m>0$; use integer modulo for signed displacements.
**Evidence:** Universal arithmetic. Substitute $N=A$.
**Sources:** S03, S10.

### PR-018-031 — Zero anchor divisibility
**Record:** $d\mid0$ for every $d>0$, and $0\bmod d=0$.
**Scope:** Positive integer moduli $d$.
**Evidence:** Universal arithmetic. Definition of divisibility and zero remainder.
**Sources:** S10.

### PR-018-032 — Finite zero support
**Record:** $Z(A)=\{d>0:d\mid A\}$ and $Z_n(A)=\{d:1\le d\le n,d\mid A\}$ encode the supported zero-phase coordinates.
**Scope:** Integer anchor $A$.
**Evidence:** Universal arithmetic. Definitions of zero-support sets.
**Sources:** S10.

### PR-018-033 — General anchor phase translation
**Record:** $(A+t)\bmod d=((A\bmod d)+t)\bmod d$.
**Scope:** Integer displacement $t$ with canonical modular interpretation; $d>0$.
**Evidence:** Universal arithmetic. Compatibility of congruences with addition.
**Sources:** S03, S05, S10.

### PR-018-034 — Supported zero-anchor translation
**Record:** If $d\mid A$, then $(A+t)\bmod d=t\bmod d$.
**Scope:** $d>0$ and any integer displacement $t$.
**Evidence:** Universal arithmetic. Use $A\equiv0\pmod d$.
**Sources:** S10, S05.

### PR-018-035 — Finite-support simultaneous reset
**Record:** If every $d$ in a finite family $D$ divides $A$, every supported modular coordinate of $A+t$ equals the coordinate of $t$.
**Scope:** Finite family of positive moduli $D$.
**Evidence:** Universal arithmetic. Apply the supported zero-anchor translation for each modulus.
**Sources:** S10.

### PR-018-036 — Primorial prime-fiber reset
**Record:** For $P_n\#=\prod_{p\le p_n,\ p\text{ prime}}p$, $(P_n\#+t)\bmod p=t\bmod p$ for every included prime $p$.
**Scope:** Indexed primorial and supported prime modulus.
**Evidence:** Universal arithmetic. Each included prime divides the product.
**Sources:** S03, S05, S10.

### PR-018-037 — Factorial full-modulus reset
**Record:** For $A=n!$ and every integer $1\le d\le n$, $(A+t)\bmod d=t\bmod d$.
**Scope:** Integer $n\ge1$, $1\le d\le n$.
**Evidence:** Universal arithmetic. $d\mid n!$.
**Sources:** S03, S04, S05, S10.

### PR-018-038 — LCM full-modulus reset
**Record:** For $L_n=\operatorname{lcm}(1,\dots,n)$, $(L_n+t)\bmod d=t\bmod d$ for all $1\le d\le n$.
**Scope:** Integer $n\ge1$.
**Evidence:** Universal arithmetic. All declared moduli divide their LCM.
**Sources:** S10.

### PR-018-039 — LCM valuation depth
**Record:** For prime $p$, $v_p(L_n)=\max\{a\in\mathbb N:p^a\le n\}$.
**Scope:** Prime $p$; $n\ge1$.
**Evidence:** Universal arithmetic. LCM uses the highest prime power present among $1,\dots,n$.
**Sources:** S10.

### PR-018-040 — Primorial valuation depth
**Record:** For every included prime $p\mid P_n\#$, $v_p(P_n\#)=1$.
**Scope:** Primorial as product of distinct primes.
**Evidence:** Universal arithmetic. Square-free product factorization.
**Sources:** S10.

### PR-018-041 — Divisibility ideal intersection
**Record:** $\bigcap_{n\ge1}(P_n\#)\mathbb Z=\{0\}$.
**Scope:** Infinite indexed primorial sequence.
**Evidence:** Universal arithmetic. Every nonzero integer has magnitude smaller than all sufficiently large primorials.
**Sources:** S10.

### PR-018-042 — Prime-fiber convergence of primorials
**Record:** For each fixed prime $p$, the sequence of indexed primorial residues is eventually $0\bmod p$.
**Scope:** Coordinatewise product over prime residue rings $\prod_p\mathbb F_p$.
**Evidence:** Universal arithmetic. Every fixed prime appears in all sufficiently deep primorials.
**Sources:** S10.

### PR-018-043 — Profinite convergence of factorials
**Record:** $n!\to0$ in $\widehat{\mathbb Z}$ as $n\to\infty$.
**Scope:** Full profinite residue topology.
**Evidence:** Universal arithmetic. Each fixed positive modulus divides all sufficiently large factorials.
**Sources:** S10.

### PR-018-044 — Profinite convergence of LCM anchors
**Record:** $\operatorname{lcm}(1,\dots,n)\to0$ in $\widehat{\mathbb Z}$.
**Scope:** Full profinite residue topology.
**Evidence:** Universal arithmetic. Every fixed modulus divides the LCM once the index reaches that modulus.
**Sources:** S10.

### PR-018-045 — Anchor-through-modulus diagonal
**Record:** The diagonal through $(A,p)$ has $x=A+(m-p)$ and invariant $x-m=A-p$.
**Scope:** Integer coordinate region admitting the displayed points.
**Evidence:** Universal arithmetic. Rearrange the shear line equation.
**Sources:** S03, S05.

### PR-018-046 — Anchor-reflected remainder
**Record:** At modulus $m$, the anchor-through-$(A,p)$ diagonal remainder is $(A-p)\bmod m=((A\bmod m)-p)\bmod m$.
**Scope:** Positive $m$, integer anchor $A$, displacement label $p$.
**Evidence:** Universal arithmetic. Modular subtraction.
**Sources:** S03, S05.

### PR-018-047 — Factorial lighthouse reflected phase
**Record:** For $A=n!$, $2\le m\le n$, the reflected diagonal remainder is $(-p)\bmod m$.
**Scope:** $n\ge2$ and supported modulus.
**Evidence:** Universal arithmetic. $A\equiv0\pmod m$.
**Sources:** S03, S05.

### PR-018-048 — Factorial lighthouse linear remainder
**Record:** For $A=n!$ and $p\le m\le n$, $(A-p)\bmod m=m-p$.
**Scope:** $n\ge2$, $1\le p\le m\le n$.
**Evidence:** Universal arithmetic. $A\equiv0\pmod m$ and $-p\equiv m-p\pmod m$.
**Sources:** S03, S05.

### PR-018-049 — Factorial lighthouse reverse invariant
**Record:** For $p\le m\le n$, $m-((n!-p)\bmod m)=p$.
**Scope:** $n\ge2$, $1\le p\le m\le n$.
**Evidence:** Universal arithmetic. Substitute the reflected remainder $m-p$.
**Sources:** S03, S05.

### PR-018-050 — Reflected divisor equivalence
**Record:** For every positive $m\le n$, $m\mid(n!-p)\iff m\mid p$.
**Scope:** $n\ge1$ and integer $p$; signed difference interpreted in $\mathbb Z$.
**Evidence:** Universal arithmetic. $n!\equiv0\pmod m$ and congruence negation.
**Sources:** S03, S05.

### PR-018-051 — Factorial-reflected primality
**Record:** For $2\le p\le n$, $p$ is prime iff the reflected diagonal of $n!-p$ has zero at $m=p$ and zero at no modulus $2\le m<p$.
**Scope:** Positive integer $p\le n$.
**Evidence:** Universal arithmetic. Reflected zero cells correspond exactly to divisors of $p$.
**Sources:** S05, S03.

### PR-018-052 — Factorial lighthouse coordinate
**Record:** For $A=n!$ and $p\le m\le n$, $\operatorname{QR}(A+(m-p),m)=(A/m,m-p)$.
**Scope:** $n\ge2$, $1\le p\le m\le n$.
**Evidence:** Universal arithmetic. $A/m$ is integral and $A+(m-p)=(A/m)m+(m-p)$.
**Sources:** S05.

### PR-018-053 — Example lighthouse trace
**Record:** At $6!=720$ and $p=3$, the diagonal through $(720,3)$ has remainders $0,1,2,3$ at moduli $3,4,5,6$.
**Scope:** Explicit $A=720$, $p=3$.
**Evidence:** Exact finite example. $720,721,722,723$ modulo $3,4,5,6$ respectively.
**Sources:** S05.

### PR-018-054 — Wheel local QR phase
**Record:** If $X=jW+t$ and $p\mid W$, then $X\bmod p=t\bmod p$.
**Scope:** $j\ge0$, positive wheel $W$, supported prime $p$.
**Evidence:** Universal arithmetic. $jW$ is divisible by $p$.
**Sources:** S10.

### PR-018-055 — Strict square threshold in midpoint coordinates
**Record:** If $E=2M$, $p=M-K$, and $M+K=qr$ with $q\le r$, then $K\ge q^2-M$ and $p\le2M-q^2$.
**Scope:** Nonnegative midpoint geometry; positive prime $q$ and ordered cofactor $r$.
**Evidence:** Universal arithmetic. $M+K=qr\ge q^2$.
**Sources:** S10, S07.


## C. Quotient-band population identities

### PR-018-056 — Exact quotient-band population
**Record:** $C_q(x)=\lfloor x/q\rfloor-\lfloor x/(q+1)\rfloor$ counts positive moduli $m$ with $\lfloor x/m\rfloor=q$.
**Scope:** Integers $x\ge1$, $q\ge1$.
**Evidence:** Universal arithmetic. Count integers $m$ satisfying $x/(q+1)<m\le x/q$.
**Sources:** S12.

### PR-018-057 — Quotient-band birth/departure
**Record:** A fixed modulus $m\ge1$ lies in band $q$ for row values $qm\le x<(q+1)m$.
**Scope:** Integers $q,m\ge1$.
**Evidence:** Universal arithmetic. Floor quotient inequality.
**Sources:** S12.

### PR-018-058 — Quotient-band first difference
**Record:** $C_q(x)-C_q(x-1)=\mathbf1_{q\mid x}-\mathbf1_{q+1\mid x}$.
**Scope:** Integers $x\ge1$, $q\ge1$, with $C_q(0)=0$.
**Evidence:** Universal arithmetic. Difference of adjacent floor terms.
**Sources:** S12.

### PR-018-059 — Quotient-band phase period
**Record:** The first-difference sequence has period $q(q+1)$; consequently $C_q(x+q(q+1))=C_q(x)+1$.
**Scope:** Positive integer $q$.
**Evidence:** Universal arithmetic. $\gcd(q,q+1)=1$ and both floor terms rise by $q+1$ and $q$ respectively over one period.
**Sources:** S12.

### PR-018-060 — Quotient-band linear growth
**Record:** $C_q(x)=x/[q(q+1)]+\varepsilon_q(x)$ with $|\varepsilon_q(x)|<1$.
**Scope:** $x\ge0$, $q\ge1$.
**Evidence:** Universal arithmetic. Subtract fractional parts from the two floor expressions.
**Sources:** S12.

### PR-018-061 — Quotient-two count
**Record:** $C_2(x)=\lfloor x/2\rfloor-\lfloor x/3\rfloor$, with periodic phase length $6$ and main term $x/6$.
**Scope:** Integer $x\ge0$.
**Evidence:** Universal arithmetic. General band formula with $q=2$.
**Sources:** S12.

### PR-018-062 — Quotient-three count
**Record:** $C_3(x)=\lfloor x/3\rfloor-\lfloor x/4\rfloor$, with periodic phase length $12$ and main term $x/12$.
**Scope:** Integer $x\ge0$.
**Evidence:** Universal arithmetic. General band formula with $q=3$.
**Sources:** S12.

### PR-018-063 — Quotient-two six-state pattern
**Record:** For $x=6k+s$, $s=0,1,2,3,4,5$, $C_2(x)$ equals $(k,k,k+1,k,k+1,k+1)$ respectively.
**Scope:** Integers $k\ge0$, $0\le s<6$.
**Evidence:** Universal arithmetic. Evaluate the two floor terms by residue class.
**Sources:** S12.

### PR-018-064 — Quotient-four phase period
**Record:** $C_4(x)=\lfloor x/4\rfloor-\lfloor x/5\rfloor$ and its first difference has period $20$.
**Scope:** Integer $x\ge0$.
**Evidence:** Universal arithmetic. General quotient-band formulas with $q=4$.
**Sources:** S12.

### PR-018-065 — Finite quotient-band identity check
**Record:** The quotient-band floor formula, interval-membership count, and first-difference identity agree for every $2\le q\le8$ and $1\le x\le149$.
**Scope:** Finite exact enumeration: $7\times149=1043$ $(q,x)$ pairs.
**Evidence:** Independent finite arithmetic check. Independent integer-loop verification during Batch 018.
**Sources:** S12.

### PR-018-066 — Finite diagonal identity check
**Record:** The diagonal QR identity agrees for all $2\le c\le69$ and $1\le m\le49$.
**Scope:** Finite exact enumeration: $68\times49=3332$ coordinate pairs.
**Evidence:** Independent finite arithmetic check. Independent integer-loop verification during Batch 018.
**Sources:** S07.


## D. Goldbach shear, CRT and physical finite tests

### PR-018-067 — Midpoint complement symmetry
**Record:** For $E=2M$ and integer offset $K$, $p=M-K$, $s=M+K$ satisfy $p+s=E$.
**Scope:** Physical integer endpoints with $0\le K\le M$.
**Evidence:** Universal arithmetic. Addition and subtraction cancel.
**Sources:** S03, S04, S07.

### PR-018-068 — Raw lower zero-shear class
**Record:** $q\mid(M-K)\iff K\equiv M\pmod q$.
**Scope:** Positive modulus $q$.
**Evidence:** Universal arithmetic. Move $K$ across the divisibility congruence.
**Sources:** S04, S03.

### PR-018-069 — Raw upper zero-shear class
**Record:** $q\mid(M+K)\iff K\equiv-M\pmod q$.
**Scope:** Positive modulus $q$.
**Evidence:** Universal arithmetic. Move $M$ across the divisibility congruence.
**Sources:** S04, S03.

### PR-018-070 — Odd prime shadow coincidence
**Record:** For odd prime $q$, $M\equiv-M\pmod q\iff q\mid M\iff q\mid E$.
**Scope:** Odd prime $q$, even target $E=2M$.
**Evidence:** Universal arithmetic. The difference of the two residues is $2M$; $2$ is invertible modulo odd $q$.
**Sources:** S04.

### PR-018-071 — Number of forbidden offset residues
**Record:** For odd prime $q$, the set $\{M,-M\}\pmod q$ has size $1$ if $q\mid M$, and $2$ otherwise.
**Scope:** Odd prime $q$.
**Evidence:** Universal arithmetic. Equality or inequality of the two signed residues.
**Sources:** S04.

### PR-018-072 — Prime-fiber CRT safe residue count
**Record:** For $W_D=\prod_{q\le D,\ q\text{ prime}}q$, the number of offset classes avoiding $\pm M\pmod q$ at every supported prime is $\prod_{q\le D}(q-\nu_q(E))$.
**Scope:** Finite distinct-prime inventory through cutoff $D$ and fixed even target $E=2M$.
**Evidence:** Universal arithmetic. Local allowed-class counts multiply by the Chinese remainder theorem.
**Sources:** S04.

### PR-018-073 — Complete-period shear density
**Record:** The static shear-safe fraction of one $W_D$ period is $\delta_D(E)=\prod_{q\le D}(1-\nu_q(E)/q)$.
**Scope:** Complete wheel period and finite prime inventory.
**Evidence:** Universal arithmetic. Divide the exact CRT safe-class count by $W_D$.
**Sources:** S04.

### PR-018-074 — Odd-prime density factorization
**Record:** For even $E$, $\delta_D(E)=\frac12\prod_{3\le q\le D,\ q\mid E}(1-1/q)\prod_{3\le q\le D,\ q\nmid E}(1-2/q)$, products over primes.
**Scope:** Cutoff $D\ge2$, even $E$.
**Evidence:** Universal arithmetic. The parity factor is $1/2$; use the odd-prime collision classification.
**Sources:** S04.

### PR-018-075 — Primorial static shear periodicity
**Record:** The static simultaneous prime-zero pattern in the offset $K$ repeats modulo $W_D$.
**Scope:** Fixed target $E=2M$ and finite prime cutoff $D$.
**Evidence:** Universal arithmetic. Every supported modulus divides $W_D$.
**Sources:** S04.

### PR-018-076 — Full FMS primitive residue period
**Record:** For all moduli $2\le m\le D$, the residue vector has least positive period $L_D=\operatorname{lcm}(2,\dots,D)$.
**Scope:** Fixed complete modulus inventory with $D\ge2$.
**Evidence:** Universal arithmetic. A common residue period is divisible by every modulus in the inventory.
**Sources:** S04, S10.

### PR-018-077 — Factorial period support
**Record:** $L_D\mid D!$, hence $D!$ is a complete simultaneous zero-phase anchor for all moduli $2\le m\le D$.
**Scope:** Integer depth $D\ge2$.
**Evidence:** Universal arithmetic. Each supported modulus divides $D!$.
**Sources:** S04, S10.

### PR-018-078 — First-owner prime-square activation
**Record:** If $x$ is composite and $q=\operatorname{minFac}(x)$, then $q\mid x$, $q<x$, and $q^2\le x$.
**Scope:** Composite endpoint $x\ge4$, first-owner prime $q$.
**Evidence:** Universal arithmetic with least-owner hypothesis. Write $x=qk$ with $k\ge q$ by minimal-prime-factor ownership.
**Sources:** S04, S07.

### PR-018-079 — Goldbach paired quadratic identity
**Record:** $(M-K)(M+K)=M^2-K^2$.
**Scope:** Integers $M,K$.
**Evidence:** Universal arithmetic. Difference of squares.
**Sources:** S07, S02, S03.

### PR-018-080 — Complement quotient-one band
**Record:** For $E=a+b$ with $E/2<a<E$ and $0<b<a$, the QR coordinate of $E$ modulo $a$ is $(1,b)$.
**Scope:** Positive integers $a,b$ with $b<a$.
**Evidence:** Universal arithmetic. $E=a+b$ and $0\le b<a$.
**Sources:** S03.

### PR-018-081 — General QR complement recovery
**Record:** If $E=Qm+r$, then $E-m=(Q-1)m+r$.
**Scope:** $m>0$, $Q\ge1$, $0\le r<m$.
**Evidence:** Universal arithmetic. Algebraic subtraction of $m$.
**Sources:** S03.

### PR-018-082 — Goldbach witness sum-shear characterization
**Record:** A prime pair $E=p+s$ corresponds to a point on $N+m=E$ with both coordinates prime; conversely a prime-prime point on that shear determines the pair.
**Scope:** Even $E\ge4$; positive prime endpoints $p,s$.
**Evidence:** Universal arithmetic. Substitute the sum-shear equation.
**Sources:** S03.

### PR-018-083 — Physical stage terminal exception
**Record:** For prime endpoint $x=q$, the self-divisibility zero $q\mid q$ is terminal, while the proper composite obstruction stage requires a smaller prime divisor.
**Scope:** Prime $q$ and physical endpoint equal to $q$.
**Evidence:** Universal arithmetic. The positive divisors of a prime are $1,q$.
**Sources:** S03, S04, S07.

### PR-018-084 — Finite E100 Goldbach offset set
**Record:** For $E=100,M=50$, the prime-prime physical offsets are $K=3,9,21,33,39,47$.
**Scope:** Explicit finite target $E=100$ and odd offsets $1\le K\le47$.
**Evidence:** Independent finite arithmetic check. Independent prime-endpoint check of the six displayed pairs.
**Sources:** S04.

### PR-018-085 — Finite E100 physical survivor stages
**Record:** For $E=100$, strict physical stage filtering through $q=2,3,5,7$ leaves respectively $24,9,7,6$ offsets.
**Scope:** 24 odd physical candidates $1,3,\dots,47$, with cumulative prime-stage cutoff.
**Evidence:** Independent finite arithmetic check. Independent enumeration of proper endpoint divisibility matches the source table.
**Sources:** S04.

### PR-018-086 — Finite E100 stage-seven exact match
**Record:** For $E=100$, all six physical survivors through prime stage $7$ have both endpoints prime, giving zero false positives at that depth.
**Scope:** Single even target $E=100$ and stage cutoff $7$.
**Evidence:** Independent finite arithmetic check. Compare the six stage-seven survivors with the independently checked prime-prime offset set.
**Sources:** S04.

### PR-018-087 — Finite E100 modulo-three projection
**Record:** For $E=100$, $M=50\equiv2\pmod3$ gives forbidden offsets $K\equiv1,2\pmod3$.
**Scope:** Single target $E=100$, modulus $3$.
**Evidence:** Exact finite example. Signed shear classes $\pm M\pmod3$.
**Sources:** S04.

### PR-018-088 — Finite E100 modulo-five projection
**Record:** For $E=100$, $M=50\equiv0\pmod5$ gives one forbidden offset class $K\equiv0\pmod5$.
**Scope:** Single target $E=100$, modulus $5$.
**Evidence:** Exact finite example. Coincident $\pm M$ classes.
**Sources:** S04.

### PR-018-089 — Finite E100 modulo-seven projection
**Record:** For $E=100$, $M=50\equiv1\pmod7$ gives forbidden classes $K\equiv1,6\pmod7$.
**Scope:** Single target $E=100$, modulus $7$.
**Evidence:** Exact finite example. Signed shear classes.
**Sources:** S04.

### PR-018-090 — Finite E100 CRT wheel count
**Record:** At $E=100,D=13$, wheel period is $30030$ and the exact static safe-class count is $1980$.
**Scope:** Complete $2\cdot3\cdot5\cdot7\cdot11\cdot13$ period.
**Evidence:** Independent finite arithmetic check. Independently multiply local safe-class counts $1\cdot1\cdot4\cdot5\cdot9\cdot11=1980$.
**Sources:** S04.

### PR-018-091 — Finite FMS depth-thirteen period
**Record:** For the modulus inventory $2,3,\dots,13$, the least residue period is $360360$, which divides $13!$.
**Scope:** Exact finite inventory.
**Evidence:** Exact finite example. LCM calculation and factorial divisibility.
**Sources:** S04.

### PR-018-092 — Source-reported Goldbach shear survey
**Record:** The script reported exact survivor/prime-pair agreement at the complete square-root obstruction horizon for all 100 even targets $100,200,\dots,10000$.
**Scope:** 100 declared even targets, fixed scan step $100$.
**Evidence:** Source-reported finite computation. Source-reported `goldbach_shear_projection_test.py` survey and `SELF-TEST PASSED` checkpoint.
**Sources:** S04.


## E. Track C accepted Lean theorem chain

### PR-018-093 — Track C finite source ownership
**Record:** The source checkpoint identifies the ordered owner relation $2M=p+qr$ with $q\le r$ and an exact source/owner partition underlying the finite capacities.
**Scope:** Physical Track C candidate domain and declared owner predicates.
**Evidence:** Source-reported Lean theorem. Source-reported V11–V26a compiled theorem chronology.
**Sources:** S02.

### PR-018-094 — Track C V27 wheel upper capacity
**Record:** The reported V27 theorem gives $U_N\le C_D$ for $C_D=\operatorname{wheelFloorCapacity}(M,N,D)$.
**Scope:** Declared Track C finite wheel/source and cutoff hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported accepted `TrackC_FiniteWheelCapacity` compilation and axiom checks.
**Sources:** S02.

### PR-018-095 — Track C full-depth wheel identity
**Record:** The reported V27 theorem gives $C_N=U_N$ at full wheel depth.
**Scope:** Declared wheel cutoff $N$ and corresponding full depth $D=N$.
**Evidence:** Source-reported Lean theorem. Source-reported V27 compiled result.
**Sources:** S02.

### PR-018-096 — Track C V28 residue interval count
**Record:** V28/28a reports exact count of one residue class in a finite closed interval with endpoint terms.
**Scope:** Finite integer interval and modulus/residue inputs.
**Evidence:** Source-reported Lean theorem. Source-reported `TrackC_ResidueIntervalCount` accepted stage.
**Sources:** S02.

### PR-018-097 — Track C V29a wheel aggregation
**Record:** V29a reports the exact finite wheel capacity as a sum of physical interval residue-count terms, retaining complete blocks and partial boundary data.
**Scope:** Declared source, wheel, stage and physical interval hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported successful compile, 14 checked theorem reports, standard axioms.
**Sources:** S02.

### PR-018-098 — Track C conditional wheel Goldbach bridge
**Record:** The reported theorem `goldbach_of_wheel_floor_capacity` consumes a strict bound $C_D<|\operatorname{baseSafeSources}(M,N)|$ to conclude $\operatorname{goldbachSet}(M).\operatorname{Nonempty}$.
**Scope:** Same physical candidate universe and cutoff assumptions as the consuming theorem.
**Evidence:** Source-reported conditional Lean theorem. Source-reported V29a conditional theorem.
**Sources:** S02.

### PR-018-099 — Track C V30a prefix quotient/remainder
**Record:** V30a reports exact prefix decomposition into complete wheel periods plus finite remainder and an endpoint-sensitive capacity envelope.
**Scope:** Finite wheel period and bounded physical source interval.
**Evidence:** Source-reported Lean theorem. Source-reported successful repaired V30a compile and selected standard-axiom audit.
**Sources:** S02.

### PR-018-100 — Track C V30a remainder-capacity identity
**Record:** V30a reports `wheel_floor_capacity_eq_remainder` and `wheel_floor_fiber_eq_remainder`.
**Scope:** Declared wheel fibers and finite interval parameters.
**Evidence:** Source-reported Lean theorem. Source-reported accepted module.
**Sources:** S02.

### PR-018-101 — Track C V31 cyclic-arc count
**Record:** V31 reports the identity between exact endpoint remainders and a translated cyclic arc modulo the wheel.
**Scope:** Declared wheel, shift, interval length and residue hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported compile status $0$, axiom-check status $0$ and standard-axiom output.
**Sources:** S02.

### PR-018-102 — Track C V31 conditional Goldbach result
**Record:** V31 reports `goldbach_of_wheel_cyclic_capacity`, consuming a strict cyclic wheel capacity bound.
**Scope:** Same physical source and interval policies as the cyclic-capacity theorem.
**Evidence:** Source-reported conditional Lean theorem. Source-reported successful V31 compilation.
**Sources:** S02.

### PR-018-103 — Track C V32a refinement balance
**Record:** V32a reports `wheel_refinement_balance` and `wheel_refinement_credit_telescope`, connecting deeper wheel removal credits to capacity reductions.
**Scope:** Declared compatible wheel depth and physical population hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported successful corrected V32a compile, five theorem reports and standard axioms.
**Sources:** S02.

### PR-018-104 — Track C V32a refinement closure
**Record:** V32a reports `goldbach_of_wheel_refinement_credit`, a conditional Goldbach nonemptiness theorem from sufficient certified removal credit.
**Scope:** Source/base counts and the strict refinement-credit inequality.
**Evidence:** Source-reported conditional Lean theorem. Source-reported V32a compilation and selected axiom check.
**Sources:** S02.

### PR-018-105 — Track C V33a anchor signature transport
**Record:** V33a reports `anchor_translate_signature` and `paired_signature_carry` for arbitrary-anchor quotient/remainder coordinates.
**Scope:** Declared integer/QR, anchor and paired-endpoint hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported accepted eight-theorem `TrackC_AnchorReflection` build.
**Sources:** S02.

### PR-018-106 — Track C V33a complement zero relation
**Record:** V33a reports `complement_zero_iff_target_phase` and `anchor_reflection_zero_iff`.
**Scope:** Declared target, modulus, anchor, complement and appropriate natural arithmetic hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported accepted V33a theorem outputs.
**Sources:** S02.

### PR-018-107 — Track C V33a two-sided phase relation
**Record:** V33a reports `anchor_two_sided_zero_iff` and `paired_zero_iff_two_phases`.
**Scope:** Declared anchored-pair, modulus and physical domain hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported accepted V33a compilation.
**Sources:** S02.

### PR-018-108 — Track C V34a terminal self-signature
**Record:** V34a reports `trace_self_signature`, recovering the self-modulus quotient/remainder coordinate using $n/n=1$.
**Scope:** Natural $n\ge1$ and compatible trace definition.
**Evidence:** Source-reported Lean theorem. Source-reported corrected `TrackC_ProperZeroTrace` build, 12 theorem reports, standard axioms.
**Sources:** S02.

### PR-018-109 — Track C V34a proper zero criterion
**Record:** V34a reports `trace_proper_zero_iff_dvd`, equating a proper trace zero with its declared proper-divisor condition.
**Scope:** Actual trace predicate and modulus range in the checked module.
**Evidence:** Source-reported Lean theorem. Source-reported V34a accepted theorem.
**Sources:** S02.

### PR-018-110 — Track C V34a primality trace
**Record:** V34a reports `trace_terminal_iff_prime` and `trace_terminal_iff_no_proper_zero`.
**Scope:** Declared integer $n$ and terminal-trace semantics in V34a.
**Evidence:** Source-reported Lean theorem. Source-reported successful module compilation and standard-axiom check.
**Sources:** S02.

### PR-018-111 — Track C V34a square-root clearance
**Record:** V34a reports `trace_terminal_iff_sqrt_prime_clear`, a finite primality criterion based on prime-divisor clearance through the square root.
**Scope:** Declared $n$ and bounded prime-divisor inventory.
**Evidence:** Source-reported Lean theorem. Source-reported accepted theorem.
**Sources:** S02.

### PR-018-112 — Track C V34a reflected factorial band
**Record:** V34a reports `factorial_band_zero_reflection` and `factorial_band_translate_signature`.
**Scope:** Declared factorial-band domain and modular signature hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported V34a compilation.
**Sources:** S02.

### PR-018-113 — Source-reported V29a audit count
**Record:** V29a checkpoint records compile status $0$, axiom status $0$, and 14 theorem reports using `propext`, `choice`, and `Quot.sound`.
**Scope:** Named V29a staged run.
**Evidence:** Source-reported formal verification receipt. Dated source-reported build/axiom receipt.
**Sources:** S02.

### PR-018-114 — Source-reported V32a audit count
**Record:** V32a checkpoint records compile status $0$, axiom status $0$, five accepted theorem reports, and standard axiom dependencies.
**Scope:** Named V32a staged run.
**Evidence:** Source-reported formal verification receipt. Dated source-reported build/axiom receipt.
**Sources:** S02.

### PR-018-115 — Source-reported V34a audit count
**Record:** V34a checkpoint records 12 accepted theorem reports and standard Lean/Mathlib logical axiom dependencies.
**Scope:** Corrected V34a build rather than preliminary draft.
**Evidence:** Source-reported formal verification receipt. Dated source-reported compilation and axiom audit.
**Sources:** S02.


## F. Source-reported finite Track C capacities

### PR-018-116 — Finite capacity M94417 exact remainder
**Record:** For midpoint $M=94,417$, the checkpoint records exact wheel capacity $1531$ and base-safe source count $1634$.
**Scope:** Single target and the source-selected cutoff/depth.
**Evidence:** Source-reported finite computation. Source-reported V30a numerical certificate.
**Sources:** S02.

### PR-018-117 — Finite capacity M94417 envelope
**Record:** For $M=94,417$, the corresponding simplified interval envelope was $3638$, versus exact capacity $1531$.
**Scope:** Single target, same wheel configuration.
**Evidence:** Source-reported finite computation. Source-reported V30a finite comparison.
**Sources:** S02.

### PR-018-118 — Finite refinement M200000
**Record:** For $M=200,000$, $|A|=4009$, $C_{11}=4034$ and $C_{13}=3432$.
**Scope:** Single midpoint, selected wheel depths.
**Evidence:** Source-reported finite computation. Source-reported V32a finite table.
**Sources:** S02.

### PR-018-119 — Finite removal credit M200000
**Record:** For $M=200,000$, refinement from depth $11$ to $13$ reduces capacity by $602$, comprising $275$ multiplier removals and $327$ source removals.
**Scope:** Source-reported finite refinement at $M=200,000$.
**Evidence:** Source-reported finite computation. Integer checks: $4034-3432=602$ and $275+327=602$.
**Sources:** S02.

### PR-018-120 — Finite threshold credit M200000
**Record:** At $M=200,000$, $26$ removals from capacity $4034$ suffice to reach a strict count below the source count $4009$.
**Scope:** Source-reported counts $C_{11}=4034$, $|A|=4009$.
**Evidence:** Exact consequence of reported finite counts. After removing 26 units, capacity is $4008<4009$.
**Sources:** S02.

### PR-018-121 — Finite refinement M500000
**Record:** For $M=500,000$, the reported values are $|A|=8824$, $C_{11}=10642$, $C_{13}=8027$.
**Scope:** Single midpoint and named finite wheel depths.
**Evidence:** Source-reported finite computation. Source-reported V32a finite table.
**Sources:** S02.

### PR-018-122 — Finite refinement M1000000
**Record:** For $M=1,000,000$, the reported values are $|A|=16020$, $C_{11}=21370$, $C_{13}=15838$.
**Scope:** Single midpoint and named finite wheel depths.
**Evidence:** Source-reported finite computation. Source-reported V32a finite table.
**Sources:** S02.


## G. HPC owner-buffer and affine theorem receipts

### PR-018-123 — HPC V6 OwnerBuffer compilation
**Record:** The HPC OwnerBuffer Fix1 checkpoint reports a successful 9,051-job build and audit exit codes $0$.
**Scope:** Compiled checkout `/home/js-one/Fork/FiberSpaceB`; package `MURHPC_OwnerBuffer_HPC4_Fix1`; Lean 4.35.0-rc3.
**Evidence:** Source-reported formal verification receipt. Dated `build(9).log`, `summary(9).json`, `axioms(4).log` receipts summarized in the source.
**Sources:** S06.

### PR-018-124 — HPC V6 37-report axiom profile
**Record:** The OwnerBuffer Fix1 audit reports all 37 expected theorem reports with only `propext`, `Classical.choice`, and `Quot.sound`.
**Scope:** Audited named HPC OwnerBuffer module chain.
**Evidence:** Source-reported formal verification receipt. Source-reported axiom output.
**Sources:** S06.

### PR-018-125 — HPC first-owner encoding
**Record:** The encoded buffer uses $0$ for absent ownership and a positive stage value for a present owner; zero-aware minimum merges implement the `Option Nat` owner selection.
**Scope:** Accepted OwnerCode/OwnerBuffer representation and valid-stage hypotheses.
**Evidence:** Source-reported Lean theorem. Source-reported refinement theorem summary.
**Sources:** S06.

### PR-018-126 — HPC ordered-stage merge
**Record:** The accepted OwnerMerge/OwnerBuffer layer reports stage-order invariance, repeated-stage invariance and pointwise merging of disjoint stage batches over the same cell population.
**Scope:** Fixed row domain and compatible obstruction-stage policies.
**Evidence:** Source-reported Lean theorem. Source-reported validated module chain.
**Sources:** S06.

### PR-018-127 — HPC segmented block equivalence
**Record:** Under in-range cell, block-bound, stage-validity and exact-hit-oracle assumptions, decoded block cells equal corresponding whole-domain first-obstruction cells.
**Scope:** Explicit source-reported OwnerBuffer refinement hypotheses.
**Evidence:** Source-reported conditional Lean theorem. Source-reported OwnerBuffer Fix1 theorem summary.
**Sources:** S06.

### PR-018-128 — HPC per-module audit milestones
**Record:** HPC progression reports 16 enumeration, 25 RayBridge, 28 first-ownership, 35 OwnerMerge and 37 OwnerCode/OwnerBuffer checked theorem reports.
**Scope:** Named progressive selected audits.
**Evidence:** Source-reported formal verification receipt. Source-reported sequential proof audit counts.
**Sources:** S06.

### PR-018-129 — HPC V6 larger build receipt
**Record:** The separate `FiberSpace-Sept29_HPC_v6` review in the 5iBER POC source reports a successful 9,496-job build with printed theorem signatures and axiom dependencies.
**Scope:** Named September 29 HPC v6 snapshot reviewed by the 5iBER plan.
**Evidence:** Source-reported formal verification receipt. Source-reported `HPC_LEAN_COMPILE.txt` and MURHPC axiom audit.
**Sources:** S01.

### PR-018-130 — Recursive quotient iteration
**Record:** The HPC source review reports $\operatorname{quotientIter}(B,j,n)=\lfloor n/B^j\rfloor$ for supported base/exponent inputs.
**Scope:** Iterated quotient process with declared positive base $B$ and natural depth $j$.
**Evidence:** Source-reported Lean theorem. Source-reported `RecursiveQuotientProcession` module theorem.
**Sources:** S01.

### PR-018-131 — Affine carrier-offset representation
**Record:** The HPC source review reports reconstruction of $N=MB^e+C$ through its affine carrier and offset coordinates.
**Scope:** Declared affine base, scale and offset representation.
**Evidence:** Source-reported Lean theorem. Source-reported `AffineScaleCore` interface.
**Sources:** S01.

### PR-018-132 — Power-divisibility zero-prefix
**Record:** The HPC source review records exact depth through $B^e\mid X$ and $B^{e+1}\nmid X$ as the supporting valuation condition.
**Scope:** Valid positive base $B$ and natural exponent $e$, using declared exact-depth definition.
**Evidence:** Source-reported Lean theorem. Source-reported `ScaleDepthFromQuotients`/`BasePowerScaleDepthEquiv` formalization.
**Sources:** S01.


## H. 5iBER cost identities and frozen experimental baseline

### PR-018-133 — Complete representation byte-accounting identity
**Record:** A candidate encoded size is the sum of its anchor, rule, residual and metadata byte costs; candidate comparisons use complete stored cost.
**Scope:** Declared 5iBER encoding candidate with explicit serialized components.
**Evidence:** Definition / arithmetic identity. Source-defined additive accounting model.
**Sources:** S01.

### PR-018-134 — Frozen conventional model size
**Record:** The DeepSeek-R1-Distill-Qwen-1.5B Q4_K_M GGUF baseline has 1,117,320,800 source-reported bytes and SHA-256 `1741e5b2d062b07acf048bf0d2c514dadf2a48f94e2b4aa0cfe069af3838ee2f`.
**Scope:** Specific model file in September 30 baseline.
**Evidence:** Source-reported finite artifact measurement. Source-reported frozen model/hash record.
**Sources:** S11.

### PR-018-135 — Frozen llama.cpp software revision
**Record:** The conventional baseline uses llama.cpp commit `19e28a27702117d8f2eb16b825b9a308111f67d9` (build 11276).
**Scope:** September 30 CPU/Vulkan benchmark environment.
**Evidence:** Source-reported experiment provenance. Source-reported fixed revision.
**Sources:** S11.

### PR-018-136 — Frozen AI golden reference
**Record:** SmolLM2-360M Step 1 reference covers 10 full tensors, 26 golden entries, and 200,448 golden bytes.
**Scope:** Source-selected BF16/CL12 golden reference.
**Evidence:** Source-reported finite artifact measurement. Source-reported verified golden artifact.
**Sources:** S11.

### PR-018-137 — CPU prompt benchmark
**Record:** Best measured CPU pp512 throughput was $52.53\pm0.34$ tokens/s using six threads.
**Scope:** AMD FX-8350, DeepSeek Q4_K_M frozen model and llama.cpp revision.
**Evidence:** Source-reported finite benchmark. Source-reported llama-bench thread sweep.
**Sources:** S11.

### PR-018-138 — CPU generation benchmark
**Record:** Best stable CPU tg128 throughput was $11.19\pm0.05$ tokens/s using four threads.
**Scope:** Same frozen CPU/model/software benchmark.
**Evidence:** Source-reported finite benchmark. Source-reported llama-bench sweep.
**Sources:** S11.

### PR-018-139 — CPU regression generation rate
**Record:** The eight-prompt CPU reasoning regression ran at approximately $10.1$–$10.8$ tokens/s, with peak resident memory near $1.22$ GiB and zero swap.
**Scope:** Eight reported prompts; four generation threads, six batch threads and declared decoding settings.
**Evidence:** Source-reported finite benchmark. Source-reported completed regression.
**Sources:** S11.

### PR-018-140 — Vulkan 30-layer prompt throughput
**Record:** At 30 GPU layers, measured pp512 was $620.95\pm51.26$ tokens/s.
**Scope:** RX 470 RADV, frozen DeepSeek GGUF and llama.cpp commit.
**Evidence:** Source-reported finite benchmark. Source-reported layer-offload benchmark.
**Sources:** S11.

### PR-018-141 — Vulkan 30-layer generation throughput
**Record:** At 30 GPU layers, measured tg128 was $71.67\pm3.81$ tokens/s.
**Scope:** Same frozen Vulkan benchmark.
**Evidence:** Source-reported finite benchmark. Source-reported layer-offload benchmark.
**Sources:** S11.

### PR-018-142 — Conventional prompt-processing ratio
**Record:** The reported peak Vulkan/CPU prompt ratio is $620.95/52.53\approx11.82$.
**Scope:** Ratio of source-reported best benchmark points.
**Evidence:** Exact consequence of reported finite measurements. Direct arithmetic from frozen measurements.
**Sources:** S11.

### PR-018-143 — Conventional generation ratio
**Record:** The reported peak Vulkan/CPU generation ratio is $71.67/11.19\approx6.40$.
**Scope:** Ratio of source-reported best benchmark points.
**Evidence:** Exact consequence of reported finite measurements. Direct arithmetic from frozen measurements.
**Sources:** S11.

### PR-018-144 — Vulkan 30-layer memory reference
**Record:** The 30-layer Vulkan benchmark reported peak GPU VRAM use $2.066$ GiB and minimum free VRAM $1.934$ GiB.
**Scope:** RX 470 display GPU, source-run benchmark.
**Evidence:** Source-reported finite benchmark. Source-reported monitored VRAM summary.
**Sources:** S11.

### PR-018-145 — Vulkan 20-layer real-prompt performance
**Record:** The sampled Vulkan real-prompt run at 20 layers reported $117.3$ prompt tokens/s and $28.1$ generation tokens/s, wall time $35.15$ s, exit code $0$.
**Scope:** One specified arithmetic reasoning prompt and fixed runtime settings.
**Evidence:** Source-reported finite benchmark. Source-reported run receipt.
**Sources:** S11.

### PR-018-146 — Vulkan real-prompt memory and safety
**Record:** The same 20-layer run reported peak RSS $1,253,688$ KiB, peak VRAM $1.571$ GiB, minimum free VRAM $2.429$ GiB, and zero swap.
**Scope:** One source-reported sampled Vulkan real-prompt run.
**Evidence:** Source-reported finite benchmark. Source-reported process and memory telemetry.
**Sources:** S11.

### PR-018-147 — Baseline arithmetic product
**Record:** $987654321\cdot37=36543209877$.
**Scope:** Exact integers from the baseline arithmetic prompt.
**Evidence:** Exact finite arithmetic. Integer multiplication; the source records the answer used for correctness comparison.
**Sources:** S11.

### PR-018-148 — Baseline modulus fact
**Record:** The integers $9,11,13$ are pairwise coprime, and $9=3^2$.
**Scope:** Source-reported benchmark CRT math prompt.
**Evidence:** Exact finite arithmetic. Euclidean gcd computations and factorization.
**Sources:** S11.

### PR-018-149 — Baseline CRT sample
**Record:** The source reports the CRT answer $643$ for its three-modulus worked prompt.
**Scope:** One sample from the eight-prompt reasoning regression.
**Evidence:** Source-reported finite computation. Source-reported quality audit.
**Sources:** S11.

## Source and proof provenance

The mathematical identities above carry the explicit modulus, interval, positivity, prime-stage and proper-obstruction hypotheses stated in each record. Reported Lean results are linked to their September checkpoint and accepted staged module versions; dated compilation receipts describe the specific checked modules. Finite numerical results retain the exact displayed targets and runtime settings.

**Record total:** 149. **Source count:** 12. **Manifest allocation:** 136,031 bytes.
