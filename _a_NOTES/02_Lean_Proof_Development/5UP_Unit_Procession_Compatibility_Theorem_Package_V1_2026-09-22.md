# 5UP / MUR / 5iBER — Unit Procession Compatibility Theorem Package

**Date:** 2026-09-22  
**Version:** V1 — mathematical specification and Lean handoff  
**Status:** Mathematical proofs supplied below; proposed Lean interfaces **not yet compiled or kernel-verified**.  
**Primary input:** `5UP_Factorial_FirstOwner_Step1_V4_2026-09-22.md` and its companion JSON.  
**Compatibility target:** existing `UnitProgression`, `InverseProcession`, LPF first-ownership, CRT/FiberSpace, MUR and OMC definitions.

## 0. Contract: what changes and what does not

Construct the old Unit coordinates from **all-integer divisibility**, not from a pre-enumerated prime list. Do not change the values of the original axes:

\[
X(N)=N,\qquad Y(N)=\operatorname{lpf}(N),\qquad Z(N)=N/\operatorname{lpf}(N),\quad N\ge2.
\]

The inverse coordinate convention must remain \((N,Z(N),Y(N))\): `Y_inv = N / Nat.minFac N` and `Z_inv = Nat.minFac N` in the supplied checkpoint. A new first-owner constructor must be proved equivalent **before** it is substituted into existing definitions.

The factorial magnitude/divisor pillars, factoradic address, and stacked exponent fibers are *associated relations*, not replacements for X/Y/Z. Avoid redefining the primitive modular quotient/remainder state, or conflating an exponent fiber with literal modulo-one arithmetic.

### Scope and boundary conventions

* Natural-number theorem domain: \(N\ge2\). The original \(N=1\) dot \((1,1,1)\) may be maintained as a separate plotting convention; it is not a prime.
* The **full** modular domain includes the terminal modulus \(N\), at which the residual is zero. The **detection** domain stops at \(\lfloor\sqrt N\rfloor\).
* The square-factor selector includes 1, to remain defined for primes and for \(N=2,3\).
* For complete owner layers use stages \(2\le d\le n\); the truncated extraction uses only \(2\le d\le\lfloor\sqrt n\rfloor\). Do not interchange these quantifier ranges.
* An owner is a *positive integer divisor* selected by minimality, not a supplied prime label. `Nat.Prime` appears only in equivalence theorems.

## 1. Canonical definitions

For \(N\ge2\), let

\[
\begin{aligned}
D_{\rm full}(N)&=\{d\in\mathbb N:2\le d\le N\},\\
C(N,d)&=(\lfloor N/d\rfloor,\ N\bmod d),\\
D_{\rm det}(N)&=\{d\in\mathbb N:2\le d\le\lfloor\sqrt N\rfloor\},\\
\mathcal Z_{\rm full}(N)&=\{d\in D_{\rm full}(N):d\mid N\},\\
\mathcal Z_{\rm det}(N)&=\{d\in D_{\rm det}(N):d\mid N\}.
\end{aligned}
\]

The zero-residual and divisibility predicates agree: \(N\bmod d=0\iff d\mid N\), for every positive modulus here. The terminal coordinate is \(C(N,N)=(1,0)\). The detection support may be empty; the full support contains \(N\).

Define the *prime-free first-owner selector* and the *square selector*:

\[
\begin{aligned}
Y_U(N)&=\begin{cases}\min\mathcal Z_{\rm det}(N),&\mathcal Z_{\rm det}(N)\ne\varnothing,\\N,&\mathcal Z_{\rm det}(N)=\varnothing,\end{cases}\\
Z_U(N)&=N/Y_U(N),\\
Y_\square(N)&=\max\bigl(\{1\}\cup\mathcal Z_{\rm det}(N)\bigr),\\
Z_\square(N)&=N/Y_\square(N).
\end{aligned}
\]

Use \(U_{\rm V4}(N)=(N,Y_U(N),Z_U(N))\), \(I_{\rm V4}(N)=(N,Z_U(N),Y_U(N))\), and \(S_{\rm V4}(N)=(N,Y_\square(N),Z_\square(N))\).

For a finite domain \(U_n=\{2,\ldots,n\}\), define full first ownership by

\[
\operatorname{owner}(m)=\min\{d\in\mathbb N:2\le d\le m,\ d\mid m\},\qquad m\ge2,
\]

\[
E_d(n)=\{m\in U_n:d\mid m\ \land\ (\forall j,\ 2\le j<d\implies j\nmid m)\}.
\]

Define the bounded extraction and survivor sets by

\[
X_{\rm det}(n)=\bigcup_{2\le d\le\lfloor\sqrt n\rfloor}E_d(n),\qquad
S_{\rm surv}(n)=U_n\setminus X_{\rm det}(n).
\]

For positive \(N\), base \(b\ge2\) and exponent \(e\ge1\), let

\[
V_N(b)=\{e\ge1:b^e\mid N\},\qquad L_e(N)=\{b\ge2:b^e\mid N\}.
\]

## 2. Compatibility theorems and mathematical proofs

The IDs below are stable package identifiers. All theorem targets explicitly quantified for \(N\ge2\) assume natural-number division, with nonzero divisors supplied by the definitions.

### C01 — Exact detection of compositeness

\[
\boxed{\mathcal Z_{\rm det}(N)\ne\varnothing\iff N\text{ is composite}.}
\]

**Proof.** A detected \(d\) satisfies \(2\le d\le\sqrt N<N\), so \(d\) is a proper nonunit divisor. Conversely, if \(N=ab\) with \(a,b\ge2\), the smaller of \(a,b\) is at most \(\sqrt N\) and belongs to the detection support. The integer square-root version follows because that smaller factor is an integer. QED.

### C02 — Minimal owner is prime

\[
\boxed{\operatorname{owner}(N)=\min\{d\ge2:d\mid N\}=\operatorname{lpf}(N).}
\]

**Proof.** The minimum exists because \(N\) is in the set. If a smallest divisor \(d\) were composite, it would have a divisor \(2\le j<d\); then \(j\mid N\), contradicting minimality. Thus the minimum is prime and is precisely the least prime divisor. No prime list is required to *select* it. QED.

### C03 — Unit coordinate equivalence (principal kernel gate)

\[
\boxed{Y_U(N)=\operatorname{owner}(N)=\operatorname{lpf}(N),\quad
Z_U(N)=N/\operatorname{lpf}(N).}
\]

**Proof.** If detection is nonempty, its minimum equals the unrestricted minimum: a proper divisor larger than \(\sqrt N\) comes with a complementary divisor at most \(\sqrt N\), so cannot be the first divisor. If detection is empty, C01 makes \(N\) prime and its smallest divisor at least 2 is \(N\). Apply C02, then substitute in the cofactor definition. QED.

### C04 — Prime terminal equivalences

\[
\boxed{\operatorname{Prime}(N)\iff\mathcal Z_{\rm det}(N)=\varnothing
\iff Y_U(N)=N\iff Z_U(N)=1.}
\]

**Proof.** The first equivalence is C01. For a prime the branch returns \(N\); for a composite C03 returns a proper divisor. Because \(Y_U(N)\mid N\) and is positive, \(N/Y_U(N)=1\) exactly when \(Y_U(N)=N\). QED.

### C05 — Inverse Procession equality

\[
\boxed{I_{\rm V4}(N)=(N,N/\operatorname{lpf}(N),\operatorname{lpf}(N)).}
\]

**Proof.** Exchange the last two coordinates of C03. In the checkpoint's inverse axis convention: \(Y_{\rm inv}^{\rm V4}=Y_{\rm inv}\), \(Z_{\rm inv}^{\rm V4}=Z_{\rm inv}\). QED.

### C06 — Procession of Squares selector

\[
\boxed{Y_\square(N)=\max\{d\in\mathbb N:d\mid N,\ 1\le d\le\lfloor\sqrt N\rfloor\}.}
\]

**Proof.** The set on the right is the union of \(\{1\}\) and the detection support. It is finite and nonempty. The definitions have the same maximum. In particular, if \(N\) is prime, \(S_{\rm V4}(N)=(N,1,N)\). QED.

### C07 — Square diagonal and prime-square distinction

\[
\boxed{Y_\square(N)=Z_\square(N)\iff N=t^2\text{ for some integer }t\ge2.}
\]

If the diagonal occurs, \(N=Y_\square^2\). Conversely, when \(N=t^2\), \(t\) is a divisor at the square-root boundary, so it is maximal. Moreover, \(N\) is a **prime square** iff the diagonal side \(Y_\square(N)\) is prime. A composite square such as \(36\) is diagonal in the square procession \((36,6,6)\), but its Unit coordinate is \((36,2,18)\). QED.

### C08 — Coordinate-to-owner-layer correspondence

For \(2\le d\le n\) and \(2\le m\le n\):

\[
\boxed{m\in E_d(n)\iff\operatorname{owner}(m)=d\iff Y_U(m)=d.}
\]

**Proof.** Membership says \(d\) divides \(m\) and no smaller nonunit integer divides \(m\). This is exactly the minimum-divisor definition. Apply C03. Importantly, this is the **full-layer** statement, and also applies for primes \(m=d>\sqrt n\); only the *extraction* stops at \(\sqrt n\). QED.

### C09 — Unique horizontal ownership / disjoint layers

\[
\boxed{2\le d,j\le n,\ d\ne j\Longrightarrow E_d(n)\cap E_j(n)=\varnothing.}
\]

**Proof.** If \(m\) belonged to both, C08 would yield \(Y_U(m)=d=j\). Therefore cardinality of a finite union of owner layers is the sum of their cardinalities. This is horizontal disjointness, not a theorem eliminating all MUR pair-overlap or Bonferroni corrections. QED.

### C10 — Nonempty stages are prime stages

For **all** \(2\le d\le n\):

\[
\boxed{E_d(n)\ne\varnothing\iff\operatorname{Prime}(d).}
\]

**Proof.** If \(d\) is prime, \(d\in E_d(n)\): it divides itself and has no smaller divisor at least 2. If \(d\) is composite, any proper nonunit divisor \(j<d\) divides every multiple of \(d\). Hence no integer can have \(d\) as first owner. QED.

### C11 — Square-root coverage and C12 — high-prime survivors

For \(m\in U_n\), if \(m\) is composite, there is a stage \(d\le\lfloor\sqrt n\rfloor\) with \(m\in E_d(n)\). Take \(d=Y_U(m)\); C01–C03 give \(d\le\sqrt m\le\sqrt n\). Consequently,

\[
\boxed{S_{\rm surv}(n)=\{p:\lfloor\sqrt n\rfloor<p\le n,\ \operatorname{Prime}(p)\}.}
\]

A prime at or below the cutoff owns itself and is extracted; a prime above the cutoff survives. QED.

### C13 — Factorial-domain product and primorial reconstruction

Let \(G_{\rm low}(n)=\{d:2\le d\le\lfloor\sqrt n\rfloor,\ E_d(n)\ne\varnothing\}\) and \(P_{\rm extract}(n)=\prod_{d\le\sqrt n}\prod_{m\in E_d(n)}m\), with stage lower bound 2. Then

\[
\boxed{P_{\rm extract}(n)\cdot\prod_{m\in S_{\rm surv}(n)}m=n!}
\]

and

\[
\boxed{n\#=\Bigl(\prod_{d\in G_{\rm low}(n)}d\Bigr)
\Bigl(\prod_{m\in S_{\rm surv}(n)}m\Bigr).}
\]

**Proof.** C09 and C11–C12 partition \(U_n\), giving the first product. C10 identifies the low labels as exactly the primes at most \(\sqrt n\); C12 identifies the high survivor primes. Together they partition the primes up to \(n\). This is an arithmetic construction starting with integers \(2,\ldots,n\), *not* a claim that the quotient of \(n!\) by extracted whole terms already equals \(n\#\). QED.

### C14 — Exponent fiber and horizontal owner preserve different data

For \(N>0\), \(b\ge2\), \(e\ge1\):

\[
\boxed{e\in V_N(b)\iff b\in L_e(N).}
\]

When \(b^e\mid N\), also \(b^j\mid N\) for \(1\le j\le e\). Thus the exponent stack is an initial segment of exponents. This incidence can be attached to a unique owner without collapsing multiplicity into the owner label. Example: \(\operatorname{owner}(12)=2\), but its prime-base fiber includes \((2,1),(2,2),(3,1)\). No modulo-1 interpretation is involved. QED.

### C15 — Existing-kernel adapter theorem, not a redefinition

For \(N\ge2\), after C03 and C05 compile against the actual pinned source:

\[
\boxed{Y_{\rm V4}(N)=Y_{\rm existing}(N),\quad
Z_{\rm V4}(N)=Z_{\rm existing}(N),\quad
Y_{{\rm inv},\rm V4}(N)=Y_{\rm inv,existing}(N),\quad
Z_{{\rm inv},\rm V4}(N)=Z_{\rm inv,existing}(N).}
\]

The checkpoint includes `UnitProgression.Y = Nat.minFac`, `UnitProgression.Z = n / Nat.minFac`, `UnitProgression.Z_inv = Nat.minFac`, and `UnitProgression.Y_inv = n / Nat.minFac` in historical snapshots. **Check the currently pinned source before naming/importing adapters**; no current Lean compilation has been performed here. Compatibility of the new *values* does not by itself prove that the project has switched to them as constructors.

## 3. Ordered Lean handoff — do not change the live kernel first

| Gate | Suggested file | Prerequisites | Outcome |
|---|---|---|---|
| A | `UnitModularZeroDefs.lean` | Mathlib | Full/detection domains, zero supports, unit/square selectors, owner layers; no primelist |
| B | `UnitModularOwnerPrime.lean` | A | C01–C04, with `Nat.Prime` only in results |
| C | `UnitModularProcessionCompatibility.lean` | B + pinned existing files | C05–C08 and C15 adapters |
| D | `UnitModularOwnerLayers.lean` | B, C | C09–C12; distinguish full layers vs truncated extraction |
| E | `UnitModularFactorialBridge.lean` | D | C13; factorial-domain product and primorial reconstruction |
| F | `UnitModularExponentFiber.lean` | A | C14 and owner–exponent incidence |
| G | `UnitModularMURAdapter.lean` | C–F + actual MUR/CRT/FiberSpace source | Prove *specific* existing-obstruction compatibility; only then consider replacing a proof-critical overlap calculation |

**Compilation conditions:** use the project-pinned Lean/Mathlib; no `sorry`, user-added axioms, `decide`/`native_decide` as proof shortcuts, or unverified theorem-name guesses. Verify each import individually, inspect `#print axioms` for exported main theorems, and leave the existing `Y`, `Z`, `Y_inv`, `Z_inv`, `primeGenerators`, `crtOrbitPeriod`, MUR, OMC and FiberSpace code unchanged until the adapter theorems build.

**No broad PIE conclusion:** C09 is an exact disjoint partition of *integers assigned to owners*. It does not imply that reflected pairs, overlapping divisibility incidences, or the previously identified overlap deficit are disjoint. Those require their own bridge and budget theorems.

## 4. Finite regression fixtures (not mathematical proofs)

| N | Detection zeros | Unit (X,Y,Z) | Inverse (X,Y,Z) | Squares (X,Y,Z) |
|---:|---|---|---|---|
| 2 | ∅ | (2,2,1) | (2,1,2) | (2,1,2) |
| 3 | ∅ | (3,3,1) | (3,1,3) | (3,1,3) |
| 4 | {2} | (4,2,2) | (4,2,2) | (4,2,2) |
| 7 | ∅ | (7,7,1) | (7,1,7) | (7,1,7) |
| 12 | {2,3} | (12,2,6) | (12,6,2) | (12,3,4) |
| 25 | {5} | (25,5,5) | (25,5,5) | (25,5,5) |
| 36 | {2,3,4,6} | (36,2,18) | (36,18,2) | (36,6,6) |
| 49 | {7} | (49,7,7) | (49,7,7) | (49,7,7) |

For \(n=50\), first-owner stage labels through the detection cutoff 7 are \(2,3,5,7\). High survivors are \(11,13,17,19,23,29,31,37,41,43,47\). These are regression checks of the same definitions, not evidence for an infinite Goldbach bound.

## 5. Decision record

**Freeze the mathematical meanings**, then prove the adapters in a separate Lean namespace/module. Do **not** redefine `UnitProgression.Y` or `Z` in place. Once C01–C15 compile and the current source imports are verified, a targeted constructor refactor can be evaluated independently of existing Goldbach defect and countercase results.
