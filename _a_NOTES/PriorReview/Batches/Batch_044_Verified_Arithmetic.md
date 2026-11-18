# Batch 044 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 044  
**Source files:** 1 PDF  
**Catalogued source size:** 269,709 bytes  
**Source date:** 2026-10-05  
**Historical archive window:** approximately 2026-09-04 to 2026-09-19  
**Record namespace:** `PR-044-*`

## Source register

| Ref | Source | Manifest folder | Catalogued bytes | Source pages |
|---|---|---|---:|---:|
| S01 | [5UP_GeminiDataExports_Historical_Reference_2026-10-05.pdf](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view) | `checkpoint_2026-10-05/` | 269,709 | 14 |

## Evidence classes

- **Exact mathematical definition:** canonical arithmetic states and counting objects recorded by the historical reference.
- **Universal exact arithmetic:** exact identities following from the stated integer coordinates.
- **Universal exact conditional theorem:** elementary theorems with explicit domains and deductive verification.
- **Independently checked finite arithmetic:** the source's bounded calibration examples reproduced by direct enumeration or integer arithmetic.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 13 |
| Universal exact arithmetic | 9 |
| Universal exact conditional theorem | 25 |
| Independently checked finite arithmetic | 5 |
| **Total** | **52** |

## Numbered mathematical records


### Unit, Inverse, Squares, and factor states

#### PR-044-001 — Unit Procession coordinate

**Classification:** Exact mathematical definition.

**Statement:** For $n\ge2$, define $Y_U(n)=\operatorname{lpf}(n)$ and $Z_U(n)=n/\operatorname{lpf}(n)$; the Unit state is $(n,Y_U(n),Z_U(n))$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** This is the original shared-$X$ Unit coordinate retained in the historical source.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-002 — Unit factor reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $n=Y_U(n)Z_U(n)$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** The cofactor is defined by $Z_U(n)=n/Y_U(n)$; $Y_U(n)$ divides $n$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-003 — Unit prime-state equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ prime}\iff Z_U(n)=1$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** For a prime $n$, $\operatorname{lpf}(n)=n$. If $n/\operatorname{lpf}(n)=1$, the least prime divisor equals $n$, so $n$ is prime.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-004 — Unit composite cofactor criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ composite}\iff Z_U(n)\ge2$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** It is the complementary case of the Unit prime-state equivalence; $Z_U(n)$ is a positive integer.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-005 — Inverse Procession coordinate

**Classification:** Exact mathematical definition.

**Statement:** $Y_I(n)=n/\operatorname{lpf}(n)$ and $Z_I(n)=\operatorname{lpf}(n)$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** The source defines the Inverse Procession by exchanging the Unit cofactor and LPF axes.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-006 — Inverse-state factor reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $Y_I(n)Z_I(n)=n$ and $(Y_I(n),Z_I(n))=(Z_U(n),Y_U(n))$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** Both statements follow by substitution of the two Procession coordinate definitions.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-007 — Procession of Squares lower factor

**Classification:** Exact mathematical definition.

**Statement:** $a(n)=\max\{d\in\mathbb N:d\mid n,\ 1\le d\le\sqrt n\}$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** The historical Procession of Squares selects the largest integer divisor on or below the square-root boundary.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-008 — Procession of Squares upper factor

**Classification:** Exact mathematical definition.

**Statement:** $b(n)=n/a(n)$ and the Squares state is $(n,a(n),b(n))$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** The complementary factor is the quotient of the number by its greatest divisor not exceeding the square root.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-009 — Balanced-factor bounds

**Classification:** Universal exact conditional theorem.

**Statement:** $a(n)\le\sqrt n\le b(n)$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** The first inequality is in the defining set for $a$. Since $n=a b$ and $a\le\sqrt n$, division gives $b=n/a\ge\sqrt n$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-010 — Squares prime-state criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $n\text{ prime}\iff a(n)=1$.

**Hypotheses / audit scope:** Integer $n\ge2$.

**Derivation / source evidence:** A composite has a divisor between $2$ and $\sqrt n$, while the only divisor of a prime in this range is $1$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-011 — Squares diagonal at a perfect square

**Classification:** Universal exact conditional theorem.

**Statement:** $n=k^2\implies a(n)=b(n)=k$.

**Hypotheses / audit scope:** Integer $k\ge2$.

**Derivation / source evidence:** $k\mid k^2$ and $k=\sqrt n$; it is the largest possible divisor in the defining domain.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-012 — Semiprime Unit state

**Classification:** Universal exact conditional theorem.

**Statement:** $n=pq$ with primes $p\le q$ implies $(Y_U(n),Z_U(n))=(p,q)$.

**Hypotheses / audit scope:** Primes $p,q$ with $p\le q$.

**Derivation / source evidence:** The least prime divisor of $pq$ is $p$; its cofactor is $q$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.


### Mirrored MUR geometry and prime pairs

#### PR-044-013 — MUR midpoint endpoints

**Classification:** Exact mathematical definition.

**Statement:** For even $E=2M$ and radius $R$, define $L_R=M-R$ and $U_R=M+R$.

**Hypotheses / audit scope:** Integers $M,R$; require $L_R\ge2$ in prime-pair applications.

**Derivation / source evidence:** The archive uses these endpoints for the MUR reflected pair.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-014 — Fixed-sum mirrored identity

**Classification:** Universal exact arithmetic.

**Statement:** $L_R+U_R=2M=E$.

**Hypotheses / audit scope:** Integers $M,R$.

**Derivation / source evidence:** Adding $M-R$ and $M+R$ cancels the radius.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-015 — Full reflected gap

**Classification:** Universal exact arithmetic.

**Statement:** $U_R-L_R=2R$.

**Hypotheses / audit scope:** Integers $M,R$.

**Derivation / source evidence:** Subtract the midpoint endpoint definitions.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-016 — Difference-of-squares product

**Classification:** Universal exact arithmetic.

**Statement:** $L_RU_R=M^2-R^2$.

**Hypotheses / audit scope:** Integers $M,R$.

**Derivation / source evidence:** $(M-R)(M+R)=M^2-R^2$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-017 — Goldbach complement reflection

**Classification:** Exact mathematical definition.

**Statement:** $\rho_E(x)=E-x$.

**Hypotheses / audit scope:** Integer $E$.

**Derivation / source evidence:** The source identifies the complement as reflection about the fixed target.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-018 — Reflection is involutive

**Classification:** Universal exact arithmetic.

**Statement:** $\rho_E(\rho_E(x))=x$.

**Hypotheses / audit scope:** Integers $E,x$.

**Derivation / source evidence:** $E-(E-x)=x$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-019 — Source-prime to radius coordinate

**Classification:** Universal exact conditional theorem.

**Statement:** $s<M\implies R=M-s>0$ and $M-R=s$.

**Hypotheses / audit scope:** Even $E=2M$; integer source $s<M$.

**Derivation / source evidence:** Substituting $R=M-s$ into the lower midpoint endpoint yields $s$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-020 — Source complement equals upper midpoint endpoint

**Classification:** Universal exact conditional theorem.

**Statement:** $s<M,\ R=M-s\implies E-s=M+R$.

**Hypotheses / audit scope:** Even $E=2M$ and integer $s<M$.

**Derivation / source evidence:** $E-s=2M-s=M+(M-s)$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-021 — Goldbach pair as two Unit prime states

**Classification:** Universal exact conditional theorem.

**Statement:** $(L_R,U_R)$ is a prime pair exactly when $Z_U(L_R)=Z_U(U_R)=1$.

**Hypotheses / audit scope:** Even $E=2M$ and endpoints $L_R,U_R\ge2$.

**Derivation / source evidence:** Apply the Unit prime-state equivalence to each endpoint.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.

#### PR-044-022 — Midpoint parabola finite secant relation

**Classification:** Universal exact arithmetic.

**Statement:** $(L_{R_2}U_{R_2})-(L_{R_1}U_{R_1})=R_1^2-R_2^2$.

**Hypotheses / audit scope:** Integers $M,R_1,R_2$.

**Derivation / source evidence:** Apply the source difference-of-squares identity at both radii and subtract.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 5.


### Quotient/residual signatures and CRT

#### PR-044-023 — Complete quotient/residual modular state

**Classification:** Exact mathematical definition.

**Statement:** $Q_m(n)=\lfloor n/m\rfloor$, $r_m(n)=n-mQ_m(n)$, with $0\le r_m(n)<m$.

**Hypotheses / audit scope:** Integer $n$, positive modulus $m$.

**Derivation / source evidence:** The historical Full Modular Signature retained both quotient and residual information.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-024 — Euclidean reconstruction

**Classification:** Universal exact arithmetic.

**Statement:** $n=mQ_m(n)+r_m(n)$.

**Hypotheses / audit scope:** Integer $n$, positive modulus $m$.

**Derivation / source evidence:** This is the Euclidean division equation defining the modular state.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-025 — Divisibility as modular zero

**Classification:** Universal exact conditional theorem.

**Statement:** $m\mid n\iff r_m(n)=0$.

**Hypotheses / audit scope:** Integer $n$, positive integer modulus $m$.

**Derivation / source evidence:** A zero residual is exactly an integer quotient with no remainder.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-026 — Full Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FullSig}_{\mathcal D}(n)=\{(m,Q_m(n),r_m(n)):m\in\mathcal D\}$.

**Hypotheses / audit scope:** Finite declared set $\mathcal D$ of positive integer moduli.

**Derivation / source evidence:** The source defines the full signature over a selected family including composite moduli.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-027 — Prime Modular Signature

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{PrimeSig}_{\mathcal P}(n)=\{(p,Q_p(n),r_p(n)):p\in\mathcal P\}$.

**Hypotheses / audit scope:** Finite declared set $\mathcal P$ of prime moduli.

**Derivation / source evidence:** The source restricts the modular signature to prime-indexed quotient/residual fibers.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 7.

#### PR-044-028 — Prime signature is a restriction of full signature

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal P\subseteq\mathcal D\implies \operatorname{PrimeSig}_{\mathcal P}(n)=\operatorname{FullSig}_{\mathcal D}(n)|_{\mathcal P}$.

**Hypotheses / audit scope:** Finite $\mathcal D$ of positive moduli, prime subset $\mathcal P$.

**Derivation / source evidence:** The two signatures use the same Euclidean coordinates on their common modulus indices.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 7.

#### PR-044-029 — MUR paired modular obstruction rays

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid(M-R)\iff R\equiv M\pmod q$ and $q\mid(M+R)\iff R\equiv-M\pmod q$.

**Hypotheses / audit scope:** Positive prime $q$; integers $M,R$.

**Derivation / source evidence:** Rearrange the zero-residual congruences at the two reflected endpoints.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-030 — Odd-prime ray collision criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $M\equiv-M\pmod q\iff q\mid E$, where $E=2M$.

**Hypotheses / audit scope:** Odd prime $q$; integer $M$.

**Derivation / source evidence:** The residues coincide iff $q\mid 2M$; as $q$ is odd this is equivalent to $q\mid E$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-031 — Local paired allowed-class cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** If $\nu_q(E)=1$ for $q\mid E$ and $\nu_q(E)=2$ otherwise, then $\#\mathrm{Allowed}_q=q-\nu_q(E)$.

**Hypotheses / audit scope:** Odd prime $q$; even target $E=2M$.

**Derivation / source evidence:** There are $q$ radius residues and $\nu_q(E)$ distinct forbidden classes.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 6.

#### PR-044-032 — Finite CRT survivor capacity

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\mathrm{Allowed}_{\mathcal Q}=\prod_{q\in\mathcal Q}(q-\nu_q(E))$.

**Hypotheses / audit scope:** Finite set $\mathcal Q$ of distinct odd primes; complete product period $L=\prod_{q\in\mathcal Q}q$.

**Derivation / source evidence:** The Chinese remainder theorem gives a bijection between global residue classes and choices of local residues; multiply the local allowed cardinalities.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 7.


### Complementary/OMC ownership and exact loss accounting

#### PR-044-033 — Complementary Procession

**Classification:** Exact mathematical definition.

**Statement:** $c_E(s)=E-s$ for a fixed target $E$ and source integer $s$.

**Hypotheses / audit scope:** Integers $E,s$; prime source $s$ in OMC applications.

**Derivation / source evidence:** The source/complement orientation classifies the reflected integer $E-s$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-034 — Finite prime-source universe

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal P_E=\{s\text{ prime}:s\in I_E,\ E-s\ge2\}$.

**Hypotheses / audit scope:** Even integer target $E$ and a declared finite source-index set $I_E$.

**Derivation / source evidence:** The source-side index is restricted to eligible prime inputs and classified through their complements.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-035 — Proper complement owner set

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal O_E(s)=\{p\text{ prime}:p^2\le E-s,\ p\mid(E-s)\}$.

**Hypotheses / audit scope:** Integer complement $c_E(s)=E-s\ge2$.

**Derivation / source evidence:** Proper obstruction uses prime factors at or below the complement square-root horizon.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-036 — Reflected owner phase

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid(E-s)\iff s\equiv E\pmod p$.

**Hypotheses / audit scope:** Prime $p$ and integers $E,s$.

**Derivation / source evidence:** Both congruences express $E-s\equiv0\pmod p$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-037 — Composite complement certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $c_E(s)\text{ composite}\iff\mathcal O_E(s)\ne\varnothing$.

**Hypotheses / audit scope:** Integer complement $c_E(s)\ge2$.

**Derivation / source evidence:** Every composite integer has a prime divisor at most its square root; conversely a proper divisor $p\le\sqrt c$ implies $c\ge p^2$ and composite.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-038 — Canonical first owner

**Classification:** Exact mathematical definition.

**Statement:** $\operatorname{FirstOwner}_E(s)=\operatorname{lpf}(E-s)$ for composite $E-s$.

**Hypotheses / audit scope:** Integer $E-s\ge4$ composite.

**Derivation / source evidence:** The least prime divisor labels the canonical complementary obstruction.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-039 — Unique least-prime-factor ownership

**Classification:** Universal exact conditional theorem.

**Statement:** Every composite $c\ge4$ has exactly one least prime factor and therefore belongs to exactly one first-owner class.

**Hypotheses / audit scope:** Composite integer $c\ge4$.

**Derivation / source evidence:** The nonempty finite set of prime divisors has a unique minimum.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 11.

#### PR-044-040 — Disjoint first-owner partition

**Classification:** Universal exact conditional theorem.

**Statement:** $\mathcal B=\bigsqcup_p\{s\in\mathcal B:\operatorname{lpf}(E-s)=p\}$ for a finite source set $\mathcal B$ whose complements are all composite.

**Hypotheses / audit scope:** Finite $\mathcal B$; every $E-s\ge4$ composite.

**Derivation / source evidence:** Each source has exactly one least-prime-factor label, and two different labels cannot own the same source.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 11.

#### PR-044-041 — Source-fiber good/composite decomposition

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathcal P_E|=|\{s\in\mathcal P_E:E-s\text{ prime}\}|+\sum_p|\{s\in\mathcal P_E:E-s\text{ composite},\ \operatorname{lpf}(E-s)=p\}|$.

**Hypotheses / audit scope:** Finite eligible source set $\mathcal P_E$, each complement $E-s\ge2$.

**Derivation / source evidence:** Prime complementary states and unique composite-owner classes are disjoint and cover the finite strict source set.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-042 — Countercase as an exact saturated zero-fiber cover

**Classification:** Universal exact conditional theorem.

**Statement:** $\{s\in\mathcal P_E:E-s\text{ prime}\}=\varnothing\iff\mathcal P_E=\bigcup_p\{s\in\mathcal P_E:p\in\mathcal O_E(s)\}$.

**Hypotheses / audit scope:** Even integer target $E$; finite eligible prime-source set $\mathcal P_E$ with $E-s\ge2$.

**Derivation / source evidence:** By the proper-factor criterion, each complement is either prime or has a certified owner; the equivalence follows by taking complements within the source set.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 11.

#### PR-044-043 — Square-root completion of first-owner search

**Classification:** Universal exact conditional theorem.

**Statement:** $c\text{ composite}\implies \operatorname{lpf}(c)\le\lfloor\sqrt c\rfloor$.

**Hypotheses / audit scope:** Integer $c\ge4$ composite.

**Derivation / source evidence:** A factorization $c=ab$ with $1<a\le b$ implies $a\le\sqrt c$; the least prime factor is at most $a$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-044 — Proper-owner square activation

**Classification:** Universal exact conditional theorem.

**Statement:** $p=\operatorname{lpf}(c)$ and $c$ composite imply $p^2\le c$.

**Hypotheses / audit scope:** Prime $p$; composite $c$.

**Derivation / source evidence:** The cofactor $c/p$ is an integer at least $p$ by minimality of $p$, giving $c\ge p^2$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 8.

#### PR-044-045 — Exact incidence/redundancy survivor ledger

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathrm{Survivors}|=|U|-\sum_{u\in U}m(u)+\sum_{u\in U}\max\{m(u)-1,0\}$, where $m(u)$ is the number of active obstruction sets containing $u$.

**Hypotheses / audit scope:** Finite universe $U$; finite family of obstruction subsets $A_j\subseteq U$; $m(u)=\#\{j:u\in A_j\}$; survivors $U\setminus\bigcup_j A_j$.

**Derivation / source evidence:** Each covered point has $m\ge1$ and contributes $-m+(m-1)=-1$; uncovered points have $m=0$ and contribute zero to both corrections.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 11.

#### PR-044-046 — Exact single-stage survivor recurrence

**Classification:** Universal exact arithmetic.

**Statement:** $S_{\mathrm{after}}=S_{\mathrm{before}}-N_p$.

**Hypotheses / audit scope:** Finite candidate set at stage $p$; $N_p$ is the number of previously surviving candidates newly removed at this stage.

**Derivation / source evidence:** Survivors are partitioned into genuinely new hits and remaining survivors.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 11.


### Historical finite arithmetic calibrations

#### PR-044-047 — E=68 initial parity-valid radius population

**Classification:** Independently checked finite arithmetic.

**Statement:** At $E=68$, $M=34$, the admissible odd radii $R\in\{1,3,\ldots,31\}$ number $16$.

**Hypotheses / audit scope:** Endpoints $34-R\ge3$ and $34+R$ odd; strictly positive odd prime-pair domain.

**Derivation / source evidence:** The odd integers from $1$ through $31$ form an arithmetic progression of length $(31+1)/2=16$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

#### PR-044-048 — E=68 exact proper-obstruction telescope

**Classification:** Independently checked finite arithmetic.

**Statement:** For $E=68$, proper odd-prime filtering at $p=3,5,7$ yields survivor cardinalities $16\to6\to3\to2$.

**Hypotheses / audit scope:** Initial 16 odd-radius states; a prime $p$ removes a state only if it properly divides an endpoint $n>p$.

**Derivation / source evidence:** Direct enumeration gives 6 survivors after the $3$ stage, 3 after $5$, and 2 after $7$, agreeing with the source trace.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

#### PR-044-049 — E=68 final prime-pair survivors

**Classification:** Independently checked finite arithmetic.

**Statement:** The terminal pairs in the $E=68$ parity-valid radius domain are $(7,61)$ and $(31,37)$.

**Hypotheses / audit scope:** Even target $68$; unordered odd-prime pairs with lower member at least $3$.

**Derivation / source evidence:** Both pairs sum to $68$. Trial division through $\lfloor\sqrt{61}\rfloor=7$ verifies $7,31,37,61$ are prime; the filtered $16$-radius list has precisely these two survivors.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

#### PR-044-050 — E=296 three-distinct-prime paired-incidence example

**Classification:** Independently checked finite arithmetic.

**Statement:** For $E=296$ and $R=13$, the endpoints are $135=3^3\cdot5$ and $161=7\cdot23$. The distinct proper prime obstruction labels $\{3,5,7\}$ occur on this single reflected pair.

**Hypotheses / audit scope:** $M=148$, $R=13$; count proper prime divisors satisfying $p^2\le$ their respective endpoint.

**Derivation / source evidence:** $148-13=135$, $148+13=161$; $3^2,5^2\le135$ and $7^2\le161$. Thus the paired incidence contains at least three distinct proper prime labels, as recorded for this target.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

#### PR-044-051 — Seven-smallest-odd-primes product

**Classification:** Independently checked finite arithmetic.

**Statement:** $3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19=4{,}849{,}845$.

**Hypotheses / audit scope:** The seven smallest odd primes $3,5,7,11,13,17,19$.

**Derivation / source evidence:** Direct exact integer multiplication verifies the reported calibration product.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

#### PR-044-052 — Lower bound for seven distinct odd prime divisors

**Classification:** Universal exact conditional theorem.

**Statement:** $n$ has at least seven distinct odd prime divisors $\implies n\ge4{,}849{,}845$.

**Hypotheses / audit scope:** Positive integer $n$ with at least seven distinct odd prime divisors.

**Derivation / source evidence:** The product of any seven distinct odd primes is at least the product of the seven smallest odd primes, and that product divides $n$.

**Source:** [S01](https://drive.google.com/file/d/1bEbim8JUORj1PO8v994rPTF9fUAavxZZ/view), p. 14.

## Source provenance and bounded audit details

- **Historical source:** the GeminiDataExports retrospective records the early 5UP factor processions, mirrored MUR geometry, modular signatures, first ownership, and source/complement orientation. The extracted formulas retain their original coordinate meanings and are mathematically verified under their listed assumptions. [S01], pp. 5–11.
- **Finite calibration reproduction:** $E=68$ was independently filtered by proper odd-prime stages; the final pairs are $(7,61)$ and $(31,37)$. [S01], p. 14.
- **Paired incidence reproduction:** $E=296$, $R=13$ gives proper labels $3,5,7$ across endpoints $135$ and $161$. [S01], p. 14.
- **Owner-depth arithmetic reproduction:** the minimum product of seven distinct odd primes is $4{,}849{,}845$. [S01], p. 14.
- **Reported accepted Lean theorem inventories in this source:** the volume identifies historical Lean snapshots and rigorous reviews; it provides no named module-level theorem/axiom receipt within its own pages. Exact mathematical statements are separately classified above.
- **Other historical measurements:** the volume preserves named September audit findings and a modulo-6 overlap measurement at $E=10{,}000$. Those observations remain in the historical source with their stated calibration scope.

**Next assigned batch:** Batch 045 — `5UP_Framework_Processions_Progressions_Uses_Discoveries_2026-10-05.pdf`.
