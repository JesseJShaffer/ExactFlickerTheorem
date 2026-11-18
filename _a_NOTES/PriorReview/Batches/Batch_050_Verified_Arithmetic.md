# Batch 050 — Verified Arithmetic and Theorems

**Project:** 5UP-MUR-Space  
**Manifest:** `LEDGERLOG_BATCH_MANIFEST_2026-10-13.md`  
**Batch:** 050  
**Source files:** 12 Markdown/JSON historical and checkpoint documents  
**Catalogued source bytes:** 173,888  
**Period represented:** September 2026 to October 5, 2026  
**Record namespace:** `PR-050-*`

## Source register

| Ref | Source | Manifest folder | Bytes |
|---|---|---|---:|
| S01 | [5UP_Ancillary_Conjectures_Research_Recommendations_2026-10-05.md](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view) | `checkpoint_2026-10-05/` | 15,184 |
| S02 | [Copy of 5UP-Research-v2-2026-09-13.md](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view) | `Historical/` | 27,743 |
| S03 | [Copy of 5UP-Project-Coordination-Plan-v2-2026-09-13.md](https://drive.google.com/file/d/1jgYz1q7tcxOT1vjJpkaIlpLdnFvYAq5p/view) | `Historical/` | 41,246 |
| S04 | [5UP_5iBER_Ledger_Checkpoint_2026-09-21.md](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view) | `Historical/` | 8,341 |
| S05 | [STEP7_PLAN_v1.md](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view) | `Historical/` | 8,513 |
| S06 | [S1Gemini_Full_Discussions_Rigorous_Review_2026-09-18.json](https://drive.google.com/file/d/1eRGkypcWUKEEsZ8O66Jn8yFrT7phdhcq/view) | `Historical/` | 17,061 |
| S07 | [S1Gemini_Full_Discussions_Rigorous_Review_2026-09-18.md](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view) | `Historical/` | 22,405 |
| S08 | [Project progress check.md](https://drive.google.com/file/d/1slowAli4U18mxIuSwPbV8u6fPrHR1a1W/view) | `Historical/` | 6,156 |
| S09 | [Pasted markdown(1).md](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view) | `Historical/` | 8,950 |
| S10 | [Pasted markdown.md](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view) | `Historical/` | 10,227 |
| S11 | [Lean_Tail_Cutoff_Exact_Frontier_Recommendations_2026-09-15.md](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view) | `Historical/` | 2,525 |
| S12 | [Lean_Midpoint_Parity_Rebase_PostRun_Recommendations_2026-09-15(2).md](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view) | `Historical/` | 5,537 |

**Cross-source alignment:** S02 and S03 share the September 13 integration identities; S06 provides the structured companion to S07; S04 is the September 21 named compiled-bridge checkpoint. Each statement retains its source checkpoint and evidence status.

## Scope and verification vocabulary

**Universal arithmetic / to infinity.** An exact identity or conditional theorem applies for every integer, finite prime family or finite set satisfying its stated hypotheses. “To infinity” refers to this unbounded quantified domain.

**Source-reported formal validation.** The source records named Lean modules, dated build-job counts and ordinary accepted foundations. These records preserve the precise checkpoint claimed by the source.

**Finite validation.** The source reports checks on an explicitly bounded target or run population. Numerical results and their finite domains are recorded together.

**Arithmetic derivation and project method.** Each numbered record includes a statement, hypotheses/scope, supporting arithmetic or dated report, project relationship, and named source section/line location.

## Record totals

| Evidence class | Records |
|---|---:|
| Exact mathematical definition | 40 |
| Universal exact arithmetic identity | 8 |
| Universal exact conditional theorem | 93 |
| Source-reported formal validation | 3 |
| Source-reported finite validation | 6 |
| **Total** | **150** |

## Numbered mathematical records

### Ancillary arithmetic: coprime masks, square windows and prime constellations

#### PR-050-001 — Finite-support primorial modulus

**Classification:** Exact mathematical definition.

**Statement:** $W=\prod_{p\in S}p$ for a finite set $S$ of distinct primes.

**Hypotheses / scope:** $S$ finite and $p$ ranges over positive primes.

**Arithmetic derivation / reported evidence:** The product is square-free and carries exactly the selected prime support.

**Method / project relationship:** 5UP arbitrary-support CRT frames; Jacobsthal and generalized constellations.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3, lines 60–73.

#### PR-050-002 — Coprime PrefixMask

**Classification:** Exact mathematical definition.

**Statement:** $B_W(r)={\bf1}_{\gcd(r,W)=1}$.

**Hypotheses / scope:** $W\ge1$ and $r\in\mathbb Z$.

**Arithmetic derivation / reported evidence:** The gcd predicate supplies a $W$-periodic binary mask.

**Method / project relationship:** PrefixMask/Jacobsthal zero-run analysis and general wheel generation.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3, lines 63–72.

#### PR-050-003 — Coprime mask period

**Classification:** Universal exact conditional theorem.

**Statement:** $B_W(r+kW)=B_W(r)$.

**Hypotheses / scope:** $W\ge1$, integers $r,k$.

**Arithmetic derivation / reported evidence:** $\gcd(r+kW,W)=\gcd(r,W)$.

**Method / project relationship:** Anchored phase transport and exact Jacobsthal periodicity.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3, lines 63–100.

#### PR-050-004 — Coprime CRT period cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{r=0}^{W-1}B_W(r)=\varphi(W)=\prod_{p\in S}(p-1)$.

**Hypotheses / scope:** $S$ a finite set of distinct primes and $W=\prod_{p\in S}p$.

**Arithmetic derivation / reported evidence:** CRT multiplies the $p-1$ nonzero residues modulo each $p$.

**Method / project relationship:** Whole-period Jacobsthal/PrefixMask structural capacity.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3 J2, lines 86–94.

#### PR-050-005 — Anchored coprime interval count

**Classification:** Exact mathematical definition.

**Statement:** $C_W(K;a)=\#\{0\le t<K:\gcd(a+t,W)=1\}$.

**Hypotheses / scope:** $W\ge1$, integers $a$, $K\ge0$.

**Arithmetic derivation / reported evidence:** Defines a translated PrefixMask cardinality.

**Method / project relationship:** Physical Jacobsthal candidate count and arbitrary-anchor query.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3 J3, lines 90–98.

#### PR-050-006 — Anchored coprime period-plus-remainder

**Classification:** Universal exact conditional theorem.

**Statement:** $C_W(K;a)=\lfloor K/W\rfloor\varphi(W)+R_W(K;a)$, where $R_W(K;a)=\sum_{0\le t<K\bmod W} B_W(a+t)$.

**Hypotheses / scope:** $W$ a square-free prime-support product and $K\ge0$.

**Arithmetic derivation / reported evidence:** Partition the interval into complete $W$-periods and the final anchored prefix.

**Method / project relationship:** Exact finite Jacobsthal counting and short-window 5UP rank interface.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3 J3, lines 90–99.

#### PR-050-007 — Periodic zero-run length

**Classification:** Exact mathematical definition.

**Statement:** The longest cyclic zero-run of $B_W$ is the largest number of consecutive residue positions with $\gcd(r,W)>1$.

**Hypotheses / scope:** $W\ge2$ and cyclic residues modulo $W$.

**Arithmetic derivation / reported evidence:** A finite maximum exists over the finite periodic mask.

**Method / project relationship:** Jacobsthal/covering-gap study using PrefixMask.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §3 J1, lines 80–85.

#### PR-050-008 — Legendre square-window interval

**Classification:** Exact mathematical definition.

**Statement:** $I_n=\{m\in\mathbb Z:n^2<m<(n+1)^2\}$ has cardinality $2n$.

**Hypotheses / scope:** Integer $n\ge1$.

**Arithmetic derivation / reported evidence:** $(n+1)^2-n^2-1=2n$.

**Method / project relationship:** Procession of Squares / Square-Lighthouse bounded candidate universe.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4, lines 137–153.

#### PR-050-009 — Universal square-window prime certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $m\in I_n\implies(m\text{ prime}\iff\gcd(m,n\#)=1)$.

**Hypotheses / scope:** $n\ge2$, $n^2<m<(n+1)^2$; $n\#$ is product of primes $p\le n$.

**Arithmetic derivation / reported evidence:** Every composite $m$ has a prime factor at most $\lfloor\sqrt m\rfloor\le n$; primes in the interval exceed $n$.

**Method / project relationship:** An exact complete prime classifier inside the square-lighthouse window.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4, lines 137–151.

#### PR-050-010 — Square-Lighthouse translated obstruction phase

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid(n^2+t)\iff t\equiv-n^2\pmod p$.

**Hypotheses / scope:** Integers $n,t$ and prime $p$.

**Arithmetic derivation / reported evidence:** Rearrange the divisibility congruence.

**Method / project relationship:** Quadratic anchor phase for square-window PrefixMask and character studies.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4, lines 163–179.

#### PR-050-011 — Square-anchor zero phase

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid n\implies[p\mid(n^2+t)\iff t\equiv0\pmod p]$.

**Hypotheses / scope:** Prime $p$ divides $n$; integer $t$.

**Arithmetic derivation / reported evidence:** $n^2\equiv0\pmod p$ in the preceding phase formula.

**Method / project relationship:** Local Lighthouse phase synchronization at square anchors.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4, lines 163–179.

#### PR-050-012 — Legendre prime-count equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{m\in I_n:\gcd(m,n\#)=1\}=\#\{m\in I_n:m\text{ prime}\}$.

**Hypotheses / scope:** Integer $n\ge2$.

**Arithmetic derivation / reported evidence:** Apply the square-window prime certificate pointwise.

**Method / project relationship:** Exactly translates square-window primality into a PrefixMask rank.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4, lines 137–161.

#### PR-050-013 — Brocard consecutive-prime-square certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $p_k^2<m<p_{k+1}^2\implies(m\text{ prime}\iff\gcd(m,p_k\#)=1)$.

**Hypotheses / scope:** $p_k,p_{k+1}$ consecutive primes and $m$ integer in the open interval.

**Arithmetic derivation / reported evidence:** $\sqrt m<p_{k+1}$ and every smaller prime is at most $p_k$; interval primes exceed $p_k$.

**Method / project relationship:** Exact prime count between successive prime squares by a finite primorial mask.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4 Brocard, lines 199–214.

#### PR-050-014 — Oppermann paired square-centered intervals

**Classification:** Exact mathematical definition.

**Statement:** $I_n^-=(n(n-1),n^2)$ and $I_n^+=(n^2,n(n+1))$ are open intervals on opposite sides of $n^2$.

**Hypotheses / scope:** Integer $n\ge2$.

**Arithmetic derivation / reported evidence:** Defines the square-centered lower and upper prime-search intervals.

**Method / project relationship:** Partition/MUR reflection applied at a multiplicative square anchor.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §4 Oppermann, lines 181–198.

#### PR-050-015 — Grimm divisor-owner family

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal P_i=\{p:p\text{ prime and }p\mid n+i\}$ for $1\le i\le k$.

**Hypotheses / scope:** Consecutive composite integers $n+1,\ldots,n+k$.

**Arithmetic derivation / reported evidence:** Each divisor-owner set is a finite prime-support set.

**Method / project relationship:** Full-incidence rather than first-owner-only reconstruction for Grimm matching.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §5, lines 235–254.

#### PR-050-016 — Grimm distinct-owner reformulation

**Classification:** Universal exact conditional theorem.

**Statement:** A distinct-prime-divisor assignment for $n+1,\ldots,n+k$ exists exactly when $(\mathcal P_i)_{i=1}^k$ admits a system of distinct representatives.

**Hypotheses / scope:** Consecutive composites and owner sets $\mathcal P_i$ above.

**Arithmetic derivation / reported evidence:** An assignment is an injective map selecting one prime from each owner set.

**Method / project relationship:** Finite bipartite matching/Hall graph for LPF/GPF full-incidence research.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §5, lines 235–255.

#### PR-050-017 — Large-prime owner uniqueness in consecutive runs

**Classification:** Universal exact conditional theorem.

**Statement:** $p>k$ and $p\mid(n+i),p\mid(n+j)$ with $1\le i,j\le k\implies i=j$.

**Hypotheses / scope:** $p$ prime, $k\ge1$, integer $n$.

**Arithmetic derivation / reported evidence:** $p\mid(i-j)$ and $|i-j|<p$, hence $i=j$.

**Method / project relationship:** Automatic large-owner injection and a finite small-owner collision core.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §5, lines 255–270.

#### PR-050-018 — Prime-constellation shift pattern

**Classification:** Exact mathematical definition.

**Statement:** $H=\{h_1,\ldots,h_r\}$ is a finite integer shift pattern; $\nu_p(H)=\#\{h_i\bmod p\}$.

**Hypotheses / scope:** $H$ finite; $p$ prime.

**Arithmetic derivation / reported evidence:** Distinct residues represent the locally forbidden translates.

**Method / project relationship:** Generalizes Twin $+2$ and Goldbach finite local phase counting.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §6, lines 304–323.

#### PR-050-019 — Constellation local allowed count

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{x\bmod p:p\nmid(x+h_i)\text{ for every }i\}=p-\nu_p(H)$.

**Hypotheses / scope:** $H$ finite and $p$ prime.

**Arithmetic derivation / reported evidence:** The forbidden values are the distinct negatives of shift residues.

**Method / project relationship:** Universal finite-local prime-constellation capacity.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §6, lines 304–327.

#### PR-050-020 — Constellation CRT capacity product

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\operatorname{Allowed}_Q(H)=\prod_{q\in Q}(q-\nu_q(H))$.

**Hypotheses / scope:** $Q$ finite set of distinct primes; each local condition excludes the translates $x\equiv-h_i\pmod q$.

**Arithmetic derivation / reported evidence:** The CRT bijection converts independent residue choices into unique global classes.

**Method / project relationship:** General constellation WheelMask count and Twin/Flicker extension.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §6, lines 318–339.

#### PR-050-021 — Constellation finite-window decomposition

**Classification:** Universal exact conditional theorem.

**Statement:** $C_H(K)=\lfloor K/L_Q\rfloor\prod_{q\in Q}(q-\nu_q(H))+R_H(K)$, $L_Q=\prod_{q\in Q}q$.

**Hypotheses / scope:** $K\ge0$; PrefixMask on a declared zero-phase prefix of length $K$.

**Arithmetic derivation / reported evidence:** Whole CRT periods contribute the complete allowed count and $R_H$ is the exact final-prefix count.

**Method / project relationship:** Physical constellation interval counting over exact finite support.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §6, lines 327–347.

#### PR-050-022 — Quadratic $n^2+1$ divisibility phase

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid(n^2+1)\iff n^2\equiv-1\pmod p$.

**Hypotheses / scope:** $p$ prime; integer $n$.

**Arithmetic derivation / reported evidence:** Rearrange the divisibility congruence.

**Method / project relationship:** Quadratic wave strike classes and finite modular-character research.

**Source:** [S01](https://drive.google.com/file/d/1LAHLSH5-2AlIgqOGaYavLOe4kEeEcbZi/view), §8, lines 374–386.

### Historical mathematical integration: quotient carries and physical offsets

#### PR-050-023 — Quotient and remainder pair

**Classification:** Exact mathematical definition.

**Statement:** $Q_d(n)=\lfloor n/d\rfloor$, $R_d(n)=n\bmod d$, $n=dQ_d(n)+R_d(n)$, $0\le R_d(n)<d$.

**Hypotheses / scope:** $d\ge1$; integer $n$.

**Arithmetic derivation / reported evidence:** Euclidean division yields a unique representation.

**Method / project relationship:** Complete FMS/QR state and quotient-coordinate Goldbach translation.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 21–35.

#### PR-050-024 — Universal normalized addition carry

**Classification:** Universal exact conditional theorem.

**Statement:** $Q_d(u+v)=Q_d(u)+Q_d(v)+\lfloor(R_d(u)+R_d(v))/d\rfloor$.

**Hypotheses / scope:** $u,v\ge0$, $d\ge1$.

**Arithmetic derivation / reported evidence:** Add the two Euclidean decompositions and divide the combined remainders by $d$.

**Method / project relationship:** Correct quotient arithmetic for additive Goldbach embeddings.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 21–38.

#### PR-050-025 — Universal residue addition

**Classification:** Universal exact conditional theorem.

**Statement:** $R_d(u+v)=(R_d(u)+R_d(v))\bmod d$.

**Hypotheses / scope:** Integers $u,v$ and positive modulus $d$.

**Arithmetic derivation / reported evidence:** Reduce the sum of Euclidean decompositions modulo $d$.

**Method / project relationship:** Modular Signature and additive pair phase transport.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 24–38.

#### PR-050-026 — Odd-odd modulo-two carry

**Classification:** Universal exact conditional theorem.

**Statement:** $(2\alpha+1)+(2\beta+1)=2(\alpha+\beta+1)$; hence the quotient–remainder state is $(\alpha+\beta+1,0)$ modulo $2$.

**Hypotheses / scope:** $\alpha,\beta\in\mathbb Z_{\ge1}$.

**Arithmetic derivation / reported evidence:** Both odd residuals equal $1$ and their sum produces a carry of $1$.

**Method / project relationship:** Goldbach quotient-surjectivity model.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 36–53.

#### PR-050-027 — Odd-prime quotient generator set

**Classification:** Exact mathematical definition.

**Statement:** $A=\{\alpha\in\mathbb Z_{\ge1}:2\alpha+1\text{ is prime}\}$.

**Hypotheses / scope:** Integral odd-prime quotient coordinates.

**Arithmetic derivation / reported evidence:** Reconstructs every odd prime at least $3$ uniquely.

**Method / project relationship:** Goldbach surjectivity and generator transition interface.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 41–56.

#### PR-050-028 — Goldbach and quotient-surjectivity equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** For all $M\ge3$, $2M$ is a sum of two primes iff there exist $\alpha,\beta\in A$ with $\alpha+\beta+1=M$.

**Hypotheses / scope:** Even target $E=2M\ge6$; $A$ as defined.

**Arithmetic derivation / reported evidence:** Both summands must be odd for $E\ge6$; use $p=2\alpha+1$, $q=2\beta+1$ and the carry identity.

**Method / project relationship:** Exact translation between Goldbach and a restricted additive-map surjectivity target.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 40–64.

#### PR-050-029 — Even target four

**Classification:** Universal exact arithmetic identity.

**Statement:** $4=2+2$.

**Hypotheses / scope:** Target $E=4$.

**Arithmetic derivation / reported evidence:** Direct prime-pair identity.

**Method / project relationship:** Endpoint base case for quotient-coordinate formulation.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A02, lines 46–58.

#### PR-050-030 — Ordered quotient pair involution

**Classification:** Universal exact conditional theorem.

**Statement:** For $1\le\alpha\le M-2$, the map $\alpha\mapsto M-1-\alpha$ swaps $u=2\alpha+1$ and $v=2M-2\alpha-1$.

**Hypotheses / scope:** Integer midpoint $M\ge3$.

**Arithmetic derivation / reported evidence:** Substitution exchanges the two endpoint formulas.

**Method / project relationship:** Ordered/unordered Goldbach candidate normalization.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 58–99.

#### PR-050-031 — Odd quotient and midpoint offset bijection

**Classification:** Universal exact conditional theorem.

**Statement:** $\alpha\mapsto R=M-(2\alpha+1)$ bijects $1\le\alpha\le\lfloor(M-1)/2\rfloor$ with $0\le R\le M-3$ and $M-R$ odd.

**Hypotheses / scope:** $M\ge3$ integer.

**Arithmetic derivation / reported evidence:** Inverse $\alpha=(M-R-1)/2$ is integral by the oddness condition.

**Method / project relationship:** Parity-reduced physical MUR candidate universe.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 76–110.

#### PR-050-032 — Parity-valid midpoint candidate count

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{R:0\le R\le M-3,\ M-R\text{ odd}\}=\lfloor(M-1)/2\rfloor$.

**Hypotheses / scope:** $M\ge3$ integer.

**Arithmetic derivation / reported evidence:** Count the ordered odd lower endpoints $3,5,\ldots,M$.

**Method / project relationship:** Canonical parity-rebased FiberSpace physical space.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 87–108.

#### PR-050-033 — Ordered Goldbach count folding

**Classification:** Universal exact conditional theorem.

**Statement:** $Z_{\mathrm{ord}}=2G-{\bf1}_{M\text{ prime}}$ for the source’s ordered/unordered witness conventions.

**Hypotheses / scope:** $E=2M\ge6$; $G$ counts unordered prime pairs including any diagonal pair, $Z_{\mathrm{ord}}$ counts ordered odd-prime pairs.

**Arithmetic derivation / reported evidence:** Every off-diagonal pair has two orders, while the prime midpoint pair has one.

**Method / project relationship:** Accurate conversion between Prime Signature pair scans and MUR offsets.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 106–117.

#### PR-050-034 — Number of odd positions in a half-open interval

**Classification:** Universal exact conditional theorem.

**Statement:** $\#\{x\in[s,s+L):x\text{ odd}\}=\lfloor(s+L)/2\rfloor-\lfloor s/2\rfloor$.

**Hypotheses / scope:** $s\in\mathbb Z$, $L\ge0$.

**Arithmetic derivation / reported evidence:** Difference of counts of odd integers below two thresholds.

**Method / project relationship:** Exact cardinality translation from quotient windows to physical integer windows.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 113–130.

#### PR-050-035 — Odd-quotient first forbidden class

**Classification:** Universal exact conditional theorem.

**Statement:** $\ell\mid(2\alpha+1)\iff \alpha\equiv-2^{-1}\pmod\ell$.

**Hypotheses / scope:** Odd prime $\ell$, $\alpha\in\mathbb Z$.

**Arithmetic derivation / reported evidence:** Invert $2$ modulo the odd prime.

**Method / project relationship:** Paired Goldbach quotient-coordinate CRT mask.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 122–142.

#### PR-050-036 — Odd-quotient reflected forbidden class

**Classification:** Universal exact conditional theorem.

**Statement:** $\ell\mid(2M-2\alpha-1)\iff \alpha\equiv M-2^{-1}\pmod\ell$.

**Hypotheses / scope:** Odd prime $\ell$, $M,\alpha\in\mathbb Z$.

**Arithmetic derivation / reported evidence:** Invert $2$ in the complementary endpoint congruence.

**Method / project relationship:** MUR quotient-domain reflected owner classes.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 124–143.

#### PR-050-037 — Quotient collision criterion

**Classification:** Universal exact conditional theorem.

**Statement:** The two odd-quotient forbidden residues coalesce exactly when $\ell\mid M$, equivalently $\ell\mid E$.

**Hypotheses / scope:** $\ell$ odd prime, $E=2M$.

**Arithmetic derivation / reported evidence:** The residue difference is $M$, and $2$ is invertible modulo $\ell$.

**Method / project relationship:** Local Shield/Anti-Shield target-divisor law.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A03, lines 130–147.

#### PR-050-038 — Full indexed modular signature

**Classification:** Exact mathematical definition.

**Statement:** $S(m)=((d,Q_d(m),R_d(m)))_{d=2}^{m}$.

**Hypotheses / scope:** Integer $m\ge2$ and every modulus $2\le d\le m$.

**Arithmetic derivation / reported evidence:** Retains quotient, remainder and explicit modulus labels.

**Method / project relationship:** FMS full-index geometry and prime-free signature construction.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 143–165.

#### PR-050-039 — Fixed-modulus quotient transport

**Classification:** Universal exact conditional theorem.

**Statement:** $Q_d(m+t)=Q_d(m)+\lfloor(R_d(m)+t)/d\rfloor$.

**Hypotheses / scope:** $m,t\in\mathbb Z$, $t\ge0$, $d\ge1$.

**Arithmetic derivation / reported evidence:** Divide $m=dQ+R$ after translating by $t$.

**Method / project relationship:** Wave segment quotient-position updating.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 157–177.

#### PR-050-040 — Fixed-modulus residual transport

**Classification:** Universal exact conditional theorem.

**Statement:** $R_d(m+t)=(R_d(m)+t)\bmod d$.

**Hypotheses / scope:** $m,t\in\mathbb Z$, $t\ge0$, $d\ge1$.

**Arithmetic derivation / reported evidence:** Rearrange the Euclidean remainder.

**Method / project relationship:** Wave/Flicker modular phase update.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 157–177.

#### PR-050-041 — Internal modular zero as factor pair

**Classification:** Universal exact conditional theorem.

**Statement:** $R_d(m)=0$ and $2\le d<m$ yields a nontrivial factor pair $(d,m/d)$.

**Hypotheses / scope:** $m\ge4$ integer, proper divisor $2\le d<m$.

**Arithmetic derivation / reported evidence:** Remainder zero is equivalent to divisibility.

**Method / project relationship:** Unit, Squares and Inverse factor coordinates from FMS zero support.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 166–186.

#### PR-050-042 — Prime stage square activation

**Classification:** Universal exact conditional theorem.

**Statement:** The first composite integer with least prime factor $\ell$ is $\ell^2$.

**Hypotheses / scope:** $\ell$ prime.

**Arithmetic derivation / reported evidence:** For $n=\ell k<\ell^2$ with $k\ge2$, a prime factor of $k<\ell$ precedes $\ell$; at $\ell^2$ the least prime factor is $\ell$.

**Method / project relationship:** First-owner LPF activation and square-band stage geometry.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 176–194.

#### PR-050-043 — First composite multiple of a prime

**Classification:** Universal exact conditional theorem.

**Statement:** The first composite multiple of $\ell$ is $2\ell$.

**Hypotheses / scope:** $\ell$ any prime.

**Arithmetic derivation / reported evidence:** $\ell$ itself is prime and $2\ell$ is its smallest larger positive multiple.

**Method / project relationship:** Distinguishes raw divisibility from first-owner composite elimination.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 175–193.

#### PR-050-044 — Consecutive-prime square-band prime equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $p^2\le m<q^2\implies[m\text{ prime}\iff\gcd(m,p\#)=1]$.

**Hypotheses / scope:** $p<q$ consecutive primes; $m$ integer.

**Arithmetic derivation / reported evidence:** Every composite $m$ has a prime divisor below $q$, hence at most $p$; interval primes exceed $p$.

**Method / project relationship:** Fixed-generating-set exact prime certification in Lighthouse square bands.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 186–204.

#### PR-050-045 — Prime certificate below next prime square

**Classification:** Universal exact conditional theorem.

**Statement:** $2\le m<q^2$ and $\gcd(m,p\#)=1\implies m$ is prime.

**Hypotheses / scope:** $p<q$ consecutive primes.

**Arithmetic derivation / reported evidence:** If $m$ were composite its least prime factor would be at most $\sqrt m<q$ and hence among factors of $p\#$.

**Method / project relationship:** Complete finite generator cutoff independent of prime enumeration.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 187–212.

#### PR-050-046 — Quotient-one terminal shell

**Classification:** Universal exact conditional theorem.

**Statement:** $m/2<d\le m\implies(Q_d(m),R_d(m))=(1,m-d)$.

**Hypotheses / scope:** Integers $m\ge2$, $d>m/2$, $d\le m$.

**Arithmetic derivation / reported evidence:** Euclidean division gives quotient $1$ and remainder $m-d$.

**Method / project relationship:** Outer-bar signature shape and quotient-one Goldbach shell.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A04, lines 203–212.

#### PR-050-047 — Exact source-interval square-gated owner cell

**Classification:** Exact mathematical definition.

**Statement:** $E_\ell(p,H)=\{t\in\{1,\ldots,H\}:\ell\mid(p+t),\ \ell^2\le p+t\}$.

**Hypotheses / scope:** Prime source $p$, integer $H\ge1$, prime $\ell$.

**Arithmetic derivation / reported evidence:** Defines the square-gated composite incidence set.

**Method / project relationship:** Prime-gap exact owner-cell and stage-residual study.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 160–177.

#### PR-050-048 — Square-gated source cell count

**Classification:** Universal exact conditional theorem.

**Statement:** $|E_\ell(p,H)|=\max(0,\lfloor(p+H)/\ell\rfloor-\lfloor(\max(p+1,\ell^2)-1)/\ell\rfloor)$.

**Hypotheses / scope:** Prime $p$, $H\ge1$, prime $\ell$.

**Arithmetic derivation / reported evidence:** Count multiples of $\ell$ in the clipped interval $[\max(p+1,\ell^2),p+H]$.

**Method / project relationship:** Exact prime-gap modulus-cell count with endpoint clipping.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 170–194.

#### PR-050-049 — Prime gap equivalence with square-gated union

**Classification:** Universal exact conditional theorem.

**Statement:** $|\bigcup_\ell E_\ell(p,H)|<H\iff p_{\rm next}-p\le H$.

**Hypotheses / scope:** $p$ prime, $H\ge1$; owner primes complete through $\sqrt{p+H}$.

**Arithmetic derivation / reported evidence:** Each composite among $p+1,\ldots,p+H$ has a square-gated prime owner; each uncovered integer is prime.

**Method / project relationship:** Exact finite-window noncoverage and next-prime witness bridge.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 164–194.

#### PR-050-050 — Paired square-gated obstruction cell

**Classification:** Exact mathematical definition.

**Statement:** $B_\ell(E)=\{x: [\ell\mid x\land\ell^2\le x]\lor[\ell\mid(E-x)\land\ell^2\le E-x]\}$.

**Hypotheses / scope:** $2\le x\le E-2$, integer even $E\ge4$, prime $\ell$.

**Arithmetic derivation / reported evidence:** Defines proper composite certification at either endpoint.

**Method / project relationship:** Paired MUR square-gated owner mask.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 184–207.

#### PR-050-051 — Paired bad-union identity

**Classification:** Universal exact conditional theorem.

**Statement:** $\bigcup_{\ell\le\sqrt{E-2}}B_\ell(E)$ is exactly the set of paired candidates with at least one composite endpoint.

**Hypotheses / scope:** Even $E\ge4$ and candidate domain $2\le x\le E-2$; all primes up to $\lfloor\sqrt{E-2}\rfloor$ included.

**Arithmetic derivation / reported evidence:** Every composite endpoint admits a prime divisor at most its square root; every gated hit certifies compositeness.

**Method / project relationship:** Exact physical proper owner-union semantics for Goldbach.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 190–211.

#### PR-050-052 — Raw incidence count

**Classification:** Exact mathematical definition.

**Statement:** $I=\sum_{x\in T}k(x)$ for a finite candidate set $T$ and number $k(x)$ of distinct obstruction-generator cells hitting $x$.

**Hypotheses / scope:** $T$ finite; a fixed family of obstruction cells.

**Arithmetic derivation / reported evidence:** Sums each raw generator incidence exactly.

**Method / project relationship:** Bonferroni and Full Incidence FiberSpace data.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 199–222.

#### PR-050-053 — Prior-overlap redundancy

**Classification:** Exact mathematical definition.

**Statement:** $D=\sum_{x\in T}\max(k(x)-1,0)$.

**Hypotheses / scope:** $T$ finite with incidence multiplicity $k(x)\ge0$.

**Arithmetic derivation / reported evidence:** Counts all incidences beyond one for each blocked point.

**Method / project relationship:** OMC first ownership and stage signed redundancy.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 205–230.

#### PR-050-054 — Universal signed incidence telescope

**Classification:** Universal exact arithmetic identity.

**Statement:** $I-D+Z=|T|$, where $Z=\#\{x\in T:k(x)=0\}$.

**Hypotheses / scope:** Every finite candidate set $T$ and finite incidence family.

**Arithmetic derivation / reported evidence:** For each $x$, $k(x)-\max(k(x)-1,0)+{\bf1}_{k(x)=0}=1$; sum pointwise.

**Method / project relationship:** MUR physical telescope and owner-overlap correction.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 206–231.

#### PR-050-055 — Bad-union cardinality from signed incidence

**Classification:** Universal exact conditional theorem.

**Statement:** $I-D=|\{x\in T:k(x)>0\}|$.

**Hypotheses / scope:** Same finite $T$ and incidence family.

**Arithmetic derivation / reported evidence:** Pointwise $k-\max(k-1,0)={\bf1}_{k>0}$.

**Method / project relationship:** Exact first-owner union count independent of raw overlap depth.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 214–235.

#### PR-050-056 — Square-gated and proper-hit union equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** The square-gated prime-owner cells and proper-prime-divisor cells have the same union of composite candidates.

**Hypotheses / scope:** Complete prime generator horizon through square roots of endpoints.

**Arithmetic derivation / reported evidence:** Every composite has a small prime divisor; every proper divisor prime dividing an endpoint certifies compositeness.

**Method / project relationship:** Allows transport of exact survivor/union counts between two LPF-stage conventions.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 188–236.

#### PR-050-057 — Divisor self-entry correction

**Classification:** Universal exact conditional theorem.

**Statement:** At prime endpoint $x=\ell$, the zero residue $x\bmod\ell=0$ is a terminal self-zero; proper composite incidence requires $\ell<x$.

**Hypotheses / scope:** $\ell$ prime; endpoint $x=\ell$.

**Arithmetic derivation / reported evidence:** Primality and strict divisor semantics distinguish the self-entry.

**Method / project relationship:** Correct physical Goldbach/OMC endpoint correction.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A05, lines 190–240.

### Window placement, paired gaps and cube-root roughness

#### PR-050-058 — Sliding-window exact candidate coverage weight

**Classification:** Universal exact conditional theorem.

**Statement:** $c_{M,L}(R)=\min\{L,M-L,M-R-1,R+1\}$.

**Hypotheses / scope:** $M\ge3$, $1\le L\le M-1$, physical offsets $0\le R\le M-2$; windows range over admissible starts as defined in source.

**Arithmetic derivation / reported evidence:** Intersect the admissible start interval containing $R$ with the finite candidate range.

**Method / project relationship:** Weighted sliding-window averaging in FiberSpace.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A06, lines 213–239.

#### PR-050-059 — Sliding-window total incidence weight

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{R=0}^{M-2}c_{M,L}(R)=L(M-L)$.

**Hypotheses / scope:** $M\ge3$, $1\le L\le M-1$ and $c$ as defined.

**Arithmetic derivation / reported evidence:** Double-count candidate/window incidences: $M-L$ starts, each with $L$ candidates.

**Method / project relationship:** Exact global-to-local averaging of signed obstruction counts.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A06, lines 215–237.

#### PR-050-060 — Ordinary coprime cyclic gap

**Classification:** Exact mathematical definition.

**Statement:** $j(W)$ denotes the largest cyclic gap between successive residues coprime to $W$.

**Hypotheses / scope:** $W$ finite primorial support with $\varphi(W)>0$.

**Arithmetic derivation / reported evidence:** Finite maximum around one full CRT period.

**Method / project relationship:** Jacobsthal comparison for ordinary prime gaps.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 240–262.

#### PR-050-061 — Target-dependent paired CRT residue set

**Classification:** Exact mathematical definition.

**Statement:** $\mathcal A_E(W)=\{r\bmod W:\gcd(r,W)=\gcd(E-r,W)=1\}$.

**Hypotheses / scope:** Even target $E$ and square-free support $W$ containing $2$.

**Arithmetic derivation / reported evidence:** Defines the paired source/complement lower-support mask.

**Method / project relationship:** MUR paired Jacobsthal distance and anti-shield structural capacity.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 253–283.

#### PR-050-062 — Universal paired CRT count

**Classification:** Universal exact conditional theorem.

**Statement:** $|\mathcal A_E(W)|=\prod_{\ell\mid W}(\ell-\nu_\ell(E))$, with $\nu_\ell(E)=1$ for $\ell\mid E$ and $2$ otherwise.

**Hypotheses / scope:** $W$ even square-free, $E$ even, all $\ell\mid W$ prime.

**Arithmetic derivation / reported evidence:** CRT multiplies local source/complement allowed residue counts; the parity factor equals one.

**Method / project relationship:** Exact full-period Goldbach raw-pair population.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 253–283.

#### PR-050-063 — Target-specific paired cyclic gap

**Classification:** Exact mathematical definition.

**Statement:** $J(E,W)$ is the largest cyclic gap between successive allowed classes in $\mathcal A_E(W)$.

**Hypotheses / scope:** $E$ even and finite prime-support modulus $W$.

**Arithmetic derivation / reported evidence:** The allowed classes are finite and nonempty.

**Method / project relationship:** Paired-gap analogue of the Jacobsthal invariant.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 266–285.

#### PR-050-064 — Paired-gap comparison with all even phases

**Classification:** Universal exact conditional theorem.

**Statement:** $j_2(W)=\max_{e\bmod W,\ e\text{ even}}J(e,W)$ for the source’s literature paired-progression convention.

**Hypotheses / scope:** $W$ an even primorial and paired difference even.

**Arithmetic derivation / reported evidence:** The substitution $(x,E-x)\mapsto(x,x-E)$ preserves prime-divisibility by sign and identifies corresponding residues.

**Method / project relationship:** Formal comparison of paired Jacobsthal and reflected MUR masks.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 280–302.

#### PR-050-065 — Paired full-period and translated remainder

**Classification:** Universal exact conditional theorem.

**Statement:** $C_E(L;a)=t|\mathcal A_E(W)|+b$ for $L=tW+r$, $0\le r<W$, where $b$ counts allowed classes in the anchored trailing $r$ positions.

**Hypotheses / scope:** $L\ge0$, $W$ even primorial, $E$ even, integer anchor $a$.

**Arithmetic derivation / reported evidence:** Count full CRT blocks and the exact translated remainder.

**Method / project relationship:** Physical PrefixMask placement on the real Goldbach candidate interval.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A07, lines 272–289.

#### PR-050-066 — Cube-root terminal-quarter domain

**Classification:** Exact mathematical definition.

**Statement:** $T_E=\{x:\lceil E/4\rceil\le x<E/2,\ \operatorname{LPF}(x)>z,\ \operatorname{LPF}(E-x)>z\}$, $z=\lfloor\sqrt[3]{\lfloor3E/4\rfloor}\rfloor$.

**Hypotheses / scope:** Even integer $E\ge14$; both endpoints exceed $1$.

**Arithmetic derivation / reported evidence:** Declares the restricted cube-rough source and complementary endpoint domain.

**Method / project relationship:** S2 roughness/semiprime owner research branch.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 288–328.

#### PR-050-067 — Cube-root prime-or-semiprime classification

**Classification:** Universal exact conditional theorem.

**Statement:** Every endpoint in $T_E$ has $\Omega(n)\in\{1,2\}$ and is prime or semiprime.

**Hypotheses / scope:** $E\ge14$ even, $z=\lfloor\sqrt[3]U\rfloor$, $U=\lfloor3E/4\rfloor$, endpoint $n\le U$ and $\operatorname{LPF}(n)>z$.

**Arithmetic derivation / reported evidence:** Three prime factors each at least $z+1$ give $n\ge(z+1)^3>U$.

**Method / project relationship:** Finite PP/PS/SP/SS cube-shell classification.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 288–330.

#### PR-050-068 — Ordered cube shell population

**Classification:** Exact mathematical definition.

**Statement:** $R_0=PP+PS+SP+SS$ for the partition of the restricted paired domain into prime/semiprime endpoint types.

**Hypotheses / scope:** Every endpoint has $\Omega\in\{1,2\}$ in $T_E$.

**Arithmetic derivation / reported evidence:** The four ordered state classes partition the paired population.

**Method / project relationship:** Cube-shell candidate mass and source-versus-complement orientation.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 307–333.

#### PR-050-069 — Composite-endpoint coordinate incidence

**Classification:** Exact mathematical definition.

**Statement:** $I_{\rm coord}=PS+SP+2SS$.

**Hypotheses / scope:** Same ordered PP/PS/SP/SS classification.

**Arithmetic derivation / reported evidence:** Each prime/semiprime pair contributes one composite coordinate for each semiprime endpoint.

**Method / project relationship:** Distinguishes coordinate obstruction incidence from owner-prime multiplicity.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 316–338.

#### PR-050-070 — Cube-shell signed incidence identity

**Classification:** Universal exact arithmetic identity.

**Statement:** $R_0-I_{\rm coord}=PP-SS$.

**Hypotheses / scope:** Every finite paired cube-shell partition with the given incidences.

**Arithmetic derivation / reported evidence:** Expand $R_0=PP+PS+SP+SS$ and subtract $PS+SP+2SS$.

**Method / project relationship:** Exact signed PP/SS margin used in S2 Liouville exploration.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 316–339.

#### PR-050-071 — Cube-shell positive sufficient margin

**Classification:** Universal exact conditional theorem.

**Statement:** $PP>SS\implies PP>0$.

**Hypotheses / scope:** Nonnegative finite shell counts $PP,SS$.

**Arithmetic derivation / reported evidence:** Strict dominance over a nonnegative count forces $PP\ge1$.

**Method / project relationship:** Conditional Goldbach witness criterion on the rough cube domain.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 316–342.

#### PR-050-072 — Liouville parity of prime/semiprime

**Classification:** Universal exact conditional theorem.

**Statement:** $\lambda(p)=-1$ for primes $p$ and $\lambda(qs)=+1$ for semiprimes counted with multiplicity.

**Hypotheses / scope:** $\lambda(n)=(-1)^{\Omega(n)}$.

**Arithmetic derivation / reported evidence:** Prime has one prime factor; semiprime has two.

**Method / project relationship:** Alternative signed cube-shell encoding.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 323–346.

#### PR-050-073 — Exact Liouville shell identity

**Classification:** Universal exact conditional theorem.

**Statement:** $PP-SS=-\frac12\sum_{x\in T_E}(\lambda(x)+\lambda(E-x))$.

**Hypotheses / scope:** $T_E$ cube-safe with prime/semiprime endpoints and the four classes above.

**Arithmetic derivation / reported evidence:** For PP the summed two Liouville values equal $-2$, for SS $+2$, for PS/SP zero.

**Method / project relationship:** Signed roughness/capacity bridge in S2 research.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 323–352.

#### PR-050-074 — Reflected Liouville domain identity

**Classification:** Universal exact conditional theorem.

**Statement:** $\sum_{n\in D_E}\lambda(n)=\sum_{x\in T_E}(\lambda(x)+\lambda(E-x))$, $D_E=T_E\cup(E-T_E)$.

**Hypotheses / scope:** $T_E$ strictly below $E/2$, hence $T_E$ and $E-T_E$ disjoint.

**Arithmetic derivation / reported evidence:** Reindex the reflected copy $E-T_E$ by the bijection $x\mapsto E-x$.

**Method / project relationship:** Exact reflection correction in signed Liouville transfer.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A08, lines 338–364.

#### PR-050-075 — Monotonicity of fixed-target permitted source inventory

**Classification:** Universal exact conditional theorem.

**Statement:** $P\subseteq P\prime\implies\operatorname{Witnesses}_E(P)\subseteq\operatorname{Witnesses}_E(P\prime)$.

**Hypotheses / scope:** $E$ fixed and sources restricted to a selected prime inventory.

**Arithmetic derivation / reported evidence:** The target complement condition is unchanged while source membership expands.

**Method / project relationship:** Distinguishes first-summand inventory extension from changing target or sieve stage.

**Source:** [S02](https://drive.google.com/file/d/1GhD-zwy-wFo_U_E9NrOCyoPpqo8xnKnF/view), A09, lines 325–350.

### Prime-denominator Partition geometry and source-reported Lean milestones

#### PR-050-076 — Rational Partition anchors

**Classification:** Exact mathematical definition.

**Statement:** $M_1=M-2kM/q$, $M_2=M+2kM/q$ for target $E=2M$ and rational fracture $\rho=k/q$.

**Hypotheses / scope:** $M\in\mathbb Z_{>0}$, $q\in\mathbb Z_{>0}$, $k\in\mathbb Z$; rational arithmetic.

**Arithmetic derivation / reported evidence:** Declares paired rational anchor coordinates around midpoint.

**Method / project relationship:** 19UP Partition family and 5iBER MUR bridge.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §2.1, lines 35–53.

#### PR-050-077 — Partition anchor sum identity

**Classification:** Universal exact arithmetic identity.

**Statement:** $M_1+M_2=2M$.

**Hypotheses / scope:** Same rational Partition anchor definitions.

**Arithmetic derivation / reported evidence:** The $\pm2kM/q$ terms cancel.

**Method / project relationship:** Exact constant-sum mirror geometry for arbitrary rational fracture.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §2.1, lines 35–53.

#### PR-050-078 — Prime-denominator half-family

**Classification:** Exact mathematical definition.

**Statement:** $1\le k\le(q-1)/2$ indexes the legal half-family for odd prime denominator $q$.

**Hypotheses / scope:** $q$ odd prime and $k$ integer.

**Arithmetic derivation / reported evidence:** Defines the finite mirror-reduced rational fracture family.

**Method / project relationship:** Partition anti-duplication and prime-denominator phases.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §2.2, lines 53–83.

#### PR-050-079 — Outermost prime-denominator residue

**Classification:** Universal exact conditional theorem.

**Statement:** $k=(q-1)/2\implies 2kM\equiv-M\pmod q$.

**Hypotheses / scope:** $q$ odd prime; $M$ integer.

**Arithmetic derivation / reported evidence:** $2k=q-1\equiv-1\pmod q$.

**Method / project relationship:** Partition outer anchor meets a physical forbidden ray.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §2.2, lines 55–82.

#### PR-050-080 — Prime-denominator collision criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $q\mid2kM\iff q\mid2M$ for $1\le k\le(q-1)/2$.

**Hypotheses / scope:** $q$ odd prime, $M$ integer, $k$ in half-family.

**Arithmetic derivation / reported evidence:** $k$ is nonzero modulo $q$ and invertible, so cancel $k$ from the congruence.

**Method / project relationship:** Exact bridge from rational Partition collision to MUR local ray coincidence.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §2.3, lines 83–123.

#### PR-050-081 — Source-to-Partition anchor distance identity

**Classification:** Universal exact conditional theorem.

**Statement:** $|s-M_1|=|R-2kM/q|$ for $s=M-R$ and $M_1=M-2kM/q$.

**Hypotheses / scope:** $M,R\in\mathbb Z$ and $k/q$ rational.

**Arithmetic derivation / reported evidence:** $s-M_1=2kM/q-R$ and absolute value is symmetric.

**Method / project relationship:** PartitionMidpointBridge planned exact arithmetic interface.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §4, lines 157–197.

#### PR-050-082 — Source-reported compiled prime-denominator anchor module

**Classification:** Source-reported formal validation.

**Statement:** `PrimeDenominatorAnchor.lean` compiled in the recorded 8,950-job Lean checkpoint.

**Hypotheses / scope:** Dated checkpoint 2026-09-21 and pinned local Lean environment.

**Arithmetic derivation / reported evidence:** Source records the build report and accepted standard theorem dependencies.

**Method / project relationship:** Historical kernel milestone for Partition rational-anchor geometry.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §1, lines 9–35.

#### PR-050-083 — Source-reported compiled paired-phase module

**Classification:** Source-reported formal validation.

**Statement:** `PrimeDenominatorPairedPhase.lean` compiled in the recorded 8,951-job Lean checkpoint.

**Hypotheses / scope:** Dated checkpoint 2026-09-21.

**Arithmetic derivation / reported evidence:** Source reports module compilation and standard axiom-audit sets.

**Method / project relationship:** Kernel bridge for prime-denominator modular paired phases.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §1, lines 9–35.

#### PR-050-084 — Source-reported compiled Partition collision module

**Classification:** Source-reported formal validation.

**Statement:** `PartitionAnchorCollision.lean` compiled in the recorded 8,965-job checkpoint, establishing the source-reported anchor-cell defect/local-ray relation.

**Hypotheses / scope:** Dated checkpoint 2026-09-21.

**Arithmetic derivation / reported evidence:** Reference gives the reported compiled module and the exact formula $\operatorname{partitionAnchorCellDefectZ}=\operatorname{localRayCount}-1$.

**Method / project relationship:** 5iBER/19UP Partition to FiberSpace phase/obstruction transport.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §1–2.3, lines 9–123.

#### PR-050-085 — Physical proper-first-owner set difference

**Classification:** Exact mathematical definition.

**Statement:** $F_p=B_p\setminus U_{<p}$ where $U_{<p}=\bigcup_{q<p}B_q$.

**Hypotheses / scope:** Finite physical parity-valid universe; prime owner stages with proper blocked sets $B_q$.

**Arithmetic derivation / reported evidence:** First-new hit at $p$ is raw proper blocking excluding previously blocked candidates.

**Method / project relationship:** PairedFirstOwnerBridge exact owner partition definition.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §5, lines 198–253.

#### PR-050-086 — Cumulative owner union increment

**Classification:** Universal exact conditional theorem.

**Statement:** $|U_{\le p}|=|U_{<p}|+|F_p|$.

**Hypotheses / scope:** Finite candidate universe; $U_{\le p}=U_{<p}\cup B_p$ and $F_p=B_p\setminus U_{<p}$.

**Arithmetic derivation / reported evidence:** Disjoint union $U_{\le p}=U_{<p}\sqcup F_p$.

**Method / project relationship:** First-owner stage telescope, recommended bridge in the 2026-09-21 checkpoint.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §5, lines 198–253.

#### PR-050-087 — Bonferroni owner-stage budget

**Classification:** Universal exact conditional theorem.

**Statement:** $N_p+T_{4,<p}\le T_{5,\le p}$ whenever $T_{4,<p}\le|U_{<p}|$, $|U_{\le p}|\le T_{5,\le p}$ and $N_p=|F_p|$.

**Hypotheses / scope:** Finite proper owner sets and stated Bonferroni comparisons.

**Arithmetic derivation / reported evidence:** Add the first-owner increment to the lower union estimate and compare with the upper estimate.

**Method / project relationship:** Conditional stagewise capacity envelope recommended for FiberSpace.

**Source:** [S04](https://drive.google.com/file/d/1y5f_QXvNEpPQyv58o2p_R7cqot1ul6LT/view), §6, lines 253–290.

### Historical Step 6/7 finite diagnostics and window geometry

#### PR-050-088 — Step 6 historical target cohort

**Classification:** Source-reported finite validation.

**Statement:** The reported Step 6 input comprises $630$ targets with five $151$-candidate windows per target; score-through-997 selected a successful window for $412$ targets, missed a successful alternative for $136$, and found all five windows empty for $82$.

**Hypotheses / scope:** Frozen Step 6 target/cohort selection reported in `STEP7_PLAN_v1.md` dated 2026-09-15.

**Arithmetic derivation / reported evidence:** Source reports classification $412+136+82=630$.

**Method / project relationship:** Baseline finite window-selection and moving-window HPC validation.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.1, lines 5–10.

#### PR-050-089 — Step 7 finite panel count

**Classification:** Universal exact conditional theorem.

**Statement:** $82\cdot5=410$ translated panels in the source’s moving-window plan.

**Hypotheses / scope:** $82$ selected targets and five fixed anchor fractions.

**Arithmetic derivation / reported evidence:** Multiply independently selected target and anchor counts.

**Method / project relationship:** Exact finite design dimension for Step 7 movable-window study.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.4, lines 37–50.

#### PR-050-090 — Movable-window anchor selection

**Classification:** Exact mathematical definition.

**Statement:** $c=\lfloor Ef\rfloor$, $a=\min(\max(2,c-\lfloor(L-1)/2\rfloor), M-L+1)$, $\operatorname{window}=[a,a+L)$.

**Hypotheses / scope:** Even $E=2M$, chosen fraction $f$, window length $L$ with $2\le M-L+1$.

**Arithmetic derivation / reported evidence:** Specifies the clipped center-located physical lower-candidate panel.

**Method / project relationship:** Step 7 exact reproducible anchor/window coordinate map.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.4, lines 37–58.

#### PR-050-091 — Number of sliding 151-candidate subwindows

**Classification:** Universal exact arithmetic identity.

**Statement:** $2567-151+1=2417$.

**Hypotheses / scope:** Full panel of $2567$ consecutive candidate positions.

**Arithmetic derivation / reported evidence:** Standard count of fixed-length subinterval starts.

**Method / project relationship:** Step 7 candidate selection and exact placement coverage.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.4, lines 50–66.

#### PR-050-092 — Panel-contained witness and sliding-window cover

**Classification:** Universal exact conditional theorem.

**Statement:** Every prime pair supported at a position in a $2567$-candidate panel lies in at least one of the panel’s $151$-candidate contiguous subwindows.

**Hypotheses / scope:** Integer panel length $2567$ and subwindow length $151$.

**Arithmetic derivation / reported evidence:** Any panel index can be included in an admissible fixed-length subinterval.

**Method / project relationship:** Exact relationship between movable-window discovery and panel-level witness existence.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.4, lines 59–80.

#### PR-050-093 — Candidate-count / prefix-residual identity

**Classification:** Universal exact conditional theorem.

**Statement:** $K+P_z=I_z+K_z$, with $P_z$ the retained incidence redundancy and $I_z$ raw prefix incidence in the source’s convention.

**Hypotheses / scope:** Finite physical candidate universe with declared prefix through cutoff $z$; $K_z$ prefix survivors.

**Arithmetic derivation / reported evidence:** Each blocked candidate contributes one after subtracting prior-hit redundancy, and survivors complete the original population.

**Method / project relationship:** Exact PrefixSet accounting interface preserved in the Step 7 plan.

**Source:** [S05](https://drive.google.com/file/d/1YXfWHAjjoZctXTXF9Sg4Pv7zruxKFPdk/view), S07.6, lines 82–98.

### S1 historical arithmetic: quotient-one shell and obstruction multiplicity

#### PR-050-094 — Quotient-one outer Goldbach shell

**Classification:** Universal exact conditional theorem.

**Statement:** $E/2<Q<E\implies (\lfloor E/Q\rfloor,E\bmod Q)=(1,E-Q)$.

**Hypotheses / scope:** Positive even $E$ and integer $Q$ strictly between midpoint and target.

**Arithmetic derivation / reported evidence:** $Q<E<2Q$ uniquely gives quotient $1$ and residual $E-Q$.

**Method / project relationship:** Exact reverse-complement encoding for strict Goldbach pairs.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §4.1, lines 109–163.

#### PR-050-095 — Strict prime Goldbach pair quotient equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** Strict $E=P_1+P_2$ with primes $P_1<P_2$ corresponds to prime $Q=P_2\in(E/2,E)$ and prime $E\bmod Q=P_1$.

**Hypotheses / scope:** Even $E\ge6$, two distinct prime summands.

**Arithmetic derivation / reported evidence:** Apply the quotient-one shell and the sum identity.

**Method / project relationship:** S1 quotient-shell arithmetic interface with MUR source/complement orientation.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §4.1, lines 109–164.

#### PR-050-096 — Diagonal midpoint quotient-two state

**Classification:** Universal exact conditional theorem.

**Statement:** $E=2P$ with prime $P$ yields $QR_P(E)=(2,0)$.

**Hypotheses / scope:** Even $E$, prime midpoint $P=E/2$.

**Arithmetic derivation / reported evidence:** Euclidean division of $2P$ by $P$.

**Method / project relationship:** Exact diagonal Goldbach correction in quotient-shell classification.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §4.2, lines 163–183.

#### PR-050-097 — Shared-prime divisor target implication

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid x\land p\mid(E-x)\implies p\mid E$.

**Hypotheses / scope:** Integers $p,E,x$, $p>0$.

**Arithmetic derivation / reported evidence:** Sum the two divisible endpoints.

**Method / project relationship:** LPF double-owner collision / target Shield resonance.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §5, lines 222–266.

#### PR-050-098 — Midpoint residue collision

**Classification:** Universal exact conditional theorem.

**Statement:** $R\equiv M\pmod p$ and $R\equiv-M\pmod p$ describe the same residue precisely when $p\mid M$.

**Hypotheses / scope:** $p$ odd prime and $E=2M$.

**Arithmetic derivation / reported evidence:** The two residues differ by $2M$; invert $2$ modulo $p$.

**Method / project relationship:** Paired MUR local ray collision and CRT allowance $p-1$.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §5, lines 240–305.

#### PR-050-099 — Obstruction pulse via neighboring floors

**Classification:** Universal exact conditional theorem.

**Statement:** $\lfloor (p+d)/q\rfloor-\lfloor(p+d-1)/q\rfloor={\bf1}_{q\mid(p+d)}$.

**Hypotheses / scope:** Integer $p,d$ and positive modulus $q$.

**Arithmetic derivation / reported evidence:** Floor quotient increases exactly when an integer crosses a multiple of $q$.

**Method / project relationship:** Exact finite modular wave strike pulse.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §7.1, lines 392–412.

#### PR-050-100 — Finite prime residual signature

**Classification:** Exact mathematical definition.

**Statement:** $S_{\mathcal P}(n)=(n\bmod p_1,\ldots,n\bmod p_k)$.

**Hypotheses / scope:** Finite declared prime set $\mathcal P=\{p_1,\ldots,p_k\}$.

**Arithmetic derivation / reported evidence:** Each coordinate is a canonical modular residual.

**Method / project relationship:** Prime Modular Signature and PrefixFilter state.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §7.2, lines 412–429.

#### PR-050-101 — Complete square-root signature primality certificate

**Classification:** Universal exact conditional theorem.

**Statement:** $n\ge2$ is prime exactly when $n\bmod p\ne0$ for each prime $p\le\sqrt n$.

**Hypotheses / scope:** Positive integer $n\ge2$ and complete prime modulus horizon through $\lfloor\sqrt n\rfloor$.

**Arithmetic derivation / reported evidence:** Every composite has a prime factor below its square root; prime $n$ is larger than each tested divisor.

**Method / project relationship:** Full one-endpoint prime certificate and modular owner horizon.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §7.3, lines 429–443.

#### PR-050-102 — Higher quotient-shell finite witness

**Classification:** Source-reported finite validation.

**Statement:** $120=2\cdot59+2$, with $59$ and $2$ prime.

**Hypotheses / scope:** Single exact integer case $E=120$, modulus $59$.

**Arithmetic derivation / reported evidence:** Direct Euclidean decomposition and primality of $59$ and $2$.

**Method / project relationship:** Historical higher-quotient-shell regression datum.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §8, lines 444–474.

#### PR-050-103 — Bonferroni odd truncation upper bound

**Classification:** Universal exact conditional theorem.

**Statement:** $|\bigcup_i A_i|\le S_1-S_2+\cdots+S_{2k+1}$ for nonnegative intersection sums $S_j$ of a finite set family.

**Hypotheses / scope:** Any finite family of finite sets; any valid odd truncation order $2k+1$.

**Arithmetic derivation / reported evidence:** Finite Bonferroni inequalities from alternating inclusion–exclusion.

**Method / project relationship:** Proper obstruction upper envelopes and parity-of-depth correctness.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §11, lines 572–642.

#### PR-050-104 — Bonferroni even truncation lower bound

**Classification:** Universal exact conditional theorem.

**Statement:** $S_1-S_2+\cdots-S_{2k}\le|\bigcup_i A_i|$.

**Hypotheses / scope:** Finite family of sets and even truncation order $2k$.

**Arithmetic derivation / reported evidence:** Bonferroni alternating estimate.

**Method / project relationship:** Conservative lower bounds on owner unions in finite overlap accounting.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §11, lines 572–642.

#### PR-050-105 — Three-prime finite Bonferroni regression

**Classification:** Source-reported finite validation.

**Statement:** On $[1,30]$ the divisibility sets for $2,3,5$ satisfy $S_1=31$, $S_2=10$, $S_3=1$ and $|\bigcup A_i|=22$.

**Hypotheses / scope:** Finite interval of integers $1\le n\le30$ and three specified prime sets.

**Arithmetic derivation / reported evidence:** Direct counts of multiples and their intersections: $31-10+1=22$.

**Method / project relationship:** Permanent finite alternating-sign inclusion–exclusion regression.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §11, lines 585–632.

#### PR-050-106 — Least-owner pointwise multiplicity cancellation

**Classification:** Universal exact conditional theorem.

**Statement:** $k-\max(k-1,0)={\bf1}_{k>0}$ for each incidence multiplicity $k\ge0$.

**Hypotheses / scope:** Nonnegative integer $k$.

**Arithmetic derivation / reported evidence:** If $k=0$ both sides vanish; if $k\ge1$, $k-(k-1)=1$.

**Method / project relationship:** Exact first-owner reduction from total incidence to bad-union cardinality.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §12, lines 643–693.

#### PR-050-107 — Paired CRT forbidden residue set

**Classification:** Exact mathematical definition.

**Statement:** $F_q(E)=\{0,E\bmod q\}$ is the source-coordinate paired raw forbidden set.

**Hypotheses / scope:** $q$ prime; integer target $E$.

**Arithmetic derivation / reported evidence:** The two endpoints are divisible when source $x\equiv0$ or $x\equiv E$ modulo $q$.

**Method / project relationship:** Correct two-endpoint Goldbach CRT phase accounting.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §13.1, lines 721–741.

#### PR-050-108 — Maximum number of paired CRT branches

**Classification:** Universal exact conditional theorem.

**Statement:** For $r$ distinct odd primes, choosing one of at most two forbidden residues per prime generates at most $2^r$ CRT intersection branches.

**Hypotheses / scope:** Finite family of $r$ distinct odd primes; paired source/complement raw forbidden classes.

**Arithmetic derivation / reported evidence:** At each prime there are at most two choices; CRT tuples multiply.

**Method / project relationship:** Correct higher-order paired incidence and phase-collision geometry.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §13.2, lines 741–761.

#### PR-050-109 — Translated interval contains at most one hit per long modulus

**Classification:** Universal exact conditional theorem.

**Statement:** An interval of $H$ consecutive integers with $d>H$ contains at most one integer from a specified residue class modulo $d$.

**Hypotheses / scope:** Integers $d>H\ge1$ and arbitrary translated interval.

**Arithmetic derivation / reported evidence:** Distinct congruent integers differ by a multiple of $d$, exceeding the interval diameter.

**Method / project relationship:** Exact residue-interval placement at high CRT modulus.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §13.3, lines 761–781.

#### PR-050-110 — Square-neighbor difference of squares

**Classification:** Universal exact arithmetic identity.

**Statement:** $N^2-1=(N-1)(N+1)$.

**Hypotheses / scope:** Every integer $N$.

**Arithmetic derivation / reported evidence:** Expand $(N-1)(N+1)$.

**Method / project relationship:** Square diagonal and factor-neighbor geometry.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §16, lines 847–889.

#### PR-050-111 — Square-plus-one neighboring factor identity

**Classification:** Universal exact arithmetic identity.

**Statement:** $N^2+1=(N-1)(N+1)+2$.

**Hypotheses / scope:** Every integer $N$.

**Arithmetic derivation / reported evidence:** Substitute the difference-of-squares product.

**Method / project relationship:** Quadratic modular-wave neighbors and exact residual.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §16, lines 847–889.

#### PR-050-112 — Square-plus-one divisibility criterion

**Classification:** Universal exact conditional theorem.

**Statement:** For $N\ge2$, $(N-1)\mid(N^2+1)\iff(N-1)\mid2$.

**Hypotheses / scope:** Integer $N\ge2$.

**Arithmetic derivation / reported evidence:** Use $N^2+1=(N-1)(N+1)+2$.

**Method / project relationship:** Exact integer-factor side condition for square-neighbor patterns.

**Source:** [S07](https://drive.google.com/file/d/1FZaEyzhOa5UPMx-q6mgu7bPZTcCs7OzF/view), §16, lines 847–889.

### Typed 5UP/5iBER signatures and exact outer modular-shell coordinates

#### PR-050-113 — Typed arithmetic procession

**Classification:** Exact mathematical definition.

**Statement:** $P_i:I_i\to S_i$ is an indexed arithmetic-state map into a declared state type $S_i$.

**Hypotheses / scope:** Typed domain $I_i$ and state $S_i$ declared for each procession.

**Arithmetic derivation / reported evidence:** The output state is attached to an explicit arithmetic index.

**Method / project relationship:** 5UP framework with heterogeneous processions and Lean-friendly indexes.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §2, lines 33–62.

#### PR-050-114 — Heterogeneous 5UP Numeric Signature

**Classification:** Exact mathematical definition.

**Statement:** $\Sigma_I(n)=(P_i(n))_{i\in I}\in\prod_{i\in I}S_i$ when all constituent states are defined at $n$.

**Hypotheses / scope:** Finite declared index family $I$ and well-typed procession states.

**Arithmetic derivation / reported evidence:** The signature is the typed product of the selected procession values.

**Method / project relationship:** 5iBER common-base relational construction.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §2, lines 33–63.

#### PR-050-115 — OMC reflected complement

**Classification:** Exact mathematical definition.

**Statement:** $c_E(p)=E-p$ for a declared even target $E$ and source prime $p$.

**Hypotheses / scope:** $E$ even and integer source prime $2\le p<E$.

**Arithmetic derivation / reported evidence:** Defines the reflected source/complement endpoint.

**Method / project relationship:** Omega-Modular-Complement source-prime orientation.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §3, lines 63–99.

#### PR-050-116 — OMC proper prime-owner set

**Classification:** Exact mathematical definition.

**Statement:** $O_E(p)=\{r\text{ prime}:r\le\sqrt{E-p},\ r\mid(E-p)\}$.

**Hypotheses / scope:** $E-p\ge2$, even $E$, source prime $p$.

**Arithmetic derivation / reported evidence:** Complete square-root divisor support certifies composite complements.

**Method / project relationship:** OMC full-incidence owner signature and first-owner projection.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §3, lines 63–99.

#### PR-050-117 — OMC prime complement criterion

**Classification:** Universal exact conditional theorem.

**Statement:** $c_E(p)$ is prime iff $O_E(p)=\varnothing$.

**Hypotheses / scope:** $c_E(p)=E-p\ge2$ and the complete square-root owner set above.

**Arithmetic derivation / reported evidence:** Every composite has a prime divisor no greater than its square root.

**Method / project relationship:** Exact source/complement Goldbach survivor characterization.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §3, lines 70–99.

#### PR-050-118 — Indexed relation-base distinction

**Classification:** Exact mathematical definition.

**Statement:** 5iBER states may use distinct bases such as $(E)$, $(E,p)$, $(E,R)$, or $(E,\rho)$ with explicit linking relations.

**Hypotheses / scope:** Target, source, offset and fracture index types are declared.

**Arithmetic derivation / reported evidence:** Typed relations connect arithmetic states carrying different index data.

**Method / project relationship:** Preserves FiberSpace physical-vs-OMC source domain interfaces.

**Source:** [S09](https://drive.google.com/file/d/19jRlhn73nSa0DvCmTzPCtXFUi1ML662U/view), §4, lines 99–133.

#### PR-050-119 — Modulo quotient-one shell definition

**Classification:** Exact mathematical definition.

**Statement:** $F(n,d)=(\lfloor n/d\rfloor,n\bmod d)$ for $2\le d\le n$.

**Hypotheses / scope:** Integer $n\ge2$.

**Arithmetic derivation / reported evidence:** Defines the quotient/residual slot of the complete modular signature.

**Method / project relationship:** 5UP full modular-wave outer-bar plots.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), first exposition, lines 1–40.

#### PR-050-120 — Universal quotient-one outer bar

**Classification:** Universal exact conditional theorem.

**Statement:** $n/2<d\le n\implies F(n,d)=(1,n-d)$.

**Hypotheses / scope:** Integers $n\ge2$, $d$ in the quotient-one range.

**Arithmetic derivation / reported evidence:** $d\le n<2d$ gives quotient $1$ and remainder $n-d$.

**Method / project relationship:** Exact outer diagonal and Full Modular Signature anchor geometry.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), outer shell, lines 11–47.

#### PR-050-121 — Even integer quotient-two boundary

**Classification:** Universal exact conditional theorem.

**Statement:** $F(2m,m)=(2,0)$.

**Hypotheses / scope:** Integer $m\ge2$.

**Arithmetic derivation / reported evidence:** Euclidean division $2m=2m+0$ with modulus $m$.

**Method / project relationship:** Square/diagonal boundary of the outer modular bar.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), outer shell, lines 24–47.

#### PR-050-122 — Fixed-modulus vertical ramp

**Classification:** Universal exact conditional theorem.

**Statement:** $F(p+t,p)=(1,t)$ for $0\le t<p$ and $F(2p,p)=(2,0)$.

**Hypotheses / scope:** Fixed integer modulus $p\ge2$ and integer $0\le t\le p$.

**Arithmetic derivation / reported evidence:** Euclidean division of $p+t$ by $p$ before and at the next multiple.

**Method / project relationship:** Full Modular Wave diagonal-to-anchor exact sequence.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), vertical diagonal, lines 41–68.

#### PR-050-123 — Universal quotient-band modulus interval

**Classification:** Universal exact conditional theorem.

**Statement:** $\lfloor n/d\rfloor=j\iff\lfloor n/(j+1)\rfloor+1\le d\le\lfloor n/j\rfloor$.

**Hypotheses / scope:** $n\ge1$, $j\ge1$, integer modulus $d\ge1$.

**Arithmetic derivation / reported evidence:** Rearrange $j\le n/d<j+1$ using integer inequalities.

**Method / project relationship:** FMS quotient-band compression for Shears and Rays.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), inner shells, lines 63–89.

#### PR-050-124 — Quotient-shell residual slope

**Classification:** Universal exact conditional theorem.

**Statement:** $F(n,d)=(j,n-jd)$ on a fixed quotient band; raising $d$ to $d+1$ within the band changes remainder by $-j$.

**Hypotheses / scope:** $d$ and $d+1$ belong to the same quotient-$j$ band.

**Arithmetic derivation / reported evidence:** Subtract residuals $n-j(d+1)$ and $n-jd$.

**Method / project relationship:** Exact modular shear step in terminal signature bands.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), inner shells, lines 63–96.

#### PR-050-125 — Outer-shell prime-source population

**Classification:** Exact mathematical definition.

**Statement:** $X_E=\{b:b\text{ prime},\ E/2<b<E\}$, with complement $a=E-b$.

**Hypotheses / scope:** Even target $E\ge6$.

**Arithmetic derivation / reported evidence:** Defines the upper-prime/quotient-one candidate orientation.

**Method / project relationship:** S1 historical outer-shell MUR audit.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), audit passage, lines 97–145.

#### PR-050-126 — Outer-shell unit/prime/composite partition

**Classification:** Universal exact arithmetic identity.

**Statement:** $K=U+G+B$, where $U,G,B$ respectively count complement $a=1$, complement prime, and complement composite among $b\in X_E$.

**Hypotheses / scope:** Finite outer-shell source set $X_E$ and mutually exclusive complement types.

**Arithmetic derivation / reported evidence:** The three complement classes partition the source set.

**Method / project relationship:** Exact exterior Goldbach source ledger.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), audit passage, lines 101–140.

#### PR-050-127 — Outer-shell square-root composite coverage

**Classification:** Universal exact conditional theorem.

**Statement:** Every composite complement $a<E/2=M$ has a proper prime divisor $r\le\lfloor\sqrt{M-1}\rfloor$.

**Hypotheses / scope:** Even $E=2M$, composite integer $2\le a<M$.

**Arithmetic derivation / reported evidence:** Composite $a$ has a prime divisor at most $\sqrt a\le\sqrt{M-1}$.

**Method / project relationship:** Finite owner union covers every composite residual in the quotient-one shell.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), audit passage, lines 105–145.

#### PR-050-128 — Outer-shell Bonferroni conditional survivor lower bound

**Classification:** Universal exact conditional theorem.

**Statement:** $G\ge K-U-T_t$ whenever $T_t$ is an odd-order Bonferroni upper bound for the composite complement population $B$.

**Hypotheses / scope:** Finite outer-shell set with $K=U+G+B$ and a valid odd-order upper union bound $B\le T_t$.

**Arithmetic derivation / reported evidence:** $G=K-U-B\ge K-U-T_t$.

**Method / project relationship:** Certified finite conditional PIE capacity route to a Goldbach source.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), audit passage, lines 110–153.

#### PR-050-129 — Source-reported finite outer-shell regression

**Classification:** Source-reported finite validation.

**Statement:** The historical report states 14 self-tests, 5 named unit tests, agreement for all 246 even targets from 10 to 500, and a 51-anchor selected test with zero identity failures.

**Hypotheses / scope:** Specific source-reported script/audit run and bounded target list.

**Arithmetic derivation / reported evidence:** Review passage records the unit and cross-implementation checks; these are historical report data.

**Method / project relationship:** Outer-shell PIE and complement ownership validation inventory.

**Source:** [S10](https://drive.google.com/file/d/1OONUmA9i2wLQG8iaALB2xpUx9g1ZtZbw/view), audit passage, lines 145–198.

### Dated exact finite checkpoints and parity-rebased stage algebra

#### PR-050-130 — Tail-endpoint first-owner map

**Classification:** Exact mathematical definition.

**Statement:** $E_p$ counts endpoint values first owned by prime $p$, $H_p$ counts physical offsets first lost at $p$, and $\operatorname{Credit}_p=E_p-H_p$.

**Hypotheses / scope:** Physical paired candidate/endpoint convention of the September 15 tail cutoff plan.

**Arithmetic derivation / reported evidence:** Defines the endpoint-credit bookkeeping fields.

**Method / project relationship:** LPFTailEndpointOwner and owner-credit capacity research.

**Source:** [S11](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view), Exact new ledger, lines 40–75.

#### PR-050-131 — First-loss offset injection into owner endpoints

**Classification:** Universal exact conditional theorem.

**Statement:** $H_p\le E_p$.

**Hypotheses / scope:** First-loss offsets admit the source’s specified injective map to distinct first-owned endpoint values.

**Arithmetic derivation / reported evidence:** Injective map between finite sets gives the cardinality inequality.

**Method / project relationship:** Conservative owner-credit monotonicity interface for Tail Cutoff.

**Source:** [S11](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view), Exact new ledger, lines 40–76.

#### PR-050-132 — Tail-margin exact increment recurrence

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{Margin}_{\rm after}=\operatorname{Margin}_{\rm before}+\operatorname{Credit}_p$.

**Hypotheses / scope:** Owner-stage reserve and tail endpoint upper values update as defined in the September 15 ledger.

**Arithmetic derivation / reported evidence:** The new endpoint supply and new first-loss charges differ by $E_p-H_p$.

**Method / project relationship:** LPFTailCutoffMargin incremental accounting.

**Source:** [S11](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view), Exact new ledger, lines 40–76.

#### PR-050-133 — Nondecreasing owner-credit margin

**Classification:** Universal exact conditional theorem.

**Statement:** $\operatorname{Credit}_p\ge0$ and $\operatorname{Margin}_{\rm after}\ge\operatorname{Margin}_{\rm before}$.

**Hypotheses / scope:** First-loss injection $H_p\le E_p$ and exact increment recurrence.

**Arithmetic derivation / reported evidence:** Subtract nonnegative cardinalities to obtain nonnegative credit, then add to margin.

**Method / project relationship:** Universal conditional monotone tail-cutoff ledger.

**Source:** [S11](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view), Exact new ledger, lines 40–76.

#### PR-050-134 — Source-reported coarse tail cutoff finite check

**Classification:** Source-reported finite validation.

**Statement:** The September 15 audit covered 34 targets with zero identity failures, 34 failures of the tested $z=2$ strict upper bound, and 34 targets with some tested sufficient variable cutoff.

**Hypotheses / scope:** Fixed finite list of 34 targets and cutoff candidates from the reported coarse audit.

**Arithmetic derivation / reported evidence:** The source lists all three finite outcomes explicitly.

**Method / project relationship:** Tail cutoff research threshold calibration and variable-cutoff route.

**Source:** [S11](https://drive.google.com/file/d/1fHKrUSjBWvVvX8qoCKzw0K4cnDuPKTXc/view), Confirmed finite result, lines 6–20.

#### PR-050-135 — Canonical midpoint parity offset space

**Classification:** Exact mathematical definition.

**Statement:** $\Omega_M=\{K\in\mathbb Z:0\le K\le M-3,\ K\bmod2\ne M\bmod2\}$.

**Hypotheses / scope:** $M\ge3$ integer.

**Arithmetic derivation / reported evidence:** Parity opposite to midpoint makes lower endpoint $M-K$ odd.

**Method / project relationship:** Physical parity-rebased MUR candidate universe.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §3, lines 46–90.

#### PR-050-136 — Midpoint parity universe cardinality

**Classification:** Universal exact conditional theorem.

**Statement:** $|\Omega_M|=\lfloor(M-1)/2\rfloor$.

**Hypotheses / scope:** Integer $M\ge3$, $\Omega_M$ as defined.

**Arithmetic derivation / reported evidence:** The map $K\mapsto M-K$ bijects offsets with odd integers in $[3,M]$.

**Method / project relationship:** Canonical stage-two parity elimination and odd-stage candidate count.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §3, lines 46–90.

#### PR-050-137 — Odd-prime target-midpoint resonance

**Classification:** Universal exact conditional theorem.

**Statement:** $p\mid2M\iff p\mid M$.

**Hypotheses / scope:** $p$ odd prime, integer midpoint $M$.

**Arithmetic derivation / reported evidence:** Cancel invertible factor $2$ modulo odd $p$.

**Method / project relationship:** Parity-adjusted MUR local forbidden-class count.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §5, lines 115–148.

#### PR-050-138 — Parity odd-stage local class multiplicity

**Classification:** Exact mathematical definition.

**Statement:** $\nu_{\rm odd}(M,p)=1$ if $p\mid M$, and $2$ otherwise.

**Hypotheses / scope:** $p$ an odd prime and $M$ a midpoint integer.

**Arithmetic derivation / reported evidence:** Records the exact coalescence cardinality of paired zero residues.

**Method / project relationship:** Odd-stage physical sieve and StageDelta numerator.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §5, lines 115–149.

#### PR-050-139 — Odd-stage discrepancy numerator

**Classification:** Exact mathematical definition.

**Statement:** $\Delta_{\rm odd}(M,p)=pN_p-\nu_{\rm odd}(M,p)S_{\rm before}$, with $N_p$ the new proper first-owner hits.

**Hypotheses / scope:** Finite physical candidate set; odd prime stage $p$ and preceding survivor count $S_{\rm before}$.

**Arithmetic derivation / reported evidence:** Defines the exact deviation of new loss from the local continuous CRT expectation.

**Method / project relationship:** StageDeltaOddNum / FiberSpace signed telescope.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §5, lines 125–148.

#### PR-050-140 — Odd-stage retention algebra

**Classification:** Universal exact conditional theorem.

**Statement:** $pS_{\rm after}=(p-\nu_{\rm odd})S_{\rm before}-\Delta_{\rm odd}$.

**Hypotheses / scope:** $S_{\rm after}=S_{\rm before}-N_p$ and $\Delta_{\rm odd}=pN_p-\nu_{\rm odd}S_{\rm before}$.

**Arithmetic derivation / reported evidence:** Substitute and expand $p(S_{\rm before}-N_p)$.

**Method / project relationship:** Universal exact odd-prime stage recurrence.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §5, lines 130–149.

#### PR-050-141 — Odd-stage phase/prior discrepancy split

**Classification:** Universal exact conditional theorem.

**Statement:** $\Delta_{\rm odd}=\operatorname{PhaseOddNum}-\operatorname{PriorOddNum}$ under $N_p=T_{\rm odd}-P_{\rm odd}$ and $S_{\rm before}=C_{\rm odd}-B_{\rm odd}$.

**Hypotheses / scope:** Finite odd-lattice stage with the matching raw/prior hit and candidate base populations; $\operatorname{PhaseOddNum}=pT_{\rm odd}-\nu C_{\rm odd}$, $\operatorname{PriorOddNum}=pP_{\rm odd}-\nu B_{\rm odd}$.

**Arithmetic derivation / reported evidence:** Expand and cancel the two exact differences.

**Method / project relationship:** Parity-rebased signed overlap accounting and cancellation.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §6, lines 148–185.

#### PR-050-142 — Parity normalization coefficient

**Classification:** Exact mathematical definition.

**Statement:** $C=M-1$, $C_{\rm odd}=\lfloor(M-1)/2\rfloor$, $A_2=C/2$ and $\alpha=C_{\rm odd}/A_2$.

**Hypotheses / scope:** Integer $M\ge3$ and rational normalization.

**Arithmetic derivation / reported evidence:** Defines the finite odd-lattice to full-lattice density ratio.

**Method / project relationship:** Bridge between parity-rebased and legacy LPF telescope.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §7, lines 185–226.

#### PR-050-143 — Parity normalization when midpoint odd

**Classification:** Universal exact conditional theorem.

**Statement:** $M$ odd $\implies\alpha=1$.

**Hypotheses / scope:** $M\ge3$ odd integer.

**Arithmetic derivation / reported evidence:** $M-1$ even implies $C_{\rm odd}=(M-1)/2=A_2$.

**Method / project relationship:** Exact parity-rebase budget coefficient.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §7, lines 185–226.

#### PR-050-144 — Parity normalization when midpoint even

**Classification:** Universal exact conditional theorem.

**Statement:** $M$ even $\implies\alpha=(M-2)/(M-1)$.

**Hypotheses / scope:** $M\ge4$ even.

**Arithmetic derivation / reported evidence:** $C_{\rm odd}=(M-2)/2$ and $A_2=(M-1)/2$.

**Method / project relationship:** Exact parity-rebased survival normalization.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §7, lines 185–226.

#### PR-050-145 — Odd/full normalized retention relation

**Classification:** Universal exact conditional theorem.

**Statement:** $\rho_{\rm Full}=1-\alpha+\alpha\rho_{\rm Odd}$.

**Hypotheses / scope:** Full/odd retention normalized by the stage-two base with $A_{\rm odd}=\alpha A_{\rm full}$.

**Arithmetic derivation / reported evidence:** Substitute the odd and removed portions of the normalized base population.

**Method / project relationship:** Parity-retention bridge for stagewise defect inequalities.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §7, lines 210–226.

#### PR-050-146 — Even-midpoint retention threshold equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $\rho_{\rm Full}\le3/13\iff\rho_{\rm Odd}\le(3M-16)/(13(M-2))$.

**Hypotheses / scope:** $M\ge4$ even and the normalized retention relation.

**Arithmetic derivation / reported evidence:** Substitute $\alpha=(M-2)/(M-1)$ and solve the affine inequality in $\rho_{\rm Odd}$.

**Method / project relationship:** Exact normalization of the historical finite 3/13 full-lattice threshold.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §8, lines 226–260.

#### PR-050-147 — Odd-midpoint retention threshold equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $M$ odd $\implies[\rho_{\rm Full}\le3/13\iff\rho_{\rm Odd}\le3/13]$.

**Hypotheses / scope:** $M\ge3$ odd and $\alpha=1$.

**Arithmetic derivation / reported evidence:** The full/odd retention relation becomes equality.

**Method / project relationship:** Exact threshold transfer across parity conventions.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §8, lines 226–260.

#### PR-050-148 — Source-reported parity-rebase finite validation

**Classification:** Source-reported finite validation.

**Statement:** The September 15 parity audit reports 34 targets, 4,215 odd-stage rows, zero identity failures, zero threshold-equivalence failures, and a maximal observed parity budget of $0.787958734253$ at $M=496,p=31$.

**Hypotheses / scope:** Finite 34-target audit of 4,215 declared odd-stage rows.

**Arithmetic derivation / reported evidence:** Recorded output in the dated post-run recommendations.

**Method / project relationship:** Independent finite compatibility check for parity rebase and stage discrepancy.

**Source:** [S12](https://drive.google.com/file/d/1G63QJ8ZlS3rFe5jlo9rW3rFjrXconTad/view), §1, lines 9–26.

### Historical integration set interfaces

#### PR-050-149 — Rough/prime intersection set

**Classification:** Exact mathematical definition.

**Statement:** $S_{\rm solution}(y,A,M)=\{n\in S_{\rm rough}(y,A,M):n\text{ is prime}\}$.

**Hypotheses / scope:** Finite declared rough-survivor set $S_{\rm rough}$, parameters $y,A,M$ and a prime predicate.

**Arithmetic derivation / reported evidence:** Defines the finite intersection or filtered subset of structurally allowed and certified prime candidates.

**Method / project relationship:** Early Lean geometric/combinatorial integration interface.

**Source:** [S08](https://drive.google.com/file/d/1slowAli4U18mxIuSwPbV8u6fPrHR1a1W/view), Step 1, lines 9–29.

#### PR-050-150 — Filtered prime candidate positive-cardinality equivalence

**Classification:** Universal exact conditional theorem.

**Statement:** $|S_{\rm solution}|>0\iff\exists n\in S_{\rm rough},\ n\text{ prime}$.

**Hypotheses / scope:** Finite candidate set $S_{\rm rough}$ with filtered set as defined.

**Arithmetic derivation / reported evidence:** A finite set is nonempty exactly when its cardinality is positive.

**Method / project relationship:** Conditional witness extraction in a typed Lean candidate filter.

**Source:** [S08](https://drive.google.com/file/d/1slowAli4U18mxIuSwPbV8u6fPrHR1a1W/view), Steps 1–2, lines 9–43.

## Source-linked observational and theorem-development register

- **S01, §3:** Jacobsthal, square-window and constellation branches propose exact PrefixMask libraries, arbitrary prime-support CRT frames, finite spectral remainders, and full-incidence matching. The ledger above captures the directly exact arithmetic interfaces and their hypotheses.
- **S02–S03:** The September 13 coordination and mathematical integration documents relate Goldbach quotient/surjectivity, physical offset windows, signed ownership, finite paired CRT gap counts, and cube-shell Liouville identities to the explicit finite-window estimate research program.
- **S04:** The September 21 compiled checkpoint records the first three prime-denominator modules and specifies follow-on physical first-owner and Bonferroni interfaces as mathematical constructions.
- **S05:** The Step 7 plan preserves a fixed finite Step 6 cohort and a reproducible proposed moving-window panel design; its acceptance criteria specify hashes, oracle cross-checks, saved factor certificates and selection metrics.
- **S06–S07:** The September 18 S1 rigorous review and its JSON companion document exact quotient-shell arithmetic, proper paired CRT phase counts, a three-prime Bonferroni regression, signed multiplicity, higher-shell examples, and square-neighbor identities.
- **S08–S10:** Historical integration and 5iBER notes define typed state families, complement-owner fibers, full-signature quotient bands and a finite outer-shell prime-source owner ledger.
- **S11–S12:** September 15 tail and parity post-run documents preserve bounded finite audit reports and exact stagewise bookkeeping equations, with explicit activation, incidence and normalized-retention scopes.

## Source-defined relationships to current 5UP tracks

**Track A:** Complete square-root prime certificates, physical parity candidate spaces, WaveSet phase evolution, and exact signed survivor/first-owner ledgers give the arithmetic interfaces for positive-margin construction.

**Track B:** Collision identities, CRT paired candidate capacity, owner-stage injections and phase-compatible finite windows give exact candidate and tail-assignment structures.

**Track C:** Cube-root prime/semiprime shell decomposition, Liouville/PP–SS signed accounting, full incidence and least-owner cancellation supply factor and overlap coordinates.

**Shared MUR/5iBER/HPC:** Typed indexed processions and OMC complements connect quotient/residual signatures, Jacobsthal/constellation PrefixMasks, finite CRT cells, mirrored windows and tested integer oracles.

## Sequential continuance

Batch 051 follows the 57-batch LedgerLog manifest. Batch 050 contains all twelve manifest-listed source files and the numbered extraction above.
