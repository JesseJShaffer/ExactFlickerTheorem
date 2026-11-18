# CatalanRefocus — Step 05: Living equation, theorem, bounds, and evidence registry

**Registry version:** `CR-EQR-2026-10-19-v1`  
**Initial date:** 2026-10-19  
**Project:** `5UP-MUR-Space / CatalanResearch / CatalanRefocus`  
**Research responsibility:** Preserve theorem scope, Director decisions, proof methods, finite certificates and downstream interfaces in an **append-friendly registry**.  
**Related:** [01 — Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [02 — Canonical Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [03 — Catalan](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [04 — Goldbach](04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md).

## A. Director's requirements and registry conventions

> **Part 2, mathematical documentation directive:** “Neutral language documentation of all theorems proofs and identities that we have proven arithmetically to infinity, or within specific bounds those can be stated as well. ... Include methods and relationships to the project. -- Clearly state anything that has been determined 'to infinity' or with some arithmetic certainty.”
>
> **Part 2, methodology clarification:** “Stop conflating technical restrictions with mathimatical analysis” and “New evidence does not necessarily require ChatGPT to recreate a specific research project.”
>
> **Part 2, canonical identity decision:** “Do you intend SQ-B to absorb all higher even powers of a single prime into one canonical contributor, with one C-A correction for odd exponents of at least 3” — Director: “yes exactly.”
>
> **Part 2, ordering decision:** “... we use the LPF as the ordering in the terms ... but the OWNER for the Combinatorics is the GPF.”
>
> **Part 2, horizon clarification:** “I believe your p_n² horizon is precisely the semiprime ownership boundary, which naturally extends to species-specific numerical horizons when we admit additional prime contributors or higher exponents.” — Director: “I believe this is the correct construction.”
>
> **Part 2, research independence:** “But lets not get to distracted with Goldbach -- Follow your recommendation.”

### Classification vocabulary

| Status code | Meaning and record format |
|---|---|
| `UNIVERSAL_EXACT` | Proven algebraic/arithmetic identity for **every** input in its explicit domain; symbolic proof or standard theorem cited |
| `UNIVERSAL_EQUIVALENCE` | Two formulations are logically equivalent for all inputs in a stated universe; includes an open surjectivity target as one side |
| `EXACT_DOMAIN_RESTRICTED` | Rigorous identity for **every** input meeting specified assumptions, such as factorial anchoring or selected prime alphabets |
| `MATHEMATICALLY_DERIVED` | Derived structural consequence, proof or calculation identified; may precede inclusion in a versioned theorem register |
| `EXACT_FINITE_COUNT` | Exact bounded population, rational sum, or verification result from an accepted finite research dataset |
| `CERTIFIED_BOUND` | Explicit inequality, termination threshold, or analytic majorant, true for its specified domain |
| `DEVELOPMENT_TESTED` | Implementation accepted on named development fixtures/unit tests |
| `REQUIRES_RECONCILIATION` | Historical/evolving definition or result to be compared with the final canonical convention and source files |
| `FORMAL_VERIFIED` | Explicit proof-assistant/kernel acceptance with named source and audit (reserved for records furnishing that evidence) |
| `OPEN_TARGET` | Precisely identified mathematical objective awaiting a separate derivation or certificate |
| `DEFERRED` | Director-approved future ancillary analysis, with trigger and scope recorded |

**Evidence key:** `CHAT-I` = `ChatGPT-CatalanPart1.md`; `CHAT-II` = `PART 2 Consider this.md`; `B02`–`B04`, `D1`–`D6` refer to the matching `CatalanRefocus/math`, `notes`, `runs`, and theorem-register files. The uploaded `CatalanResearch` parent tree also retains the predecessor `T01–T31` mathematical library.

### Symbol table

- `p₁=2<p₂=3<...`: full increasing prime sequence; `r` usually LPF owner, `g` GPF owner, `p` intermediate/source prime.
- `v_p(N)`: exponent of `p` in `N`; `b(e)`: canonical number of elementary square blocks; `c(e)`: binary cube-correction flag.
- `part(k)`: integer partition number, `part(0)=1`; `m(N)`: number of accepted unordered same-source square-block derivations for one canonical integer.
- `χ₄`: Dirichlet character modulo 4; `β(s)`: Dirichlet beta function; `G=β(2)`: Catalan's constant.
- `z_p=χ₄(p)p^{-s}` for odd `p`; default `s=2` when stating the original Catalan reciprocal-square contribution.
- `U,V,W,A`: unique-integer, derivation-weighted, one-history, and alternate-history local factors respectively; `P` may denote a finite prime alphabet, distinguished from `part(k)`.
- `B=m!`, `W_m=∏_{q≤m}q`, `I=(B,B+L]`: factorial-anchor prefix and earlier-prime primorial; `Q=rW_m` for the cofactor-orbit setup.

## B. Universal integer ownership, canonical species and combinatorics

### CR-OWN-001 — Unique valuations and multiplicativity

**Status:** `UNIVERSAL_EXACT` · **Domain:** positive integers; `a,b>1` for LPF/GPF.  
\[
\boxed{N=\prod_p p^{v_p(N)},\quad v_p(ab)=v_p(a)+v_p(b),\quad
\operatorname{LPF}(ab)=\min(\operatorname{LPF}(a),\operatorname{LPF}(b)),\quad
\operatorname{GPF}(ab)=\max(\operatorname{GPF}(a),\operatorname{GPF}(b)).}
\]
**Proof:** uniqueness of prime factorization and prime-divisor union. **Source:** D5.4, Step 01 §2, CHAT-II canonicalization.

### CR-OWN-002 — Disjoint LPF–GPF fibers

**Status:** `UNIVERSAL_EXACT` · **Domain:** `N>1`.  
\[
\boxed{\mathbb N_{>1}=\bigsqcup_{r\le g\ \mathrm{prime}}
\{N:\operatorname{LPF}(N)=r,\operatorname{GPF}(N)=g\}.}
\]
**Proof:** each integer has a unique least and greatest prime divisor. **Application:** ordered first-owner traversal and fixed GPF construction shells. **Source:** D5 canonical ordering, Step 01.

### CR-HOR-001 — GPF semiprime square horizon

**Status:** `UNIVERSAL_EXACT` · **Domain:** every prime index `n≥1`; primes counted with multiplicity in semiprimes.  
\[
\boxed{\mathcal{PP}(p_n)=\{p_n p_i:1\le i\le n\},\quad
|\mathcal{PP}(p_n)|=n,\quad \max\mathcal{PP}(p_n)=p_n^2.}
\]
**Proof:** in `pq` with GPF `p_n`, the other prime is one of the first `n` primes; every such choice gives a distinct semiprime. **Source:** CHAT-II semiprime clarification; notes/29.

### CR-HOR-002 — First larger-source PP extension

**Status:** `UNIVERSAL_EXACT` · **Domain:** every prime `p_n`.  
\[
\boxed{p_n p_{n+1}>p_n^2,\quad
\operatorname{LPF}(p_np_{n+1})=p_n,\quad
\operatorname{GPF}(p_np_{n+1})=p_{n+1}.}
\]
**Proof:** strict prime successor ordering. **Application:** semiprime ownership turnover. **Source:** CHAT-II, notes/29.

### CR-HOR-003 — Square-root activation of composite first ownership

**Status:** `UNIVERSAL_EXACT` · **Domain:** composite `N`, prime `r=LPF(N)`.  
\[
\boxed{N\ge r^2,\quad r\le\sqrt N.}
\]
**Proof:** a composite contains at least two prime factors counted with multiplicity, and each is ≥r. **Application:** native physical first-owner activation. **Source:** B02, Step 01.

### CR-HOR-004 — Fixed-pattern higher numerical horizon

**Status:** `CERTIFIED_BOUND / UNIVERSAL_EXACT` · **Domain:** distinct sources `q₁>···>q_k`, `q₁=p_n`, fixed positive exponents `e_j`, `k≤n`.  
\[
\boxed{N=\prod_{j=1}^k q_j^{e_j}
\le\prod_{j=1}^k p_{n-j+1}^{e_j}
\le p_n^{\sum_j e_j}.}
\]
For exponent roles free to permute, the sharp fixed-multiset maximum assigns the largest exponents to the largest eligible source primes. **Proof:** coordinate monotonicity plus rearrangement. **Source:** notes/29; Step 01 §4.

### CR-SPC-001 — Canonical local prime-exponent grammar

**Status:** `UNIVERSAL_EXACT` · **Domain:** all `e≥0` and every prime `p`.  
\[
\boxed{e\in\{0,1\}\ \cup\ \{2k:k\ge1\}\ \cup\ \{2k+3:k\ge0\},}
\]
with SQ-A at `e=2`, SQ-B at even `e≥4`, C-A at `e=3`, same-source SQ-A/C at `e=5`, and SQ-B/C at odd `e≥7`. **Proof:** disjoint exponent parity normal form. **Source:** CHAT-II Director's final SQ-B clarification; notes/29.

### CR-SPC-002 — Square-block depth and cube flag

**Status:** `UNIVERSAL_EXACT` · **Domain:** every `e≥0`.  
\[
\boxed{b(e)=\begin{cases}0&e\in\{0,1,3\},\\e/2&e\ge2\text{ even},\\(e-3)/2&e\ge5\text{ odd},\end{cases}
\qquad c(e)=\mathbf1_{\{e\ge3\text{ odd}\}}.}
\]
**Proof:** canonical exponent cases. **Source:** D5.1, D6.1, Step 02.

### CR-SPC-003 — Unique `N=RS²C³` representation

**Status:** `UNIVERSAL_EXACT` · **Domain:** all `N≥1`.  
\[
\boxed{R=\prod_{v_p(N)=1}p,\ S=\prod_p p^{b(v_p(N))},\ C=\prod_{v_p(N)\ge3\text{ odd}}p,
\quad N=RS^2C^3.}
\]
`R,C` squarefree; `gcd(R,SC)=1`; `S` and `C` may share sources. **Proof:** compare `p`-valuations on both sides. **Source:** B05 design, notes/18; Step 02.

### CR-SPC-004 — Source-indexed multiplication

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite products of source-labeled prime powers.  
\[
\boxed{\prod_{i=1}^h p_{s_i}^{e_i}=\prod_p p^{\sum_{i:s_i=p}e_i}.}
\]
Matching source labels aggregate exponents before canonical classification; distinct labels preserve independent prime sources. **Example:** `SQ₁/C₁=p⁵`, `SQ₁/C₂=p²q³` for `p≠q`. **Source:** CHAT-II subscript clarification; Step 02.

### CR-COM-001 — Exact fixed-GPF distinct integer combinatorics

**Status:** `UNIVERSAL_EXACT` for each fixed finite exponent multiset · **Domain:** GPF `g=p_n`, `m` eligible smaller primes, exponent multiset `E={e₁,…,e_k}`, multiplicities `c_j`, `1≤k≤m+1`.  
\[
\boxed{D_g(E)=\binom{m}{k-1}\frac{k!}{\prod_j c_j!}.}
\]
`m=n−1` with all primes; `m=n−2` in the odd-prime Catalan subuniverse. **Proof:** select smaller prime sources, then assign exponent roles modulo identical-role permutations. **Source:** CHAT-II design step 2; notes/18.

### CR-COM-002 — Squarefree product count at fixed GPF

**Status:** `UNIVERSAL_EXACT` · **Domain:** GPF `g` and `m` smaller eligible sources.  
\[
\boxed{|\{\text{squarefree }N:\operatorname{GPF}(N)=g\}|=2^m,\quad
\#\mathrm{P\!\!\text{-}\!B}=2^m-1.}
\]
**Proof:** independently include or omit each smaller prime, while always including `g`. **Source:** CHAT-II Step 2.

### CR-COM-003 — Local history multiplicity

**Status:** `UNIVERSAL_EXACT` relative to agreed unordered grouping grammar · **Domain:** all `e≥0`, all primes `p`.  
\[
\boxed{h_p(e)=\operatorname{part}(b(e)),\quad
m(N)=\prod_{p\mid N}h_p(v_p(N)).}
\]
**Proof:** bijection of grouped square-block choices with integer partitions; source choice sets multiply. **Examples:** `m(p⁴)=2`, `m(p⁵)=1`, `m(p⁶)=3`, `m(p⁷)=2`, `m(p⁴q⁴)=4`. **Source:** D5.1–D5.2; CHAT-II Director's dual-count decision.

### CR-COM-004 — Fixed GPF history population

**Status:** `UNIVERSAL_EXACT` relative to the same grammar · **Domain:** CR-COM-001 hypotheses.  
\[
\boxed{P_g(E)=D_g(E)\prod_{i=1}^k\operatorname{part}(b(e_i)).}
\]
**Proof:** each prime-source assignment supports the same product of local history counts determined by its exponent multiset. **Source:** notes/18; Step 02.

### CR-COM-005 — Multi-source surplus inclusion formula

**Status:** `UNIVERSAL_EXACT` · **Domain:** every positive integer.  
\[
\boxed{m(N)-1=\sum_{\varnothing\ne S\subseteq\operatorname{Supp}(N)}
\prod_{p\in S}\left(\operatorname{part}(b(v_p(N)))-1\right).}
\]
**Proof:** expand `∏_p(1+d_p)` and remove the empty subset. **Source:** D5.3.

### CR-COM-006 — LPF-first telescoping assignment of extra histories

**Status:** `UNIVERSAL_EXACT` · **Domain:** ascending prime sources `p₁<···<p_k`, local multiplicities `m_i≥1`.  
\[
\boxed{\prod_{i=1}^k m_i-1=\sum_{i=1}^k(m_i-1)\prod_{j<i}m_j.}
\]
**Proof:** telescope consecutive prefix products. **Examples:** local multiplicities `(2,2)` allocate `(1,2)` extra histories; `(2,2,2)` allocate `(1,2,4)`. **Source:** D6 final handoff, CHAT-II.

### CR-COM-007 — First alternate-history exponent

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** `e≥0`.  
\[
\boxed{h_p(e)>1\iff e\in\{4\}\cup\{6,7,8,\ldots\}.}
\]
**Proof:** `part(k)>1` exactly when `k≥2`; substitute CR-SPC-002. **Source:** D6.1; math/30.

### CR-HOR-005 — First alternate-history integer in joint owner shell

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** primes `r<g`.  
\[
\boxed{N_{\min}(r,g)=r^4g.}
\]
For diagonal `r=g`, `N_min=r⁴`. **Proof:** place the minimum needed fourth-power exponent at the smallest permitted prime, then include the greatest owner. **Source:** D6.1 / math/30.

### CR-HOR-006 — Source-specified alternate-history onset

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** primes `r≤p≤g`, with endpoints `r<g`.  
\[
\boxed{N_{\min}(r,g\mid p)=\begin{cases}r^4g,&p=r,\\rg^4,&p=g,\\rp^4g,&r<p<g.\end{cases}}
\]
For `r<p<g`, the exact ordered thresholds satisfy `r⁴g<rp⁴g<rg⁴`. **Source:** D6.3 and D6 continuation note/32.

### CR-HOR-007 — Pure prime-power spacing

**Status:** `UNIVERSAL_EXACT` · **Domain:** prime `p`, exponent `e≥1`.  
\[
\boxed{p^{e+1}-p^e=p^e(p-1).}
\]
**Proof:** factor `p^e`. **Application:** intrinsic exponent placement and optional Track C gap projections. **Source:** CHAT-II window discussion.

## C. Anchored physical sieves, finite inclusion–exclusion, and native waves

### CR-PHY-001 — Factorial-anchor congruence

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** `B=m!`, any prime `q≤m`, any integer offset `s`.  
\[
\boxed{q\mid(B+s)\iff q\mid s.}
\]
**Proof:** `q|m!`. **Source:** B02.1.

### CR-PHY-002 — Exact first-owner composite sieve

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** `B=m!`, earlier complete prime alphabet `q≤m`, `r=nextprime(m)`, interval `I=(B,B+L]`.  
\[
\boxed{\mathrm{New}_r(I)=\{B+s:1\le s\le L,\ r\mid B+s,\ \gcd(s,W_m)=1,\ B+s\ge r^2\}.}
\]
**Proof:** CR-PHY-001 removes all earlier prime factors, and the square threshold selects composites. **Source:** B02.1 / math/04.

### CR-PHY-003 — Exact local power offsets and termination

**Status:** `EXACT_DOMAIN_RESTRICTED / CERTIFIED_BOUND` · **Domain:** CR-PHY-002 and `e≥1`.  
\[
\boxed{s_e=(-B)\bmod r^e\in\{1,\ldots,r^e-1\},\quad
s_{e+1}=s_e+t_e r^e,\ 0\le t_e<r.}
\]
When `s_e>L`, every subsequent first offset is beyond the selected interval. **Proof:** congruence lifting and monotonic residues. **Source:** B02.2.

### CR-PHY-004 — Power-divisibility population and exact exponent subtraction

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-002.  
\[
\boxed{C_e=\left\lfloor\frac{B+L}{r^e}\right\rfloor-\left\lfloor\frac B{r^e}\right\rfloor,\quad
\#\{n\in\mathrm{New}_r:v_r(n)=e\}=K_e-K_{e+1}.}
\]
Here `K_e` is the divisible-by-`r^e` count **after** applying the LPF-first-owner filter. **Proof:** floor counts and difference of nested divisibility sets. **Source:** B02.3.

### CR-PHY-005 — Physical signed Catalan cofactor sum

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-002 and odd `r` (the original character).  
\[
\boxed{C_r(B,L)=\sum_{e\ge1}\frac{\chi_4(r)^e}{r^{2e}}
\sum_{\substack{B<r^e a\le B+L\\ \gcd(a,rW_m)=1\\r^ea\ge r^2}}
\frac{\chi_4(a)}{a^2}.}
\]
**Proof:** partition actual new-owner integers by their exact owner exponent and coprime cofactor. **Source:** B02 mathematics / math/04.

### CR-PHY-006 — Exact fourth-power cofactor bands

**Status:** `UNIVERSAL_EXACT / EXACT_DOMAIN_RESTRICTED` · **Domain:** interval `I=(B,B+L]`, odd primes `r≤p`, source exponent `v_p(n)=4`.  
\[
\boxed{\left\lfloor\frac B{p^4}\right\rfloor+1\le a\le
\left\lfloor\frac{B+L}{p^4}\right\rfloor,\quad n=p^4a,\quad\gcd(a,p)=1.}
\]
When `p=r`, eligible cofactors have all prime factors above `r` (with `a=1` permitted); when `p>r`, require `LPF(a)=r`. **Proof:** divide by `p⁴` and apply unique source exponent plus LPF conditions. **Source:** D5.8 / math/26.

### CR-PHY-007 — Fourth-power signed and unsigned source measures

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-006 at `s=2`.  
\[
\boxed{H_{r,p}^{(4)}(I)=p^{-8}\sum_{a\ \mathrm{eligible}}\frac{\chi_4(a)}{a^2},\quad
H_{r,p}^{(4),+}(I)=p^{-8}\sum_{a\ \mathrm{eligible}}\frac1{a^2}.}
\]
**Proof:** `χ₄(p⁴)=1` for odd primes. **Source:** D5.8, D4.

### CR-PHY-008 — Signed character anti-period

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** odd cofactor `a`, `gcd(a,Q)=1`, `Q=rW_m≡2(mod 4)` from the factorial-anchor setup.  
\[
\boxed{\chi_4(a+Q)=-\chi_4(a).}
\]
**Proof:** addition by `2(mod 4)` swaps the odd residues `1` and `3`. **Source:** B02/B03.

### CR-PHY-009 — Exact signed cofactor-pair contribution

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-008; exact owner exponent `e`, with both cofactor positions admitted in the same physical interval.  
\[
\boxed{\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).}
\]
**Proof:** pair two reciprocal-square terms using CR-PHY-008. **Source:** B03, math/08.

### CR-PHY-010 — Prime-power-ray marker projector

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** cofactor progression `a_k=a₀+kQ` and prime `p∤Q`.  
\[
\boxed{\mathcal P_p(k)=1+\sum_{h\ge1}\bigl(M_p(h)-M_p(h-1)\bigr)\mathbf1_{p^h\mid a_k}
=M_p(v_p(a_k)).}
\]
**Proof:** nested divisibility and telescoping. A finite orbit supplies an exact local terminating depth by its first power-hitting index. **Source:** B04.1 / math/13.

### CR-PHY-011 — Native quotient-wave occupancy and shear flux

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** host `N≥1`, divisor coordinate `n≥1`, fixed selected physical population `F`.  
\[
\boxed{c_N(n)=\left\lfloor\frac Nn\right\rfloor-\left\lfloor\frac N{n+1}\right\rfloor.}
\]
For `T_N=Σ_{n∈F}χ₄(n)(n+1)c_N(n)/n`, the exact change under integer host shear `δ≥0` is the difference of counts of crossings `j n` and `j(n+1)` in `(N,N+δ]`, each weighted by `χ₄(n)(n+1)/n`. **Proof:** expand the floor differences as progression crossings. **Source:** B02/Branch 04 wave transport / math/04,13.

## D. Catalan signed series, source markers and infinite shells

### CR-CAT-001 — Dirichlet beta and Catalan value

**Status:** `UNIVERSAL_EXACT` · **Domain:** `Re(s)>1`.  
\[
\boxed{\beta(s)=\sum_{n\ge1}\frac{\chi_4(n)}{n^s}
=\prod_{p>2}(1-\chi_4(p)p^{-s})^{-1},\quad G=\beta(2).}
\]
**Proof:** complete multiplicativity of `χ₄` on odd numbers and absolute convergence of the Dirichlet series. **Source:** B01–B05.

### CR-CAT-002 — Signed squarefree-only series

**Status:** `UNIVERSAL_EXACT` · **Domain:** at `s=2`, odd squarefree positive integers, including the identity.  
\[
\boxed{\sum_{\substack{n\ge1\text{ odd}\\ n\text{ squarefree}}}\frac{\chi_4(n)}{n^2}
=\prod_{p>2}\left(1+\frac{\chi_4(p)}{p^2}\right)
=\frac{16G}{15\zeta(4)}.}
\]
The squarefree-only subpopulation above `1` has sum `16G/(15ζ(4))−1`. **Proof:** `(1+z)=(1−z²)/(1−z)`, `z_p²=p⁻⁴`, and the Euler products. **Source:** CHAT-II original singleton-contribution clarification.

### CR-CAT-003 — Complete local Exact Species marker

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite odd-prime alphabet, formal markers `u,v,w,t`.  
\[
\boxed{L_p(u,v,w,t)=1+uz_p+\frac{tvz_p^2+wz_p^3}{1-vz_p^2}.}
\]
**Proof:** disjoint expansion by exponent `1`, positive even exponent, and odd exponent ≥3, tracking square-block number. **Source:** B01 / math/01.

### CR-CAT-004 — Weighted first-owner PIE identity

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite odd-prime alphabet `P`, signed reciprocal-square weights and `p∈P`.  
\[
\boxed{F_p^{\mathrm{LPF}}(P)
=(U_p-1)\prod_{q\in P,\,q>p}U_q
=G_P z_p\prod_{q\in P,\,q<p}(1-z_q),\quad G_P=\prod_{q\in P}U_q.}
\]
**Proof:** disjoint LPF factorization or PIE telescoping. **Source:** B01 / math/01.

### CR-CAT-005 — New GPF smooth-alphabet increment

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite allowed prime alphabet `P`, new largest prime `r`.  
\[
\boxed{\Phi_{P\cup\{r\}}-\Phi_P=(L_r-1)\Phi_P,\qquad\Phi_P=\prod_{p\in P}L_p.}
\]
**Proof:** factor product and subtract old alphabet product. **Source:** B01 / math/01.

### CR-CAT-006 — Unweighted and path-weighted local factors

**Status:** `UNIVERSAL_EXACT` relative to accepted path grammar · **Domain:** odd prime `p`, `z=χ₄(p)p^{-s}`, `Re(s)>1`.  
\[
\boxed{U_p(z)=\frac1{1-z},\qquad
V_p(z)=z+(1+z^3)\operatorname{Part}(z^2),\quad
\operatorname{Part}(t)=\prod_{j\ge1}(1-t^j)^{-1}.}
\]
**Proof:** ordinary geometric exponent series versus partition-counted square blocks with one optional cube. **Source:** D1–D2 / math/20.

### CR-CAT-007 — Exact path surplus and its onset

**Status:** `UNIVERSAL_EXACT` · **Domain:** CR-CAT-006.  
\[
\boxed{D_p(z)=V_p(z)-U_p(z)
=(1+z^3)\left(\operatorname{Part}(z^2)-\frac1{1-z^2}\right).}
\]
For real `z=±p⁻²`, `D_p(z)>0` and its series begins with `z⁴`, followed by `2z⁶` and `z⁷` contributions. **Proof:** extract coefficients `part(k)−1` from `k≥2`. **Source:** D2 / math/20.

### CR-CAT-008 — Uniform local path-surplus majorant

**Status:** `CERTIFIED_BOUND` · **Domain:** `a=|z|≤1/9` with `z=±a`, `a>0`.  
\[
\boxed{0<D_p(z)\le \frac{2(1+a^3)a^4}{1-2a^2}.}
\]
**Method:** bound `part(k)≤2^{k−1}` and the resulting geometric tail; at `s=2` this is an `O(p⁻⁸)` correction. **Source:** D2 / math/20.

### CR-CAT-009 — Universal signed infinite product comparison

**Status:** `UNIVERSAL_EXACT` relative to accepted history grammar · **Domain:** original Catalan exponent `s=2`, all odd primes.  
\[
\boxed{G_{\rm paths}=\prod_{p>2}V_p(z_p)
=G\prod_{p>2}(1+d_p)>G,\quad
 d_p=(1-z_p)D_p(z_p)>0.}
\]
**Proof:** absolute convergence of the Euler products and positivity of every local factor correction. **Source:** D2 / math/20.

### CR-CAT-010 — Signed character-dependent relative correction

**Status:** `UNIVERSAL_EXACT` · **Domain:** formal equal-magnitude local comparisons at `a=1/p²`, real `0<a≤1/9`.  
\[
\boxed{d(-a)-d(+a)=2a(1-a^2)\left(\operatorname{Part}(a^2)-\frac1{1-a^2}\right)>0.}
\]
**Proof:** algebraic subtraction of the local factors. **Source:** D2 / math/20.

### CR-CAT-011 — Exact GPF shell factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd GPF `g`, `Re(s)>1`.  
\[
\boxed{G_g^U=(U_g-1)\prod_{p<g,\,p>2}U_p,\qquad
G_g^V=(V_g-1)\prod_{p<g,\,p>2}V_p.}
\]
**Proof:** require positive exponent at `g` and arbitrary exponents at smaller odd primes. **Source:** D2/D5.

### CR-CAT-012 — Exact joint LPF–GPF signed shells

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`.  
\[
\boxed{J_{r,g}^U=(U_r-1)(U_g-1)\prod_{r<p<g}U_p,\qquad
J_{r,g}^V=(V_r-1)(V_g-1)\prod_{r<p<g}V_p.}
\]
For `r=g` use `U_r−1` and `V_r−1`. **Proof:** endpoint source inclusion and arbitrary intermediate exponents. **Source:** D5.6.

### CR-CAT-013 — Exact LPF shell factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd prime `r`, `Re(s)>1`.  
\[
\boxed{L_r^U=(U_r-1)\prod_{p>r}U_p,\qquad
L_r^V=(V_r-1)\prod_{p>r}V_p.}
\]
The composite-only first-owner shell subtracts the singleton term `z_r` in each case. **Source:** D5.5.

### CR-CAT-014 — Canonical one-history and alternate-history factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd prime source and `|z|<1`.  
\[
\boxed{W_p=1+z+z^2+z^3+z^5,\quad
A_p=z^4+\frac{z^6}{1-z},\quad U_p=W_p+A_p.}
\]
**Proof:** disjoint partition of local exponents into the sets `{0,1,2,3,5}` and `{4,6,7,…}`. **Source:** D6 math/31.

### CR-CAT-015 — Exact source-index incidence generating product

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`, formal markers `t_p`.  
\[
\boxed{K_p(z_p;t_p)=W_p(z_p)+t_p A_p(z_p),\quad
\mathcal J_{r,g}(s;\boldsymbol t)=
(K_r-1)(K_g-1)\prod_{r<p<g}K_p.}
\]
A marker monomial indexes the exact set of alternate-history prime sources for each canonical integer. **Source:** D6 math/31.

### CR-CAT-016 — Eight LPF/interior/GPF incidence classes

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`.  
\[
\boxed{R_0=W_r-1,\ R_1=A_r,\ I_0=\prod_{r<p<g}W_p,\ 
I_1=\prod_{r<p<g}U_p-I_0,\ G_0=W_g-1,\ G_1=A_g,}
\]
\[
\boxed{J_{abc}=R_aI_bG_c,\qquad
\sum_{a,b,c\in\{0,1\}}J_{abc}=(U_r-1)(U_g-1)\prod_{r<p<g}U_p.}
\]
**Proof:** `U=W+A` at both endpoints and partition of intermediate-source configurations. **Source:** D6 handoff and math/31.

### CR-CAT-017 — Universal real signed source-incidence rule

**Status:** `UNIVERSAL_EXACT` · **Domain:** `r<g` odd primes, real `s>1`, nonempty D6 incidence class.  
\[
\boxed{\operatorname{sgn}(J_{abc})=\chi_4(r)^{1-a}\chi_4(g)^{1-c}.}
\]
**Proof:** at `z_p=±p^{-s}`, `A_p>0` and `W_p>0`, while `W_p-1` has sign `χ₄(p)`; all nonempty intermediate factors `I_b` are positive. **Source:** D6 final handoff.

### CR-CAT-018 — Exact unique, path and surplus measures on a population

**Status:** `UNIVERSAL_EXACT` · **Domain:** any specified finite subset of odd integers, or any infinite subset with absolutely convergent indicated weighted series.  
\[
\boxed{C_F=\sum_{n\in F}\frac{\chi_4(n)}{n^2},\quad
C_F^{\rm paths}=\sum_{n\in F}m(n)\frac{\chi_4(n)}{n^2},\quad
\Delta_F=\sum_{n\in F}(m(n)-1)\frac{\chi_4(n)}{n^2}.}
\]
**Proof:** linearity and separate counting conventions. The unsigned reference replaces `χ₄(n)` by `1`. **Source:** D3–D5.

## E. Exact finite empirical and computational certificates

### CR-DATA-001 — B02 complete physical first-owner population

**Status:** `EXACT_FINITE_COUNT` · **Domain:** `B=10!=3,628,800`, `L=2,000,000`, LPF `r=11`.  
\[
\boxed{\#\mathrm{New}_{11}=41,559,
\quad(\#_{e=1},\ldots,\#_{e=5})=(37,780,3,435,313,28,3).}
\]
The sum of signed character values is `−1`. Source: B02 independent PIE and finite root ledger.

### CR-DATA-002 — B02 exact rational signed owner contribution

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-001.  
\[
\boxed{C_{11}\approx-7.593742563676762\times10^{-14}.}
\]
The accepted exact rational is stored in `runs/B02-m10-L2m-v1/analysis/exact_reduction_species_v2/EXACT_CONTRIBUTIONS.json`; displayed decimal is a presentation approximation. The reducer reconciles **27 canonical species cells**.

### CR-DATA-003 — B03 PIE and orbit reconciliation

**Status:** `EXACT_FINITE_COUNT` · **Domain:** accepted B02 physical cohort and B03 fixed cofactor-orbit convention.  
\[
\boxed{166,235\ \mathrm{PIE\ terms},\quad
20,235\ \mathrm{opposite\!\!\text{-}\!sign\ pairs},\quad
1,089\ \mathrm{unpaired},\quad 27\ \mathrm{nonzero\ joint\ species\ classes}.}
\]
Historical producer repair handled zero-valued owner exponent class `6`. Source: B03 marked-PIE exact aggregate and orbit independent verification.

### CR-DATA-004 — B04 verified binary exponent and wave comparisons

**Status:** `EXACT_FINITE_COUNT` · **Domain:** accepted B04 real-data run.  
\[
\boxed{1,304\ \mathrm{orbits},\quad186\ \mathrm{transition\ types},\quad
12,369\ \mathrm{binary\!\!\text{-}\!profile\ changes},\quad
829\ \mathrm{pairs\ with\ higher\ squaring\ changes}.}
\]
The corrected breakdown is singleton-only `11,540`, higher-only `315`, both `514`, unchanged `7,866` out of `20,235` pairs. B04 independently verified **ten** nonzero wave-host transitions. Source: accepted B04 output and corrected diagnostic.

### CR-DATA-005 — D3 dual-count acceptance

**Status:** `EXACT_FINITE_COUNT` · **Domain:** same 41,559 physical owner-11 integers, accepted source grammar.  
\[
\boxed{\#\mathrm{unique}=41,559,\quad
\#\mathrm{histories}=41,588,\quad
\#\mathrm{extra}=29.}
\]
Of the 41,559 integers, 41,530 have one history and 29 have two. Source: `runs/B05-D3-B02-m10-L2m-v1/DUAL_SPECIES_EXACT.json` and `B05_INDEPENDENT_VERIFICATION.json`.

### CR-DATA-006 — D4 exact fourth-power surplus population

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-001.  
\[
\boxed{T=\{11^4a:a\in K\}\cup\{11\cdot13^4\cdot17\},\quad|K|=28,\quad |T|=29,}
\]
where

\[
K=\{251,257,263,269,271,277,281,283,289,293,299,307,311,313,
317,323,331,337,347,349,353,359,361,367,373,377,379,383\}.
\]
Of the 28 cofactors, 23 are prime and five composite. Each member of `T` has one extra accepted derivation. Source: D4/math/25, D4 reconstruction and secondary verification.

### CR-DATA-007 — D4 exact signed and unsigned surplus rational reconstruction

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-006.  
\[
\boxed{\Delta=\frac1{11^8}\sum_{a\in K}\frac{\chi_4(a)}{a^2}
-\frac1{11^2 13^8 17^2}\approx -3.1197755480\times10^{-14},}
\]
\[
\boxed{\Delta^+=\frac1{11^8}\sum_{a\in K}\frac1{a^2}
+\frac1{11^2 13^8 17^2}\approx1.3875634080\times10^{-12}.}
\]
Exact reduced fractions are recorded in the D4/D3 JSON evidence. Source: D4/math/25 and accepted 29-position reconstruction.

### CR-DATA-008 — D6 source-location partition of D4 surplus

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-006 under D6 incidence flags.  
\[
\boxed{\text{LPF-source `100`: }28\text{ integers / 28 extra histories},
\quad\Delta_{100}\approx+3.85886\times10^{-15},}
\]
\[
\boxed{\text{interior-source `010`: }1\text{ integer / 1 extra history},
\quad\Delta_{010}\approx-3.50566\times10^{-14}.}
\]
Sum reproduces CR-DATA-007. Source: D6 handoff and D4 exact cofactor reconstruction.

### CR-DATA-009 — D6 development and full-data continuation gate

**Status:** `DEVELOPMENT_TESTED` for 3/3 development tests; `OPEN_TARGET` for the new full D6 run/independent verifier receipt.  
**Domain:** D3 Parts at `CatalanRefocus/runs/B05-D3-B02-m10-L2m-v1/parts/`.  
**Producer:** `scripts/run_b05_d6_source_incidence.py` with `--run-id B05-D6-source-incidence-v1`; **verifier:** `scripts/verify_b05_d6_source_incidence.py`. The D6 ZIP was supplied with those tools and the full historical D3 Parts are present in the uploaded research tree. Record the actual execution result and reconciliation fields when the new run completes.

## F. Goldbach translations and deferred Catalan controls

### CR-GLD-001 — Semiprime-to-even sum map

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** `S_even={4}∪{pq:p,q odd primes}`, `E={even integers ≥4}`.  
\[
\boxed{\Sigma(pq)=p+q,\quad\Sigma(4)=4,\qquad
\Sigma(S_{\rm even})=E\iff\text{strong even Goldbach on }E.}
\]
**Proof:** unique unordered semiprime factorization and the prime pair sum definition. **Research target:** universal surjectivity of `Σ`. **Source:** CHAT-II Director's semiprime-witness proposal; Step 04.

### CR-GLD-002 — MUR midpoint Goldbach witness equivalence

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** `E=2M≥6`, `W_E={t≥0:M−t≥3, M−t odd}`.  
\[
\boxed{E=p+q\text{ for odd primes }p\le q
\iff\exists t\in W_E:\operatorname{Prime}(M-t)\land\operatorname{Prime}(M+t).}
\]
The base `E=4` is `2+2`. **Proof:** substitute `t=(q−p)/2`. **Source:** CHAT-II Track A discussion, Step 04.

### CR-GLD-003 — Universal countercase predicate

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** same `E,W_E` as CR-GLD-002.  
\[
\boxed{\forall t\in W_E:\neg\operatorname{Prime}(M-t)\ \lor\ \neg\operatorname{Prime}(M+t).}
\]
**Interpretation:** exact universal negation of the MUR witness condition for the selected even target; used to structure Track C countercase coverage. **Source:** CHAT-II and Step 04.

### CR-CTL-001 — Denominator-exponent control

**Status:** `DEFERRED` · **Domain:** `s>1`, same canonical species and owner partitions.  
\[
\boxed{\beta(2)=G,\quad\beta(3)=\pi^3/32,\quad\beta(4)=\sum_{n\ge1}\chi_4(n)/n^4.}
\]
**Purpose:** compare inverse-square, inverse-cube, and inverse-fourth-power weight effects at fixed arithmetic populations. **Source:** CHAT-II Director's three ancillary tests; notes/19.

### CR-CTL-002 — Even-number odd-part extension

**Status:** `UNIVERSAL_EXACT` analytic identity; proposed physical comparison `DEFERRED` · **Domain:** `s>1`, `n=2^j m` with odd `m` and `j≥1`.  
\[
\boxed{\sum_{n\text{ even}}\frac{\chi_4(\operatorname{oddpart}(n))}{n^s}
=\frac{\beta(s)}{2^s-1};\quad s=2:\ \frac G3.}
\]
**Proof:** sum geometric series over `j` and the odd beta series. **Source:** notes/19; CHAT-II.

### CR-CTL-003 — Prime-only signed population

**Status:** `UNIVERSAL_EXACT` analytic identity for real `s>1`; comparative research `DEFERRED`.  
\[
\boxed{P_\chi(s)=\sum_{p>2}\frac{\chi_4(p)}{p^s},\quad
\log\beta(s)=P_\chi(s)+\sum_{p>2}\sum_{j\ge2}
\frac{\chi_4(p)^j}{jp^{js}}.}
\]
**Proof:** absolutely convergent Euler-product logarithmic expansion. **Source:** notes/19; CHAT-II.

## G. Evidence lineage and living-registry maintenance

### G.1 Primary source paths within uploaded `CatalanRefocus`

- **Ownership and horizons:** `notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `math/30_B05_D6_FIRST_ALTERNATE_SOURCE_HORIZONS_2026-10-19.md`.
- **Canonical species and original marked PIE:** `math/01_PIE_OWNER_SPECIES_BRIDGE.md`; `math/02_COMPLETE_SPECIES_COEFFICIENTS.md`; `notes/18_B05_INFINITE_EXACT_SPECIES_DUAL_COUNT_DESIGN_2026-10-19.md`.
- **Physical and wave identities:** `math/04_FACTORIAL_ANCHOR_OWNER_SPECIES_WAVE_THEOREM.md`; `math/08_B03_SPECIES_RESOLVED_ANTIPERIOD_AND_POWER_RAYS.md`; `math/09_B03_NONLOSSY_MARKED_PIE_OPERATOR.md`; `math/13_B04_SYMBOLIC_JOINT_SPECIES_LOCAL_RAY_THEOREMS.md`.
- **Signed unique/path shells:** `math/20_B05_D2_SIGNED_UNIQUE_VS_DERIVATION_GPF_LPF_SHELLS_2026-10-19.md`; `math/22_B05_D3_DUAL_LEDGER_FORMULAS_2026-10-19.md`; `math/26_B05_D5_UNIVERSAL_OWNER_TRANSFER_IDENTITIES_2026-10-19.md`.
- **D4/D6:** `math/25_B05_D4_EXACT_FOURTH_POWER_COFACTOR_IDENTITY_2026-10-19.md`; `math/31_B05_D6_SOURCE_MARKED_CANONICAL_SHELLS_2026-10-19.md`; `notes/32_B05_D6_RESEARCH_CONTINUATION_OBJECTIVE_2026-10-19.md`.
- **Accepted data:** `runs/B02-m10-L2m-v1`; `runs/B03-local-MarkedPIE-v1`; `runs/B03-local-OrbitSpecies-v1`; `runs/B04-real-m10-L2m-v1`; `runs/B05-D3-B02-m10-L2m-v1`.
- **Director's prompts:** Parts 1 and 2 of the CatalanRefocus chat, including naming conventions, canonicalization decisions, scope/direction and evidence/documentation instructions.
- **Predecessor workspace:** complete `CatalanResearch` folder in Google Drive retains `T01–T31` research documents, scripts, test records and theorem indexes for their native historical context.

### G.2 Rules for continuing this registry

1. Assign new `CR-<DOMAIN>-###` identifiers; maintain existing identifiers as stable downstream references.
2. For each theorem record supply: statement, mathematical domain, proof method, certainty code, relevant exact bound, and a source filename plus theorem/register identifier where available.
3. For each finite observation supply: anchor/window, prime owners, run ID, exact input data location, signed/unsigned count or rational expression, and verification receipt.
4. For an evolving definition, record the Director's clarifying prompt and explicitly identify the **current canonical** convention before extending formulas.
5. Keep **one canonical occurrence**, **number of derivation histories**, **alternate-history source incidence**, **LPF physical owner** and **GPF combinatorial owner** as separate columns in future data.
6. Add new findings as versioned sections or new registry versions, preserving earlier research records and existing Drive files; use source hashes and immutable run identifiers for acceptance continuity.
7. Apply the approved **affirmative, neutral proof language** with mathematical scope stated explicitly. Classify universal algebra, finite exact research, bounds, and intended future research by their own statuses.

### G.3 Version ledger

| Date | Version | Change |
|---|---|---|
| 2026-10-19 | `CR-EQR-2026-10-19-v1` | Consolidated ownership, canonical species, combinatorics, horizons, signed Catalan identities, verified B02–D4 finite data, D5 universal theorems, D6 source incidence, and retained Goldbach/control pathways from both chat transcripts and the uploaded CatalanRefocus records. |

**End of initial living registry.**
