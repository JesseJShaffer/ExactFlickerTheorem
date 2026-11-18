# 5UP — Exact Species, Pseudo-Exact Species, and Gap Generating Functions

Date: 2026-11-09. Version: 1.0.

This reference combines the current 13 global species, indexed RSC refinements, the two recorded pseudo-square ranks, ExactGapSignature, physical position generators, prime/composite gaps, directed species transitions, and source/wave gap transport. Existing source formulas and algebraic extensions are identified in the provenance notes. Every interval is physically clipped before counting.

## 1. Canonical species coordinates

For n >= 1, retain the actual prime-exponent signature and its canonical decomposition

\[
n=RS^2C^3,\qquad \mathcal I(n)=(k,j,\ell,s;B).
\]

Here R and C are squarefree, gcd(R,SC)=1, and S and C may share actual prime sources. The local exponent rules are 1 -> R, 2b -> S^2 with b >= 1, and 2b+3 -> S^2 C^3 with b >= 0. Define

\[
k=\omega(R),\quad j=\omega(S),\quad \ell=\omega(C),\quad
s=\omega(\gcd(S,C)),\quad B=\Omega(S).
\]

Then

\[
\omega(n)=k+j+\ell-s,\qquad \Omega(n)=k+2B+3\ell.
\]

Valid indices satisfy 0 <= s <= min(j,ell), B >= j, and j=0 iff B=0. Put a=j-s for the independent even-exponent sources. The indexed records and actual source identities refine every global family below.

## 2. Exact multiplicative generating functions

Use odd prime sources for odd MUR populations, or all primes for the full positive-integer population. For Re(sigma)>1, put

\[
z_p=p^{-\sigma},\quad P_p=z_p,\quad
Q_p=\frac{z_p^2}{1-z_p^2},\quad C_p=\frac{z_p^3}{1-z_p^2},
\quad H_X=\prod_p(1+\sum_{T\in X}T_p).
\]

Write S_P=sum P_p, S_Q=sum Q_p, S_C=sum C_p. Finite truncations have the same coefficient identities.

| Global species | Exact membership | Dirichlet generating function |
|---|---|---|
| P-1 / P-A | One exponent-one source | S_P |
| Pure P-k / historical P-B | k >= 2 distinct sources, all exponent one | H_P - 1 - S_P |
| SQ-A | p^2 | sum_p z_p^2 |
| SQ-B | p^(2b), b >= 2 | sum_p z_p^4/(1-z_p^2) |
| SQ/SQ | At least two distinct sources, all positive even exponents | H_Q - 1 - S_Q |
| C-A | p^3 | sum_p z_p^3 |
| Shared SQ-A/C-A | p^5 | sum_p z_p^5 |
| Shared SQ-B/C-A | p^(2b+3), b >= 2 | sum_p z_p^7/(1-z_p^2) |
| C/C | At least two sources, all odd exponents >= 3 | H_C - 1 - S_C |
| P/SQ | At least one P and one independent even-exponent source, with ell=0 | H_PQ - H_P - H_Q + 1 |
| P/C | At least one P and one cube-bearing source, with a=0 | H_PC - H_P - H_C + 1 |
| SQ/C | k=0, a>=1, ell>=1 | H_QC - H_Q - H_C + 1 |
| P/SQ/C | k>=1, a>=1, ell>=1 | H_PQC - H_PQ - H_PC - H_QC + H_P + H_Q + H_C - 1 |

The unit 1 is separate. A cube-bearing source at exponent 5,7,... carries shared SQ depth in the indexed record. The exclusive source-type group remains cube-bearing.

Pure P-k and the semiprime union have

\[
D_{\mathrm{PureP}(k)}(\sigma)=[u^k]\prod_p(1+uz_p),\qquad
D_{\mathrm{semiprime}}=D_{\mathrm{PureP}(2)}+D_{\mathrm{SQ-A}}.
\]

The full indexed generator is

\[
\boxed{\mathcal D(\sigma;u,v,w,h,a)=
\prod_p\left(1+uz_p+v\frac{az_p^2}{1-az_p^2}
+wz_p^3+vwh\frac{az_p^5}{1-az_p^2}\right).}
\]

Its coefficient [u^k v^j w^ell h^s a^B] is D_(k,j,ell,s;B). For N permitted actual prime sources and t=k+j+ell-s, the untruncated source-assignment count is

\[
\frac{N!}{(N-t)!k!(j-s)!(\ell-s)!s!}\binom{B-1}{j-1}.
\]

For j=B=0 use final factor 1. Numeric interval counts further impose L <= product p_i^(e_i) <= U on each assignment.

## 3. Pseudo-exact square conventions

Write n=A T^2 with A squarefree. The canonical RSC relation is A=RC and T=SC.

| Convention | Rank | RSC expression |
|---|---|---|
| Model A: source-by-source square blocks | rho_A(n)=sum_p ceil(v_p(n)/2) | k+B+2ell |
| Model B: whole square component compressed to one contributor | rho_B(n)=omega(A)+[T>1] | k+ell+[B+ell>0] |

The resulting complete Dirichlet generators are

\[
\widetilde{\mathcal D}_A(\sigma;r)=\prod_p\frac{1+rz_p}{1-rz_p^2},
\]

\[
E(\sigma;r)=\prod_p(1+rz_p),\quad Z_2=\prod_p(1-z_p^2)^{-1},\qquad
\widetilde{\mathcal D}_B=E\bigl(1+r(Z_2-1)\bigr).
\]

For every global species tau, its rank-marked functions are explicitly

\[
\widetilde D_{\tau,A}=\sum_{\mathcal I\in\tau}r^{k+B+2\ell}D_{\mathcal I},\qquad
\widetilde D_{\tau,B}=\sum_{\mathcal I\in\tau}r^{k+\ell+[B+\ell>0]}D_{\mathcal I}.
\]

For direct use in the 13-row inclusion-exclusion table:

| Local series | Exact | Model A | Model B kernel marking |
|---|---|---|---|
| P | z_p | r z_p | r z_p |
| SQ-A | z_p^2 | r z_p^2 | z_p^2 |
| SQ-B | z_p^4/(1-z_p^2) | r^2 z_p^4/(1-r z_p^2) | z_p^4/(1-z_p^2) |
| C-A | z_p^3 | r^2 z_p^3 | r z_p^3 |
| Shared fifth power | z_p^5 | r^3 z_p^5 | r z_p^5 |
| Shared higher odd powers | z_p^7/(1-z_p^2) | r^4 z_p^7/(1-r z_p^2) | r z_p^7/(1-z_p^2) |

Model A uses these replacements directly. Model B multiplies the kernel-marked result by one further r for each of the eleven square-containing global families; P-A and P-B already have their full marking.

## 4. Physical position generator: the common input to all gaps

Let I be a finite integer interval. Define

\[
M(n)=u^{k(n)}v^{j(n)}w^{\ell(n)}h^{s(n)}a^{B(n)},\qquad
\Phi_I(x;u,v,w,h,a)=\sum_{n\in I}x^nM(n).
\]

Optional markers product_(p^e || n) eta_(p,e) retain every actual source and exponent. LPF and GPF markers can be attached as separate owner conditions. Each integer appears once.

For any selected species, indexed class, pseudo-rank, composite union, or owner-conditioned family F, extract

\[
F_I(x)=\sum_{n\in I}[F(n)]x^n.
\]

For pseudo projections, use Phi_(A,I)(x;r)=sum x^n r^(rho_A(n)) and Phi_(B,I)(x;r)=sum x^n r^(rho_B(n)), then extract the desired r coefficient. Gap functions use the resulting selected positions.

On a complete odd lattice n_i=n_0+2i with n_0>=3, write

\[
c_\tau(i)=[\tau(n_i)],\quad S_\tau(z)=\sum_i c_\tau(i)z^i,\quad
p_i=c_{\mathrm{P-A}}(i),\quad c_{\mathrm{Comp}}(i)=1-p_i
=\sum_{\tau\text{ composite}}c_\tau(i).
\]

Use the current 13-family projection in this sum. Exact indexed filters provide finer channels.

## 5. ExactGapSignature and its generating functions

For a specified family F, optional owner condition O, and physical interval I, sort its unique selected integers b_1<...<b_K. Define

\[
\Delta_i=b_{i+1}-b_i,\qquad G_i=\Delta_i-1,
\quad \operatorname{ExactGapSignature}(F,O,I)=(G_1,\ldots,G_{K-1}).
\]

For an equally spaced underlying lattice of step lambda, also define V_i=Delta_i/lambda-1, the number of lattice positions strictly between the selected members. Thus lambda=1 gives V=G; lambda=2 gives the odd-lattice interior count.

\[
\boxed{\mathcal G_{F,I}(y)=\sum_{i=1}^{K-1}y^{\Delta_i},\quad
\mathcal H_{F,I}(z)=\sum_{i=1}^{K-1}z^{G_i},\quad
\mathcal V_{F,I}(w)=\sum_{i=1}^{K-1}w^{V_i}.}
\]

Empty and singleton selections have zero gap polynomials. The exact transformations are

\[
\mathcal G_{F,I}(y)=y\mathcal H_{F,I}(y)
=y^{\lambda}\mathcal V_{F,I}(y^{\lambda}).
\]

For K>=2,

\[
\mathcal G(1)=K-1,\quad \mathcal G'(1)=b_K-b_1,\quad
\mathcal H'(1)=b_K-b_1-(K-1).
\]

The start-marked version preserves the original order and anchors:

\[
\boxed{\mathcal O_{F,I}(x,y)=\sum_i x^{b_i}y^{\Delta_i}.}
\]

An unbounded procession retains x as a start-position marker, giving locally finite coefficients. Finite-window gap histograms have both endpoints inside I. Cyclic full-frame gaps use their explicit wraparound endpoint separately.

## 6. Primes, composites, and individual species in one formula

On a complete lattice n_i=n_0+lambda*i, put f_i=[F(n_i)]. The consecutive-member selector gives

\[
\boxed{\mathcal G_{F,I}(y)=\sum_{i<j}f_i f_j
\prod_{i<k<j}(1-f_k)\,y^{\lambda(j-i)}.}
\]

This is the same function as sorting the selected members and subtracting neighbors.

| Selected family F | Result |
|---|---|
| Prime / P-A | Consecutive prime-gap generator |
| Composite union | Consecutive composite-gap generator |
| One of the 12 composite global families | Within-species gap generator |
| One indexed (k,j,ell,s;B) population | Fully refined species-gap generator |
| rho_A=m or rho_B=m | Pseudo-rank gap generator |
| Any preceding filter intersected with LPF=q or GPF=q | Owner-conditioned gap generator |

On the full integer lattice, consecutive composite distances lie in {1,2}; every even integer >=4 supplies the spacing bound. On the odd lattice, consecutive odd composite distances lie in {2,4,6}; odd multiples of 3 from 9 onward supply the bound, and 9 -> 15 realizes 6. These are elementary arithmetic consequences for the complete composite selection.

## 7. Existing prime-gap and composite-run functions

For consecutive odd primes p<q with both endpoints in I,

\[
\boxed{G_{P,I}(y)=\sum y^{q-p},\qquad
Z_I(w)=\sum w^{(q-p)/2-1}.}
\]

The second exponent is the number of odd composites between the prime endpoints. Exactly

\[
\boxed{G_{P,I}(y)=y^2 Z_I(y^2).}
\]

The full integer-interior function is H_(P,I)(z)=sum z^(q-p-1), and G_(P,I)(y)=y H_(P,I)(y). The pair 2,3 uses the full integer convention; the odd-lattice relation applies to odd prime endpoints.

Resolve each prime-gap interior by its actual species:

\[
\boxed{\mathcal K_I(y;\mathbf u)=
\sum_{\substack{p<q\text{ consecutive odd primes}\\p,q\in I}}
y^{q-p}\prod_{\substack{p<n<q\\n\text{ odd}}}u_{\tau(n)}.}
\]

Then K_I(y;1)=G_(P,I)(y) and K_I(1;u_tau=w for every composite species)=Z_I(w). A coefficient y^g product u_tau^(a_tau) counts prime gaps of length g with that exact species composition; sum a_tau=g/2-1. Indexed RSC markers refine the interior composition further. The physical position ledger retains the order of the interior species.

## 8. Directed transitions and all-pairs spacing

For selections F and G on a complete lattice, the first G strictly after each F has generator

\[
\boxed{\mathcal T_{F\to G,I}(y)=\sum_{i<j}f_i g_j
\prod_{i<k<j}(1-g_k)\,y^{\lambda(j-i)}.}
\]

Only starting points with a later G inside I contribute. Setting F=G returns the consecutive within-family function. This covers species -> species, species -> prime, prime -> species, composite -> prime, and prime -> composite. Each product tests the target family G, preserving the directed next-target convention.

For every positive distance d, the complete endpoint-pair count is

\[
\boxed{A_{F\to G,I}(d)=[x^d]\,G_I(x)F_I(x^{-1}).}
\]

This Laurent-product coefficient counts all selected endpoint pairs at distance d. T records the first target; A records every pair.

## 9. Per-species fixed-source gap formulas

Fix B_0>=1, an exponent e>=1, and a physically eligible increasing prime list q_i with q_i not dividing B_0. For n_i=B_0 q_i^e,

\[
\boxed{\Delta_i=B_0(q_{i+1}^e-q_i^e),\qquad
G_i=B_0(q_{i+1}^e-q_i^e)-1.}
\]

\[
\boxed{\mathcal G_{B_0,e,I}(y)=\sum_i y^{B_0(q_{i+1}^e-q_i^e)},\quad
\mathcal H_{B_0,e,I}(z)=\sum_i z^{B_0(q_{i+1}^e-q_i^e)-1}.}
\]

| Exact species procession | B_0 | Varying exponent e |
|---|---|---|
| P-1 | 1 | 1 |
| Pure P-k | Product of k-1 fixed distinct exponent-one primes | 1 |
| SQ-A | 1 | 2 |
| SQ-B at a fixed depth b>=2 | 1 | 2b |
| SQ/SQ | Fixed product of at least one positive even-exponent source | 2b, b>=1 |
| C-A | 1 | 3 |
| Shared SQ-A/C-A | 1 | 5 |
| Shared SQ-B/C-A at fixed b>=2 | 1 | 2b+3 |
| C/C | Fixed product of at least one odd-exponent >=3 source | 2b+3, b>=0 |
| P/SQ | Fixed product containing an even-exponent source and only P/SQ roles | 1 |
| P/C | Fixed product containing a cube-bearing source and only P/C roles | 1 |
| SQ/C | Fixed product containing cube-bearing sources and only SQ/C roles | 2b, b>=1 |
| P/SQ/C | Fixed product containing both an independent even source and a cube-bearing source | 1 |

Fixed source roles, source exclusions, LPF/GPF restrictions, and product-window conditions are retained. For a full global family, merge all its source processions by unique integer and physical order, then compute its consecutive gaps.

Writing d_i=q_(i+1)-q_i gives

\[
\Delta_i=B_0d_i\sum_{h=0}^{e-1}q_{i+1}^{e-1-h}q_i^h.
\]

For e=1, G_(B_0,1)(y)=G_(eligible primes)(y^(B_0)). For e=2 the step is B_0 d_i(q_i+q_(i+1)); for e=3 it is B_0 d_i(q_i^2+q_i q_(i+1)+q_(i+1)^2).

## 10. Closed gap formulas for whole-square pseudo primes

Under Model B, the square-only compressed population consists of n=m^2 with integer m>1. On the full integer population,

\[
\Delta_m=(m+1)^2-m^2=2m+1,\quad
\boxed{\mathcal G_{\mathrm{pseudoSQ}}(y)=\frac{y^5}{1-y^2},\quad
\mathcal H_{\mathrm{pseudoSQ}}(z)=\frac{z^4}{1-z^2}.}
\]

On odd coordinates, m runs over odd integers >=3:

\[
\Delta_m=(m+2)^2-m^2=4m+4,\quad
\boxed{\mathcal G_{\mathrm{pseudoSQ,odd}}(y)=\frac{y^{16}}{1-y^8},\quad
\mathcal H_{\mathrm{pseudoSQ,odd}}(z)=\frac{z^{15}}{1-z^8},\quad
\mathcal V_{\mathrm{pseudoSQ,odd}}(w)=\frac{w^7}{1-w^4}.}
\]

Finite windows keep only terms whose two square endpoints lie in I. These square-only processions are a component of Model B rank one, whose complete population also includes ordinary primes.

## 11. Existing arithmetic next-prime generator and power gaps

Let p_n be the current prime and retain every generated prime ell<=p_n. For 1<=d<p_n,

\[
B_\ell(p_n,d)=\left\lfloor\frac{p_n+d}{\ell}\right\rfloor
-\left\lfloor\frac{p_n+d-1}{\ell}\right\rfloor,\quad
S_n(d)=\prod_{\ell\le p_n\text{ prime}}(1-B_\ell(p_n,d)),
\]

\[
J_n(d)=S_n(d)\prod_{j=1}^{d-1}(1-S_n(j)).
\]

The first survivor is the next prime, so

\[
\boxed{\Gamma_n(y)=\sum_{d=1}^{p_n-1}J_n(d)y^d=y^{p_{n+1}-p_n},\quad
\mathcal N_n(x)=\sum_d J_n(d)x^{p_n+d}=x^{p_{n+1}}.}
\]

The same selector yields each next pure-power step:

\[
\boxed{\Gamma_n^{(e)}(y)=\sum_d J_n(d)
y^{(p_n+d)^e-p_n^e}=y^{p_{n+1}^e-p_n^e}.}
\]

The previously recorded source-position generator is Q_n^(e)(x)=x^(p_(n+1)^e). The Gamma formula is its exact gap extension. The next-prime existence in this interval follows from Bertrand's theorem; the pulse product recognizes its first position.

## 12. GPF shell construction, wave coordinates, and gap coalescence

For consecutive source primes p<q, let Phi_(p,U) sum integers <=U whose GPF is <=p, including the unit. With actual source marker eta_(q,e),

\[
\boxed{\Phi_{q,U}(x)=\Phi_{p,U}(x)
+\sum_{\substack{e\ge1\\q^e\le U}}\eta_{q,e}
\Phi_{p,\lfloor U/q^e\rfloor}(x^{q^e}).}
\]

This constructs new GPF-q members with their exact physical positions. Species and gap selections follow from the merged positions.

For anchor A>0, n=tA+r with 0<=r<A. Two positions satisfy

\[
\boxed{\Delta=A\Delta t+\Delta r,\qquad G=A\Delta t+\Delta r-1.}
\]

For an external prime p not dividing A, the raw p^e divisor pulse has wave phase t=-r A^(-1) mod p^e. In general its compatible return period is p^e/gcd(A,p^e). Exact exponent selectors are V_(p,e)=[p^e|n]-[p^(e+1)|n]; the canonical source marks follow from these selectors.

The existing primorial prefix recurrence, for W a primorial and q its next prime, is

\[
\boxed{\mathcal P_{qW}(x)=\mathcal P_W(x)\sum_{j=0}^{q-1}x^{jW}
-\mathcal P_W(x^q).}
\]

Physical composite ownership uses proper divisors, retaining the prime-self endpoint separately. Species are attached to the physical positions. When a strike removes interior selected points, neighboring steps d_1,...,d_m coalesce to D=sum d_i. The corresponding histogram update is

\[
\boxed{\mathcal G_{\mathrm{new}}(y)=\mathcal G_{\mathrm{old}}(y)
-\sum_{i=1}^m y^{d_i}+y^{\sum_i d_i}.}
\]

Apply this identity within the same anchored span; entering/exiting points and boundary changes use their own updates. Cyclic full-frame replication repeats the old gap list q times before the new strikes are applied.

The gap polynomial also supplies the quadratic energy used in the Burau gap machinery:

\[
\boxed{\mathcal E=\sum_i d_i^2=\mathcal G''(1)+\mathcal G'(1).}
\]

Coalescence changes energy by 2 sum_(i<j) d_i d_j. The signed local crossing operator at parameter t=1 is (a,b,c)->(a+b,-b,b+c); physical gap statistics use the re-sorted, physically selected positions after the labelled crossing and strike updates.

## 13. Exact interval bounds and interpretation

For a nonempty finite gap list, its maximum physical step is deg_y G and its maximum open integer gap is deg_z H. Telescoping gives sum Delta_i=b_K-b_1, and max Delta_i^2 <= E. These identities apply to the displayed complete selection and physical window.

For a fixed odd-prime source progression B_0 q_i^e with q_i>=q_min>=3, successive steps are at least

\[
\delta_{\min}=B_0\bigl((q_{\min}+2)^e-q_{\min}^e\bigr).
\]

Its population in [L,U] is at most 1+floor((U-L)/delta_min), with zero used when its exact source/product conditions admit no member. Exact root lists, coefficient extraction, and product clipping retain tighter available counts.

The arithmetic identities hold for every admitted finite selection. Infinite position-marked series retain the exact construction at every finite horizon. Source-specific gap bounds, whole-family gaps, and prime/composite gap statistics all use their stated member selection.

## 14. Provenance and validation

Existing sources:

- [Indexed RSC definitions](https://chatgpt.com/library?file_id=libfile_2e9224255cd88191a97561c3953ac373&account_id=personal): canonical local exponents, shared-source indices, and current family projection.
- [13 species and their generating functions](https://chatgpt.com/library?file_id=libfile_194f4954df8c819189af65475efac208&account_id=personal): the exact 13 Dirichlet functions, physical MUR species polynomials, and prime-gap/odd-interior convention.
- [LPF/GPF ExactSignature and ExactGapSignature v2](https://chatgpt.com/library?file_id=libfile_1b4a3402d0a08191956afb5cc428871f&account_id=personal): selected processions, open-interior gaps, per-species fixed-source formulas, directed next-family convention, and wave displacement.
- [WaveGenerator.MD](https://chatgpt.com/library?file_id=libfile_e7fdbd4ff7bc819198bb7ed3d9dd5bf2&account_id=personal): the original arithmetic next-prime selector, prime-power positions, and primorial prefix recurrence.
- [Burau/PrefixCoset v4 implementation](https://chatgpt.com/library?file_id=libfile_425e0a1120908191b2439db9661860f3&account_id=personal), local_prime_gap_generating_functions, lines 291-312: physical species polynomials, prime-gap histogram, odd composite-run histogram, and both-endpoints-in-window rule.
- [Burau species function inventory v4](https://chatgpt.com/library?file_id=libfile_7e41da6cb01c819183767e87e4ee9a2c&account_id=personal): current 13 labels and generator interfaces.
- [Prime-gap exact species data](https://chatgpt.com/library?file_id=libfile_8b864cade9d081919f92fe690a151659&account_id=personal): whole-square Model B rank definition.
- [Burau gap exclusion derivation](https://chatgpt.com/library?file_id=libfile_8277d82b9204819182dd287fc1a21835&account_id=personal): physically labelled step transport, anchored gap comparisons, and quadratic coalescence energy.

Algebraic consolidation in this reference: the unified marked indexed generator; the two pseudo-rank generating functions; general consecutive-member and directed first-target selector polynomials; species-resolved prime-gap composition; rational whole-square pseudo-gap functions; the next-prime power-gap selector; and derivative expressions for gap statistics. Their derivations use the displayed source definitions and elementary coefficient/indicator identities. This reference records mathematical formulas and source implementation coverage; Lean acceptance remains attached to the named source declarations.

Validation performed for this reference: all checks passed using exact integer arithmetic. Windows were [3,301], [9,99], [101,199], [113,127], [9,9], and [3,7], on complete odd lattices. The checks covered 132 within-family selections; 480 directed-transition and all-pairs filter combinations; six prime-gap/composite-run reconciliations; 516 per-integer pseudo-rank identities; 200 whole-square pseudo transitions; 616 fixed-source power steps using eligible prime roots below 100, bases 1,9,27,45, and exponents 1 through 7; and 25 arithmetic next-prime stages through current prime 97. Full-lattice composite spacing was additionally checked from 4 through 1,000. These are finite verification ranges for the displayed algebraic identities.
