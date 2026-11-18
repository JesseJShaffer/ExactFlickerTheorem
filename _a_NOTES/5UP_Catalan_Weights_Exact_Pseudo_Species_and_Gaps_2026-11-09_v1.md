# 5UP — Catalan Weight Calculations for Exact Species, Pseudo-Exact Species, and Gaps

Date: 2026-11-09. Version: 1.0.

Companion to [Exact, Pseudo Species and Gap Generating Functions](https://chatgpt.com/library?file_id=libfile_99959cc0e2fc819182918efa3fca0201&account_id=personal).

The exact formulas below apply to the displayed integer populations and physical windows. Infinite species contributions are absolutely convergent. Decimal columns are rounded numerical evaluations of the exact formulas.

## 1. The Catalan coefficient and RSC weight

Define

\[
\chi_4(n)=\begin{cases}0,&n\equiv0,2\pmod4,\\1,&n\equiv1\pmod4,\\-1,&n\equiv3\pmod4,\end{cases}
\qquad c(n)=\frac{\chi_4(n)}{n^2}.
\]

Catalan's constant is

\[
\boxed{G=\beta(2)=\sum_{n\ge1}c(n)
=1-\frac1{3^2}+\frac1{5^2}-\frac1{7^2}+\cdots.}
\]

For an odd integer with the canonical indexed decomposition n=R S^2 C^3,

\[
\boxed{c(n)=\frac{\chi_4(RC)}{R^2S^4C^6}.}
\]

Equivalently, for its actual prime-exponent map,

\[
c(n)=\prod_{p^e\parallel n}\frac{\chi_4(p)^e}{p^{2e}}.
\]

Every even exponent has positive sign; each odd exponent retains its prime's chi_4 sign. A prime congruent to 3 modulo 4 changes the sign precisely when its exponent is odd. Shared SQ/C sources use their normalized total exponent once.

| Example | Exact factorization | Catalan coefficient |
|---|---|---|
| 9 | 3^2 | +1/81 |
| 15 | 3*5 | -1/225 |
| 27 | 3^3 | -1/729 |
| 45 | 3^2*5 | +1/2025 |
| 63 | 3^2*7 | -1/3969 |
| 81 | 3^4 | +1/6561 |
| 225 | 3^2*5^2 | +1/50625 |
| 243 | 3^5, shared SQ/C | -1/59049 |
| 539 | 7^2*11 | -1/290521 |

## 2. The six local weighted species

Put z_p=chi_4(p)/p^2 for odd prime p. The original Dirichlet species formulas become Catalan-weighted formulas by this substitution at sigma=2.

| Local source | Exponents | Total local Catalan weight |
|---|---|---|
| P | 1 | chi_4(p)/p^2 |
| SQ-A | 2 | 1/p^4 |
| SQ-B | 2b, b>=2 | p^(-8)/(1-p^(-4)) = 1/(p^4(p^4-1)) |
| C-A | 3 | chi_4(p)/p^6 |
| Shared SQ-A/C-A | 5 | chi_4(p)/p^10 |
| Shared SQ-B/C-A | 2b+3, b>=2 | chi_4(p)p^(-14)/(1-p^(-4)) = chi_4(p)/(p^10(p^4-1)) |

For the three exclusive source roles, write

\[
\boxed{P_p=\frac{\chi_4(p)}{p^2},\quad
Q_p=\frac1{p^4-1},\quad
C_p=\frac{\chi_4(p)}{p^2(p^4-1)}.}
\]

Let H_X=product_p(1+sum_(T in X) T_p), S_P=sum P_p, S_Q=sum Q_p, S_C=sum C_p. These H functions are the signed weighted versions used throughout this companion.

## 3. All 13 exact global Catalan contributions

Define W_tau=sum_(odd n in tau) c(n). All prime sources in the table are odd.

| Species | Exact signed weight formula | Approximate total |
|---|---|---:|
| P-1 / P-A | S_P | -0.094619892892950158 |
| Pure P-k, k>=2 / P-B | H_P-1-S_P | -0.002664599677476374 |
| SQ-A | sum_p p^(-4) | +0.014493139764246845 |
| SQ-B | sum_p 1/(p^4(p^4-1)) | +0.000157064739101895 |
| SQ/SQ | H_Q-1-S_Q | +0.000027827100843315 |
| C-A | sum_p chi_4(p)/p^6 | -0.001316584923306965 |
| Shared SQ-A/C-A | sum_p chi_4(p)/p^10 | -0.000016836258931950 |
| Shared SQ-B/C-A | sum_p chi_4(p)/(p^10(p^4-1)) | -0.000000211525972472 |
| C/C | H_C-1-S_C | -0.000000077308193917 |
| P/SQ | H_PQ-H_P-H_Q+1 | -0.000062592018115317 |
| P/C | H_PC-H_P-H_C+1 | -0.000029368147918736 |
| SQ/C | H_QC-H_Q-H_C+1 | -0.000002277124645582 |
| P/SQ/C | H_PQC-H_PQ-H_PC-H_QC+H_P+H_Q+H_C-1 | +0.000000002450538431 |

The unit contributes exactly 1. The reconciliation is

\[
\boxed{1+\sum_{\tau\in13}W_\tau=G.}
\]

Computed value:

\[
G\approx 0.9159655941772190150546035149323841107741.
\]

The signed prime contribution is W_PA. The signed composite contribution is G-1-W_PA. These weights are sums over the actual species populations; the species population counts remain the integer counts in the companion reference.

Useful exact Euler-product checks are

\[
Z_{\mathrm{odd}}(s)=(1-2^{-s})\zeta(s),\qquad
H_P=\frac{\beta(2)}{Z_{\mathrm{odd}}(4)},\quad
H_Q=Z_{\mathrm{odd}}(4),\quad
H_{QC}=\frac{Z_{\mathrm{odd}}(4)\beta(6)}{Z_{\mathrm{odd}}(12)},\quad
H_{PQC}=\beta(2).
\]

In particular, Z_odd(4)=pi^4/96.

## 4. Pure P-k and indexed RSC weighted coefficients

The pure P-k Catalan contribution is

\[
\boxed{E_k=[r^k]\prod_{p>2}(1+r\chi_4(p)/p^2).}
\]

Writing A_m=sum_(p>2)(chi_4(p)/p^2)^m gives

\[
E_0=1,\qquad kE_k=\sum_{m=1}^k(-1)^{m-1}A_m E_{k-m}.
\]

For example,

\[
E_2=\frac12\left(\left(\sum_p\frac{\chi_4(p)}{p^2}\right)^2
-\sum_p\frac1{p^4}\right).
\]

| k | Pure P-k Catalan contribution E_k |
|---:|---:|
| 1 | -0.094619892892950158 |
| 2 | -0.002770107816586743 |
| 3 | +0.000105620571258663 |
| 4 | -0.000000106622370504 |
| 5 | -0.000000005815537394 |
| 6 | +0.000000000005697104 |

Historical P-B is sum_(k>=2) E_k. The semiprime comparison weight is E_2+W_SQ-A.

The complete weighted indexed RSC generator is

\[
\boxed{\mathcal C(u,v,w,h,a)=\prod_{p>2}\left(
1+u\frac{\chi_4(p)}{p^2}
+v\frac{a/p^4}{1-a/p^4}
+w\frac{\chi_4(p)}{p^6}
+vwh\frac{a\chi_4(p)/p^{10}}{1-a/p^4}
\right).}
\]

The coefficient [u^k v^j w^ell h^s a^B] is the signed Catalan mass of precisely that indexed class. Setting all markers to 1 gives G. Actual-source markers and LPF/GPF restrictions can be retained in the same coefficients.

## 5. Positive, negative, and absolute mass

For each species define

\[
A_\tau=\sum_{n\in\tau}\frac1{n^2},\quad
W_\tau^+=\sum_{\substack{n\in\tau\\n\equiv1(4)}}\frac1{n^2},\quad
W_\tau^-=\sum_{\substack{n\in\tau\\n\equiv3(4)}}\frac1{n^2}.
\]

Then

\[
\boxed{W_\tau=W_\tau^+-W_\tau^-,\quad
A_\tau=W_\tau^++W_\tau^-,\quad
W_\tau^\pm=\frac{A_\tau\pm W_\tau}{2}.}
\]

Compute A_tau using the same 13 formulas with positive local parameters P_p=1/p^2, Q_p=1/(p^4-1), C_p=1/(p^2(p^4-1)).

| Species | Absolute mass A_tau | Positive mass W_tau^+ | Negative mass W_tau^- |
|---|---:|---:|---:|
| P-1 / P-A | 0.202247420041065499 | 0.053813763574057670 | 0.148433656467007828 |
| Pure P-k, k>=2 / P-B | 0.013606783666987759 | 0.005471091994755693 | 0.008135691672232066 |
| SQ-A | 0.014493139764246845 | 0.014493139764246845 | 0.000000000000000000 |
| SQ-B | 0.000157064739101895 | 0.000157064739101895 | 0.000000000000000000 |
| SQ/SQ | 0.000027827100843315 | 0.000027827100843315 | 0.000000000000000000 |
| C-A | 0.001445086850636513 | 0.000064250963664774 | 0.001380835886971739 |
| Shared SQ-A/C-A | 0.000017041074436980 | 0.000000102407752515 | 0.000016938666684465 |
| Shared SQ-B/C-A | 0.000000211854178120 | 0.000000000164102824 | 0.000000211690075296 |
| C/C | 0.000000102622579953 | 0.000000012657193018 | 0.000000089965386935 |
| P/SQ | 0.001558104685992648 | 0.000747756333938665 | 0.000810348352053983 |
| P/C | 0.000143577421819447 | 0.000057104636950355 | 0.000086472784869091 |
| SQ/C | 0.000003958181242308 | 0.000000840528298363 | 0.000003117652943945 |
| P/SQ/C | 0.000000232133038547 | 0.000000117291788489 | 0.000000114841250058 |

The total absolute mass, including the unit, is Z_odd(2)=pi^2/8. These separate sign channels support exact signed reconciliation and positive upper bounds.

## 6. Pseudo-exact Catalan weights

Retain the recorded ranks rho_A=k+B+2ell and rho_B=k+ell+[B+ell>0]. With z_p=chi_4(p)/p^2,

\[
\boxed{\widetilde{\mathcal C}_A(r)=\prod_{p>2}\frac{1+rz_p}{1-r/p^4}.}
\]

For Model B, put E(r)=product_(p>2)(1+r z_p) and Z_4=Z_odd(4). Then

\[
\boxed{\widetilde{\mathcal C}_B(r)=E(r)\bigl(1+r(Z_4-1)\bigr).}
\]

Both functions evaluate to G at r=1; r=0 selects the unit. For m>=1,

\[
\boxed{[r^m]\widetilde{\mathcal C}_B=E_m+(Z_4-1)E_{m-1}.}
\]

Model A's remaining factor product_(p>2)(1-r/p^4)^(-1) has complete homogeneous coefficients h_m satisfying m h_m=sum_(i=1)^m A_(2i) h_(m-i), h_0=1. Thus [r^m] C_A=sum_(i=0)^m E_i h_(m-i).

| Pseudo rank | Model A Catalan contribution | Model B Catalan contribution |
|---:|---:|---:|
| 1 | -0.080126753128703313 | -0.079941861288758103 |
| 2 | -0.003958843915390424 | -0.004158941594854732 |
| 3 | +0.000050455455670390 | +0.000064960841179784 |
| 4 | +0.000000732362393423 | +0.000001443679712484 |
| 5 | +0.000000003367759419 | -0.000000007380543918 |
| 6 | +0.000000000034997567 | -0.000000000079663538 |

The whole-square pseudo component, n=T^2 with odd T>=3, has positive total

\[
\boxed{W_{\mathrm{pseudoSQ}}=Z_4-1=\frac{\pi^4}{96}-1
\approx 0.014678031604192054546253.}
\]

Its exact 13-species decomposition is

\[
\boxed{W_{\mathrm{pseudoSQ}}=W_{\mathrm{SQ-A}}+W_{\mathrm{SQ-B}}+W_{\mathrm{SQ/SQ}}.}
\]

The Model A rank-one total is W_PA+W_SQ-A. The Model B rank-one total is W_PA+W_pseudoSQ. Per-species pseudo contributions are obtained by weighting each indexed coefficient by r^(rho_A) or r^(rho_B), with each underlying integer present once.

## 7. Weighted physical position and gap generators

For a family F in a physical interval I,

\[
\boxed{C_{F,I}(x)=\sum_{n\in F\cap I}c(n)x^n.}
\]

If its selected positions are b_1<...<b_K, define the left-endpoint Catalan gap generator

\[
\boxed{\mathcal G^C_{F,I}(y)=\sum_{i=1}^{K-1}c(b_i)y^{b_{i+1}-b_i}.}
\]

Its ExactGapSignature version is

\[
\mathcal H^C_{F,I}(z)=\sum_i c(b_i)z^{b_{i+1}-b_i-1},\qquad
\mathcal G^C_{F,I}(y)=y\mathcal H^C_{F,I}(y).
\]

For K>=1 the once-per-integer reconciliation is

\[
\boxed{C_{F,I}(1)=\mathcal G^C_{F,I}(1)+c(b_K).}
\]

The right-endpoint generator uses c(b_(i+1)); its reconciliation adds c(b_1). The paired-endpoint event generator uses c(b_i)+c(b_(i+1)). All three retain their specified endpoint convention. A start marker x^(b_i) retains each absolute event position.

This applies to primes, the composite union, every exact species, every indexed class, either pseudo-rank, and owner-conditioned populations.

## 8. Exact worked gap calculations

| Procession | Endpoints | Physical distance | Open integer gap | Left Catalan weight | Right Catalan weight |
|---|---|---:|---:|---|---|
| Prime | 7 -> 11 | 4 | 3 | -1/49 | -1/121 |
| Prime | 11 -> 13 | 2 | 1 | -1/121 | 1/169 |
| Composite | 9 -> 15 | 6 | 5 | 1/81 | -1/225 |
| SQ-A | 9 -> 25 | 16 | 15 | 1/81 | 1/625 |
| SQ-A | 25 -> 49 | 24 | 23 | 1/625 | 1/2401 |
| SQ-A | 49 -> 121 | 72 | 71 | 1/2401 | 1/14641 |
| P/SQ | 45 -> 63 | 18 | 17 | 1/2025 | -1/3969 |
| P/SQ | 63 -> 99 | 36 | 35 | -1/3969 | -1/9801 |

For the SQ-A positions 9,25,49,121, the weighted physical-gap polynomial is

\[
\boxed{\mathcal G^C_{\mathrm{SQ-A}}(y)=
\frac{y^{16}}{81}+\frac{y^{24}}{625}+\frac{y^{72}}{2401}.}
\]

Its weighted open-interior polynomial has exponents 15,23,71 with the same respective coefficients. The four-point species mass is this polynomial evaluated at 1, plus 1/14641 for the final position 121.

For the P/SQ procession 45,63,99,

\[
\boxed{\mathcal G^C_{\mathrm{P/SQ}}(y)=
\frac{y^{18}}{2025}-\frac{y^{36}}{3969},\qquad
C_{\{45,63,99\}}(1)=\frac1{2025}-\frac1{3969}-\frac1{9801}.}
\]

The prime gap 7 -> 11 has endpoint sum -1/49-1/121=-170/5929 and odd-interior composite weight c(9)=1/81. The consecutive-composite gap 9 -> 15 has endpoint sum 1/81-1/225=16/2025 and odd-interior prime weight c(11)+c(13)=-48/20449.

## 9. Species-resolved Catalan mass inside prime gaps

For each composite species tau, define

\[
\boxed{J_{\tau,I}(y)=\sum_{\substack{p<q\text{ consecutive odd primes}\\p,q\in I}}
y^{q-p}\sum_{\substack{p<n<q\\n\in\tau}}c(n).}
\]

Summing J_tau gives the signed interior-composite weight associated with each prime-gap length.

The original composition generator can retain both species composition and additive Catalan mass by introducing epsilon:

\[
\boxed{\mathcal K^C_I(y;\mathbf u,\mathbf v,\epsilon)=
\sum_{p<q}y^{q-p}\prod_{\substack{p<n<q\\n\text{ odd}}}
u_{\tau(n)}\bigl(1+\epsilon v_{\tau(n)}c(n)\bigr).}
\]

At epsilon=0 this is the earlier species-composition gap generator. Extracting [epsilon v_tau] and setting every u marker to 1 gives J_tau. This first-order coefficient sums the original Catalan contributions inside the gap.

For the infinite procession of odd primes beginning at 3, the half-open blocks [p_i,p_(i+1)) partition all odd integers >=3. Absolute convergence gives the exact reconstruction

\[
\boxed{G=1+\sum_i\left(c(p_i)+
\sum_{\substack{p_i<n<p_{i+1}\\n\text{ odd}}}c(n)\right).}
\]

For a finite consecutive-prime span [p_1,p_K], the corresponding formula adds the final endpoint c(p_K). Physical prefixes and suffixes outside that span retain their own terms.

## 10. Directed species transitions and endpoint correlations

On a complete lattice n_i=n_0+lambda*i, let f_i=[F(n_i)] and g_i=[G(n_i)]. The left-weighted first-target generator is

\[
\boxed{T^C_{F\to G,I}(y)=\sum_{i<j}c(n_i)f_i g_j
\prod_{i<k<j}(1-g_k)\,y^{\lambda(j-i)}.}
\]

Replace c(n_i) by c(n_j) for the right-weighted convention, or by c(n_i)+c(n_j) for the paired-endpoint event weight.

For all-pairs distances, the coefficient [x^d] G_I(x) C_(F,I)(x^(-1)) is the sum of left endpoint weights over F->G pairs at distance d. The coefficient [x^d] C_(G,I)(x) C_(F,I)(x^(-1)) is their product-weight correlation. These functions retain the endpoint convention in their coefficients.

## 11. Fixed-source and pseudo-square weighted gaps

For the eligible procession B_0 q_i^e,

\[
\boxed{c(B_0q_i^e)=c(B_0)\frac{\chi_4(q_i)^e}{q_i^{2e}},\quad
\mathcal G^C_{B_0,e}(y)=c(B_0)\sum_i
\frac{\chi_4(q_i)^e}{q_i^{2e}}
y^{B_0(q_{i+1}^e-q_i^e)}.}
\]

For pure SQ-A this is sum_(p<q consecutive odd primes) y^(q^2-p^2)/p^4. For pure C-A the coefficient is chi_4(p)/p^6. For shared fifth powers it is chi_4(p)/p^10. The same fixed-source formula supplies every exponent role listed in the companion reference.

For the whole-square odd pseudo procession n=m^2 with m=3,5,7,...,

\[
\boxed{\mathcal G^C_{\mathrm{pseudoSQ,odd}}(y)=
\sum_{\substack{m\ge3\\m\text{ odd}}}\frac{y^{4m+4}}{m^4}
=\frac{y^{16}}{16}\operatorname{LerchPhi}(y^8,4,3/2).}
\]

Here LerchPhi(z,s,a)=sum_(r>=0) z^r/(r+a)^s. At y=1 this is pi^4/96-1. Finite windows retain the terms whose two square endpoints lie in the physical interval.

If a separate diagnostic evaluates the gap length itself by c(d), label that choice explicitly. For two odd endpoints the physical distance d is even and c(d)=0; its open-integer interior length d-1 is odd and has c(d-1)=(-1)^(d/2-1)/(d-1)^2. The endpoint-weighted functions above retain the original Catalan position coefficients.

## 12. Mirrored MUR pair weights

For E=2M and odd endpoints a<b with a+b=E,

\[
\chi_4(b)=(-1)^{M-1}\chi_4(a).
\]

Therefore

\[
\boxed{c(a)+c(b)=\chi_4(a)
\left(\frac1{a^2}+(-1)^{M-1}\frac1{b^2}\right),\quad
c(a)c(b)=\frac{(-1)^{M-1}}{a^2b^2}.}
\]

| Pair | Endpoint sum | Endpoint product |
|---|---|---|
| 7+23=30 | -578/25921 | +1/25921 |
| 5+23=28 | +504/13225 | -1/13225 |

Species and owner indicators can be multiplied into these exact pair weights. For a<b, the bracket for E congruent to 0 modulo 4 is 1/a^2-1/b^2>0; for E congruent to 2 modulo 4 it is 1/a^2+1/b^2>0.

## 13. Weighted source-stage and wave updates

The weighted GPF shell recurrence is

\[
\boxed{C_{q,U}(x)=C_{p,U}(x)+\sum_{\substack{e\ge1\\q^e\le U}}
\frac{\chi_4(q)^e}{q^{2e}}\eta_{q,e}
C_{p,\lfloor U/q^e\rfloor}(x^{q^e}).}
\]

This follows from c(q^e m)=c(q^e)c(m) for the existing source-stage construction.

For the arithmetic next-prime selector J_n(d), the weighted new pure-power position is

\[
\boxed{Q^C_{n,e}(x)=\sum_d J_n(d)
\frac{\chi_4(p_n+d)^e}{(p_n+d)^{2e}}
x^{(p_n+d)^e}.}
\]

For a primorial W and its next prime q, let C_W(x)=sum_(1<=a<W,gcd(a,W)=1)c(a)x^a. The exact weighted physical prefix update is

\[
\boxed{C_{qW}(x)=\sum_{\substack{1\le a<W\\\gcd(a,W)=1}}
\sum_{j=0}^{q-1}\frac{\chi_4(a+jW)}{(a+jW)^2}x^{a+jW}
-\frac{\chi_4(q)}{q^2}C_W(x^q).}
\]

Since W is 2 modulo 4, chi_4(a+jW)=(-1)^j chi_4(a). The denominator remains the square of the actual physical position in every wave copy.

## 14. Weighted gap transport and upper bounds

For a source procession with positions a_0<...<a_m, removing the interior selected members replaces their left-weighted gap terms by

\[
\sum_{r=0}^{m-1}c(a_r)y^{a_{r+1}-a_r}
\quad\longmapsto\quad c(a_0)y^{a_m-a_0}.
\]

The removed position weights are recorded in the strike/species ledger. This preserves the once-per-integer weight accounting for the new selected family.

The signed Catalan gap moment is

\[
\mathcal E_C=(\mathcal G^C)''(1)+(\mathcal G^C)'(1)
=\sum_i c(b_i)\Delta_i^2.
\]

Using |c(b_i)| gives the positive absolute moment. Source labels, wave locations, and physical clipping remain attached to the gap events.

For a clipped species count with an accepted upper quota U_tau(I), L>=1, and I=[L,U],

\[
\boxed{|W_\tau(I)|\le A_\tau(I)\le\frac{U_\tau(I)}{L^2}.}
\]

Actual sorted source positions give the exact sum of 1/n^2. If a proved progression has first member at least a and spacing at least delta, a quota K additionally gives A_tau(I)<=sum_(r=0)^(K-1)1/(a+r delta)^2. Exact root/product lists and matched physical windows retain their available sharper calculations.

For example, the clipped SQ-A mass is exactly sum_(p prime, L<=p^2<=U)1/p^4. Its beyond-root-cutoff tail for integer P>=2 is bounded by sum_(m>P)m^(-4)<=1/(3P^3).

## 15. Numerical derivation and checks

The 13 global signed and absolute contributions were evaluated with 100 decimal digits of working precision. For A_m=sum_(p odd) z_p^m, character prime-zeta inversion gives

\[
A_m=\sum_{r\ge1}\frac{\mu(r)}r\log L(2mr,\chi_4^{mr}),
\]

where L(s,chi_4^k)=beta(s) for odd k and Z_odd(s) for even k. Substituting the positive local weight uses Z_odd in every term. The inversion follows by expanding the logarithm and applying sum_(d|n)mu(d)=[n=1].

For each source-role subset X, write log(1+sum_(T in X)T(z))=sum_(m>=1)b_m z^m. Then log H_X=sum b_m A_m. The calculation used degree 80. On |z|=1/3, the local nonunit series has modulus at most 1/2, giving |b_m|<=log(2)3^m. Summing the omitted terms over prime sources bounds the log-series truncation by 6 log(2)3^(-80), less than 3e-38. Character inversion tails were truncated below the precision needed for the displayed 18 decimal places.

Beta and zeta values were evaluated by Euler-Maclaurin summation with 80 initial Hurwitz terms and 32 Bernoulli corrections. An independent 300-step Euler transform of the defining Catalan alternating series agreed with beta(2) to more than 80 decimal places. The Euler-product identities in Section 3 agreed to more than 35 decimal places.

A separate least-prime-factor enumeration classified every odd integer from 3 through 99,999 and directly accumulated its signed Catalan coefficient in the 13 families. For each family the discrepancy from its infinite value lay within the uniform absolute omitted-integer bound 1/199998. Exact rational examples, square-source identities, pseudo rank-one identities, and the total 1+sum W_tau=G were also checked.

Source grounding: the attached consolidated reference supplies the species and gap selections. The existing [WaveGenerator.MD](https://chatgpt.com/library?file_id=libfile_e7fdbd4ff7bc819198bb7ed3d9dd5bf2&account_id=personal) supplies chi_4(n)/n^2 position weights, the prime-square Catalan series, the next-prime selector, and the weighted primorial-wave recurrence. The indexed and pseudo formulas here follow by the displayed coefficient substitutions and rank projections. Global numerical values and the explicit weighted gap examples were calculated for this companion.
