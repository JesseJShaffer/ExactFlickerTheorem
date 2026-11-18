# 5UP — Fibonacci Gear Equations for Exact Species, Gaps, and Catalan Weights

Date: 2026-11-09. Version: 1.0.

Companions: [Exact/Pseudo Species and Gap Generating Functions](https://chatgpt.com/library?file_id=libfile_99959cc0e2fc819182918efa3fca0201&account_id=personal) and [Catalan Weight Calculations](https://chatgpt.com/library?file_id=libfile_37cb940676708191a82ba4a5bde21254&account_id=personal).

The first, square, cube, and higher Fibonacci power gears transport numerical coordinates. Prime-power timing chains record divisibility and carries at those coordinates. Actual valuation selectors supply the exact species. The equations below keep these linked coordinates explicit.

## 1. First Fibonacci gear

Use F_0=0, F_1=1, F_(n+2)=F_(n+1)+F_n, and L_n=F_(n-1)+F_(n+1) for n>=1.

\[
\boxed{T(a,b)=(b,a+b),\qquad
Q=\begin{pmatrix}0&1\\1&1\end{pmatrix}.}
\]

For m>=1,

\[
\boxed{T^m(a,b)=
\bigl(F_{m-1}a+F_mb,\ F_ma+F_{m+1}b\bigr).}
\]

In particular,

\[
T^2(a,b)=(a+b,a+2b),\quad
T^3(a,b)=(a+2b,2a+3b),\quad
T^4(a,b)=(2a+3b,3a+5b).
\]

The identities gcd(b,a+b)=gcd(a,b) and det Q=-1 preserve the common-divisor structure. At the seed (F_n,F_(n+1)), these are the actual successive Fibonacci states.

The first timing generating function is

\[
\boxed{S_1(t)=\sum_{n\ge0}F_nt^n=\frac{t}{1-t-t^2}.}
\]

## 2. Second gear: squares and Lucas factorization

Put a=F_n and b=F_(n+1). Then

\[
\boxed{F_{n+2}^2=F_{n+1}^2+F_n^2+2F_nF_{n+1},}
\]

\[
\boxed{F_{n+3}^2+F_n^2=2(F_{n+2}^2+F_{n+1}^2).}
\]

The exact square-state update is

\[
\boxed{
\begin{pmatrix}F_{n+1}^2\\F_{n+1}F_{n+2}\\F_{n+2}^2\end{pmatrix}
=\begin{pmatrix}0&0&1\\0&1&1\\1&2&1\end{pmatrix}
\begin{pmatrix}F_n^2\\F_nF_{n+1}\\F_{n+1}^2\end{pmatrix}.}
\]

The four-step Lucas-square identity in Step170 is

\[
\boxed{F_{n+4}^2-F_n^2
=(a+3b)(3a+3b)=3F_{n+2}L_{n+2}.}
\]

Its scalar recurrence and generating function are

\[
s_{n+3}=2s_{n+2}+2s_{n+1}-s_n,\quad s_n=F_n^2,
\]

\[
\boxed{S_2(t)=\sum_{n\ge0}F_n^2t^n
=\frac{t(1-t)}{1-2t-2t^2+t^3}.}
\]

## 3. Third gear: cubes

\[
\boxed{
\begin{pmatrix}F_{n+1}^3\\F_{n+1}^2F_{n+2}\\F_{n+1}F_{n+2}^2\\F_{n+2}^3\end{pmatrix}
=\begin{pmatrix}
0&0&0&1\\
0&0&1&1\\
0&1&2&1\\
1&3&3&1
\end{pmatrix}
\begin{pmatrix}F_n^3\\F_n^2F_{n+1}\\F_nF_{n+1}^2\\F_{n+1}^3\end{pmatrix}.}
\]

Consequently,

\[
\boxed{F_{n+4}^3=3F_{n+3}^3+6F_{n+2}^3-3F_{n+1}^3-F_n^3,}
\]

\[
\boxed{S_3(t)=\sum_{n\ge0}F_n^3t^n
=\frac{t(1-2t-t^2)}{1-3t-6t^2+3t^3+t^4}.}
\]

## 4. Every higher power gear

For any d>=1, let z_i=a^(d-i)b^i, 0<=i<=d. Under the first gear,

\[
\boxed{z_i'=b^{d-i}(a+b)^i
=\sum_{h=0}^i\binom ih z_{d-i+h}.}
\]

Let A_d be the corresponding integer matrix. Its row i, column j is binom(i,j-d+i) when d-i<=j<=d and 0 otherwise. For Z_d(n)=(F_n^d,F_n^(d-1)F_(n+1),...,F_(n+1)^d)^T,

\[
\boxed{Z_d(n+1)=A_d Z_d(n),\quad
\sum_{n\ge0}Z_d(n)t^n=(I-tA_d)^{-1}Z_d(0).}
\]

The first component is S_d(t). This one formula supplies d=4,5,6,7,... and every indexed square/cube exponent depth.

The power coordinate F_n^d has actual valuations

\[
\boxed{v_q(F_n^d)=d\,v_q(F_n).}
\]

For the fixed-contributor construction Y_n=B_0 F_n^d,

\[
v_q(Y_n)=v_q(B_0)+d\,v_q(F_n).
\]

When the varying root q=F_n is prime and q does not divide B_0, this is the single-source procession B_0 q^d of the species/gap reference. For arbitrary F_n, the displayed valuations determine its normalized RSC species.

| Power coordinate with prime root F_n | Local exact source role |
|---|---|
| F_n | P |
| F_n^2 | SQ-A |
| F_n^(2b), b>=2 | SQ-B |
| F_n^3 | C-A |
| F_n^5 | Shared SQ-A/C-A |
| F_n^(2b+3), b>=2 | Shared SQ-B/C-A |

Mixed global families use these roles together with the fixed contributors in B_0. The actual support and source-sharing record remain attached to every value.

## 5. Prime-power timing chains, exact exponents, and RSC registers

For a positive gear coordinate X_n, define D_(q,0)=1 and, for e>=0,

\[
\boxed{D_{q,e}(n)=[q^e\mid X_n],\quad
V_{q,e}(n)=D_{q,e}(n)-D_{q,e+1}(n)=[v_q(X_n)=e].}
\]

The first, second, and third divisibility chains are D_(q,1), D_(q,2), D_(q,3). Their quotient digits are

\[
Q_i=\lfloor X_n/q^i\rfloor,\quad d_i=Q_i\bmod q,
\]

\[
\boxed{q^e\mid X_n\iff d_0=\cdots=d_{e-1}=0,\qquad
v_q(X_n)=e\iff d_0=\cdots=d_{e-1}=0,\ d_e\ne0.}
\]

The TDM zExp address in the inspected declarations is the quotient X/q; successive quotient digits recover the exact prime valuation. Propagating (F_n,F_(n+1)) modulo q^(e+1) retains the phase and the next digit required by V_(q,e).

For local valuation nu, the canonical RSC triple (rho,alpha,kappa) is (0,0,0) at nu=0, (1,0,0) at nu=1, (0,b,0) at nu=2b, and (0,b,1) at nu=2b+3. The indexed quantities are

\[
k=\sum_q\rho_q,\quad j=\sum_q[\alpha_q>0],\quad
\ell=\sum_q\kappa_q,\quad s=\sum_q[\alpha_q>0]\kappa_q,\quad B=\sum_q\alpha_q.
\]

The pseudo ranks are rho_A=k+B+2ell and rho_B=k+ell+[B+ell>0]. For an even power d>=2 and F_n>1, rho_B(F_n^d)=1 and rho_A(F_n^d)=(d/2)Omega(F_n). The finer exact SQ source count remains omega(F_n).

## 6. Reflected Fibonacci/MUR stream

Fix an odd lower source p_0 and use the positive physical part of

\[
\boxed{M_n=F_n,\quad E_n=2F_n,\quad X_n=2F_n-p_0.}
\]

For n>=2 its retained-source updates are

\[
\boxed{X_{n+1}=X_n+2F_{n-1},\quad
X_{n+2}=X_n+2F_{n+1},\quad
X_{n+3}=X_n+4F_{n+1},\quad
X_{n+4}=X_n+2L_{n+2}.}
\]

It also satisfies X_(n+2)=X_(n+1)+X_n+p_0. Its formal timing generating function is

\[
\boxed{\sum_{n\ge0}X_nt^n=\frac{2t}{1-t-t^2}-\frac{p_0}{1-t}.}
\]

The physical stream begins at a chosen n_0>=2 with X_n>0; remove the initial formal terms below n_0 when forming physical position or weight sums. For the MUR lower-source interpretation, additionally retain p_0<=F_n.

At any modulus m>0, write X_n=mQ_n+phi_n, 0<=phi_n<m. For any displayed nonnegative increment Delta,

\[
\boxed{\phi'= (\phi_n+\Delta)\bmod m,\qquad
Q'=Q_n+\left\lfloor\frac{\phi_n+\Delta}{m}\right\rfloor.}
\]

This is the exact phase-and-carry gear used for each prime-power timing chain.

## 7. Temporal persistence, squareorial returns, and Lucas escape

For odd prime q and e>=1, the two- and three-step raw channel locks are

\[
\boxed{
D_{q,e}(n)D_{q,e}(n+2)=D_{q,e}(n)[q^e\mid F_{n+1}],
}
\]

\[
\boxed{
D_{q,e}(n)D_{q,e}(n+3)=D_{q,e}(n)[q^e\mid F_{n+1}].
}
\]

For one step the corresponding factor is [q^e|F_(n-1)]. These statements use the same retained p_0 at both times. Summing over a fixed retained source set gives the exact intersection counts for its raw strike fibers.

For a squareorial return with q^2 dividing W_sq, F_m congruent to F_n modulo W_sq, F_n<=F_m, and p_0<=2F_n,

\[
\boxed{X_m\equiv X_n\pmod{q^2},\qquad
q^2\mid X_m\iff q^2\mid X_n.}
\]

The current Step170 conditional four-step escape is

\[
\boxed{
q^2\mid X_n\ \land\ (q\mid X_{n+2}\ \lor\ q\mid X_{n+3})
\quad\Longrightarrow\quad q\nmid X_{n+4},
}
\]

under the consecutive Fibonacci recurrence, gcd(F_n,F_(n+1))=1, odd-prime q, and p_0<=2F_n. Consequently q^2 also misses X_(n+4).

The arithmetic is explicit: persistence forces q|b; coprimality gives q not dividing a; the four-step increment is 2(a+3b), which is 2a modulo q and is nonzero.

Example: n=11, p_0=7, q=3 gives

\[
X_{11}=171=3^2\cdot19,\quad
X_{13}=459=3^3\cdot17,\quad
X_{14}=747=3^2\cdot83,\quad
X_{15}=1213\equiv1\pmod3.
\]

The escaped channel and the endpoint's remaining exact source factors retain their own selectors.

## 8. Certified modular return equations

Any return Q^P congruent to I modulo m gives (F_(n+P),F_(n+P+1)) congruent to (F_n,F_(n+1)) modulo m for every n. The source review records the return

\[
\boxed{F_{n+240}\equiv F_n\pmod{210,420,840},\qquad
840\mid F_{120k}\quad(k\ge0).}
\]

A return modulo q^(e+1) preserves the local exact-exponent selector V_(q,e) of the reflected stream. A supplied finite collection of timing channels retains its corresponding common return condition. Actual physical endpoints and their Catalan denominators continue to use their full integer values.

## 9. Gap equations for gear-generated positions

For the increasing Fibonacci coordinates, n>=2,

\[
\boxed{F_{n+1}-F_n=F_{n-1},\quad
G_n=F_{n-1}-1,\quad G_{n+2}=G_{n+1}+G_n+1.}
\]

For the power gear Y_n=B_0 F_n^d,

\[
\boxed{\Delta_n^{(d)}=B_0(F_{n+1}^d-F_n^d),\qquad
G_n^{(d)}=\Delta_n^{(d)}-1.}
\]

The factorized formula is

\[
\Delta_n^{(d)}=B_0 F_{n-1}
\sum_{h=0}^{d-1}F_{n+1}^{d-1-h}F_n^h.
\]

Thus the square step is B_0 F_(n-1)F_(n+2); the cube step is B_0 F_(n-1)(F_(n+1)^2+F_n F_(n+1)+F_n^2).

For the reflected stream, Delta_n=2F_(n-1) and G_n=2F_(n-1)-1. Its gap timing generating functions, indexed from n=2, are

\[
\boxed{\sum_{n\ge2}\Delta_n t^{n-2}=\frac2{1-t-t^2},\quad
\sum_{n\ge2}G_n t^{n-2}=\frac2{1-t-t^2}-\frac1{1-t}.}
\]

For a selected species with accepted indices n_1<n_2<..., the actual selected gap is B_0(F_(n_(j+1))^d-F_(n_j)^d). This preserves the physical skips induced by the species selection.

## 10. Stride gears and Lucas gap recurrence

For a_j=F_(r+h j), h>=1, put epsilon=(-1)^h. Then

\[
\boxed{a_{j+2}=L_h a_{j+1}-\epsilon a_j,\quad
\sum_{j\ge0}a_jt^j=\frac{a_0+(a_1-L_h a_0)t}{1-L_ht+\epsilon t^2}.}
\]

For its open gaps g_j=a_(j+1)-a_j-1,

\[
\boxed{g_{j+2}=L_h g_{j+1}-\epsilon g_j+L_h-\epsilon-1.}
\]

In the previously used stride-12 family a_j=F_(6+12j), L_12=322, so

\[
a_{j+2}=322a_{j+1}-a_j,\qquad
g_{j+2}=322g_{j+1}-g_j+320.
\]

Here a_0=8, a_1=2584, a_2=832040; g_0=2575 and g_1=829455.

## 11. Species and pseudo-species generating functions along a gear

Let M(X)=u^k v^j w^ell h^s a^B be the existing indexed species monomial, evaluated from the actual source signature of X. For the positive, strictly increasing gear coordinates Y_n=B_0 F_n^d, n>=2, define

\[
\boxed{\Phi_{B_0,d}(t,x;\mathbf u)=\sum_{n\ge2}t^n x^{Y_n}M(Y_n).}
\]

Its indexed coefficients select the corresponding gear-generated species. Applying r^(rho_A(Y_n)) or r^(rho_B(Y_n)) gives the two pseudo projections. The reflected stream uses the same construction with Y_n=X_n>0.

For selected positions b_j=Y_(n_j), their physical gap polynomial is sum_j y^(b_(j+1)-b_j). Their weighted gap polynomial is sum_j c(b_j)y^(b_(j+1)-b_j). An origin marker x^(b_j) retains each actual event position. Finite windows retain the same physical clipping and both-endpoint condition used by the preceding reference.

The rational S_d(t) functions in Sections 1-4 encode the numerical value F_n^d at each time index. Phi retains each value as its physical exponent and adds exact species selectors.

## 12. Catalan phase equations and weighted gears

For c(X)=chi_4(X)/X^2, the power-coordinate weight is

\[
\boxed{c(B_0F_n^d)=c(B_0)\frac{\chi_4(F_n)^d}{F_n^{2d}}.}
\]

The modulo-4 Fibonacci clock has period 6. Thus chi_4(F_n) for n modulo 6 equals (0,1,1,0,-1,1), and

\[
\boxed{\sum_{n\ge0}\chi_4(F_n)t^n
=\frac{t+t^2-t^4+t^5}{1-t^6}.}
\]

For even d>=2, chi_4(F_n^d)=[3 does not divide n], whose phase-only generating function is (t+t^2)/(1-t^3). The full Catalan series keeps the physical denominator:

\[
\boxed{\Psi_{B_0,d}(t,x;\mathbf u)=\sum_{n\ge2}
\frac{\chi_4(B_0F_n^d)}{B_0^2F_n^{2d}}t^n x^{B_0F_n^d}M(B_0F_n^d).}
\]

For odd p_0 in the reflected stream,

\[
\boxed{\chi_4(X_n)=\chi_4(p_0)\bigl(1-2[3\mid n]\bigr),\quad
c(X_n)=\frac{\chi_4(p_0)(1-2[3\mid n])}{(2F_n-p_0)^2}.}
\]

The sign has period 3. Therefore the exact three-step Catalan update is

\[
\boxed{c(X_{n+3})=c(X_n)
\left(\frac{X_n}{X_n+4F_{n+1}}\right)^2.}
\]

At the MUR pair (p_0,X_n), the endpoint sum is

\[
\boxed{c(p_0)+c(X_n)=\chi_4(p_0)
\left(\frac1{p_0^2}+\frac{1-2[3\mid n]}{X_n^2}\right).}
\]

For a fixed retained list translated by Delta=4F_(n+1), its numerical gaps are preserved. Its Catalan gap coefficients update to chi_4(b_i)/(b_i+Delta)^2. Exact species selectors are evaluated at the translated integers.

## 13. Worked species and weight placement

For p_0=13 at n=12,

\[
F_{12}=144,\quad F_{13}=233,\quad F_{15}=610,
\]

\[
\boxed{X_{12}=275=5^2\cdot11,\qquad
X_{15}=275+4\cdot233=1207=17\cdot71.}
\]

| Coordinate | X_12=275 | X_15=1207 |
|---|---|---|
| Exact species | P-1 / SQ-1 / C-0 [0], B=1 | Pure P-2 |
| LPF owner | 5 | 17 |
| Catalan coefficient | -1/75625 | -1/1456849 |
| Retained lower source | 13 | 13 |
| Radius | 131 | 597 |

Both signs are negative, and the coefficient ratio is (275/1207)^2. The exact source signatures supply the species change and owner change independently.

For the square gear, F_4^2=9, F_5^2=25, F_6^2=64, F_7^2=169, and F_8^2=441. Their exact species are SQ-A, SQ-A, SQ-B, SQ-A, and SQ/SQ, respectively. The Fibonacci-selected SQ-A component uses roots F_n that are prime; the full prime-source SQ-A population uses every eligible prime root.

## 14. Source grounding and verification

Source declarations inspected directly on 2026-11-09:

- [Step170 — SquareorialSecondFibonacciGearSQAUniquenessAndPowerfulCoreReduction](https://drive.google.com/file/d/1hvJ5qbnJAOtdEe-w1twGCDx7B_J0qDUX/view?usp=drivesdk): secondFibGear_square_recurrence_and_lucas_factorization and squareorial_periodic_return_and_four_step_lucas_sqa_escape, including their recurrence, coprimality, odd-prime, and endpoint guards.
- [Step183 — TDMBurauExactCoordinatePlacementAndFibonacciGearTimingLock](https://drive.google.com/file/d/1lDOwq9TvQL8zVOsyaYiLk1_H7OGkWG57/view?usp=drivesdk): fibGear_first_and_second_timing_chain_exact_placement; quotient/phase reconstruction and first/second timing-chain conditions.
- [Step186 — ThreeDimensionalTDMFDMOrthogonalMultiplexerAndAmplitudePhaseWeld](https://drive.google.com/file/d/14KBCr1ef6RXxfr5gPAQZK6n0taRmGezD/view?usp=drivesdk): tdm_fdm_3d_amplitude_drives_second_fibonacci_gear_and_lucas_damper, which retains the source statements and their guards.
- [Exact Species Flicker/RSC formulations](https://chatgpt.com/library?file_id=libfile_911d80e5aa94819190fecdba5f4b599d&account_id=personal), equations F43-F46: square matrix, general power lift, and cube recurrence.
- [Fibonacci Gears and MUR source comparison](https://chatgpt.com/library?file_id=libfile_6f451149ecc881918ef5d99677a5e214&account_id=personal): reflected-stream jumps, temporal persistence, modular returns, and retained-source example.

The scalar power generating functions, stride gap recurrence, species-selected position functions, and Catalan-weight equations in this companion are algebraic consequences of the displayed gear and selector definitions. Their scope is the specified gear-generated selection and physical interval. Source-level Lean theorem names above identify the inspected formal providers; the additional combined formulas are recorded here as mathematical derivations.

Finite exact checks passed: 1,089 symmetric-power state updates for 0<=a,b<=10 and 1<=d<=9; 600 scalar recurrence, square/Lucas, and generating-function coefficient checks through n=99; 1,687 reflected-stream and Catalan cases for 2<=n<=49 with the displayed positive odd lower-source range; 35 admitted Lucas escape examples with coprime 1<=a,b<=15 and q in {3,5,7,11,13}; 100 modulo-840 pair-return checks; and 72 stride selections with h=1,...,12. These checks accompany the all-index algebraic derivations.
