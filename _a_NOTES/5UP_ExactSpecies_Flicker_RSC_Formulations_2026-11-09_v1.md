# 5UP — Exact Species Flicker Map with Orthogonal RSC Frequency Multiplexing

Date: 2026-11-09  
Version: 1.0  
Deliverable: explicit arithmetic formulations, derivations, physical-window upper bounds, source crosswalk, and reproducible integer calculations.

The map combines the existing quotient-carry timing chains with the canonical three-dimensional RSC multiplexer. Its output records the physical position, actual prime sources, exact exponents, indexed species, and optional proper LPF ownership. All equations below hold for every input satisfying their displayed hypotheses. The accompanying calculation checks finite instances; its exact ranges appear in Section 15.

## 1. Coordinates and the source-aligned construction

Choose an integer anchor \(A>0\). Write each positive integer as

\[
X(t,r)=At+r,\qquad t\ge0,\quad 0\le r<A,\quad X(t,r)\ge1.
\]

For a factorial anchor, \(A=N!\); its recurring lower-prime filter uses \(W=N\#\). Then \(W\mid A\), and

\[
b_W(r)=[\gcd(r,W)=1],\qquad
Q_A=\frac{A}{W}\varphi(W).
\]

The full species map uses every positive physical coordinate. Multiplication by \(b_W(r)\) gives its lower-prime-conditioned projection. This preserves both the complete integer map and its conditional populations.

Use \(t\) for the wave index so that \(j\) remains the SQ-source coordinate in the indexed species \((k,j,\ell,s;B)\).

The existing source sequence is:

| Source | Existing mathematical component |
|---|---|
| Step141 | Integer comb \(p[\text{phase}=0]-1\), squareorial carry lock, localized tail-energy identities |
| Step145 | Horizon-graded prime/square/cube phase and carry locks |
| Step170 | Second Fibonacci gear, conditional Lucas escape, global narrow-window prime-square cap |
| Step181, including its Versions 12B–12C section | Arbitrary \(p^e\) segment predictor, exact pure-power wave placement, struck-copy cofactor inverse |
| Step182 | Bilateral second-chain projection and powerful-core square lock |
| Step183 | Exact quotient/phase coordinates, iterated three-chain tower, Fibonacci gear placement |
| Step185 | Native Omega v3 indexed RSC and owner/cofactor crosswalk |
| Step186 | Canonical Frequency × Phase × Amplitude constructor and same-source interaction laws |

The synthesis below makes these components into exact species selectors and extends the integer comb into mutually orthogonal exponent-depth bands.

## 2. Raw timing chains, exact exponents, and quotient carries

For a prime \(p\), define

\[
D_{p,e}(t,r)=[p^e\mid X(t,r)],\qquad e\ge0,\qquad D_{p,0}=1.
\]

The first, second, and third chains are \(D_{p,1},D_{p,2},D_{p,3}\). They satisfy

\[
D_{p,e+1}\le D_{p,e}.
\]

Their disjoint exact-exponent selectors are

\[
\boxed{V_{p,e}=D_{p,e}-D_{p,e+1}=[v_p(X)=e]\quad(e\ge0).}
\tag{F1}
\]

For \(X\ge1\), exactly one \(V_{p,e}\) equals 1 at each source. Thus

\[
V_{p,e}V_{p,f}=0\quad(e\ne f),\qquad
\sum_{e\ge0}V_{p,e}=1.
\]

The quotient tower supplies a direct implementation. Set

\[
Q_i=\lfloor X/p^i\rfloor,\qquad d_i=Q_i\bmod p.
\]

Then

\[
\boxed{
p^e\mid X\iff d_0=\cdots=d_{e-1}=0,\qquad
v_p(X)=e\iff d_0=\cdots=d_{e-1}=0,\ d_e\ne0.
}
\tag{F2}
\]

Also

\[
X=p^eQ_e+\sum_{i=0}^{e-1}p^id_i.
\]

A pure source birth \(X=p^e\) additionally has \(Q_e=1\). The selector \(V_{p,2}\) identifies the local exponent-two contribution within every mixed species containing that source.

## 3. The exact wave predictor, including incorporated primes

For any positive modulus \(m\), set

\[
g=\gcd(A,m),\qquad T=m/g.
\]

The phase equation \(m\mid At+r\) has a solution exactly when \(g\mid r\). In that case, for \(T>1\),

\[
\boxed{
\beta_{m,A}(r)\equiv
-\frac r g\left(\frac A g\right)^{-1}\pmod T,\qquad
D_m(t,r)=[t\equiv\beta_{m,A}(r)\pmod T].
}
\tag{F3}
\]

For \(T=1\), use \(\beta=0\); all waves satisfy the compatible condition.

Proof: divide \(At+r\equiv0\pmod m\) by \(g\), then invert \(A/g\) modulo \(m/g\).

For an external source \(p\nmid A\), this becomes the existing arbitrary-power predictor

\[
\boxed{
\beta_{p,e}(r)=-rA^{-1}\pmod{p^e},\qquad
\beta_{p,e+1}(r)\bmod p^e=\beta_{p,e}(r).
}
\tag{F4}
\]

The lower chain is therefore the projection of every higher chain.

| Quantity for \(p\nmid A\) | Full wave-index period |
|---|---:|
| Threshold \(p^e\mid X\) | \(p^e\) |
| Exact local exponent \(v_p(X)=e\) | \(p^{e+1}\) |
| Orthogonal depth band of Section 5 | \(p^e\) |

Exact exponent \(e\) occupies the \(p-1\) lifts of \(\beta_{p,e}\) modulo \(p^{e+1}\) other than \(\beta_{p,e+1}\). This is the precise timing separation between a square threshold and an exact exponent-two state.

For an incorporated prime with \(a_p=v_p(A)\), the compatible threshold-return period is

\[
T_{p,e}=p^{\max(e-a_p,0)}.
\]

If \(v_p(r)<a_p\), its valuation remains \(v_p(r)\) throughout that slot. Thus the same equation handles factorial, primorial, squareorial, cubeorial, and horizon-graded anchors.

## 4. Finite phase counts: retain the physical tail exactly

Observe \(J\ge0\) consecutive waves \(t_0,\ldots,t_0+J-1\). For a compatible phase \(\beta\bmod T\),

\[
\boxed{
C_m(t_0,J;r)=
\left\lfloor\frac{t_0+J-1-\beta}{T}\right\rfloor-
\left\lfloor\frac{t_0-1-\beta}{T}\right\rfloor.
}
\tag{F5}
\]

Use zero for an incompatible modulus. Floors here are integer floors, including negative arguments.

Consequently,

\[
\sum_tV_{p,e}(t,r)=C_{p^e}-C_{p^{e+1}}.
\tag{F6}
\]

Each compatible raw count lies between \(\lfloor J/T\rfloor\) and \(\lceil J/T\rceil\). Equation F5 supplies the exact phase-dependent endpoint correction.

For arbitrary physical interval \([L,U]\), \(1\le L\le U\), the corresponding raw divisor count is

\[
H_m([L,U])=\lfloor U/m\rfloor-\lfloor(L-1)/m\rfloor.
\]

These are localized counts at the actual interval and phase.

## 5. Orthogonal exponent-depth frequency multiplexing

Extend Step141's integer comb to the complete depth tower:

\[
\boxed{
\mathcal H_{p,e}(X)=pD_{p,e}(X)-D_{p,e-1}(X),\qquad e\ge1.
}
\tag{F7}
\]

Its three values are

\[
\mathcal H_{p,e}(X)=
\begin{cases}
p-1,&p^e\mid X,\\
-1,&p^{e-1}\mid X,\ p^e\nmid X,\\
0,&p^{e-1}\nmid X.
\end{cases}
\]

At depth one, \(\mathcal H_{p,1}=p[p\mid X]-1\), exactly the zero-phase integer comb. At higher depths it gates that comb by the preceding carry depth.

For a complete residue block of length \(p^D\), \(D\ge\max(e,f)\),

\[
\boxed{
\sum_{X=0}^{p^D-1}\mathcal H_{p,e}(X)\mathcal H_{p,f}(X)
=
\begin{cases}
0,&e\ne f,\\
(p-1)p^{D-e+1},&e=f.
\end{cases}
}
\tag{F8}
\]

Proof: if \(e<f\), \(\mathcal H_{p,e}=p-1\) on the support of \(\mathcal H_{p,f}\), whose sum is zero. For the diagonal, there are \(p^{D-e}\) values \(p-1\) and \((p-1)p^{D-e}\) values \(-1\). Summing their squares gives the displayed norm.

Reconstruction is exact:

\[
\boxed{
D_{p,e}=
\frac{1+\sum_{h=1}^{e}p^{h-1}\mathcal H_{p,h}}{p^e}.
}
\tag{F9}
\]

Thus the orthogonal depth bands recover every threshold, every exact exponent, and every canonical RSC coordinate.

For the harmonic interpretation, with \(\zeta_m=\exp(2\pi i/m)\),

\[
\mathcal H_{p,e}(X)=
\frac1{p^{e-1}}
\sum_{\substack{0\le a<p^e\\p\nmid a}}\zeta_{p^e}^{aX}.
\tag{F10}
\]

Depth \(e\) occupies precisely the primitive denominator-\(p^e\) frequencies. The rational-valued reconstruction F9 and integer-valued bands F7 suffice for exact computation.

### Localized Gram matrix

For the actual sampled slot \(X=At+r\), use the exact counts in F5:

\[
\boxed{
\sum_t\mathcal H_{p,e}^2
=p(p-2)C_{p^e}+C_{p^{e-1}}.
}
\tag{F11}
\]

For \(e<f\),

\[
\boxed{
\sum_t\mathcal H_{p,e}\mathcal H_{p,f}
=(p-1)\bigl(pC_{p^f}-C_{p^{f-1}}\bigr).
}
\tag{F12}
\]

These retain all incomplete-frame terms. For \(p\nmid A\), complete \(p^D\)-wave blocks recover F8. For \(p\mid A\), F11–F12 directly describe the sampled orbit, including locked channels.

For distinct primes \(p\ne q\), the exact finite cross term is

\[
\boxed{
\sum_t\mathcal H_{p,e}\mathcal H_{q,f}
=pqC_{p^eq^f}-pC_{p^eq^{f-1}}
-qC_{p^{e-1}q^f}+C_{p^{e-1}q^{f-1}}.
}
\tag{F13}
\]

Each \(C_m\) uses the original anchor, slot, and physical wave range. Frequency orthogonality over complete frames and physical species disjointness are separately available exact identities.

## 6. Canonical RSC signal registers and interaction laws

For local exponent \(e\), define the singleton register \(\rho\), square amplitude \(\alpha\), and cube register \(\kappa\):

\[
(\rho(e),\alpha(e),\kappa(e))=
\begin{cases}
(0,0,0),&e=0,\\
(1,0,0),&e=1,\\
(0,b,0),&e=2b,\ b\ge1,\\
(0,b,1),&e=2b+3,\ b\ge0.
\end{cases}
\tag{F14}
\]

Then

\[
\boxed{
e=\rho+2\alpha+3\kappa,\quad
\rho\kappa=0,\quad \rho\alpha=0,\quad
\rho+\kappa=e\bmod2.
}
\tag{F15}
\]

The two binary registers describe the canonical source roles; geometric phase remains \(X\bmod p^e\). The square amplitude \(\alpha\) is unbounded across the full family.

| Exact exponent | \((\rho,\alpha,\kappa)\) | Indexed source role |
|---:|---|---|
| 1 | \((1,0,0)\) | P |
| 2 | \((0,1,0)\) | SQ-A |
| 3 | \((0,0,1)\) | C-A |
| 4 | \((0,2,0)\) | SQ-B |
| 5 | \((0,1,1)\) | Shared SQ/C |
| 6 | \((0,3,0)\) | SQ-B |
| 7 | \((0,2,1)\) | Shared SQ/C at greater amplitude |

For \(X=\prod_pp^{e_p}\),

\[
R=\prod_pp^{\rho(e_p)},\qquad
S=\prod_pp^{\alpha(e_p)},\qquad
C=\prod_pp^{\kappa(e_p)},\qquad X=RS^2C^3.
\]

The indexed coordinates are

\[
\begin{aligned}
k&=\sum_p\rho(e_p),&
j&=\sum_p[\alpha(e_p)>0],\\
\ell&=\sum_p\kappa(e_p),&
s&=\sum_p[\alpha(e_p)>0]\kappa(e_p),&
B&=\sum_p\alpha(e_p).
\end{aligned}
\tag{F16}
\]

Hence \(\omega(X)=k+j+\ell-s\) and \(\Omega(X)=k+2B+3\ell\).

### Closed RSC registers directly from the timing chains

All local registers can be computed directly from the nested divisibility pulses:

\[
\boxed{\rho_p=D_{p,1}-D_{p,2},\qquad
J_p=[\alpha_p>0]=D_{p,2}-D_{p,3}+D_{p,4}.}
\tag{F16a}
\]

\[
\boxed{\kappa_p=
\sum_{b\ge1}(D_{p,2b+1}-D_{p,2b+2}),\qquad
s_p=J_p\kappa_p=\kappa_p-D_{p,3}+D_{p,4}.}
\tag{F16b}
\]

\[
\boxed{\alpha_p=\sum_{b\ge1}D_{p,2b}-\kappa_p.}
\tag{F16c}
\]

Every sum terminates at the physical exponent horizon. In particular, odd depth three has \(J_p=0\), while odd depths five and higher have \(J_p=s_p=1\). Positive even depths have \(J_p=1,\kappa_p=s_p=0\).

These give the index through source-wise sums:

\[
(k,j,\ell,s;B)=\sum_p(\rho_p,J_p,\kappa_p,s_p;\alpha_p).
\tag{F16d}
\]

The pointwise identities

\[
\rho_p+J_p+\kappa_p-s_p=D_{p,1},\qquad
\rho_p+2\alpha_p+3\kappa_p=\sum_{e\ge1}D_{p,e}
\]

connect the full map directly to native \(\omega\) and \(\Omega\), with each actual prime source retained.

Same-source multiplication first adds exponents and then normalizes. Its amplitude conversion is

\[
2(\alpha(e+f)-\alpha(e)-\alpha(f))
=\rho(e)+\rho(f)-\rho(e+f)
+3(\kappa(e)+\kappa(f)-\kappa(e+f)).
\tag{F17}
\]

In particular,

\[
(1,0,0)+(0,b,0)\longmapsto(0,b-1,1)\quad(b\ge1),
\]

and two positive odd exponents combine into \((0,(e+f)/2,0)\). Distinct prime sources retain their own registers. This preserves both phase exclusivity at R/C and actual S/C sharing.

## 7. The Exact Species Flicker map

For formal marking variables \((u,v,w,z,a)\), attach the local monomial

\[
m(e)=u^{\rho(e)}v^{[\alpha(e)>0]}w^{\kappa(e)}
z^{[\alpha(e)>0]\kappa(e)}a^{\alpha(e)}.
\]

On any bounded physical domain \(1\le X\le U\), define

\[
\boxed{
\Phi_{A;t,r}(u,v,w,z,a)=
\prod_{\substack{p\le U\\p\ {\rm prime}}}
\left(
\sum_{e=0}^{\lfloor\log_pU\rfloor}
V_{p,e}(t,r)\,m(e)
\right).
}
\tag{F18}
\]

Every local factor selects one state. Therefore

\[
\Phi_{A;t,r}=u^{k(X)}v^{j(X)}w^{\ell(X)}z^{s(X)}a^{B(X)}.
\]

The requested exact map is the coefficient

\[
\boxed{
\mathcal F_{k,j,\ell,s;B}(t,r)=
[u^kv^jw^\ell z^sa^B]\Phi_{A;t,r}.
}
\tag{F19}
\]

To preserve source identity, additionally mark the selected state by a source-indexed variable \(\eta_{p,e}\). Retaining these variables gives the full LPF-ordered ExactSignature; setting them to one gives the indexed population.

The map satisfies pointwise

\[
\mathcal F_\sigma\mathcal F_\tau=0\ (\sigma\ne\tau),
\qquad \sum_\sigma\mathcal F_\sigma=1.
\tag{F20}
\]

The conditional map is \(b_W(r)\mathcal F_\sigma(t,r)\); its counts are

\[
N_\sigma(t)=\sum_{r=0}^{A-1}b_W(r)\mathcal F_\sigma(t,r).
\tag{F21}
\]

For \(t\ge1\), \(\sum_\sigma N_\sigma(t)=Q_A\). At the physical prefix \(t=0\), use \(r\ge1\), with the unit \(1\) assigned its Monad signature.

### Exact square-root implementation

For \(1\le X\le U\), only pulses for primes \(p\le Q=\lfloor\sqrt U\rfloor\) are needed. Strip their complete valuations and form

\[
c(X)=X\Big/\prod_{p\le Q}p^{v_p(X)}.
\]

Then \(c=1\), or \(c\) is a single prime \(>Q\). It contributes one P source. Thus the product in F18 can be replaced exactly by

\[
\boxed{\Phi_{A;t,r}
=u^{[c(X)>1]}\prod_{p\le Q}\sum_eV_{p,e}(t,r)m(e).}
\tag{F22}
\]

If source identity is retained, attach \(\eta_{c,1}\) to that residual prime. The RSC index is reconstructed exactly at the square-root horizon.

## 8. Physical power positions and the full position generator

For every pure prime power,

\[
\boxed{
t_{p,e}=\lfloor p^e/A\rfloor,\quad
r_{p,e}=p^e\bmod A,\quad
p^e=At_{p,e}+r_{p,e}.
}
\tag{F23}
\]

The pure power-position generator is

\[
\mathcal Q_{A,e}(y,x)=
\sum_{p\ {\rm prime}}y^{\lfloor p^e/A\rfloor}x^{p^e\bmod A}.
\tag{F24}
\]

Use \(p>N\) for the \(N\#\)-conditioned version.

For a full marked position generator on \(X\le U\),

\[
\mathscr S_{A,U}(y,x;\mathbf z)
=\sum_{1\le X\le U}
y^{\lfloor X/A\rfloor}x^{X\bmod A}
u^{k(X)}v^{j(X)}w^{\ell(X)}z^{s(X)}a^{B(X)}.
\tag{F25}
\]

Its coefficients recover F19 and all wave populations. A constructive multiplicative form uses formal integer addresses \([n]\) with \([a][b]=[ab]\):

\[
\mathscr E_U=
\left[\prod_{p\le U}
\left(1+\sum_{\substack{e\ge1\\p^e\le U}}m(e)[p^e]\right)
\right]_{\text{address}\le U}.
\tag{F26}
\]

Apply the linear address map \([n]\mapsto y^{\lfloor n/A\rfloor}x^{n\bmod A}\) after this multiplicative construction. Unique prime factorization gives one contribution at each address.

Pure P-k positions have the explicit form

\[
\sum_{p_1<\cdots<p_k}
y^{\lfloor(p_1\cdots p_k)/A\rfloor}
x^{(p_1\cdots p_k)\bmod A}.
\tag{F27}
\]

This formula retains the physical product and canonical source ordering.

## 9. Species first births and upper bounds

Let \(\rho_1<\rho_2<\cdots\) be the eligible prime sources, for example all primes \(>N\) after the \(N\#\) filter.

For a fixed unordered exponent multiset \(e_1\ge\cdots\ge e_d\ge1\), its first birth is

\[
\boxed{\mu(e_1,\ldots,e_d)=\prod_{i=1}^d\rho_i^{e_i}.}
\tag{F28}
\]

Proof: use the smallest available distinct sources; for \(p<q\) and \(a>b\), \(p^aq^b<p^bq^a\).

For index \((k,j,\ell,s)\) with B left unrestricted, take the descending multiset consisting of

\[
\underbrace{5,\ldots,5}_{s},\
\underbrace{3,\ldots,3}_{\ell-s},\
\underbrace{2,\ldots,2}_{j-s},\
\underbrace{1,\ldots,1}_{k}.
\tag{F29}
\]

Its first birth is exact. To retain an exact B, distribute square amplitudes over the j square-bearing sources with total B, form the resulting exponent multisets, and minimize F28 over that finite set.

Valid indices satisfy \(0\le s\le\min(j,\ell)\), \(B\ge j\), and \(j=0\iff B=0\).

Thus \(U<\mu_\sigma\) forces \(N_\sigma([L,U])=0\). Pure P-k obeys the sharper source-product restriction \(\rho_1\cdots\rho_k\le U\). Each active exponent obeys \(p^e\le U\).

### Exact root-position cap

For pure prime \(e\)-th powers, \(e\ge2\),

\[
\boxed{
N_{\mathrm{pure}\ p^e}([L,U])
=\#\{p\ {\rm prime}:\lceil L^{1/e}\rceil\le p\le\lfloor U^{1/e}\rfloor\}.
}
\tag{F30}
\]

Intersect the roots with the eligible source list for a conditional count. Roots use exact integer floor/ceiling operations.

For a specified physical slot r, also require

\[
p^e\equiv r\pmod A.
\tag{F31}
\]

Let \(\mathcal R_{e,r}(A)\) be the finite root-residue set satisfying F31. Counting integer roots in those residue classes supplies an explicit phase cap; counting prime roots there gives the exact population.

For all odd prime roots \(p\ge q_{\min}\ge3\), successive power positions differ by at least

\[
\Delta_e=(q_{\min}+2)^e-q_{\min}^e.
\]

Hence, for \(L\le U\),

\[
\boxed{
N_{\mathrm{pure}\ p^e}([L,U])
\le1+\left\lfloor\frac{U-L}{\Delta_e}\right\rfloor.
}
\tag{F32}
\]

Use the minimum of this cap, the root-interval cap, the phase-root cap, and any existing sharper native same-window cap. For prime squares, \(\Delta_2=4q_{\min}+4\). The Step170 narrow-window theorem also remains available with its exact hypotheses.

### Exact ordered-source recursion

For an exponent vector assigned in ascending prime order, let

\[
C_{(e_1,\ldots,e_d)}(L,U;q)
=\#\{q\le p_1<\cdots<p_d:\ L\le\prod_i p_i^{e_i}\le U\}.
\]

Then

\[
\boxed{
C_{(e_1,\ldots,e_d)}(L,U;q)
=\sum_{\substack{p\ {\rm prime}\\p\ge q\\p^{e_1}\le U}}
C_{(e_2,\ldots,e_d)}
\left(\left\lceil\frac L{p^{e_1}}\right\rceil,
\left\lfloor\frac U{p^{e_1}}\right\rfloor;p+1\right).
}
\tag{F33}
\]

The empty-vector count is \([L\le1\le U]\). Sum only vectors yielding the requested RSC index. Prune branches using their actual remaining first-birth product. This preserves exact distinct-source combinatorics.

For phase-conditioned recursion when \(\gcd(p,A)=1\), a cofactor c additionally satisfies

\[
c\equiv r(p^{e_1})^{-1}\pmod A.
\]

When \(p\mid A\), use the general linear-congruence compatibility in F3.

For fixed GPF q, the pure P-2 fiber has the exact window count

\[
\boxed{
C_{\mathrm{P2},q}([L,U])
=\left[
\pi\left(\min(q-1,\lfloor U/q\rfloor)\right)
-\pi\left(\max(N,\lceil L/q\rceil-1)\right)
\right]_+,\quad q>N.
}
\tag{F34}
\]

The LPF partner is strictly below q. This is the windowed fixed-largest-prime semiprime count.

## 10. Worked factorial map: A=120, W=30

For \(X=120t+1\) at source 7:

| Threshold | Wave phase | Threshold period | First nonnegative hit |
|---|---:|---:|---:|
| \(7\mid X\) | \(t=6\bmod7\) | 7 | 721 |
| \(7^2\mid X\) | \(t=20\bmod49\) | 49 | 2401 |
| \(7^3\mid X\) | \(t=20\bmod343\) | 343 | 2401 |
| \(7^4\mid X\) | \(t=20\bmod2401\) | 2401 | 2401 |
| \(7^5\mid X\) | \(t=14426\bmod16807\) | 16807 | 1731121 |

At \(t=20\), \(X=7^4\), so \(V_{7,4}=1\), the local RSC state is \((0,2,0)\), and the four threshold hits contribute one physical integer.

Pure source births use their own exact slots:

| Integer | Wave t | Slot r | \((k,j,\ell,s;B)\) |
|---|---:|---:|---|
| \(7^2=49\) | 0 | 49 | \((0,1,0,0;1)\) |
| \(7^3=343\) | 2 | 103 | \((0,0,1,0;0)\) |
| \(7^4=2401\) | 20 | 1 | \((0,1,0,0;2)\) |
| \(7^5=16807\) | 140 | 7 | \((0,1,1,1;1)\) |
| \(7^6=117649\) | 980 | 49 | \((0,1,0,0;3)\) |

The current Step181 source already records the particularly useful same-slot transition

\[
343=120\cdot2+103=7^3,\qquad
1183=120\cdot9+103=7\cdot13^2.
\]

The slot is 103 in both waves; its index changes from \((0,0,1,0;0)\) to \((1,1,0,0;1)\). Its source-7 cofactor changes from 49 to 169:

\[
7c+k\cdot7A=7(c+kA),\qquad k=1,\ A=120.
\]

### Exact spatial power restrictions

On \(\gcd(X,30)=1\),

\[
\boxed{X=b^2\Longrightarrow r\in\{1,49\}\pmod{120},}
\tag{F35}
\]

and

\[
\boxed{X=b^4\Longrightarrow r=1\pmod{120}.}
\tag{F36}
\]

The first uses the square images of the 32 units modulo 120; the second follows by squaring 1 and 49. Cubing permutes these 32 unit residues. Consequently, the full positive perfect-cube population has all 32 conditional residue channels available at this anchor.

General perfect squares satisfy \(R=C=1\). General perfect cubes satisfy \(3\mid e_p\) for every occupied source; the canonical RSC source labels follow F14. In particular a sixth power lies in both physical power populations and has pure square amplitude locally.

With every source \(>5\), the exact first births are:

| Family | First birth |
|---|---:|
| SQ-A | \(7^2=49\) |
| Pure P-2 | \(7\cdot11=77\) |
| C-A | \(7^3=343\) |
| P-1/SQ-1, distinct sources | \(7^2\cdot11=539\) |
| Pure P-3 | \(7\cdot11\cdot13=1001\) |
| SQ-B | \(7^4=2401\) |
| Shared SQ/C | \(7^5=16807\) |
| P/SQ/C, three distinct sources | \(7^3\cdot11^2\cdot13=539539\) |

## 11. Bilateral MUR phase and target-depth coupling

Let \(E=2M>0\), and let \(1\le L<E\), \(U=E-L\). The wave-slot predictors for \(p\nmid A\) are

\[
\boxed{
\beta^-_{p,e}=-rA^{-1}\pmod{p^e},\qquad
\beta^+_{p,e}=(E-r)A^{-1}\pmod{p^e}.
}
\tag{F37}
\]

The corresponding raw shadows in radius d are

\[
p^e\mid M-d\iff d\equiv M\pmod{p^e},\qquad
p^e\mid M+d\iff d\equiv-M\pmod{p^e}.
\]

Set \(h=v_p(E)\). The distinct mirrored phase count is

\[
\boxed{\nu_{p,e}(E)=1+[e>h].}
\tag{F38}
\]

Thus the two rails lock at every depth \(e\le h\), then separate at deeper powers. This directly refines the existing powerful-core second-chain lock.

Exact valuation compatibility is stronger. If \(a=v_p(L)\) and \(b=v_p(U)\), then

\[
\boxed{
a\ne b\Longrightarrow\min(a,b)=h,\qquad
a=b\Longrightarrow a\le h.
}
\tag{F39}
\]

Proof: factor the smaller common power of p from \(L+U\); unequal residual valuations give a p-unit sum.

For raw thresholds \(a,b\ge1\), simultaneous requirements \(p^a\mid L\), \(p^b\mid U\) are compatible precisely when

\[
p^{\min(a,b)}\mid E.
\tag{F40}
\]

Their physical solutions form one class modulo \(p^{\max(a,b)}\), before clipping to the window and candidate mask. Exact-exponent pair states follow by applying F1 on both rails.

On any supplied admissible physical radius set \(\mathcal D\), define the exact species-pair tensor

\[
\boxed{
T_E(\sigma,\tau)=
\sum_{d\in\mathcal D}
\mathcal F_\sigma(M-d)\mathcal F_\tau(M+d).
}
\tag{F41}
\]

Row and column sums give the endpoint-species marginals. If \(\mathrm P\) denotes the pure prime index \((1,0,0,0;0)\), then \(T_E(\mathrm P,\mathrm P)\) counts the prime-pair radii and

\[
\#\{\text{upper primes on }\mathcal D\}
=T_E(\mathrm P,\mathrm P)
+\sum_{\sigma\ {\rm composite}}T_E(\sigma,\mathrm P),
\]

provided both endpoints exceed one. This uses species as endpoint factorization classes throughout.

For a composite endpoint X, optional proper-owner refinement is

\[
\mathcal O_{q,\sigma}(X)
=[X\ {\rm composite}]\,[\operatorname{LPF}(X)=q]\,\mathcal F_\sigma(X).
\tag{F42}
\]

It partitions composite species by owner; it preserves the distinct arithmetic meaning of species and LPF ownership.

## 12. Fibonacci second gear and higher timing chains

The existing second gear obeys

\[
F_{n+3}^2+F_n^2=2(F_{n+2}^2+F_{n+1}^2).
\tag{F43}
\]

For exact multiplexed placement, propagate the base pair

\[
(F_n,F_{n+1})\longmapsto(F_{n+1},F_n+F_{n+1})
\]

modulo the required \(p^{e+1}\), then evaluate \(V_{p,e}\) and its RSC state. This retains both phase and the next carry needed for exact exponent e.

The square gear is the exact matrix update

\[
\begin{pmatrix}F_{n+1}^2\\F_{n+1}F_{n+2}\\F_{n+2}^2\end{pmatrix}
=
\begin{pmatrix}0&0&1\\0&1&1\\1&2&1\end{pmatrix}
\begin{pmatrix}F_n^2\\F_nF_{n+1}\\F_{n+1}^2\end{pmatrix}.
\tag{F44}
\]

All power gears have one formula. Let \(z_i=a^{d-i}b^i\), \(0\le i\le d\). Under \((a,b)\mapsto(b,a+b)\),

\[
\boxed{z'_i=\sum_{h=0}^{i}\binom ih z_{d-i+h}.}
\tag{F45}
\]

For cubes this yields the scalar identity

\[
F_{n+4}^3=3F_{n+3}^3+6F_{n+2}^3-3F_{n+1}^3-F_n^3.
\tag{F46}
\]

For the project's reflected stream \(X_n=2F_n-p_0>0\), use \(D_{q,e}(X_n)\), \(V_{q,e}(X_n)\), and F14 directly. The Step170/Step186 four-step Lucas escape theorem applies with its supplied consecutive-Fibonacci recurrence, coprimality, odd-prime, and positive-endpoint hypotheses. Its exact statement transports into these selectors as an exclusion of the corresponding higher-depth event at the fourth step.

## 13. Flicker turnover by species

At fixed physical slots, define

\[
K_{\sigma,\tau}(t)=
\sum_{r=0}^{A-1}b_W(r)
\mathcal F_\sigma(t,r)\mathcal F_\tau(t+1,r).
\tag{F47}
\]

For \(t\ge1\), its row sums are \(N_\sigma(t)\), column sums are \(N_\tau(t+1)\), and the total is \(Q_A\).

The exact species-switching count is

\[
\boxed{\operatorname{Turn}(t)=Q_A-\sum_\sigma K_{\sigma,\sigma}(t).}
\tag{F48}
\]

For any selected species family, its population change equals incoming minus outgoing transitions. Keeping \(\eta_{p,e}\) in F18 refines these transitions to actual source replacement and exponent-depth changes.

## 14. Formalization crosswalk and scope

The existing inspected declarations already supply:

| Declaration | Role here |
|---|---|
| pn1_version12B_12C_arbitrary_prime_power_clock_and_grid_placement | F4 and F23 source anchors |
| tdm_three_chain_iterated_zExp_eq_pexCubeTower_and_burau_gap_invariance | F2 through the existing quotient tower |
| v3_indexedRSC_omega_bigOmega_and_excess_identities | F16 conservation laws |
| tdm_fdm_3d_seven_exponent_states_and_phase_orthogonality | F14–F15 canonical signal states |
| tdm_fdm_3d_phase_to_amplitude_conversion_laws | F17 same-source multiplication |
| horizon_graded_operator_triadic_divisibility_and_qr_lock | General anchor carry locks |
| r1_powerful_core_second_chain_bilateral_phase_lock | Internal-core case of F37–F38 |
| sqa_global_card_le_one_of_narrow_window | Existing physical prime-square cap |
| secondFibGear_square_recurrence_and_lucas_factorization | Existing second gear underlying F43–F44 |

The exact-selector product F18–F22, orthogonal depth-band synthesis F7–F13, root/phase counting formulation, and species turnover tensor are mathematical formulations developed in this handoff. Their displayed derivations establish their arithmetic domains. This run inspected source declarations and performed integer verification; compilation of the new combined declarations is a subsequent implementation step.

Sources read:

- [Indexed RSC definitions, 2026-11-05](https://chatgpt.com/library?file_id=libfile_2e9224255cd88191a97561c3953ac373&account_id=personal).
- [Species limits and generating functions, 2026-11-07](https://chatgpt.com/library?file_id=libfile_194f4954df8c819189af65475efac208&account_id=personal).
- [WaveGenerator.MD](https://chatgpt.com/library?file_id=libfile_e7fdbd4ff7bc819198bb7ed3d9dd5bf2&account_id=personal).
- [Existing power_chains implementation](https://chatgpt.com/library?file_id=libfile_7af75beb833c81919db844f58010f353&account_id=personal), function beginning at line 643.
- [Step141 source](https://drive.google.com/file/d/14KLyE3JIvF9LngZgho5onrlf5e8qq4fu/view).
- [Step145 source](https://drive.google.com/file/d/17xOKl0BAA4Mxh_HYGGgjRL3rBccBtu4R/view).
- [Step170 source](https://drive.google.com/file/d/1hvJ5qbnJAOtdEe-w1twGCDx7B_J0qDUX/view).
- [Step181 source](https://drive.google.com/file/d/1YQkzhkM2wQoiouY4vLIcgP6WDrJbh47T/view).
- [Step182 source](https://drive.google.com/file/d/1mQrn0wYGTVzYFeUYP7pBOT86naLwf1Pl/view).
- [Step183 source](https://drive.google.com/file/d/1lDOwq9TvQL8zVOsyaYiLk1_H7OGkWG57/view).
- [Step185 source](https://drive.google.com/file/d/12Vz5ePFt69R44WR1eyZIJLAvEk7AHr6S/view).
- [Step186 source](https://drive.google.com/file/d/14KBCr1ef6RXxfr5gPAQZK6n0taRmGezD/view).

## 15. Reproducible arithmetic calculation

The companion standard-library Python script writes the companion JSON and completes 44,324 finite check instances:

| Calculation | Count / range |
|---|---|
| General-anchor phase equations and clipped counts | 9,300 cases; anchors 1, 2, 6, 30, 120, 210, 840, 5040; primes 2, 3, 5, 7, 11; depths 1–5 |
| Complete depth-band Gram entries | 36 entries; primes 2, 3, 5, 7; depths 1–3 |
| Depth reconstruction F9 | 2,388 cases; positive integers 1–199 |
| Localized Gram entries F11–F12 | 72 entries; three actual wave windows |
| RSC reconstruction, index identities, square-root residual recovery | Every integer 1–10,000 |
| MUR valuation and target-depth phase coupling | 22,496 endpoint/source cases; even E from 4 through 150 |
| Fibonacci square/cube and symmetric-power identities | 32 consecutive starting indices; symmetric powers 2, 3, 4 |

All check instances passed. The JSON additionally contains exact source births, sample factorizations, first-six-wave species counts, pure power phase tables, and the modulo-120 power-image sets.
