# Batch 16 · Generalized identities and scope envelopes

Throughout, a physical row retains its integer address. A residue or quotient cell can have zero, one, or many copies on a clipped interval. Tier A statements below are symbolic derivations. Tier B gives the hypotheses and sign of a sufficient test, or an exact criterion when specified. The [research report](REPORT_Codex_GapPlacement_Batch16.md) gives the Tier C measurements. The symbols \(k\) for a cofactor in T1 and \(k\) for the number of integrations in T3 have separate meanings.

## T1 · Active cofactor scaling on a square shell

**A · Support on the hyperbola.** Write \(l=S^2+1,\ u=(S+1)^2-1\), choose a dense cap \(B\), head threshold \(z\), middle cutoff \(c\), and any clipped odd cofactor strip \(I\). For each \(j\in I\) and prime \(z<p\le c\), set
\[
a_p(j)=\max(c+1,\lceil l/(pj)\rceil),\qquad
b_p(j)=\min(\lfloor u/(pj)\rfloor,\lfloor B/p\rfloor,pj).
\]
The number \(m(j)\) of dense placements is \(\sum_p \#\{q\text{ prime}:a_p(j)\le q\le b_p(j)\}\), with inverted intervals empty. Multiplication back gives exactly \(l\le pqj\le u,\ pq\le B,\ q^2\le pqj\). This also gives an upper bound \(M_I\) on every \(m(j)\) by replacing each prime count by the count of admissible odd integers and maximizing over \(I\) (here \(c\ge2\)). Clipping either physical or cofactor coordinate commutes with this incidence construction. When all prime factors of \(j\) are at least the \(m\)-th prime, the product of the first \(r+1\) eligible primes exceeds \(j\) only if \(\omega(j)\le r\). Sorting the distinct factors proves the implication. A pure \(p^e\) pulse requires \(p^e\le j\). These restrictions can be applied inside the sums. [G2.50](../../Goldbach/Research/PairedContinuation/LegendreFTDMPrimorialPincerBridge.lean) · [G2.49](../../Goldbach/Research/PairedContinuation/PrimorialPkLimitsAndAllKReciprocityTower.lean)

**A · Laws independent of empty slots.** Apply the following to either the composite or prime cofactor weights. Write \(C\) for the number of positive weights, \(Q=\sum m,\ L=\sum m^2,\ M=\max m\), and \(D_2=L-Q=\sum m(m-1)\). On a nonempty support,
\[
Q/C=1+\frac{\sum(m-1)}C,\qquad
\kappa_+=\frac{CL}{Q^2}=1+\frac{\sum_{i<j}(m_i-m_j)^2}{Q^2}.
\]
These follow by expanding the sums over positive weights. \(C_+/g\) is the quotient of the two active support counts, with \(g\) the number of positive-weight PA cofactors. If \(g=0\), the quotient is undefined. The geometric concentration is exactly \((C_g/C_+)\kappa_+\) for \(Q>0\). The raw collision count \(D_2\) counts ordered pairs of *distinct placements at the same cofactor*, including multiplicities of three or more.

**B · Moment and geometric envelopes.** For either color compute
\[
c_-=\max\{\lceil Q^2/L\rceil,\lceil Q/M\rceil,Q-\lfloor D_2/2\rfloor\},
\qquad c_+=Q-\lceil D_2/M\rceil .
\]
Then \(c_-\le C\le c_+\). The first bound is Cauchy–Schwarz. The others use \(Q\le MC\) and \(2(Q-C)\le D_2\le M(Q-C)\). A certified upper bound on \(M\) may replace it. For zero mass put both bounds at zero. For two colors with \(g_->0\),
\[
\frac{c_-}{g_+}\le\frac{C_+}{g}\le\frac{c_+}{g_-},\qquad
\frac Q{c_+}\le\frac Q{C_+}\le\frac Q{c_-},\qquad
\frac{c_-L}{Q^2}\le\kappa_+\le\frac{c_+L}{Q^2}.
\]
These rational pincers depend on placement and collisions. They contain no geometric-slot dilution term. For the H1 PA floor put \(a=C_++g,\ N=\sum_{\rm all}m,\ V=\sum_{\rm all}m^2\). The PA mass is at least both \(N-\lfloor\sqrt{C_+V}\rfloor\) and \(\lceil(gN-\sqrt{gC_+(aV-N^2)})/a\rceil\) when \(a>0\), by uncentered and centered Cauchy–Schwarz. Each strict positive floor suffices on the specified band. An exact support with \(g=0\) shows why these laws alone cannot give a positive prime mass on every terminal strip. [Implementation and floor checks](t1gen.py)

**A/B · Whole-shell anchor transition.** Rank the \(m\) surviving head rows by physical address. Bin their disjoint LPF first losses into stages \(K_j\). For anchor \(A\), tile width \(w\) and stage \(j\), a nonempty tile certifies a remaining row if its largest first-loss source exceeds the cutoff (a PA has infinite lifetime). A tile with head ranks \([h,h+n-1]\) places this witness somewhere in that interval. Two successive occupied tiles give the upper gap bound “last possible next rank minus first possible previous rank”, with sentinels \(-1,m\). Minimize the maximum such bound over admitted widths to obtain \(D_{A,j}\). The physical tile origin is the anchor multiple below the first address. With \(G(d)=2\lfloor d/2\rfloor\lceil d/2\rceil\), define
\[
V_A(0)=0,\qquad V_A(j)=\min_{i<j}\{V_A(i)+\min(m,\sum_{i<h\le j}K_h)\,G(D_{A,j})\}.
\]
The recurrence enumerates every contiguous final block. Deleting a separator between distances \(b,d\) costs \(2bd\le G(b+d)\). At fixed \(S\) an anchor wins exactly where its terminal value lies on the lower envelope of these functions, with ties retained. A switch between two shells occurs when their signed difference changes sign, allowing a tie boundary. The normalized sufficient test is \(V_A<m(m+1)\) on the covered head. Equal tile origins modulo all physical tile widths give identical grids and identical cost. The binding source cuts and their populations change with \(S\), even when the head-loss fraction changes little. [G2.47 grouped-cap recursion](../../Goldbach/Research/PairedContinuation/Batch13HeadHullSparsityAndLiftedVetoTransfers.lean)

## T2 · Twin refinement, scale crossings and composite characters

**A/B · Exactly when a finer cell repairs a failed floor.** On any clipped twin head in \([X,X+H]\), for a quotient cell \(j=\lfloor x/W\rfloor\) put \(s_j=A_j+B_j-n_j\), where \(A_j,B_j\) are counts of arm deaths. Then \(F_W=\sum(s_j)_+\). For aligned \(W_1\mid W_2\), in each coarse cell let \(P=\sum(s_j)_+\) and \(N=\sum(-s_j)_+\) over its fine children. The exact credit is
\[
F_{W_1}-F_{W_2}=\sum_{\rm coarse}\min(P,N).
\]
It vanishes precisely when no parent mixes children of opposite strict signs. With base floor \(h=n-|A|-|B|\), and any separately certified common-death lower bound \(J\), a coarse failure is repaired precisely when \(h+\max(J,F_{W_2})\le0<h+\max(J,F_{W_2}+\sum\min(P,N))\). Actual PA–PA is \(h+|A\cap B|\). The rule applies with either end cut through a cell.

**A/B · Defining \(\gamma_{\rm crit}\) on the actual window.** Fix the origin, clipping rule, \(\alpha\), physical endpoint \(Y>1\), a comparison scale \(X'\) (one decade earlier in the calibration), and a proposed exponent range \([a,b]\). Let \(R_{X,\alpha}(\gamma)\) be the normalized two-level G2.47 grouped charge with conductor cutoff \(\max(z,\lfloor Y^\gamma\rfloor)\). Define the stable set by
\[
{\cal S}=\{\gamma\in[a,b]:R_{X,\alpha}(\gamma)\le R_{X',\alpha}(\gamma)\}.
\]
Its first member and the first \(\gamma\) with \([\gamma,b]\subseteq{\cal S}\) are different possible thresholds. Either can be undefined. For comparing several offsets or scales take the intersection of their stable sets. **Exact algorithm for arbitrary real \(\gamma\).** Sort the union of endpoints \(a,b\) and \(\log p/\log Y_i\) of both scales, for active source primes with \(z_i<p\le\sqrt{Y_i}\). At a cut the source belongs to the lower level. Between consecutive cuts the two grouped charges are constant. Compare integer scores cross-multiplied by the two collapse denominators on each resulting cell and at \(b\). This gives the whole stable set and its terminal suffix. One may include inert or otherwise inactive primes as redundant cuts. Dependence on placement and on the comparison scale is necessary. A mesh by itself cannot establish a continuous threshold. [Physical sweep](t2gen.py) · [Exact cutoff-cell enumeration](critical16.py)

**A · Arbitrary product characters and short windows.** For a real quadratic character of a product of coprime local conductors, \(\chi(n)=\prod_{p\mid D}\chi_p(n)\) in the squarefree odd case. Let \(b(n)=1_{\chi(n)=\chi(n+2)=-1}\). For a list of offsets \(T\), with repetitions allowed, define
\[
C(T)=2^{-|T|}\sum_{\epsilon\in\{1,2\}^{T}}(-1)^{\#\{\epsilon=1\}}
\prod_{p\mid D}\ \sum_{r\bmod p}\ \prod_{t\in T}\chi_p(r+t)^{\epsilon_t}.
\]
It counts the shifts making every listed offset inert. Expand \(2\,1_{\chi=-1}=\chi^2-\chi\), then apply CRT to each expanded term. This keeps coupled signs across prime factors and handles a zero character at ramified addresses. The same proof uses local prime-power conductors for other real quadratic characters. This formulation counts actual physical copies even if a conductor shares a factor with the physical stride.

**B · Origin deficit on a subperiod.** For a fixed rough clip \(A\) in one of the 15 admissible mod-210 fibers, let \(X(u)=\sum_{n\in A}b(n+u)\). Then \(S_1=\sum_u X(u)=|A|C(0,2)\) and \(S_2=\sum_u X(u)^2=\sum_{a,b\in A}C(0,2,b-a,b-a+2)\). A phase-independent lower bound is
\[
\min X\ \ge\ \max(0,\lceil(S_1-\sqrt{(D-1)(D S_2-S_1^2)})/D\rceil).
\]
This follows by projecting one coordinate onto the zero-sum subspace and applying Cauchy–Schwarz. Direct minimization of the finite cyclic bitmap can sharpen it. For \(q\ge11,\ q^2\le n,\ n+2<q^3\), both arms \(q\)-rough with character \(-1\), any composite arm has exactly two distinct prime factors. This proves squarefree Model-B invariance. Subtract both arms' *active* inert and split LPF counts from the certified lower bound and add simultaneous composites once. A strict surplus suffices at that physical origin. An available split prime can have no owner on a given clip. An empty or negative floor is inconclusive. Neither a complete period nor a prime \(D\) enters these identities. The original R13a contraction has its own full-frame hypotheses. [Gate 4 source](../../TwinPrimes/Research/Gate4Mod210InertSmallFrechetBridge.lean)

## T3 · PrimeEX tower, an explicit uniform depth and certified spectral boundaries

**A · Tower and single-term threshold.** Put \(x=2\pi/(v\sqrt D)\), \(E_0(y)=\operatorname{erfc}(y)\), \(E_{k+1}(\sqrt{x})=\int_0^\infty E_k(\sqrt{xe^t})\,dt\). Write \(r^{PX}=\mu_{\square}*(1*\chi)\), the coefficient of \(\zeta(s)L(s,\chi)/\zeta(2s)\). For the negative fundamental quadratic character with positive class number \(h\), \(L_1=2\pi h/(w_D\sqrt D)\). The GRH45 series yields
\[
T_k(x)=\frac{\zeta(2)\sqrt{\pi x}}{2^{k+1}}\sum_{n\ge1}\frac{r^{PX}(n)}{\sqrt n}E_k(\sqrt{nx}),\qquad
M_D^{PX,(k+1)}(v)=\frac{2^{k+1}h\sqrt v}{\zeta(2)}(1-T_k(x)/L_1).
\]
In particular the exact one-term threshold is \(\zeta(2)\sqrt\pi\,yE_k(y)/2^{k+1}\), \(y=\sqrt x\). Below it the full tower value is negative. The chosen \(v\) lies strictly below one iff \(D>(2\pi/y^2)^2\). Positivity of all coefficients follows from their local Euler factors including ramified primes. [GRH45 series](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerEngine.lean)

**B · A finite sufficient depth for every such \(D\).** Write \(x_D=2\pi/\sqrt D\), \(c=\zeta(2)\sqrt\pi/2\). For any \(\delta>1/2\), \(\operatorname{erfc}(\sqrt t)\le e^{-t}\le(\delta/e)^\delta t^{-\delta}\). Each integration multiplies this majorant by \(1/\delta\). The local coefficients satisfy \(0\le r^{PX}(n)\le\tau(n)\), whose Dirichlet sum is \(\zeta(\delta+1/2)^2\). Therefore
\[
\sup_{x\ge x_D} T_k(x)
\ \le\
\frac{c(\delta/e)^\delta\,\zeta(\delta+1/2)^2\,x_D^{1/2-\delta}}
     {(2\delta)^k}.
\]
Taking \(\delta=1\) and the integral bound \(\zeta(3/2)<3\), **any** integer \(k\ge0\) satisfying \(2^k>9c/(eL_1\sqrt{x_D})\) guarantees strict positivity for every \(0<v\le1\). This sufficiency result uses \(L_1>0\) for the specified character and the actual \(D\). To select the minimal depth exactly, take the least \(k\) for which \(L_1>\max_{x\ge x_D}T_k(x)\). The maximum exists by continuity and exponential decay at infinity. Strict positivity persists under the positive log-integral. A certified negative sample below the candidate depth and a certified global upper envelope at that depth give a minimality certificate. Positivity of this PrimeEX tower supplies only its own channel in the Siegel problem. The source gate also uses ordinary tower boundary signs. [GRH45 scope theorem](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean)

**A/B · Iterated Mellin collar.** Write \(f_k(t)=M_D^{(k+1)}(e^{-t})\), \(f^{PX}_k(t)=\sum_{d\ge1}\mu(d)f_k(t+2\log d)/d\) on the physical half-line. For \(1/2<\sigma<1,\ \alpha=\sigma-1/2\), every order obeys
\[
\int_0^\infty e^{\alpha t} f^{PX}_k(t)\,dt =
\frac1{\zeta(2\sigma)}\int_0^\infty e^{\alpha t} f_k(t)\,dt
-\sum_{d\ge1}\frac{\mu(d)}{d^{2\sigma}}\int_0^{2\log d} e^{\alpha t}f_k(t)\,dt .
\]
Indeed \(|f_k(t)|\le C_{D,k}e^{-t/2}\) on \(t\ge0\) follows from the ordinary series and the same majorant. This licenses interchange and translation. The change of variable contributes \(d^{-2\alpha}/d=d^{-2\sigma}\). For a two-sided transform on a transported extension for which the full-line integrals and absolute exchanges exist, the translation is a bijection of the line. The interval removed on the positive half occurs with the opposite sign on the negative half. A reflected half-line extension must itself satisfy the transport law before this cancellation can be used. The half-line calculation at \(D=163\) tests the actual collar against an independently bounded Möbius series at six orders. [Tower transport and collar source](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean)

**A/B · Weil phase diagram.** Fix \(\alpha>0,\ t_j=t_0+j\Delta,\ N\ge1,\ H=\mathrm{lcm}(1,\ldots,B)\), or an ordinary conductor cutoff \(H\). Let \(A_{\rm arch}\) include the pole term, \(M_H=A_{\rm arch}-P_{\le H}\) be the prefix, and \(C_H\) a valid bound on the remaining operator norm. Then \(\lambda_{\min}(M_H)>C_H\) suffices for strict positivity on this frame. The exact prefix test boundary is \(\lambda_{\min}(M_H)=C_H\), equivalently the lowest eigenvalue of \(M_H-C_H I\) is zero. A negative test margin means this norm test fails. If \(\lambda_{\min}(M_H)<-C_H\), there is a negative direction even after the allowed remainder. At every \(p^e\), the \(k\)-free log-derivative coefficient \(1-k[k\mid e]\) and correction \(k[k\mid e]\) sum to one. Recombining them gives the same phase boundary for any \(k\ge2\). The filtered prefix is a different form.

For the GRH34 overlap normalization, the dimension-independent geometric Gershgorin margin is positive precisely at \(\alpha\Delta^2>\log3\) (25a). The positive Bochner floor \(\sqrt{\pi/\alpha}\exp(-\pi^2/(4\alpha\Delta^2))/\Delta\) tends to zero as \(\Delta\downarrow0\) (25b). For 25c, a vector with negative archimedean quadratic form and nonnegative prime subtraction, or one with positive archimedean form and prime/arch ratio \(>1\), supplies a negative direction. Under the additional Rayleigh upper/lower hypotheses in the source, \(\Delta<c_{\rm prime}/[\sqrt{\pi/\alpha}(4\alpha/\pi^2)]\) suffices for exhaustion. These are distinct boundaries. The spacing criterion alone cannot classify the full Weil prefix. In the Gaussian experiment the pulse damping is \(e^{-(t_i-t_j)^2/(8\alpha)}\); the tail uses the actual maximum row sum for this matrix. The Chebyshev–Abel majorant is finite here for \(\alpha\log H>1/2\). [Guard hypotheses](../../RiemannHypothesis/Research/AllDimWeilToeplitzSpectralAndSquarorialEngine.lean)

## T4 · Offset aperture, changing donor windows and bilateral square extinction

**A/B · Minimum aperture from physical clocks.** For even \(E\), odd upper origin \(u_0\), rows \(u_j=u_0+2j\) with both \(u_j,E-u_j\ge2\), let \(P_j=\mathrm{PA}(u_j)\mathrm{PA}(E-u_j)\). Write \(A=N!,\ a=At+r,\ E=Ah+b\). The complement tuple is \((h-t-[r>b],(b-r)\bmod A)\). The lower clock solves \(At\equiv-r\bmod p^e\), the upper \(At\equiv E-r\bmod p^e\), and an external source has F37 phase shift \(EA^{-1}\bmod p^e\). Gcd reduction gives the correct internal period. Each PA bit is the absence of square-onset strikes for an endpoint \(\ge2\). Where a qualifying row exists,
\[
W_{\min}=2(1+\min\{j:P_j=1\}),\quad
W_{\min}(E,u_0+2s)=2(1+\min\{j\ge s:P_j=1\}-s).
\]
If the set is empty, put \(W_{\min}=\infty\). Equivalently, a given width works exactly on the union of offset intervals \([u-w+2,u]\) on the odd lattice over physical winning \(u\), with aperture validity checked at both ends. This describes all offset changes between consecutive winners. For an allowed family of even k-orial widths choose the first one at least \(W_{\min}\), if present. Width alone cannot determine the answer.

On the lower PA donor, take a rough upper screen with \(1<u<(z+1)^3\), retaining small prime self-headers. Every surviving upper composite is \(pq\) with unique \(p=\mathrm{LPF}(u)\le q=\mathrm{GPF}(u)\); equality gives a prime square. Then \(F=W+U_{\ne}+U_{=}\), \(W=F-U\). In any prefix a strict rational upper bound \(U/F<1\) suffices when \(F>0\). For a predictive sufficient debit on a prefix, for each \(p>z\) up to the square root, clip \(q\) to \([\max(p,\lceil u_0/p\rceil),\lfloor(u_0+w-2)/p\rfloor]\); count allowed odd \(q\), or prime cofactors and donor congruence filters for a tighter cap. Summing these counts bounds \(U\) from above by the unique-product construction. If this sum is below a certified \(F\) lower bound it gives an upper envelope on \(W_{\min}\). E00/E06 share the bilateral mod-3 clearance. E04/E10 have no pure square on odd paired units clearing 3. E02/E08 use the two-arm ladder below. [Mod-12 and F37](../../Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean)

**A/B · An uncovered-lag test at any factorial promotion.** On the intersection of the two physical donor domains let \(R\) count released winners, \(B\) blocked winners. Let \(J\) count winners in the incoming-only domain and \(K\) winners in the outgoing-only domain. Disjoint set subtraction gives
\[
W_{\rm new}=W_{\rm old}+R-B+J-K .
\]
Thus \(W_{\rm old}+R_{\rm lo}+J_{\rm lo}>B_{\rm hi}+K_{\rm hi}\) suffices on every proposed new lag, including \(H+2h\) and a change from \(N!\) to \((N+1)!\), when those four bounds are valid on that very transition. The pinned upper law \(R_{H+2h}(i+h)=R_H(i)\) follows from \(R_H(i)=H-1-2i\). Under \(4\mid H,\Delta,\ \Delta\le2H\), the midpoint core grows by \(\Delta/2\) and the overlap has width \(H/2-\Delta/4\). An exposed strip contains further physical rows; its debit and release appear in the formula. For a fixed domain the two boundary terms vanish. [Ratchet and promotion](../../Goldbach/Research/PairedContinuation/GoldbachJ1PromotionSeamAndModelBPincerBridge.lean)

A stronger sufficient test uses only old PA–PA donors. Intersect the old winners with the incoming donor domain to obtain the reserve per physical offset. For target increment \(d\), visit primes in ascending order up to the square root of the largest new upper endpoint. At source \(p\), take the remaining donors satisfying \(a\equiv E+d\pmod p\) and \(a\le E+d-p^2\). Remove them once and call their number \(b_p\). If \(p\mid d\), such a hit would force the old prime upper endpoint to equal \(p\); this excludes the whole row when all old upper endpoints exceed \(p\). The exact retained reserve is \(W_{\rm old}-K-\sum_p b_p\). A positive reserve proves the new lag using the old winner set and predicted shifted phases alone. Releases and new donors can only increase its count. At a fixed physical donor the same test propagates to any finite list of shifts by applying it to each required shift. A guarantee over all growing factorial frames needs a bound uniform in those frames.

**A/B · Exact bilateral E02/E08 ladder.** For \(N\ge3\), \(M_N=4\prod_{p\le N}p=8\cdot3\prod_{5\le p\le N}p\). Work on the physical phase set of odd bilateral units with \(a\equiv E-a\equiv1\bmod3\). Count all lanes \(T\), lower square-residue lanes \(S\), and simultaneous square-residue lanes \(J\). Upper square lanes also number \(S\) on a complete period, by reflection. For the \(8\cdot3\) base the triple is \((4,1,[E\equiv2\bmod8])\). For each prime \(p\ge5\), \(e=E\bmod p\), with Legendre symbol \(\chi\), multiply componentwise by
\[
\begin{aligned}
t_p&=p-1-[e\ne0],\\
s_p&=(p-1)/2-[\chi(e)=1],\\
j_p&=\begin{cases}(p-1)[\chi(-1)=1]/2,&e=0,\\
(p-2-2\chi(e)-\chi(-1))/4,&e\ne0 .
\end{cases}
\end{aligned}
\]
For \(e\ne0\), expand the two residue indicators outside \(0,e\) and use \(\sum_a\chi(a(e-a))=-\chi(-1)\). This last relation follows by counting solutions to \(y^2=b^2-d\) for nonzero \(d\) after completing the square, or by \(a/(e-a)\) permuting all residues except \(-1\) as \(a\ne e\) varies. For \(e=0\) simultaneous squares require \(-1\) to be a square. CRT multiplies the local counts. **The number of lanes immune on both arms is \(T-2S+J\)**. Since \(s_p/t_p\le2/3\), its fraction is at least \(1-\tfrac12(2/3)^{\pi(N)-2}\) uniformly on these two even families. The exact fraction also depends on the target phases at the primes. On a clipped interval weight each surviving residue by its exact number of physical copies. A square residue describes a possible square. Other composite species still have to be charged. The signed twin map \(r\mapsto2+r^2\bmod30\) sends the eight units to \(\{3,21\}\) under its own signed convention. [Square-ladder source](../../Goldbach/Research/PairedContinuation/Mod12SquareGroupExtremisCert.lean)

**A/B · What Model-B and the Catalan ratio recover.** On the cubic donor carrier with unit weights, write \(T_{-1}\) for the mirrored twist. The squarefree PA and distinct \(pq\) rows have weight \(+1\); the powered rows have weight \(-1\) and are exactly prime squares. For \(F>0\),
\[
W/F=1-U/F=(F+T_{-1})/(2F)-U_{\ne}/F .
\]
All terms are on the same physical carrier. For any additional row weight the indicator identity remains valid by linearity. For paired Catalan retain \(s_j=\chi_4(a_j)\chi_4(E-a_j)\), \(b_j=1/[a_j(E-a_j)]^2\). For a selected species use signed prefixes \(A_i=\sum_{j\le i}s_j\); the weighted sum equals \(\sum_i A_i(b_i-b_{i+1})\), \(b_{n+1}=0\). Bound each term by the prefix extrema, reversing them for negative coefficients. For a ratio of two such sums use the minimum and maximum of the four rational endpoint quotients provided the denominator enclosure excludes zero. The six uncollapsed OMC counts on a full window are \(n,l,u,l-w,n-l-u+w,w\). Changing from an unweighted card to a signed sum requires changing every debit as well. [G2.51 Model-B, chiral weights and pincer](../../Goldbach/Research/PairedContinuation/GoldbachOMCCatalanSmoothFlickerPincerBridge.lean)
