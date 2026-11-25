# Batch 6 arithmetic identities and verification domains

## All admissible parameters

### Guarded cubic carriers and oriented OMC conservation

Let \(E\) be even. Let the lower carrier consist of odd physical addresses \(a\) whose reflected addresses \(b=E-a\) are at least two. The lower donor bank contains the primes on that carrier. Let \(F\) be the subset of these donors for which every prime \(\le z\) clears the upper arm. If \(E<(z+1)^3\), every composite upper address on \(F\) has exactly two prime factors counted with multiplicity. Its least factor is the unique square-onset guarded prime, including on prime squares. Thus \(P_2=P_3=0\), \(U\) counts distinct struck donors, and \(W=|F|-U\). The least and greatest factor fields are disjoint owner maps within their respective roles. Raw proper strike multiplicity is a separate field.

On the full physical carrier the four disjoint membership classes give \(|A_{\rm miss}|=|P_{\rm low}|-W\) and \(|CC|=|W_{\rm win}|-|P_{\rm low}|-|P_{\rm up}|+W\). The oriented Catalan sum is \(2|\{a\in W:a\equiv1\bmod4\}|-W\). Each witness is a pure PA–PA pair. If \(p\mid E\) and a lower prime \(a\) is hit by \(p\mid E-a\), then \(p\mid a\) and \(a=p\). The resonant channel therefore has size at most one. [G2.37 cubic and GPF identities](../../Goldbach/Research/PairedContinuation/CubicStrikeGPFPeelAndRungCover.lean#L214) · [G2.38a resonant cap](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L87)

### Exact boundary atom and Abel transfer

For a finite conductor list \(p_1<\cdots<p_m\), \(F>0\), and a reference \(B_i\), the least nonnegative boundary atom is
\[
b_*=\max\left(0,\max_{1\le i\le m}\left[\frac{A_{\rm nr}(i)}{F}-B_i\right]\right),
\]
where \(A_{\rm nr}(i)\) is cumulative nonresonant strike mass. The maximum is necessary for every feasible nonnegative atom and suffices for every prefix. Equal prefix and reference values give equal binding residuals even at different conductor indices. The convention \(w_{m+1}=w_m\) gives
\[
 \frac{\sum_i n_i w_i}{F}\le b_* w_1+B_m w_m+
 \sum_{i<m}B_i(w_i-w_{i+1}) .
\]
This follows by exact Abel summation since the weight differences are nonnegative. The logarithmic reciprocal profile \(w_i=\log(E/p_i)/\log(E/z)\) is decreasing. Its terminal value is below one for \(z<p_m<E\). Dividing all weights by \(w_m\) gives terminal value one. The upper bound with these normalized weights dominates the unweighted nonresonant strike mass. Adding \(U_{\rm res}/F\) yields a witness-floor transfer. The constant weight \(1\) yields the direct floor \(W\ge F(1-b_*-B_m)-U_{\rm res}\). [G2.36 discrete Abel and rational pincer calculus](../../Goldbach/Research/PairedContinuation/DiscreteAbelAndPincerCalculus.lean) · [G2.38a boundary atom and witness transfer](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L58)

### Fixed-arm reserve energy and step conservation

For a nonempty count sequence \(X_t\) on the fixed arm let \(A=\sum X_t\), \(B=\sum X_t^2\), and \(V=JB-A^2\). Cauchy–Schwarz on the other \(J-1\) points shows that a zero forces \(A^2\le(J-1)B\). For \(J\ge1\), \((J-1)B<A^2\) is equivalent to \((J-1)V<A^2\). For \(J\ge2\), \(A\le Jk\), and at least one \(X_t\ge k\), put \(A-k=(J-1)q+r\), \(0\le r<J-1\). Then \(B\ge k^2+(J-1)q^2+r(2q+1)\). The sharp balanced configuration takes one entry \(k\) and the remaining entries \(q\) or \(q+1\).

For \(X=F-Y\) at any integer center \(c\), the energy is
\[
 \sum(X-c)^2=\sum(F-c)^2+\sum Y^2-2\sum FY+2c\sum Y.
\]
The floor \(c-\lfloor\sqrt{\sum(X-c)^2}\rfloor\) holds pointwise. In the witness channel \(Y=U\), and in the strike channel \(Y=W\). An exact physical partition into nonempty children of sizes \(J_1,J_2\) satisfies \(J_1J_2V=JJ_2V_1+JJ_1V_2+(J_2A_1-J_1A_2)^2\).

For each transition, let release count additions to the set and block count removals. Then \(X_{t+1}-X_t=\mathrm{Rel}_t-\mathrm{Blk}_t\). If an external least owner \(q\) persists at the same fixed donor, it divides the signed target displacement. Consequently prime \(q\ge5\) has zero persistence on signed steps of magnitude \(2\) or \(4\). Steps \(420\) and \(4620\) retain only their respective eligible external prime divisors. With \(D=\sum(\mathrm{Rel}_t-\mathrm{Blk}_t)^2\) the pointwise Newton bound is
\[
 6(JX_t-A)^2\le J(J-1)(2J-1)D.
\]
Thus \(J(J-1)(2J-1)D<6A^2\) guarantees strict positivity when \(X_t\) is a count. Singleton cells have \(D=V=0\). A positive constant sequence has infinite squared mean-to-standard-deviation ratio and undefined Newton tightness \(0/0\). [G2.38a reserve metrics and cyclic pincer](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L224) · [H3 fixed-arm ownership](../../Goldbach/Research/PairedContinuation/OwnerPersistenceAndCenteredReplayCover.lean#L74) · [G2.38b narrow-bank geometry and escape](../../Goldbach/Research/PairedContinuation/NarrowBandClusterAndFrobeniusEscape.lean)

### Periodic CRT energy and a clipped cyclic arc

After removing locked residues, let \(D\) be the remaining fixed donors and let \(\mathcal P\) be the primes governing the earlier square-active clocks. For a complete CRT period the first moment of the cleared donor count is
\[
 f=|D|\prod_{q\in\mathcal P}(1-1/q).
\]
For two donor addresses \(a,b\), the joint clearance probability is
\[
 g(a,b)=\prod_{q\in\mathcal P}\frac{q-2+\mathbf 1_{q\mid(a-b)}}{q}.
\]
Counting the distinct forbidden residues modulo each \(q\) proves the product, including the diagonal. The second moment \(g\) sums \(g(a,b)\) over ordered pairs. Conditioning on the child residue \(u\bmod p\) replaces \(D\) by \(D_u=\{a\in D:a\bmod p\ne u\}\) and removes \(p\) from \(\mathcal P\). For \(w_u=g_u-2cf_u+c^2\), the periodic energy main term on a \(J\)-point progression is \(J\bar w\). If \(J=kp+s\) and the progression stride is coprime to \(p\), its residual arc is \(\epsilon=\sum_{\rm arc}w_u-s\bar w\). This equals \(s(p-s)/p\) times the difference between the arc mean and its complementary mean when \(0<s<p\). Consequently \(|\epsilon|\le s(p-s)(\max w-\min w)/p\), with exact zero at \(s=0\). The observed early energy decomposes into periodic main plus arc plus the signed remaining tail. The energy split above then adds the signed late correction. [v19 pair potential and phase-arc proof](../5UP_Joint_Clearance_Pincer_v19/REPORT.md) · [G2.38a cyclic pincer](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L617)

For distinct donor addresses, factor the pair probability as \(D_2\prod_{q\mid(a-b)}(1+1/(q-2))\) with \(D_2=\prod(q-2)/q\). For nonnegative \(a_i\) and \(C=\prod(1+a_i)\), \(S=\sum a_i\) satisfies \(S\le C-1\le S(1+(C-1)/2)\). To verify the upper inequality, each square-free product of degree at least two appears at least twice in \(S(C-1)\). This gives rigorous residual enclosures using exact per-prime collisions and an upper cap on \(C\). On the odd lattice each residue class for an odd \(q\) has spacing \(2q\), giving at most \(\lfloor\operatorname{span}/(2q)\rfloor\) other addresses per donor in that class.

### Legendre clipped phase and quadratic sawtooth

For an open Legendre shell \(J\) of width \(W=2s\), let \(V(z)=\prod_{p\le z}(1-1/p)\). Suppose each considered odd product \(pq\) exceeds \(W\) and the square-onset guard is active throughout the shell. With \(L_o\) the first odd address, the hit index is \(j_0=(-L_o 2^{-1})\bmod pq\) on the odd carrier. The pair contributes \(\mathbf 1_{j_0<W/2}\), and the signed excess is this indicator minus \(W/(2pq)\). Denote by \(N\) the sum of those indicators, \(P\) the same census on \(T_z\), and \(R=\sum W/(2pq)\). On any such pair set the following is an exact identity:
\[
 P-2V(z)R =
 (P-\delta N)+(\delta-2V(z))N+2V(z)(N-R),\qquad
 \delta=\frac{|T_z|}{W/2}.
\]
The first term measures the pair-specific change in rough density. The second is the shell-wide rough density shift. The last is the pure quotient-phase term. The decomposition is additive over pair bins and shells.

The periodic correction to the Legendre conductor count is
\[
 A_p(s)-2s/p=\bigl((s^2\bmod p)-((s^2+2s)\bmod p)\bigr)/p .
\]
Its sum over a complete period is zero since \(s^2+2s=(s+1)^2-1\) and the quadratic residues shifted by one contribute exactly one wrap at the unique zero of the square over the prime field. The cyclic pincer applies to this correction. The square-root anchor ratio on every open Legendre shell is one since \(\lfloor\sqrt{(s+1)^2-1}\rfloor=s=\sqrt{s^2}\). The GRH14 identity writes the lcm jump as the product of shell primes and the base primes of all odd proper prime powers on the open shell. A strict jump after division by the proper-power contribution gives a prime in that shell. [G2.33 quadratic sawtooth](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean#L600) · [H1 guarded bipartite lower bound](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L160) · [GRH14 open-shell jump](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L252)

## Verified finite domains

- **T1.** All six Mod-12 rails at each of seven scale anchors from \(10^6\) through \(5\cdot10^8\), 42 targets and 35,334 guarded conductor rows. Each minimal atom is stored as its exact binding expression plus an outward interval of denominator \(2^{96}\). A separated maximal interval identifies a binding jump, with any equal discrete prefix retained explicitly. The finite floors include the exact resonant contribution. The optional \(10^9\) owner board requires approximately 3 GB for its two uncompressed owner columns alone.
- **T2.** Four strict factorial frames, each with all \(2,520\) even targets and fixed \(\Delta=5040\), all stride-12, Mod-420, and Mod-4620 cells, plus the bijective ratchet. The periodic calculation retains the exact CRT formula and the signed remaining tail. Narrow-bank pair potentials use directed summation over all ordered donor pairs. Full-bank pair potentials use directed difference enclosures, with explicit source-collision histograms through \(397\) at the selected historical cells. Ratchet phase arcs use the three stride-6 substreams. Historical comparison keeps each \(E_t\) fixed and uses the parent factorial \(V\) on a translated A.7 frame for the full bank. The translated frames and the strict factorial frames have separate labels. Results at the prospective Buchstab centers and at the legacy complete-period mean center are separately identified.
- **T3.** 128 consecutive-shell observations distributed across five 24-shell blocks and one eight-shell block. Every tested ambient-dense pair lay above the full shell width and had a fully active guard in the shell. All tested odd proper-power event lists were empty. The three phase/conditioning terms were enclosed by directed rational arithmetic. The independent check ran eight direct quotient fixtures and 1,049 complete sawtooth period fixtures. The observed signs, fractions of the shell prime count and M4 floors belong to these blocks.

The prospectively determined Goldbach rows retain \((|W_{\rm win}|,|P_{\rm low}|,|P_{\rm up}|,|A_{\rm miss}|,|CC|,W)\) and \(\chi_4\) for the same physical intersections. The Mod-12 rail pairs are \(E00/E06\), \(E04/E10\), and \(E02/E08\). The receipts record their centered couplings \(W--\), \(W-+\), and \(W++\) through the shared project mapping.
