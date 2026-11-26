# Batch 8 arithmetic identities and finite domains

## All admissible parameters

### Guarded Legendre edges and cofactor counts

In the open shell \(s^2<b<(s+1)^2\), let \(L_o\) be the first odd address and write the odd carrier as \(L_o+2j\) for \(0\le j<s\). For an odd product \(m=pq>s\), the unique candidate index is \(j_0=(-L_o\,2^{-1})\bmod m\). A guarded hit occurs precisely when \(j_0<s\) and \(p^2,q^2\le L_o+2j_0\). The two statements follow from coprimality of 2 and \(m\) and uniqueness in a clip shorter than \(m\).

For \(p,q>z\), the early prime divisors of \(b=pqk\) are exactly those of \(k\). When \(z<k<(z+1)^2\), the early screen clears exactly when \(k\) is prime, since a composite with two factors greater than \(z\) is at least \((z+1)^2\). The odd regime \(3\le k\le z\) is fully struck. Regime \(k=1\) clears the early screen, and on the ordered H1 pair bank \(p\le c<q\) it has zero *guarded* incidence since \(pq<q^2\). Regime \(k\ge(z+1)^2\) is empty when \(b<(z+1)^4\). This distinction preserves semiprimes in the one-owner channels while keeping the bipartite term square-guarded. [G2.39 modular hit](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L191) · [H1 guard and wide-band balance](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273)

For integer \(K\ge18\), the Rosser–Schoenfeld bounds supply at least
\[
 G_K=\max\left(0,\left\lfloor\frac{2K-1}{\log(2K-1)}\right\rfloor+1
     -\left\lceil \frac{1.25506(K-1)}{\log(K-1)}\right\rceil+1\right)
\]
primes in \([K,2K)\). Using the upper log for the first term and the lower log for the second preserves the direction of the lower bound. Write \(a_K\) for the odd count of the band. Each odd cofactor \(k\ge K\) occurs as a hit at most \(\lceil s/K\rceil\) times, because each hit uses an odd multiple of \(k\) and its quotient \(pq\) has unique ordered factorization into the two disjoint prime bands. Consequently
\[
 \max(0,N_K-(a_K-G_K)\lceil s/K\rceil)\le P_K .
\]
The density expression \(N_KG_K/a_K\) is a separate weighted calibration. Its local validity is checkable by the small-cofactor prime alphabet. The multiplicative model weights each pair by the clipped length of \(J\cap[Kpq,2Kpq)\) divided by \(2pq\), so it can be evaluated from pair support and exact endpoints. The signed model residual is the sum of \(P_K-C_{\rm hit}(K)\) and \(C_{\rm hit}(K)-C_{\rm mult}(K)\). [Rosser and Schoenfeld, Corollary 1](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

For the tested open-shell geometry, the H1 exact count is \(T-A-B+P_{\rm dense}+P_{\rm sparse}\). A directed lower bound for either edge budget transfers to a lower bound on the same carrier. The square-root anchor equals \(s\) at both \(s^2\) and \((s+1)^2-1\). [H1](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L273) · [GRH14 anchor jump](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L252)

### Signed conditional energy on a fixed Goldbach arm

After removing the locked conductor residues and conditioning on \(u\bmod p\), let \(D_u\) denote the remaining donor bank and \(Q_p\) the other early, unlocked primes. The CRT first and second moments are
\[
 f_u=|D_u|\prod_{q\in Q_p}(1-1/q),\qquad
 g_u=\sum_{a,b\in D_u}\prod_{q\in Q_p}\frac{q-2+\mathbf1_{q\mid a-b}}q .
\]
The ordered diagonal uses the first-moment weight. Writing \(g\) for the full ordered sum, \(r_u\) for the sum with one endpoint in the erased phase, and \(i_u\) for both endpoints in that phase gives \(g_u=g-2r_u+i_u\). A symmetric difference convolution gives \(r_u\). Phase-restricted autocorrelation gives \(i_u\). Packed integer multiplication recovers the coefficients exactly when the radix is larger than every coefficient. The directed weight table at scale \(2^{80}\) propagates its worst per-pair width to the conditional moment by multiplication by \(|D_u|^2\).

For a stride coprime to \(p\), the weights \(g_u-2cf_u+c^2\) give the complete-period main plus the clipped cyclic arc. Define the signed tail as the clipped early energy minus their conditioned periodic sum. On the physical cubic carrier, \(W=F-U\) gives
\[
 \sum(W-c)^2
 =\underbrace{(\text{main}+\text{arc}+\text{tail})}_{\sum(F-c)^2}
  +\sum U^2-2\sum FU+2c\sum U.
\]
A positive \(c-\lfloor\sqrt{\sum(W-c)^2}\rfloor\) certifies that integer witness floor on the whole cell. Keeping the main and tail linked by the same conditioned quantity preserves their exact cancellation. Adding independent interval upper endpoints gives another valid, potentially weaker upper bound. [G2.38a fixed-center transfer](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L287) · [G2.39 bounded products and odd spacing](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L686)

### Valuation, square guards, and conductor cancellation

On \(F\) with all upper endpoints above \(z\) and \(E<(z+1)^3\), a screened composite is \(pr\) for primes \(p,r>z\). It has one proper square-onset owner, the least of \(p,r\). The \(e\ge2\) channel is the pure square \(p^2\). The \(e=1\) channel has distinct prime cofactor \(r\). If a bank is frozen at an earlier target while the upper phase moves, raw guarded rays may also have an \(e=1\) composite cofactor or \(e\ge2\) with an earlier cofactor. These are separate raw ray data. A resonant \(p\mid E\) has at most one prime donor \(a=p\), and at most two such distinct \(p>z\) divide \(E\) under the cubic cap.

For a nonresonant conductor, define \(\lambda_p=n_p/[n(p-1)]\) after square clipping and removal of its self-header. Write \(\Phi(x)=(x/n-\lambda_p)_+^2/\lambda_p\) when \(\lambda_p>0\). If \(h=\ell+s+e\) counts the linear, square, and composite-cofactor cases, then
\[
 \Phi(h)=\Phi(\ell)+[\Phi(\ell+s)-\Phi(\ell)]
                   +[\Phi(\ell+s+e)-\Phi(\ell+s)] .
\]
Every contribution is nonnegative, with the ordering fixed as written. Empty clips give zero. Weighted Cauchy–Schwarz bounds the tail sum by \(B+\sqrt{BV_+}\), with \(B=\sum\lambda_p\), \(V_+=\sum\Phi(h_p)\), plus the resonant share where applicable. The class contraction \(\sum_r|\sum_{p\in r}d_p|/\sum_p|d_p|\) measures cancellation of the **signed** excess \(d_p=h_p/n-\lambda_p\). This is a separate quantity from the sum of its nonnegative squared contributions. Histogram flatness is \(\max_r|H_p(r)-n_p/(p-1)|/\sqrt{D_p}\), with its square expressible as an exact rational. [G2.37 cubic identity](../../Goldbach/Research/PairedContinuation/CubicStrikeGPFPeelAndRungCover.lean#L214) · [G2.39 total resonance](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L508) · [v23 energy receiver](../5UP_Consolidation_v23/REPORT.md)

### Factorial phases, coset defects, and renewal

For an external prime power \(m=p^e\) coprime to the factorial anchor \(A\), the lower slot phase solving \(At+r\equiv0\bmod m\) is \(-rA^{-1}\). The upper phase solving \(E-At-r\equiv0\bmod m\) is obtained by adding \(EA^{-1}\). The square guard is applied in physical coordinates. For lower and upper dense-clear indicators \(B_l,B_u\) and first-owner defects \(D_l,D_u\), multiplication of \((B_l-D_l)(B_u-D_u)\) on each ordered legal lane gives \(W=C_\rho-LF_\rho-LR+X\). Physical clip motion obeys \(\Delta W=\mathrm{Rel}-\mathrm{Blk}+\mathrm{Enter}-\mathrm{Exit}\). The prefix-minimum summaries compose by \((S,m)\circ(T,n)=(S+T,\min(m,S+n))\).

At reset \(H\) and lag \(s\), the common one-arm coordinates are \(a=3+2(s+j)\) and \(b=H-1-2j\), so \(a+b=H+2+2s\). On reset by \(\Delta=2k\), the upper slot transports by \(j\mapsto j+k\) and its physical \(b\) stays fixed. Midpoint and extremis choices restrict this same address identity to their respective clips. Factorial promotions preserve the physical arm and re-express its quotient and residue. The modular phase identity applies to factorial, K-orial, or Squarorial anchors under the stated coprimality condition.

The physical six-cardinality OMC ledger retains pure PA–PA \(W\) and the lower-arm oriented sign \(2|\{a\in W:a\bmod4=1\}|-W\). LPF, GPF, and raw hit multiplicity keep separate roles. The Mod-12 families remain \(E00/E06\), \(E04/E10\), and \(E02/E08\). [F37 phase inversion](../../Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean#L487) · [FactorialCosetOMCRatchet](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean#L349) · [H3 ownership and renewal](../../Goldbach/Research/PairedContinuation/OwnerPersistenceAndCenteredReplayCover.lean#L132)

### Twin cubic transfer, bilateral H1, and signed square immunity

For twins \(x=6k-1,x+2=6k+1\), an odd prime \(p>3\) forbids the two distinct phases \(6k\equiv\pm1\bmod p\). The PA-on-one-arm cubic receiver has the same one-owner identity on the other rough arm, in either orientation. Distinct prime endpoints separated by two give no odd resonant conductor shared between the arms.

On the bilateral fourth-root-rough carrier let \(J_{\rm both}\) count sites with two composite endpoints from the two LPF maps. Inclusion–exclusion gives \(W=T-T^--T^++J_{\rm both}\), with \(T^\pm\) the respective composite marginals. For each arm let \(a,b\) count its guarded distinct sources in the two H1 bands. When \(a+b\le3\), \((1-a)(1-b)\) is a lower bound on its prime indicator. Thus
\[
 T-\sum_{\pm}(A_\pm+B_\pm)+\sum_{\pm}(P_{{\rm dense},\pm}+P_{{\rm sparse},\pm})
 +J_{\rm both}\le W.
\]
Equality holds when both pointwise H1 receivers are exact. The CC term is a disjoint ownership count with one contribution per paired address.

For the signed post-\(!0\) obstruction \(2-x=-r^2\) with \(r\) coprime to 30, \(x\equiv 3,21\bmod30\), outside all eight unit lanes. The physical lower twin rail also excludes positive squares because its residue is \(5\bmod6\). Positive upper-rail squares at \(1\) or \(19\bmod30\) are allowed. [#149 signed Mod-30 theorem](../../TwinPrimes/SignedPolignacTwinBridge.lean#L175) · [Twin lower-rail square immunity](../../TwinPrimes/TwinLowerRailSquareImmunityWeld.lean) · [H1 arbitrary-width lower receiver](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L243)

## Verified finite domains

- **Legendre.** Six scale blocks and 128 open shells, with exact sparse and dense regime counts, directed dyadic density comparisons, and independently reconstructed sparse/dense quotients on six fixtures.
- **Goldbach.** All 42 full-half targets through \(5\cdot10^8\), the frozen phase census at \(11!\)–\(13!\), full directed CRT interval grids at \(11!\)–\(14!\), and separately identified exact convolution cells including the complete \(11!\) stride-420 grid. The \(9!\) extremis sweep uses both parent and child clips and tests a \(10!\) promotion on the same preselected 500 worst targets.
- **Twin primes.** Eight wide windows and four single open square shells, with both cubic orientations, all physical Mod-30 lanes, and exact bilateral LPF owner credit. The signed square theorem and the physical square measurements have explicit separate coordinates.
