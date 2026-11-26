# Batch 7 arithmetic identities

## All admissible parameters

### Guarded cubic tail, self-headers, and one-sided energy

Take a positive screened bank \(F\) of prime donors, with \(n=|F|\). The reflected endpoint \(b=E-a\) lies above \(z\) and at most \(E<(z+1)^3\). Every composite \(b\) clearing the primes at most \(z\) has two prime factors counted with multiplicity. The least prime is its unique square-active conductor, including when the two factors coincide. Thus \(P_2=P_3=0\) and \(W=n-U\). If a carrier reaches a prime header at or below \(z\), retain that header before applying this tail statement. When \(p\mid E\), any struck prime donor in that channel equals \(p\). At most two distinct primes greater than \(z\) divide \(E\) under the cubic cap, giving \(U_{\rm res}\le2\). [G2.37 cubic identity](../../Goldbach/Research/PairedContinuation/CubicStrikeGPFPeelAndRungCover.lean#L214) · [G2.38a resonant cap](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L87) · [G2.39 total resonant cap](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L508)

For nonresonant conductors with positive reference weights \(\lambda_p\), define \(B=\sum_p\lambda_p\), \(d_p=h_p/n-\lambda_p\), and \(V_+=\sum_p(d_p)_+^2/\lambda_p\). Weighted Cauchy–Schwarz gives
\[
 \frac{U}{n}\le\frac{U_{\rm res}}n+B+\sqrt{BV_+}.
\]
For \(B>0\) and \(g=1-U_{\rm res}/n-B>0\), the exact sufficient threshold is \(V_+<g^2/B\). With an empty nonresonant sum, compare \(U_{\rm res}\) directly to \(n\). With the square-guarded reference, a zero-weight bin has \(n_p=h_p=0\) and contributes zero. The square-guarded and unclipped certificates follow from the same inequality. [v23 result B](../5UP_Consolidation_v23/REPORT.md)

For \(p\nmid E\), put \(F_p=\{a\in F:a\le E-p^2,\ a\ne p\}\), \(n_p=|F_p|\), and \(H_p(r)=|\{a\in F_p:a\equiv r\bmod p\}|\) on \(1\le r<p\). With \(C_p=\sum_r\binom{H_p(r)}2\),
\[
 D_p=\sum_r\left(H_p(r)-\frac{n_p}{p-1}\right)^2
     =n_p+2C_p-\frac{n_p^2}{p-1}.
\]
The identity comes from expanding the square and using \(\sum H_p=n_p\). Since the centered entries sum to zero, the largest squared component is at most \(\frac{p-2}{p-1}D_p\). This gives the guarded one-sided energy bound \((p-2)D_p/(nn_p)\). The unclipped positive deviation is at most the clipped positive deviation since \(n_p\le n\), yielding the bound \((p-2)D_p/n^2\).

For a single frozen bank and guard, if a progression step is coprime to \(p\) then the cell average of the guarded two-sided energy is bounded by
\[
 \frac{\lceil J/p\rceil}{J}\frac{p-1}{nn_p}D_p .
\]
Each nonzero residue is visited at most \(\lceil J/p\rceil\) times. The zero phase is omitted from this energy sum and the original \(J\) denominator is retained. On \(J\le p\) this gives the sharp counting factor \(1/J\). The expression \(\min(1,p/J)\) is a valid relaxation on the tested \(J\le12<p\) cells. The multiplicity bound handles arbitrary \(J\). [G2.38a cyclic phase arcs](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean#L617)

### Complete-period conditional moment and source collisions

For a fixed donor set with the locked-clock residues removed, condition on the external conductor \(p\) at phase \(u\). Remove the donors in that phase to form \(D_u\). Over the other unlocked prime clocks \(\mathcal Q\), the exact first moment is \(f_u=|D_u|\prod_{q\in\mathcal Q}(1-1/q)\). The exact second moment is the sum over ordered \(a,b\in D_u\) of
\[
 w(a-b)=\prod_{q\in\mathcal Q}\frac{q-2+\mathbf 1_{q\mid a-b}}q.
\]
The diagonal equals the single-donor probability. For distinct donors, factor \(w(d)=D_2\prod_{q\mid d}(1+1/(q-2))\) with \(D_2=\prod_{q\in\mathcal Q}(q-2)/q\). For any odd \(q\), collisions in one residue class have odd-lattice spacing \(2q\). The square-free product pincer bounds a remaining collision product in terms of its linear sum and a cap. Empty conductor sets give unit product and zero correction. [G2.39 collision and spacing bounds](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L686)

The exact conditional contraction can also be computed from a convolution. Let \(g\) be the ordered-pair sum on the whole active donor set, \(r_u\) the sum from one endpoint restricted to phase \(u\), and \(i_u\) the sum from both endpoints in that phase. Then \(g_u=g-2r_u+i_u\). Batch 7 gets \(r_u\) by convolving the donor indicator with the symmetric difference kernel and \(i_u\) by phase-restricted autocorrelation. For integer encoding, a radix above every coefficient gives the exact product coefficients by digit extraction. Directed rounding on the difference kernels gives a maximum per-pair error, and multiplying that error by \(|D_u|^2\) gives a conditional enclosure. For each center \(c\), the weights \(g_u-2cf_u+c^2\) have periodic main \(J\bar w\). The cyclic pincer bounds the clipped arc, and the signed tail is the physical early energy minus the conditioned periodic value. [v19 exact CRT reference](../5UP_Joint_Clearance_Pincer_v19/REPORT.md) · [G2.38a fixed-center split and cyclic pincer](../../Goldbach/Research/PairedContinuation/BoundaryAtomAbelAndReserveEnergy.lean)

### Signed coset counts and ordered renewal

On an ordered legal lane, write the lower and upper prime indicators as \(B_l-D_l\) and \(B_u-D_u\), where \(B\) is the dense clearance indicator and each \(D\subseteq B\) is the residual first-owner defect indicator. Summing the product on the physical clip gives
\[
 W=C_\rho-LF_\rho-LR+X
\]
with \(C_\rho=\sum B_lB_u\), \(LF_\rho=\sum D_lB_u\), \(LR=\sum B_lD_u\), and \(X=\sum D_lD_u\). For \(LR>0\), \(X/LR\) gives exact bilateral debit cancellation. When \(C_\rho-LF_\rho>0\), \((LR-X)/(C_\rho-LF_\rho)<1\) is equivalent to \(W>0\). At zero denominators the corresponding ratio is undefined and the integer identity remains valid.

On a physical change of clip, partition the change into releases and blocks on the common interval, then add the entering and exiting witnesses. This yields \(\Delta W=\mathrm{Rel}-\mathrm{Blk}+\mathrm{Enter}-\mathrm{Exit}\). An LPF persisting at the same donor divides the target shift. Consequently the persistent external owner set is empty for \(q\ge5\) on \(+12\), and for \(q\ge11\) on \(+420\). For a step sequence, \((S,m)\) comprises total change and minimum of all prefix sums including the empty prefix. Concatenation obeys
\[
 (S,m)\circ(T,n)=(S+T,\min(m,S+n)).
\]
This associative operation has identity \((0,0)\) on prefix summaries. Initial count plus \(m\) is the minimum on the chain. [v25 exact renewal](../5UP_Rail_Renewal_v25/REPORT.md) · [H3 step conservation](../../Goldbach/Research/PairedContinuation/OwnerPersistenceAndCenteredReplayCover.lean#L132) · [FactorialCosetOMCRatchet](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean#L349)

The odd physical OMC window retains the six counts \((|W_{\rm win}|,|P_{\rm low}|,|P_{\rm up}|,|A_{\rm miss}|,|CC|,W)\). The four membership classes give \(|A_{\rm miss}|=|P_{\rm low}|-W\) and \(|CC|=|W_{\rm win}|-|P_{\rm low}|-|P_{\rm up}|+W\). Chirality is \(2|\{a\in W:a\bmod4=1\}|-W\) on the oriented lower arm. Separate least and greatest owner maps and proper strike multiplicity remain defined on the same physical addresses.

### H1 cofactor-primality equivalence and four-term split

For odd primes \(p,q>z\) and a guarded hit \(b=pqk\), \(b\) is \(z\)-rough exactly when \(k\) is \(z\)-rough. For \(z<k<(z+1)^2\), a composite \(k\) has a factor at most \(z\), since two factors greater than \(z\) would give a product at least \((z+1)^2\). Therefore on this regime roughness is equivalent to prime \(k\). Regime \(k=1\) is rough, and odd \(3\le k\le z\) is struck. At the upper boundary \(k=(z+1)^2\), the higher-cofactor regime begins and the equivalence requires the strict upper limit.

On the odd shell carrier, let \(I_{pq}\) be the modular hit indicator, \(N=\sum I_{pq}\), \(R=\sum W/(2pq)\), \(P\) the exact rough pair count, and \(V=\prod_{p\le z}(1-1/p)\). For any pair weight \(\rho\), define \(C_{\rm hit}=\sum I_{pq}\rho(p,q)\) and \(C_{\rm mult}=\sum W\rho(p,q)/(2pq)\). Then
\[
 P=2VR+(C_{\rm mult}-2VR)+(C_{\rm hit}-C_{\rm mult})+(P-C_{\rm hit}).
\]
For shell-wide odd rough density \(\delta\), \(P-\delta N=(C_{\rm hit}-\delta N)+(P-C_{\rm hit})\). These are algebraic identities for all admitted weights. The logarithmic choices are finite calibration models. A certified replacement in the H1 lower bound uses an independently established lower bound for the guarded rough pair count. [G2.39 modular hit and conditioning split](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean#L191) · [H1 guarded bipartite lower bound](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean#L160)

## Verified finite domains

- **T1.** All 42 full-half targets, all 35,334 conductor rows and six rails through \(5\times10^8\). Full exact residue histograms were evaluated with \(O(p)\) scratch per worker. The cell experiment used the first screened bank on each rail of each strict \(11!,12!,13!\) frame, with every conductor clip anchored to that same first target. The 7,560 physical OMC rows retain the evolving screen separately. The stride-420 census used 630 cells of 12 lags, and stride 4620 used 6,930 cells of one or two lags.
- **T2.** Four historical coordinate matches on both the narrow and translated full A.7 arms, and 14,820 signed compilation target incidences across the archived extremis and strict factorial frames. All wide early conductors are below 4,096, leaving empty \(q>4096\) tails in those arms. The conditioning proof includes all higher conductors on the narrow arms through exact weighted difference contractions. The integer convolution uses scale \(2^{80}\) internally with directed roundoff carried through to the rational outputs. The distinct prime source histograms and exact CRT quantities are in the prospective receipt. The \(8!\) sweep includes 60,000 physical targets in each of the two clips, the one-step children, and the \(9!\) promotion at the same targets.
- **T3.** All 128 shells and all raw ambient-dense pair hits. Every raw ambient-dense hit landed in regime 3. The native cofactor alphabet agreed byte-for-byte with the independent classical alphabet, and the shell masks agreed across all 128 shells. Product-density endpoints use \(2^{96}\) log brackets on exact integer product intervals. The block anchor \(S^2\) is held fixed in the density model for each block. Count comparisons, phase arcs, M4 floors, unit root-anchor ratios, and odd proper-power event lists are recorded per block. [Quadratic sawtooth](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean#L600) · [GRH14 open-shell anchor law](../../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean#L252)
