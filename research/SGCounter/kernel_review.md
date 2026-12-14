# SGCounter kernel review

The 29 November hyperbola study proves pairwise Epstein cancellation, a \(1/4300\) off-axis strip for real characters and a one-point test for the remaining real candidate. Exact period certificates cover all 156 nontrivial fundamental discriminants through \(|d|=256\). The same study derives a sign for the integrated tail at an explicit period boundary for every fundamental discriminant and identifies the finite-prefix estimate needed at general conductor. [Proof record, source files and reproduction](projective_hyperbola_countercase.md)

The strengthened count gives at least \(\lfloor D^2/110\rfloor+1\) distinct split prime addresses on the full physical window for every fundamental discriminant \(-D\). It also identifies a disjoint square contribution in the actual quotient-zone receiver. [Uniform signed inequality and proof](signed_margin.md)

The physical split-prime window yields an all-conductor arithmetic result. For the primitive character of every negative fundamental discriminant \(-D\), the split harmonic sum over \((D^2,D^6)\) exceeds \(1/(18720D^3)\). This excludes the proposed extreme values of \(A,B\) on the full rough carrier and supplies a concrete lower bound for the larger quotient zone. The separate analytic step is to compare that floor, or a stronger one, with an upper ratio deduced from an exceptional zero. [Proof and complete finite base](split_window.md)

## What the current declarations supply

| Receiver | Result and inputs |
|---|---|
| Physical species | On a carrier with no prime factor up to its source cutoff, the subcubic theorem classifies each composite as a prime square or a product of two distinct primes. The canonical FTDM decoder identifies prime addresses at square onset. [Species theorem](../../RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean#L731) · [FTDM decoder](../../FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.lean#L35) |
| Quotient injection | For \(1\le M\le L\le U\), \(MU\le Y\), multiply physical base addresses \(1\le m\le M\) by each split prime \(L<p\le U\). These copies are disjoint. Each copy has weight \(2p^{-\beta}\) times the original. This proves the lower ratio for each actual character. [Injection](../../RiemannHypothesis/Research/SiegelQuotientZoneRatioAndShiftParityBridge.lean#L192) |
| Contour comparison | The field `hratio_upper` assumes the upper bound \(S_\beta(Y)\le(1+\varepsilon)S_\beta(M)\). The theorem derives a contradiction if a harmonic floor \(c_0\) satisfies \(\varepsilon<2c_0\). Both newer FTDM and external-math master bridges retain this upper contract as an input. [Contract](../../RiemannHypothesis/Research/SiegelQuotientZoneRatioAndShiftParityBridge.lean#L352) · [FTDM master](../../RiemannHypothesis/Research/DeterministicFTDMExactSpeciesRHBridge.lean#L441) · [Cross-wiring master](../../RiemannHypothesis/Research/ExternalMathStage10CrossWiringBridge.lean#L583) |
| Shift flips | The theorem accepts any supplied family \(F\subseteq[1,N]\) of coprime \(+D\) Liouville flips avoiding small **split** sources on both arms. It proves \(\sum_{L<p\le U,\,\chi(p)=1}1/p\ge |F|/(2N+D)\) when \(N+D\le U\). The conclusion also applies to empty \(F\). [Exact hypotheses](../../RiemannHypothesis/Research/SiegelQuotientZoneRatioAndShiftParityBridge.lean#L468) |
| Ordinary tower | For the specified primitive odd self-inverse character, root number one, real lift, positive \(w_D,L(1,\chi)\), sufficiently deep odd orders are controlled by a scalar threshold. At the receiver one still supplies strict positivity at order zero and nonnegative ordinary even boundaries through a conductor-dependent depth. Sound rectangle certificates are another sufficient input. [Ordinary receiver](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean#L672) · [Exact certificate fields](../../RiemannHypothesis/Research/AllEvenOrderSiegelCertAndNormalizedCollarEngine.lean#L61) |

### Two consequences for the flip route

For every negative fundamental discriminant there is a split prime at most \(D^2\). For even \(D\), choose any prime factor of the odd number \(D+1\). For odd \(D\), choose any prime factor of \(D+4\). These numbers exceed one and are at most \(D^2\) for \(D\ge3\). The prime is odd and coprime to \(D\). The congruence \(-D\equiv1\) or \(-D\equiv4\pmod p\) certifies splitting. Thus a complete split-prime desert all the way through \(L=D^2\) is impossible for these characters. Shorter initial deserts remain possible.

A positive lower bound for the eligible flip count at every conductor is false. At \(D=7\), 2 is a square modulo 7 and \(\chi_{-7}(2)=1\). For every integer \(n\), 2 divides \(n(n+7)\). This violates the exact small-split-source guard as soon as \(L\ge2\). Nevertheless 53 is a split prime in the required quotient window since \(53\equiv4\pmod7\). The harmonic and flip routes therefore have different logical strength. More generally the same obstruction applies to odd \(D\) whenever \(\chi(2)=1\). A fully rough two-arm carrier with cutoff at least 2 is empty for every odd shift.

### Which count the signed species determine

The supplied clarification identifies \(R,A,B,C=A+B\) as an illustrative construction. The declared sharp prefix uses the complete ordinary divisor weights. For the full rough illustration, the joint deficit is \(|P|+A+|Q|-B\). A change \((A,B)\mapsto(A+2,B-2)\) leaves \(C\) fixed. For instance at \(D=7\) the clip \(P=\{53,59\}, Q=\{53\cdot59\}\) has \((A,B)=(0,-1)\), while the extreme arithmetic vector would be \((-2,+1)\). Both totals are \(-1\). For this full carrier there is also a precise candidate for the mentioned divisor tail. Put \(W=\prod_{p\le D^2}p\), \(X=D^6-1\), and \(S(t)=\sum_{1\le a\le t}\chi(a)\). Ordinary divisor inclusion and exclusion at the physical address \(n=da\) gives
\[
 C=\sum_{d\mid W,\,d\le X}\mu(d)\chi(d)S(\lfloor X/d\rfloor)
     -1-\#\{p\text{ prime}:D^2<p\le\lfloor\sqrt X\rfloor\}.
\]
The unit contributes one. Every other surviving address is a prime, a distinct semiprime, or one of the subtracted prime squares. In the part with \(d\ge D^5\), exchange the two finite sums. It becomes
\[
 \sum_{a=1}^{D-1}\chi(a)
   \sum_{\substack{d\mid W\\D^5\le d\le\lfloor X/a\rfloor}}
         \mu(d)\chi(d).
\]
This identifies the short cofactor coordinate and the exact upper clipping. It is a new derivation for the illustrative \(R\). The upper contour contract concerns a different weighted prefix.

For a prime square the ordinary divisor weight is 3 at split, 1 at inert, and 1 at ramified sources. Its complete PrimeEX weight is respectively 2, 0, and 0. In particular a split prime square survives dehydration. [Ordinary evaluation](../../RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean#L93) · [PrimeEX evaluation](../../RiemannHypothesis/Research/CompletePrimeExSmoothFlickerSiegelWeld.lean#L197)

### Single normalized target for the ordinary boundary

Let \(F_k(x)=\operatorname{iterErfcR}_k(\sqrt x)\), \(r_D(n)=\sum_{d\mid n}\chi(d)\), and set
\[
 T_j(D)=4^{-j}\sum_{n\ge1}\frac{r_D(n)}{\sqrt n}
               F_{2j}(2\pi n/\sqrt D),\qquad
 b_D=\frac{\sqrt 2}{\pi}D^{1/4}L(1,\chi).
\]
The kernel's exact series at \(v=1\) and the class-number normalization give
\[
 M_D^{(2j)}(1)=4^j\,\frac{w_D D^{1/4}}{\sqrt2}\bigl(b_D-T_j(D)\bigr).
\]
For any \(K(D)\) passing the explicit odd-depth threshold, the single finite inequality below is therefore **exactly** the strict order-zero and weak higher-order boundary condition:
\[
 \forall D\quad\exists\eta_D>0:\quad
 \max_{0\le j\le K(D)}\bigl(T_j(D)+\mathbf1_{j=0}\eta_D\bigr)\le b_D.
\]
The maximum includes \(j=0\) when \(K=0\). If the separate boundary conditions hold take \(\eta_D=(b_D-T_0(D))/2\). This is a formulation of the analytic target. The split harmonic lower bound in (1) does not prove it. [Exact tower series](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean#L385) · [Scalar threshold](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean#L672)

## Verification scope

The project pins Lean 4.36.0. The three relevant compiled modules in its configured shared build directory carry 4.36.0-rc1 headers, which the pinned checker rejected. On this checkout the matching rc1 compiler checked all three current source files with warnings as errors, the matching kernel replayed all three compiled modules, and the seven named declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The replay records the source hashes. This is an rc1 verification. The new norm-product inequality is a paper proof with an independently verified finite base. [Replay log](kernel_replay.txt) · [Reproduction script](review_kernel.py)

The numerical scales in this review come from the supplied clarification. They satisfy the inequalities in the actual Lean signatures directly. The local archived copy of `SpecificSolutions-EF.pdf` has 20 PDF pages, so the cited page 54 could not be checked in that copy.

A direct physical replay of the illustrative carrier and an independent evaluation of its divisor rows agree below. The last column recomputes the same tail by exchanging the cofactor and divisor sums. [Finite replay](check_split_window.py)

| \(D\) | P-A | Distinct P-2 | SQ-A | \(A\) | \(B\) | \(C\) | Tail from \(D^5\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 125 | 35 | 5 | −5 | −1 | −6 | 0 |
| 4 | 558 | 215 | 12 | −10 | −3 | −13 | 0 |
| 7 | 11,083 | 5,212 | 53 | −37 | −12 | −49 | −6 |

~~~sh
python3 -B check_split_window.py --ledger
python3 -B review_kernel.py
~~~
