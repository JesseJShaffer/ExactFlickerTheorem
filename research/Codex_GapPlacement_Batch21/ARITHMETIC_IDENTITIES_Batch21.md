# Batch 21 arithmetic identities

## Tier A — identities with stated domains

### Physical addresses, owners and Goldbach reserve

For positive integers \(A,d,n\), the two Euclidean divisions of the same physical copy give
\(n=At+r=du+e,\ 0\le r<A,\ 0\le e<d\). Wave zero is \([1,A)\); the positive tails are \([tA,(t+1)A)\) for \(t\ge1\). The upper address \(E-a\) borrows one wave precisely when \(a\bmod A>E\bmod A\). For \(m=p^j,\ g=(A,m)\), an upper pulse at slot \(r\) needs \(g\mid E-r\). Its wave is \(((E-r)/g)(A/g)^{-1}\bmod(m/g)\), with period one when \(m=g\). For \(g=1\) this is the lower phase plus \(EA^{-1}\). Reducing the operands first implements F37. Relabeling a wave preserves this modular information and requires rechecking the physical clipping, factors and square onset on the new copy.

The proper source products on an interval are \(pu\) with prime \(p,\ u\ge p\) and no smaller prime dividing \(u\). They have disjoint first ownership and exhaust composites. The cofactor's largest prime recovers the GPF; the GPF can exceed the square cutoff. A prime self-header contributes zero proper hits. \(p^j\le n\) governs depth, and \(k\) distinct contributors require at least the product of the \(k\) smallest eligible primes. These give the full square-root stopping rule for sources at every copy. Whole odd squares lie on the positive \(\chi_4\) lane. An odd number divisible by a square can have either sign.

Fix the target \(F=2M\). The map \(r\mapsto M^2-r^2\) is injective for \(0\le r<M\). On a finite set of physical rows of size \(T\), write \(l,u,w\) for the counts clear on the lower arm, upper arm, and both. The OMC tuple is \((T,l,u,l-w,T-l-u+w,w)\). On any common stage input the counts satisfy
\[
    N_{CC}-(T-l-u)=w.
\]
At an intermediate stage, a clear arm has passed the sources processed through that stage. After the final square onset, clearance of an endpoint \(\ge2\) certifies primality. The mirrored void polynomial counts the two proper-hit multiplicities separately by chirality. Its constant coefficient is \(w\). For arm-hit indicators \(s_L,s_U\), their combined shadow is \(s_L+s_U-s_Ls_U\).

On the ratchet middle, take the disjoint held and release banks. The latter requires a lower prime, an old composite upper arm and \(\gcd(E-a,d)=1\). In each bank remove its exact head losses. In tile \(b\), let \(h_b\) be the surviving stock and \(v_b\) the number of distinct offers anywhere in that tile. Each tile preserves at least \((h_b-v_b)_+\). Thus the joint reserve is positive iff \(\max_{b,\mathrm{bank}}(h_b-v_b)>0\). A refinement increases or preserves this bound. Intersecting disjoint square-cutoff offers with the bank at their physical addresses makes \(v_b\) the exact number of losses and makes the sum independent of tiling. Entrance and exit rows require separate accounting. [Source-product predictor](gold21.py) · [Fine-14 tensor, void polynomial and F37](fidelity21.py)

### Wheel cancellation, clipped intervals and stage mass

Over a complete reduced-residue system modulo \(W_s\), let the upper input be a unit. For each odd \(p\mid W_s\) exactly one of its \(p-1\) possible nonzero classes kills the reflected lower residue if \(p\nmid M\); none does if \(p\mid M\). Counting the independent residue coordinates gives
\[
 \eta_{W_s}(2M)=\prod_{2<p\mid W_s,\ p\nmid M}\frac{p-2}{p-1},\qquad
 \frac{\eta_{W_s}(2M)}{\mathfrak S_{\rm odd}(M)}
 =\prod_{2<p\mid W_s}\frac{p-2}{p-1}
  \prod_{2<p\mid M,\ p\nmid W_s}\frac{p-2}{p-1}.
\]
Here \(\mathfrak S_{\rm odd}(M)=\prod_{2<p\mid M}(p-1)/(p-2)\). On a physical product list each congruence must still be placed and clipped. For example at \(M=844\) select the single upper product \(31^2\). Its lower complement \(727\) clears the wheel of primes through 29. Its conditional pass fraction is one, although the full-period \(\eta\) is smaller.

For each harmonic stage, accumulate \(\lfloor 2B/p\rfloor,\lceil 2B/p\rceil\) with \(B=10^{18}\). The upper sum certifies mass at most \(1/2\) and the lower sum with the next source certifies that extending a completed greedy stage would exceed \(1/2\). Carry the actual bilateral survivors from stage to stage. The last upper band extends to \(\lfloor\sqrt{2M}\rfloor\). [Complete physical census](stages.cpp) · [Integer stage and wheel audit](shield21.py)

### Legendre and twins

On \(S^2<n<(S+1)^2\) every proper first owner has \(p\le S\). On a head-clear odd interval, a proper owner \(p\) contributes positive mass \(1/(pu)^2\) in the channel \((p\bmod4,u\bmod4)\); multiplication of the two signs determines the endpoint lane. For a cell \([a,b]\) with \(T\) head-clear rows and \(Q\) proper-owner offers, the prime mass on that lane is at least \(T/b^2-Q/a^2\). Sum before taking the positive part on each disjoint chart segment. Multiply positive prime mass by the squared lower endpoint and take the ceiling for a count floor. Active sub-bands with multiplicity at most two and incidence \(Q\) satisfy \(\sum v^2\ge\max(Q,3Q-2T)\), and \( |\mathrm{supp}\,v|=(3Q-\sum v^2)/2\). This also bounds the support of partial cofactor-filtered offers. On the guarded child \(n<(z+1)^4\), the cofactor of a first owner \(p>z\) contains at most two primes. Rejecting \(u\) with a smaller divisor through \(2z\) is a source-local necessary test. Extending it through the cofactor's least prime gives exact disjoint ownership. For each sign and a finite interval \([a,b]\), put \(P(k)=\sum_{a\le n\le k,\ n\text{ prime in lane}}n^{-2}\). Summation by parts gives \(b^2P(b)-\sum_{k=a}^{b-1}(2k+1)P(k)=\#\{\text{lane primes}\}\). [Marginals](legendre21.py) · [Cofactor filters](cofactor.cpp)

For \(p\) common twin phases with counts \(x_i\), put \(s=\sum x_i,\ V=p\sum x_i^2-s^2\). Cauchy–Schwarz gives \((px_i-s)^2\le(p-1)V\). The integer lower floor is \(\lceil(s-\lfloor\sqrt{(p-1)V}\rfloor)/p\rceil\). At an origin with \(L\) composite losses, strict surplus requires **both** \(s>pL\) and \((s-pL)^2>(p-1)V\). Consecutive increasing populations have positive secant exponent iff \(V_2/V_1<(N_2/N_1)^2\), when both variances are positive. The odd arms at separation two exchange mod-4 lanes. [Twin portfolios](twins21.py) · [Signed lane masses](twin_mass21.py)

### Scalar receivers, Mellin collars and Gram conditioning

For \(x_D=2\pi/\sqrt D\), the mesh indices \(i=\lfloor h\sqrt{x_{\rm lo}}\rfloor,\ j=\lceil h\sqrt{x_{\rm hi}}\rceil\) and decreasing \(F_k\) give a lower endpoint from \(j\) and an upper endpoint from \(i\). Tabulation uses decreasing Gaussian rectangles, outward rational bounds for \(\pi\), and recursively integrated \(2\,du/u\) rectangles; positive mesh indices are required. At the remote grid boundary \(u=8\), the erfc bound \(e^{-64}/\sqrt{64\pi}\) covers the base and integration in the \(y=u^2\) coordinate adds a factor at most \(1/64\) for each further order. The integer verifier recomputes the coefficient sequence, mesh debits, analytic tail allowance, class number and endpoint remainders. Specifically, if \(S_0=2^{84}\), the stored lower numerator \(v_k\) obeys
\[
  2h_D2^k S_0^2-\mathrm{mult}(\mathrm{debit}_k+\mathrm{tail})
     =S_0 v_k+r_k,\qquad 0\le r_k<S_0 .
\]
Monotonicity of the ratio propagates a scalar crossing to \(x\ge x_0\); GRH50a then propagates the normalized endpoint inequalities in even orders. To instantiate GRH48a, one can take a computed \(K\ge2\) with \(2^{2K+1}>9/(2L_{1,\rm lo}\sqrt{x}_{\rm lo})\). This suffices for its first continuum alternative since \(\sqrt\pi<2\) and \(e>2\). Order four supplies the even steps beyond the first three endpoints. Primitive odd self-dual character, root number, real lift, \(L(1)>0\), and the analytic identification of the class-number parameters remain in the receiving theorem. [Portable verifier](verify_order4.py) · [GRH50a](../../RiemannHypothesis/Research/ScalarKernelPointToRayPropagationAndJKRecurrence.lean) · [GRH48a](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean)

For \(A=\mathrm{lcm}(D,W)\), every \(\chi_{-D}(tA+r)=\chi_{-D}(r)\). Weighting one complete \(D\)-block by the physical address adds \(tA\sum\chi=0\) for a nonprincipal character; the first weighted \(A\)-block is \(-(A/D)Dh\) for the archived odd fundamental discriminants. Retain source depth, ramified residues and the physical quotient. The ordinary pole constant is \(C_o=\sqrt\pi/2\); \(C_W=C_o/P_W(2)\) with \(P_W(s)=\prod_{p\mid W}(1-p^{-s})\), and \(C_{\rm PX}=\zeta(2)C_o\). For PrimeEX use \(P_{\rm PX}(s)=1/\zeta(s)\). The one-sided transfer subtracts
\[
 \sum_b\mu(b)b^{-2\sigma}\int_0^{2\log b}e^{(\sigma-1/2)t}M_{o,k}(e^{-t})\,dt .
\]
The finite sum is over wheel divisors, and the full Möbius sum uses the summability hypotheses of GRH46. The contribution of the ordinary tower pole \(2^k\,2h\sqrt v\), divided by \(2^k2hP(2)\), equals \([P(2\sigma)-P(2)]/[(1-\sigma)P(2)]\). The ordinary collar vanishes identically. The finite wheel or complete PrimeEX collar contains a signed boundary term even when the normalized Tonelli mass is positive. [Character grids](transport21.py) · [Physical collar bounds](mellin21.py) · [One-sided identity](../../RiemannHypothesis/Research/CompletePrimeExIteratedCollarAndAdaptiveDepthEngine.lean)

At spacing \(w=\log H/(M+2)\) the unfiltered generator translates have disjoint interiors. Their norm gives a positive scalar \(b_\phi\). The pole filter yields the Gram symbol \(w b_\phi(2\cos\theta-2\cosh(w/2))^2\). Its pointwise minimum is of order \(w^5\). For a matching upper bound use the vector \(\sin^2(\pi(j+1)/(M+1))\), extended by zero. Its second difference has norm at most \(O(M^{-2})\) times its norm, including the exterior boundary rows, and the shift \(2(\cosh(w/2)-1)\) has the same order. Hence at fixed \(H>1\), \(\lambda_{\min}(G_M)=\Theta_H(M^{-5})\). The generalized Weil minimum depends on signed prime powers. The Cayley parameter gives \(((1-t^2)/(1+t^2),2t/(1+t^2))\), with a separate antipode, and directional quotients use lag multiplicity \(M-|j|\). [Directed MPFR implementation](weil_mp.cpp) · [Integer pencil bounds](spectral.py) · [Signed restorations](signed21.py)

## Tier B — scope envelopes and failure boundaries

* **Wheel and hyperbola model.** With \(z=\kappa\alpha\ge1\) the ordered product area \(\int_1^{\sqrt z}(z/x-x)\,dx=(z\log z-z+1)/2\); it vanishes for \(z<1\). The quoted shell-top constants \(4\log2-2\) and \(3\log(3/2)-1\) are continuum coefficients. Using \(2C_2\) and \(C_2\) as the respective stock coefficients gives the model ratios in the report. A rigorous lower bound for physical stock and a placement upper bound for a clipped product list would be required for an all-target application.
* **Adaptive Tonelli tail.** Write \(f_j=F_j/2^j\), \(x=2\pi/\sqrt D\), \(T=\log(1/x)\). The normalized Tonelli mass is twice the sum of normalized debits for \(j>k\). For fixed \(c>1/4,\ k=\lceil c\log D\rceil\), its lower bound follows from the unit term at \(k+1\). For its upper bound split the gamma integral at \(t=\exp(\delta T)\), choosing \(0<\delta<4c-1\). Below this split the successive exponential-series terms in \([T+\log(t/n)]_+/2\) have ratio bounded by a constant \(<1\) for \(j\ge k+1\). Above it the full exponential bounds their sum. Only \(n\le e^Tt\) contribute, and \(\sum_{n\le X}\tau(n)/n\le(1+\log X)^2\). The factor \(e^{-t}\) makes this upper tail smaller than every power of \(D^{-1}\). The first term thus has the same two-sided order as the sum, using the Batch 20 high-depth estimate for \(a(1)=1,\ 0\le a(n)\le\tau(n)\). This gives \(D^{-1/4+c(1-\log(4c))}/\sqrt{\log D}\) with operator-specific constants. The three high-depth crossings concern this positive mass and the endpoint debit. The pole contribution above and the identically zero ordinary boundary preclude that common assertion for all four signed Mellin collars. [Prior debit derivation](../Codex_GapPlacement_Batch20/ARITHMETIC_IDENTITIES_Batch20.md)
* **Finite positivity.** Source placement can exactly certify an individual Goldbach target, a square shell or a twin carrier. A positive minimum over the tested list supplies a lower bound on that list. No stage mass, shell model, collection of successful phases, sampled Cayley angle or Gram conditioning law supplies a uniform survivor on every growing physical carrier. Binary Goldbach J1, twin shared phases, Legendre G6 and Gate A4 have distinct hypotheses.

## Tier C — finite instantiations

The report gives the binding inputs, the old and new reserves, the first harmonic crossing, the observed secant reversals, and the high-dimensional enclosures. The CSV attaches a carrier and a comparator to every finite result group. [Batch report](REPORT_Codex_GapPlacement_Batch21.md) · [Tiered ledger](batch21_summary.csv) · [Replay audit](batch21_audit.json)

