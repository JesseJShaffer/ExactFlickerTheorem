# Goldbach and Legendre hypothesis regression

21 November 2026 · ExactFlickerTheorem · source checkpoint `5d1a770`

The mirrored MUR polynomial in *IdeasConvoContinued* already lists every ordinary Goldbach pair for the even target supplied to it. Five audit theorems recover its physical coefficients, count them on any chosen clip and identify them with the earlier bitmap on every legal next-prime step. This gives an address-by-address starting point for continuation beyond the verified prefix. The audit also consolidates equivalent tracker entries, generalizes the square-root ownership and MUR moment results, and extends the local binary prefix through 223,092,870.

## Deconstructing the generalized formula in IdeasConvoContinued

Use the project's 53-page copy. For $E=2M\ge6$ and wave stride $A>0$, put $D_M=\{p:3\le p\le M,\ p\text{ prime}\}$. At each $p\in D_M$ the complementary address $x=E-p$ has quotient $t=\lfloor x/A\rfloor$, phase $r=x\bmod A$ and $At+r=x$. Depth-$e$ pulses test divisibility by $q^e$ at that same address. The difference of consecutive depths selects the exact exponent. The corrected registers give the monomial $\Phi^{\rm corr}_{A;t,r}=u^k v_0^{j_0}w^\ell h^s a^B$, with $j_0=j-s$. Keeping $s$ and $B$ accounts for a source shared by the square and cube registers, for example at exponent five. [Project conversation, pp. 8–9](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=9) · [Native pulse registers and markers](../FlickerWaveform/ExactSpeciesBridge.lean#L16)

The variable $z$ records the **lower prime itself**. The witness polynomial and its exact projection are

$$
\mathcal M_E(z;\mathbf u)=\sum_{p\in D_M}z^p\,\Phi^{\rm corr}_{A;\lfloor(E-p)/A\rfloor,(E-p)\bmod A},\qquad
G_E(z)=[u^1v_0^0w^0h^0a^0]\,\mathcal M_E=\sum_{\substack{p\in D_M\\ E-p\ {\rm prime}}}z^p .
$$

The pointwise test on page 2 is $J_E(x)=[\Omega(x)+\Omega(E-x)=2]$ on endpoints at least two. Each endpoint contributes at least one factor with multiplicity, so this test recognizes two primes exactly. Page 12 conditions first on the lower prime and records the species of every complement. Evaluating $G_E(1)$ gives the number of unordered odd pairs, counting a prime midpoint once. Treat $E=4$ by $2+2$. At $E=6$ the degree-three term gives $3+3$. [Pointwise selector, p. 2](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=2) · [Mirrored generator and quota, p. 12](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=12)

The first-pair selector mentioned on page 2 can also be read directly from these coefficients. In increasing order on $D_M$, write $b_p=[z^p]G_E\in\{0,1\}$ and $w_p=b_p\prod_{t<p,\ t\in D_M}(1-b_t)$. The product removes every hit after the first. Telescoping gives $\sum_{p\in D_M}w_p=1-\prod_{p\in D_M}(1-b_p)$. When this equals one, $\sum p\,w_p$ recovers the smallest lower prime of a pair. When every bit vanishes both sums are zero. This explains exactly which Boolean statement would settle the universal claim.

For each of the twelve composite species $\tau$, let $B_\tau(E)=\{p\in D_M:\operatorname{species}(E-p)=\tau\}$. Disjointness gives the unconditional equation
$$
G_E(1)+\sum_\tau |B_\tau(E)|=|D_M|.
$$
The Catalan mass $K(E)$ sums $1/(p^2(E-p)^2)$ over the degrees present in $G_E$ and is positive exactly when $G_E$ has a term. The native bridge already proves the quota and the evaluation at $z=1$. The regression fixture below proves the stronger address statement $[z^p]G_E=\mathbf1_{\{p\ge3,\ p\in{\rm frameWinners}(A,E)\}}$. It also proves that summing those bits over **any finite set** $T$ counts precisely the winners in $T$. On a legal successor window $E=P+3+2s\le P_{\rm next}+1$, the same bit comes directly from intersecting copies of the earlier bitmap at the addresses $3+2(s+j)$ and $P-2j$, oriented at the lower endpoint. This supplies the placement information before aggregation. The remaining continuation statement is that this intersection has an occupied slot for each prescribed residual $E$. [Quota and Catalan mass](../FlickerWaveform/ExactSpeciesBridge.lean#L689) · [Evaluation at one](../FlickerWaveform/ExactSpeciesBridge.lean#L796) · [Previous-prime bitmap](../Goldbach/Research/ForwardBitmapStepping.lean#L99)

**Worked check at $E=28$.** The lower primes $3,5,7,11,13$ see complements $25,23,21,17,15$. The prime projection is $z^5+z^{11}$, with one SQ-A and two P-B obstructions among the five rows. On the single-address clip $\{3\}$, the pair $(3,25)$ has exactly one proper prime source, $5$. The incidence ledger still balances, $G+I=0+1=A+R=1+0$, while the prime coefficient there is zero. Pages 52–53 give an additional implementation failure mode. Assigning synthetic factors to an unresolved cofactor can preserve the ledger balance while corrupting source counts. A residual marked unknown needs a factorization or a primality certificate before it contributes to an exact species count. [Incidence ledger, pp. 34–35](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=35) · [Final discussion, pp. 52–53](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=52)

**Page 15 changes the conditioning.** Here an upper prime $g>M$ is known and $L=E-g\ge3$ is classified. Since $g<E<2g$, $g\nmid E$ and $\gcd(L,E)=1$. With $q_E$ the first odd prime missing from $E$, all $L<q_E^2$ on this carrier are prime. Above that threshold a pure P-$k$ obstruction has a unique ordered factorization $L=q_1\cdots q_k$, $q_1<\cdots<q_k$, with all $q_i\nmid E$. On any lower-complement clip $T\subseteq[3,M-1]$, the exact aligned P-$k$ count for $k\ge2$ is the sum of $\mathbf1_{\mathbb P}(E-\prod_i q_i)$ over these tuples of odd primes with $\prod_i q_i\in T$. In a partial tuple with product $m$ and $j$ primes still needed, the next prime $q$ must satisfy $q^j\le\lfloor(M-1)/m\rfloor$. This prunes a branch without assuming the first eligible prime divides every product. [Shield and product limits, pp. 13–15](../_a_NOTES/Conversations/IdeasConvoContinued.pdf#page=15)

At $E=30{,}030$, both orientations yield **905** prime pairs and different composite quotas. P-B includes all pure products of at least two distinct prime sources. Eight of the twelve composite species have zero upper-prime-conditioned hits, as predicted by the source floors.

| Known prime | P-A | P-B | SQ-A | C-A | P/SQ | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lower $p\le15{,}015$, classifying $E-p$ | 905 | 810 | 9 | 2 | 28 | 1,754 |
| Upper $g>15{,}015$, classifying $E-g$ | 905 | 563 | 13 | 2 | 9 | 1,492 |

**Correction to the pure P-3 cap.** Page 15 gives nine rough candidates below 15,015. There are eleven. Nine contain 17. The other two are $19\cdot23\cdot29=12{,}673$ and $19\cdot23\cdot31=13{,}547$. Exactly five candidates have prime upper complements, at $L=9{,}367,11{,}339,12{,}121,13{,}243,13{,}889$, agreeing with the PDF's aligned count. The replay computes the eleven two ways, by factoring each eligible address and by enumerating strictly increasing prime tuples under the quotient bound. [Physical ledger and product replay](Build_Audits/audit_goldbach_signed_track_regression.py)

## Which Goldbach obligations coincide

Write an ordered prime pair as $p+q=E$ with $p\le q$. For the cubic gate $E=2M$. Here the MUR track parameters, including the cutoff, clip, stride and number of slots, have the existential quantifiers in the current Lean definition.

| Tracker entry | Exact content checked in Lean | Consequence for proof work |
| --- | --- | --- |
| HYP-GB-04 and HYP-GB-05 | At every prefix $F$ and every selector parameter $A$, `FTDMFlickerSelectorMarginAbove A F ↔ MidpointWaveActivationAbove F`. | A proof of either discharges both at that prefix. The selector predicate itself ignores $A$. The physical FTDM decoder still carries its coordinates and species. |
| HYP-GB-06 | At a given $M$, the cubic species margin holds exactly when there is an ordered prime pair with $3\le p$ and $E<p^3$. | The lower prime must lie beyond the cube root of the whole target. |
| HYP-GB-08 | At a given $E$, some legal positive MUR track floor exists exactly when there is an ordered prime pair with $q<p^3$. | Only the upper endpoint must fit below $p^3$. HYP-GB-06 therefore supplies HYP-GB-08 at the same residual prefix. |
| HYP-GB-09 | Any verified even prefix through $U$ supplies a physical bitmap hit for every legal $P_{n+1}$ shift with $E\le U$. | The existing stage-19 theorem covers $E\le 223{,}092{,}868$. The checked pair $613+223{,}092{,}257=223{,}092{,}870$ extends that contiguous bound by one even. The old 12,000,000 threshold belonged to a particular consumer. |

For HYP-GB-06, any winning cubic row has $z+1\le p$ and $E<(z+1)^3$. Conversely choose $z=p-1$ and spend the actual bilateral overlap once. For HYP-GB-08, both prime endpoints of a track hit are at least the first eligible prime $b$, so $q\le H<b^3\le p^3$. Conversely choose cutoff $p-1$, next source $p$, upper height $H=q$, and a singleton track at $p$. These converse proofs recover certificates from a known pair. A search that must find a pair still needs an independently chosen physical track or a transfer from an earlier one. [Cubic species and conservation](../Goldbach/Research/CubicSpecies.lean#L102) · [MUR track definition](../Goldbach/Research/MURTargetSums.lean#L255) · [FTDM selector](../Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L75)

The inequalities differ even on individual prime pairs. At $E=344$, $7+337$ satisfies $337<7^3=343<344$. A target can also have other pairs. HYP-GB-07 already has a proved equivalence to ordinary binary Goldbach at its stated prefix. The OMC ledger and its conservation law are already constructed on every carrier with the stated radius bounds. The further condition on that ledger is positivity of its prime-pair count. [Offset timing equivalence](../Goldbach/Research/OffsetTimingReciprocalWave.lean#L430) · [Measured OMC constructor](../Operations/OMC/OMCPairwiseOperations.lean#L161)

The forward prefix uses the existing kernel-checked finite stage tables. The transfer applies symbolically for every cutoff $U$. The remaining forward obligation concerns composite offsets at targets beyond the verified prefix. The external computation by Oliveira e Silva, Herzog and Pardi reached $4\cdot10^{18}$ for ordinary Goldbach. The local prefix records what this project can supply to its own Lean consumers. [Stage-19 prefix](../Goldbach/Research/PairedContinuation/PrimorialWaveStage19.lean#L86) · [Exact bitmap correspondence](../Goldbach/Research/ForwardBitmapStepping.lean#L99) · [Published computation](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

## Square-root classification and source ownership

Let $T$ be any finite set of physical endpoints with $2\le n<(s+1)^2$. Suppose each composite in $T$ has least prime factor greater than $z$. Then

$$
|T|=|\{n\in T:n\text{ is prime}\}|+
\sum_{\substack{z<q\le s\\q\ \mathrm{prime}}}
|\{n\in T:\operatorname{lpf}(n)=q, q<n\}|.
$$

The strict test $q<n$ preserves a prime at its own source. The theorem includes all composite species and applies to an arbitrary clipped or reflected subset. On a Stage 11 rough subset of a single open square shell, the existing `bp2ClosedOnSubset` is exactly the composite subset for **every** cutoff $z$. An LPF labels each composite once. A raw divisibility sum can count a row twice. For example, $45$ lies between $6^2$ and $7^2$, clears the head through $2$, and is struck by both $3$ and $5$. Its LPF is $3$. The subcubic guard remains a sufficient hypothesis for the existing theorem that sums raw divisor fibers, and for the semiprime cofactor decoder. [Stage 11 subset partition](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L301) · [Raw divisor fibers](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L354) · [Prime-cofactor geometry](../Goldbach/Research/PairedContinuation/LegendreShellFactorGeometry.lean#L315)

At every $s\ge 2$, the full-shell Stage 11 certificate with wheel $2$ and cutoff $z=s$ exists **if and only if** that open shell contains a prime. This gives a fixed admissible choice whenever a prime is known. A proof of Legendre still needs an independent reason a particular shell has an occupied prime slot. [Stage 11 certificate](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L84)

## Signed prime pairs and fixed anchors

The signed target uses $p+v=E$ in the integers with $p$ prime and $|v|$ prime. Lean reduces it exactly to an ordinary sum or one occurrence of primes $a,E+a$. The latter pair needs no consecutiveness or infinitude. The deployed signed-band Goldbach fold samples the two positive magnitudes $a,E-a$ for $a\le E/2$. The exterior test samples the additional physical address $E+a$. [Signed-band receiver](../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean#L178) · [Existing prime-shift predicate with gap $2h$](../TwinPrimes/Research/PolignacCubeFloorAndQuadraticCovariance.lean#L43)

On an even target, an odd prime anchor $a\le E$ with $a\nmid E$ satisfies $\gcd(E-a,E+a)=1$. Thus, blocking both signs there requires **different** prime owners. For $E=38$ and $a=17$, the two addresses are $21$ and $55$. Their least owners $3$ and $5$ show how a row can still be lost.

Every fixed finite bank of prime anchors also has infinitely many failing even targets. Let $W$ be the product of the bank and set $E=2kW$, $k\ge 2$. For every anchor $a$ both $E-a$ and $E+a$ are proper multiples of $a$. The obstruction applies to a fixed list of **physical primes**. A fixed primorial wavelength can still carry new physical anchors on every translated copy. These two results motivate testing which mixed-owner rows return when the bitmap moves.

## Conditional path in the new attachment

**The post-zero mirror strengthens the signed FTDM route.** For any integer $E$ and any $T$ coprime to $30$, a negative square complement $E-p=-T^2$ constrains the candidate prime to $p\equiv E+1$ or $E+19\pmod {30}$. For $E\equiv2\pmod6$, both residues are multiples of three. All eight unit lanes are then free of these square obstructions. This applies to the $E_2$ and $E_8$ rails. The two residues are an exact reflection of the existing interior square rule. The proposed predicate tests the prime magnitude. The quotient is a separate field of the signed signature at the chosen modulus. For every positive wave modulus the audit proves that the quotient of $E-p$ is negative exactly when $p>E$. Carrying that signature places the exterior row on the physical FTDM. [Existing interior square theorem](../Operations/OMC/NegativePseudoPrimeParityBridge.lean#L80) · [Signed quotient and remainder](../Topologies/SignedModularSignatures.lean#L26)

There is a stronger conditional statement than the lane count. Let $b\ge5$ be the first prime after cutoff $N$, and $c$ the next prime after $b$. Fix $E\equiv2\pmod6$, a known prime $p=E+x$, and a physical $x\ge2$ coprime to the prefix primorial through $N$. Then
$$
x<bc\quad\Longrightarrow\quad x\text{ is prime, so }E=p-x.
$$
The native Bertrand theorem gives $c\le 2b\le b^2$, so the single product cutoff also provides the cubic guard. In this window a surviving composite must be a product of two primes at least $b$. A square would force $3\mid p$. A product of distinct primes is at least $bc$. This extends the protected rough range past the first possible square $b^2$ by $b(c-b)$ in the magnitude of the complement. At $E=2,\ p=79,\ b=7,\ c=11$, the rough complement is $77=7\cdot11$. This attains the mixed-product boundary and shows exactly what square immunity leaves. At $E=2$, a signed difference witness gives one twin pair. Infinitely many pairs would require a witness beyond each origin. The remaining input for an all-target signed proof is the placement of such a prime $E+x$ on a suitable moving track, or a surviving ordinary pair. [Native Bertrand witness](../LimitsAndBounds/PrimeProgressionPnPlusOneRules.lean#L372) · [Subcubic product decoder](../Goldbach/Research/PrimorialContinuation.lean#L243)

**The proposed discriminant schedules pass an independent rational check.** I reran the attached floating-point code, then used outward-rounded integer arithmetic at scale $10^8$ and rational knot endpoints. The separate replay bounds the whole of every sign interval, the omitted Gaussian series, the crossover gap and the infinite positive tail. The table uses the attachment’s half-theta normalization. The live Lean antiderivative uses twice this normalization. Scaling all terms consistently preserves positivity. [Rational replay](Build_Audits/audit_siegel_p8_knot_enclosures.py) · [Even antiderivative and crossover hypotheses](../RiemannHypothesis/Research/CertifiedSiegelAntiderivEngineP8.lean#L193)

| Discriminant | Schedule | Result of the outward-rounded replay |
| --- | --- | --- |
| $-163$ | 20 negative boxes, crossover $[2.00^4,2.01^4]$, 16 positive boxes through $r=3.80$, $M=35$ | Folded lower margin at least **0.227334**. |
| $+53$ | 7 negative boxes, crossover $[1.14^4,1.17^4]$, 15 positive boxes ending at **1.92**, $M=20$ | At least **0.920502**. The submitted floating code gives 0.920623. |
| $+53$ | Same negative boxes and gap, 14 positive boxes ending at **1.87** | At least **0.840250**. This is the endpoint printed in the prose. |
| $+29$ | $[1,1.10^4]$, $[1.10^4,1.15^4]$, then normalized first-term dominance | The whole range $t\ge1$ is positive. Its infimum is zero as $t\to\infty$. The reported 0.114392 was the minimum on the sampled interval. At $t=100$ the half-theta is already about $1.97\cdot10^{-5}$. |

The two parity weights are $t^{-1/4}$ and $t^{-3/4}$. With $t=r^4$ their gap integrals are $\frac43(r_b^3-r_a^3)$ and $4(r_b-r_a)$. After dividing the positive hyperbolic-cosine factor by its value at the right edge of the gap, it is at most one on the negative side and at least one on the positive side. The signed integral bounds above therefore apply uniformly for the real parameter $0<A<1/4$, given the project's folded Mellin identity. This supplies a finite-character route to positivity on the real interval $1/2<\sigma<1$. A prescribed prime sum or difference would also need a pointwise estimate on the paired prime counts on its physical carrier. [Analytic contract](../RiemannHypothesis/Research/CertifiedSiegelFixedPointEngine.lean#L680)

The live analytic sources already contain a different 14-negative/10-positive schedule for $-163$, the even-parity engine, and declarations for all nine Heegner discriminants and 28 listed discriminants in total. The proposal describes 25. Source declarations and fixed-point inputs can be inspected independently of their build status. [Live capstones](../RiemannHypothesis/Research/CertifiedHeegner163AndHardDiscriminants.lean#L609) · [Current exact inputs](../../Python/grh_stage10_research/probe_grh3e_exact_certificates.json)

**Pinned Lean build and isolated repair.** The two P8 engines compiled with warnings as errors at source digests `8d0420c7202c` (fixed point) and `83c4e4467c5d` (antiderivative). I rebuilt the missing dependencies against the project's pinned Lean 4.36.0 in an isolated directory. The supplied capstone at `abdce30c6e8b` exhausted the default 200,000 heartbeats in `cert_heegner163`. Raising that limit exposed a second failure at line 558. Rewriting $1=1^4$ throughout the goal had also changed the exponent $-1/4$ in the integrand, so the interval-splitting theorem could no longer match it. [Capstone proof](../RiemannHypothesis/Research/CertifiedHeegner163AndHardDiscriminants.lean#L555)

The repair has two local edits. Put `set_option maxHeartbeats 2000000 in` directly above `private theorem cert_heegner163`. Replace the bare `rw [h1eq]` in `hLn` with the following rewrite of the integration domain. The isolated repaired source has SHA-256 `e72a419ea6cac242f4ce22b0858116a8440c8727f5fb19f6cbdb7370df674158`.

~~~lean
    rw [congrArg (fun x : ℝ => Set.Ioc x ((199 / 100 : ℝ) ^ 4)) h1eq]
~~~

The patched module and both P8 engines passed independent kernel replay. The nine-Heegner, six-hard-case and 28-discriminant capstones report `propext`, `Classical.choice` and `Quot.sound` as their only axioms. This establishes the stated real-character result for the repaired snapshot. The Tracking copy of the repair can be applied by the owner of the parallel deployment. For the proposed Goldbach route, a pointwise estimate for prime pairs on a prescribed reflected carrier is still a separate mathematical input. [Real-interval predicate](../RiemannHypothesis/Research/CertifiedSiegelFixedPointEngine.lean#L680) · [28-discriminant statement](../RiemannHypothesis/Research/CertifiedHeegner163AndHardDiscriminants.lean#L650)


## MUR regression on all six even rails

The entries of a mask on a **known** finite carrier are uniquely recovered from count, index sum and squared-index sum whenever either the mask or its complement has at most two entries. Subtract the moments from those of the carrier to recover the missing coordinates. Applying this separately to the two endpoint masks proves that their optimal MUR profile floor equals their actual overlap if each side satisfies either size condition. The generalization allows one sparse and one dense side. Wider intermediate occupancies can have equal moments and different placements. [Existing two-occupied-slot theorem and counterexample](../Goldbach/Research/MURTargetSums.lean#L206)

The independent Python replay took 10,000 consecutive even targets from 223,092,872 through 223,112,870 inclusive. It fixed the carrier before consulting primality. With $B=30\lfloor E/120\rfloor$, each of the eight unit phases $r\bmod 30$ contributed the eight addresses $a=B+r+30j$, $0\le j<8$. The ordinary mask reads $E-a$. The signed mask reads the union of prime slots at $E-a$ and $E+a$, on the same anchor index. An independent square-root sieve supplied the prime labels. This is a comparison of physical placements and moment summaries. The sieve checks the coordinates through the square root of each interval’s upper endpoint. [Executable replay](Build_Audits/audit_goldbach_signed_track_regression.py)

Each entry counts **targets with at least one successful phase**. The profile column uses the minimum overlap over all placements with the observed moments. Direct columns intersect the actual masks.

| $E\bmod 12$ | Targets | Ordinary profile | Ordinary direct | Either sign profile | Either sign direct |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,667 | 1,443 | 1,460 | 1,615 | 1,617 |
| 2 | 1,667 | 1,120 | 1,148 | 1,468 | 1,487 |
| 4 | 1,666 | 1,055 | 1,067 | 1,454 | 1,463 |
| 6 | 1,666 | 1,449 | 1,464 | 1,622 | 1,627 |
| 8 | 1,667 | 1,123 | 1,150 | 1,448 | 1,465 |
| 10 | 1,667 | 1,070 | 1,093 | 1,466 | 1,480 |
| **All** | **10,000** | **7,260** | **7,382** | **9,073** | **9,139** |

Using only the old two-occupied condition certifies 3,502 ordinary targets in this test. Allowing up to two holes certifies 3,516 by that inexpensive rule. The replay also checked every one of the 5,476 eligible pairs of eight-slot masks against the optimal profile. The two signs gain 1,757 targets over the same physical anchor bank. Both signs miss on 861 targets in the first bank. Translating the bank once by 240 supplies 763 of these, giving 9,902 of 10,000 targets across the two banks. The remaining 98 include 223,092,896.

At $E=223{,}092{,}904$ the first bank contains no ordinary pair, and gives the exterior witness $278{,}866{,}277-55{,}773{,}373=E$. At $E=223{,}092{,}878$ both signs miss the entire first bank. Translating its start by $8\cdot30=240$ gives three ordinary witnesses and one exterior witness, including $55{,}773{,}469+167{,}319{,}409=E$. The replay independently trial-divides all the addresses in these two examples on both clips. A bound on how far the translation must go is still needed.

## Repairs and hardening recorded in this audit

| Item | Change and verification |
| --- | --- |
| Loss of physical placement at $z=1$ | Five Lean statements recover the complete local marker polynomial, the prime marker, the FTDM winner at its actual degree, its sum over any clip and the exact bit supplied by the previous-prime bitmap. The $E=4,6,28$ cases check the seed, diagonal and a losing clipped row. |
| Pure P-3 rough complement count | The corrected page-15 count is 11 candidates and 5 aligned hits at $E=30{,}030$. Trial factorization and independent increasing-tuple enumeration agree. The two conditioning directions are tabulated separately. |
| Duplicate proof obligations | The Markdown and JSON trackers now carry both implications between HYP-GB-04 and HYP-GB-05, and the implication from HYP-GB-06 to HYP-GB-08. Three symbolic theorems justify the latter gate comparison and its exact endpoint inequalities. |
| Stale forward prefix | The tracker and scoreboard now use the checked even endpoint 223,092,870. The proof accepts an arbitrary verified prefix so a later extension can reach the bitmap through the same interface. |
| Cube cutoff on an LPF count | The shell audit uses proper first ownership. The one-row test at 45 detects accidental double charging by the raw divisor fibers. The exterior product theorem derives its own cubic guard from the existing next-prime bound. |
| Loss of the signed physical address | The new audit statement keeps the signed Euclidean quotient at any positive wave modulus. The two upper addresses use independent square-root bounds. The 79 minus 2 example tests the sharp product cutoff. |
| MUR profile truncation | Two empty slots give the same rigidity test as two occupied slots. The Python replay checks all 5,476 eligible mask pairs of length eight, all six even rails, and a second clip for every first-clip miss. |
| Discriminant quadrature | Rational interval arithmetic replaces the sampled gap maximum, bounds each omitted series, and verifies the infinite tail. Both endpoints proposed for +53 now have separate reproducible bounds. The +29 result records pointwise positivity and its zero infimum. |
| Analytic capstone build | A proof-local heartbeat allowance and a domain-only interval rewrite repair the −163 certificate on the pinned compiler. The two edits and the repaired source digest are recorded above. |
| Reproducibility during the parallel build | The discrete fixture is embedded below. Compiler and kernel checks used isolated outputs. The analytic build record identifies the source version and toolchain for each result. |

## Three paths in recommended order

1. **Continue the ordinary mirrored MUR coefficients through the FTDM.** Keep the degrees of $G_E(z)$ on a primorial-aligned clip, together with quotient, phase and distinct source owners. The previous-prime bitmap supplies the exact coefficient at every legal shift. The next lemma should force at least one common occupied address at each composite offset before the next reset, using placements known from the prefix. A positive MUR track on an ordered pair with $q<p^3$ suffices. Start with the 122 targets where an ordinary pair was present but the three-moment floor was zero. They isolate precisely what the compressed count lost. A proof for every residual target would settle ordinary binary Goldbach. [Address and clip deconstruction](#deconstructing-the-generalized-formula-in-ideasconvocontinued)
2. **Start from upper primes and place the exact shielded species.** A prime midpoint already supplies a diagonal pair. For the other midpoints, partition the physical upper primes $M<g\le E-3$ by the species of $L=E-g$. Remove sources dividing $E$, enumerate the eligible ordered products with the LPF/GPF and power cutoffs, and charge each remaining $g$ once. The ordinary milestone is a provable deficit of composite placements among these upper primes for every residual target. The page-15 test exercises this calculation on a primorial target. For the signed variant at a prime anchor $a$, retain both $E-a$ and $E+a$ and count an anchor once when either is prime. The second branch gives $E=(E+a)-a$. Two translated 240-unit clips left 98 targets uncovered in the test. The $bc$ product cutoff on rails 2 and 8 identifies which exterior owners can still strike. A finite sufficient set of translations as a function of $E$, or a terminating descent, would settle that signed variant.
3. **Legendre through first ownership on square shells.** Compare the distinct LPF rows with the available addresses on each actual shell or selected subset. Use the GPF and $X^k$ cofactor bounds for the species that can occur there. The milestone is a surviving address forced from independent phase or first-incidence bounds for every shell. To feed an ordinary Goldbach target, apply the argument to its prime-reflected subset. A prime in the full shell alone supplies one endpoint. [Reflected-shell receiver](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L385)

## Reproduction

The appendix is a standalone regression fixture for the opt-in Goldbach and Legendre sources. Lean 4.36.0 compiled all 26 discrete audit theorems with warnings treated as errors. Independent `leanchecker` replay passed. Axiom inspection reported only `propext`, `Classical.choice` and `Quot.sound` across the fixture. The embedded source SHA-256 is `79ce42bf0f54bb1174bc11df01b66828ed367eafa477211fac8f466b92cc27fa`. The audit used cached project dependency objects, including the existing finite stage-19 tables. The worktree changes for this review are limited to Tracking.

In an initialized project checkout with the pinned dependencies, run from ExactFlickerTheorem.

~~~bash
lake build +FlickerWaveform.ExactSpeciesBridge +Goldbach.Research.CubicSpecies +Goldbach.Research.MURTargetSums +Goldbach.Research.ForwardBitmapStepping +Goldbach.Research.PairedContinuation.PrimorialWaveStage19 +LegendreClosure.LegendreSingleSquareShellCapstone +Operations.OMC.NegativePseudoPrimeParityBridge
awk '/^```lean$/{copy=1;next} copy&&/^```$/{exit} copy' Tracking/Goldbach_Legendre_Regression_2026-11-21.md | lake env lean -DwarningAsError=true --stdin
python3 Tracking/Build_Audits/audit_goldbach_signed_track_regression.py
python3 Tracking/Build_Audits/audit_siegel_p8_knot_enclosures.py
~~~

<details>
<summary>Lean regression fixture</summary>

```lean
import FlickerWaveform.ExactSpeciesBridge
import Goldbach.Research.CubicSpecies
import Goldbach.Research.MURTargetSums
import Goldbach.Research.ForwardBitmapStepping
import Goldbach.Research.PairedContinuation.PrimorialWaveStage19
import LegendreClosure.LegendreSingleSquareShellCapstone
import Operations.OMC.NegativePseudoPrimeParityBridge

namespace ExactFlickerTheorem.RegressionReview

open Goldbach.Research.MURTargetSums
open Goldbach.Research.ForwardBitmapStepping
open Goldbach.Research.FlickerFTDMTransmission (frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.PairedContinuation.PrimorialWaveStage19
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open LegendreClosure.LegendreSingleSquareShellCapstone
open scoped BigOperators

def firstOwnerRows (T : Finset ℕ) (q : ℕ) : Finset ℕ :=
  T.filter fun n => n.minFac = q ∧ q < n

theorem square_owner_balance {T : Finset ℕ} {z s : ℕ}
    (bounds : ∀ n ∈ T, 2 ≤ n ∧ n < (s + 1)^2)
    (head : ∀ n ∈ T, ¬ n.Prime → z < n.minFac) :
    T.card = (T.filter Nat.Prime).card +
      ∑ q ∈ bp2Primes z s, (firstOwnerRows T q).card := by
  classical
  let C := T.filter fun n => ¬ n.Prime
  have maps : (↑C : Set ℕ).MapsTo Nat.minFac (bp2Primes z s) := by
    intro n hn
    obtain ⟨hnT, hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, htop⟩ := bounds n hnT
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs : n.minFac ≤ s := by
      by_contra! hgt
      have hsq := Nat.pow_le_pow_left (show s + 1 ≤ n.minFac by omega) 2
      have hfac := (gate1_minFac_sq_le_of_composite hn2 hc).1
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨head n hnT hc, hs⟩, hp⟩
  have rows (q : ℕ) : C.filter (fun n => n.minFac = q) = firstOwnerRows T q := by
    ext n
    constructor
    · intro h
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp h
      obtain ⟨hnT,hc⟩ := Finset.mem_filter.mp hn
      have hp := Nat.minFac_prime (show n ≠ 1 by have := (bounds n hnT).1; omega)
      have hlt : n.minFac < n := by
        have hle := Nat.minFac_le (show 0 < n by have := (bounds n hnT).1; omega)
        exact lt_of_le_of_ne hle (fun heq => hc (heq ▸ hp))
      exact Finset.mem_filter.mpr ⟨hnT, he, he ▸ hlt⟩
    · intro h
      obtain ⟨hnT, he, hlt⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnT, fun hp => by
        rw [hp.minFac_eq] at he
        omega⟩, he⟩
  have split := Finset.card_eq_sum_card_fiberwise maps
  rw [Finset.sum_congr rfl (fun q _ => congrArg Finset.card (rows q))] at split
  rw [← split]
  exact (T.card_filter_add_card_filter_not Nat.Prime).symm

theorem shell_closed_iff_composite {W z s A B : ℕ} {T : Finset ℕ}
    (shell : SingleSquareShell s A B) (rough : T ⊆ bp1RoughSurvivors W z A B) :
    bp2ClosedOnSubset T z s = T.filter (fun n => ¬ n.Prime) := by
  classical
  ext n
  constructor
  · intro h
    obtain ⟨hnT,q,hq,hdiv⟩ := Finset.mem_filter.mp h
    obtain ⟨hqs,hqprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hqle⟩ := Finset.mem_Ioc.mp hqs
    have hlower := (Finset.mem_Icc.mp (Finset.mem_filter.mp (rough hnT)).1).1
    refine Finset.mem_filter.mpr ⟨hnT, fun hp => ?_⟩
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hdiv
    have hs_sq : s ≤ s^2 := by nlinarith
    have hsa := shell.1
    omega
  · intro h
    obtain ⟨hnT,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hI,hn2,_,hh⟩ := Finset.mem_filter.mp (rough hnT)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd n
    have hge : z < n.minFac := Nat.lt_of_not_ge (fun hle => hh n.minFac hp hle hdiv)
    have hle : n.minFac ≤ s := by
      by_contra! hgt
      have hsq := Nat.pow_le_pow_left (show s + 1 ≤ n.minFac by omega) 2
      have hfac := (gate1_minFac_sq_le_of_composite hn2 hc).1
      nlinarith [shell.2.2, (Finset.mem_Icc.mp hI).2]
    exact Finset.mem_filter.mpr ⟨hnT,n.minFac,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hge,hle⟩,hp⟩,hdiv⟩

theorem slotTotals_rigid_on_carrier {U A B : Finset ℕ}
    (ha : A ⊆ U) (hb : B ⊆ U)
    (size : A.card ≤ 2 ∨ (U \ A).card ≤ 2) (heq : slotTotals A = slotTotals B) :
    A = B := by
  rcases size with h | h
  · exact slotTotals_rigid_of_card_le_two h heq
  · have hc : A.card = B.card := congrArg Prod.fst heq
    have sumEq (f : ℕ → ℕ) (hf : ∑ i ∈ A, f i = ∑ i ∈ B, f i) :
        ∑ i ∈ U \ A, f i = ∑ i ∈ U \ B, f i := by
      have h₁ := Finset.sum_sdiff ha (f := f)
      have h₂ := Finset.sum_sdiff hb (f := f)
      omega
    have comp : slotTotals (U \ A) = slotTotals (U \ B) := by
      apply Prod.ext
      · simp only [slotTotals, Finset.card_sdiff_of_subset ha, Finset.card_sdiff_of_subset hb, hc]
      · exact Prod.ext (sumEq id (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) heq))
          (sumEq (fun i => i^2) (congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) heq))
    have hcomp := slotTotals_rigid_of_card_le_two h comp
    ext i
    by_cases hu : i ∈ U
    · have hmem : i ∈ U \ A ↔ i ∈ U \ B := by rw [hcomp]
      simpa [Finset.mem_sdiff,hu] using not_congr hmem
    · exact ⟨fun h => False.elim (hu (ha h)), fun h => False.elim (hu (hb h))⟩

theorem profileFloor_exact_sparse_or_dense {A B : Finset ℕ} {K : ℕ}
    (ha : A ⊆ Finset.range K) (hb : B ⊆ Finset.range K)
    (sizeA : A.card ≤ 2 ∨ (Finset.range K \ A).card ≤ 2)
    (sizeB : B.card ≤ 2 ∨ (Finset.range K \ B).card ≤ 2) :
    profileFloor K (slotTotals A) (slotTotals B) = (A ∩ B).card := by
  have row (S : Finset ℕ) (h : S ⊆ Finset.range K) : S ∈ placements K (slotTotals S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, rfl⟩
  obtain ⟨P,hP,Q,hQ,h⟩ := profileFloor_attained ⟨A,row A ha⟩ ⟨B,row B hb⟩
  obtain ⟨hPc,hPt⟩ := Finset.mem_filter.mp hP
  obtain ⟨hQc,hQt⟩ := Finset.mem_filter.mp hQ
  have hp := slotTotals_rigid_on_carrier ha (Finset.mem_powerset.mp hPc) sizeA hPt.symm
  have hq := slotTotals_rigid_on_carrier hb (Finset.mem_powerset.mp hQc) sizeB hQt.symm
  simpa only [← hp, ← hq] using h.symm

theorem shifts_of_prefix {U P Q s : ℕ}
    (baseCover : ∀ E, 4 ≤ E → E ≤ U → E % 2 = 0 → Nonempty (GoldbachPrimePair E))
    (hp : P.Prime) (h3 : 3 ≤ P) (hn : IsNextPrimeAboveCutoff P Q)
    (legal : P+3+2*s ≤ Q+1) (within : P+3+2*s ≤ U) :
    (shiftedOverlapHits P s).Nonempty := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hits := (frameWinners_nonempty_iff_goldbach (by decide : 0 < 30) (P+3+2*s)).mpr
    (baseCover _ (by omega) within (by omega))
  rw [← forward_eq_frameWinners (by decide : 0 < 30) hp h3 hn legal] at hits
  obtain ⟨a,ha⟩ := hits
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

theorem prefix_223092870 {E : ℕ} (hlo : 4 ≤ E) (hhi : E ≤ 223092870) (he : E%2 = 0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases old : E ≤ 223092868
  · exact goldbach_through_223092868 hlo old he
  · have hE : E = 223092870 := by omega
    subst E
    exact ⟨⟨613,223092257,by change Nat.Prime 613; norm_num,
      by change Nat.Prime 223092257; norm_num,by decide,by decide⟩⟩

theorem shifts_through_223092870 {P Q s : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (hn : IsNextPrimeAboveCutoff P Q) (legal : P+3+2*s ≤ Q+1) (hi : P+3+2*s ≤ 223092870) :
    (shiftedOverlapHits P s).Nonempty :=
  shifts_of_prefix (fun _ => prefix_223092870) hp h3 hn legal hi

theorem selector_width_irrelevant (A B F : ℕ) :
    Goldbach.ExactFlickerGeneralizedGoldbachBinary.FTDMFlickerSelectorMarginAbove A F ↔
    Goldbach.ExactFlickerGeneralizedGoldbachBinary.FTDMFlickerSelectorMarginAbove B F := Iff.rfl

theorem fixed_bank_obstruction {W a k : ℕ} (hW : 0 < W) (ha : 2 ≤ a) (hdiv : a ∣ W)
    (hk : 2 ≤ k) :
    ¬ (2*k*W - a).Prime ∧ ¬ (2*k*W + a).Prime := by
  have hd : a ∣ 2*k*W := hdiv.trans (dvd_mul_left W (2*k))
  have haw := Nat.le_of_dvd hW hdiv
  have hlarge : 2*a < 2*k*W := by nlinarith [Nat.mul_le_mul_right W hk]
  constructor
  · intro h
    have := (Nat.dvd_prime_two_le h ha).mp (Nat.dvd_sub hd (dvd_refl a))
    omega
  · intro h
    have := (Nat.dvd_prime_two_le h ha).mp (dvd_add hd (dvd_refl a))
    omega

theorem finite_anchor_bank_fails (bank : Finset ℕ) (primes : ∀ a ∈ bank, a.Prime)
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ a ∈ bank, ¬ (2*k*(∏ x ∈ bank, x) - a).Prime ∧ ¬ (2*k*(∏ x ∈ bank, x) + a).Prime := by
  intro a ha
  exact fixed_bank_obstruction (Finset.prod_pos fun x hx => (primes x hx).pos) (primes a ha).two_le
    (Finset.dvd_prod_of_mem id ha) hk

theorem opposite_arm_owners_coprime {E a : ℕ} (he : E%2 = 0) (pa : a.Prime)
    (odd : a%2 = 1) (clip : a ≤ E) (live : ¬ a ∣ E) :
    (E-a).Coprime (E+a) := by
  apply Nat.coprime_of_dvd
  intro q pq hlo hhi
  have hdiff : q ∣ 2*a := by
    convert Nat.dvd_sub hhi hlo using 1
    omega
  rcases pq.dvd_mul.mp hdiff with h2 | hqa
  · have hq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h2
    subst q
    omega
  · have hq := (Nat.prime_dvd_prime_iff_eq pq pa).mp hqa
    subst q
    exact live (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hhi (dvd_refl a))

theorem square_gate_iff_prime {s : ℕ} (hs : 2 ≤ s) :
    Nonempty (ThreeBandCapacityCert 2 s s (s*s+1) ((s+1)*(s+1)-1)) ↔
      ∃ p, s*s < p ∧ p < (s+1)*(s+1) ∧ Nat.Prime p := by
  classical
  have topPos : 0 < (s+1)*(s+1) := by positivity
  have topEq := Nat.sub_add_cancel (show 1 ≤ (s+1)*(s+1) by omega)
  constructor
  · rintro ⟨c⟩
    obtain ⟨p,hp,hprime⟩ := prime_exists_of_threeBandCapacityCert c
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hp
    exact ⟨p,by omega,by omega,hprime⟩
  · rintro ⟨p,hlo,hhi,hp⟩
    have hs_sq : s ≤ s*s := by nlinarith
    have activeEmpty : bp2ClosedSlots 2 s s (s*s+1) ((s+1)*(s+1)-1) = ∅ := by
      ext n
      simp [bp2ClosedSlots,bp2ClosedOnSubset,bp2Primes]
    refine ⟨⟨⟨by nlinarith, by nlinarith,
      by rw [sq]; omega⟩, ?_, by decide, ?_, ?_⟩⟩
    · nlinarith [Nat.sub_le ((s+1)*(s+1)) 1, Nat.zero_le (s^3)]
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
      omega
    · rw [activeEmpty,Finset.card_empty,Finset.card_pos]
      refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hp.two_le,
        hp.coprime_iff_not_dvd.mpr (fun hd => ?_),?_⟩⟩
      · have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
      · intro q hq hqs hd
        have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
        omega

open Goldbach.Research.CubicSpecies
open Goldbach.Research.PrimorialContinuation
open FlickerWaveform.ExactSpeciesBridge (exactSpeciesOf_eq_PA_iff_prime)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (primorialUpTo)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

def cubicMarginAt (M : ℕ) : Prop :=
  ∃ z credit : ℕ, 2 ≤ z ∧ 2*M < (z+1)^3 ∧
    credit ≤ (cubicLowerComposites M z ∩ cubicUpperComposites M z).card ∧
    (cubicLowerComposites M z).card + (cubicUpperComposites M z).card <
      (cubicRoughLowerEndpoints M z).card + credit

theorem cubic_margin_iff_balanced_pair (M : ℕ) : cubicMarginAt M ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ p+q = 2*M ∧ 2*M < p^3 := by
  constructor
  · rintro ⟨z,credit,hz,guard,hcredit,hm⟩
    have balance := cubicSpecies_conservation hz guard
    dsimp only at balance
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (cubicSpeciesCell M z .P_A .P_A).card by omega)
    obtain ⟨hb,hp,hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hI,_,_⟩ := Finset.mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    exact ⟨p,2*M-p,(exactSpeciesOf_eq_PA_iff_prime (by omega)).mp hp,
      (exactSpeciesOf_eq_PA_iff_prime (by omega)).mp hq,by omega,by omega,by omega,
      guard.trans_le (Nat.pow_le_pow_left hlo 3)⟩
  · rintro ⟨p,q,hp,hq,h3,hord,hsum,hcube⟩
    let z := p-1
    have hz1 : z+1 = p := by dsimp [z]; omega
    have hz : 2 ≤ z := by omega
    have guard : 2*M < (z+1)^3 := hz1.symm ▸ hcube
    have mirror : 2*M-p=q := by omega
    have hm : p ∈ cubicSpeciesCell M z .P_A .P_A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        by rw [hp.minFac_eq]; omega, by rw [mirror,hq.minFac_eq]; omega⟩,
        (exactSpeciesOf_eq_PA_iff_prime (by omega)).mpr hp,?_⟩
      rw [mirror]
      exact (exactSpeciesOf_eq_PA_iff_prime (by omega)).mpr hq
    have hpos := Finset.card_pos.mpr ⟨p,hm⟩
    have balance := cubicSpecies_conservation hz guard
    dsimp only at balance
    exact ⟨z,_,hz,guard,le_rfl,by omega⟩

theorem track_floor_iff_balanced_pair (E : ℕ) :
    (∃ L W K N b H, PositiveTrackFloor E L W K N b H) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p+q=E ∧ q < p^3 := by
  constructor
  · rintro ⟨L,W,K,N,b,H,_,hb,hcube,clip,hfloor⟩
    let low := fun i : ℕ => L+W*i
    let high := fun i : ℕ => E-low i
    let A := cubeSlots low K N b H
    let B := cubeSlots high K N b H
    change 0 < profileFloor K (slotTotals A) (slotTotals B) at hfloor
    have lowerBound := profileFloor_le_matches (show A ⊆ Finset.range K from Finset.filter_subset _ _)
      (show B ⊆ Finset.range K from Finset.filter_subset _ _)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hfloor.trans_le lowerBound)
    obtain ⟨ha,hu⟩ := Finset.mem_inter.mp hi
    obtain ⟨hidx,hcopA,hclearA⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hcopB,hclearB⟩ := Finset.mem_filter.mp hu
    obtain ⟨h2,hord,hH⟩ := clip i (Finset.mem_range.mp hidx)
    change 2 ≤ low i at h2
    change low i ≤ high i at hord
    change high i ≤ H at hH
    have hp := (prime_iff_notMem_cubeProducts hb h2 (hord.trans hH) hcube hcopA).mpr hclearA
    have hq := (prime_iff_notMem_cubeProducts hb (h2.trans hord) hH hcube hcopB).mpr hclearB
    have hbp := (rough_iff_primorial_coprime hb h2).mpr hcopA
    rw [hp.minFac_eq] at hbp
    exact ⟨_,_,hp,hq,hord,Nat.add_sub_of_le (hord.trans (Nat.sub_le _ _)),
      (hH.trans_lt hcube).trans_le (Nat.pow_le_pow_left hbp 3)⟩
  · rintro ⟨p,q,hp,hq,hord,hsum,hcube⟩
    have h2 := hp.two_le
    have hb : IsNextPrimeAboveCutoff (p-1) p := ⟨hp,by omega,fun m hm hm' => by omega⟩
    have mirror : E-p=q := by omega
    have singleton (f : ℕ → ℕ) (prime : (f 0).Prime) (bot : p ≤ f 0) (top : f 0 ≤ q) :
        cubeSlots f 1 (p-1) p q = {0} := by
      have hcop := (rough_iff_primorial_coprime hb prime.two_le).mp (by rwa [prime.minFac_eq])
      have clear := (prime_iff_notMem_cubeProducts hb prime.two_le top hcube hcop).mp prime
      ext i
      constructor
      · intro hi
        exact Finset.mem_singleton.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)
      · intro hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact Finset.mem_filter.mpr ⟨by simp,hcop,clear⟩
    refine ⟨p,1,1,p-1,p,q,by decide,hb,hcube,?_,?_⟩
    · intro i hi
      obtain rfl : i=0 := by omega
      simpa [mirror] using And.intro h2 (And.intro hord (le_refl q))
    · have ha := singleton (fun i => p+1*i) (by simpa using hp) (by simp) (by simpa using hord)
      have hq' := singleton (fun i => E-(p+1*i)) (by simpa [mirror] using hq)
        (by simpa [mirror] using hord) (by simp [mirror])
      simp only [ha,hq']
      have hin : ({0} : Finset ℕ) ⊆ Finset.range 1 := by simp
      rw [profileFloor_exact_of_small hin hin (by simp) (by simp)]
      simp

theorem cubic_gate_supplies_track_gate (F : ℕ) (h : CubicSpeciesMarginAbove F) :
    ∀ M, F < M → ResidualMidpoint M → ∃ L W K N b H, PositiveTrackFloor (2*M) L W K N b H := by
  intro M hM hr
  obtain ⟨p,q,hp,hq,_,hord,hsum,hcube⟩ := (cubic_margin_iff_balanced_pair M).mp (h M hM hr)
  exact (track_floor_iff_balanced_pair (2*M)).mpr ⟨p,q,hp,hq,hord,hsum,by omega⟩

theorem signed_pair_iff_sum_or_difference (E : ℕ) :
    (∃ (p : ℕ) (v : ℤ), p.Prime ∧ v.natAbs.Prime ∧ (p : ℤ)+v=(E : ℤ)) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=E) ∨ (∃ a : ℕ, a.Prime ∧ (E+a).Prime) := by
  constructor
  · rintro ⟨p,v,hp,hv,he⟩
    cases v with
    | ofNat a =>
      change (p : ℤ) + (a : ℤ) = (E : ℤ) at he
      exact Or.inl ⟨p,a,hp,hv,by omega⟩
    | negSucc a =>
      change Nat.Prime (a+1) at hv
      have eqn : E+(a+1) = p := by omega
      exact Or.inr ⟨a+1,hv,eqn.symm ▸ hp⟩
  · rintro (⟨p,q,hp,hq,h⟩ | ⟨a,ha,h⟩)
    · exact ⟨p,(q : ℤ),hp,hq,by omega⟩
    · exact ⟨E+a,-(a : ℤ),h,by simpa using ha,by omega⟩

open Goldbach.ExactFlickerGeneralizedGoldbachBinary
open FlickerWaveform.ExactSpeciesBridge (primeConditionedReflectedBucket
  mirrored_goldbach_reflected_quota_and_catalan_iff)

theorem selector_iff_activation (A F : ℕ) :
    FTDMFlickerSelectorMarginAbove A F ↔ MidpointWaveActivationAbove F := by
  constructor
  · intro sel M hF hr
    have hM : 3 ≤ M := by have := hr.1; omega
    have quota := (mirrored_goldbach_reflected_quota_and_catalan_iff hM).1
    have species : Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A =
        ([.P_B,.SQ_A,.SQ_B,.SQ_SQ,.C_A,.SQ_A_C_A,.SQ_B_C_A,.C_C,.P_SQ,.P_C,.SQ_C,.P_SQ_C] :
          List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset := by
      ext sp
      unfold Operations.MUR.MURsummation.nonUnitExactSpecies13 Operations.MUR.MURsummation.allExactSpecies14
      cases sp <;> simp
    rw [← species] at quota
    have hsel := sel M hF hr
    dsimp only at hsel
    obtain ⟨p,hit⟩ := Finset.card_pos.mp (show 0 < (primeConditionedReflectedBucket .P_A M).card by omega)
    obtain ⟨row,phase⟩ := Finset.mem_filter.mp hit
    obtain ⟨bounds,hp⟩ := Finset.mem_filter.mp row
    obtain ⟨p3,pM⟩ := Finset.mem_Icc.mp bounds
    apply (Goldbach.Research.WaveActivation.midpointWaveActivation_iff_goldbachPrimePair hM).mpr
    exact ⟨⟨p,2*M-p,hp,(exactSpeciesOf_eq_PA_iff_prime (by omega)).mp phase,by omega,by omega⟩⟩
  · intro active M hF hr
    obtain ⟨w⟩ := active M hF hr
    exact (ftdm_selector_margin_of_midpointWaveActivation (A := 1) (W := 1) le_rfl Nat.one_pos
      (by have := hr.1; omega) w).2.1

open Topologies.SignedCoordinateGridTopology (neg_coprime_thirty_sq_mod_30_and_120)
open Operations.OMC.NegativePseudoPrimeParityBridge

theorem exterior_square_lanes (E : ℤ) {T : ℕ}
    (h2 : T%2 ≠ 0) (h3 : T%3 ≠ 0) (h5 : T%5 ≠ 0) :
    (E + ((T*T : ℕ) : ℤ))%30 = (E+1)%30 ∨ (E + ((T*T : ℕ) : ℤ))%30 = (E+19)%30 := by
  rcases (neg_coprime_thirty_sq_mod_30_and_120 h2 h3 h5).1 with h | h
  · right
    omega
  · left
    omega

theorem exterior_eight_lanes {E : ℤ} (rail : E%6 = 2) :
    (mod30WheelLanes \ {(E+1)%30,(E+19)%30}).card = 8 := by
  have h := mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four (E-10) (by omega)
  simpa only [omcUpperSqStruckLanes, show E-10+11 = E+1 by ring,
    show E-10+29 = E+19 by ring] using h

theorem exterior_prime_before_mixed_product {E x N b c : ℕ}
    (rail : E%6 = 2) (hp : (E+x).Prime) (start : 2 ≤ x)
    (hb : IsNextPrimeAboveCutoff N b) (big : 5 ≤ b) (hc : IsNextPrimeAboveCutoff b c)
    (rough : x.Coprime (primorialUpTo N)) (window : x < b*c) :
    x.Prime := by
  obtain ⟨t,tp,bt,top⟩ :=
    (LimitsAndBounds.PrimeProgressionPnPlusOneRules.kummer_centralBinomial_bertrand_witness
      (q := 2) (show 1 ≤ b by omega)).2
  have ct : c ≤ t := le_of_not_gt (fun below => hc.2.2 t bt below tp)
  have csq : c ≤ b*b := by nlinarith [Nat.mul_le_mul_left b (show 2 ≤ b by omega)]
  have cube : x < b^3 := by nlinarith [Nat.mul_le_mul_left b csq]
  apply (prime_iff_notMem_cubeProducts hb start le_rfl cube rough).mpr
  intro hit
  obtain ⟨⟨d,r⟩,hr,heq⟩ := Finset.mem_image.mp hit
  obtain ⟨prod,hbd,hdr,_⟩ := Finset.mem_filter.mp hr
  obtain ⟨hd,hr⟩ := Finset.mem_product.mp prod
  have dp := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hd).2
  have rp := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hr).2
  change d*r = x at heq
  change b ≤ d at hbd
  change d ≤ r at hdr
  change Nat.Prime d at dp
  change Nat.Prime r at rp
  rcases eq_or_lt_of_le hdr with hsame | hdistinct
  · subst r
    have hm : d%3 ≠ 0 := by
      intro hzero
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three dp).mp (Nat.dvd_of_mod_eq_zero hzero)
      omega
    have hsq : (d*d)%3=1 := by
      rw [Nat.mul_mod]
      rcases (show d%3=1 ∨ d%3=2 by omega) with h|h <;> rw [h]
    rw [heq] at hsq
    have hdiv : 3 ∣ E+x := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv
    omega
  · have hbr : b < r := hbd.trans_lt hdistinct
    have hcr : c ≤ r := le_of_not_gt (fun hlt => hc.2.2 r hbr hlt rp)
    have hprod := Nat.mul_le_mul hbd hcr
    omega

theorem exterior_iff_negative_quotient (E : ℤ) (p W : ℕ) (hW : 0 < W) :
    (Topologies.SignedModularSignatures.signedQRSignatureOf (E-(p : ℤ)) W).quotient < 0 ↔
      E < (p : ℤ) := by
  have pos : (0 : ℤ) < W := by exact_mod_cast hW
  simp only [Topologies.SignedModularSignatures.signedQRSignatureOf,
    ite_eq_right (Nat.ne_of_gt hW)]
  constructor
  · intro h
    by_contra! hle
    have nonneg := Int.ediv_nonneg (show 0 ≤ E-(p : ℤ) by omega) pos.le
    omega
  · intro exterior
    exact Int.ediv_neg_of_neg_of_pos (by omega) pos

open FlickerWaveform.ExactSpeciesBridge
open ExactSpecies.ExactSpecies_canonicalDefinitions
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Retaining the degree in z gives the complete marker polynomial at one address. -/
theorem mirrored_form_at_address (A M p : ℕ) :
    (mirroredGoldbachFlickerPoly A M).coeff p =
      if p ∈ (Finset.Icc 3 M).filter Nat.Prime then
        wavesetFlicker5MarkerPoly A ((2*M-p)/A) ((2*M-p)%A) else 0 := by
  classical
  simp [mirroredGoldbachFlickerPoly, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- The five corrected markers recognize a prime at any reconstructed coordinate. -/
theorem reconstructed_prime_marker {n : ℕ} (hn : 2 ≤ n) (A : ℕ) :
    (wavesetFlicker5MarkerPoly A (n/A) (n%A)).coeff (fiveMarkerDeg 1 0 0 0 0) =
      if n.Prime then 1 else 0 := by
  classical
  let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have conservation := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation
    (n := n) (by omega)
  change I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.j0 = I.j - I.s ∧ _ at conservation
  have marker : fiveMarkerDeg 1 0 0 0 0 = fiveMarkerDeg I.k I.j0 I.ell I.s I.B ↔ n.Prime := by
    constructor
    · intro h
      have hk : I.k = 1 := by simpa [fiveMarkerDeg] using (congrArg (fun d => d 0) h).symm
      have hj0 : I.j0 = 0 := by simpa [fiveMarkerDeg] using (congrArg (fun d => d 1) h).symm
      have hl : I.ell = 0 := by simpa [fiveMarkerDeg] using (congrArg (fun d => d 2) h).symm
      have hj : I.j = 0 := by omega
      apply (exactSpeciesOf_eq_PA_iff_prime hn).mp
      change classify5Tuple I = .P_A
      simp [classify5Tuple, hk, hj, hl]
    · intro hp
      have hpa := (exactSpeciesOf_eq_PA_iff_prime hn).mpr hp
      change classify5Tuple I = .P_A at hpa
      have hshape : I.k = 1 ∧ I.j = 0 ∧ I.ell = 0 := by
        unfold classify5Tuple at hpa
        simp only [Bool.and_eq_true, beq_iff_eq] at hpa
        split_ifs at hpa
        rename_i _ hje hk
        exact ⟨hk, hje.1, hje.2⟩
      obtain ⟨hk, hj, hl⟩ := hshape
      have hs : I.s = 0 := by omega
      have hj0 : I.j0 = 0 := by omega
      have rank := (ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare hn).mpr (Or.inl hp)
      change I.k + I.ell + (1 - (1 - (I.B + I.ell))) = 1 at rank
      have hB : I.B = 0 := by omega
      rw [hk, hj0, hl, hs, hB]
  have hmon :
      (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ)^I.k * MvPolynomial.X 1^I.j0 *
        MvPolynomial.X 2^I.ell * MvPolynomial.X 3^I.s * MvPolynomial.X 4^I.B =
        MvPolynomial.monomial (fiveMarkerDeg I.k I.j0 I.ell I.s I.B) 1 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    ext i
    fin_cases i <;> simp [fiveMarkerDeg]
  unfold wavesetFlicker5MarkerPoly
  rw [Nat.div_add_mod, hmon, MvPolynomial.coeff_monomial]
  exact if_congr (eq_comm.trans marker) rfl rfl

/-- The prime coefficient at each physical address is the FTDM winner bit.
It retains the diagonal and excludes the prime-two seed from the odd generator. -/
theorem mirrored_address_prime_bit {A M : ℕ} (hA : 0 < A) (p : ℕ) :
    ((mirroredGoldbachFlickerPoly A M).coeff p).coeff (fiveMarkerDeg 1 0 0 0 0) =
      if 3 ≤ p ∧ p ∈ frameWinners A (2*M) then 1 else 0 := by
  classical
  rw [mirrored_form_at_address]
  by_cases h : p ∈ (Finset.Icc 3 M).filter Nat.Prime
  · obtain ⟨hi, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨h3, hm⟩ := Finset.mem_Icc.mp hi
    simp [h, reconstructed_prime_marker (n := 2*M-p) (by omega) A, mem_frameWinners hA,
      h3, hm, hp, show 2 ≤ p by omega]
  · have hn : ¬(3 ≤ p ∧ p ∈ frameWinners A (2*M)) := by
      rintro ⟨h3, hw⟩
      obtain ⟨⟨_, hm⟩, hp, _⟩ := (mem_frameWinners hA).mp hw
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, by omega⟩, hp⟩)
    simp [h, hn]

/-- Summing over any physical set of degrees counts its distinct FTDM winners once. -/
theorem mirrored_prime_mass_on_clip {A M : ℕ} (hA : 0 < A) (T : Finset ℕ) :
    (∑ p ∈ T, ((mirroredGoldbachFlickerPoly A M).coeff p).coeff (fiveMarkerDeg 1 0 0 0 0)) =
      ((T.filter (fun p => 3 ≤ p ∧ p ∈ frameWinners A (2*M))).card : ℤ) := by
  classical
  simp_rw [mirrored_address_prime_bit hA]
  rw [← Finset.sum_filter]
  simp

/-- On every legal P(n+1) shift the older prime bitmap determines each coefficient. -/
theorem mirrored_prime_bit_from_previous_bitmap {P Q A M s : ℕ}
    (hA : 0 < A) (hP : P.Prime) (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hE : 2*M = P+3+2*s) (hstop : P+3+2*s ≤ Q+1) (p : ℕ) :
    ((mirroredGoldbachFlickerPoly A M).coeff p).coeff (fiveMarkerDeg 1 0 0 0 0) =
      if 3 ≤ p ∧ p ∈ ((shiftedOverlapHits P s).filter
        (fun j => oddSlot (s+j) ≤ P-2*j)).image (fun j => oddSlot (s+j)) then 1 else 0 := by
  classical
  rw [mirrored_address_prime_bit hA]
  simp only [forward_eq_frameWinners hA hP h3 hQ hstop, ← hE]

end ExactFlickerTheorem.RegressionReview
```

</details>
