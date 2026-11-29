from b14_common import D,store,Fraction
from b14_report import tab

def identities(v):
    base=r"""# Arithmetic identities and G2.48 handoff · Batch 14

## A · Universal all-scale exact identities

### 1. Clipped quotient clocks, depth bands and disjoint first ownership

Let \(A>0\), \(p\) be prime, \(e\ge1\), \(x=tA+r\) with \(0\le r<A\), \(g=\gcd(A,p^e)\), \(T=p^e/g\). The natural address is a depth-\(e\) hit precisely when \(g\mid r\) and \(t\equiv -(r/g)(A/g)^{-1}\pmod{T}\). Divide the linear congruence by \(g\). The inverse exists modulo \(T\); for \(T=1\) its phase is the unique residue 0. Intersect the quotient progression with both endpoints and the proper-square condition \(p^2\le x\). Count the resulting progression by prefix subtraction. A phase interval crossing a wave seam is the disjoint union of its two clips.

For the unguarded Nested Depth pulses \(D_e(x)=[p^e\mid x]\), \(D_0=1\), let \(H_e=pD_e-D_{e-1}\). Over any complete period divisible by \(p^e\), the sum of \(H_e\) is zero. For \(f<e\), \(H_f\) is constant on each progression of spacing \(p^{e-1}\) and \(H_e\) sums to zero across its \(p\) refinements. This gives exact pairwise orthogonality of depths on that complete period. On a proper-square clipped ray, apply the count on the portion after onset and retain the prefix residual. The conductor threshold and wave boundary may meet at a single address, which is included exactly when it satisfies the half-open interval convention.

For a head block \(B\) and tail conductor set \(P\) forming an initial segment above the head cutoff, the struck positions are the disjoint sum of least-owner fibers \(F_p(B)\), \(p\in P\). Thus \(|B|-\sum_{p\in P}|F_p(B)|\) is the exact remaining count. A nonempty block guarantees a survivor between its head-rank endpoints. Comparing endpoints of successive occupied blocks, with exterior sentinels, gives an upper bound \(D\) for each coalesced gap at an earlier conductor stage. Then \(2d_Ld_R\le C(D)=2\lfloor D/2\rfloor\lceil D/2\rceil\). For disjoint conductor intervals, summing \(K_j C(D_j)\) bounds total spend. The last-cut recurrence follows by choosing the final consecutive conductor interval. For \(m>0\), \(K=\sum_j K_j>0\), and \(\bar C=\sum_jK_j C(D_j)/K\), the normalized spend is exactly \((K/m)\bar C/(m+1)\). At \(K=0\) the spend is zero. [G2.47](../../Goldbach/Research/PairedContinuation/Batch13HeadHullSparsityAndLiftedVetoTransfers.lean)

### 2. Bilateral physical partitions, signed squares and the single-hit chart

If the head \(H\) contains lower and upper composite sets \(A,B\), its PA-PA count equals \(|H|-|A|-|B|+|A\cap B|\). For any disjoint partition \(H=\bigsqcup H_i\), the sum of the integer positive parts \((|A_i|+|B_i|-|H_i|)_+\) is at most \(|A\cap B|\). In particular the physical quotient \(\lfloor x/210\rfloor\) supplies a valid partition, including clipped and empty cells. Refinement increases or preserves the floor by subadditivity of positive parts. Taking the maximum with CRT debit credit and the least-selected-pair intersection preserves the inequality. The two-level grouped energy cap follows by charging the union in each of two conductor groups and adding the two charges.

For gap 2 the signed Mod-30 square obstruction lies in residues 3 and 21. Its intersection with the eight unit residues is empty. On the physical twin carrier \((6j-1,6j+1)\), the lower slot is square-immune since an odd square is 1 or 3 modulo 6. [#149 signed square theorem](../../TwinPrimes/SignedPolignacTwinBridge.lean)

If the four roots corresponding to two distinct sites of a frame are distinct modulo \(q\), the translation of the \(q\)-wheel can forbid at most one site of that frame. A sufficient arithmetic guard is \(q>6(L-1)+2\) for step 6 and gap 2. Given \(N\) live sites in the frame and two guarded tail primes \(q_1,q_2\), the numbers of phase pairs killing exactly zero, one and two distinct sites are

\[
 (q_1-2N)(q_2-2N),\quad
  2N(q_1+q_2-4N)+4N,\quad
  4N(N-1).
\]

Each single site has two forbidden phases per prime. The one-site count includes the diagonal where both primes hit the same site. The sum is \(P_2=q_1q_2\). This gives exact moments at every nonnegative integer order on this guarded two-prime chart. The frame-locked exponential contraction follows from R13a→R13b when its hypotheses hold. [Character weld](../../TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean)

### 3. H1 quotient support, centered floors and Exact Species

For an odd candidate cofactor \(k\) on a dense H1 bank, a guarded product \(pqk\in[L,R]\) exists for a particular middle conductor \(p\in(z,c]\) exactly when the prime conductor table contains a \(q\) in

\[
 \left[\max(c+1,\lceil L/(pk)\rceil),\ 
       \min(\lfloor R/(pk)\rfloor,\lfloor B_{dense}/p\rfloor,pk)\right].
\]

The last bound is the square guard \(q^2\le pqk\). An empty interval contributes zero. Summing the prime range cardinalities gives the exact cofactor multiplicity. The full support can be used with separate wheel classes because assigning a position to its coordinate residue partitions it. All hit moments stay fixed after removing zero-hit coordinates. In particular \(C_{feas}=C_+\) when the exact quotient test supplies membership.

For a stratum of \(a>0\) feasible positions, \(G\) primes, total hits \(N\) and second moment \(L_2\), both

\[
 N-\lfloor\sqrt{(a-G)L_2}\rfloor,\qquad
 \left\lceil\frac{GN-\lfloor\sqrt{G(a-G)(aL_2-N^2)}\rfloor}{a}\right\rceil
\]

are integer lower bounds for prime hits. The first follows by bounding composite hits by Cauchy–Schwarz. The second follows by centering the prime indicator and multiplicity. Zero and any previously valid floor can enter a maximum. Distinct strata sum. Empty strata give zero. For positive composite hit mass \(Q\), \(\kappa_C=(C/C_+)\kappa_{C,+}\) with \(\kappa_{C,+}=C_+L_C/Q^2\ge1\). Equality requires constant positive multiplicities. The weighted form uses positive weights on each occupied stratum and the corresponding two Cauchy–Schwarz sums.

For each prime exponent \(e\), the linear, square and cube registers use \(\rho=[e=1]\), \(c=[e\ge3\ \text{odd}]\), \(s=\lfloor e/2\rfloor-c\). Then \(e=\rho+2s+3c\). Applying the canonical Fine-14 decision tree to these registers preserves its exclusive labels. The LPF and GPF partitions are each disjoint. The pure-square group is selected by zero linear and cube registers, separate from distinct semiprimes and the remaining parity-of-Ω groups. [Fine-14 classifier](../../ExactSpecies/ExactSpecies_canonicalDefinitions.lean)

### 4. Cubic Goldbach debit, lifted veto and polygonal parity

Fix a finite lower chart of PA donors and a reflected upper chart with addresses at least 2. When \((z+1)^3\) exceeds all upper addresses in the cubic rough bank, a rough composite has exactly two prime factors counted with multiplicity. Its unique \(p\le q\) decomposition includes \(p=q\). Write \(F\) for PA donors meeting the rough bank and \(U\) for those meeting its semiprime bank. Then \(W=F-U\) exactly. When \(U>0\), \(F/U>1\) is exactly the strict positivity test; when \(U=0\), \(F>0\) is the receiver. Any clipped subcarrier satisfies the same identities with its own counts.

For wheel prime \(t\le z\), the projected donor-veto class of the upper composite \(x\) is \(x\equiv E\pmod t\). Its only admissible PA exception has donor \(E-x=t\), so there is at most one per prime. At resonance \(t\mid E\), the class is empty on the rough bank. On the CRT residue histogram, along a coordinate \(t\), summing each fiber then subtracting the original entry is exactly removing the matching residue. Products of the commuting operators expand to divisor inclusion–exclusion. A non-squarefree physical anchor retains its powers for coordinates and the PA veto depends only on its squarefree support. The unit exception at physical address 1 is handled separately when the window includes it.

For the clipped OMC chart, \(W=|P_{low}|-|A_{miss}|=|P_{low}|+|P_{up}|-|W_{win}|+|CC|\). Each owner partition on \(A_{miss}\) sums to its cardinality. The uncancelled signed lower sum is \(\chi_4\), giving counts \((W\pm\chi_4)/2\). For odd endpoints with even sum \(E\), the sign of the upper factor is the lower sign when \(E\equiv2\pmod4\) and its opposite when \(E\equiv0\pmod4\). The paired product sum is thus \(W\) or \(-W\) respectively. The two constituent signs can still be recovered from the retained one-arm sign and rail.

For pure squares on paired odd unit rails, \(T^2\equiv1\pmod6\). On E04/E10 all valid paired unit addresses are 5 modulo 6. The square class is therefore empty. Each of the pairs (R5,R7), (R7,R11), (R7,R7) excludes odd pure squares because neither residue is 1 modulo 12. This applies to the pure-square pseudoclass as well as SQ-A. [E04/E10 square extinction](../../Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean)

For polygon order \(p\ge3\), let \(P_p(n)=n+(p-2)n(n-1)/2\). For positive odd \(L\), integer \(b\ge0\), and \(U=E-L\),

\[
 P_p(b+L)-P_p(b)=L U
 \quad\Longleftrightarrow\quad
 (p-2)(b+(L-1)/2)=U-1.
\]

Expand the two triangular terms and cancel the positive factor \(L\). The unique base exists exactly when the quotient of \(U-1\) by \(p-2\) is integral and at least \((L-1)/2\). When \(L\le U\) and both are odd positive, order 3 admits the pair. At the literal diagonal \(L=p\), the congruence reduces to \(p-2\mid E-3\), still with the base nonnegativity condition.

### 5. Catalan projection on the species raster

Let \(R(n)\) denote the clipped raster multiplicity assigned to physical address \(n\) and let \(\tau(n)\) be its Fine-14 label. The exact count in species \(s\) is \(\sum_n R(n)[\tau(n)=s]\). On the same addresses the Catalan projection is

\[
 C_s(X)=\sum_{n\le X} R(n)[\tau(n)=s]\frac{\chi_4(n)}{n^2}.
\]

The six-marker polynomial attaches the rational weight before selecting marker coefficients. Its all-ones marker specialization recovers the corresponding Catalan series. The raster disjoint owner partition may be summed before or after this weighting. For a mirrored pair, the product of the two weight factors equals \(w_G(a(E-a))\) by multiplicativity. Both signed factors remain recoverable on the physical rail. Counts evaluate the unweighted species projection and the Catalan projection retains each address denominator.

For any finite selected carrier with multiplicities \(w(n)\) and signed prefixes \(A(j)=\sum_{1\le n\le j}w(n)\chi_4(n)\), summation by parts gives

\[
 \sum_{n=1}^{N}\frac{w(n)\chi_4(n)}{n^2}
 =\frac{A(N)}{N^2}+
 \sum_{n=1}^{N-1}A(n)\left(\frac1{n^2}-\frac1{(n+1)^2}\right).
\]

Substitute \(w(n)\chi_4(n)=A(n)-A(n-1)\) and telescope. For a fixed indicator carrier the infinite weighted sum converges absolutely since the absolute summands are at most \(1/n^2\). For the full odd indicator its value is Catalan's constant \(G=\beta(2)\). The kernel implements the finite rational weights. The irrationality theorem concerns the full series. [Kernel Catalan weights](../../ExactSpecies/Catalan/CatalanWeightingFunctions.lean) · [Catalan irrationality formalization](https://github.com/openai/math/blob/main/lean/docs/005.md)

## B · Mathematical scope of sufficient conditions

| Receiver | Condition | Explicit witness delimiting its use |
| --- | --- | --- |
| Dimensionless survival | The strict spend-to-collapse comparison needs an upper bound below one. Exponent transfer additionally needs a scale-uniform gap envelope and a bound on owner-debit intensity. | A block of four head indices can retain rank 1 alone. Its endpoint bound gives 24 versus collapse 20, even with that survivor. |
| Exponential twin weld | The four-root hypothesis concerns every nonzero displacement in the clipped frame. | \(q=5,d=5\) repeats both forbidden roots for step 6 and gap 2. Also \((119,121)\) includes a physical upper square while the signed theorem holds. |
| Active cofactor H1 | Every possible hit must remain within the certified support. | The multiplicities \(1,0\) have dilute κ 2 and active κ 1. Keeping the empty slot dilutes the normalized ratio by 2. Deleting the hit changes both moments. |
| Cubic and polygonal Goldbach | The cubic decomposition uses the strict upper horizon. The polygon map uses its aperture, quotient and nonnegative base. | For \(z=4\), the rough coordinate \(5^3=125\) at equality contributes a third factor. At \(E=28\), order 5 forces the odd lower PA candidate 3 and upper 25. The same even target admits \(5+23\) in the triangular chart. |

## C · Verified finite computational domains
"""
    best=v['T1'][-1];scale=v['T3'][-1]
    base+=rf"""
| Track | Domain | Verified arithmetic |
| --- | --- | --- |
| T1 | 112 Legendre shells through the eight near \(10^9\), each on five anchors | All 112 native certificates clear. The largest-scale maximum of the best per-shell bounds is {best[4]}. The final four-fifths step is recorded as {best[-1]}. |
| T2 | 48 twin windows, 16 grouped-energy cases and four physical scale anchors | First tested joint cutoff is (β,γ)=(.34,.45), using aligned Mod-210 Fréchet cells. The exponential wheel check floors to zero on every clipped character frame. |
| T3 | 128 terminal dense H1 bands through \(3\times10^8\) | 128/128 weighted active-support results below 2.5. High-scale minimum H1 floor {scale[-1]:,}. |
| T4 | 21,772,803 lags and {len(v['p']['t4']['fixtures'])} clipped fixtures across 10!, 11!, 12! | Exact cubic debit gives strict positivity across the full slides. The local aperture fixture at \(E=479001610\) has \(F=U=4\). |

The trial scales are computational domains. The identities in A hold at every admissible scale. A uniform quantitative survival theorem would additionally need the corresponding strict arithmetic condition from B.

### G2.48 Lean handoff

1. Compose the \(\gcd\)-reduced #017 depth clock with half-open wave clipping, #125 complete-period depth cancellation and G2.47 exact LPF block occupancy. Transfer endpoint ceilings to the existing last-cut receiver.
2. Instantiate the G2.47 Fréchet receiver by physical quotient cells. Prove the guarded two-prime moment distribution by counting diagonal and off-diagonal kills. Carry the four-root hypothesis explicitly into the R13 weld.
3. Express H1 quotient-zone admissibility by two interval inequalities and preserve multiplicities with support restriction. Apply the active-support Cauchy–Schwarz receiver and the canonical Fine-14 classifier.
4. Weld the exact cubic donor convolution and squarefree CRT fiber transform to the OMC partition. Retain complete physical residues for all phase lifts. Compose the doubled prime-gonal equality with the clipped quotient receiver and chiral counts.

[Batch 14 report](REPORT_Codex_GapPlacement_Batch14.md) · [G2.47 existing theorem source](../../Goldbach/Research/PairedContinuation/Batch13HeadHullSparsityAndLiftedVetoTransfers.lean)
"""
    store(D/'ARITHMETIC_IDENTITIES_Batch14.md',base.encode())

