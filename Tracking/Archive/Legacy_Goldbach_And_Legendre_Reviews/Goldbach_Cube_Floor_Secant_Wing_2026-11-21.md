# Cube-floor secant wing and the target-determined square cutoff

21 November 2026 · ExactFlickerTheorem · Goldbach research

The proposed zero-obstruction theorem holds on the strict cube wing when \(q\) is the first prime above the tested cutoff \(P_n\). It also gives a larger exact screen at the same cutoff. Optimizing that screen over \(q\) yields a cutoff computed directly from the target, before any search for a prime pair. [Lean module](../Goldbach/Research/CubeFloorSecantWing.lean)

## The decoder and the radius

Write \(E=2M\), \(s=M-r\), \(p=M+r\), \(W=sp\). On \(0\le r\le M\), for each integer \(\ell\ge1\),
\[
J_\ell=M^2+(\ell-1)r^2=W+\ell r^2.
\]
For prime \(\ell\), the decoder fires precisely when \(\ell\) divides \(s\) or \(p\). Lean proves the same disjunction for the three Flicker pulses at their quotient and slot addresses. The historical channel-five decoder uses an additional quadratic expression to identify the struck side. Its common factor test is sufficient for bilateral clearance. [Quadratic identity and FTDM pulses](../Goldbach/Research/CubeFloorSecantWing.lean#L43) · [Historical channel-five decoder](../../ES_Zeros/Step188_DualCayleyTrianglesPtolemyChannel5DecoderAndBooleanRadiusMasks_v1.lean#L143) · [Secant product](../Goldbach/SecantParabola.lean#L12)

For odd \(s\), the other endpoint is also odd. Clearing the odd primes through \(P_n\) is equivalent to \(\operatorname{lpf}(s),\operatorname{lpf}(p)\ge q\), provided both endpoints are at least two. On the wing \(q\le s\le p\) and \(sp<q^3\). A composite endpoint would have size at least \(q^2\), hence the product would be at least \(q^3\). Conversely, prime endpoints of size at least \(q\) clear every tested source. Both endpoint orders are therefore one and the product order is two on every hit. The code returns the project's ordered Goldbach witness at those addresses. [Zero-obstruction theorem and order](../Goldbach/Research/CubeFloorSecantWing.lean#L170)

The exact first nonnegative radius is
\[
r_{\min}(M,q)=
\begin{cases}
0 & M^2<q^3,\\
1+\lfloor\sqrt{M^2-q^3}\rfloor & M^2\ge q^3.
\end{cases}
\]
Retain radii through \(M-q\) with \(M-r\) odd. For odd \(q\), this physical wing is nonempty exactly when \(q\le M\) and \(2M<q^2+q\). Its outside edge has endpoints \(q\) and \(2M-q\). At equality, the example \((5,25)\) clears 3 and has product \(5^3\). A skipped prefix source also matters. \((7,25)\) has product below \(7^3\) and clears 3, while its upper endpoint is divisible by the skipped prime 5. [Radius threshold](../Goldbach/Research/CubeFloorSecantWing.lean#L97) · [Nonempty wing and boundary checks](../Goldbach/Research/CubeFloorSecantWing.lean#L214)

## One square screen for all cube cutoffs

At fixed \(q\), the inequalities \(q\le s\) and \(sp<q^3\) imply \(p<q^2\). The decoder still certifies both endpoints whenever \(q\le s\le p<q^2\), even when \(sp\ge q^3\). In fact, whenever the strict odd wing exists, \(2M-q<q^2\). This puts the **entire** odd interval \(q\le s\le M\) within the square cutoff. [Square criterion](../Goldbach/Research/CubeFloorSecantWing.lean#L147) · [Full physical interval](../Goldbach/Research/CubeFloorSecantWing.lean#L238)

A pair can occur in some cleared cube wing exactly when both endpoints are prime and \(p<s^2\). Necessity follows from \(q\le s\) and \(p<q^2\). For sufficiency take \(q=s\), with the prefix ending immediately below \(s\). Since \(s+p=E\), the size condition is \(s(s+1)>E\). Let
\[
N(M)=\max\{t:t(t+1)\le 2M\}
     =\left\lfloor\frac{\sqrt{8M+1}-1}{2}\right\rfloor ,
\qquad q_*=\min\{p>N(M): p\text{ prime}\}.
\]
For \(s\ge3\), one square screen through \(N(M)\), with lower endpoint at least \(q_*\), recovers exactly the union of hits from **all** cube cutoffs. An integer cutoff and its largest tested prime give the same source set. [Optimization over cuts](../Goldbach/Research/CubeFloorSecantWing.lean#L246) · [Single-cutoff equivalence](../Goldbach/Research/CubeFloorSecantWing.lean#L276)

Every eligible lower address in the native FTDM frame has a disjoint assignment. A prime \(s\le N(M)\) uses the existing small-summand branch with its reflected endpoint. The other winners are precisely the radii of the single square screen. On a two-unit advance, a cleared positive radius with a composite old upper endpoint gives a release on the old owner's ray. Thus the new criterion also feeds the previous Twin and Goldbach transfer. The all-even capstone accepts nonemptiness of either branch on each residual midpoint beyond the verified prefix. That nonemptiness still needs a proof for arbitrary residual midpoints. [Frame partition and capstone](../Goldbach/Research/CubeFloorSecantWing.lean#L324) · [Transfer review](Goldbach_Twin_Workspace_Review_2026-11-21.md)

## Worked and independent checks

| Even target | Cutoff and next prime | Result |
|---|---|---|
| 52 | \(N=6,\ q=7\) | The strict wing has only \(r=19\), giving \((7,45)\). The square screen gives exactly \((23,29)\) and \((11,41)\). At \(q=11\) the strict cube wing contains both winners. |
| 4,194,314 | \(N=2047,\ q=2053\) | The strict wing certifies \((2053,4{,}192{,}261)\) at \(r=2{,}095{,}104\). |
| 4,194,316 | \(N=2047,\ q=2053\) | The strict wing has zero hits. The square screen certifies \((2{,}096{,}867,2{,}097{,}449)\) at \(r=291\). |

The two larger examples check clearance using the equivalent odd-divisor scan of the single physical product. The equivalence follows because a composite divisor has a prime divisor already in the tested prefix. [Executable check](../Goldbach/Research/CubeFloorSecantWing.lean#L67) · [Kernel examples](../Goldbach/Research/CubeFloorSecantWing.lean#L367)

An independent enumeration tested every \(3\le M\le300\) and every odd prime \(q\le M\), giving 10,088 midpoint and cutoff combinations. Direct trial primality agreed with testing \(J_\ell\bmod\ell\) on all 351,762 strict-cube rows and all 420,402 square rows. Counts across cutoffs include repeated radii. Of 8,505 nonempty physical cube wings, 453 had zero cleared rows. At the single target-determined cutoff, the strict wing supplied 249 winning rows over 179 midpoints. The square screen supplied 2,976 winning rows over all 298 midpoints. Taking the union over every cube cutoff independently reproduced those same 2,976 midpoint and radius pairs. [Reproduce the trial-division audit](Build_Audits/audit_goldbach_secant_wing.py)
