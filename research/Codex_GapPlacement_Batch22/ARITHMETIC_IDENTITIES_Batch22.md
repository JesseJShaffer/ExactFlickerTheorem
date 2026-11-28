# Arithmetic identities for GapPlacement Batch 22

## Tier A — identities and finite certificate rules

### Coordinates, anchored waves and first ownership

Fix the anchor \(A>0\) and a positive physical address \(n\). The two Euclidean divisions are

\[
 n=A t_{\rm wave}+r_{\rm slot}=d u_{\rm cof}+{\rm rem},\qquad 0\le r_{\rm slot}<A,\quad 0\le {\rm rem}<d.
\]

For a reflected endpoint \(F-a\), the reflected wave quotient borrows one exactly when \(a\bmod A>F\bmod A\). An upper pulse of depth \(e\) at source \(p\) on a lower slot \(r\) requires \(At\equiv F-r\pmod{p^e}\). With \(g=(A,p^e)\), its physical copies exist exactly if \(g\mid F-r\) on an unrestricted wave. The solution for \(t\) modulo \(p^e/g\) follows by inverting \(A/g\), with period one when \(g=p^e\). Relative to the lower pulse at the same slot the shift is \(FA^{-1}\) for \(g=1\). Intersect these copies with the clipped physical bounds. Read both endpoints at their own wave quotients. The split uses the frozen prefix \([1,A)\) and translated cells \([tA,(t+1)A)\) before summing chiral or weighted contributions. [Physical phase and borrow checker](cross22.py)

Every composite \(n\) has one proper first owner \(p=\mathrm{LPF}(n)\), with \(n=pu\), \(p\le u\), \(\mathrm{LPF}(u)\ge p\). Thus \(p\le\lfloor\sqrt n\rfloor\). The remaining cofactor can have a GPF above the source bound. A prime carries a self-header and zero proper hits. For positive \(n\), the source power \(p^e\) is present exactly when \(p^e\mid n\), including equality at onset. The product of the smallest \(k\) eligible distinct primes bounds the first address capable of having \(k\) such contributors. For an odd owner the two signed coordinates are \((p\bmod4,u\bmod4)\). Source 2 and the unit have separate treatments where they occur. Odd whole squares have positive endpoint sign. On the unit rail \(1\bmod6\) of \(4P_{\max}\#\), the fraction of square residues drops by a factor of two at each new odd prime above 3. The finite square-ladder check uses the actual residue sets. [Source placements](gold22.cpp) · [Independent endpoint certificates](spot22.py)

### T4 — bank-intersected placement

Let \(F=E+d=2M\). On the repeating donor middle keep the lower arm pinned. The held bank has lower and old upper prime. The release bank has lower prime, old upper composite, and \((E-a,d)=1\). Every new winner is in their union in these windows: a common divisor of the old upper and \(d\) divides the new upper, and any prime divisor of \(d\) is strictly smaller than the new upper. On each bank remove head losses to obtain stock \(H\). Partition the physical middle into chart cells \(B_i\). With \(D\) the tail losses over the physical square cutoff,

\[
 \sum_i\bigl(|H\cap B_i|-|H\cap B_i\cap D|\bigr)=|H\setminus D|.
\]

Summing over the disjoint banks gives the exact middle reserve on every chart. Debiting \(|B_i\cap D|\) and taking the positive part gives a coarse lower bound. Saturation in the report counts occupied bank/cells having zero reserve. The weighted variant divides the total number of actual post-head losses by post-head stock. Both denominators are recorded. The internal head/tail split uses \(y=\lfloor\sqrt[3]{F-a_{\min}}\rfloor\) for the bank experiment only. Every subsequent proper owner through the physical square bound is processed. [Factors and charts](gold22.py) · [Stock, distinct losses and chiral void coefficients](stock22.py)

On any common input of size \(T\), with clear marginal counts \(l,u\), joint strikes \(c\), and joint clears \(w\), the six-cardinality OMC record is \((T,l,u,l-w,c,w)\) and \(w=l+u-T+c\). Applying this identity successively to the preceding stage's joint clears gives the Band-2 ledger. For \(B=10^{18}\), the integer sums of \(\lfloor2B/p\rfloor\) and \(\lceil2B/p\rceil\) enclose the stage mass \(B\lambda_j\). Greedy stages are clipped at the midpoint square horizon and end at the full source bound. Entrance and exit rows are added separately. On lower-prime rows the chiral void polynomial has degrees zero and one since there is at most one first owner on the upper arm. Each sign's constant coefficient counts its winners. The fine-species transfer tensors retain lower, old upper, new upper and both signs, with species 15 marking an absent arm of a boundary transfer. [Square-cutoff stage producer](gold22.cpp)

The native sub-half condition is \(4a>F\) with \(2a\le F\). For the requested model comparison write \(K=\lfloor\sqrt M\rfloor\). The physical stock numerator counts lower primes whose upper arm has no proper owner through \(K\). The denominator counts upper products with proper LPF above \(K\) whose reflected lower address clears proper sources through 29. All lower addresses here exceed 29. The upper products consist of squares and distinct semiprimes on these supports. A zero denominator leaves the ratio undefined. The continuum comparator is \(C_2/[\eta_0(3\log(3/2)-1)]\), where \(\eta_0=6885/32768\) for \(W_{10}=29\#\). Its derivation integrates over the sub-half and uses full-period wheel cancellation. It does not give an identity on a selected physical product or a short donor clip. [Model calculation](../Codex_GapPlacement_Batch21/shield21.py)

### T1 — source-only cofactor and chiral mass floors

For even positive \(S\) the open square shell contains \(2S\) integers, of which \(S\) are odd. Its range on the odd arm is \(S^2+1,S^2+3,\ldots,S^2+2S-1\). The complete proper-source cutoff is \(S\). Put \(z=\lfloor\sqrt S\rfloor\). For a source offer \(n=pu\), a necessary condition for first ownership is that \(u\) has no prime divisor \(v<p\). The depth-\(K\) predictor checks this for \(v\le K\) with \(K=2z,4z\). The following rearrangement computes precisely its signed debit. On head-clear input, each row with first factor at most \(K\) contributes exactly one accepted offer, its own first factor. Every offer on a \(K\)-clear row is accepted by that partial test. Hence the pre-clipping score is \(T_K-Q_K\), where \(T_K\) counts \(K\)-clear rows and \(Q_K\) counts distinct proper source offers on those rows. The complete test accepts exactly the first owner. This argument explains how to accumulate the two screens from one product traversal. On \(K\)-clear rows at the tested scales, four distinct factors greater than \(2z\) cannot fit in the physical shell. [Tiled producer](legendre22.cpp)

For each chiral lane and actual chart cell inside \([a,b]\) the reciprocal-square mass is at least \(T_K/b^2-Q_K/a^2\). Multiplication by \(a^2\), followed by the positive part and the ceiling, converts this into a count floor. Since \(0\le T_K(1-a^2/b^2)<2A^2/S^2<1\) for these chart widths, that integer is exactly \(\max(0,T_K-Q_K)\). Add the floors over disjoint cells and signs. Internal worker seams occur at a common chart boundary, so they never improve the floor by silently subdividing an interior cell. The JSON also supplies conservative absolute mass enclosures using each worker segment's edge weights and the already certified counts, on a scale of \(10^{76}\). [Accounting and complete shell receipts](legendre22.py)

### T2 — consecutive-scale secants

With \(p\) conductor phases and phase vector \(x\), let \(s=\sum x_i\), \(V=p\sum x_i^2-s^2\), and let \(L\) be composite losses at the origin. Then a positive phase-floor surplus is equivalent to \(s>pL\) and \((s-pL)^2>(p-1)V\). For increasing populations and positive variances the secant is nonpositive exactly when \(V_2N_1^2\ge V_1N_2^2\). The physical update is \(x_2=x_1-x_{\rm left}-x_{\rm owner}+x_{\rm right}\). Evaluating \(V/N^2\) after each change in that order attributes its increments, including the cross terms. Each character pair comes from a single conductor on the two endpoints. The lower and upper chiral lanes exchange at distance two. [Derivation, slit boundaries and phase receipts](t2_notes.md)

### T3-A — collars and scalar order

For the normalized geometry of the one-sided Mellin collar, the signed pole is exactly \([P(2\sigma)-P(2)]/[(1-\sigma)P(2)]\). The remaining signed terms are a filtered positive Tonelli tower and an ordinary tower with multiplier \(-P(2\sigma)/P(2)\). For PrimeEX take \(P(s)=1/\zeta(s)\) in this notation. The pole and full collar are saved independently. Integer endpoint rectangles establish the chosen physical tests. A change of sign in \(4F_k-F_{k+2}\) identifies an operator-order boundary under the scalar criterion. Interval integration, a tail estimate, and directed floors at physical histogram edges are needed in the collar pass. [Full derivation and error budgets](t3a_notes.md)

### T3-B — signed Weil pencils

For each signed form \(W\) and positive denominator \(B\), certify the lower interval endpoint by an integer lower-pivot certificate for \(W-lB\) and the upper endpoint by a Rayleigh quotient. Choosing \(B=G\) gives Gram whitening. Using a diagonal-normalized inverse-Sobolev form \(D\) changes the denominator. A joint invertible change of coordinates on both forms preserves the quotient. For fixed support \(H\) and step \(w=\log H/(M+2)\), the native Gram's smallest eigenvalue is of order \(w^5\). The tested inverse-Sobolev metric has bounded condition number but diagonal scale of order \(w\). If \(W\succeq cI\) and \(D\preceq d I\) with \(c,d>0\), then \(W\succeq(c/d)D\). This last certificate resolves the sign for the refined Hann, \(\chi_{-4}\) pencil. [Derivation and conditioning hypotheses](t3b_notes.md)

## Tier B — scope

The factorial experiments have explicit clips, shifts, apertures and bank definitions. Each physical reserve certifies pairs for that input. A uniform placement margin would require an argument for every target on the intended carrier. For Legendre the full enumeration proves positivity on each named shell. Extending the count floor to every shell requires a uniform bound on its clipped cofactor offers. The twin portfolios certify particular physical phases under the stated cuts. The conductor packets and spectral enclosures concern the tested arithmetic operators, conductors and dimensions. Passage to RH-GUARD-30 requires its independent coercivity, support and remainder hypotheses. No Lean proof was added in this batch.

## Tier C — finite observations

The [report](REPORT_Codex_GapPlacement_Batch22.md) gives the observed bounds, failing certificates, corrected rounding and replay details. The [summary CSV](batch22_summary.csv) exposes exact numerators, denominators and scales. The [audit](batch22_audit.json) identifies their source bytes.
