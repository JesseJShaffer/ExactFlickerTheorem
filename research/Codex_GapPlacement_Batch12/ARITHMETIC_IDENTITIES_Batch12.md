# Batch 12 arithmetic identities and G2.46 handoff

## All admissible parameters

### 1. First-kill caps from guarded block occupancy

Let \(R\) be an ordered head of size \(m>0\) with integer index sentinels \(-1,m\). In a contiguous head block \(I\), suppose a finite collection of guarded divisor rays has union size at most \(U(I)\). If \(|I|>U(I)\), at least one head slot of \(I\) survives those rays. The raw sum of ray counts is an upper bound on the union. Grouping a subcollection into its exact union and summing the remaining ray counts gives another upper bound. A guarded clock on the physical lattice \(x=x_0+dj\) has congruence \(x\equiv r\bmod p\) and lower endpoint \(x\ge p^2\). Period counts and the head intersection use those clipped endpoints, including equality at square onset.

Choose disjoint certified blocks \(I_i=[l_i,h_i)\) in increasing order. Any selected survivor in each block gives an anchored comparison list. Its maximum gap is at most
\[
D=\max\!\left(h_1,\ \max_{i<j,\ j=i+1}(h_j-1-l_i),\ m-l_{\rm last}\right).
\]
For an empty set of certified blocks use \(D=m+1\). Adding more survivors can only subdivide gaps, so this is a deterministic max-gap upper bound for the complete survivor chart. A first deletion at any intermediate time of a band merges gaps \(u,v\). The merged span \(u+v\) is at most the possible largest gap at the end of the band, since later deletions merge gaps. The first-kill increment is
\[
2uv\le2\lfloor D/2\rfloor\lceil D/2\rceil .
\]
An event on a previously dead slot adds zero. For a band with \(K_j\) bounding its first-kill count, the sum of costs is at most \(\sum_j K_j\,2\lfloor D_j/2\rfloor\lceil D_j/2\rceil\). The strict inequality against \(m(m+1)\) gives survival. Each \(K_j\) can use the smaller of head size and raw ray count. A smaller bound obtained by minimizing across valid dyadic partitions is also valid. The two-arm version assigns a head slot one union death even when it receives first hits on both arms. LPF and GPF each partition individual physical arm hits and raw multiplicities remain additive counts. [G2.44 per-kill and survival receivers](../../Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean)

### 2. Grouped-veto admission and disjoint CRT credit

Let \(C\) be a finite clipped progression or union of progression classes. For veto sets \(V_t\subseteq C\), fix a block of source labels \(B\), and put \(G=C\setminus\bigcup_{t\in B}V_t\). The exact identity for admitted slots is \(C\setminus\bigcup_tV_t=G\setminus\bigcup_{t\notin B}(V_t\cap G)\). The union bound gives
\[
L_B=\max\left(0,\ |G|-\sum_{t\notin B}|V_t\cap G|\right)\le\left|C\setminus\bigcup_tV_t\right|.
\]
Moving a veto into \(B\) leaves the signed difference the same or raises it. Indeed the reduction in \(|G|\) equals its former separate debit, and every remaining intersection becomes smaller. The increase is exactly the sum of the removed remaining-veto intersections before truncation.

A twin product ray combines \(x\equiv0\bmod p\) and \(x\equiv-2\bmod q\) on \(x\equiv5\bmod6\), together with both square-onset guards. In any compatible single CRT class \(r\bmod M\), the count on \([l,h]\) equals \(\lfloor(h-r)/M\rfloor-\lfloor(l-1-r)/M\rfloor\). An incompatible residue tuple gives an empty class. Enumerating the intersection by its two guarded rays yields the same candidate coordinates as this formula. A candidate with several contributing pairs can use its unique least selected conductor on each arm. The resulting pair classes are disjoint before the head veto, so their \(L_B\) values add. In a head partition \(R=\bigsqcup R_i\), two loss sets \(T^-,T^+\) also give
\[
J_{\rm both}\ge\sum_i\max(0,|T^-\cap R_i|+|T^+\cap R_i|-|R_i|).
\]
The larger of two independently valid lower bounds is valid, even when the underlying credits overlap. The pure witness count is \(|R|-|T^-|-|T^+|+J_{\rm both}\). On a physical paired carrier its OMC tuple is \((n,p_l,p_u,p_l-W,n-p_l-p_u+W,W)\), with chirality \(\sum_{a:\,{\rm PA}(a)\land{\rm PA}(E-a)}\chi_4(a)\) on the lower address. The twin application uses \(a+2\) in place of the reflection.

For an outer prime owner \(r\) write \(x=rk\) with \(k\ge r\), and for reflected source \(p\) require \(E-rk\equiv0\bmod p\) and \(E-rk\ge p^2\). On this clip \(r\) is the least prime factor of \(x\) exactly when no prime \(t<r\) divides \(k\). Every such veto is already past its own square onset. If \(r\) is a unit modulo \(p\), the reflected congruence is \(k\equiv Er^{-1}\bmod p\). At \(r=p\) the congruence has either every residue or none according to \(E\bmod p\). The finite MUR-style scan separates resonant owners and follows the nonresonant unit-lane rows. A grouped raw zero and a residual-subtraction zero are distinct mechanisms. [MUR grouped-veto definitions and fixtures](../MUR%20Coverage%20and%20Closure%20Research/MUR_Targeted_Flicker_Supplement_v5/Verification/VetoRefinementDiagnostic.md)

### 3. Quantile stratification with prime-only peeling

Let \(m_i\in\mathbb N\) be the geometric raw-pair multiplicities on a clipped odd cofactor interval. Let the prime color have size \(G\) out of \(a\) addresses. An exact peeled credit is the sum \(P_D=\sum_{i\in D}m_i\) on a chosen finite subset \(D\) of prime-colored addresses. Top \(k\) selection by multiplicity, with address order resolving ties, is one deterministic choice. Deleting \(D\) removes exactly \(|D|\) from the population and prime color, \(P_D\) from total mass, and \(\sum_{i\in D}m_i^2\) from its second moment. The composite mass and composite second moment stay fixed.

Partition the residual carrier into disjoint contiguous strata. Within a stratum write \(a,G,N,L\) for the residual population, prime-colored population, total mass and squared mass sum. Center its prime flag and its multiplicity vector. Cauchy–Schwarz gives
\[
(aP-GN)^2\le G(a-G)(aL-N^2),
\]
hence for \(a>0\) the integer prime-hit lower bound
\[
\lambda=\max\!\left(0,\left\lceil\frac{GN-\lfloor\sqrt{G(a-G)(aL-N^2)}\rfloor}{a}\right\rceil\right).
\]
An empty stratum contributes zero. Then \(P_{\rm total}\ge P_D+\sum_j\lambda_j\). Taking the maximum with the unsplit floor remains valid. On a guarded H1 shell apply that maximum independently to each disjoint band and add the terms to \(T-A-B\). A quantile cut can use the first prefix reaching \(M_{\min}\), continuing only if the tail also carries \(M_{\min}\), so every retained positive-mass stratum has that minimum whenever the total residual mass does. The terminal tail of insufficient mass joins its predecessor.

Let \(Q>0\) be the composite hit count and \(L_{C,j}\) the corresponding squared mass in stratum \(j\). For the weight \(w_j=N_j/a_j>0\) in positive-mass strata, the exact normalized composite concentration is
\[
\widetilde\kappa_C=\frac{\big(\sum_j(a_j-G_j)w_j\big)\big(\sum_j L_{C,j}/w_j\big)}{Q^2}\ge1.
\]
Zero-mass strata contribute zero in both factors. A band with \(Q=0\) has undefined normalized concentration. A single common weight cancels, giving the ordinary raw concentration. Quantile mass and the top-\(k\) credit control the total strand and leave open the distribution of the residual composite mass inside each stratum. [G2.42 centered variance receiver](../../Goldbach/Research/PairedContinuation/Batch9VarianceBurauAndFractionalSlideTransfers.lean)

### 4. Full waves, K-orial alignment and the growing-width receiver

A full wave of integer width \(W\ge2\) at index \(k\) is \([kW,(k+1)W)\). For two adjacent witnesses \(p<q\), an empty full wave strictly between the points exists exactly when
\[
\lfloor p/W\rfloor+2\le\lfloor q/W\rfloor.
\]
The first such tile starts at \(W(\lfloor p/W\rfloor+1)\). Equality at \(q=(k+1)W\) is allowed because the upper endpoint is excluded. For a bounded chart, both edge intervals use the actual chart endpoints. A strict max-gap bound smaller than \(W\), together with the appropriate bracketing, certifies the full tiles in that chart.

Reflection \(b=E-a\) maps the full tile to \([E-(k+1)W+1,E-kW+1)\). For even \(W,E\) the two endpoints can be moved down by one when retaining odd addresses, and \(E\equiv0\bmod W\) gives the same zero phase on both arms. For odd \(W\) the exact integer half-open reflected chart is zero-phase when \(E\equiv-1\bmod W\). Other phases retain the conjugate coordinate. A.7 clips apply on both physical arms before a complete tile is admitted. If \(W\mid W'\), each full \(W'\) tile partitions into full \(W\) tiles. Survival for all admitted small tiles transfers upward under compatible clipping. A K-orial \(a(a+1)\cdots(a+l-1)\) and a factorial can share a radical, which identifies their coprime residue test. Width divisibility supplies the separate partition hypothesis. Squared factorial anchors change the physical promotion scale while admissibility still uses the same tile inequality.

For each fixed \(W\), a distinct prime \(q_r>W\) at every coprime offset \(r\) supplies the congruence \(k\equiv-r W^{-1}\bmod q_r\). Adding a sufficiently large multiple of the product of these primes makes every assigned divisor proper. The non-coprime offsets already have a divisor of \(W\). Thus a fixed width admits empty tiles arbitrarily far out. With \(E=3kW\), sufficiently large such tiles embed in both phases of the repeating middle at bounded reset lag whenever \(W,E\) are even. A growing schedule \(W(X)\) with a strict max-step bound \(G(X)<W(X)\) on its bracketed chart supplies a symbolic survival transfer. Finite grid minimizers certify the exact measured carriers. [A.7 one-arm ratchet and K-orial track](../../Tracking/Goldbach_Unconditional_Theory_Tracker.md)

### 5. Worst-lag grouped vetoes and coupled capacity

Fix an upper loss bucket and a target residue modulo the base wheel. Among its base-compatible positions \(b\), the least size of a residue class \(b\bmod t\) is an unavoidable number of reflected donor divisibilities by \(t\) for any lift of the target. Subtracting one allows the prime self-header \(E-b=t\). Taking the largest of these guaranteed exclusions through a block of small moduli bounds their union from below. The finite maximum can be subtracted from the base cap for every lag in its cell.

For nonresonant losses \(h_p\) with per-owner capacities \(H_p\), use the directed upper coefficient on positive variance per unit hit and the common constraint \(\sum_p h_p\le U_{\max}\). Maximizing the resulting linear sum fills capacities in descending coefficient order. A mass exchange from a smaller coefficient to a larger one proves the bound. At cubic cutoff, the disjoint PA–PA and PA–semiprime channels give \(W+U=|F|\). All-lag bounds may use the exact sealed \(U_{\max}\) in each cell without reusing any observed per-owner loss as a capacity. [Batch 11 coupled derivation](../Codex_GapPlacement_Batch11/ARITHMETIC_IDENTITIES_Batch11.md)

## Verified finite domains

| Stage | Audited domain |
|---|---|
| T1 | 48 twin windows, eight cutoff exponents and three veto wheels. Exact observed coalescence maxima and arithmetic-only caps were compared on 16 windows. |
| T2a | 128 shells, 1,840 cofactor bands and 7,680 terminal stratifications. The independent shell sieve checked every reported hybrid lower floor. |
| T2b | 104 open square shells containing 1,066,639,948 odd addresses, with exact LPF death order and GPF reconciliation. |
| T3 | 3,210,672 complete global single-arm tiles, 54,000 single-arm promotion tiles and 716,000 bilateral tiles. The report prints the actual admissible alignments and the smallest passing schedules on these finite grids. |
| T4 | Seven physical targets, 72,478,493 guarded reflected-progression incidences, eight cubic bridge fixtures and 21,772,803 even lags in the three full-slide capacity bounds. |

## G2.46 transfer order

1. Formalize the grouped-veto monotonicity identity and the CRT first-pair partition. Reuse the existing LPF admission and OMC receivers.
2. Transfer exact prime peeling, residual mass cuts and the centered variance floor. The proof uses only finite sums, integer square roots and rational inequalities.
3. Attach the head-block occupancy and deterministic max-step cap to G2.44. The largest merged gap proof keeps its inclusive square-onset guards.
4. Transfer nested aligned widths, exact odd-width reflection and the K-orial and factorial promotion conditions. Supply the max-step or guarded survival hypothesis explicitly on a growing chart. [Finite numerical report](REPORT_Codex_GapPlacement_Batch12.md) · [Exact summary](batch12_summary.csv)

