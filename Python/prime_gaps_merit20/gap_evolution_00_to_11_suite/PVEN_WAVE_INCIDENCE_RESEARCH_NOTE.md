# First-incidence wave bracket — Pven refinement (v2)

## Status and scope

Research continuation of Script 13 and the ExactFlicker v3.18 source baseline. The objects are aligned physical waves, not ordinary exact-gap first occurrences. All stated inequalities below have elementary proofs; the numerical certificates are finite exact evaluations. No new Lean module was compiled, no current kernel or Drive files were modified, and no sharp all-scale growth law for first incidence is claimed. The bounds do not establish an upper bound on all future next-prime gaps.

Notation: `A >= 2`, `0 <= delta < A`, `j >= 1`; `I_j=[jA+delta,(j+1)A+delta)` and `J(A,delta)=min{j:I_j has no prime}`. For the Pven partition use waves above 2. If A=2 and delta=0 the first frame contains the prime 2; this exception must not be discarded in a prime-count identity. Ignoring 2 in a lower-bound necessary condition remains safe.

## T01 — ordered Pven transport

For odd prime q let `V_q(I)={x in I: x odd, q<x, LPF(x)=q}`. Restriction of `disjointOwnedCompositePven` to a physical odd carrier is pairwise disjoint, and the union equals the odd composites. Each fiber is in bijection with the ordered q-rough cofactor set

`Z_q(I)={z odd: z>=q, no prime < q divides z, qz in I}`.

Hence for a frame above 2, `|P intersect I| + sum_q |Z_q(I)| = |I intersect odd|`. At a fixed B, all owners obey q²<=B. If B<q³, each q-rough z is prime, possibly q itself (SQ-A); otherwise preserve its complete cofactor domain. Do not confuse Pven ownership with exact species, raw divisibility, or exponent parity.

## T02 — phase-cap lower theorem

For A even let H=A/2 and let U be the set of offsets a in [0,A) with delta+a coprime to A. All frames have the same |U|=phi(A), including an arbitrary phase shift. If I_j is dead, every member of U has an external owner q not dividing A. For such q the owner's phase is `j = -(delta+a) A^(-1) mod q`; actual LPF ownership implies the square onset and q-rough cofactor guard.

Put `C_q=max_r |{a in U: a=r mod q}|`. This is bounded by ceil(H/q). Let Q* be the least prime cutoff at which `sum_{q<=Q*, q not dividing A} C_q >= |U|`. Then every dead wave has upper endpoint B=(j+1)A+delta-1 >= Q*², so

`J(A,delta) >= max(1, ceil((Q*²+1-delta)/A)-1)`.

This is a symbolic capacity lower bound; it is not a fitted law. Odd A requires two j-parity classes; use the minimum lower guarantee across both classes. For a stronger certificate in a band, clip all q-rough cofactors by physical endpoints and retain the offset and q-phase. The projected groups can contain members from different frames, so their cardinalities are upper bounds only. A failed strict inequality is inconclusive.

## T03 — short-cell Pven packing

For q>=ceil(A/2), two distinct odd multiples of q differ by at least 2q>=A. Thus each owner occurs at most once in a frame. If q1<q2 are two such LPF owners, their odd cofactors satisfy z2<z1: otherwise q2 z2 - q1 z1 >=2 z1>=2q1>=A, contradicting the frame width. Consequently z2+2<=z1.

For any band and remaining offset mask R, let M(R) be the maximum bipartite matching cardinality of feasible (owner,offset) edges, and L(R) be the longest strictly decreasing cofactor chain over increasing owners. Both are upper bounds on actual simultaneous tail coverage. Their minimum is a valid tail cap; neither relaxation proves coverage. Combine a finite family of projected early-owner phase unions S with residual small-owner caps c_q and the tail cap:

`C = max_S [ |S| + min(|U\\S|, sum_{q unselected small} c_q(U\\S) + min(M(U\\S), L(U\\S))) ]`.

If C<|U| in each applicable parity class, every frame in that band has a prime. Script 15 implements these upper relaxations using a dynamically produced source bank, cofactor-domain enumeration and exact integer set masks. It retains source identities and does not explicitly call a destination-primality oracle. It is not a zero-enumeration computational complexity result. Depth and phase-state cutoffs remove correlations only by replacing them with upper capacities, never by dropping a source. Script 17 covers disjoint prefix bands; minimum band width four, zero singleton certificates.

## T04 — actual mean gap versus block density

For even width A=2H, let a block have K complete aligned waves above 2, S=HK odd physical slots and P primes. The disjoint owner identity is `P=S-sum_q |V_q(block)|`. Define the block mean spacing proxy `hbar=S/P` if P>0 (P=0 means all K dead). Then

`hbar>H iff P<K iff sum_q |V_q(block)|>(H-1)K`.

At least K-P frames are dead; one must occur at or before j0+P. For odd A use S/K instead of H (or a block containing both parity classes equally). This is a reciprocal density, not automatically the arithmetic mean of observed consecutive gaps.

For an actual list of consecutive odd primes p0,...,p_m, m>=1, put y_i=(p_i-1)/2, b=floor(delta/2). For even A the odd carrier of a frame is [jH+b,(j+1)H+b). The number of full frames in the open span between y0 and y_m is

`K_inside=max(0, floor((y_m-b)/H)-ceil((y0+1-b)/H))`,

with j>=1 clipping if necessary. If K_inside>=m (and these frames are in the allowed domain), at least one is empty because there are only m-1 interior primes. For every phase, assuming the full span is in the j>=1 domain, the sufficient phase-independent criterion is `y_m-y0 >= (m+1)H`, equivalently actual mean `hbar_actual >= H*(1+1/m)`. Mere strict inequality hbar_actual>H does not always suffice for a short sample: primes 53,59 have parity gap 3>2 for A=4, but [52,56) and [56,60) both contain a prime. Keep the boundary guard.

## T05 — collision credit, exact and bounded

Let k_j be the prime count in frame j, D the number of dead frames. Then exactly

`D = K-P + sum_j max(k_j-1,0)`.

A forest of prime-pair edges entirely within individual frames has edge count C no larger than the surplus term. In particular, fixed adjacent odd-slot edges form a forest. Hence `D >= K-P+C`; if P-C<K, a dead frame occurs by j0+P-C. This permits a certificate before the ordinary density threshold. Pair credit is not arbitrary pair cardinality: triangles/cycles must be excluded or corrected, and cross-frame pairs must be excluded. For a wheel W, head-only pair eligibility on complete periods is the existing `K_W({0,2})` overlap product. Subtract seam and external-owner debits or compute their exact marked union before promoting eligibility to prime-pair credit.

Script 16 counts exact finite first-owner union and adjacent pair credit. Its pair census traverses the finite odd mask, not an enumeration-free bound. For selected crossing intervals it independently verifies P by the quotient-only recursion `Phi(x,k)=Phi(x,k-1)-Phi(floor(x/q_k),k-1)` with `Phi(x,0)=x`. With complete square-horizon bank, interval rough count plus prime-self births is exactly P on intervals above 2. The finite dyadic search uses a stated 8,000,000 physical ceiling; non-crossings are not universal obstructions.

## T06 — uniform symbolic mean upper (no PNT assumption)

Choose a squarefree head W containing 2 such that `A*phi(W)<W`. Let D be the product of primes dividing both W and A, K=W/D, and L=AK. Then L is a common period. Choose the smallest allowed j0 with j0 A+delta greater than every head prime (and above 2). On K complete waves, total prime supply is bounded by `Pcap=(AK/W)*phi(W)<K`, because all primes in the block avoid every head source. Therefore `J(A,delta)<=j0+Pcap`. This is an exact symbolic mean-spacing upper bound valid at arbitrary scale. For odd A the common-period block has even K and balanced parity.

Existence of an explicit W: take all primes <=Y, Y=2^(2A). The reciprocal Euler product over this finite bank includes every reciprocal 1/n for 1<=n<=Y, so W/phi(W)>=H_Y>=1+A>A by dyadic grouping. This establishes the sufficient density threshold without a logarithmic approximation or a fixed input prime table. The resulting bound is intentionally coarse and can be much larger than constructive bounds. We do not materialize this enormous W in the finite experiment.

## T07 — independent constructive phase-replay upper

Take any base frame j_b>=1. Assign to each odd base address x=j_b A+delta+a one prime divisor q (including q=x for prime births). Let T be the product of distinct assigned q not dividing A, doubled when A is odd so parity remains unchanged. Every replay j=j_b+kT has the same raw source divisibilities. Choose positive k large enough that each replay address is >=q². All odd positions are then proper composite, while even positions are >2. Thus `J(A,delta)<=j_b+T*max(1,ceil((j_req-j_b)/T))`, where `j_req=max(j_b+1, max_a ceil((q²-delta-a)/A))`. This is a witness-producing upper, not the mean threshold and not necessarily sharp. Base labels are explicitly queried, not hidden. A finite test of eight predetermined base frames gives alternative upper bounds recorded in Script 15.

## T08 — nested coset scaling

If A=Gamma W and delta=cW+e (0<=e<W), a dead macro frame requires all Gamma consecutive subframes with indices Gamma j+c,...,Gamma j+c+Gamma-1 at phase e to be dead. Thus any lower bound L(W,e) gives

`J(A,delta)>=max(1,ceil((L(W,e)-c)/Gamma))`.

The earlier v1 exact finite first incidences can be used as L, but that is a propagated finite certificate, not a new analytic growth theorem. A stronger future target is a first aligned run of Gamma dead subwaves with phase-conserved Pven owner tuples rather than independent subwave bounds.

## Finite results (all indices j; phase explicit)

| A | delta | Earlier direct lower | Pven single-band lower | Pven non-singleton prefix lower | Combined lower including prior nested finite certificates | Prior exact J |
|---:|---:|---:|---:|---:|---:|---:|
| 30 | 0 | 28 | 28 | 32 | 32 | 360 |
| 30 | 15 | 12 | 20 | 20 | 20 | not measured here |
| 60 | 0 | 22 | 22 | 40 | 180 | 2242 |
| 120 | 0 | 29 | 29 | 132 | 1121 | 13016 |
| 210 | 0 | 35 | 35 | 140 | 140 | not measured here |
| 420 | 0 | — | 54 | 320 | 321 | not measured here |

The strict lower certificates and independent prefix reference passed for every case. The new bounds are conservative. In the width-12 dyadic band j=8192..16383, prime supply P=8265 and K=8192, so simple mean spacing does not force a dead frame; 456 intra-frame adjacent prime pairs give occupied upper 7809, dead floor 383 and first-dead upper 16001. The first simple mean crossing (j0=16384, K=16384, P=15631) gave upper 32015. For widths 30,60,120 the tested mean and collision thresholds did not cross within the finite 8M search; use T06 or T07 for a mathematical upper, not a fictional finite crossing. Prior exact first J is much earlier than these mean-derived bounds; the mean threshold is deliberately a different receiver.

## Transfer to next-prime-gap bounds

If all j in a contiguous aligned prefix are live, no consecutive prime gap wholly inside its covered physical range can have g>=2A, since such a gap contains a full aligned frame. For odd endpoints g even, g<=2A-2, or h<=A-1 in parity units. Smaller gaps can also be excluded using their exact aligned phase. This is a prefix result, not a universal gap bound beyond the certified horizon.

## Source and claim ledger

- `ExactSpecies/PvenDefinitions.lean`: `disjointOwnedCompositePven`, `disjointOwnedCompositePven_partition`, `ownedPurePkSlice`, retrieved in this conversation (Drive ID 1P8MwJuGyt9Lik-98vWza-XB7-ng25ayy).
- `LimitsAndBounds/PrimeGaps/MaxNextPrimeGapInjectivity.lean`: `rough_odd_composite_lpf_injOn_short_cell`, `rough_cell_antitone_cofactor_spacing_and_upper_floor` (Drive ID 1m3kn_HNS3m_fVl3RkcntMrepeCaHf5lr).
- `WavePrefixCausalConesAndNestedSubwaves.lean`: `card_offsetObstructed_eq_min`, `nested_subwave_dead_equivalence` (Drive ID 1UzbrFxMdl7AbZzO_Qt1Mf6-6MKJEnw1n).
- `FAPAPrimorialContinuationAndValuationBridge.lean` (#166, v3.18 companion snapshot): `pvenPowWaveSet`, `pvenExactShell`, `card_pvenPowWaveSet_of_le`, `pvenWaveSet_shifted_properFlicker` (note its Icc convention differs from this lab's Ico convention; transport explicitly).
- `MaxNextPrimeGap.lean`: `post_cube_root_omega_ge_three_empty`, `cube_root_cofactor_automatic_primality`.
- Prior v1 receipt, Script 14 and new Scripts 15–17: finite experiments; not Lean proof receipts. Theorem groups T01–T08 are proposed mathematical bridges, not claims of newly compiled declarations.

## Next target

Replace the relaxed tail matching/antitone minima by a coupled, phase-conserved owner-cofactor chain capacity using common-frame CRT cells, and derive uniform symbolic bounds on that capacity. Keep row-local clipping and exact Pven ownership. The first-incidence regression in Script 12 remains a separate empirical comparison, never a premise in these lower or upper proofs.
