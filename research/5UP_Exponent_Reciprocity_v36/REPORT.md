# 5UP v36 — All-Exponent Reciprocity, Coupled Source Refund and Physical Cell Custody

2026-11-24. Continuation of v35 and the Continuance Research Ledger. Read-only sources: `Goldbach_Unconditional_Theory_Tracker.md`, A.3 Part 2 Operations 1–3 (lines 357–381); mounted `FactorialCosetOMCRatchet.lean.bin`, `MovingDonorWindow.lean.bin` (imports `OffsetTimingReciprocalWave` and uses `subcubic_semiprime_factorization`); v35 `REPORT.md`, `custody.py`, `coarseness.py`, and its frozen CSV receipts. The actual standalone generalized reciprocity Lean module was not available among the mounted files; the general formula below is derived from the tracker and integer factorization, not claimed compiled. Lean executable unavailable. No existing kernel or Drive file modified. No universal closure claimed.

## 1. Full 0! Flicker Wave and all-k reciprocity

For x>=0 and positive d, F(x;d)=(Q_d,r_d)=(x div d,x mod d). F(x;1)=(x,0). All positive modulus coordinates of 0 are (0,0); 0 and 1 are anchor states, not ordinary prime-exponent rows. At x=tA+r, the p^e ray is r congruent to -tA mod p^e, clipped to actual physical interval; exact-depth bit is D_e-D_(e+1). The full grid is defined, not necessarily materialized. For x<=B, integer root z_k=floor(B^(1/k)) is computed by z_k^k<=B<(z_k+1)^k. p^e|x requires p<=z_e. If p=LPF(x) and Omega(x)>=k, p^k<=x<=B. Conversely p^k is an admissible example in [2,B] when p^k<=B, not a guarantee of a hit in a prescribed clip. Thus at x<N^k all sources p>=N have depth <k, and if p is least owner then total multiplicity <k. At equality the boundary is admitted, e.g. N prime and x=N^k. Distinguish maximum depth from total multiplicity; p below a cutoff is merely eligible. Above sqrt B no proper LPF strike is possible, but GPF singleton information remains. This corrects the informal wording 'iff' in the tracker to eligibility over the entire horizon rather than existence in every clipped wave.

## 2. General reciprocal cofactor word theorem (new count construction)

Fix a complete unit-rail upper cell Bcell=[l,h] intersected with r mod 12, all x>z_k>=0, x>=2. Remove proper early owner strikes p<=z_k with p²<=x. Retain S_k. Every composite in S_k has unique nondecreasing prime-factor word p_1<=...<=p_j, all p_i>z_k, 2<=j<=k-1. Repeated primes ARE retained, so powered contributors are not lost. On unit rails p_i>=5; the same theorem on unrestricted integer cells uses all primes and the corresponding compatible residue branch. Proof: product of k factors >=(z_k+1)^k>B. For fixed prefix w=(p_1,...,p_(j-1)), write m=product w, p*=last w. A legal prefix must satisfy m*p*<=B. Every prime in w is <=sqrt B, since there is a final prime at least as large. The final GPF coordinate q satisfies

    max(p*,ceil(l/m)) <= q <= floor(h/m)
    q mod 12 = (r*m^(-1)) mod 12.

For q>p*, count q by exact smaller-grid PA prefix difference. For q=p*, count the single repeat when it satisfies the interval and residue. Count each nondecreasing word once. Group by run lengths of its prime sources; a repeated last source increments its exponent, a strict final source appends exponent 1. Summation gives c_(k,sigma) for each exponent profile sigma, and c_k=sum profiles. These count actual distinct rough composites on the COMPLETE cell, not a sparse occupied hull; on a sparse hull they are upper envelopes. K is the sum of all-ones profiles, N is the sum of profiles containing any exponent >=2. The native unit-rail source prefix grid is smaller than the high target: q<=B/max(5,z_k+1). No final upper PA bitmap is needed. No assertion that prefix-product enumeration is asymptotically cheap. Prime count P_B=|S_k|-c_k for every k; k=2 is the full proper source horizon, c_2=0. The Python high-scale runs use k=3,4,5, lower-scale controls k=2..6. Full exponent reconstruction audits all actual exponents, including powers beyond 6. Not a claim of enumerating every high-k factor-word catalogue for all horizons.

RSC local registers from exponent e: rho=[e=1], cb=[e odd and e>=3], sq=floor(e/2)-cb, ji=[sq>0], shared=ji*cb. x=RS²C³=DT², D=RC, T=SC. Sourcewise Pseudo rank K+B+2L=sum ceil(e/2); whole-square rank K+L+[B+L>0]. Factor word profile counts are coarser than physical source labels; post-decision native RSC audit preserves actual source labels and both owner maps. No replacement of the canonical 13-family classification by exponent partitions.

## 3. Monotone source refund theorem (new)

For a fixed physical cell and target E, let S be its currently clear addresses, c valid residual composite capacity (exact in these tests), T its compatible reflected exact lower PA addresses, n=|S∩T|. L=[n-c]_+. If a stronger native source/depth stage certifies X⊆S as composite, then S'=S\X, c'=c-|X| (valid also for a valid upper cap c when X consists of distinct composites in S). Write x=|X∩T| and rho=|X|. Then

    L' - L = [rho - x - [c-n]_+]_+.

Proof: n'=n-x and c'=c-rho; subtract positive parts. Off-donor refund rho-x>=0, hence monotone. New hits on the occupied donor bank cost one donor AND one debit, net zero; hits outside it release capacity. Exact prime count is invariant. For z_(k+1)<=z_k, head promotion removes the union of newly active proper rays, with overlap deduplicated, so c_k=c_(k+1)-|S_(k+1)\S_k|. The same identity applies to powered-square exclusion. This is distinct from assuming a same-source turnover implies a prime. The cubic squarefree receipt is v35's state; continue guarded late owners by selected thresholds, subtract each newly resolved address once. Do not call the residual set PA. At the full square horizon it is exact PA, not a new proof of coverage.

## 4. Joint source refund and donor growth (new)

At the SAME E and SAME cell let T_old,T_new disjoint exact legal reflected lower PA sets; u=|S∩T_old|, v=|S∩T_new|. Let X be distinct newly resolved composite addresses in S, rho=|X|, x=|X∩T_old|, y=|X∩T_new|. The combined state is S'=S\X, c'=c-rho. Exactly:

    [u+v-x-y-(c-rho)]_+ - [u-c]_+
      = [v+rho-x-y-[c-u]_+]_+.

This is v35's deficit identity with off-combined-donor refund. Both credits are nonnegative; either operation order gives the same final physical state, though intermediate credits differ. For an unresolved old cell, enough new compatible occupancy plus off-donor refund defeats its original deficit. Across disjoint cells sum the lower bounds; no double credit across overlapping cells. Same physical cell and same target are crucial: a new E requires transporting T and actual entry/exit guards separately. Burau: on complete target support with outer anchors -1,J, inserting a certified target splits a gap l+r and lowers excess X=sum d(d-1) by 2lr. No aggregate energy argument independently supplies new prime support.

## 5. Fixed-cell replay of v35 coarse failure (no scale increase)

Same six strict 12! resets, Delta=720, W=11!/4, search ceilings 10000..20000. Use the frozen 46 width-1440 mod-12 cell receipts and acquisition times. No extra receipts or spatial subdivision; at each E only cells with first_E<=E are eligible. Lower PA is generated by inherited native source grid. Producer applies source refund before checking saved exact counts; counts serve only as audit. This is a chronological REPLAY of the earlier acquisition policy, not a new fresh-acquisition online benchmark. The expanded head stages are precomputed for existing cells; no claim that deeper rays were acquired earlier in the real computation. Complete upper PA labels are not used by the producer. The prior legal upper subset eligibility test is not rerun here; current strict A.7 donor/half-carrier guards are checked, receipts may span beyond the earlier legal comparison. All results on full acquired cells, not a claim of strict prior-eligible-only replay.

At Bmax=479007360, k=3,4,5 roots 782,147,54. On the same 46 complete cells (5520 rail slots):

| k | Head-clear | Remaining composites | K | N | PA count |
|---|---:|---:|---:|---:|---:|
| 3 | 1374 | 559 | 559 | 0 | 815 |
| 4 | 1827 | 1012 | 1010 | 2 | 815 |
| 5 | 2240 | 1425 | 1420 | 5 | 815 |

At k=5, remaining profiles: 1095 (1+1), 317 (1+1+1), 8 (1+1+1+1), 4 (1+2), 1 (1+1+2). These are exponent profile counts (not 13 species names). The deeper root stage is more exact in classification but a coarser head gives weaker placement information. Do not assume all-k counts alone force pointwise arrival.

| Proper owner cutoff after square exclusion | Certified | Holes | Interleaved frame excess |
|---:|---:|---:|---:|
| 782 (v35) | 2077/2160 | 83 | 174 |
| 1564 | 2157/2160 | 3 | 6 |
| 3128 | 2160/2160 | 0 | 0 |
| 6256 | 2160/2160 | 0 | 0 |
| 12512 | 2160/2160 | 0 | 0 |

3128 is less than sqrt(B) (21886); not complete upper primality marking. Minimum certified reserve 5. Family minima E00/E02/E04/E06/E08/E10 =18/5/14/17/7/7 at cutoff 3128. All 83 former coarse certificate holes repaired; 80 at cutoff 1564 and the remaining three at 3128. This proves the coarse receipt losses were information deficits rather than physical exhaustion in this benchmark. It is not a universal cutoff ratio bound. At k5 head 54, 43/2160 targets certified; k4 380; k3 2077. After the 3128 stage all 1800 later-frame targets have an old-band-only certificate under the same acquired receipt state. At original cubic stage there were 17 mixed-only certifications across later frames; deeper refunds remove need for mixed credit on this particular sample. Receipt acquisition history still includes genuinely new-band acquisitions, so this is NOT proof that an unchanged donor bank or frozen receipt state suffices. Existing v35 mixed-credit cases on the other binding domains remain separate results.

## 6. Audits and custody

`reciprocity.py`: 298 independent rank receipts (138 high, 160 lower); 37,964 distinct (cutoff, multiplicity, prefix-word) records in main grid; 3,599,316 prefix queries including independent rechecks; 307,460 refund identities; 2160 target comparisons; 10079 full-grid rows [2,10080] native vs independent and 147036 nested depth phase transport checks across 6 anchors. `coupled.py`: 384325 combined refund/promotion identities. `native_depth_audit.py`: complete 12 physical width-1440 blocks (17280 addresses) reconstructed across 8! and 9! anchors; 5520 sampled rail addresses native vs independent full exponent support, RSC, indexed registers, pseudo ranks and chiral sign, 83124 depth transport checks. Native reconstruction is a post-decision audit, not upper PA input to producer. All assertions passed. The high target test did not recompute full all-odd-carrier OMC six tuple; the PA-conditioned lower projection and previous exact target counts are preserved as controls. No claim of full tensor materialization. Use `python reciprocity.py`, `python coupled.py`, `python native_depth_audit.py` with NumPy. Frozen v35 inputs bundled. No asymptotic or speed benchmark claimed.

## 7. Remaining proof obligation

For every unresolved legal target in the growing A.7 carrier, need a physical cell where new compatible PA occupancy plus off-donor composite refunds exceeds the remaining deficit, or another already certified arrival. The generalized exponent frontier controls every permissible rank and depth, but does not by itself lower-bound compatible PA occupancy or force enough off-donor refunds. Counting/refining to the entire square horizon can be exact computation, not universal strictness. Need scale-uniform reciprocal source/cofactor deficit bound on the actual carrier, including reset coverage beyond finite base and exact header guards; do not insert this as a hypothesis in capstone. Next mathematical priority: use the complete ordered rank-prefix tree and actual lower PA occupancy to derive a prospective bound on on-donor vs off-donor source refunds at each deficient cell (not another global density average). The factorization laws are independent of k; the experimental cutoff choices 782,1564,3128,6256,12512 and test cells are selected research controls, not universally sufficient constants.
