# 5UP — Compulsory Crossing Credit v3

## Scope and current source reconciliation
Read the refreshed ExactFlickerTheorem Drive root, current instructions, current Goldbach_Unconditional_Theory_Tracker (G2.33–G2.34), and the actual Lean sources OwnerPersistenceAndCenteredReplayCover, FactorialCosetOMCRatchet, OverlapFrontiersAndForestCapsArchiveImport, and FirstPivotMobiusEngineArchiveImport. Read the complete relevant implementation in research/Antigravity_Bitmap_Shear_Compulsory_Credit/01_compulsory_crossing_credit_probe.py. The latter includes fixed-anchor equivalence, uniform multiplicity cap pair credit 2P2/R, depth-three Bonferroni and covariance experiments. Do not present these as new. Its proposed Mertens/covariance main term is not a guaranteed lower bound on clipped prime donors. It uses a reference sieve to generate some banks; this experiment instead uses the supplied native P(n+1) wave_horizon_primes from the uploaded Bitmap Shear v2 package. Separate reference audit runs after construction. No kernel changes or new Lean compilation. Tracker-reported G2.34 builds are not independent build receipts from this session.

Use the existing A.2 all-strike / resonant merge and A.5 six-cardinality ledger. In particular, `g05_at_most_three_prime_divisors_below_abcd`, `g05_depth3_universal_and_exact`, `f0196_acyclic_forest_cap_ge_covered`, `k09_002_pascal_nested_triple_cancellation` already provide product caps, Bonferroni and forests. `external_lpf_owner_zero_persistence_small_steps`, `exact_step_conservation_and_disjoint_lpf_partition`, `centered_three_coupling_at_most_one_hit`, and `replay_stencil_hits_add_disjoint_lpf_losses` give current centered turnover and replay laws. `extremis_repeating_middle_in_surviving_overlap` and `midpoint_repeating_middle_overlap_and_growth` are clip/retention producers, not positivity. Reuse `omc_six_cardinality_conservation`, `disjoint_lpf_owner_partition`, `voidPolyConstCoeff_eq_pa_pa` and the existing ratchet gates. `r027_grouped_pivot_tail_eq_crt_ledger`, `r027_charge_hierarchy` and `r027_exact_gap_identity` should receive rather than duplicate the exact conductor accounting. Proposed results below have not been searched against every declaration in the kernel.

## 1. Exact obstruction and product-conditioned credit
Fix a finite donor bank F of actual lower primes, with reflected b=E-a in [3,B], and with an already removed frozen prime prefix. Tail Q consists of distinct active-source candidates above the prefix, extending through floor(sqrt B). Define S_p(E)={a in F:p|b, p²<=b}, m(a)=#active tail sources, U=sum |S_p|, and C=sum max(m(a)-1,0). Exact W=|F|-U+C. This is same-arm raw excess, NOT bilateral CC, and NOT the disjoint LPF-owned union. Keep the full exact species/RSC carrier and the A.5 ledger separately. No deeper pulse is independently charged as a new source.

For each p<q in Q with pq<=B let R_pq(B)=largest r>=2 for which pq times the r-2 smallest distinct members of Q\{p,q} is <=B. If a site hits p,q, then the product of all its m distinct active primes divides b<=B. Thus m<=R_pq. Hence the symmetric product-conditioned credit

  C_sym(E)=sum_{p<q} (2/R_pq) |S_p(E) intersect S_q(E)| <= C(E).

Proof at one site with m>=2: each active edge weight <=2/m, and there are choose(m,2) edges, so total <=m-1. When m<2, no edge. It dominates uniform 2P2/R because R_pq<=R (global product cap). Pairs with pq>B have zero intersection. Square guards remain max(p²,q²). The same proof works with tighter per-spatial-tile B or additional established product/activation constraints. All rational weights may be cleared by lcm(1,...,R); use integer rounding upward of final rational witness lower bound.

Ordered version: K_pq(B)=maximum number of earlier (<q) sources including p that can multiply together with q within B; computed by taking p,q and the smallest remaining earlier primes. If q is hit and k earlier sources hit, k<=K_pq for every earlier hit p, so sum_{p<q hit}1/K_pq<=1. Hence C_ord=sum_{q} sum_{p<q} |S_p∩S_q|/K_pq <= C. A per-q maximum with any valid earlier-anchor union (e.g. 11 or 13, correcting their triple) is safe because each later hit is charged at most once; call the sum C_hyb. At a physical site take max(C_sym-site,C_hyb-site), then sum, still <=C; called portfolio in CSV. This may improve a maximum of globally summed bounds. The pointwise experiment constructs guarded pair-ray arrays, not upper-prime labels; it does materialize a bounded upper-coordinate *credit* raster and evaluates lags for the synchronized comparison. It is NOT the symbolic branch producer.

## 2. Compulsory credit without joint lag evaluation: resonance blackout graph
Branch E=E0+h t, 0<=t<L; F fixed, sorted, same legal clip. All donor primes exceed every tail source in tested branches, so p|E implies S_p(E)=empty (since p cannot divide a donor). If smaller prime headers are allowed, remove or explicitly handle the singleton a=p, not this law blindly. Define X_p=[p∤E]. Retain physical address histograms, not naked CRT.

For each p, A_p=max counts of F with residue E mod p over the reachable nonzero phases, clipped at E1-p². Thus |S_p|<=A_p X_p. For each pair, L_pq=min counts of F with residue E mod pq over reachable phases that are nonzero mod both p and q, clipped at E0-max(p²,q²); zero if no such phase. Guard is monotone. Thus |S_p∩S_q|>=L_pq X_p X_q. Each phase orbit has at most min(L,m/gcd(h,m)) distinct phases, each count is a histogram of the known lower bank. The extrema involve individual conductor phase sets, not constructing the total shadow at each lag. At large conductors they can still be computationally costly and may have zero lower count.

Set edge weight w_pq=2 L_pq/R_pq>=0 and T=sum w_pq. If B_E={p:p|E}, define loss(B_E)=sum weights of edges incident to B_E (each edge once). Then C(E)>=T-loss(B_E). A resonance subset J is feasible exactly when E0+h t is a multiple of d=prod J for some t in [0,L). For the tested stride 420 all tail sources coprime to h, so t0=(-E0*h^{-1}) mod d must satisfy t0<L; this preserves actual quotient since t0 is inside the clip. In general gcd compatibility and reduced phase required. Also d<=E1 and d*gcd(E0,h)<=E1 when d coprime h. DFS selects a subset of resonant vertices, prunes infeasible conductor products and empty intersections, and counts incident-edge union exactly. It never queries the complete lag sequence. Since loss is monotone, its maximum over feasible subsets equals maximum over actual resonance sets (any feasible subset has a legal witness E, which might resonate with additional sources). Thus

   C(E) >= ceil(T - max_{J feasible} loss(J)) for every E in the branch.

This is the explicit compulsory crossing floor; the DFS computes the strongest loss correction for the selected pair floors, not the exact collision minimum itself. Complexity can grow with graph size; no universal efficiency theorem. A cheaper bound uses the product cap on number of resonant primes and sum of that many largest weighted incident degrees. Refine by conductor budget or actual clipped lag constraints as required. No primality labels from upper arm used.

## 3. Preserve debit/credit cancellation (stronger net certificate)
On the same branch,

  W(E) >= |F|-sum_p A_p X_p + sum_{p<q}w_pq X_p X_q.

Let d_p=sum_{q!=p}w_pq. Relative to the all-active expression, turning off p removes raw debit A_p and loses at most d_p credit. Therefore

  W(E) >= |F|-sum_p A_p + T - sum_p max(0,d_p-A_p).

If d_p<=A_p for all p, the all-active bound is a uniform lower bound, even if the all-active phase is not attained. Can sharpen by maximizing the actual coupled loss(B_E)-sum_{p in B_E}A_p over feasible B_E. Unlike loss alone this signed objective is not monotone; feasible subsets need not be exact resonance sets, but maximizing over them gives safe upper bound. Do not use the monotone exactness claim for the signed objective. For each pair floor retain exact clipped donor residue count. Do not infer positive crossing for every edge: resonances force zero, and sparse phase counts can also force zero. The code uses the simple degree correction (all tested degree corrections zero).

## 4. Clip and phase distinctions
Legacy comparison H=N!, Delta=H/N, fixed donor D<a<=(H+2)/2. Full-frame common old-bitmap donor clip H/2<a<=3H/4, targets H+2..3H/2, ensures 3<=E-a<H (for H divisible by4), both endpoints inside [3,H). It is an ordered fixed-donor subcarrier of the full A.9 overlapping old-bitmap domain; it is NOT a proof on the exact narrower A.7 prescribed ratchet/repeating-middle carrier or an assertion that a<=E-a always. At E=3H/2, requiring both endpoints in C(H)=[H/4,3H/4] permits only a=b=3H/4, generally composite; do not demand the literal fixed middle core alone over the entire 50% growth interval. Reset overlap and small substeps must remain distinct. For a general J1 clip [u,v], choose a fixed bank in intersection of admissible donor domains over the lag interval; handle entrants/exits explicitly, or reorient pinned upper donor as in A.7. All-partition sums are disjoint. New tests use stride 420 to lock mod12 in each branch, not 210 which toggles by6. The eight phase families mod210 2,4,10,32,54,92,146,206 give sixteen mod420 branches, covering all six E classes. Earlier six selected phases alone omitted E04/E10.

## 5. Results
The direct comparison uses same bank and full tail on each branch. New symmetric and portfolio bounds use exact rational weights. Finite synchronized minima (not a symbolic floor) over selected branches:

| clip | N | # branches | raw | fixed two-anchor | uniform 2P2/R | symmetric | portfolio | actual minimum audit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| legacy | 8 |16|84|147|178|178|180|182|
| legacy | 9 |16|31|616|891|1040|1156|1218|
| legacy |10|4|-8656|1223|3577|5939|7544|9187|
| full |8|16|43|81|97|97|97|98|
| full |9|16|-1|321|520|611|675|718|

10! tests only phases 4 and 54 mod210 (four mod420 branches, E04/E10 and E00/E06); not all six families there. In the full 9! clip minimum portfolio by E00,E02,E04,E06,E08,E10 respectively: 1399,675,693,1419,680,691. These are aggregate over permitted donor rails per target, not a requirement that each individual rail be positive. Individual rail records retained. Fixed-two-anchor column is the pure two-anchor method, not the earlier max-of-forest/anchors algorithm.

Lag-uniform bound (no joint target scan):

| clip | N | compulsory rational credit floor min..max | positive credit branches | independent raw margin min | resonance-aware net margin min | positive net branches |
|---|---:|---|---:|---:|---:|---:|
| legacy |8|0..16|15/16|-8|-1|15/16|
| legacy |9|24..128+1/6|16/16|-694|-478|0/16|
| full |8|0..2/3|2/16|-72|-72|0/16|
| full |9|1/2..20+1/2|16/16|-789|-661|0/16|

Since true C is integral, full 9! floor 1/2 guarantees at least one crossing-credit unit per lag in every tested branch. The 9! legacy 24 is a uniform floor across the selected branches. Exact DFS visits at most 80 nodes per legacy 9! branch, 107 for full 9!, not the 96 or 432 target lags respectively; number of graph search nodes is not total runtime, since conductor histograms must also be counted. Compare all 64 branch floors against independently evaluated symmetric credit minima and actual witness minima: passed. Direct audit uses 68 branch records (aggregate) and 12,864 target-lag tests counting separate clip evaluations; per-rail rows overlap their aggregate. All assertions passed. No new uniform Goldbach result. The phase-independent raw-minus-credit relaxation remains inadequate at 9!, despite all synchronized positive certificates.

## 6. Next proof producer
Reuse product-cap theorem generalized to arbitrary pinned source subset, then prove weighted pair count <= m-1 by finite sum, and ordered per-source variant via each later hit. Build branch-level `A_p` and `L_pq` using F37 and clipped prefix histograms of *native PA* donor coordinates, with integer scaling and exact guards. Build `resonance_blackout_credit_floor` by edge union on feasible conductor products and `resonance_signed_net_floor` via degree-debit inequality. These proposed names are not compiled. Keep all six cardinalities; do not use raw crossing credit as bilateral CC, do not double credit earlier-owner cancellation. Reuse actual `OwnerPersistenceAndCenteredReplayCover` to transport per-source floors at +2 and +6 with exact entrant/exit accounting. Reuse R027 grouped pivot for signed residual charges and Burau ordered gap constraints for stronger clipped donor histograms. The open task is a strictly positive uniform net floor on every legal growing frame, not a proof that some crossing occurs. The demonstrated positive compulsory credit is strictly weaker than the required margin.

## Reproduction
Python 3 and NumPy; no upper prime labels in prospective calculations. `credit.py --N 8 9 --phases 2 4 10 32 54 92 146 206 --audit --out legacy_allfamilies.csv`; add `--mode full` for full_allfamilies.csv; `credit.py --N 10 --phases 4 54 --audit --out legacy10_selected.csv`. `resonance_envelope.py --N 8 9 --out resonance_legacy_final.csv`; add `--mode full` for resonance_full_final.csv. Both import supplied native_v07_reference.py, with only wave_horizon_primes used. Run from package root. All formulas are finite exact integer/rational arithmetic; no new kernel code or Drive edits.
