# Newton's Shadow Clock v3 — prospective worst-case Coset and gap capacity

J1 research continuation, 2026-11-23. Read-only source review; no Lean changes, no added axioms, no unconditional survival claim. Source baseline: `5UP_Newtons_Shadow_Clock_v2/REPORT_Newtons_Shadow_Clock_v2.md`, `shadow_clock_v2.py`, and J1 Theory Tracker A.1, A.3–A.10. Preserve the original operational MUR and six-cardinality ledger; this experiment bounds its witness projection, rather than recomputing every species field.

## 1. Carrier and domain

Identical v2 fixed recycled carrier: H=N!, D=(N-1)!, B=odd primes in [D+1,(H+2)/2]. Targets E=H+2,H+4,...,H+D. Every reflected address E-a is odd, >=3 and <H. Group targets by residue modulo h, with h=210 or 2310 in these tests. A branch E_t=E0+ht, 0<=t<L, has last target E1. The incorporated odd-prime prefix divides h and is past every square-onset guard on the entire bank. Remove those shadows to obtain fixed residual F. Let Q=floor(sqrt(H-1)); exact first-owner populations on [3,H) partition composite addresses. All raw and exact first-owner capacities are different objects.

## 2. Coset transport cap (proved as a finite-set identity/inequality)

For each external prime p<=Q, the exact composite owner population is V_p={pm:m>=p, LPF(m)>=p}. This is not a raw strike mask. The cofactor information is obtainable inside the known earlier alphabet, since m<= (H-1)/p < H/2 for p>=3. The finite script builds that lower-half LPF table; it never builds the upper prime raster during certificate construction. A production implementation can use the existing J1 cofactor generator instead.

For a possible target residue u modulo p, let t_u be the least nonnegative solution of E0+h*t=u mod p. Here p does not divide h and t_u exists. Discard phases t_u>=L; otherwise t_last=t_u+p*floor((L-1-t_u)/p). For each disjoint lower spatial tile [l,r), each lower residue v modulo h, form X={a in F intersect [l,r): a mod p=u, a mod h=v, a<=E_(t_last)-p^2}. This guard overapproximates every occurrence of this phase, by monotonicity. Independently form Y={pm: E0-(r-1)<=pm<=E1-l, m>=p, LPF(m)>=p, pm mod h=(E0-v) mod h}. Every actual owner hit in X injects into Y via b=E_t-a. Hence its capacity is at most min(|X|,|Y|). Sum over spatial tiles and v, THEN maximize over u (common owner clock); this yields K_p. A minimum over multiple tile partitions is valid. Sum K_p over disjoint remaining owners, obtaining W(E_t)>=|F|-sum K_p for every t. Retaining v-resolved caps also gives sum_v max(0,|F_v|-sum_p K_(p,v)); the scalar and cellwise bounds can be maximized. The latter showed no useful additional certification in the current sample.

The certificate is computed using branch endpoints, at most p phases per owner, cofactor envelopes, and lower histograms, not a total shadow or prime-pair count per target. Earlier v2 synchronized forest bounds still provide a separate, often stronger certificate. Do not subtract raw-strike collision credits from exact disjoint owner capacities a second time. A valid combination is to partition owner channels into disjoint groups and cap each group by the minimum of its disjoint owner sum and a sound raw-union capacity, e.g. a forest bound for that group.

## 3. Gap-separation cap

If distinct lower hits a_i,a_j have common owner p at E, retain E-a_i=pm_i and E-a_j=pm_j, so a_j-a_i=p(m_i-m_j). More generally positive pair separations of a matched lower subset equal those of the reflected upper subset. For finite X,Y define D_X(d) as the number of increasing pairs with difference d>0. If k sources match under a single reflection, binom(k,2)<=J=sum_d min(D_X(d),D_Y(d)). Therefore k<=(1+isqrt(1+8J))//2. Take the minimum with the previous cell count. The integer bound includes k=0,1; empty cells are handled separately. Because both populations in a cell lie on fixed residues modulo p*h, distances may be divided by p*h without changing their pair multiplicities. The finite script skips cells larger than the chosen gap limit, preserving the original bound on skipped cells. No claim of polynomial-time universal cap on the full infinite grid. This cap uses all pair separations, i.e. contiguous sums of consecutive ordered gap steps, not just the adjacent gaps or their average. Burau may operate on a signed gap vector, but this bound requires physical separations, not merely the invariance of a signed total.

## 4. Finite results and verification

| N | h | branches | lags | worst raw independent | worst Coset | positive Coset | actual minimum W |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 210 | 105 | 2520 | -24 | 50 | 105 | 182 |
| 9 | 210 | 105 | 20160 | -733 | -293 | 10 | 1218 |
| 9 selected children | 2310 | 66 | 1152 | -74 | 671 | 66 | 1245 |
| 10 selected roots | 210 | 6 | 10368 | -13937 | -13239 | 0 | 9174 |

At 9!, select the six lowest Coset root margins: residues 92,2,82,136,88,194. The 66 nonempty children partition those 1152 targets. No assertion is made that all other 9! children pass. At 10! use v2's six root phases 2,32,54,92,146,206. Only one spatial tile at 10!, one and four at other scales. V2's synchronized forest bound is stronger at these longer branches; retain it. The cellwise reserve was nonnegative but did not add any certificates beyond the scalar bound. Negative scalar margins do not indicate Goldbach counterexamples.

Gap cap test, on the six selected 9! roots, gap-limit=80, one/four tiles:

| phase | before | after |
|---:|---:|---:|
| 2 | -286 | -196 |
| 82 | -276 | -177 |
| 88 | -275 | -185 |
| 92 | -293 | -191 |
| 136 | -276 | -170 |
| 194 | -275 | -182 |

All reported branch bounds were compared to exact minimum W in an independent upper-raster audit (only after construction). 288 branch records, including overlapping refinements and gap reruns, each passed the bound audit. The 33048 distinct tested target values in the 8!,9!,selected 10! runs coincide with the earlier v2 range. Prospective-only 8!/9! rerun after removing even the target array and using integer-only tile boundaries/count accumulation matched all 210 root records, excluding the intentionally omitted actual_min field. `results`, `selected_9factorial_children`, `selected_9factorial_gap`, and `selected_10factorial_roots` retain audited output. `prospective_recheck` retains separate prospective output. This is bounded finite validation, not Lean certification. Approximate observed run times: 14.4 s audited 8!/9!; 5.1 s selected children; 3.3 s gap test; 6.7 s selected 10! roots; 11.8 s prospective recheck. Not hardware benchmarks.

## 5. Structural limitation and next producer

For any fixed finite lower bank B, fixed even stride h and target phase E0 mod h, choose distinct external primes p_a not dividing h, one per a. CRT solves E=E0 mod h and E=a mod p_a simultaneously. Taking sufficiently large E in the resulting progression ensures E-a>=p_a^2 for every a. Every member of the fixed bank is then blocked. This demonstrates why no statement based only on isolated periodic owner clocks or complete-orbit conservation can assert survival of a fixed finite bank indefinitely. It is NOT a counterexample to J1's clipped growing bank, since the constructed E need not belong to its permitted reset interval. The growing carrier and common-lag clip are essential.

New candidate for tighter combined capacity: cross-owner gap compatibility. For two distinct owners p,q, count oriented cross-population differences pm-qn. If both own disjoint blocked source subsets of sizes k_p,k_q at a common lag, all k_p*k_q cross-pairs have matching lower-source differences. With physical clips and residue classes fixed, k_p*k_q is at most the sum of minima of the corresponding cross-difference multiplicities and the bank's oriented difference multiplicities. Together with k_p<=K_p and within-owner binomial constraints this gives a joint feasible occupancy system. Its worst-case objective is max sum_p k_p, not the independent sum of maxima. The inequality follows by injection of ordered pairs; its strength and scalable computation have NOT been tested in this version. A full-capacity void requires sum_p k_p=|F|; exclusion of that integer feasible case would supply a J1 certificate. Preserve the synchronized forest as a separate bound and avoid importing the quarantined older ES_Zeros module wholesale.

Legendre analogue: replace the lower-prime bank by a clipped square-shell carrier and the reflected cofactor population by direct owner positions; retain quadratic shell-origin phase -S^2 mod p^e. For cube-root-screened shell, late guarded raw sets are disjoint (three remaining roots counted with multiplicity would exceed the shell ceiling, and for pq with p<q only p satisfies p^2<=pq). Square/self-prime guards remain necessary. This gives a possible shared capacity producer but no new Legendre positivity proof.

Unresolved: prove a uniform positive margin for every permitted symbolic J1 branch (or a disjoint refinement cover with positive margins for every leaf) without assuming prime-pair survival. A finite exact refinement to individual targets is not a closure argument. No monotonic improvement across the factorial ladder is claimed.

## Reproduction

Python 3 + NumPy; bounded finite research implementation, integer arrays, use N=8..10. Upper audit optional.

    python worst_case.py --factorials 8 9 --strides 210 --tiles 1 4 --audit --out results
    python worst_case.py --factorials 9 --strides 2310 --phases 92 2 82 136 88 194 --tiles 1 4 --audit --out selected_9factorial_children
    python worst_case.py --factorials 9 --strides 210 --phases 92 2 82 136 88 194 --tiles 1 4 --gap-limit 80 --audit --out selected_9factorial_gap
    python worst_case.py --factorials 10 --strides 210 --phases 2 32 54 92 146 206 --tiles 1 --audit --out selected_10factorial_roots
    python worst_case.py --factorials 8 9 --strides 210 --tiles 1 4 --out prospective_recheck

The default excludes upper audit. Source uses a lower-half LPF table as an independent arithmetic prototype, not the compiled Lean PA pulse generator. No code or files on Drive were changed.
