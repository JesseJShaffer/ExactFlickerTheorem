# Newton's Shadow Clock — synchronized capacity and recursive phase refinement (J1)

Research continuation, 2026-11-23. No Lean changes or assumptions added. The finite experiment is a test of an arithmetic sufficient condition, not an unconditional Goldbach proof.

## Carrier and exact mechanism

Use the identical fixed bank from Newton's Shadow v1: H=N!, D=(N-1)!, odd primes B in [D+1,(H+2)/2], targets H+2,H+4,...,H+D. All reflected endpoints E-a are odd, at least 3 and below H. Start with h=210 and group targets by E mod h. Remove the established prefix of owners dividing h, checking the square onset is active everywhere on the branch. The residual lower-prime bank F is fixed on that branch.

For each remaining prime p<=floor(sqrt(H-1)), define the guarded raw strike set S_p(t)={a in F: p divides E_t-a and p^2<=E_t-a}. These are raw strikes, not disjoint LPF sets. Their union is exactly the composite-complement obstruction on F. W(E_t)=|F|-|union S_p(t)|. Removing incorporated owners is exact, and the six-cardinality ledger of J1 remains valid; this v2 run specifically audits the witness count, not all six cardinalities anew.

The histogram count is exact: |S_p(t)|=#{a in F:a mod p=E_t mod p, a<=E_t-p^2}. Pair intersections have the exact same formula with modulus pq and onset max(p^2,q^2). This retains the guard and avoids prime-self strikes. Along a fixed residue phase, counts and exact group unions are monotone as the guard advances. One may evaluate their maximum at the final occurrence of each joint phase. Do not apply this last-occurrence shortcut to an arbitrary forest-corrected sum: its component count need not be monotone when new vertices activate. The supplied implementation evaluates vectorized guarded histogram counts at every lag, not a symbolic non-enumerative branch bound.

## Collision credit

For any forest T on the remaining owner channels, let U(t)=sum_p |S_p(t)| and C_T(t)=sum_{(p,q) in T}|S_p(t) intersect S_q(t)|. At any address a struck by m>0 owners, the induced subgraph is a forest with c>=1 connected components and m-c edges. Therefore U-C_T is the sum of these component counts over struck addresses, so

    |union S_p(t)| <= U(t)-C_T(t).
    W(E_t) >= |F|-U(t)+C_T(t).

The exact missing credit is sum_{struck a}(c_T(a)-1). This is nonnegative; no collision is subtracted twice beyond its multiplicity. This applies to the raw strike sets only; disjoint LPF owner sets already have zero intersection. For a collection of forests take the maximum valid C_T(t) at each lag. It is permitted to choose a forest depending on t or on the arithmetic counts, without consulting upper-arm primality. v2 uses two choices, the adjacent-prime path and the star centered on the first remaining prime, not a maximal spanning-tree optimizer.

Four tested uniform lower bounds: independent (|F|-sum_p max_t |S_p|); paired (partition into adjacent pairs plus singleton, subtract exact pair collision and maximize each group separately); synchronized (|F|-max_t U); forest (|F|-max_t [U-max_T C_T]). The independent, paired and synchronized bounds are weaker than the best of these bounds; paired and synchronized are not universally ordered. No averages are used for certification.

## Next-prime child recurrence

Let q be the next unincorporated prime and q not divide h. E_t=E0+ht. If square onset q^2<=E0-max(F) holds, split t=r+qk. The child stride is hq and its fixed residual bank is F_r=F\{a in F:a mod q=E_r mod q}. Each child covers exactly its own lags. The union of nonempty children partitions the parent lags. For a full q-child split, each lower source is struck in exactly one child, hence sum_r |F_r|=(q-1)|F|. If q itself is absent from F, the E mod q=0 child retains every donor. No upper-arm PA labels are needed. When the onset is not active, one must keep the guard, split at threshold crossings, or refrain from this fixed-bank refinement. The script refrains. Positivity of a parent or of all its children certifies the original finite branch.

## Results

| H | bank | lags checked | branches at mod 210 | weakest independent | weakest paired | weakest synchronized | weakest forest | actual min |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 40320 | 1606 | 2520 | 105 | -24 | 20 | 84 | 118 | 182 |
| 362880 | 12216 | 20160 | 105 | -733 | -389 | 31 | 382 | 1218 |
| 3628800 (selected six lanes) | 105104 | 10368 | 6 | -13937 | -11687 | -8656 | -1908 | 9174 |

At H=40320, 57/105 independent branches positive; all 105 paired, synchronized and forest branches positive. H=362880: 0/105 independent and paired; 105/105 synchronized and forest. Each mod-210 branch has respectively 24 and 192 lag occurrences (not complete periods of every external prime clock).

At 10!, selected lanes 2,32,54,92,146,206; each contains 1728 lags. No root certified, so all six split at q=11. All 66 nonempty mod-2310 children certified by forest correction, none by independent, paired or uncorrected synchronized bounds. Minimum child bounds: independent -6537, paired -4470, synchronized -2021, forest +1301. No unexamined 10! lanes are claimed certified. 66 child partition/clock checks and six full orbit mass identities were asserted. Across all stages 33048 targets checked; 282 branch rows (including parents), 276 certified leaves, zero unresolved tested lags. Every reported branch maximum bound is at most actual minimum W; pointwise forest bound verified at every leaf lag. Upper-arm verification uses a separate sieve, after decisions. Full 8!/9! results were re-run and matched all 210 branch records by key; a prospective-only run without constructing upper bitmap matched all fields except intentionally omitted actual minimum. Approximate execution times: 4.15 s for 8!/9!, 31.6 s for selected 10! in this environment; not a hardware benchmark.

## Next structural objective, not a finite sweep

Develop a phase-capacity bound for the unabsorbed tail with a controlled refinement cost as N grows, preserving exact F_r and the guards. The desired producer is a finite disjoint cover of all lags of each symbolic J1 reset branch by positive certificates, with proof of termination/positive margin independent of measured prime hits. A uniform cap on max_t(U-C_T) strictly below |F| would suffice. A stronger arithmetic source could bound the missing component credit by exact cofactor/species restrictions or choose a forest using guaranteed intersections. The next-prime child law and forest credit are proved as elementary arithmetic/set identities here; neither establishes the required uniform positive margin. The tested 10! sample is a useful stress test: both synchrony and collision information matter, and an extra prime refinement becomes necessary for the particular tested bounds. Do not infer that a single next-prime refinement will always suffice.

## Reproduce

Requires Python and NumPy. From this directory:

    python shadow_clock_v2.py --factorials 8 9 --out rerun_8_9
    python shadow_clock_v2.py --factorials 8 9 --prospective-only --out prospective_8_9
    python shadow_clock_v2.py --factorials 10 --phases 2 32 54 92 146 206 --out rerun_10_selected

For all 105 lanes at 10!, omit --phases; this larger run was not performed here. Max refinement stride defaults to 30030. A nonpositive bound is explicitly unresolved, not a Goldbach counterexample. The script uses finite NumPy int64 arrays, not a Lean or arbitrary precision implementation. The mathematical identities do not depend on the sieve used for the finite lower-prime source bank, which could instead be supplied by the exact J1 generator.
