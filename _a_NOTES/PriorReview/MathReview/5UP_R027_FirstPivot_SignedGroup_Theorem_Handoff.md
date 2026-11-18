# R027 — Signed first-pivot conductor groups: exact arithmetic and Lean handoff

**Project:** 5UP–MUR–Space, BC source/capacity and Exact Species continuation.  
**Date:** 2026-10-24. **Parent:** immutable R026 JSON SHA-256 `2565c6c0b1a82b4ad40552f0adc2f5e8333daf95a104108731a2c4322710af34`.

## Physical definitions and carrier invariants

For even E=2M≥6, z=⌊E^(1/3)⌋, let A be the R025 *lower prime-source population* of odd primes z<a≤M, and B be the R025 *upper rough-semiprime population* b=pq in [M,E−3] with p,q primes, z<p≤q. These are disjoint arithmetic populations, not prime-pair witnesses. Let R(E) be the odd primes r≤z such that r∤E. Endpoint complement n=E−a (source) or E−b (cofactor). Retain the exact R020C prime-self corrections s(E), u(E).

For n with active hits H(n)={r∈R(E):r|n}, let g(n)=∏H(n). Choose the least hit r(n) when H(n) is nonempty. For a threshold D≥1, define the exact signed high-conductor tail

    t_D(n) := sum_{d|g(n), d>D} μ(d).

R026's pivot involution gives the universal identity

    t_D(n) = − sum_{e|g(n)/r(n), D/r(n)<e≤D} μ(e).

The strict inequality D/r<e is essential (integer test `D//r < e <= D`). If H(n) is empty, t_D(n)=0. All squarefree divisors are proper arithmetic divisors of the **active radical**, never indiscriminate prime factors of n.

Define the exactly computed low moment

    V_D(E) := Σ_{d|W*, d≤D} μ(d) [A_d(E)−B_d(E)].

Then exact signed full capacity difference:

    S_z(E)−U_z(E) = V_D(E) + Σ_{a∈A} t_D(E−a) − Σ_{b∈B} t_D(E−b) + s(E)−u(E).

## R027.1 — per-site two-sided signed cancellation (universal)

At a site, write N as the number of `μ(e)=+1` boundary e and P as the number of `μ(e)=−1` boundary e. Its exact tail is P−N. R026 discards the favorable sign and charges N at a source or P at a cofactor. R027 charges `(N−P)_+` at a source and `(P−N)_+` at a cofactor, which are each no larger and always nonnegative.

Let H27site be the sum of these charges over source/cofactor sites. Then

    0≤H27site≤H26,
    L26(E,D)≤L27site(E,D):=V_D(E)−H27site+s−u≤S_z(E)−U_z(E).

The exact missing positive residual is

    S_z−U_z−L27site
      = Σ_{a∈A}(t_D(E−a))_+ + Σ_{b∈B}(−t_D(E−b))_+.

This equality is sitewise order algebra, not a claim about distribution of primes.

## R027.2 — first-pivot grouped signed cancellation (universal)

For each active prime r, define disjoint first-pivot groups A_r={a∈A: r=min H(E−a)} and B_r analogously; zero-hit sites have t_D=0. Define signed group totals

    T_A(r;E,D)=Σ_{a∈A_r} t_D(E−a),
    T_B(r;E,D)=Σ_{b∈B_r} t_D(E−b).

Define grouped negative charge

    H27grp(E,D) = Σ_r (−T_A(r;E,D))_+ + Σ_r (T_B(r;E,D))_+.

The positive-part subadditivity inequality gives

    0≤H27grp≤H27site≤H26

and therefore the R027 strict lower certificate

    L26≤L27site≤L27grp:=V_D−H27grp+s−u≤S_z−U_z≤G(E).

Its **exact remaining gap** is

    S_z−U_z−L27grp = Σ_r (T_A(r;E,D))_+ + Σ_r (−T_B(r;E,D))_+ ≥0.

This is a certified inequality valid for any even target and cutoff, regardless of the signs of the group totals. L27grp can decrease with increasing D; R026's E=128 D4→D5 counterexample forbids assuming monotonicity without separate proof. A running maximum over finitely many certified cutoffs is a valid monotone alternative.

## R027.3 — first-pivot CRT progression reduction (universal)

Fix r∈R(E). Put W_<r=∏{t∈R(E):t<r}, W_>r=∏{t∈R(E):t>r}. For each squarefree e|W_>r with D/r<e≤D, define

    N_A(r,e)=# {a∈A: re|(E−a), gcd(E−a,W_<r)=1},
    N_B(r,e)=# {b∈B: re|(E−b), gcd(E−b,W_<r)=1}.

Then exact groups are

    T_A(r)=−Σ_{e|W_>r, D/r<e≤D} μ(e) N_A(r,e)
    T_B(r)=−Σ_{e|W_>r, D/r<e≤D} μ(e) N_B(r,e).

These are separate **prime-source progression** and **rough-semiprime cofactor progression** counts with a first-pivot (earlier-prime exclusion) guard. CRT moduli re and physical interval clipping must be retained. Dropping filters yields safe but coarse integer-slot uppers, as the R026 stress case demonstrated.

## Bounded audit, independent validation

Primary: 216 even targets and 431 policies (the two cutoff families D=z² and D=⌊M/16⌋ with duplicates removed, plus E=128 D=4,5). Both sitewise and grouped low margins obey parent R026 and the exact R025 margin. The R027 grouping improves 24 of 431 policies over R026, all 216 z² policies positive. Independent SPF and direct physical upper-semiprime scan: 31 targets, 61 policies through 10,000,002; all compared margins and charges reproduced.

At D=z²: E1,000,000 R026 2,809→site 2,825→group 3,262, exact 3,794. E6,006,002 5,619→6,294→10,059, exact 13,749. E10,000,002 29,827→30,318→35,809, exact 40,845.

**Boundaries:** These are unconditional finite-set arithmetic inequalities and their finite numerical checks. They depend on source primality and cofactor-semiprime classification; none requires primality of both complementary endpoints. A uniform independently positive estimate for the grouped prime/cofactor progression sums has not yet been derived. No Lean compiler is installed here, and R027 is uncompiled.

## Lean host replay obligations

1. Prove signed tail `t_D` equals band sum by involution toggling the pivot, preserving strict `D/r<e` and empty-hit behavior.
2. Prove integer positive-part subadditivity on finite `Finset` sums and derive `H27grp≤H27site≤H26`, including signed residual identity.
3. Prove first-pivot groups partition active-hit sites and typed equivalence of divisibility and `N_A`/`N_B` CRT progressions; maintain source vs cofactor identity and prime-self corrections.
4. Transport through R025/R026 physical carriers and source-reviewed BC15/BC16 native definitions with explicit type-checked guards; compile isolated `lake env lean`, inspect `#print axioms`, record host receipts.
5. Establish an independent, uniform inequality for `V_{z²}+s−u−H27grp>0`, or a proven alternative cutoff, beyond explicit E0, followed by bounded base certification.

**Next:** R028 should optimize CRT-bound evaluation of individual signed `N_A(r,e)-N_B(r,e)` moments and seek quantitative prime-filtered group estimates without treating finite positivity as an infinity theorem.
