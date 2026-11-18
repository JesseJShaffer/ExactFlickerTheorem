# ES12C4 Developer Handoff — Large-Scale Research v1

## Source and accepted reference

- Source question set: `ES12C4_Research_Goals_and_Python_Handoff_2026-10-09.md` supplied by the Lean developer.
- Native reference: v0.4.6, accepted checkpoint in `FiberSpace-Oct9_CMB_API_0_4_6`.
- Python main run: `real_scale.py`, independent exact-integer sieve and modular counting, no Lean API call.
- Native calibration: actual user-supplied v0.4.6 focused outputs at 3,48,49,60,139; independent million-case controls from the prior campaign.

## Priority mapping

**RG1:** For `M>=3, E=2M, N>=2, E<(N+1)^3, B>=N, S=sourceWheelPrimes(B), kappa=max(N,B)`, let `R_r(M,N)` denote canonical GPF stage `r`. The expected bijection sends retained composite multiplier `q` at stage `r` to unique `p=E-qr=ab`, with `a=LPF(p)>kappa`, `b=p/a`, `q=LPF(E-p)>N`, `r=GPF(E-p)` and `r>=q`. Include empty physical stages and square cases. `reflected_cells.csv` is the cell-level output, while `ambient_reflected` is computed from a *separate enumeration* of ambient source semiprimes.

**RG2:** Denote raw/retained multiplier count `w_r,k_r`, actual owner `t_r`, rawcap `u_r=min(w_r,1)` and cap `c_r=min(k_r,1)` if `r|E`, otherwise `u_r=w_r,c_r=k_r`. Claim `effective_credit_r=u_r-c_r` and `sigma_r=c_r-t_r`. For nonresonant `r`, `sigma_r` equals the realized reflected-composite count. At resonant stages `sigma_r=1_{k_r>0}-t_r`. The global identities `C=T+Sigma` and `sum(rawcap)=C+K_eff` are independently checked. Require no credit for a removal that leaves a capped slot occupied.

**RG3 (candidate new exact identity):** With `kappa<a<=b`, `a,b,q,r` all prime, `E=ab+qr`, phase equation `a*b≡E(mod r)`, and

`b_lo=max(a, ceil(max(2,E-r*r)/a))`,
`b_hi=floor(min(M,E-r*(N+1))/a)`,

let `V_N` be the total number of congruence solutions `b` in the clipped intervals for roots `a>kappa` and GPF stages `r`, further requiring proper-prime-divisor clearance on `b` and `q=(E-ab)/r` through all primes `<=N`. The **testable sharpened identity** is:

`V_N(M,N,B) = #realized reflected semiprime cells`.

Reason for possible Lean proof: `b<=M/a<M/(N+1)<(N+1)^2/2`; and `q<=sqrt(E)<(N+1)^2`, using `E<(N+1)^3` and `N>=2`. Thus any composite `b` or `q` in this region has a prime divisor `<=N`. With proper-prime equality exceptions, clearance through `N` is equivalent to primality for both quantities. For `a=r`, solve the non-coprime congruence by the gcd branch and retain square/square; otherwise apply native inverse phase.

Also test intermediate bounds `V_N <= V_floor(N/2) <= V_floor(N/4) <= V_unmasked` to identify the burden of a *uniform arithmetical upper bound*. Exact phase equality is stronger than an upper bound but is not itself an estimate independent of the true cell count.

**RG4:** Policy `N(M)=floor_cuberoot(2M)`, `D=N`, `B in {N,nextPrime(N),2N}` fixed before sampling. Measure `L_api-C` without using Goldbach pair counts to define either quantity. Preserve `L_api=L_base` as a separate Lean bridge obligation. Seek a provable lower formula `L_*` and upper `U_*` with `L_*<=L_base`, `C<=U_*`, `U_*<L_*`. We retain *all* signed margins, including any failed cases, rather than fitting a favorable cutoff to observed outcomes.

## Additional attention

- Parent ES12C3 is externally accepted; distinguish its installation state from the v0.4.6 API acceptance.
- Do not identify Track C GPF owners with Flicker LPF first-obstruction owners.
- Large Python output is intentionally independent from host Lean API; the focused native results are correspondence controls.
- Final proof objects and declarations belong to the developer's Lean branch, not to this research CSV package.
