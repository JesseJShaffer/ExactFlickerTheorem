# The fixed-conductor tower and its fourth-root species budgets

## Unconditional derivations from the project's fixed-bank receiver

Write L=N², U=N²+2N and fix 9/8≤β<8/7. Each mark is a composite address m=jq in (L,U], j≥2, q>N^β prime. It is counted once with mass log q. Write H_g for the total on gcd(j,W)=g, T₀ for the total mass, and X_e for the mass on e|j. The symbol Δ denotes θ(U)−θ(L). The fixed-bank analytic receiver in this note is the project's documented paper result. All computations below use β=9/8. [LegendreLMT source folder](https://drive.google.com/drive/folders/1A0Q6xBjMp_5_jO1ZEF5py6PXe1j7so8i) · [Analytic cutoff](https://docs.google.com/document/d/1I2CHPncmiVWhlK_XbRSazqgfThDPvEXd/edit)

**Tower.** For squarefree d>1 define C_d(j)=∏_{p|d}(1−p[p|j]). This equals μ(d) times the classical Ramanujan sum, a sign distinction whenever ω(d) is odd. Its divisor coefficients are μ(e)e for e|d. Centering follows from Σ_{e|d} μ(e)=0. The drift is −Σμ(e)log e=Λ(d), positive log p for a prime and zero for a composite. Indeed, each log p appears with coefficient −Σ_{f|d/p} μ(pf)=Σ_{f|d/p} μ(f). Choose a common squarefree multiple W of d and 6. Let u=1−2[2|j] and v=(u+C_d)/2. Both are admissible, centered, have seed one, and positive drift. Subtract the u receiver from twice the v receiver. This gives, for each fixed d,

    R_d = −Σ C_d(j) log q = Δ − 2Λ(d)N + o_d(N).

The implied remainder may depend on d and β. Every fixed rational affine combination of the composite modes obeys this same receiver. Optimizing coefficients separately at unbounded successive N requires control of the resulting errors.

**The exact inverse and the sign of the zero-shell profile.** On uniform residues modulo fixed squarefree W the C_d are pairwise orthogonal, of squared norms φ(d). This follows by multiplying the one-prime averages 0 and p−1. There are as many basis vectors as gcd classes. If M_d=Σ C_d(j)log q, with M₁=T₀, then exactly

    H_g = ρ_g Σ_{d|W} C_d(g) M_d / φ(d),    ρ_g=φ(W/g)/W.

Insert the tower. The product identity Σ_{d|W}C_d(g)/φ(d)=[g=1]/ρ₁ gives

    H_g = ρ_g T₀ + (ρ_g−[g=1])Δ
          + 2Nρ_g( Σ_{p|W/g} log p/(p−1) − Σ_{p|g} log p ) + o_W(N).

Thus the logarithmic correction for an occupied prime divisor is negative. A formula for the average mass on one residue within this class divides H_g by φ(W/g). Residue-level components with mean zero on the class disappear on aggregation. The machine receipt tabulates every coefficient for W=6,30,210 and checks the exact inverse on a nonconstant test measure. For instance at W=6 and Δ=o(N), H₆=(T₀−2N log 6)/6+o(N). More generally, expanding [e|j]=e⁻¹∏_{p|e}(1−C_p(j)) gives

    e X_e = T₀ + Δ − 2N log e + o_e(N),    e>1 squarefree.

For the limiting algebraic feasibility question at Δ=0, all radial classes have nonnegative masses if and only if T₀≥2N log W. The g=W class has the smallest bracket in H_g/ρ_g. Each nonnegative radial profile has a representative measure, obtained by distributing its total evenly across its φ(W/g) residues. For fixed W and any T₀ above this threshold, combining the composite modes alone therefore gives no contradiction. In fact X_e≥0 implies liminf (T₀+Δ)/N≥2 log e for every fixed squarefree e. Taking arbitrarily large fixed e after this limit, and applying the audited per-shell bound Δ≤(8+o(1))N, gives T₀/N→∞ unconditionally. Thus every fixed wheel eventually has ample room in this feasibility test. This reasoning does not require a uniform remainder for growing e. The model uses real nonnegative mass and does not assert primality of the occupied physical addresses.

## Exact finite receipts on the fourth-root shell

On a cofactor j put z_j=⌊(U/j)^{1/4}⌋. Take every q in the clipped late j-window which is prime or has LPF(q)>z_j. Write h for the number of distinct prime divisors p of q satisfying p²≤q. At each (j,q), M₀ contributes 1, M₁ contributes h, M₂ contributes binomial(h,2), Q contributes 1 at repeated triprimes having two distinct proper owners, and K contributes 1 at primes. Every survivor has rank at most three. The equality 3K=3M₀−3M₁+2M₂+Q is checked before aggregation. Its signed form is exact with the same C_d(j) and the same **actual log q** on every term. No GPF phase is filtered.

The table gives physical signed components for B₆, divided by N, rounded downward to six decimals. B₆=F₀−F₁+(2F₂+F_Q)/3, with F_i the indicated face weighted by −C₆. The complete count and true-log intervals for all four gcd cofactor classes appear in tower.json.

| N | F₀/N | F₁/N | F₂/N | F_Q/N | B₆/N |
|---:|---:|---:|---:|---:|---:|
| 10,000 |4.340826|2.935946|0.763424|0.012397|1.917962|
| 48,925 |4.418198|3.159328|1.017913|0.016281|1.942906|
| 100,000 |4.423099|2.953335|0.764636|0.004385|1.980983|
| 250,000 |4.424368|3.026056|0.847663|0.004068|1.964777|
| 1,000,000 |4.465197|3.028606|0.844788|−0.000121|1.999743|

For example the four rank-ordered vectors (M₀,M₁,M₂,Q,K) at 1,000,000 are (783318,524686,143395,1075,354587), (872661,585176,159911,1052,394443), (429379,288142,78861,537,193990), (391038,261905,71442,537,176940) for g=1,2,3,6. These are incidences on the original cofactor phases.

**Species upper bounds.** In the intersection e|j, the cap U_e=M₀−M₁+M₂, with each term weighted by the actual positive log q, exceeds X_e by exactly the log mass of squarefree distinct triprimes in the fourth-root survivors. Indeed h=3 on this species because its two smallest factors have product greater than √q, and the identity gives this unit excess. All other species have zero excess. Intersecting a counting domain with e|j restricts all four moments on the same addresses.

For a=LPF(q) mark the squarefree triprimes q=abc with a<b<c and U<j a⁴≤tU, counting each marked address once. Let C_e(t) denote their log mass at e|j and put C_e(0)=0. Then X_e≤U_e−C_e(t). This supplier requires the selected triple placements and the moment ledger; it does not invoke prime status of the unresolved survivors as an extra bound. Each unrefined U_e beat both the upper bound from individual marginals and the minimum of the immediate proper-divisor marginals in all 20 tests (four e in 6,10,15,30 across five N).

Keeping the complete measured T₀, X₂ and X₃, the lower bound −T₀+2X₂+3X₃−6(U₆−C₆(t)) gives the following certified lower endpoints. In this paragraph C₆(t) means the explicitly defined triple credit, distinguished by its threshold argument from the Ramanujan polynomial C₆(j) above.

| N | No triple credit | t=4 | t=16 |
|---:|---:|---:|---:|
| 10,000 | 0.390004 | 1.201853 |1.682468|
| 48,925 |0.021463|0.961693|1.538054|
| 100,000 |−0.267136|0.719856|1.377250|
| 250,000 |−0.548284|0.469265|1.213038|
| 1,000,000 |−0.927273|0.154081|0.975455|

All five pass the positive-margin test at t=4, and the N log 2 test at t=16. For the affine mixture with weights (7/12,1/4,1/10,1/15) on d=(6,10,15,30), apply the cap separately to X₆,X₁₀,X₁₅. X₃₀ occurs with positive coefficient and has the lower bound max(0,M₀−M₁+2M₂/3) by Q≥0. Retain the measured total and one-prime marginal masses exactly as before. At t=16 the certified mixture lower endpoints are 1.723904, 1.507152, 1.308199, 1.184294 and 0.870237 in units of N. At t=4 the largest shell gives −0.038161. This identifies the price of combining intersection uncertainties. Uniformly proving those physical marginal and partial-triprime estimates is an additional arithmetic obligation.

## Phase variation, optimum mixtures and the missing all-shell inequality

The translation test evaluates each moment at the same phase s and takes the signed sum before minimization or squaring. For raw scores it uses H(r)=Σ log q at j≡r; for length-centered scores the measure subtracts the actual total lengths |J_j| in each cofactor residue. The receipt includes signed raw terms (with the additive drift removed for fluctuation comparisons), the legacy bank's actual drift-adjusted physical scores and extrema, the length-centered signed score, and the corresponding pre-Q diagnostic. The v3 comparison used log(U/j) and omitted Q for its pair statistic. Here we include Q and log q and also report a separate pre-Q quantity. For instance at N=10⁶ the true centered RMS in bank order B₆, canonical 30, min-jump 30, two-group 210 is approximately .012314, .004493, .004045 and .014393. A centered statistic controls discrepancy from the chosen length reference. Its minimum is not the raw signed receiver.

Distinct tower modes have disjoint additive Fourier conductors, so their translated score vectors are orthogonal for any fixed histogram, including after centering. If V_d is a mode's phase variance, the exact minimum variance under Σw_d=1 is 1/Σ V_d⁻¹ attained by w_d=V_d⁻¹/ΣV_i⁻¹ whenever all variances are positive. If a variance vanishes its mode already yields zero. True optimum RMS intervals are computed using the positive endpoints of the individual variance enclosures. Separately, a rational minimax solve computes the best common-phase minimum among convex mixtures. A primal weighting and a dual distribution over the 30 translates certify the displayed optimum interval by exact comparisons. The program also returns one fixed pooled weighting and the simple frozen rational weighting above. Optimization on five named shells cannot select a universal bank by itself.

| N | B₆ raw RMS | Best affine raw RMS | Frozen rational raw RMS | Best convex raw minimum | Best affine centered RMS |
|---:|---:|---:|---:|---:|---:|
|10,000|1.409635|1.075351|1.076071|−1.679885|0.110281|
|48,925|1.452945|1.116901|1.117271|−1.728489|0.044047|
|100,000|1.482794|1.133136|1.133836|−1.763314|0.026001|
|250,000|1.488058|1.143563|1.144293|−1.750635|0.023968|
|1,000,000|1.499864|1.144530|1.145058|−1.772196|0.010041|

Numbers are lower endpoints from outward enclosures, in units of N. The rational frozen mixture reduces raw RMS by more than 22% relative to B₆ at all five anchors. The min-jump 30 bank has a smaller full centered RMS than the minimum attainable by these four tower modes on every tested shell. A strictly positive common-phase minimum for a zero-drift raw mixture is impossible: all the translates average to zero. B₆(s+3)=−B₆(s) exactly. A smaller variance therefore supplies finite fluctuation control while the physical phase s=0 still needs a signed lower certificate. For example the pooled raw-RMS optimizer has minimum about −2.190876N at N=10⁶. Optimizing the worst translate improves that to about −1.772196N, while the physical B₆ is about +1.999744N. The receiver is a single-phase arithmetic inequality.

## Reproducibility and remaining obligations

Run `python3 -B run.py` in this directory. The pure-Python factorization derives its sieve ceiling from √U, segments the square shell, and enumerates distinct fourth-root survivors with multiplicity preserved inside each physical divisor. Four smaller cases independently enumerate the cofactor windows to verify all marks and the first-moment corrections. For each (m=jq), the integral Taylor bounds log(1−z)∈[−z−z²/(2(1−z)),−z], z=(U−m)/U, turn directed integer enclosures of log(U/j) into true log q enclosures. Weighted error is summed before all sign decisions, along with the exact counts and Σ(U−m). Every RMS, comparison, LP witness and published interval uses integers or fractions. The frequency notion is over translated phases on the same physical hits.

The missing all-shell theorem is an independent constraint on the actual placed masses that forces Δ≥ηN eventually for one fixed η>0. The finite radial inverse gives the profile a failed shell must have and the refined species ceiling quantifies how much squarefree-triprime information can exclude that profile on a measured shell. None of the finite mixtures or raw translated envelopes imposes it for all N. The finite combinatorics, paper receiver and bounds in this supplement have no new Lean replay.
