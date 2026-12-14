# Run 32. Universal mechanisms on the spectral, Goldbach and Legendre tracks

Across the 48 Goldbach ladder targets, L₁ captured 134,718 of 166,040 prime pairs (81.136%). The largest observed H/Nᵧ was 0.622239 at E=2,000,000. A separate dyadic counting argument below gives limiting ratios of sums of 0.7055586461 for L₁/W and 0.6858365440 for H/Nᵧ on each rail. Thus the proposed universal ceiling of 0.65 fails even though the 48 ladder measurements meet it. The six evens at two million give a pooled L₁/W of 79.514%.

On the same 48 even targets an estimate using the most populated residue at each active source also certified positive depth-one floors. Its smallest floor was 30. This is a sufficient test that can be evaluated from the fixed head-rough bank before selecting the residue for each middle source.

The coefficient calculation verified the weighted Gram diagonalization and inverse-residue trace on 62 family–degree cases. On ξ the quartic trace rises again at degrees 26, 27, 28, 29, 30. The sixth-order trace has 0 increases after degree 15 on this ladder. The mean-dependent Jensen bound gives eventual breakdown under the stated small-mean hypothesis. The curvature calculation reproduced 11 decreasing Gaussian-field column steps and supplied an explicit strongly log-concave kernel where the second column decreases.

All 60 shell/level measurements satisfied the weighted upper bound against measured headroom. At N=1,000,000 and D=53 the signed error was +23.30985, with grouped absolute bound 885.83594. The growing-level main-term coefficient is about 0.02116342. The signed discrepancy still needs an estimate at that growing level.

**Recommended all-scale proof target.** For Legendre set D=⌊(N+1)³ᐟ⁸⌋. Prove a one-sided bound on the normalized signed discrepancy R_rev(N,D)·ln(N+1)/N with limsup strictly below 0.10−(16/3)(ln(4/3))³/6 ≈ 0.07883658. Every floor and signed class contribution in that remainder now has a physical quotient formula. This would give the improved eventual bound for |Q(N)|. Legendre survival still needs a pointwise lower estimate for T−D_true and explicit coverage of the remaining finite prefix. On Goldbach the corresponding individual-target requirement is H(E)<Nᵧ(E). On the spectral side the coefficient-only pivot criterion or a uniform positive lower bound for the generalized eigenvalues of ((d+½)D,G) would avoid a fixed-center trace test.

The original scale ladder, the independent controls and the all-index algebra are distinguished in the sections below. The dyadic proof names its established analytic input. This work adds a Tier C Python lab.

## A1. The residue operator and its trace witnesses

For a real simple degree-d pole set tₖ in the original u coordinate, write Vᵢₖ=πᵢ(tₖ) for the monic Jacobi polynomials and G=VVᵀ. In **column coefficient coordinates**, multiplication by the interpolant of wₖ gives W=V⁻ᵀ diag(wₖ)Vᵀ. Hence WᵀG=GW=V diag(wₖ)Vᵀ=D. Orthogonality gives D₀=c₁ and Dᵢ=c₁∏_{r=1}^i(c₂ᵣ c₂ᵣ₊₁). The exact rescaling of the Run 30 polynomial basis is recorded for each row; every transformed diagonal intersected the independently computed coefficient product, and every off-diagonal enclosed zero.

The equivalence is positivity in the G inner product. For a real simple full-rank pole system, GW is positive definite exactly when all residues are positive, equivalently c₁>0 and every displayed off-diagonal product is positive. This allows a pair of negative fraction steps and therefore leaves pole support as a separate question. The one-pole control has residue 1 at −1. A two-pole control with residues 2 and −1 has an indefinite weighted Gram and inverse trace −1/2.

When every residue is nonzero, W⁻¹=D⁻¹G and tr(W⁻¹)=ΣᵢGᵢᵢ/Dᵢ=Σₖ1/wₖ. All traces were computed in coefficient coordinates and independently replayed using root gaps. The stronger uniform estimate fD ≽ ηG, f=d+1/2, would bound every inverse gap by 1/η when η>0. For positive D, f⁻¹D⁻¹ᐟ²GD⁻¹ᐟ² is symmetric and has eigenvalues 1/(f wₖ). Its maximum absolute row sum gives the coefficient-only upper bound in the last column. A bounded normalized inverse mean alone cannot do this: one gap 1/d and d−1 gaps equal to 1 give mean inverse <2 while the maximum inverse equals d. Signed inverses can additionally cancel.

For a fixed center c and even order q the exact Jensen lower bound is d |(μ_d−c)/(1−c)|^q. If μ_d→0 along a simple real spectral ladder, the lower bound is asymptotic to d(c/(1−c))^q. It forces eventual failure of the unnormalized fixed-center witness. No assumption about the distribution of individual velocities is needed. The number 64 is the point where the sixth-order asymptotic reference d/64 reaches one; the actual mean determines the finite bound. A spectrum identically equal to c through any prescribed degree and zero thereafter illustrates why the limiting mean alone gives no date of failure.

The adaptive traces use Eβ=tr(exp(−β f W)) at β=2 log(d+1) and 6 log(d+1). A velocity ≥1 contributes at least 1 to the positive scalar exponential trace. A strict upper bound below 1 thus certifies the upper wall. Matrix scaling reduces the infinity norm to ≤1/8 before a degree-16 Taylor expansion; the exponential-series norm tail is charged before squaring. The second matrix exponential is the cube of the first. The table uses outward upper endpoints. The schedules are fixed before observing the rows. An all-degree application still needs an independent upper bound on the operator trace; choosing β after learning the minimum positive gap would repackage that information.

| Family | d | tr Z⁴ | Jensen, order 4 | tr Z⁶ | Jensen, order 6 | d/64 | E₂log | E₆log | Mean inverse gap | Max inverse gap | Row-sum upper |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| xi | 1 | 0.3916804 | 0.3916804 | 0.3597298 | 0.3597298 | 1/64 | 0.8651984 | 0.64766 | 9.57409 | 9.57409 | 9.57409 |
| xi | 2 | 0.5160257 | 0.4935168 | 0.4690492 | 0.4455792 | 1/32 | 1.449349 | 0.7714926 | 7.081623 | 8.554835 | 8.829081 |
| xi | 3 | 0.5647677 | 0.5016057 | 0.5136089 | 0.4524808 | 3/64 | 1.835283 | 0.7193141 | 5.916302 | 7.559526 | 8.406588 |
| xi | 4 | 0.5847449 | 0.4761182 | 0.5332798 | 0.4336639 | 1/16 | 2.095642 | 0.6283718 | 5.222979 | 6.892586 | 7.757286 |
| xi | 5 | 0.5900429 | 0.4390254 | 0.5402002 | 0.4067907 | 5/64 | 2.274722 | 0.5373312 | 4.756339 | 6.402196 | 7.248824 |
| xi | 6 | 0.5866116 | 0.3991932 | 0.5398798 | 0.378394 | 3/32 | 2.399122 | 0.4565671 | 4.417532 | 6.026044 | 6.849511 |
| xi | 7 | 0.5778337 | 0.3603519 | 0.5353914 | 0.350986 | 7/64 | 2.485456 | 0.3879753 | 4.158513 | 5.726705 | 6.52736 |
| xi | 8 | 0.5659139 | 0.3240339 | 0.5285455 | 0.3254846 | 1/8 | 2.544563 | 0.3307126 | 3.952936 | 5.481661 | 6.26107 |
| xi | 9 | 0.5523398 | 0.2907778 | 0.520415 | 0.3021419 | 9/64 | 2.583783 | 0.2831667 | 3.785066 | 5.276538 | 6.036526 |
| xi | 10 | 0.538112 | 0.2606622 | 0.5116352 | 0.2809284 | 5/32 | 2.608231 | 0.2436772 | 3.644892 | 5.101711 | 5.844074 |
| xi | 11 | 0.5238952 | 0.2335552 | 0.5025828 | 0.2617006 | 11/64 | 2.621563 | 0.2107764 | 3.525721 | 4.950486 | 5.676877 |
| xi | 12 | 0.5101243 | 0.2092358 | 0.4934823 | 0.2442766 | 3/16 | 2.62644 | 0.1832422 | 3.422894 | 4.818048 | 5.529952 |
| xi | 13 | 0.4970783 | 0.1874529 | 0.4844678 | 0.2284701 | 13/64 | 2.624835 | 0.160082 | 3.333066 | 4.700844 | 5.399569 |
| xi | 14 | 0.4849322 | 0.1679552 | 0.4756196 | 0.2141054 | 7/32 | 2.618232 | 0.1404985 | 3.253766 | 4.596186 | 5.282882 |
| xi | 15 | 0.4737909 | 0.1505047 | 0.4669852 | 0.2010224 | 15/64 | 2.60776 | 0.1238526 | 3.183124 | 4.502003 | 5.177675 |
| xi | 16 | 0.4637131 | 0.1348829 | 0.4585914 | 0.1890789 | 1/4 | 2.594289 | 0.1096312 | 3.119701 | 4.416669 | 5.082194 |
| xi | 17 | 0.4547272 | 0.1208922 | 0.4504521 | 0.1781493 | 17/64 | 2.578497 | 0.09742166 | 3.062368 | 4.338886 | 4.995036 |
| xi | 18 | 0.4468407 | 0.1083555 | 0.4425729 | 0.1681236 | 9/32 | 2.560914 | 0.08689005 | 3.010224 | 4.267609 | 4.920035 |
| xi | 19 | 0.4400485 | 0.09711558 | 0.4349537 | 0.1589051 | 19/64 | 2.541959 | 0.07776518 | 2.962544 | 4.201983 | 4.851561 |
| xi | 20 | 0.4343363 | 0.08703256 | 0.4275911 | 0.1504097 | 5/16 | 2.521966 | 0.0698256 | 2.918735 | 4.1413 | 4.788092 |
| xi | 21 | 0.4296847 | 0.07798263 | 0.420479 | 0.1425633 | 21/64 | 2.501201 | 0.06288954 | 2.878308 | 4.084972 | 4.728883 |
| xi | 22 | 0.4260707 | 0.06985607 | 0.4136102 | 0.1353011 | 11/32 | 2.479879 | 0.05680702 | 2.840856 | 4.032502 | 4.673477 |
| xi | 23 | 0.4234695 | 0.06255561 | 0.4069761 | 0.1285661 | 23/64 | 2.458172 | 0.05145371 | 2.806034 | 3.98347 | 4.621477 |
| xi | 24 | 0.4218552 | 0.05599502 | 0.4005681 | 0.122308 | 3/8 | 2.43622 | 0.04672603 | 2.773553 | 3.937515 | 4.572543 |
| xi | 25 | 0.4212016 | 0.05009773 | 0.394377 | 0.1164824 | 25/64 | 2.414135 | 0.04253725 | 2.743166 | 3.89433 | 4.52638 |
| xi | 26 | 0.4214826 | 0.04479565 | 0.3883938 | 0.1110499 | 13/32 | 2.39201 | 0.03881448 | 2.714658 | 3.853645 | 4.482731 |
| xi | 27 | 0.4226725 | 0.0400282 | 0.3826095 | 0.1059756 | 27/64 | 2.369918 | 0.03549615 | 2.687846 | 3.815229 | 4.441368 |
| xi | 28 | 0.4247463 | 0.03574137 | 0.3770155 | 0.1012283 | 7/16 | 2.347919 | 0.03253005 | 2.66257 | 3.778878 | 4.402094 |
| xi | 29 | 0.4276796 | 0.03188693 | 0.3716033 | 0.09678037 | 29/64 | 2.326063 | 0.02987172 | 2.63869 | 3.744413 | 4.364733 |
| xi | 30 | 0.4314487 | 0.02842179 | 0.3663647 | 0.09260683 | 15/32 | 2.304387 | 0.0274832 | 2.616083 | 3.711675 | 4.329128 |
| zeta_Qi | 1 | 0.2636653 | 0.2636653 | 0.2383869 | 0.2383869 | 1/64 | 0.8216396 | 0.5546821 | 7.056607 | 7.056607 | 7.056607 |
| zeta_Qi | 2 | 0.3837184 | 0.3204622 | 0.3510273 | 0.2892721 | 1/32 | 1.346478 | 0.6389323 | 6.030289 | 7.909135 | 8.401002 |
| zeta_Qi | 3 | 0.4681066 | 0.3286073 | 0.4274471 | 0.3004695 | 3/64 | 1.704762 | 0.6176416 | 5.343422 | 7.188061 | 8.184868 |
| zeta_Qi | 4 | 0.5167917 | 0.3187603 | 0.4705352 | 0.2974821 | 1/16 | 1.961251 | 0.5595709 | 4.8575 | 6.603955 | 7.617139 |
| zeta_Qi | 5 | 0.5373416 | 0.300929 | 0.4903941 | 0.2880916 | 5/64 | 2.146916 | 0.489155 | 4.497236 | 6.175167 | 7.156671 |
| zeta_Qi | 6 | 0.5401887 | 0.2796213 | 0.4965431 | 0.2756815 | 3/32 | 2.280687 | 0.4202401 | 4.21993 | 5.842658 | 6.791526 |
| zeta_Qi | 7 | 0.5336931 | 0.257207 | 0.4952959 | 0.2620065 | 7/64 | 2.375955 | 0.3588718 | 3.999899 | 5.574326 | 6.493907 |
| zeta_Qi | 8 | 0.5233142 | 0.2349984 | 0.4903178 | 0.24804 | 1/8 | 2.442598 | 0.3065586 | 3.820896 | 5.351981 | 6.2444 |
| zeta_Qi | 9 | 0.5122049 | 0.2137158 | 0.4835945 | 0.2343271 | 9/64 | 2.487927 | 0.2627843 | 3.672207 | 5.164075 | 6.033988 |
| zeta_Qi | 10 | 0.501989 | 0.1937316 | 0.4761512 | 0.2211643 | 5/32 | 2.517329 | 0.2263601 | 3.546514 | 5.002716 | 5.854285 |
| zeta_Qi | 11 | 0.4933716 | 0.1752103 | 0.468493 | 0.2087003 | 11/64 | 2.534766 | 0.1960217 | 3.438666 | 4.862285 | 5.697738 |
| zeta_Qi | 12 | 0.4865482 | 0.1581928 | 0.4608555 | 0.1969957 | 3/16 | 2.543154 | 0.1706468 | 3.344944 | 4.738677 | 5.558829 |
| zeta_Qi | 13 | 0.4814567 | 0.1426483 | 0.4533403 | 0.1860597 | 13/64 | 2.544652 | 0.1493065 | 3.262597 | 4.628813 | 5.433512 |
| zeta_Qi | 14 | 0.4779241 | 0.1285059 | 0.4459866 | 0.1758717 | 7/32 | 2.540867 | 0.1312537 | 3.189554 | 4.530344 | 5.320962 |
| zeta_Qi | 15 | 0.4757464 | 0.1156747 | 0.4388062 | 0.1663952 | 15/64 | 2.533011 | 0.1158937 | 3.124222 | 4.441443 | 5.220297 |
| zeta_Qi | 16 | 0.4747291 | 0.1040552 | 0.4318008 | 0.1575856 | 1/4 | 2.522002 | 0.1027527 | 3.065359 | 4.360661 | 5.127127 |
| zeta_Qw | 1 | 0.4516217 | 0.4516217 | 0.4183927 | 0.4183927 | 1/64 | 0.8825642 | 0.6874466 | 11.09713 | 11.09713 | 11.09713 |
| zeta_Qw | 2 | 0.6114961 | 0.5962686 | 0.5574346 | 0.5410097 | 1/32 | 1.503405 | 0.8566397 | 7.931003 | 9.394989 | 9.640068 |
| zeta_Qw | 3 | 0.6736416 | 0.6258704 | 0.6120098 | 0.5639894 | 3/64 | 1.9249 | 0.8181753 | 6.514568 | 8.25645 | 9.128059 |
| zeta_Qw | 4 | 0.6986733 | 0.6089968 | 0.6356369 | 0.5502793 | 1/16 | 2.214219 | 0.7254005 | 5.692795 | 7.468033 | 8.349138 |
| zeta_Qw | 5 | 0.7068677 | 0.5733019 | 0.6450284 | 0.5230553 | 5/64 | 2.416148 | 0.6277771 | 5.147976 | 6.901066 | 7.739538 |
| zeta_Qw | 6 | 0.7058767 | 0.5308814 | 0.6465937 | 0.4916411 | 3/32 | 2.558721 | 0.5392105 | 4.756237 | 6.469693 | 7.264978 |
| zeta_Qw | 7 | 0.6991891 | 0.4872798 | 0.643434 | 0.4599653 | 7/64 | 2.659709 | 0.4626844 | 4.458782 | 6.128454 | 6.888793 |
| zeta_Qw | 8 | 0.6887752 | 0.4450675 | 0.6373345 | 0.4296804 | 1/8 | 2.730752 | 0.3978109 | 4.223898 | 5.850422 | 6.585442 |
| zeta_Qw | 9 | 0.675942 | 0.4053895 | 0.6294203 | 0.4014257 | 9/64 | 2.77974 | 0.3432118 | 4.032868 | 5.618566 | 6.334343 |
| zeta_Qw | 10 | 0.6616313 | 0.3686843 | 0.620426 | 0.3753756 | 5/32 | 2.812194 | 0.2973307 | 3.873884 | 5.421578 | 6.121366 |
| zeta_Qw | 11 | 0.6465416 | 0.3350348 | 0.6108355 | 0.3514918 | 11/64 | 2.832076 | 0.2587193 | 3.739102 | 5.251639 | 5.937082 |
| zeta_Qw | 12 | 0.6311928 | 0.3043471 | 0.6009673 | 0.329643 | 3/16 | 2.842295 | 0.2261248 | 3.623092 | 5.103161 | 5.776173 |
| zeta_Qw | 13 | 0.615969 | 0.2764435 | 0.5910297 | 0.3096627 | 13/64 | 2.845021 | 0.1985001 | 3.521966 | 4.972031 | 5.635327 |
| zeta_Qw | 14 | 0.6011504 | 0.2511123 | 0.5811575 | 0.2913777 | 7/32 | 2.8419 | 0.1749847 | 3.432865 | 4.855153 | 5.508937 |
| zeta_Qw | 15 | 0.5869381 | 0.228134 | 0.5714366 | 0.2746216 | 15/64 | 2.834197 | 0.1548762 | 3.353632 | 4.750146 | 5.394523 |
| zeta_Qw | 16 | 0.5734737 | 0.2072948 | 0.5619207 | 0.2592403 | 1/4 | 2.822892 | 0.1376032 | 3.282608 | 4.655147 | 5.292112 |

| Family | Fourth / sixth minimum degrees | Degrees with a strict increase from previous degree (4th / 6th) | E₂log / E₆log passes |
|---|---|---|---|
| xi | 1 / 1 | 2, 3, 4, 5, 26, 27, 28, 29, 30 / 2, 3, 4, 5 | 1 / 30 |
| zeta_Qi | 1 / 1 | 2, 3, 4, 5, 6 / 2, 3, 4, 5, 6 | 1 / 16 |
| zeta_Qw | 1 / 1 | 2, 3, 4, 5 / 2, 3, 4, 5, 6 | 1 / 16 |

## A2. Moment curvature and the two Hankel growth sequences

Let Mⱼ=∫u²ʲK(u)du and γⱼ=j!Mⱼ/(2j)!, up to a common constant. Under the probability density proportional to u²⁽ʲ⁻¹⁾K(u), write Vⱼ₋₁=Var(u²)/E(u²)². Then (2j+1)hⱼ=2−(2j−1)Vⱼ₋₁. Dividing γⱼ by the matched Gaussian γ₀(γ₁/γ₀)ʲ gives mⱼ. For Lⱼ=mⱼ²−mⱼ₋₁mⱼ₊₁ the normalized second Turán expression (Lⱼ²−Lⱼ₋₁Lⱼ₊₁)/mⱼ⁴ equals hⱼ²−(1−hⱼ)²hⱼ₋₁hⱼ₊₁. Thus all three proposed curvature measurements are functions of the same h sequence. Matching the Gaussian changes each higher S-step by one positive scale and preserves its degree-shift sign.

The first even column has an explicit shape test. Set A_d=γ_(d−1)/γ_d, K₁=2 and K_d=d+1−(d−1)(1−h_d)h_(d−1)/h_d. The first two Laurent coefficients of N_d/Q_d give c₁(d)=d h_d and c₂(d)=A_d K_d/2. For positive input moments and positive h at the relevant indices, c₂(d+1)≥c₂(d) is equivalent to K_(d+1)≥(1−h_d)K_d. At d=1 this reduces to h₂(1+3h₁)≥h₁.

For all columns, form S_m(d) by Laurent division of the coefficient polynomials N_d/Q_d. Let Hᵉ_n(d)=det[S_(i+j+e)(d)] for 0≤i,j<n, Hᵉ₀=1, and bᵉ_i=Hᵉ_(i+1)/Hᵉ_i. On two consecutive positive nondegenerate Stieltjes rows, put rᵉ_i=bᵉ_i(d+1)/bᵉ_i(d). Then every existing column is nondecreasing exactly when 1≤r⁰₀≤r¹₀≤r⁰₁≤r¹₁≤⋯≤r⁰_(d−1)≤r¹_(d−1). This follows because c₁=b⁰₀, c_(2i+2)=b¹_i/b⁰_i and c_(2i+3)=b⁰_(i+1)/b¹_i. Checking this hierarchy for every d is a necessary-and-sufficient condition on the full moment sequence under the stated positivity hypothesis. To use it for a positivity induction, cross-multiply on known positive pivots and also establish the signs of the two new boundary pivots in every next row. The finite rows supply no all-degree proof of those inequalities.

| Kernel | Through d | Increasing / decreasing column shifts | First decrease (d,j) | h₁ | h₂ | Initial c₂ criterion | Relative variance under K | Normalized second Turán j=2 |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| xi | 50 | 2450 / 0 | — | 0.0696323806 | 0.0590393227 | 0.00174008787 | 1.79110286 | 0.000310119924 |
| zeta_Qi | 16 | 229 / 11 | [1, 2] | 0.094474115 | 0.0734632391 | -0.000189752431 | 1.71657765 | 0.000476116036 |
| zeta_Qw | 16 | 240 / 0 | — | 0.0600756136 | 0.0522141039 | 0.0015488733 | 1.81977316 | 0.000227195842 |
| quartic | 10 | 90 / 0 | — | 0.270520128 | 0.177496154 | 0.051024873 | 1.18843962 | 0.00742593425 |
| double_exponential | 10 | 90 / 0 | — | 0.129341285 | 0.104497316 | 0.0157034815 | 1.61197614 | 0.00180185474 |

An exact counterexample is K(u)=exp(−u²)(1+u²/8)². Its log has second derivative at most −3/2 everywhere. After removing a common amplitude and the Gaussian geometric factor, γⱼ=1+(j+½)/4+(j+½)(j+3/2)/64 by ordinary Gaussian integration. All four degree-two steps and both degree-one steps are strictly positive, but c₂(2)−c₂(1)=-6486918/85241255 in this chosen scale. Its initial shape test is -103790688/27395877289. Strong log-concavity therefore fails to force even non-strict monotonicity. The pure Gaussian gives a separate rank-degenerate limit with hⱼ=0.

The counterexample also has strictly positive second Turán curvature at j=2, namely 512/91733851. Its first h values and its exact Stieltjes coefficients appear in the receipt.

Both synthetic quadratures use real samples with half weight at zero and include the endpoint 8. Their error certificate is also real. For f(x)=x²ʲK(x), 0≤j≤14, majorize the absolute coefficients in the ordinary Taylor expansion in t of f(x+t). At |t|=r=1/2 and x≥0 the sum of their magnitudes times rⁿ is at most (x+r)²ʲ exp((x+r)⁴−2x⁴) for the quartic kernel. For the double exponential it is at most (x+r)²ʲ exp(−(2−exp(r))cosh x), by the real addition formulas for cosh and sinh. The largest quartic exponent is below 8: its stationary point is x=r/(∛2−1)<2 and the exponent there is x³. On x≥8 both majorants have logarithmic slope below −1. Symmetry and integration bound their total mass by 18·3000·(17/2)²⁸<10³¹. Thus the L¹ norm of f to derivative order m is at most 10³¹·2ᵐm!.

The real Euler–Maclaurin remainder on the entire line has magnitude at most 2ζ(m)(h/(2π))ᵐ times this derivative norm. This follows from the periodic Bernoulli cosine series at even order m; the derivatives vanish at the endpoints at infinity. With π>157/50 and ζ(m)<2, exact integer products at (h,m)=(1/128,400) and (1/64,200) give bounds below 5.66·10⁻¹⁴² and 7.54·10⁻⁵⁵. The omitted real mesh beyond 8 contributes below 10⁻⁵⁰⁰ on the positive half-line because 8²⁸exp(−1400)<10⁻⁵⁰⁰, the real log slope is at most −1, and h/(exp(h)−1)≤1. These bounds fit the two absolute debits 10⁻¹³⁵ and 10⁻⁵⁴. Directed real arithmetic encloses the mesh sums. All fifteen fine/coarse moment intervals overlap for each kernel. Quartic integration by parts independently checks 4M_(j+2)=(2j+1)M_j in thirteen rows.

Independent Schur complements of the two coefficient-derived Hankel matrices verify every adjacent-column test through degree eight in all five families. The receipt gives the tilted variance, both second-Turán normalizations and every index tested.

## B. Goldbach species and reflected prime placement

### Exact identity on every physical window

Choose z=⌊√E⌋, use odd lower primes z<p≤E/2, and let y be the square-capped first prime with y⁴≥E. Restrict the upper mirror u=E−p to factors above y. Then Ω(u)≤3. A square or cube has one distinct source. Let S count distinct semiprimes with both factors in (y,z], R count p²q with two distinct factors, and T count products of three distinct primes. All three factors of a rough triprime lie at or below z: one factor above z and the other two above y would give a product greater than E. Thus W−L₁=S+R+2T exactly for every E, including E with W=0. The same physical rows give H=Nᵧ−L₁, where H counts all middle-source hits. The post-seal independent factorization checks each ordered prime rail, chirality and six-cardinality ledger.

For a balanced semiprime r·s, take r≤s≤z. Then 2rz≥E. With m=⌈z/2⌉, every prime in (m,2m] divides the central binomial coefficient bounded by 4ᵐ. Their reciprocal mass together with the possible endpoint m is at most 1/m+2 ln(2)/ln(m) for m>1. This proves an O(1/ln E) bound on the source harmonic sum. A bound on S/W for a prescribed E additionally needs control of the lower prime E−rs at those particular source phases and a positive lower bound for W.

For a repeated source r²q, dropping the requirement that E−r²q be prime and summing over r>y gives R≤Σπ(E/r²) for y<r≤√(E/y). The dyadic prime bound from the same binomial coefficient gives π(t)≪t/ln t and Σ_{r>y, prime}r⁻²≪1/(y ln y). Since E/r²≥y in the sum, R≪E/[y(ln y)²]. A denominator estimate W≫E/(ln E)² would consequently imply R/W≪E⁻¹ᐟ⁴. Such an estimate on every prescribed even is an additional input.

### The three-prime constant

Integrating first over α<β<(1−α)/2 gives I₃=∫ from 1/4 to 1/3 of ln((1−2α)/α)/[α(1−α)] dα. The upper-factor restriction is automatic off a boundary of area zero. Setting x=1/α−2 then gives I₃=∫₁² ln(x)/(1+x) dx. With v=(x−1)/(x+1), this becomes ∫₀¹ᐟ³ 2 atanh(v)/(1−v) dv. Its coefficient of vⁿ is twice the sum of the reciprocals of the positive odd integers ≤n. After degree n the integrated tail is at most 2(1/3)^(n+2)/(1−1/3). An independent real midpoint expansion uses u=2x−3 on [−1,1] and the integrand ln((3+u)/2)/(5+u). Its coefficients satisfy 5aⱼ+aⱼ₋₁=(−1)^(j+1)/(j3ʲ) with a₀=ln(3/2)/5. The bound |aⱼ|≤3⁻ʲ controls its integrated tail. Both rational enclosures used degree 137.

The resulting enclosure for I₃ is [0.1472206769592412583024282762659331260018201383008899940514, 0.1472206769592412583024282762659331260018201383008899940515]. This gives 1−2I₃ in [0.7055586460815174833951434474681337479963597233982200118970, 0.7055586460815174833951434474681337479963597233982200118971].

### An all-scale consequence from averaging over even targets

The following paper derivation uses the classical prime number theorem. For the rail-specific conclusion the additional input is its standard fixed-modulus form at 12. The numeric producer does not call either theorem or use prime-density approximations for its placements. [Prime number theorem in arithmetic progressions](https://dlmf.nist.gov/27.11)

Sum the ledgers over all even X≤E≤2X. Each ordered physical pair (p,u) of odd summands is counted once in the region p≤u, X≤p+u≤2X. Discarding p≤√(2X) costs O(X^{3/2}) pairs even with the trivial upper count. In the leading term the lower prime can be summed independently on a macroscopic interval determined by u. The region in normalized coordinates (v,w)=(p/X,u/X) has area 3/4. Integrate v from zero to half of the total t and t from 1 to 2. In particular ΣW∼(3/4)X²/(ln X)².

For completeness, fix any macroscopic u interval [aX,bX] inside [X/2,2X]. A rough upper semiprime r·s with r≤s contributes (b−a)X/ln X times ∫_{1/4}^{1/2} dα/[α(1−α)]=ln 3 to first order. To see this, fix r=X^α. The counts of s in [aX/r,bX/r] have leading term (b−a)X/[r(1−α)ln X]. Sum 1/r over exponent intervals using partial summation of the prime number theorem. For three distinct primes fix r=X^α, s=X^β in increasing order. The count of the remaining prime similarly contributes (b−a)X/[rs(1−α−β)ln X]. Summing the first two ordered factors supplies dα/α and dβ/β on the simplex. This gives multiplier I₃. Prime upper partners have multiplier 1.

These limits can be squeezed with fixed exponent boxes followed by shrinking their mesh. On the interior, the remaining prime ranges between positive powers of X, where the relative prime-number-theorem error is uniformly o(1). Boxes meeting an ordering or cutoff boundary have total harmonic mass O(mesh) because all participating exponents stay bounded away from zero. The prime immediately above E¹ᐟ⁴ is (1+o(1))E¹ᐟ⁴ uniformly on the dyadic block by the prime number theorem. The bounded changes of scale in y and z shift exponent boundaries by o(1). Prime squares and other repeated factors are negligible. Balanced two-hit semiprimes have both factors of order √X, hence total upper count O(X/ln²X); repeated two-hit triples have upper count O(X³ᐟ⁴/ln²X). Multiplication by at most π(2X) bounds their respective contributions to the double sum. Relative to ΣW these are O(1/ln X) and O(X⁻¹ᐟ⁴/ln X).

Partition the normalized (p,u) region into rectangles. The prime and upper-species counts just derived multiply on each rectangle. Boundary rectangles disappear as the mesh shrinks, giving the same area factor for each species. The small-p strip of relative width ε contributes O(εX²/ln²X) by the prime number theorem and the rough upper count just proved. It follows that ΣT/ΣW→I₃, ΣNᵧ/ΣW→1+ln 3+I₃ and ΣL₁/ΣW→1−2I₃. These are ratios of sums. If W>0 at every sufficiently large target and L₁/W converges pointwise, this fixes its limit. Without eventual positivity, constraining a limit taken only on W>0 requires a separate bound on the contribution from targets with W=0.

For a prescribed even residue e modulo 12, fix unit residues for p and the upper prime factors before summing. Each prime is equidistributed among the four units. A product of uniformly counted units is uniform among those units, since multiplying by a unit is a permutation. Every upper species therefore receives the same positive rail factor #{(b,c) in U₁₂² : b+c=e mod 12}/16. It cancels from the displayed ratios.

Consequently ΣH/ΣNᵧ→(ln 3+3I₃)/(1+ln 3+I₃)∈[0.6858365439994212833576084217064755139077027472654666142095, 0.6858365439994212833576084217064755139077027472654666142096]. This exceeds 0.65. Every sufficiently large dyadic block therefore contains an even with H/Nᵧ>0.65 on each of the six rails. A universal ceiling, if it exists, must be at least this limit. A ceiling strictly between it and 1 could still give a depth-one proof when Nᵧ>0. The mean limit gives no pointwise upper bound.

### Physical incidence bounds and scale ladder

For each active middle source q not dividing E, split the fixed rough lower bank into its q−1 nonzero residues. If n(q,b) is the count in residue b, the actual hit is h_q=n(q,E mod q). Sources dividing E contribute zero. Write M=Σ_{q active}1/(q−1) and δ=Σ_{q active}(h_q−Nᵧ/(q−1)). The exact FTDM phase test is δ<(1−M)Nᵧ. The check uses the factorial wave coordinate and retains each signed source discrepancy. A phase-independent sufficient test is Σ_q max_b n(q,b)<Nᵧ. A second sufficient bound follows from zero-sum deviations within one source: for s=q−1, n(q,b)≤⌊[Nᵧ+√((s−1)(sΣ_b n(q,b)²−Nᵧ²))]/s⌋. Individual ceilings can be too generous if their maximizing residues cannot occur at the same E.

| Six evens starting at | Family | Pairs W | Balanced S/W | Repeated R/W | Triple T/W | H/Nᵧ | L₁/W |
|---:|---|---:|---:|---:|---:|---:|---:|
| 10000 | E00/E06 | 379 | 3.694% | 2.639% | 3.430% | 54.495% | 86.807% |
| 10000 | E04/E10 | 216 | 6.019% | 3.241% | 1.852% | 56.279% | 87.037% |
| 10000 | E02/E08 | 281 | 3.203% | 1.068% | 0.712% | 46.894% | 94.306% |
| 10000 | all | 876 | 4.110% | 2.283% | 2.169% | 52.663% | 89.269% |
| 60060 | E00/E06 | 2386 | 5.532% | 2.137% | 4.443% | 56.309% | 83.445% |
| 60060 | E04/E10 | 918 | 5.991% | 2.941% | 4.139% | 58.057% | 82.789% |
| 60060 | E02/E08 | 781 | 5.250% | 2.305% | 4.609% | 57.011% | 83.227% |
| 60060 | all | 4085 | 5.581% | 2.350% | 4.406% | 56.846% | 83.256% |
| 100000 | E00/E06 | 2598 | 4.657% | 1.925% | 4.580% | 56.731% | 84.257% |
| 100000 | E04/E10 | 1422 | 5.485% | 2.039% | 3.376% | 55.332% | 85.724% |
| 100000 | E02/E08 | 1439 | 4.795% | 1.320% | 3.266% | 53.530% | 87.352% |
| 100000 | all | 5459 | 4.909% | 1.795% | 3.920% | 55.542% | 85.455% |
| 250000 | E00/E06 | 5754 | 4.988% | 1.599% | 5.301% | 58.014% | 82.812% |
| 250000 | E04/E10 | 2977 | 4.770% | 1.377% | 6.349% | 59.320% | 81.156% |
| 250000 | E02/E08 | 3047 | 4.824% | 1.510% | 5.842% | 58.711% | 81.982% |
| 250000 | all | 11778 | 4.890% | 1.520% | 5.706% | 58.527% | 82.179% |
| 400000 | E00/E06 | 8264 | 4.259% | 1.283% | 6.280% | 59.019% | 81.897% |
| 400000 | E04/E10 | 4366 | 4.627% | 1.122% | 6.093% | 59.131% | 82.066% |
| 400000 | E02/E08 | 4946 | 4.448% | 1.476% | 6.066% | 59.393% | 81.945% |
| 400000 | all | 17576 | 4.404% | 1.297% | 6.173% | 59.153% | 81.953% |
| 518400 | E00/E06 | 11872 | 4.405% | 1.516% | 7.438% | 61.100% | 79.203% |
| 518400 | E04/E10 | 5677 | 4.457% | 1.180% | 5.795% | 58.434% | 82.773% |
| 518400 | E02/E08 | 4943 | 4.329% | 1.234% | 6.534% | 59.792% | 81.368% |
| 518400 | all | 22492 | 4.402% | 1.369% | 6.825% | 60.150% | 80.580% |
| 1000000 | E00/E06 | 17517 | 3.979% | 1.033% | 5.954% | 58.137% | 83.079% |
| 1000000 | E04/E10 | 10233 | 4.007% | 1.153% | 6.733% | 59.724% | 81.374% |
| 1000000 | E02/E08 | 10078 | 4.098% | 1.131% | 5.973% | 58.693% | 82.824% |
| 1000000 | all | 37828 | 4.018% | 1.092% | 6.170% | 58.719% | 82.550% |
| 2000000 | E00/E06 | 34052 | 3.647% | 0.969% | 8.208% | 61.732% | 78.967% |
| 2000000 | E04/E10 | 14880 | 3.770% | 0.921% | 7.003% | 59.883% | 81.304% |
| 2000000 | E02/E08 | 17014 | 3.668% | 0.999% | 8.146% | 61.776% | 79.041% |
| 2000000 | all | 65946 | 3.680% | 0.966% | 7.920% | 61.332% | 79.514% |

| E | OMC (window, lower, upper, misses, CC, wins) | W⁺/W⁻ | S / R / T | S ln(E)/W | H/Nᵧ | Nᵧ−Σ max |
|---:|---|---|---|---:|---:|---:|
| 10000 | 2450, 644, 551, 519, 1380, 125 | 67 / 58 | 6 / 3 / 2 | 0.442096 | 54.098% | 49 |
| 10002 | 2451, 644, 552, 453, 1446, 191 | 94 / 97 | 7 / 3 / 6 | 0.337559 | 52.661% | 79 |
| 10004 | 2451, 644, 552, 549, 1350, 95 | 44 / 51 | 3 / 1 / 1 | 0.290865 | 50.556% | 38 |
| 10006 | 2452, 645, 552, 554, 1346, 91 | 46 / 45 | 7 / 4 / 2 | 0.708534 | 59.140% | 30 |
| 10008 | 2452, 645, 552, 457, 1443, 188 | 99 / 89 | 7 / 7 / 7 | 0.342968 | 56.284% | 96 |
| 10010 | 2453, 645, 552, 459, 1442, 186 | 90 / 96 | 6 / 2 / 1 | 0.297140 | 44.828% | 112 |
| 60060 | 14892, 3195, 2798, 1647, 10447, 1548 | 776 / 772 | 91 / 31 / 73 | 0.646823 | 57.418% | 924 |
| 60062 | 14893, 3195, 2798, 2810, 9285, 385 | 182 / 203 | 21 / 8 / 17 | 0.600171 | 57.181% | 122 |
| 60064 | 14893, 3195, 2798, 2806, 9289, 389 | 204 / 185 | 28 / 10 / 15 | 0.792002 | 58.473% | 110 |
| 60066 | 14894, 3195, 2798, 2357, 9739, 838 | 436 / 402 | 41 / 20 / 33 | 0.538343 | 54.159% | 434 |
| 60068 | 14894, 3195, 2798, 2799, 9297, 396 | 185 / 211 | 20 / 10 / 19 | 0.555719 | 56.842% | 98 |
| 60070 | 14895, 3195, 2798, 2666, 9431, 529 | 262 / 267 | 27 / 17 / 23 | 0.561603 | 57.748% | 199 |
| 100000 | 24842, 5068, 4430, 4268, 16144, 800 | 405 / 395 | 48 / 18 / 31 | 0.690776 | 57.061% | 330 |
| 100002 | 24843, 5068, 4430, 3663, 16750, 1405 | 698 / 707 | 68 / 29 / 68 | 0.557210 | 57.521% | 746 |
| 100004 | 24843, 5068, 4430, 4450, 15963, 618 | 310 / 308 | 32 / 6 / 16 | 0.596141 | 52.389% | 255 |
| 100006 | 24844, 5068, 4431, 4446, 15967, 622 | 317 / 305 | 30 / 11 / 17 | 0.555289 | 53.007% | 224 |
| 100008 | 24844, 5068, 4431, 3875, 16538, 1193 | 606 / 587 | 53 / 21 / 51 | 0.511475 | 55.783% | 549 |
| 100010 | 24845, 5068, 4431, 4247, 16167, 821 | 415 / 406 | 37 / 13 / 31 | 0.518857 | 54.376% | 377 |
| 250000 | 62250, 11639, 10270, 9952, 42028, 1687 | 833 / 854 | 72 / 24 / 104 | 0.530470 | 59.312% | 685 |
| 250002 | 62251, 11639, 10270, 8712, 43269, 2927 | 1475 / 1452 | 145 / 48 / 135 | 0.615729 | 57.006% | 1602 |
| 250004 | 62251, 11639, 10271, 10353, 41627, 1286 | 648 / 638 | 55 / 17 / 79 | 0.531577 | 58.162% | 403 |
| 250006 | 62252, 11640, 10271, 10350, 41631, 1290 | 639 / 651 | 70 / 17 / 85 | 0.674455 | 59.331% | 403 |
| 250008 | 62252, 11640, 10270, 8813, 43169, 2827 | 1404 / 1423 | 142 / 44 / 170 | 0.624320 | 59.042% | 1415 |
| 250010 | 62253, 11640, 10270, 9879, 42104, 1761 | 857 / 904 | 92 / 29 / 99 | 0.649342 | 59.104% | 722 |
| 400000 | 99684, 17869, 15823, 15399, 68462, 2470 | 1237 / 1233 | 113 / 26 / 151 | 0.590126 | 59.461% | 1050 |
| 400002 | 99685, 17869, 15823, 14096, 69766, 3773 | 1870 / 1903 | 157 / 53 / 238 | 0.536755 | 58.906% | 1938 |
| 400004 | 99685, 17869, 15823, 15803, 68059, 2066 | 1026 / 1040 | 91 / 28 / 120 | 0.568165 | 58.937% | 805 |
| 400006 | 99686, 17870, 15823, 15974, 67889, 1896 | 931 / 965 | 89 / 23 / 115 | 0.605502 | 58.692% | 658 |
| 400008 | 99686, 17870, 15822, 13379, 70485, 4491 | 2223 / 2268 | 195 / 53 / 281 | 0.560087 | 59.114% | 2395 |
| 400010 | 99687, 17870, 15822, 14990, 68875, 2880 | 1412 / 1468 | 129 / 45 / 180 | 0.577779 | 59.718% | 1412 |
| 518400 | 129240, 22647, 20110, 16379, 92751, 6268 | 3125 / 3143 | 270 / 88 / 470 | 0.566815 | 60.915% | 3327 |
| 518402 | 129241, 22648, 20110, 20330, 88801, 2318 | 1154 / 1164 | 98 / 30 / 169 | 0.556313 | 60.945% | 781 |
| 518404 | 129241, 22648, 20109, 20126, 89006, 2522 | 1271 / 1251 | 108 / 31 / 131 | 0.563489 | 57.177% | 1067 |
| 518406 | 129242, 22648, 20109, 17044, 92089, 5604 | 2765 / 2839 | 253 / 92 / 413 | 0.594059 | 61.304% | 2860 |
| 518408 | 129242, 22648, 20109, 20023, 89110, 2625 | 1290 / 1335 | 116 / 31 / 154 | 0.581481 | 58.753% | 1135 |
| 518410 | 129243, 22648, 20109, 19493, 89641, 3155 | 1593 / 1562 | 145 / 36 / 198 | 0.604750 | 59.414% | 1411 |
| 1000000 | 249500, 41370, 36895, 35988, 176617, 5382 | 2699 / 2683 | 217 / 62 / 357 | 0.557036 | 59.656% | 2490 |
| 1000002 | 249501, 41370, 36895, 33203, 179403, 8167 | 4064 / 4103 | 329 / 94 / 571 | 0.556545 | 59.678% | 4286 |
| 1000004 | 249501, 41370, 36895, 37226, 175380, 4144 | 2053 / 2091 | 154 / 36 / 217 | 0.513414 | 56.873% | 1904 |
| 1000006 | 249502, 41370, 36895, 36519, 176088, 4851 | 2443 / 2408 | 193 / 56 / 332 | 0.549659 | 59.800% | 2167 |
| 1000008 | 249502, 41370, 36896, 32020, 180586, 9350 | 4662 / 4688 | 368 / 87 / 472 | 0.543755 | 56.765% | 5489 |
| 1000010 | 249503, 41370, 36896, 35436, 177171, 5934 | 2964 / 2970 | 259 / 78 / 385 | 0.603003 | 59.925% | 2928 |
| 2000000 | 499293, 78275, 70342, 68579, 360372, 9696 | 4829 / 4867 | 363 / 103 / 810 | 0.543177 | 62.224% | 4590 |
| 2000002 | 499294, 78275, 70343, 70962, 357989, 7313 | 3652 / 3661 | 277 / 80 / 558 | 0.549555 | 61.245% | 3111 |
| 2000004 | 499294, 78275, 70344, 63726, 365224, 14549 | 7162 / 7387 | 546 / 143 / 1232 | 0.544486 | 62.150% | 7633 |
| 2000006 | 499295, 78276, 70344, 70958, 357993, 7318 | 3656 / 3662 | 261 / 67 / 576 | 0.517458 | 61.176% | 3004 |
| 2000008 | 499295, 78276, 70343, 70709, 358243, 7567 | 3766 / 3801 | 284 / 57 / 484 | 0.544530 | 58.523% | 3487 |
| 2000010 | 499296, 78276, 70343, 58773, 370180, 19503 | 9718 / 9785 | 696 / 187 / 1563 | 0.517768 | 61.419% | 11353 |

### Shield exponent and its neighbor

Let qₑ be the first prime missing from E. The least prime factor of any composite mirror is ≤z<p and cannot divide E. Hence qₑʰ≥E implies Ω(u)<h on the unfiltered bank. The smallest such h can be computed by multiplying qₑ until the physical target is reached. At 510,510=17# the fourth power 19⁴=130,321 falls short and 19⁵=2,476,099 suffices. The exact exponent restriction permits four factors there. The receipt separately gives the largest physical multiplicity observed.

| E | First missing prime | Least h | qₑʰ | Raw max Ω | Nᵧ | H | H/Nᵧ | W | L₁ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 7 | 2 | 49 | 1 | 3 | 0 | 0.000% | 3 | 3 |
| 32 | 3 | 4 | 81 | 2 | 2 | 1 | 50.000% | 1 | 1 |
| 210 | 11 | 3 | 1331 | 2 | 21 | 5 | 23.810% | 17 | 16 |
| 212 | 3 | 5 | 243 | 4 | 7 | 2 | 28.571% | 5 | 5 |
| 2310 | 13 | 4 | 28561 | 3 | 176 | 78 | 44.318% | 107 | 98 |
| 2312 | 3 | 8 | 6561 | 6 | 53 | 24 | 45.283% | 31 | 29 |
| 30030 | 17 | 4 | 83521 | 3 | 1603 | 814 | 50.780% | 891 | 789 |
| 30032 | 3 | 10 | 59049 | 8 | 412 | 216 | 52.427% | 220 | 196 |
| 60060 | 17 | 4 | 83521 | 3 | 3006 | 1726 | 57.418% | 1548 | 1280 |
| 60062 | 3 | 11 | 177147 | 10 | 752 | 430 | 57.181% | 385 | 322 |
| 510510 | 19 | 5 | 2476099 | 4 | 19428 | 11946 | 61.489% | 9442 | 7482 |
| 510512 | 3 | 12 | 531441 | 11 | 4681 | 2875 | 61.419% | 2253 | 1806 |

## Legendre shell. A reversed Selberg sum on middle-prime triples

At every index N≥2 put L=N², H=2N, U=L+H, z=⌊√N⌋. Take y to be the first prime with y⁸≥(N+1)³ up to z, capping at z. A consists of products of three distinct primes in (y,z], each in increasing order. Write e₃=Σₐ1/a. For a physical copy L<am≤U the y-rough quotients count B₃, and the prime quotients count Q. Both counts retain multiplicity in the choice of a. The capped branch has A empty. The Run 29 and 31 spacing argument gives a>H on this carrier: in the uncapped nonempty branch the threshold already gives this for N≥256, and the smaller indices have no middle triple. Thus at most one quotient m=⌊U/a⌋ occurs for each a. Its physical test is U−ma<H. Also a≤z³ implies m>z on hits. The factorial phase [order, factor, wave, slot] in the receipt reconstructs this quotient by the #013 wave carry.

For a level D let S consist of the squarefree d≤D supported on primes ≤y, including 1. Define G=Σ_{d∈S}1/φ(d) and λₛ=μ(s)s/G times Σ_{r∈S:s∣r}1/φ(r). For y-rough m, Σ_{s∣m}λₛ=λ₁=1. Squaring gives a pointwise majorant. The union modulus h is the product of the primes in the union of the two masks. Write cₕ=Σ_{[s,t]=h}λₛλₜ. The divisor identity 1/[s,t]=Σ_{k∣s,k∣t}φ(k)/(st) and Möbius inversion give Σₕ cₕ/h=1/G. In fact the inner sum Σ_{s:k∣s}λₛ/s equals μ(k)/(Gφ(k)) on S. The bound |λₛ|≤1 follows by including in G every u·v with u∣s, (s,v)=1 and sv∈S. Their contributions total (s/φ(s))Σᵥ1/φ(v).

Define Aⱼ by its number j of factors above N⁷ᐟ¹⁶ and put eⱼ=Σ_{a∈Aⱼ}1/a. At h set Fⱼ(h)=Σₐ∈Aⱼ(⌊U/(ah)⌋−⌊L/(ah)⌋). This equals the sum over positive k≤capⱼ/h of the number of triples in (L/(hk),U/(hk)]. Here capⱼ is the largest integer strictly below N^((14−j)/16). Indeed two factors share a band with lower threshold t≤N⁷ᐟ¹⁶ and their product exceeds t(t+1). This absorbs the factor 1+2/N for N≥4. If j≥2 then √m<N³ᐟ⁸≤y, and a y-rough quotient is prime. Hence B₃=Q on LHH and HHH for every index.

Reversing these finite sums gives Q≤B₃≤S_D = H e₃/G + R, where R=Σₕ cₕ(ΣⱼFⱼ(h)−H e₃/h). Each shell and level below shows the signed R and four signed class contributions. The exact physical quotient-grouped absolute bound is B=Σₕ |cₕ|·|ΣⱼFⱼ(h)−H e₃/h|. Thus |R|≤B≤ΣⱼBⱼ≤|A|(Σₛ|λₛ|)². The last bound follows from the floor discrepancy of each individual interval being less than one in magnitude. For independent verification the JSON carries every Fⱼ(h) in the order of the chart union moduli, all integer weight numerators, denominators, rational eⱼ and the full exact rational bounds.

If D>y, including a prime between y and D in λ can make the square less than one on a y-rough quotient. For example y=2, D=3 and m=3 give full-support λ₃=−3/5 and square 4/25. The finite probe keeps the prescribed level and restricts its support. On D≤y this agrees with the full optimal chart.

| N | y | A by LLL / LLH / LHH / HHH | B₃ by class | Q by class | T−D_true |
|---:|---:|---|---|---|---:|
| 4,000 | 23 | 1 / 18 / 45 / 20 | 0 / 0 / 2 / 0 | 0 / 0 / 2 / 0 | 319 |
| 10,000 | 37 | 4 / 54 / 144 / 84 | 0 / 0 / 1 / 0 | 0 / 0 / 1 / 0 | 759 |
| 14,400 | 37 | 20 / 180 / 396 / 220 | 0 / 2 / 5 / 2 | 0 / 2 / 5 / 2 | 1,124 |
| 32,768 | 53 | 56 / 504 / 1224 / 816 | 5 / 8 / 4 / 6 | 1 / 8 / 4 / 6 | 2,284 |
| 48,925 | 59 | 220 / 1188 / 1836 / 816 | 7 / 18 / 7 / 1 | 3 / 12 / 7 / 1 | 3,237 |
| 50,000 | 59 | 286 / 1404 / 1989 / 816 | 10 / 12 / 18 / 2 | 10 / 12 / 18 / 2 | 3,265 |
| 65,536 | 67 | 220 / 1518 / 3036 / 1771 | 7 / 14 / 19 / 7 | 7 / 14 / 19 / 7 | 4,266 |
| 100,000 | 79 | 364 / 2639 / 5684 / 3654 | 10 / 16 / 28 / 6 | 10 / 16 / 28 / 6 | 6,247 |
| 161,615 | 97 | 680 / 5032 / 11322 / 7770 | 13 / 29 / 47 / 16 | 13 / 29 / 47 / 16 | 9,738 |
| 250,000 | 107 | 1540 / 10395 / 21780 / 14190 | 22 / 56 / 70 / 23 | 22 / 56 / 70 / 23 | 14,443 |
| 500,000 | 139 | 4060 / 26970 / 56730 / 37820 | 36 / 138 / 109 / 44 | 36 / 138 / 109 / 44 | 27,409 |
| 1,000,000 | 179 | 10660 / 70520 / 149855 / 102340 | 120 / 281 / 279 / 84 | 106 / 281 / 279 / 84 | 51,637 |

| N | D | Main M | Signed R | Absolute R / M | Signed R by class, LLL / LLH / LHH / HHH | Grouped B | Naive bound | (M+R)/(T−D_true) |
|---:|---:|---:|---:|---:|---|---:|---:|---:|
| 4,000 | 1 | 8.931 | -0.931 | 0.104 | -0.241 / -1.826 / +1.434 / -0.299 | 0.931 | 84 | 2.508% |
| 4,000 | 13 | 2.320 | +0.359 | 0.155 | -0.062 / -0.726 / +0.999 / +0.148 | 9.676 | 2668.6 | 0.840% |
| 4,000 | 19 | 2.097 | +0.377 | 0.180 | -0.056 / -0.663 / +1.360 / -0.264 | 11.669 | 4430.5 | 0.775% |
| 4,000 | 31 | 1.901 | +0.492 | 0.259 | -0.051 / -0.552 / +1.349 / -0.253 | 16.471 | 9824 | 0.750% |
| 4,000 | 53 | 1.748 | +0.384 | 0.220 | -0.047 / -0.552 / +1.168 / -0.186 | 20.146 | 19464 | 0.668% |
| 10,000 | 1 | 23.700 | +3.300 | 0.139 | +0.162 / +4.952 / +1.363 / -3.177 | 3.300 | 286 | 3.557% |
| 10,000 | 13 | 6.156 | -0.404 | 0.066 | +0.782 / +1.612 / -1.721 / -1.077 | 24.486 | 9085.8 | 0.758% |
| 10,000 | 19 | 5.564 | -1.524 | 0.274 | +0.367 / +0.473 / -1.382 / -0.980 | 29.958 | 15085 | 0.532% |
| 10,000 | 31 | 4.973 | -1.172 | 0.236 | +0.428 / +0.530 / -1.253 / -0.876 | 40.856 | 35279 | 0.501% |
| 10,000 | 53 | 4.553 | -2.225 | 0.489 | +0.079 / -0.391 / -1.110 / -0.802 | 46.547 | 69177 | 0.307% |
| 14,400 | 1 | 67.099 | +1.901 | 0.028 | +0.324 / -0.829 / +2.537 / -0.132 | 1.901 | 816 | 6.139% |
| 14,400 | 13 | 17.428 | -0.261 | 0.015 | -0.152 / -0.235 / +0.258 / -0.133 | 28.971 | 25923 | 1.527% |
| 14,400 | 19 | 15.752 | -1.163 | 0.074 | -0.442 / -1.267 / +0.551 / -0.005 | 38.195 | 43039 | 1.298% |
| 14,400 | 31 | 14.079 | -0.639 | 0.045 | -0.321 / -0.485 / -0.057 / +0.223 | 54.447 | 1.0065e+05 | 1.196% |
| 14,400 | 53 | 12.891 | -1.435 | 0.111 | -0.652 / -1.182 / -0.018 / +0.417 | 66.721 | 1.9737e+05 | 1.019% |
| 32,768 | 1 | 145.620 | +2.380 | 0.016 | +4.010 / -0.784 / -4.951 / +4.104 | 2.380 | 2600 | 6.480% |
| 32,768 | 13 | 37.824 | +8.838 | 0.234 | +4.169 / +4.558 / -1.811 / +1.923 | 41.141 | 82598 | 2.043% |
| 32,768 | 19 | 34.185 | +8.080 | 0.236 | +4.054 / +4.909 / -2.816 / +1.933 | 53.246 | 1.3713e+05 | 1.851% |
| 32,768 | 31 | 30.555 | +5.621 | 0.184 | +3.724 / +3.468 / -3.396 / +1.825 | 76.998 | 3.2071e+05 | 1.584% |
| 32,768 | 53 | 27.502 | +3.650 | 0.133 | +3.962 / +2.905 / -5.134 / +1.917 | 108.873 | 6.7211e+05 | 1.364% |
| 48,925 | 1 | 244.048 | +17.952 | 0.074 | +4.570 / +19.178 / -1.241 / -4.555 | 17.952 | 4060 | 8.094% |
| 48,925 | 13 | 63.389 | +10.673 | 0.168 | +4.778 / +10.263 / -1.961 / -2.407 | 75.731 | 1.2898e+05 | 2.288% |
| 48,925 | 19 | 57.292 | +10.241 | 0.179 | +4.954 / +10.240 / -3.250 / -1.704 | 96.300 | 2.1414e+05 | 2.086% |
| 48,925 | 31 | 51.207 | +6.084 | 0.119 | +4.142 / +7.552 / -3.731 / -1.880 | 131.395 | 5.0081e+05 | 1.770% |
| 48,925 | 53 | 46.091 | +5.737 | 0.124 | +2.801 / +7.852 / -2.902 / -2.014 | 175.598 | 1.0495e+06 | 1.601% |
| 50,000 | 1 | 263.578 | +6.422 | 0.024 | +4.448 / -8.770 / +12.512 / -1.767 | 6.422 | 4495 | 8.270% |
| 50,000 | 13 | 68.462 | +2.557 | 0.037 | +0.863 / -5.651 / +9.658 / -2.314 | 48.115 | 1.428e+05 | 2.175% |
| 50,000 | 19 | 61.877 | +2.537 | 0.041 | +2.028 / -6.118 / +8.482 / -1.854 | 65.653 | 2.3708e+05 | 1.973% |
| 50,000 | 31 | 55.305 | +3.980 | 0.072 | +1.740 / -5.114 / +8.482 / -1.129 | 97.659 | 5.5447e+05 | 1.816% |
| 50,000 | 53 | 49.780 | +5.482 | 0.110 | +2.530 / -3.561 / +7.357 / -0.844 | 139.251 | 1.162e+06 | 1.693% |
| 65,536 | 1 | 326.690 | +1.310 | 0.004 | +1.577 / -5.352 / +0.020 / +5.066 | 1.310 | 6545 | 7.689% |
| 65,536 | 13 | 84.855 | -4.070 | 0.048 | -0.085 / -6.323 / -0.389 / +2.727 | 84.606 | 2.0793e+05 | 1.894% |
| 65,536 | 19 | 76.693 | -3.021 | 0.039 | +0.762 / -4.216 / -1.255 / +1.688 | 105.902 | 3.4521e+05 | 1.727% |
| 65,536 | 31 | 68.547 | -3.098 | 0.045 | +0.798 / -4.411 / -1.734 / +2.250 | 146.200 | 8.0734e+05 | 1.534% |
| 65,536 | 53 | 61.699 | -0.641 | 0.010 | +1.181 / -3.224 / +0.104 / +1.298 | 199.875 | 1.6919e+06 | 1.431% |
| 100,000 | 1 | 498.649 | +29.351 | 0.059 | +9.924 / +1.016 / +13.018 / +5.392 | 29.351 | 12341 | 8.452% |
| 100,000 | 13 | 129.519 | +11.849 | 0.091 | +0.967 / +2.932 / +10.800 / -2.850 | 132.000 | 3.9206e+05 | 2.263% |
| 100,000 | 19 | 117.061 | +4.429 | 0.038 | +1.711 / +0.059 / +5.646 / -2.987 | 156.283 | 6.5091e+05 | 1.945% |
| 100,000 | 31 | 104.629 | +5.556 | 0.053 | +1.435 / +0.692 / +5.690 / -2.262 | 189.777 | 1.5223e+06 | 1.764% |
| 100,000 | 53 | 94.176 | -0.854 | 0.009 | +1.885 / -4.068 / +3.342 / -2.013 | 249.179 | 3.1902e+06 | 1.494% |
| 161,615 | 1 | 869.830 | -17.830 | 0.020 | +10.793 / -26.278 / -1.843 / -0.502 | 17.830 | 24804 | 8.749% |
| 161,615 | 13 | 225.930 | +3.152 | 0.014 | +6.638 / -7.912 / +8.216 / -3.790 | 107.012 | 7.8799e+05 | 2.352% |
| 161,615 | 19 | 204.199 | -10.924 | 0.053 | +3.889 / -11.448 / +0.506 / -3.870 | 138.156 | 1.3082e+06 | 1.985% |
| 161,615 | 31 | 182.512 | -4.300 | 0.024 | +5.638 / -7.885 / +1.146 / -3.199 | 196.167 | 3.0596e+06 | 1.830% |
| 161,615 | 53 | 164.278 | -4.015 | 0.024 | +4.841 / -9.361 / +2.056 / -1.551 | 276.655 | 6.4119e+06 | 1.646% |
| 250,000 | 1 | 1467.048 | +48.952 | 0.033 | +1.306 / +11.172 / +5.658 / +30.816 | 48.952 | 47905 | 10.496% |
| 250,000 | 13 | 381.052 | -1.246 | 0.003 | +7.170 / -9.229 / -1.419 / +2.233 | 241.870 | 1.5219e+06 | 2.630% |
| 250,000 | 19 | 344.400 | -5.685 | 0.017 | +6.244 / -12.828 / -1.096 / +1.995 | 283.725 | 2.5267e+06 | 2.345% |
| 250,000 | 31 | 307.822 | -1.730 | 0.006 | +6.591 / -11.049 / +0.063 / +2.665 | 346.190 | 5.9092e+06 | 2.119% |
| 250,000 | 53 | 277.069 | -4.128 | 0.015 | +4.579 / -11.894 / +1.992 / +1.196 | 441.223 | 1.2384e+07 | 1.890% |
| 500,000 | 1 | 3099.153 | +7.847 | 0.003 | -29.380 / +31.189 / +2.774 / +3.265 | 7.847 | 1.2558e+05 | 11.336% |
| 500,000 | 13 | 804.975 | -11.231 | 0.014 | -13.498 / +7.629 / -11.914 / +6.552 | 258.840 | 3.9895e+06 | 2.896% |
| 500,000 | 19 | 727.548 | -10.057 | 0.014 | -10.354 / +9.486 / -13.193 / +4.004 | 324.547 | 6.6235e+06 | 2.618% |
| 500,000 | 31 | 650.278 | -29.812 | 0.046 | -11.975 / +3.622 / -23.193 / +1.735 | 452.048 | 1.549e+07 | 2.264% |
| 500,000 | 53 | 585.312 | -21.474 | 0.037 | -11.319 / +7.892 / -20.233 / +2.186 | 595.291 | 3.2463e+07 | 2.057% |
| 1,000,000 | 1 | 6732.593 | -87.593 | 0.013 | +7.935 / -55.061 / -60.505 / +20.038 | 87.593 | 3.3338e+05 | 12.869% |
| 1,000,000 | 13 | 1748.725 | -3.480 | 0.002 | +20.671 / -21.264 / -10.706 / +7.819 | 456.302 | 1.0591e+07 | 3.380% |
| 1,000,000 | 19 | 1580.524 | -2.393 | 0.002 | +24.000 / -21.478 / -3.474 / -1.440 | 550.106 | 1.7583e+07 | 3.056% |
| 1,000,000 | 31 | 1412.662 | +5.786 | 0.004 | +18.546 / -13.750 / +3.925 / -2.935 | 699.542 | 4.1122e+07 | 2.747% |
| 1,000,000 | 53 | 1271.530 | +23.310 | 0.018 | +18.311 / -6.246 / +11.573 / -0.328 | 885.836 | 8.6179e+07 | 2.508% |

The signed remainder is positive in 31/60 cells. Main plus grouped bound fits the measured headroom in 60/60. The largest physical weighted upper/headroom is 12.869% at N=1,000,000, D=1. The separate N=48,925 control gives six LLH and four LLL aliases. Forward prime-source rank counts matched 16 class replays. Direct divisor squares matched 80 class/level replays. Run 30 covers 11 overlapping indices and Run 31 covers 6.

### What would prove a constant below 0.10

Choose D(N)=⌊(N+1)³ᐟ⁸⌋ on each uncapped stage. Then D≤y. For all N, G(D)≥Σ_{n≤D}1/n≥log(D+1) on the full chart. This follows by grouping integers by their radical, whose complete fiber has reciprocal mass 1/φ(r). In fact G(D)∼log D: g(n)=μ²(n)/φ(n) is the Dirichlet convolution of n↦1/n with b, where b(p)=1/[p(p−1)], b(p²)=−1/[p(p−1)] and the higher local coefficients vanish. The product for Σ|b(n)| converges and Σb(n)=1; dominated convergence in the harmonic sum proves the asymptotic. Mertens’ reciprocal-prime asymptotic and the prime number theorem for the location of y give Σ_{y<p≤z}1/p→log(4/3). Repeated factors have vanishing reciprocal mass, so e₃→log³(4/3)/6. Hence (H e₃/G)·log(N+1)/N→c₀=0.0211634211…. This replaces 16/3 only in the analytic main term. The five fixed test levels have a different asymptotic.

For a specific target c=0.099, the sufficient all-index inequality on the signed discrepancy is R(N,D(N))≤0.099 N/log(N+1)−2N e₃/G(D(N)) for every uncapped N. Equivalently one can prove limsup R·log(N+1)/N < 0.099−c₀≈0.07783658, give an effective transition index, and verify earlier indices separately. An asymptotic strict bound below 0.10 requires limsup of this normalized upper remainder below 0.10−c₀≈0.07883658. Negative R is favorable. The exact local zero-credit criterion still uses T−D_true; 0.689 N/log N is a modeled scale. For reference, 0.689/c₀≈32.56 and (16/3)/c₀≈252.0. A uniform lower bound for that actual margin, or a joint per-index comparison, is an additional condition for Legendre.


## Scientific gate register

A passing implementation audit certifies the arithmetic checks and reproducibility. The following entries record the outcomes of the mathematical proposals on their stated domains. An open all-index estimate is tagged separately in the receipt.

| Tested claim | Outcome |
|---|---|
| R32-POS-A1-ALL-MONIC-D-POSITIVE-ON-BASELINES | Pass |
| R32-GUARD-A1-BETA-TWO-LOG-ALL-62 | Fails stated test |
| R32-POS-A1-BETA-SIX-LOG-ALL-62 | Pass |
| R32-GUARD-A1-CONSTANT-SIXTH-REFERENCE-IS-FINITE-DEGREE-LOWER-BOUND | Fails stated test |
| R32-GUARD-A2-STRICT-LOGCONCAVITY-ALONE-FORCES-MONOTONICITY | Fails stated test |
| R32-POS-A2-BOTH-SYNTHETIC-COLUMNS-MONOTONE-THROUGH-10 | Pass |
| R32-GUARD-A2-ALL-THREE-ARITHMETIC-FAMILIES-HAVE-MONOTONE-COLUMNS | Fails stated test |
| R32-POS-B-FINITE-LADDER-STRICT-DEPTH-ONE | Pass |
| R32-POS-B-FINITE-LADDER-BELOW-65-PERCENT | Pass |
| R32-POS-B-FINITE-ALL-WINDOWS-BELOW-65-PERCENT | Pass |
| R32-POS-B-PHASE-BLIND-MAX-FLOOR-EVERY-LADDER | Pass |
| R32-GUARD-B-BALANCED-SEMIPRIME-FRACTION-MONOTONE-ALL-FAMILIES | Fails stated test |
| R32-GUARD-B-TRIPLE-FRACTION-MONOTONE-ALL-FAMILIES | Fails stated test |
| R32-GUARD-B-ALL-INDEX-SIXTYFIVE-CEILING-COMPATIBLE-WITH-DYADIC-AVERAGE | Fails stated test |
| R32-POS-C-ALL-WEIGHTED-UPPER-BELOW-MEASURED-HEADROOM | Pass |
| R32-GUARD-C-ALL-GROUPED-ABSOLUTE-ERROR-BELOW-MAIN | Fails stated test |
| R32-POS-C-ALL-SIGNED-UPPER-REMAINDERS-BELOW-MAIN | Pass |
| R32-GUARD-C-ALL-INDEX-REMAINDER-DISCHARGED | Open |

## Reproduction

Prospective seal `a4af7957952ff385efe459b71b9c290a067f30122c792bea0d40717376b90b2c`. Canonical results `117b5332ea6e81944ebdced757e8b5a26801e649e783d582b47355e74354ed29`. Full receipt `2367995e9f8e8fe0106fb91710fb05ef3b5d2f499f7e49052e18f8b46998e6b7`. [Run 32 manifest](MANIFEST_R32.md)
