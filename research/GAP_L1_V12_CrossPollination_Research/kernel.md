# Current kernel and research evidence for GAP-L1

Inspected the supplied recent kernel's top-level [research/LegendreLMT folder](https://drive.google.com/drive/folders/1A0Q6xBjMp_5_jO1ZEF5py6PXe1j7so8i). The similarly named L1 in the older unconditional-theory tracker is a different construction. The relevant material for the late signed period bound is here.

| Source | What the source supplies |
| --- | --- |
| [FactorialPhase.md](https://docs.google.com/document/d/17j-y7JSIcRE1QiuYrGv8U3DBBHM0kcay/edit) | The canonical 30-crest has b1=b30=1, b2=b3=b5=−1, with all other coefficients zero. Factoring the signed factorial product gives log K=θ(U)−θ(L)+Σ_{j≥6} a_j(θ(U/j)−θ(L/j))+C. The note proves on paper that the absolute prime-power remainder is at most 2 floor(cuberoot U) log U, and that the absolute error in log K−2AN is at most 10(1+log U). |
| [PointwiseTail.md](https://docs.google.com/document/d/1I2CHPncmiVWhlK_XbRSazqgfThDPvEXd/edit) | Sawtooth cancellation at the two true floor endpoints, using the externally published partial dyadic reciprocal-prime estimate, reduces the medium-prime contribution to o(N) at β=9/8. It calls the pointwise late sign open. Its original stronger positive species margin has an additional signed-budget cost (2F+Q) log U. The weaker primality target in the user's statement has no such extra debit. |
| [CrestVariation.md](https://docs.google.com/document/d/1LlFXt6lW4PES8rkd9MXohCI0DnkT1IWJ/edit) | A rational minimum-energy crest on W=30030 gives a strict aggregate species margin in each sufficiently large block of indices [X,1.08X), hence at least one successful shell per block. Its growing finite Dirichlet inverse cancels a prescribed coefficient prefix with an explicit absolute mass bound. Controlling the maximum individual divisor in that construction does not verify that every support divisor divides one admissible small squarefree period. |
| [CofactorPhase.lean](https://drive.google.com/file/d/1Mzzi0ukDK1QVCchLt05OmsxiE6_LqswI/view) | Source declarations crest_jump_eq_pulses (line 13), clippedJumps_telescope (52), abs_clippedJumps_le_one (61), weighted_tail_bound (116), signed_residual_partition (132), crest_stationary_variation (149). These cover discrete signed accounting. |
| [ShellMargin.lean](https://drive.google.com/file/d/1FHcX_i45MLWKBvQtta8PbeHzj60aM4j-/view) | Source declarations margin_iff_species (28), prime_of_species_margin (36), crest_period (212), crest_values (220), large_square_phase_count (248). |
| [Research README](https://docs.google.com/document/d/1Z-McVgFnkMCc23TBMJ4_B_s-xMwLNeyg/edit) | Separates the formal discrete receivers from the written analytic results and finite numerical certificates. Reports warning-as-error builds, kernels replayed, and 78 public theorems audited across six local modules. These statuses were not independently replayed for this report. |
| [receipt_crest_energy.json](https://drive.google.com/file/d/1KRhMvKpST5XWO_-lYdMRfsw8IkRV0rkt/view) | The source's normalized intervals use ticks of 10⁻⁶. Its one_factor_source_split.above_N_9_over_8 per-bank statistic is measured after charge removal and one-factor selection. At finite N this is materially different from the literal raw sum below. The two coincide eventually in the late range under the source's cutoff analysis. |

## Exact cutoff, weights and benchmarks

The literal strict cutoff at β=9/8 is the integer test q⁸>N⁹. Per row m in (N²,N²+2N], the raw sum includes log q with coefficient a(m/q) for each prime q dividing m that passes this test and leaves j=m/q≥2. Since q>N, two distinct such factors cannot occur for integer m≤(N+1)²−1. The coefficient formula is 1−[2|j]−[3|j]−[5|j]+[30|j].

| N | Direct raw S₃₀(N)/N, rounded | Archived one-factor statistic, tick range |
| ---: | ---: | ---: |
| 394 | −0.066551739 | [−171656,−171655] |
| 1000 | −0.258561785 | [−361284,−361283] |
| 4000 | −0.005585837 | [−12603,−12602] |
| 14400 | −0.201390552 | [−201391,−201390] |
| 48925 | −0.127381622 | [−127382,−127381] |

The reported five negative raw values check. At N=26 the same exact late sum is log((41·53·97·101·103)/(47·59·71·113))=log(2192754743/22247779)>0. The N=1026 literal sum is also positive, S₃₀(1026)/1026≈0.012482324. Positive finite examples correct a universal sign claim and remain compatible with the target eventual strict upper bound.

The external analytic source is [Runbo Li, On some problems of primes with the floor function, equations (13) and (16)](https://arxiv.org/pdf/2308.16301). In the medium band, the first three powers after x≈N² and D≤N^β are at most 1/3+7β/12, 5β/6, and 2/3+2β/9. The fourth is controlled at the lower end of the dyadic range. For fixed β<8/7 all three are below one. This is a cutoff transfer, with the saving in the first term tending to zero as β rises to 8/7. It proves no saving on the late part. For a growing bank the accumulated error must also absorb the absolute coefficient mass and the range of the support. The source explicitly states its medium estimate for divisor size and coefficient mass N^{o(1)}; the condition on W alone does not impose a coefficient mass bound.

A quantitative transfer for almost every prescribed square shell appears in the companion exception note.
