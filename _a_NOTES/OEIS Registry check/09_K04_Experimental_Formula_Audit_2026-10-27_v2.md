# 5UP OEIS Registry — K04 Experimental Formula Audit

2026-10-27 · Version 2 — source-scope corrections · F0130–F0179

Experimental source root: https://drive.google.com/drive/folders/1fMAH8mAjvREWQ0LAg7eEb2sjBHnaMIUW

Audited 95 nonzero experiment .lean files; extracted 1229 syntactic declarations. No new Lean build. K03 holds immutable source SHA256 and the archived build provenance.

## Formula crosswalk

### F0130 — Active obstruction alphabet
**Source:** `Step40_ActiveObstructionAlphabetAndMidpointRadiusRules_v1.lean` · `activeObstructionAlphabet` · line(s) 54
**Statement:** T_E(M)={prime q≤floor(sqrt(M-1)):q∤2M}.
**Scope:** No universal positive coverage implied.
**OEIS classification:** `PARAMETERIZED_NO_DIRECT`

### F0131 — Upper-prime quotient-one candidates
**Source:** `Step40_ActiveObstructionAlphabetAndMidpointRadiusRules_v1.lean` · `upperPrimeCandidates` · line(s) 59
**Statement:** Q_E(M)={prime p:M+1≤p≤2M-3}; cardinal π(2M-3)-π(M) for M≥3.
**Scope:** M=3 Q_E empty; upper p excludes diagonal.
**OEIS classification:** `OEIS_TRANSFORM` · A000720

### F0132 — Exact clipped strike covering
**Source:** `Step40_ActiveObstructionAlphabetAndMidpointRadiusRules_v1.lean` · `quotient_one_active_obstruction_coverage` · line(s) 126
**Statement:** For p∈Q_E, nonprime(2M-p) iff p belongs to union_{q∈T_E} B_q(M) with q²≤2M-p.
**Scope:** Exact proper-strike clipping and q∤2M.
**OEIS classification:** `SOURCE_EXACT`

### F0133 — First LPF owner partition
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `bad_upper_eq_union_and_owned_partition` · line(s) 62
**Statement:** BadUpper(M)=disjoint union_{q∈T_E(M)} OwnedBadUpper(M,q); card BadUpper=Σ_q card OwnedBadUpper.
**Scope:** Owner is minFac(2M-p); distinct from raw strike classes.
**OEIS classification:** `SOURCE_EXACT`

### F0134 — Owned exact species triple
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `square_mixed_higher_partition` · line(s) 174
**Statement:** Each LPF-owned bad upper class splits into prime-square, mixed-semiprime, higher-composite species.
**Scope:** Disjoint on the owned class; square diagonal retained.
**OEIS classification:** `SOURCE_EXACT`

### F0135 — Clipped congruence floor count
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `clipped_residue_class_floor_count` · line(s) 272
**Statement:** card{r∈[a,b]:r mod P=c}=floor((b-c)/P)-floor((a-1-c)/P).
**Scope:** P>0,c<P,c<a,a≤b+1.
**OEIS classification:** `PARAMETERIZED_EXACT`

### F0136 — Finite safe-residue wave clip
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `clipped_safe_window_count` · line(s) 330
**Statement:** card{r∈[a,b]:r mod(2W)∈S}=Σ_{c∈S}[floor((b-c)/(2W))-floor((a-1-c)/(2W))].
**Scope:** W>0, every c<2W and c<a, a≤b+1.
**OEIS classification:** `PARAMETERIZED_EXACT`

### F0137 — Prefix strike lock and mirrored borrow
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `prefix_locked_and_reflected_wave_borrow` · line(s) 364
**Statement:** If q|A then q|(jA+u) iff q|u; for n=jA+u≤E, E/q=n/q+(E-n)/q+((n mod q+(E-n) mod q)/q), E mod q=(n mod q+(E-n) mod q) mod q.
**Scope:** q>0 and n≤E; exact quotient carry.
**OEIS classification:** `SOURCE_EXACT`

### F0138 — Quotient-one radius bijection
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `quotient_one_upper_prime_radius_carrier_bijection` · line(s) 393
**Statement:** Map p↦p-M sends upper-prime Goldbach winners bijectively to positive distinct radii r∈[1,M-3].
**Scope:** Diagonal r=0 excluded; M=3 distinct carrier empty.
**OEIS classification:** `ALIAS_TRANSFORM` · A045917

### F0139 — Empty active alphabet branch
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `empty_active_owner_requires_upper_candidate` · line(s) 427
**Statement:** If T_E(M)=empty and Q_E(M) nonempty, there is a positive distinct radius witness; at M=3 Q_E=empty but 3∈goldbachSet(3).
**Scope:** Explicit nonempty Q_E premise and E=6 diagonal.
**OEIS classification:** `CONDITIONAL`

### F0140 — First-owner lower fiber injection
**Source:** `Step41_QuotientOneFirstOwnerCardinalBridge_v1.lean` · `firstOwnerBadClass_card_le_lowerFirstOwnerFiber_card` · line(s) 142
**Statement:** For each q, card firstOwnerBadClass(M,q)≤card lowerFirstOwnerFiber(M,q) via p↦p-M.
**Scope:** Injection cross-carrier, not equality.
**OEIS classification:** `SOURCE_BOUND`

### F0141 — Upper obstruction versus lower strike count
**Source:** `Step41_QuotientOneFirstOwnerCardinalBridge_v1.lean` · `quotient_one_obstruction_le_lowerStrikeSet_and_cardinal_bounds` · line(s) 211
**Statement:** card UpperObstructed≤card LowerStrikeSet; card Q_E - card LowerStrikeSet ≤ card GoldbachWinners; optional W-sieved bounds.
**Scope:** W>0 and W|M for cardinal/rough-fiber upper bounds; subtraction Nat.
**OEIS classification:** `SOURCE_BOUND`

### F0142 — Active square-divisor strike criterion
**Source:** `Step40_ActiveObstructionAlphabetAndMidpointRadiusRules_v1.lean` · `prime_power_strike_coincidence_iff` · line(s) 322
**Statement:** Prime-power strike coincidence on mirrored endpoints as expressed by source exact modular criterion.
**Scope:** Keep source side conditions for M,r,q,a; no direct scalar series.
**OEIS classification:** `SOURCE_PREDICATE`

### F0143 — Sqrt-bound primality test
**Source:** `Step35_PrimePulsePrefixWaveFlickerAndPositiveSignature_v1.lean` · `prime_signature_iff_prime` · line(s) 215
**Statement:** For m≥2, Prime(m) iff m mod q≠0 for each prime q≤floor sqrt(m).
**Scope:** Classic sieve test; includes squares on boundary.
**OEIS classification:** `OEIS_COMPONENT` · A010051

### F0144 — Modular shear composition
**Source:** `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean` · `modularShear_compose` · line(s) 85
**Statement:** modularShear_m(modularShear_m(qr,h),k)=modularShear_m(qr,h+k).
**Scope:** m>0; quotient-remainder Euclidean displacement, exact source.
**OEIS classification:** `SOURCE_OPERATOR`

### F0145 — Weighted cyclic operator full turn
**Source:** `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean` · `weightedCyclicOperator_full_turn` · line(s) 155
**Statement:** m-step monomial phase operator completes a full slot turn and advances its weight exponent as in source.
**Scope:** m>0, normalized phase assumptions from theorem.
**OEIS classification:** `SOURCE_OPERATOR`

### F0146 — TDM full phase cycle and paired prefix
**Source:** `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean` · `prefix_wave_shift_invariant; nextPrimePairedPrefix_cycle` · line(s) 186, 198
**Statement:** A source wave address has invariant residue modulo prefix W when prime p|W; next-prime relative slots obey a periodic phase.
**Scope:** Exact divisibility hypotheses; not universal survivor count.
**OEIS classification:** `SOURCE_PERIOD`

### F0147 — Laurent reverse shear inverse
**Source:** `Step36_SignedLaurentShearAndTDMChannelBraid_v1.lean` · `modularShear_reverseModularShear_inverse` · line(s) 71
**Statement:** Reverse modular shear inverts forward modular shear under bounded offsets.
**Scope:** Modulus m>0 and valid quotient-remainder state; source hypotheses retained.
**OEIS classification:** `SOURCE_OPERATOR`

### F0148 — Two-variable channel braid
**Source:** `Step36_SignedLaurentShearAndTDMChannelBraid_v1.lean` · `advanceWaveSets_full_slot_and_q_cycle_invariance` · line(s) 155
**Statement:** Two-variable wave monomial advances preserve full-slot and q-cycle invariants under source divisibility conditions.
**Scope:** Symbolic operator identity, not a prime-gap survival theorem.
**OEIS classification:** `SOURCE_OPERATOR`

### F0149 — Burau local span and braid relation
**Source:** `BurauBraidGapInterleaving_v1.lean` · `burauLocal3_span_invariant; burau_yang_baxter_braid_relation` · line(s) 37, 118
**Statement:** Local Burau-inspired 3-gap operator preserves sum of gaps, and generators satisfy the source braid relation.
**Scope:** Commutative ring symbolic operators; not a theorem about all arithmetic prime gaps.
**OEIS classification:** `SOURCE_OPERATOR`

### F0150 — Adjacent-wave survivor net drift
**Source:** `Step35_PrimePulsePrefixWaveFlickerAndPositiveSignature_v1.lean` · `wave_adjacent_flicker_exact` · line(s) 245
**Statement:** K_next.card+loss.card=K_old.card+gain.card; symmetric difference=gain+loss; survivor+complement=full prefix slots.
**Scope:** K_old,K_next ⊆ fixed finite U_A.
**OEIS classification:** `SOURCE_EXACT`

### F0151 — Prime wave parity channel slot count
**Source:** `TDMWaveGeneratorAndTriangleGeometry_v1.lean` · `card_filter_slot_mod_eq; channel_slot_count` · line(s) 172, 56
**Statement:** Number of k≥0 with k·p+c below phase horizon N equals channel_slot_count(N,p,c) under the exact source bounds.
**Scope:** p>0, c in residue interval; parameterized quotient count.
**OEIS classification:** `PARAMETERIZED_EXACT`

### F0152 — Mirrored complementary quotient carry
**Source:** `TDMWaveGeneratorAndTriangleGeometry_v1.lean` · `complementary_qr_carry_identity` · line(s) 222
**Statement:** For P1+P2=E, E/q = P1/q+P2/q+(P1 mod q+P2 mod q)/q; E mod q=(P1 mod q+P2 mod q) mod q.
**Scope:** q>0, exact even complement.
**OEIS classification:** `SOURCE_EXACT`

### F0153 — Reciprocal quotient carry
**Source:** `Step37_G4ExactReciprocalCarryAndP03ITransfer_v1.lean` · `g4_1_universal_reciprocal_carry_classification` · line(s) 51
**Statement:** Classifies reciprocalCarry(N,d) under exact Euclidean division and residue conditions.
**Scope:** Inspect N,d denominator corner cases; no standalone OEIS.
**OEIS classification:** `SOURCE_PREDICATE`

### F0154 — Rational P03I boundary transfer
**Source:** `Step37_G4ExactReciprocalCarryAndP03ITransfer_v1.lean` · `g4_3_native_p03i_rational_quotient_transfer_identity` · line(s) 149
**Statement:** Identity between rational quotient-step, remainder-boundary, and weighted boundary terms.
**Scope:** Native rational equality; sign certificate separate.
**OEIS classification:** `SOURCE_EXACT`

### F0155 — First-survivor polynomial partition
**Source:** `Step38_MasterWaveOwnerTelescopeAndSpeciesGenerator_v1.lean` · `physical_first_owner_partition; firstSurvivorSelector_mul_eq_zero_of_lt` · line(s) 76, 49
**Statement:** First survivor selector isolates first active strike and partitions physical sources under source finite selection rules.
**Scope:** Symbolic commutative-ring exact selector.
**OEIS classification:** `SOURCE_EXACT`

### F0156 — Fixed GPF shell profile
**Source:** `Step38_MasterWaveOwnerTelescopeAndSpeciesGenerator_v1.lean` · `fixedGPFShellCount` · line(s) 184
**Statement:** D_g=choose(m0,k-1)·(k! / Π_j roleMults[j]!), using Nat division.
**Scope:** Multiset role pattern denominator must divide factorial for combinatorial interpretation.
**OEIS classification:** `ALIAS_COMPONENT` · A007318, A000142

### F0157 — Finite Euler shell increment
**Source:** `Step38_MasterWaveOwnerTelescopeAndSpeciesGenerator_v1.lean` · `finite_gpf_euler_step_cleared` · line(s) 191
**Statement:** If (1-z_q)G_q=G_p then (1-z_q)(G_q-G_p)=z_q G_p.
**Scope:** Commutative ring; assumed Euler step, not analytic continuation theorem.
**OEIS classification:** `CONDITIONAL_ALGEBRA`

### F0158 — Factorial adjacent-wave raw strike variation
**Source:** `Step38_MasterWaveOwnerTelescopeAndSpeciesGenerator_v1.lean` · `factorial_lift_single_raw_prime_variation_bound` · line(s) 208
**Statement:** If each per-slot strike count in two waves is in [Γ/r,Γ/r+1], then each total ≤ the other+|U_W|.
**Scope:** Raw count variation; no independent per-slot majorant proof. |U_W|=φ(W) only when U_W is a full reduced residue system.
**OEIS classification:** `CONDITIONAL_BOUND` · A000010

### F0159 — Upper first-owner partition and exact mass
**Source:** `Step39_G5SameCarrierOverlapAndMasterKernelConsumer_v1.lean` · `upperStrikeSet_eq_biUnion_and_card_eq_sum` · line(s) 67
**Statement:** UpperStrikeSet=disjoint union over active coprime primes of upperFirstOwnerFiber; cardinal=sum of owner cardinalities.
**Scope:** Finite primitive radius carrier.
**OEIS classification:** `SOURCE_EXACT`

### F0160 — Cross-owner overlap diagonal vanishes
**Source:** `Step39_G5SameCarrierOverlapAndMasterKernelConsumer_v1.lean` · `crossOwnerOverlapCell_diag_eq_empty` · line(s) 103
**Statement:** LowerOwnerFiber(M,p)∩UpperOwnerFiber(M,p)=empty for active prime p coprime to M.
**Scope:** Different owner off-diagonal overlaps remain.
**OEIS classification:** `SOURCE_EXACT`

### F0161 — Midpoint divisor nonstrike
**Source:** `Step26_TrackA_Q01_Class420kCofactorStrideSandwich_v1.lean` · `midpoint_divisor_no_strike_on_primitiveCarrier` · line(s) 187
**Statement:** If 1<p, p|M and r primitive (gcd(M,r)=1), then p∤M-r and p∤M+r.
**Scope:** Applies to Class420k base primes; proper strike includes divisibility.
**OEIS classification:** `SOURCE_EXACT`

### F0162 — Class420k screened sandwich
**Source:** `Step26_TrackA_Q01_Class420kCofactorStrideSandwich_v1.lean` · `class420k_goldbach_and_u14_of_screened_sandwich` · line(s) 222
**Statement:** If Hbc≤U_420k and U_420k+1≤screenedCarrierLowerBound uniformly on Class420k, class-wide Goldbach and U14 follow.
**Scope:** Requires declared upper and strict sandwich hypotheses, not global closure.
**OEIS classification:** `CONDITIONAL_CLOSURE`

### F0163 — Primorial radius and gcd
**Source:** `Step28_TrackA_Q01_PrimorialLockPositiveMargin_v1.lean` · `compPrimorialRadius_coprime_midpoint; compPrimorialRadius_opposite_parity` · line(s) 100, 110
**Statement:** Product of primes up to cutoff z not dividing M gives radius coprime to M and parity opposite to M for z≥2.
**Scope:** Coprime primorial radius is a filtered prime subproduct dividing A034386(z); equality only if gcd(M, A034386(z))=1. Radius may exceed physical interval; additionally r+3≤M is needed.
**OEIS classification:** `FILTERED_PRIMORIAL_COMPONENT` · A034386

### F0164 — Route A positive class margin
**Source:** `Step28_TrackA_Q01_PrimorialLockPositiveMargin_v1.lean` · `primorialLockedRouteAClass_margin_A` · line(s) 242
**Statement:** RouteA class: prime M or composite M≥4 with feasible compPrimorialRadius and sub-square activation or screened single-square condition ⇒ Hbc+1≤Kb for composite M.
**Scope:** Class-specific arithmetic predicates; not all M.
**OEIS classification:** `CLASS_THEOREM`

### F0165 — Route B witnessed prime pair
**Source:** `Step28_TrackA_Q01_PrimorialLockPositiveMargin_v1.lean` · `compPrimorialRadius_upper_mem_concreteGdistinct_and_routeB_margin` · line(s) 305
**Statement:** If z≥sqrt M, radius physical, and no upper divisors q in (z,sqrt(M+r)], both M±r prime, so positive distinct radius and catalog-credit balance.
**Scope:** Nontrivial upper-band hypothesis, not omitted.
**OEIS classification:** `CLASS_THEOREM`

### F0166 — Primorial locked Route B class U14
**Source:** `Step28_TrackA_Q01_PrimorialLockPositiveMargin_v1.lean` · `primorialLockedRouteBClass_goldbach_and_u14` · line(s) 363
**Statement:** For M in explicit RouteBClass, Goldbach witnesses and coefficient>0, then U14 strict via supplied coefficient equality and U14 iff.
**Scope:** Requires h_coeff_eq and h_u14_iff; class predicate not universal.
**OEIS classification:** `CLASS_THEOREM`

### F0167 — Class420k active screened carrier
**Source:** `Step26_TrackA_Q01_Class420kCofactorStrideSandwich_v1.lean` · `screenedCarrierLowerBound_le_concreteKb_card` · line(s) 121
**Statement:** screenedCarrierLowerBound(M,c) ≤ card concreteKb(M) with declared primitive carrier and strike-set subtraction.
**Scope:** Native cardinal capacity lower bound; screen cutoff param c.
**OEIS classification:** `SOURCE_BOUND`

### F0168 — Primorial transported root reconstruction
**Source:** `Step24_PrimorialTransportFlickerPhaseBridge_v1.lean` · `primorial_transport_flicker_root_reconstruction` · line(s) 76
**Statement:** Lower and upper flicker roots obey source algebraic reconstruction identities under primorial transport.
**Scope:** Exact commutative ring identity, mathematical prime survival not established by algebraic transport alone.
**OEIS classification:** `SOURCE_OPERATOR`

### F0169 — Square-root prime-bound two endpoints
**Source:** `Step33_RadiusWaveCayleyESR6Integration_v1.lean` · `proper_complementary_strike_residue_iff` · line(s) 118
**Statement:** Complementary modular proper-strike iff combines q|M±r and square horizon with mirrored residues.
**Scope:** Radius r≤M; preserve full q² horizon.
**OEIS classification:** `SOURCE_PREDICATE`

### F0170 — Unit-ray pair stage periodicity
**Source:** `PrefixWaveAndSegmentGenerator.lean` · `next_prime_cycle_wave_periodicity; next_prime_multi_cycle_wave_periodicity` · line(s) 253, 264
**Statement:** Next-prime divisibility pulse recurs at X+q and X+kq; named source theorem establishes period q and multiples, without claiming the minimal period.
**Scope:** Source period q is exact; any shorter minimal period requires a separately proved statement. Residue periodicity is not witness survival.
**OEIS classification:** `SOURCE_PERIOD`

### F0171 — Phase-trimmed wheel local residue count
**Source:** `Step21_PhaseTrimmedWheelProportionality_v1.lean` · `phaseTrimmedSemiprimeResidues_card_of_dvd; phaseTrimmedSemiprimeResidues_card_of_not_dvd` · line(s) 92, 107
**Statement:** Local trim cardinal of nonzero prime residue classes depends on whether screen prime divides 2M.
**Scope:** Conditional divisibility cases; inspect input p0 primality before totient match.
**OEIS classification:** `PARAMETERIZED_EXACT` · A000010

### F0172 — Square/prime-square generating step
**Source:** `PrimeSquareGeneratingFunction_SQA.lean` · `sqa_prime_step_recurrence; complex_prime_sum_sq_splits_into_sqa_and_pairs` · line(s) 43, 124
**Statement:** SQA prefix sum at added prime increases by its square-phase term; square of prime sum splits diagonal prime squares and ordered cross terms.
**Scope:** Algebraic generating identity, not independent prime sequence.
**OEIS classification:** `SOURCE_GENERATING`

### F0173 — Arithmetic prime survivor pulse
**Source:** `ArithmeticPulsePrimeSquareGenerator.lean` · `bPulse_eq_one_iff_dvd; survivorFinset_eq_one_iff` · line(s) 363, 379
**Statement:** Pulse =1 iff a divisor strikes; product survivor indicator =1 iff no listed primes divide target under positivity conditions.
**Scope:** Avoid decide and overclaiming primality without complete sqrt prime screen.
**OEIS classification:** `SOURCE_PULSE`

### F0174 — Exact LPF/GPF matrix Fubini
**Source:** `ExactLPFGPFMatrixLedger.lean` · `lpf_gpf_matrix_fubini_conservation` · line(s) 113
**Statement:** Double sum over LPF and GPF joint owner shells equals each row/column sum under total owner coverage.
**Scope:** Finite supplier sets and filters; not independent integer sequence.
**OEIS classification:** `SOURCE_MATRIX`

### F0175 — 14-species global factorization
**Source:** `ExactSpeciesGlobalFactorization.lean` · `master_fourteen_species_partition; euler_product_H_PQC_eq_H_P_mul_H_Q` · line(s) 118, 159
**Statement:** Algebraic exact 14-species decomposition and cleared Euler-product relation from specified components.
**Scope:** Formal polynomial ring identities; separate numerical matching.
**OEIS classification:** `SOURCE_GENERATING`

### F0176 — SQC valuation-layer telescope
**Source:** `Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean` · `b02_window_power_termination_and_telescoping` · line(s) 97
**Statement:** Bounded power-divisible offsets eventually vanish and layer contributions telescope by exact valuation.
**Scope:** Window, r>1, finite exponent cutoff/source premises retained.
**OEIS classification:** `SOURCE_TELESCOPE`

### F0177 — Radius/first-owner cardinal group bound
**Source:** `Step31_StructuredCardinalGroupAndBurauSpeciesLimits_v1.lean` · `cardinalGroupCarrierLowerBound_le_concreteKb_card` · line(s) 425
**Statement:** Finite cardinal-group unit ray lower bound for physical radius candidate cardinality, under W positive/divisor hypotheses.
**Scope:** Does not independently show lower bound>0.
**OEIS classification:** `SOURCE_BOUND`

### F0178 — Restricted SQA/PB source classification
**Source:** `Step32_FullScreenExactIdentityAndAngularShearCardinalSynthesis_v1.lean` · `restrictedHbc_eq_sqa_union_pb` · line(s) 136
**Statement:** Restricted physical obstruction catalog decomposes into SQA and PB classes; source has bounded window and screen cutoff.
**Scope:** M≥4 and explicit window; no universal positive margin.
**OEIS classification:** `SOURCE_PARTITION`

### F0179 — Original finite angular/phase clipped wave
**Source:** `Step42_QuotientOneSpeciesPartitionAndClippedCRTWave_v1.lean` · `handoff_e94_e210_e330_bad_complement_species_records_rfl` · line(s) 471
**Statement:** Executable finite bad complement species records at E=94,210,330 checked by kernel computation (rfl).
**Scope:** Finite fixtures, not infinite OEIS identification.
**OEIS classification:** `FINITE_CERTIFICATE`

## Boundaries
The named Route A/Route B and Class420k cases have explicit class definitions and conditional inputs; none is a globally quantified strict-margin theorem.
The experimental TrackA_ESRHNativeGoldbachBridge imports nonlocal primary-kernel dependencies, including a zero-byte local square-band placeholder (K03 source manifest); K04 source identities are not a new kernel build.
Component matches verified: A000720 prime counts, A000010 totient, A002110 first-indexed primorial, A000142 factorial, A007318 binomial. Mapping to parameter families always retains indexing and physical restrictions.

## Next checkpoint
K04 complete if all declaration matches resolved; next R01 MathReviewQuestions research folder. First free formula ID F0180. Preserve original kernel files read-only; version Google Drive coordination artifacts.
## Version 2 corrections
F0163 filtered radius product is not an unconditional A034386 equality. F0170 source period is q and kq; no minimal-period conclusion is attributed to that theorem.
