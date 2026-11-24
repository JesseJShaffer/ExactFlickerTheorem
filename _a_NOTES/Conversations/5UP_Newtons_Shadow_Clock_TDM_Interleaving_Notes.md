# Newton's Shadow Clock — TDM interleaving

Date: 2026-11-23. J1 protected route. Read-only review of supplied ExactFlickerTheorem snapshot; no compilation or kernel edits. The snapshot's currentness is unverified.

## Source anchors inspected
- FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean: `chiLPF`, `TDMTimeSlot`, `directedGapPolynomial`, `tdm_lpf_zero_crosstalk`, `directedGapPolynomial_eval_one_add_terminal`.
- FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean: `prefixCosetOccupancyTensor`, `prefixCosetOccupancyTensor_nested_and_periodic`, `f13_distinct_prime_localized_depthBand_cross`.
- FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean: `stepTDMBurauState`, `coalesceAt`, `coalesceSchedule`, `primorialBurauStage_tower_and_cyclic_energy_laws`, `tdmCarry_chain_and_fibShell_shift`.
- October 25 TDM / Burau-inspired Prefix Wave Shear specification, and BurauPrefixTensor v4: preserve quotient carry, distinguish linear gap transformations from nonlinear strike unions.

## Exact derived timing law
For a fixed ordered lower bank a_i and E_t=E0+h*t, the raw upper prime-power pulse at (i,t) is [p^e | E0+h*t-a_i]. When gcd(h,p^e)=1 its phase is tau_i=h^{-1}(a_i-E0) mod p^e. Therefore tau_(i+1)-tau_i=h^{-1}(a_(i+1)-a_i) mod p^e. More generally simultaneous depth-e and depth-f hits of the same prime at (i,t),(j,u) imply p^min(e,f) divides h*(u-t)-(a_j-a_i). For raw divisibility with invertible h these are exact phase constraints; LPF ownership requires earlier-source absorption and composite onset as well. Preserve quotient carry and actual interval membership.

Within a P-ven x_i=p*m_i, v_p(x_i)=1+v_p(m_i). Shared factor depths of any prime r across m_i,m_(i+1) imply r^min(depths) divides their cofactor gap. On the full carrier, shared factor depths divide the physical gap. A rough square (root coprime to 6) occupies 1 mod 24, so two such squares cannot be separated by a distance not divisible by 24. These are necessary exclusions, not a complete species transition grammar.

## Ordered first-incidence deletion law
At wheel W, repeat the cyclic ordered survivor gap word q times, then remove exactly the positions divisible by next prime q, assuming q does not divide W. Each parent residue has exactly one deleted copy among q. Each maximal run of deleted consecutive parent slots merges the incident gaps into a single sum. A run of r deleted slots requires all r-1 internal gaps divisible by q. For odd slots, if the largest old gap is less than 2q, no consecutive deletions occur. Hence largest child gap <= 2 largest parent gap, with sharper bound from the actual adjacent gap sums. This concerns the modular survivor wheel, not exact prime gaps without a full proper-strike horizon. Respect prime-self exceptions and square-onset guards for physical primality. For bilateral fixed E, the new source removes up to two residue phases (one if q|E); the single-deletion run condition must be generalized to both residues.

## Small exact computational receipt
Directly enumerated the cyclic coprime wheel residues, replicated and deleted next-prime copies. Verified cardinality (q-1)*parent_card, total gap span W*q, and maximum gap <= (longest deleted run+1)*old maximum.

| W | q | Parent slots | Old max gap | Longest deleted run | New max gap | New W |
|---:|---:|---:|---:|---:|---:|---:|
|6|5|2|4|1|6|30|
|30|7|8|6|1|10|210|
|210|11|48|10|1|14|2310|
|2310|13|480|14|1|22|30030|
|30030|17|5760|22|1|26|510510|

No large Goldbach sweep was performed.

## Proposed stronger J1 capacity certificate
For each lower-bank position and candidate external owner p, retain the set of permissible lag indices: a congruence (or empty/all, depending on gcd) intersected with the square-onset and clip interval. Exact owner masks also subtract earlier strikes. For a safe relaxation raw guarded hits suffice. For adjacent positions, test joint feasibility at the same lag by CRT and interval membership. An edge exists only if a common lag survives the tests. A full obstruction gives a path of owner labels through this compatibility graph. For a disjoint tile, compute a maximum blocked count using the relaxed path problem with a clear/unassigned state. Its value upper bounds the true simultaneous obstruction count. Summing tile caps and taking the minimum with existing valid capacities preserves validity. Pairwise consistency does not imply a common lag for all vertices; retain congruence intersections for longer stencils if affordable. No claim yet that this yields a positive margin for a symbolic J1 window. Do not subtract raw collision credit from the disjoint LPF partition a second time.

## Status
Derived timing and coalescence laws are exact arithmetic. The small wheel audit passed. The neighbor-stencil capacity improvement is proposed, not benchmarked. The next target is a strict clipped-carrier bound, not an additional exhaustive Goldbach check. Use the existing six-cardinality conservation and do not replace the protected stepwise J1 formulas or introduce survival hypotheses.
