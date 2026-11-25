# Pven ownership, prime heads, the times-two channel, and parity counts

## Source-grounded ownership

The user's description agrees with the native owned-channel definition. A Pven owner channel has its prime q as the head and contains the composite coordinates whose least prime factor is q. It must be distinguished from the raw q-divisibility ray, which also contains coordinates owned by earlier primes.

`PvenDomains.IsFirstOwner m q` requires q>=2, q|m, and no divisor j with 2<=j<q. The prime-free coordinate `unitYV4 m` is proved equal to `Nat.minFac m` for m>=2. `firstOwnerLayerFinset N q` is the finite owned channel, including its prime head.

`PvenChannelPartition.firstOwner_eq_seed_insert_composites`, for prime q<=N, states exactly:

    firstOwnerLayerFinset N q = insert q (disjointOwnedCompositePven N q).

The composite tail is defined by q<m and unitYV4(m)=q. `rawPven_partition` splits the raw multiple stream into the owned channel and its disjoint earlier-owner overlaps. This is an ownership partition, not a claim that every multiple of q belongs to q.

## Cofactor gate and first composite onset

`PvenFlickerFTDMBridge.chiLPF_pven_iff_prior_primorial_coset` proves, for prime q and k>=1:

    chiLPF(q*k,q)=1 iff Coprime(k, primorialUpTo(q-1)).

`PvenChannelPartition.gated_multiplier_iff` equivalently gives k=1 or q<=minFac(k). `firstOwner_eq_image` identifies the physical owned channel with the image k |-> q*k of these admissible multipliers.

The prime head is k=1. For a composite owned coordinate, `LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness` explicitly proves q<=k, q<=minFac(k), and q*q<=q*k. `early_multiple_owned_earlier` confirms that 2<=k<q belongs to an earlier channel. Thus the first composite in the q-owned channel is q^2, when it is inside the clip; all intermediate raw multiples are overlaps.

The FTDM endpoint uses exactly this square onset: `tdmSquareOnsetFactor q n` vanishes iff q*q<=n and n%q=0. The prime head n=q is preserved. The composite-only Pven partition is the appropriate object when subtracting composite losses; the full owner layer also contains the head and must not be substituted without that correction.

## Times two and odd channels

At q=2 the prior primorial is 1, so every positive multiplier passes the ownership gate. Consequently the full 2-owned channel is 2,4,6,8,...; its prime head is 2 and its composite tail is 4,6,8,... . Multiplication by two maps every positive input into this channel, and every input k>=2 into its composite tail. This is an exact specialization of the existing ownership theorem. No separately named times-two absorber declaration was located in the inspected compiled baseline.

For an odd prime q, the prior primorial contains 2. Its owned multipliers and physical owned coordinates are therefore odd. Even points in the raw q-ray are already owned by 2. The full-period theorem `count_owned_period` gives exactly phi(W) admissible multipliers per period W=primorialUpTo(q-1); partial clips require their actual endpoints.

The exact species data are still retained: `pven_progression_exact` states that the FTDM-promoted tuple and species equal the canonical tuple and species of q*k. `new_prime_progression`, specialized to q=2 and odd k, increases the singleton-prime register by one while preserving the other stated registers; an already even k uses the self-power escalation branch. Times-two ownership does not erase RSC factor data.

The separate square absorber in `ExSquareExCubeAbsorbers` is the reversible RSC map (R,S,C) |-> (R*C,S*C), with product (R*C)*(S*C)^2=R*S^2*C^3 and a gcd inverse. It should not be conflated with the parity/owner specialization at q=2.

## Exact finite counts

For N>=2, elementary counting on [2,N] gives:

| Population | Exact cardinality |
|---|---:|
| Full 2-owned channel | floor(N/2) |
| Even composite tail | floor(N/2)-1 |
| All composites | N-1-pi(N) |
| Odd composites | ceil(N/2)-pi(N) |

The even count is the even-address count minus the prime head 2. The total composite count subtracts pi(N) from the N-1 integers in [2,N]. These identities explain why “half the addresses are even” is useful while “exactly half the composites are even” is not generally a finite identity. At N=10 there are four even composites and one odd composite; at N=30 there are fourteen and five.

For an arbitrary nonempty positive interval [A,B], the even-address count is floor(B/2)-floor((A-1)/2). Subtract one exactly when 2 lies in the interval to obtain its even-composite count.

These arithmetic identities were derived directly and sanity-checked for every 2<=N<=1000; they were not added as new Lean lemmas in this source-inspection task. Results are in PvenParityFiniteCounts.json.

## Existing odd MUR carrier

`LPFownershipRules.midpointOddRadiusFinset M` is

    {R in range(M-2): (M-R)%2=1}.

For M>=3, `midpointOddRadiusFinset_card` proves its exact cardinality (M-1)/2. `mem_midpointOddRadiusFinset_bounds` proves both endpoints M-R and M+R are odd and at least three. This already removes the 2-owned channel. Applying a second factor of one half to losses on this carrier would count the same parity exclusion twice.

This radius carrier includes R=0 when M is odd, so a strict off-midpoint carrier must remove that point. Its cardinality is a count of odd candidate pairs, not a count of prime lower donors. A subsequent primality filter has its own exact count.

For an even target E and an odd prime donor a, E-a is also odd. In our compiled target-aware adapter, the same fact is expressed as the target-dividing-source rule: p=2 divides E but its seed is absent from the odd donor bank, so the entire proper source-2 donor row is empty. Remaining odd-owner counts still require the full ownership, placement, and overlap conditions.

## Audit and source receipt

PvenOwnershipParityAudit.lean imported the existing compiled native modules and audited four declarations: prime-head insertion, prior-primorial ownership gating, the proper-owner cofactor/square dichotomy, and the odd-radius cardinality. The audit passed with warnings treated as errors; all four depend only on propext, Classical.choice, and Quot.sound. No new lemma or native-source edit was made.

Observed source URLs, exact local paths, source hashes, and sizes are preserved in PvenOwnershipParitySources.json. Main sources:

- [PvenDomains](https://drive.google.com/file/d/1sDKIAcVY69RJq500niImQvmOF-4p33MU/view)
- [PvenDefinitions](https://drive.google.com/file/d/1Pz-g_jqQTad3Bw0JlpV6qKdrAR-og0Am/view)
- [PvenChannelPartition](https://drive.google.com/file/d/1It_fZNS_JZAD2cZxGZlHhW1KkYQfdKBj/view)
- [PvenFlickerFTDMBridge](https://drive.google.com/file/d/1Mp8LPfjoqJbOEYZZLh-PEMAsMm42Z4eX/view)
- [LPFownershipRules](https://drive.google.com/file/d/1m8UgnNCJBy2KKTC2EcDqY690ZooasG1v/view)
- [FTDMPrimeSourceGenerator](https://drive.google.com/file/d/1fe2onplei-Gk5oeHawa3f5KpSWiRH2CG/view)
- [ExSquareExCubeAbsorbers](https://drive.google.com/file/d/1RiOHeCeuwzp5OuFMRWs2Q7meWt276kkk/view)
