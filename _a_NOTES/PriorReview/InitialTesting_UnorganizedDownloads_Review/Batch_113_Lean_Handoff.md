# Batch 113 — V71 Physical-Cofactor and CRT Lean Handoff

**Source-policy:** New staged files only. Reuse accepted V71 C5 inverse/resonance, C6 exact interval transport, C7 physical species intervals. The latest ledger V71 C8 cofactor/countercase module is SOURCE PREPARED pending host audit. Preserve V70 installed parent, all previously accepted module digests, the original 56+6 proposal register and source routing.

**Definitions:** E=2*M≥6; z=ceil cuberoot E, H=floor sqrt(E−3), tailQ={q prime | z<q≤H}; u† requires tailQ.nonempty. `residualTriple E u w`: q,s tail primes, q<r≤H, r odd, b=E−qr>0, s∣b, b/s>H, gcd(r,P_u)=gcd(b,P_w)=1 and prime r for q=s or s∣E. `physicalKey=min(q*r,E−q*r)`. `sharedShort`: physical fiber with two long s values and same short q. Define `externalSharedShort` by q≠s₁ ∧ q≠s₂; `resonantSharedShort` by q=s₁ ∨ q=s₂. Source formalizations can count `Finset`s without unsafe divisions by carrying positivity/dvd proofs.

## Ordered theorem targets

| Stage | Candidate Lean name | Content | Native bridge |
|---:|---|---|---|
| 1 | `b113_collapse_owner_spectrum` | u≥u† -> fibers have m∈{0,1,2} | B112 C/BC |
| 2 | `b113_shared_short_factorization` | b=n*s₁*s₂, 3≤n<z, n odd | C7 prime-cofactor |
| 3 | `b113_double_long_interval` | H/s₁<n≤min(z−1,(E−1)/(s₁*s₂)) | C7 intervals |
| 4 | `b113_external_residue_iff` | q∤s₁s₂, q|E−nB ↔ n≡E B⁻¹ [ZMod q] | C5 inverse |
| 5 | `b113_external_multiplier_unique` | n₁,n₂∈(0,z), residues equal mod q>z -> n₁=n₂ | C5 finite range |
| 6 | `b113_shared_prime_dvd_target` | q∈{s₁,s₂} and q|E−nB -> q|E | C5 resonance |
| 7 | `b113_external_resonant_partition` | CS=CS_ext+CS_res, disjoint Finsets | BC combinatorics |
| 8 | `b113_target_tail_divisors_le_two` | |{s∈Q:s|E}|≤2 | C3c factor depth |
| 9 | `b113_resonant_short_upper` | CS_res≤|T_E|*(|Q|−1)*floor((z−1)/2) | BC capacity |
| 10 | `b113_external_only_upper` | D≤A₁−CS_ext at u≥u† | B112 collapse |
| 11 | `b113_residual_exact` | D=A₁−CS_ext−CS_res | BC signed counts |
| 12 | `b113_generic_root` | s∤E,q≠s -> r≡E*q⁻¹ (mod s) | C5 |
| 13 | `b113_odd_crt_lift` | unique odd β mod 2s | Native physical parity |
| 14 | `b113_generic_cofactor_upper` | q<r≤min(H,⌊(E−s(H+1))/q⌋) | C7 clipping |
| 15 | `b113_signed_root_floor_count` | exact progression floor difference | C6 interval transport |
| 16 | `b113_prime_self_case` | q=s -> s|E branch | C5 exception |
| 17 | `b113_divisor_target_r_eq_s` | q≠s,s|E,Prime r,s|r -> r=s | C5 source mask |
| 18 | `b113_odd_wheel_class_product` | product of p−1 and p−2+1_{p|E} | A prime wheel |
| 19 | `b113_wheel_root_prefix_count` | exact sum over reduced CRT residues of signed floors | C6/C7 |
| 20 | `b113_phase_remainder_nonnegative` | N=κ floor(ℓ/M)+δ, 0≤δ≤κ | BC placement |
| 21 | `b113_short_prefix_phase_only` | ℓ<M -> N=δ | Flicker |
| 22 | `b113_external_goldbach_certificate` | L2>K+A1−CS_ext -> Goldbach G>0 | Track F |
| 23 | `b113_exact_goldbach_certificate` | L2>K+A1−CS_ext−CS_res -> G>0 | Track F |
| 24 | `b113_native_consumer` | instantiate native physical quotient, bounded carrier, source mask, resonance and positive certificate with assumptions | A/B/C/BC/F |

## Host acceptance requirements

Use source-isolated versioned modules under actual FiberSpace Combined source routing. Require proof of equality of the B113 physical predicates to the native V70/V71 masks and clipping before rewriting native Goldbach counts. Compile with Lean pinned to the host's current toolchain, 2 threads, ≤570 seconds/stage, ≤7.5 GiB PSS and ≥1 GiB system reserve; `#print axioms` for every named export and a theorem-applying consumer. Record the exact source manifest and returned host archive. All arithmetic universality entries here are mathematical handoffs until the matching Lean export is accepted on the host.

## Next analytic target

Control the signed phase remainder δ summed over all generic (q,s) with exact owner-support cuts, and quantify external CS credit in the same physical frame. Supply independently proved target-only lower Lmin and upper Umax, an explicit E₀ and strict Lmin>Umax on every even E≥E₀, followed by an exact finite-complement certificate. The finite sampled phase records are regression cases for the proof.
