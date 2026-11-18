# Batch 117 — V71 / Track A-C-BC-F Lean handoff (staged specification)

**Receiving parent:** C10 ProofFix1 **host accepted, staged only**, 168 core plus 4 consumer. C11 carrier/credit-floor module is **planned**, not assumed present. B117 arithmetic is not currently compiled in Lean. Preserve 56+6 proposal source registry and full V70/V71 receiving hashes unchanged.

## Native data

Use `E=2*M`, M≥3, z=canonical cubic cutoff, H=Nat.sqrt(E-3), `Q` as a finite prime interval, `roughNat v q`, exact signed `v71_c6` placed interval counts, accepted `v71_c10` screen and native source-mask clauses. Keep the prime-self source exception explicit. The B117 q weight is a finite count of s,r with all inherited B116 physical restrictions; do not equate it to the native Raw budget without proving the carrier/boundary bridge.

## Suggested ordered theorem specs (names proposed; host export mapping to be resolved)

| Order | Name | Exact goal / proof route |
|---:|---|---|
| 1 | `b117_nextPrime_gt_cutoff` | NextPrime > v and every v-rough factor >= it; factorization law |
| 2 | `b117_depth_le_three` | ell(v)^4>H and v-rough q<=H -> Ω(q)<=3 |
| 3 | `b117_sorted_prime_signature_unique` | Sorted factor multiset of each q is unique |
| 4 | `b117_omega_two_square_or_mixed` | Ω=2 decomposes into prime square or distinct two-prime product |
| 5 | `b117_omega_three_sorted` | Ω=3 is unique p1<=p2<=p3, repeats allowed |
| 6 | `b117_factor_credits_disjoint` | S_v, M_vb, T_vbc disjoint finite q-indexed weights |
| 7 | `b117_three_factor_credit_mem_iff` | T membership iff Ω=3, p1<=b and p2<=c and v-rough |
| 8 | `b117_raw_weight_partition` | U115=sum prime W + credited and uncredited composite W |
| 9 | `b117_capacity_envelope` | Ngen_raw<=U117<=U116<=U115 |
| 10 | `b117_cutoff_v_antitone` | Nonincreasing capacity as v increases with b,c fixed |
| 11 | `b117_cutoff_b_antitone` | Nonincreasing capacity as b increases |
| 12 | `b117_cutoff_c_antitone` | Nonincreasing capacity as c increases |
| 13 | `b117_full_frontier_recovery` | if ell^4>H, b>=sqrt H and c>=sqrt(H/ell), U117=Ngen_raw |
| 14 | `b117_uncredited_support_lower` | Residual q>=min mixed/triple/four-factor thresholds |
| 15 | `b117_s_owner_physical_max` | s(H+1)+q(q+1)<=E for actual generic triples |
| 16 | `b117_odd_crt_spacing_upper` | At most ceil((H-q)/(2s)) roots for each q,s |
| 17 | `b117_weight_geometric_upper` | W_E(q) <= eligible-s geometric spacing sum |
| 18 | `b117_residual_geometric_upper` | Uncredited composite sum <= support-filtered geometric cap |
| 19 | `b117_small_source_guard_transfer` | Construct actual native small-prime mask/prime-self adapter; no implicit equality |
| 20 | `b117_v71_c10_native_placed_bridge` | Map CRT q,s,r physical interval to C10 placed-residue cap, maintaining p<=q order |
| 21 | `b117_esr6_signed_transport_bridge` | Use ESR6 signed gain/loss accounting with independent gain/loss hypotheses |
| 22 | `b117_c11_carrier_floor_bridge` | Consume future C11 Raw/Q*/J floors only after accepted theorem availability |
| 23 | `b117_conditional_goldbach_certificate` | L2-K-U117+F-R+Cext>0 -> G(E)>0 under inherited physical guards |
| 24 | `b117_even_target_countercase_elimination` | Bridge midpoint M and E=2M and E=4 base; import C9 accepted set API |


## Build/acceptance contract

- Source addition only. Do not patch any existing Drive or kernel files automatically.
- Stage against the actual pinned C10 accepted source hashes/Lean 4.35.0-rc3 and verify C11 only once an acceptance receipt exists. The V70 547-library / 292-target receiving configuration is immutable in this handoff.
- ≤570 s per host run, ≤7.5 GiB PSS (≤8 GiB peak target), two Lean threads and 1 GiB reserve. Produce actual manifest, complete compile logs, `.olean` outputs, exact theorem name roster, per-theorem `#print axioms`, importing consumer proof and source SHA-256.
- Only ordinary accepted Lean foundations `propext`, `Classical.choice`/`choice`, `Quot.sound`; no added Goldbach axioms, `sorry`, or unverified strict-gap assumptions.
- Finite arithmetic audit files are evidence for regression, not replacements for universal Lean proofs.

## Mathematically decisive next consumer

Use the *actual* C11 lower-floor theorem and C10 residue-cap theorems with all shared midpoint/cutoff hypotheses, then establish the strict-positive envelope **independently for all M beyond an explicit threshold**. The B117 residual envelope remains a rigorous input, not a proof that the strict inequality holds.

**Sources:** [C10 acceptance](https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view); [ESR6 registered native report](https://drive.google.com/file/d/1prcN5N0Sc3C1p4FSvZ1mNpFqO_XvExVh/view); [Track A exact-prefix source review](https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view).
