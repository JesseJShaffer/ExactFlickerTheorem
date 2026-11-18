# Batch 105 — V69 / Track C–BC–F Lean Handoff

**Project:** 5UP-MUR-Space — strong binary Goldbach capacity  
**Checkpoint:** Batch 105 — exact CRT wheel long-cofactor owner calculation  
**Arithmetic stage:** Universal integer identities and conditional capacity theorems developed in the accompanying report.  
**Lean status:** Theorem signatures and dependency plan staged for local kernel integration and axiom/build audit.  
**Source policy:** Use versioned modules, preserve existing V69 source routing and working files, record independent validation.

## 1. Domain definitions

- Even target `E : ℕ` with `6 ≤ E`.
- `z : ℕ := cubeCeil E`, with `(z-1)^3 < E ≤ z^3`.
- `H : ℕ := Nat.sqrt (E-3)`, with `H^2 ≤ E-3 < (H+1)^2`.
- `Q : Finset ℕ := (Finset.Icc (z+1) H).filter Nat.Prime`.
- `S_z`, `tailHits`, `L2`, `Cz`, and `G` imported from the canonical physical half-carrier definitions in the verified predecessor.
- `P_w := ∏ p ∈ primeGeneratorsThrough w, p` and `W_w := ∏ p ∈ primeGeneratorsThrough w, (p - 2 + if E % p = 0 then 1 else 0)`. Prefer `ℤ` or an unambiguous natural-number factor with an explicit primality proof `p ≥ 2`.
- Finset of integer long-owner phases: choose `q∈Q`, `r∈Q` with `q<r`, and `s∈Q`, then `s ∣ E-q*r`, quotient `t=(E-q*r)/s > H`; ensure integer arithmetic `q*r < E` before taking natural subtraction.
- For partial wheel `w≤z`, require `¬p∣r` and `¬p∣(E−q*r)` for each prime `p≤w` (or equivalently coprimality with `P_w`).

## 2. Proposed ordered theorem sequence

| Stage | Proposed theorem | Arithmetic kernel |
|---|---|---|
| 1 | `cubeCeil_cube_ge` | `E ≤ z^3` |
| 2 | `tail_owner_long_cofactor_lt_cube_sq` | `s>z ∧ E=q*r+s*t ⇒ t<z^2` |
| 3 | `tail_owner_r_lt_cube_sq` | `r≤H ⇒ r<z^2` |
| 4 | `rough_between_cube_and_cube_square_iff_prime` | For `z<n<z^2`, coprimality to all primes `p≤z` iff `Nat.Prime n` |
| 5 | `long_owner_q_eq_s_iff_target_resonance` | `q ∣ (E−q*r) ↔ q ∣ E` |
| 6 | `long_owner_q_ne_s_mod_inverse` | `s∣E−q*r ↔ r % s = (E*(q⁻¹ mod s)) % s` for distinct tail primes |
| 7 | `external_target_divisor_forces_r_eq_s` | `s∣E`, `s≠q`, `r` prime and `s∣E−qr` implies `r=s` |
| 8 | `long_owner_r_interval_bound` | `r≤min(H,(E−s*(H+1))/q)` with natural-number side conditions |
| 9 | `local_forbidden_residue_count` | Exactly one residue for `p|E`, two for `p∤E`; admissible cardinal `p−2+1_{p|E}` |
| 10 | `allowed_wheel_residues_card` | CRT product `∏_{p≤w}(p−2+1_{p|E})` |
| 11 | `wheel_external_lift_card` | For `q≠s`, lift to modulus `s*P_w` preserving admissible class count |
| 12 | `wheel_resonant_period_card` | For `q=s|E`, period `P_w` and the same class count |
| 13 | `wheel_interval_quotient_remainder_bounds` | Integer period splitting and the final partial remainder bound |
| 14 | `longOwnerWheelCount_mono` | `U_long(E,v) ≤ U_long(E,w)` for `w≤v≤z` |
| 15 | `longOwnerWheelCount_full_eq_exact` | `U_long(E,z)=N21large(E)` |
| 16 | `squareOwner_eq_prime_square_sumset` | Exact `E−qr=s²` owner count |
| 17 | `doubleDouble_card_eq_half_ordered_plus_diagonal` | `2*N22=K+δ`; retains E=154 and E=182 diagonal |
| 18 | `fullCompensated_eq_three_owner_classes` | `Cz=N21square+N21large+3*N22` |
| 19 | `B105_ge_complete_correction` | `Cz≤U_long(E,w)+N21square+3*N22` |
| 20 | `goldbach_of_B105_positive` | `L2>B105 ⇒ 0<G` on physical carrier |

**Proof tools:** `Nat.Prime`, factorization/least-prime-factor lemmas, `Nat.sqrt`, `Finset.card_filter`, coprimality of distinct primes, `Nat.ModEq`, CRT combination lemmas, disjoint residue fibers, periodic interval floor-count identity, `omega`/`simp` for finite identities, and `linarith`/`omega` only after bounds are cast explicitly.

## 3. Geometric and programmatic links

- **Track A:** `z^3≥E` and `r,t<z²` are exact transition and prime-square activation bounds.
- **Track B:** the finite CRT small-wheel computes the primitive raw forbidden residue geometry.
- **Track C:** semiprime LPF owners, prime squares, long cofactors, repeated prime resonance and the diagonal N22 sumset.
- **Track BC:** universal `B105(E,w)` as a mathematically valid upper bound on the compensated overlap correction.
- **Track F / Goldbach:** the signed `G=L2−Cz` identity and the sufficient inequality `L2>B105`.
- **MUR:** independent counting of mirrored positive-capacity and obstructing semiprime-owner fibers on the physical half-carrier.

## 4. Independent regression fixtures

| E | Fixture | Expected results |
|---:|---|---|
| 154 | equal-anchor diagonal | `N22=1, G=6` |
| 182 | double-tail diagonal | `N22=1, G=5` |
| 396 | long-owner shared q=s | `143+253=11·13+11·23, N21large=1` |
| 432 | square subtype | `143+289=11·13+17², N21square=1` |
| 442 | external s|E branch r=s | `143+299=11·13+13·23, N21large=1` |
| 10,000 | wheel w=3 | `L2=139, U_long=27, B105=27, G=127` |
| 100,000 | wheel w=3 | `L2=913, U_long=324, N22=6, B105=342, G=808` |
| 1,000,000 | wheel w=3 | `L2=6328, U_long=3732, N22=44, B105=3864, G=5398` |

## 5. Verification sequence

1. Create new versioned Lean modules for cube bounds, wheel class cardinality, long owner CRT bridge, compensated semiprime-owner sumset, and B105 capacity.
2. Build each staged module with the kernel's existing custom import routing, including dependent `lake build` targets.
3. Save build logs and run proof-placeholder scanning plus `#print axioms` on each theorem.
4. Reproduce the 501 finite targets with the supplied Python script under `--max-seconds 570` and memory below 8 GiB, then run the independent scalar and CRT period auditors.
5. Reconcile the predecessor Batch 104 full-sieve counts and preserve all original source hashes.

## 6. Next constructive analytic obligation

Develop explicit functions `w(E)` and `E0` and a uniform estimate of the physical small-wheel occupancy that yields `L₂(E)>B105(E,w(E))` for every even `E≥E0`. Supply a bounded integer certificate for `4≤E<E0`, including `E=4` as `2+2`. This theorem sequence connects the exact Batch 105 arithmetic identities to an all-target closure package.
