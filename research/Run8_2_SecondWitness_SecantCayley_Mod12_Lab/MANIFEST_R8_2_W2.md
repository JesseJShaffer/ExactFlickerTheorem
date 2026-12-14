# Run 8.2 Manifest — Worker 2 (`R8.2-W2`): 3-Mode Geometric Ablation (`Secant-Parabola` Mode A vs. `Dual Cayley Triangles + CayleyCone` Mode B vs. Joint `Mode A + B`)

**Manifest Timestamp:** `2026-11-30T17:05:00Z`  
**Owner:** Worker `R8.2-W2`  
**Target Lab Folder:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_2_SecondWitness_SecantCayley_Mod12_Lab/`  
**Owned Files (Strictly 4 Files):**
1. `MANIFEST_R8_2_W2.md` (this file)
2. `probe_r8_2_w2_secant_cayley_ablation.py`
3. `receipt_r8_2_w2.json`
4. `findings_r8_2_w2.md`

---

## 1. Read-Only Canonical Lean 4.36 Reference Map

All definitions, algebraic identities, decoders, and witnesses in `probe_r8_2_w2_secant_cayley_ablation.py` map directly to the following read-only Lean 4.36 modules (`0` `.lean` files modified, `0` `lake`/`lean` invocations):

| EFT Kernel Module / Spec ID | Exact Lean Definitions & Theorems Inspected | Python Native Mapping in `probe_r8_2_w2` |
|---|---|---|
| `#010` / `#013` `CoordinateGridTopology` & `WaveShear` | `GridCoord A`, `WaveShearQuotientWitness` (`A * t_wave + r_slot = d * u_cof + rem`) | Live Wave-0 (`[0, 720)`) $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ clipped RASTER (`A = 720`, `max_n = 1,002,000`) verifying every composite slot via `verify_wave_shear_witness` (`wave_shear_live_carrier_checks`) |
| `#016` / `#020` `FTDMPrimeSourceGenerator` & `F37` | `bPulse`, `tdmSquareOnsetFactor`, `tdmEndpointPulse`, `lowerWavePhase` | Pure integer-division `b_pulse(q, x) = x // q - (x - 1) // q`, Square-Cutoff primes `q <= isqrt(max_n)`, manual binary-exponentiation `phi(T) - 1` modular inverse (zero 3-arg `pow`, zero Euclidean loops) |
| **Mode A:** `Goldbach/SecantParabola.lean` | `secantProduct`, `secantProduct_strict_antitone_in_radius`, `secantProduct_injective_on_radii` | `secant_product(M, r) = (M - r)(M + r) = secant_w(M, r) = 2 * S(r, M) - (r + M)` verified strictly antitone & injective across all odd-endpoint Goldbach radii & Legendre shell radii |
| **Mode A:** `Goldbach/Research/SecantCubeFloorPtolemyDecoder.lean` | `secantW`, `secantJ`, `secantLegMinus/Plus`, `secantLegMinusNat/PlusNat`, `secantJ_identities_and_dvd_iff`, `ptolemy_secant_sum_diff_product_laws`, `ptolemy_secant_unified_nat_identities`, `universal_odd_prime_endpoint_decoder_iff`, `universal_odd_prime_unified_nat_decoder_iff` | Universal Odd-Prime Ptolemy Decoder verified bit-for-bit across all odd primes `q <= 73` (`0` mismatches) and evaluated standalone without factoring (`q <= 73` vs Square Cutoff `q <= isqrt(M + r)`) across `R_1`, `R_2`, `R_3`, `LoComp_HiPrime`, and `CC` |
| **Mode B:** `Goldbach/CayleyTrianglesPyelotomy.lean` | `pyelotomyOddCofactorWedge`, `upper_composite_lpf_maps_into_pyelotomyWedge`, `cayley_retained_source_tangent_and_mod12_radius_classes` | Exact `pyelotomy_odd_cofactor_wedge_contains` verification on `R_2 ∪ R_3` and `r % 6` Mod-12 ordinary radius class verification across `E00..E10` (`0` exceptions) |
| **Mode B:** `Goldbach/Research/PairedContinuation/DualCayleyEndpointDecoder.lean` | `dualAreaUpper/Lower`, `dual_triangle_areas_parabola_and_ptolemy`, `dual_triangle_quotient_cells`, `cayley_circle_constant_power`, `cayleyT/W/V`, `cayley_rational_slope_and_sector_lock`, `cayley_reduced_denominators_recover_endpoints`, `bilateral_boolean_radius_ledger_and_goldbach` (`B03`) | Dual triangle areas, cyclic Ptolemy, `-M^2` circle power, `T01` quotient cells, exact `Fraction` half-angle slopes `(t, w, v)` & sector `k = (M + r) // (M - r)`, reduced denominator recovery (via prime support, zero `gcd` calls), and `B03` conservation `\|G\| + \|H_up\| + \|H_lo\| = \|S\| + \|H_up ∩ H_lo\|` |
| **Mode B & A+B:** `Goldbach/Research/PairedContinuation/ProjRatCayleyEscapeBridge.lean` & `#131` Wave-Sum `#14` | `ProjRat.ofFrame`, `CayleyCone`, `cayleyCone_pythagoras`, `pluckerDet`, `projRat_ofFrame_insertion_drop`, `projRat_ofFrame_secant_parabola`, `projRat_gaussInt_sq_eq_cayleyCone`, `projNorm_mod_ne_zero_of_mod4_eq_three`, `projRat_endpoint_strike_pole_lock` | `CayleyCone(xNum, yNum, norm)` constructed purely via Wave-Sum `#2/#3/#14` (`S_hat`, `T_hat`), exact Plücker–Ptolemy Insertion-Drop Energy `8 M^2 (y - x)(z - y)(M^2 + x z)` across consecutive `R_1, R_2, R_3, CC` triples, 5-way joint weld (`0` exceptions), `J_q` × `norm` correlation, and Gaussian `norm = M^2 + r^2` parity/roughness conditioning |
| **Legendre Shell Weld:** `T_{z4}(S)` (`S ∈ {50, 100, 316, 1000}`) | `M_shell = S^2 + S`, `r ∈ [1, S - 1]` | Full 3-mode comparison on symmetric pairs `(M_shell - r, M_shell + r)` inside `(S^2, (S+1)^2)`, across both all odd `r` and `T_{z4}(S)`-screened pairs (`PA-PA`, `PA-Comp`, `CC`) |

---

## 2. `NFF-LAW-2c` Self-Audit & Isolation Contract

- **Pure-Pulse Native EFT:** Zero flat `[0..max_n]` LPF lookup arrays, zero slice-step sieves, zero `gcd` calls, zero Euclidean remainder loops, zero 3-argument `pow`, zero symbolic number-theory shortcuts, zero textbook sieve proxies, and zero comma-separated tabular exports.
- **Two-Pass Built-In AST + Regex Audit:** `probe_r8_2_w2_secant_cayley_ablation.py` audits all 4 owned files in `Run8_2_SecondWitness_SecantCayley_Mod12_Lab/` and requires `total_forbidden_hits == 0`, `audit_passed == true`, `all_checks_ok == true`, and all 6 assigned `native_operator_receipts > 0`.
