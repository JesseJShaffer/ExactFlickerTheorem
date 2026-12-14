# `MANIFEST_R8_T2` — Semiprime Hyperbola Corner-Hops (`#7`, `#8`), Twin/Polignac Cofactor Bridge & `parsevalE2Q` Compression

> **Track:** `R8-T2` (Worker 3/6, Run 8 `WaveSum_RSC_Migration_Lab`)  
> **Compliance:** `NFF-LAW-1`–`NFF-LAW-6` + `NFF-LAW-2b` (pure integer-division pulses, Square Cutoff `q <= isqrt(U)` only, zero `.lean`/`Tracking/**` edits, zero `lake`/`lean` invocations, zero forbidden shortcuts).

---

## 1. Owned Files (Strict Write Isolation)

Inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/`:
1. `MANIFEST_R8_T2.md` — this manifest mapping probes to live EFT Lean modules and specs.
2. `probe_r8_t2_hyperbola_twins_e2.py` — freshly authored pure-pulse Python probe script (`< 20 s`) with built-in AST + regex self-audit.
3. `receipt_r8_t2.json` — compact audited JSON receipt (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `native_operator_receipts > 0`).
4. `findings_r8_t2.md` — quantitative analysis report matching `receipt_r8_t2.json` verbatim.

---

## 2. Live EFT Lean Module & Symbol Mapping (`NFF-LAW-1`)

| Probe Component | Live EFT Spec / Lean Module & Symbol | Native Operator / Formula Grounding |
|---|---|---|
| Pure-pulse divisibility & prime source | `#020` `FTDMPrimeSource` (`tdmSquareOnsetFactor`, `tdmEndpointPulse`), `A.1` `b_pulse(d, x) = x // d - (x - 1) // d` | Zero sieve tables or `math` divisors; Square Cutoff `q <= isqrt(U)` only |
| Coordinate & quotient-shear carrier | `#010` `GridCoord A`, `#013` `WaveShearQuotientWitness` (`A * t_wave + r_slot = d * u_cof + rem = n`) | Full 4-tuple `(t_wave, r_slot, u_cof, rem)` witness verified on shell boundaries & multiples |
| Operational shell & square sums | `#131` `endpointSumFromTo` (`S(a, b)`), `#14` `CommRing` `T_hat(z) = z(z+1)`, `S_hat(a, b) = (b-a+1)(a+b)` | `X^2 = 2 S(0, X) - X`, `b^2 - a^2 = 2 S(a, b) - (a + b)`, `2 * S(a, b) = S_hat(a, b)` |
| Fourth-root carrier & `OSP-06` floor | `LegendreFourthRootShadowFloorAndRegime3.lean` (`fourthRootCarrier`, `sqCutoffPrimeBand`, `divCount_sqCutoffPrimeBand_le_three`, `shadowS1`, `shadowEPairs`, `G2.69` `OSP-06`) | `T_{z4}(S)` on `[S^2 + 1, S^2 + 2S]`, `z_4 = isqrt(S)`, `A_supply = 3 |T_{z4}|`, `C_credit = 2 E_pairs`, `m = -2` quadratic floor |
| Multi-band `#125` Parseval compression | `#125` `wOrthZ`, `parsevalE2Q`, `#125.10a` filter-bank additivity, `G2.63` `mixedTriprimeCap(S, 1)` (`Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean`) | Compare baseline `Q_lo | Q_hi` at `mix_cap_h1` vs. multi-band separation of `[S/2, S]` & `[S/3, S/2)` (and `[S/4, S/3)`) on `C_asym_parseval_split / (A_supply + C_credit)` (`R7-GUARD-L2`) |
| Identity `#7` banded multiplicity & Twin/Polignac bridge | Update `#13` Item `#7` (`P_{n+x} P_{n+x+y} - P_n P_{n+x} = (P_{n+x+y} - P_n) P_{n+x}`), `S >= 4` sharpness lock | `[S/2, S]` semiprime double-hits -> Twin Primes `(p_a, p_a+2)` (`S >= 2`); `T_{z4}` double-hits -> `z_4`-rough pairs `(c_a, c_a+2)` (`S >= 4`, `S=5` `(9, 11)` lock); `(S/k, S/(k-1)]` (`k=3,4`) -> Polignac gap `<= 2(k-1)` |
| Identity `#8` hyperbola cross-ordering & packing | Update `#13` Item `#8` (`P_c P_d - P_a P_b = (P_d - P_b) P_c + (P_c - P_a) P_b`), `S >= 4` sharpness lock | Odd semiprimes `p_a < p_c => p_d < p_b` (`S >= 1`); all semiprimes incl. `p=2` (`S >= 4`, explicit `S in {1,2,3,4,5}` check); signed corner-hop residuals & local density vs `1/2` |
| Identities `#10` & `#12` on `T_{z4}` `P-3` triprimes | Update `#13` Items `#10` & `#12`, `ExactSpecies_canonicalDefinitions.lean` (`ExactSpecies14`, `B = sum sqExp(e_p)`), `G2.63` `mixedTriprimeCap` | Anchor-power ratio `(N - p_1^3)/(p_3^3 - p_1^3)`, recursive peeling, and 3-factor multilinear corner-swap `N_B - N_A` on `T_{z4}` `Omega = 3` (`P_B`, `P_SQ`, `C_A`) vs `mixedTriprimeCap(S, 1)` |

---

## 3. Scale Grids & Acceptance Gates

- **Small Sharpness Grid:** `S in {1, 2, 3, 4, 5, 10}` (verifies `[S/2, S]` semiprime `S >= 2`, general `T_{z4}` `S >= 4` with `S = 5` `(9, 11)` composite cofactor lock, and `#8` cross-ordering `S = 3` `(10, 15)` `p=2` boundary vs `S >= 4` zero-exception lock).
- **Primary Scaling Grid:** `S in {50, 100, 316, 1000, 3162, 5000}` (attacking `R7-GUARD-L2` across 2 orders of magnitude in `S`).
- **Hard Gates:**
  - `0` exceptions and `0` triple hits on `[S/2, S]` semiprime Identity `#7` (`S >= 2`).
  - `0` exceptions on `T_{z4}` `[S/2, S]` `(c_a, c_a + 2)` `z_4`-rough double-hits (`S >= 4`).
  - `0` exceptions on Identity `#8` cross-ordering (`S >= 4` all semiprimes, `S >= 1` odd semiprimes).
  - Exact algebraic `0`-error verification of `#7`, `#8`, `#10`, `#12`, `#131`, `#125.10a`, and `G2.69` `OSP-06` conservation.
  - Runtime `< 20 s`, `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, and every `native_operator_receipts` counter `> 0`.
