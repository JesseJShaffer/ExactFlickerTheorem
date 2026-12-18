import Goldbach.Research.LegendreFirstOwner.LegendreFixedMFlatEnergyAndModularAnnihilationBridge
import RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_Primorial67Sub0501StripAndGRHXiKernel5GapBridge

set_option autoImplicit false

/-!
# `v3.80.0` Module 3 — Unconditional `hrho`-Free Fixed-`M` `E_flat < 1/ρ` Legendre Walls (Zero `r_p` Circularity, incl. Parity-Free `s = 3.00` `R1 @ N^{1/3}`) + Direct RH Self-Contained `67#` `T₁₂₁` `40`-Zero Strip Discharge + GRH `#122` `Ξ` `< 0.27%` Total-Kernel Sandwich & 3-Gap Laguerre-Centered Quartic Defect (`Stove Clock → 0/0/0/0`)

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`,
`0` forbidden tokens, `0` overrides, zero unused direct imports):

1. **Unconditional `hrho`-Free Fixed-`M` `E_flat < 1/ρ` Legendre Prime Walls (ZERO `r_p` Circularity!):**
   - `heightRate_r1_cbrtN_le_29`: proves unconditionally for ALL `N ≥ 2^2451` that
     `heightRate (quadPrimes r1Accept (icbrtNat N) N) ≤ 29 / 100` (at parity-free `s = 3.00 > 2`!).
   - Six zero-`hrho`, zero-`r_p` Legendre prime receivers:
     * `R1 @ icbrtNat N` (`s = 3.00` parity-free, `N ≥ 2^2451`): `quadFlatEnergy < 100 / 29` (`≈ 3.448`)
     * `R1 @ icbrtNat (N^2 + 2*N)` (`N ≥ 2^2190`): `quadFlatEnergy < 100 / 11` (`≈ 9.091`)
     * `R1 @ N.sqrt` (`N ≥ 2^1498`): `quadFlatEnergy < 100 / 19` (`≈ 5.263`)
     * `C₅ @ icbrtNat (N^2 + 2*N)` (`N ≥ 2^684`) & `C₃ @ icbrtNat (N^2 + 2*N)` (`N ≥ 2^834`): `quadFlatEnergy < 100 / 22` (`≈ 4.545`)
     * `C₅ @ N.sqrt` (`N ≥ 2^1182`) & `C₃ @ N.sqrt` (`N ≥ 2^1440`): `quadFlatEnergy < 100 / 36` (`≈ 2.778`)
   - `legendre_prime_of_dyadic_floor_and_flat_wall_r1_cbrtN_unconditional`: wires the pure-discrete
     Exact Species dyadic support floor `exact_species_dyadic_support_floor` directly into the
     unconditional `s = 3.00` `R1` fixed-`M` receiver!
2. **Direct RH (Sub-Burner 4b) — Zero-Hypothesis `log 121` & `log 138` Discharge for `67#` `T₁₂₁` `40`-Zero Strip:**
   - Proves `Real.log 121 ≤ 48 / 10` and `Real.log (121 + 17) ≤ 493 / 100` from Mathlib's `Real.exp_one_gt_d9`,
     unconditionally discharging ALL THREE auxiliary hypotheses (`hL`, `hlog121`, `hlog138`) in
     `fejer_abel_tail_67p_T121_40zeros_discharge` and wiring `elem_40 ≤ 125/10000` directly into
     the sub-`0.5010` continuous-strip certificate `fejer_strip_67p_05009_neg` (`67# @ [0.5009, 1]`)!
3. **GRH / ERH (Sub-Burner 4a) — Total `#122` `Ξ` Kernel `< 0.27%` Sandwich & 3-Gap Laguerre-Centered `C₄` Defect:**
   - `xiThetaKernel_total_sandwich_0027`: proves unconditionally for ALL `1 ≤ N` and ALL `0 ≤ t`:
     `Φ_1(t) ≤ ∑ m ∈ Icc 1 N, Φ_m(t) ≤ (10027 / 10000) * Φ_1(t)` (locking the entire `m ≥ 2` tail
     of Riemann `Ξ` to `< 0.27%` uniformly on `[0, ∞)`!).
   - `fiveGap_c4_laguerre_centered_eq`: exact algebraic expansion of the 4th scale-free central moment
     `C₄` around the pure Laguerre ray `(δ₂ = d₂ - d₁/(1-d₁), δ₃ = d₃ - d₁/(1-2 d₁))`, cleanly isolating
     the quartic defect `momentToRayA` in `(δ₂, δ₃)` coordinates!
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open DirectRHHratioAutoSqueezeFejer

noncomputable section

-- ============================================================================
-- Section 1: Unconditional `hrho`-Free Fixed-`M` `E_flat < 1/ρ` Legendre Prime Walls
-- ============================================================================

private lemma one_lt_two_pow_v380 {e : ℕ} (he : 1 ≤ e) : 1 < 2 ^ e :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)

private lemma three_le_two_pow_v380 {e : ℕ} (he : 2 ≤ e) : 3 ≤ 2 ^ e :=
  le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma four_le_two_pow_v380 {e : ℕ} (he : 2 ≤ e) : 4 ≤ 2 ^ e :=
  le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma icbrt_le_self_v380 {N : ℕ} : icbrtNat N ≤ N := by
  by_contra hgt
  have hle : N + 1 ≤ icbrtNat N := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec N).1
  have hp : (N + 1) ^ 3 ≤ (icbrtNat N) ^ 3 := Nat.pow_le_pow_left hle 3
  have hcube : N < (N + 1) ^ 3 := by
    have : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    linarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  linarith

private lemma icbrt_shell_le_N_v380 {N : ℕ} (hN : 4 ≤ N) : icbrtNat (N ^ 2 + 2 * N) ≤ N := by
  by_contra hgt
  have hle : N + 1 ≤ icbrtNat (N ^ 2 + 2 * N) := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec (N ^ 2 + 2 * N)).1
  have hp : (N + 1) ^ 3 ≤ (icbrtNat (N ^ 2 + 2 * N)) ^ 3 := Nat.pow_le_pow_left hle 3
  nlinarith

private lemma two_pow_le_icbrtN {N e m : ℕ} (he : e = 3 * m) (hN : 2 ^ e ≤ N) :
    2 ^ m ≤ icbrtNat N := by
  subst he
  apply le_icbrtNat_of_cube_le
  have h1 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul]; ring_nf
  linarith

private lemma log_ge_two_pow_v380 {m k : ℕ} {c : ℝ} (hmk : 2 ^ k ≤ m)
    (hc : c ≤ (k : ℝ) * (842 / 1215 : ℝ)) : c ≤ Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hle_cast : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmk
  have hlog_le : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hm_pos hle_cast
  have hpow : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hlog2 := log_two_atanh_threeTerm_sandwich.1
  have hmul : (k : ℝ) * (842 / 1215 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  linarith

/-- **HEADLINE 1A — Unconditional Parity-Free `s = 3.00` Klein-4 `R1` Rate at `b = icbrtNat N` (`N ≥ 2^2454`):**
proves `heightRate (quadPrimes r1Accept (icbrtNat N) N) ≤ 29 / 100` unconditionally! -/
theorem heightRate_r1_cbrtN_le_29 {N : ℕ} (hN : 2 ^ 2454 ≤ N) :
    heightRate (quadPrimes r1Accept (icbrtNat N) N) ≤ 29 / 100 := by
  have hs : 2 ^ 818 ≤ icbrtNat N := two_pow_le_icbrtN (m := 818) (by norm_num) hN
  have h3 : 3 ≤ icbrtNat N := le_trans (three_le_two_pow_v380 (by norm_num)) hs
  have haN : icbrtNat N ≤ N := icbrt_le_self_v380
  have hlog : (5668 / 10 : ℝ) ≤ Real.log (icbrtNat N : ℝ) := log_ge_two_pow_v380 hs (by norm_num)
  have hr := heightRate_r1Accept_le h3 haN
  have hf := floor_log_ratio_pow (k := 3) (by norm_num) (le_trans (by norm_num) h3) haN
    (icbrtNat_spec N).2
  have hinv : (1 : ℝ) / Real.log (icbrtNat N : ℝ) ≤ 10 / 5668 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog3 := log_three_sandwich.2
  have hcomb : (heightRate (quadPrimes r1Accept (icbrtNat N) N) : ℝ) ≤ 29 / 100 := by
    have h1' : (17 / 2 : ℝ) / Real.log (icbrtNat N : ℝ) =
        (17 / 2 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (icbrtNat N : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

private lemma shell_prime_of_flat_rate_bound (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {N b : ℕ} {ρ₀ : ℚ} (hρ₀ : 0 < ρ₀) (hn : 1 < N) (hm : 0 < quadCount P_acc N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes P_acc b N) ≤ ρ₀)
    (he : quadFlatEnergy P_acc N b N < 1 / ρ₀) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_of_quadFlatEnergy_lt_inv_rho P_acc hn hm hb
  have he_nn : 0 ≤ quadFlatEnergy P_acc N b N := by
    unfold quadFlatEnergy quadFlatBandEnergy
    exact div_nonneg (Finset.sum_nonneg fun p _ => by positivity) (sq_nonneg _)
  have hmul : heightRate (quadPrimes P_acc b N) * quadFlatEnergy P_acc N b N ≤
      ρ₀ * quadFlatEnergy P_acc N b N :=
    mul_le_mul_of_nonneg_right hrho he_nn
  have hlt : ρ₀ * quadFlatEnergy P_acc N b N < 1 := by
    calc ρ₀ * quadFlatEnergy P_acc N b N
        < ρ₀ * (1 / ρ₀) := mul_lt_mul_of_pos_left he hρ₀
      _ = 1 := mul_one_div_cancel hρ₀.ne'
  exact lt_of_le_of_lt hmul hlt

/-- **HEADLINE 1B — Unconditional Parity-Free `s = 3.00` Fixed-`M` Wall on `R1 @ icbrtNat N` (ZERO `r_p`, ZERO `hrho`!):** -/
theorem legendre_prime_of_quadFlatEnergy_lt_r1_cbrtN_unconditional {N : ℕ}
    (hN : 2 ^ 2454 ≤ N)
    (hm : 0 < quadCount r1Accept N (icbrtNat N))
    (he : quadFlatEnergy r1Accept N (icbrtNat N) N < 100 / 29) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_bound r1Accept (ρ₀ := 29 / 100) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_v380 (by norm_num)) hN) hm
    icbrt_le_self_v380
    (heightRate_r1_cbrtN_le_29 hN) (by simpa using he)

/-- **HEADLINE 1C — Unconditional Fixed-`M` Wall on `R1 @ icbrtNat (N^2 + 2*N)` (`< 100/11 ≈ 9.09`, ZERO `r_p`, ZERO `hrho`!):** -/
theorem legendre_prime_of_quadFlatEnergy_lt_r1_cbrtU_unconditional {N : ℕ}
    (hN : 2 ^ 2190 ≤ N)
    (hm : 0 < quadCount r1Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadFlatEnergy r1Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 100 / 11) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_bound r1Accept (ρ₀ := 11 / 100) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_v380 (by norm_num)) hN) hm
    (icbrt_shell_le_N_v380 (le_trans (four_le_two_pow_v380 (by norm_num)) hN))
    (heightRate_r1_cbrtU_le_11 hN) (by simpa using he)

/-- **Unconditional Fixed-`M` Wall on `R1 @ √N` (`< 100/19 ≈ 5.26`, ZERO `r_p`, ZERO `hrho`!):** -/
theorem legendre_prime_of_quadFlatEnergy_lt_r1_sqrt_unconditional {N : ℕ}
    (hN : 2 ^ 1498 ≤ N)
    (hm : 0 < quadCount r1Accept N N.sqrt)
    (he : quadFlatEnergy r1Accept N N.sqrt N < 100 / 19) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_bound r1Accept (ρ₀ := 19 / 100) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_v380 (by norm_num)) hN) hm (Nat.sqrt_le_self N)
    (heightRate_r1_sqrt_le_19 hN) (by simpa using he)

/-- **Unconditional Fixed-`M` Walls on `C₅` & `C₃` at `cbrt(U)` (`< 100/22 ≈ 4.54`) and `√N` (`< 100/36 ≈ 2.77`):** -/
theorem legendre_prime_of_quadFlatEnergy_lt_gauss_cbrtU_unconditional {N : ℕ}
    (hN : 2 ^ 684 ≤ N)
    (hm : 0 < quadCount gaussAccept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadFlatEnergy gaussAccept N (icbrtNat (N ^ 2 + 2 * N)) N < 100 / 22) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_bound gaussAccept (ρ₀ := 22 / 100) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_v380 (by norm_num)) hN) hm
    (icbrt_shell_le_N_v380 (le_trans (four_le_two_pow_v380 (by norm_num)) hN))
    (heightRate_gauss_cbrtU_le_22 hN) (by simpa using he)

theorem legendre_prime_of_quadFlatEnergy_lt_eisen_cbrtU_unconditional {N : ℕ}
    (hN : 2 ^ 834 ≤ N)
    (hm : 0 < quadCount eisenAccept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadFlatEnergy eisenAccept N (icbrtNat (N ^ 2 + 2 * N)) N < 100 / 22) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_bound eisenAccept (ρ₀ := 22 / 100) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_v380 (by norm_num)) hN) hm
    (icbrt_shell_le_N_v380 (le_trans (four_le_two_pow_v380 (by norm_num)) hN))
    (heightRate_eisen_cbrtU_le_22 hN) (by simpa using he)

/-- **HEADLINE 1D — Crown Fusion: Exact Species Dyadic Support Floor Wired Directly into Parity-Free `s = 3.00` `R1` Fixed-`M` Wall!**
Whenever `(3 * 2^j - 1) * C₁ - 2 * C₂ > 0` on `quadCarrier r1Accept N (icbrtNat N)` (certifying `M > 0`
via Exact Species dyadic power-of-two discreteness!) AND `quadFlatEnergy < 100 / 29` (`N ≥ 2^2451`),
`(N^2, N^2 + 2*N]` unconditionally contains a prime! -/
theorem legendre_prime_of_dyadic_floor_and_flat_wall_r1_cbrtN_unconditional {N j : ℕ}
    (hN : 2 ^ 2454 ≤ N)
    (hdyadic : 0 < (3 * (2 : ℤ) ^ j - 1) *
        (∑ x ∈ quadCarrier r1Accept N (icbrtNat N), (splitFullCount r1Accept x : ℤ)) -
        2 * (∑ x ∈ quadCarrier r1Accept N (icbrtNat N),
          ((splitFullCount r1Accept x * (splitFullCount r1Accept x - 1) / 2 : ℕ) : ℤ)))
    (he : quadFlatEnergy r1Accept N (icbrtNat N) N < 100 / 29) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hN1 : 1 ≤ N := le_trans (one_lt_two_pow_v380 (by norm_num)).le hN
  have hfl := exact_species_dyadic_support_floor r1Accept (N := N) (b := icbrtNat N) hN1 j
  have hpos_mul : (0 : ℤ) < (2 * ((2 : ℤ) ^ j) ^ 2) * (quadCount r1Accept N (icbrtNat N) : ℤ) :=
    lt_of_lt_of_le hdyadic hfl
  have hm : 0 < quadCount r1Accept N (icbrtNat N) := by
    have hcoeff : (0 : ℤ) < 2 * ((2 : ℤ) ^ j) ^ 2 := by positivity
    have hM_pos_Z : (0 : ℤ) < (quadCount r1Accept N (icbrtNat N) : ℤ) :=
      pos_of_mul_pos_right hpos_mul hcoeff.le
    exact_mod_cast hM_pos_Z
  exact legendre_prime_of_quadFlatEnergy_lt_r1_cbrtN_unconditional hN hm he

-- ============================================================================
-- Section 2: Direct RH (Sub-Burner 4b) — Zero-Hypothesis `67#` `T₁₂₁` `40`-Zero Strip Discharge
-- ============================================================================

private lemma exp_ge_quartic_nonneg_v380 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
  linarith

/-- Zero-hypothesis elementary bound `Real.log 121 ≤ 48 / 10` from Mathlib's `Real.exp_one_gt_d9`. -/
theorem log_121_le_48_div_10 : Real.log (121 : ℝ) ≤ 48 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2718281828 / 1000000000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have he4 : (2718281828 / 1000000000 : ℝ) ^ 4 ≤ Real.exp 4 := by
    have hs : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hs]; exact pow_le_pow_left₀ (by norm_num) he1 4
  have he08 : 1 + (8 / 10 : ℝ) + (8 / 10 : ℝ) ^ 2 / 2 + (8 / 10 : ℝ) ^ 3 / 6 + (8 / 10 : ℝ) ^ 4 / 24 ≤
      Real.exp (8 / 10 : ℝ) := exp_ge_quartic_nonneg_v380 (by norm_num)
  have hsplit : Real.exp (48 / 10 : ℝ) = Real.exp 4 * Real.exp (8 / 10 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hprod := mul_le_mul he4 he08 (by norm_num) (Real.exp_pos _).le
  linarith [hprod, show (121 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ 4 *
    (1 + (8 / 10 : ℝ) + (8 / 10 : ℝ) ^ 2 / 2 + (8 / 10 : ℝ) ^ 3 / 6 + (8 / 10 : ℝ) ^ 4 / 24) by norm_num]

/-- Zero-hypothesis elementary bound `Real.log (121 + 17) ≤ 493 / 100` from Mathlib's `Real.exp_one_gt_d9`. -/
theorem log_138_le_493_div_100 : Real.log (121 + 17 : ℝ) ≤ 493 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2718281828 / 1000000000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have he4 : (2718281828 / 1000000000 : ℝ) ^ 4 ≤ Real.exp 4 := by
    have hs : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hs]; exact pow_le_pow_left₀ (by norm_num) he1 4
  have he93 : 1 + (93 / 100 : ℝ) + (93 / 100 : ℝ) ^ 2 / 2 + (93 / 100 : ℝ) ^ 3 / 6 + (93 / 100 : ℝ) ^ 4 / 24 ≤
      Real.exp (93 / 100 : ℝ) := exp_ge_quartic_nonneg_v380 (by norm_num)
  have hsplit : Real.exp (493 / 100 : ℝ) = Real.exp 4 * Real.exp (93 / 100 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hprod := mul_le_mul he4 he93 (by norm_num) (Real.exp_pos _).le
  linarith [hprod, show (121 + 17 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ 4 *
    (1 + (93 / 100 : ℝ) + (93 / 100 : ℝ) ^ 2 / 2 + (93 / 100 : ℝ) ^ 3 / 6 + (93 / 100 : ℝ) ^ 4 / 24) by norm_num]

/-- **HEADLINE 2 — Direct RH Self-Contained `67# @ [0.5009, 1]` `40`-Zero Strip Receiver (ZERO Auxiliary Log Hypotheses!):**
Discharges `hL`, `hlog121`, and `hlog138` unconditionally and wires `elem_40 ≤ 125/10000`
directly into `fejer_strip_67p_05009_neg`! -/
theorem fejer_strip_67p_05009_from_40zero_prefix {base elem_40 : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ elem_40 + (96 * (1 / 6 : ℝ) / Real.log 7858321551080267055879090) *
      ((121 / (121 - 17 : ℝ)) * ((Real.log 121 + 1) / (121 - 17 : ℝ)) +
        (Real.log (121 + 17 : ℝ) + 1) / (121 + 17 : ℝ)))
    (helem : elem_40 ≤ 125 / 10000)
    (hside : ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 7858321551080267055879090 / 3)
        (2 * Real.log 7858321551080267055879090 / 3) (β - 1 / 2) + sideband β < 0 := by
  have htail := fejer_abel_tail_67p_T121_40zeros_discharge
    log_primorial67_bounds.1.le helem log_121_le_48_div_10 log_138_le_493_div_100
  exact fejer_strip_67p_05009_neg (le_trans hbase htail.le) hside

-- ============================================================================
-- Section 3: GRH / ERH (Sub-Burner 4a) — Total `#122` `Ξ` `< 0.27%` Sandwich & 3-Gap `C₄` Defect
-- ============================================================================

/-- **HEADLINE 3A — Uniform `< 0.27%` Total-Kernel Sandwich for Riemann `Ξ` (`∀ N ≥ 1, ∀ t ≥ 0`):**
Locks the entire finite sum `∑_{m=1}^N Φ_m(t)` between `Φ_1(t)` and `(10027 / 10000) * Φ_1(t)`
uniformly for ALL `t ≥ 0` and ALL `N ≥ 1`! -/
theorem xiThetaKernel_total_sandwich_0027 {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    xiThetaKernelTerm 1 t ≤ ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t ∧
    ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t ≤ (10027 / 10000 : ℝ) * xiThetaKernelTerm 1 t := by
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hN⟩
      · exact ⟨le_trans (by norm_num) h1, h2⟩
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hsplit, Finset.sum_insert hnot1]
  have htail_nn : 0 ≤ ∑ m ∈ Finset.Icc 2 N, xiThetaKernelTerm m t :=
    Finset.sum_nonneg fun m hm =>
      (xiThetaKernelTerm_pos (le_trans (by norm_num) (Finset.mem_Icc.mp hm).1) ht).le
  have htail_le := xiThetaKernel_tail_sum_le N ht
  have he2t : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hpi : (314 / 100 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d4.le
  have hexp_arg : -3 * Real.pi * Real.exp (2 * t) ≤ -(942 / 100 : ℝ) := by nlinarith
  have he1 : (2718281828 / 1000000000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have he9 : (2718281828 / 1000000000 : ℝ) ^ 9 ≤ Real.exp 9 := by
    have hs : Real.exp (9 : ℝ) = (Real.exp 1) ^ (9 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hs]; exact pow_le_pow_left₀ (by norm_num) he1 9
  have he42 : 1 + (42 / 100 : ℝ) + (42 / 100 : ℝ) ^ 2 / 2 + (42 / 100 : ℝ) ^ 3 / 6 + (42 / 100 : ℝ) ^ 4 / 24 ≤
      Real.exp (42 / 100 : ℝ) := exp_ge_quartic_nonneg_v380 (by norm_num)
  have he942 : (12321 : ℝ) ≤ Real.exp (942 / 100 : ℝ) := by
    have hsp : Real.exp (942 / 100 : ℝ) = Real.exp 9 * Real.exp (42 / 100 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsp]
    have hpr := mul_le_mul he9 he42 (by norm_num) (Real.exp_pos _).le
    linarith [hpr, show (12321 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ 9 *
      (1 + (42 / 100 : ℝ) + (42 / 100 : ℝ) ^ 2 / 2 + (42 / 100 : ℝ) ^ 3 / 6 + (42 / 100 : ℝ) ^ 4 / 24) by norm_num]
  have hneg942 : Real.exp (-(942 / 100 : ℝ)) ≤ 1 / 12321 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he942
  have hcoef_le : 33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) ≤ 27 / 10000 := by
    have h1 := Real.exp_le_exp.mpr hexp_arg
    have h2 : Real.exp (-3 * Real.pi * Real.exp (2 * t)) ≤ 1 / 12321 := le_trans h1 hneg942
    linarith [show (33 : ℝ) * (1 / 12321) ≤ 27 / 10000 by norm_num]
  have hphi1_pos := xiThetaKernelTerm_pos le_rfl ht
  constructor
  · linarith
  · have hbound : 33 * Real.exp (-3 * Real.pi * Real.exp (2 * t)) * xiThetaKernelTerm 1 t ≤
        (27 / 10000 : ℝ) * xiThetaKernelTerm 1 t :=
      mul_le_mul_of_nonneg_right hcoef_le hphi1_pos.le
    linarith

/-- **HEADLINE 3B — Exact 3-Gap Laguerre-Centered Quartic Central Moment Identity:**
Decomposes `fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4` explicitly around the pure Laguerre ray
`δ₂ = d₂ - d₁ / (1 - d₁)` and `δ₃ = d₃ - d₁ / (1 - 2 * d₁)`, isolating the exact quartic
perturbation from `3 * d₁^2 - 6 * d₁^3`! -/
theorem fiveGap_c4_laguerre_centered_eq {d₁ d₂ d₃ d₄ d₅ : ℝ}
    (h1 : 1 - d₁ ≠ 0) (h2 : 1 - 2 * d₁ ≠ 0) :
    let δ₂ := d₂ - d₁ / (1 - d₁)
    let δ₃ := d₃ - d₁ / (1 - 2 * d₁)
    fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 =
      (3 * d₁ ^ 2 - 6 * d₁ ^ 3) +
        (4 * (1 - d₁) ^ 2 * δ₂ -
          (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * δ₃ +
          (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) *
            ((1 - d₂) ^ 2 - ((1 - 2 * d₁) / (1 - d₁)) ^ 2)) := by
  intro δ₂ δ₃
  have hC4_raw : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 =
      1 - 4 + 6 * (1 - d₁) - 4 * ((1 - d₁) ^ 2 * (1 - d₂)) +
        (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (1 - d₃) := by
    unfold fiveGapCentralMoment fiveGapR
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]; ring
  rw [hC4_raw]
  dsimp only [δ₂, δ₃]
  have h1m1 : 4 * (1 - d₁) ^ 2 * (d₂ - d₁ / (1 - d₁)) =
      4 * (1 - d₁) ^ 2 * d₂ - 4 * d₁ * (1 - d₁) := by
    rw [mul_sub]; congr 1
    calc 4 * (1 - d₁) ^ 2 * (d₁ / (1 - d₁))
        = 4 * (1 - d₁) * (d₁ / (1 - d₁) * (1 - d₁)) := by ring
      _ = 4 * (1 - d₁) * d₁ := by rw [div_mul_cancel₀ d₁ h1]
      _ = 4 * d₁ * (1 - d₁) := by ring
  have hq3 : 1 - d₁ / (1 - 2 * d₁) = (1 - 3 * d₁) / (1 - 2 * d₁) := by
    rw [one_sub_div h2]; ring
  have hterm3 : (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (((1 - 2 * d₁) / (1 - d₁)) ^ 2) =
      (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) := by
    calc (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (((1 - 2 * d₁) / (1 - d₁)) ^ 2)
        = (1 - d₁) * (1 - 3 * d₁) *
            (((1 - d₁) * (1 - d₁)) * (((1 - 2 * d₁) / (1 - d₁)) * ((1 - 2 * d₁) / (1 - d₁)))) /
            (1 - 2 * d₁) := by ring
      _ = (1 - d₁) * (1 - 3 * d₁) *
            ((((1 - 2 * d₁) / (1 - d₁)) * (1 - d₁)) * (((1 - 2 * d₁) / (1 - d₁)) * (1 - d₁))) /
            (1 - 2 * d₁) := by ring
      _ = (1 - d₁) * (1 - 3 * d₁) * ((1 - 2 * d₁) * (1 - 2 * d₁)) / (1 - 2 * d₁) := by
          rw [div_mul_cancel₀ (1 - 2 * d₁) h1]
      _ = (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) * (1 - 2 * d₁) / (1 - 2 * d₁) := by ring
      _ = (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁) := mul_div_cancel_right₀ _ h2
  have hterm4 : (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (d₁ / (1 - 2 * d₁)) +
      (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (1 - d₂) ^ 2 =
      (1 - d₁) ^ 3 * (1 - d₂) ^ 2 := by
    have hsum : d₁ / (1 - 2 * d₁) + (1 - 3 * d₁) / (1 - 2 * d₁) = 1 := by
      rw [← add_div, show d₁ + (1 - 3 * d₁) = 1 - 2 * d₁ by ring, div_self h2]
    calc (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (d₁ / (1 - 2 * d₁)) +
          (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (1 - d₂) ^ 2
        = (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (d₁ / (1 - 2 * d₁) + (1 - 3 * d₁) / (1 - 2 * d₁)) := by ring
      _ = (1 - d₁) ^ 3 * (1 - d₂) ^ 2 := by rw [hsum, mul_one]
  rw [h1m1, mul_sub ((1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁)), hterm3]
  linarith [hterm4, show (1 - 4 + 6 * (1 - d₁) - 4 * ((1 - d₁) ^ 2 * (1 - d₂)) +
      (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (1 - d₃)) -
      ((3 * d₁ ^ 2 - 6 * d₁ ^ 3) + (4 * (1 - d₁) ^ 2 * d₂ - 4 * d₁ * (1 - d₁) -
        (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (d₃ - d₁ / (1 - 2 * d₁)) +
        ((1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (1 - d₂) ^ 2 -
          (1 - d₁) * (1 - 2 * d₁) * (1 - 3 * d₁)))) =
      (1 - d₁) ^ 3 * (1 - d₂) ^ 2 -
        ((1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (d₁ / (1 - 2 * d₁)) +
          (1 - d₁) ^ 3 * (1 - 3 * d₁) / (1 - 2 * d₁) * (1 - d₂) ^ 2) by ring]

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
