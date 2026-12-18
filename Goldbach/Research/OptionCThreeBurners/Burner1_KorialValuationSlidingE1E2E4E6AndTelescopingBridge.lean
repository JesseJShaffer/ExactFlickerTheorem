import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
import ExactSpecies.ExactSpecies_canonicalDefinitions
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
  (shadow_depth_eq_primeEX)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flexp flog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
  (flexp_eq_factorial)
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
  (flog_bracket factorialRuler)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec primorialUpTo derivedGeneratorFinset isFirstOwner_self_iff_prime primorialUpTo_pos)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  (primorialLighthouse factorialLighthouse primorialLighthouse_dvd_factorialLighthouse)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
  (factorialAnchorGamma)

section

/-!
# Burner 1 (Goldbach / Master Anchor Core) — Carbon/Astra Stage 2: K-orial Fractional-Power Calculus, `E1` `2·P_{n+1}` Horizon, `E2` Boundary-Carry Valuation + All-14 Species, `E6` `N! → (N+1)!` Bifurcation, & `E4/B3` Maximal Aligned Factorial Telescoping (`v3.88.0`)

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean, zero forbidden tokens) formalizing
Stage 2 (`StageD5CarbonStages234Lab_v388`, `W1`).
-/

private theorem nat_sub_lt_of_lt_add {a b c : ℕ} (hab : a ≤ b) (h : b < a + c) : b - a < c :=
  (Nat.sub_lt_iff_lt_add hab).mpr (by linarith)

private theorem nat_sub_le_of_le_add {a b c : ℕ} (h : b ≤ a + c) : b - a ≤ c :=
  Nat.sub_le_iff_le_add.mpr (by linarith)

/-! ## Section 1: K-orial Fractional-Power Block Calculus, Window Sliding & Floor-Plus-Carry -/

/-- Rising K-orial product `K(a, k) = ∏_{i = 0}^{k - 1} (a + i)`. -/
def korialProd (a k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (a + i)

theorem korialProd_zero (a : ℕ) : korialProd a 0 = 1 := by
  simp [korialProd]

theorem korialProd_succ (a k : ℕ) : korialProd a (k + 1) = korialProd a k * (a + k) := by
  unfold korialProd
  rw [Finset.prod_range_succ]

theorem korialProd_pos {a : ℕ} (ha : 1 ≤ a) (k : ℕ) : 1 ≤ korialProd a k := by
  induction k with
  | zero => simp [korialProd]
  | succ k ih =>
    rw [korialProd_succ]
    exact Nat.mul_pos ih (by linarith)

theorem korialProd_one_eq_factorial (k : ℕ) : korialProd 1 k = k.factorial := by
  induction k with
  | zero => simp [korialProd]
  | succ k ih =>
    rw [korialProd_succ, ih, Nat.factorial_succ]
    ring

theorem korialProd_add (a j m : ℕ) :
    korialProd a j * korialProd (a + j) m = korialProd a (j + m) := by
  induction m with
  | zero => simp [korialProd]
  | succ m ih =>
    rw [← Nat.add_assoc, korialProd_succ, korialProd_succ, ← ih, mul_assoc, Nat.add_assoc]

/-- Exact block factorization `K(a, j) * K(a + j, k - j) = K(a, k)` for `j ≤ k`. -/
theorem korialProd_split {a j k : ℕ} (hjk : j ≤ k) :
    korialProd a j * korialProd (a + j) (k - j) = korialProd a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  exact korialProd_add a j m

/-- Exact window-sliding law `a * K(a + 1, k) = (a + k) * K(a, k)`. -/
theorem korialProd_slide_eq (a k : ℕ) :
    a * korialProd (a + 1) k = (a + k) * korialProd a k := by
  induction k with
  | zero => simp [korialProd]
  | succ k ih =>
    rw [korialProd_succ, korialProd_succ]
    have h1 : a * (korialProd (a + 1) k * (a + 1 + k)) =
        (a * korialProd (a + 1) k) * (a + 1 + k) := by ring
    rw [h1, ih]
    ring

private theorem korialProd_block_pow_le {a j m : ℕ} :
    korialProd a j ^ m ≤ korialProd (a + j) m ^ j := by
  have hL : korialProd a j ≤ (a + j) ^ j := by
    unfold korialProd
    calc ∏ i ∈ Finset.range j, (a + i)
        ≤ ∏ _i ∈ Finset.range j, (a + j) :=
          Finset.prod_le_prod fun i hi =>
            Nat.add_le_add_left (le_of_lt (Finset.mem_range.mp hi)) a
      _ = (a + j) ^ j := by simp
  have hR : (a + j) ^ m ≤ korialProd (a + j) m := by
    unfold korialProd
    calc (a + j) ^ m = ∏ _i ∈ Finset.range m, (a + j) := by simp
      _ ≤ ∏ i ∈ Finset.range m, (a + j + i) :=
          Finset.prod_le_prod fun i _ => Nat.le_add_right (a + j) i
  calc korialProd a j ^ m
      ≤ ((a + j) ^ j) ^ m := Nat.pow_le_pow_left hL m
    _ = ((a + j) ^ m) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ korialProd (a + j) m ^ j := Nat.pow_le_pow_left hR j

/-- Ordered fractional-power block bounds for `K(a, k)`:
    `D^k ≤ N^j`, `N^(k - j) ≤ U^k`, and `N^j ≤ K(a + k - j, j)^k` (`j ≤ k`). -/
theorem korialProd_ordered_block_bounds {a j k : ℕ} (hjk : j ≤ k) :
    korialProd a j ^ k ≤ korialProd a k ^ j ∧
    korialProd a k ^ (k - j) ≤ korialProd (a + j) (k - j) ^ k ∧
    korialProd a k ^ j ≤ korialProd (a + k - j) j ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  set D := korialProd a j
  set U := korialProd (a + j) m
  have hN : korialProd a (j + m) = D * U := (korialProd_add a j m).symm
  have hDU : D ^ m ≤ U ^ j := korialProd_block_pow_le
  have h1 : D ^ (j + m) ≤ (D * U) ^ j := by
    rw [pow_add, mul_pow]
    exact Nat.mul_le_mul_left (D ^ j) hDU
  have h2 : (D * U) ^ m ≤ U ^ (j + m) := by
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul_right (U ^ m) hDU
  have h3 : (D * U) ^ j ≤ korialProd (a + m) j ^ (j + m) := by
    have hsplit2 : korialProd a (j + m) = korialProd a m * korialProd (a + m) j := by
      rw [add_comm j m]; exact (korialProd_add a m j).symm
    rw [← hN, hsplit2, mul_pow, pow_add, mul_comm (korialProd (a + m) j ^ j)]
    exact Nat.mul_le_mul_right (korialProd (a + m) j ^ j) korialProd_block_pow_le
  have hidx : a + (j + m) - j = a + m := by
    rw [show a + (j + m) = (a + m) + j by ring, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · rwa [hN]
  · rwa [hN]
  · rw [hidx, hN]; exact h3

/-- Exact per-prime valuation sliding law:
    `v_q(K(a + 1, k)) + v_q(a) = v_q(K(a, k)) + v_q(a + k)` (`q` prime, `1 ≤ a`). -/
theorem korialProd_padicVal_slide {a k q : ℕ} (ha : 1 ≤ a) (hq : Nat.Prime q) :
    eDepthExec (korialProd (a + 1) k) q + eDepthExec a q =
      eDepthExec (korialProd a k) q + eDepthExec (a + k) q := by
  have h1 : 1 ≤ korialProd (a + 1) k := korialProd_pos (by linarith) k
  have h2 : 1 ≤ korialProd a k := korialProd_pos ha k
  have h3 : 1 ≤ a + k := by linarith
  have hL := eDepthExec_mul ha h1 hq
  have hR := eDepthExec_mul h3 h2 hq
  rw [korialProd_slide_eq a k] at hL
  linarith

/-- Exact depth-`e` floor-plus-carry identity for multiples of `m > 0` in `[a, a + k)`:
    `(a + k - 1)/m - (a - 1)/m = k/m + [(a - 1) % m + k % m ≥ m]`. -/
theorem interval_multiples_floor_plus_carry {a k m : ℕ} (ha : 1 ≤ a) (hm : 0 < m) :
    (a + k - 1) / m - (a - 1) / m =
      k / m + if m ≤ (a - 1) % m + k % m then 1 else 0 := by
  set u := a - 1
  have hu : a + k - 1 = u + k := by
    have h1 : a = u + 1 := (Nat.sub_add_cancel ha).symm
    rw [h1, show u + 1 + k = (u + k) + 1 by ring, Nat.add_sub_cancel]
  rw [hu, Nat.add_div hm]
  rw [show u / m + k / m + (if m ≤ u % m + k % m then 1 else 0) =
    u / m + (k / m + if m ≤ u % m + k % m then 1 else 0) by ring,
    Nat.add_sub_cancel_left]

/-! ## Section 2: `E1` Linear `2·P_{n+1}` Complete-Residual Horizon Theorem -/

/-- **`E1` Linear `2·P_{n+1}` Complete-Residual Horizon:**
    Every composite `x` with `2 ≤ x < 2 * p_next` has ALL prime divisors strictly below `p_next`
    (so dividing out all primes `< p_next` leaves residual cofactor `1`). -/
theorem e1_composite_complete_factor_below_two_nextPrime {p_next x q : ℕ}
    (hx2 : 2 ≤ x) (hcomp : ¬ Nat.Prime x) (hlt : x < 2 * p_next)
    (hq : Nat.Prime q) (hqx : q ∣ x) : q < p_next := by
  obtain ⟨c, hxc⟩ := hqx
  have hc_ne0 : c ≠ 0 := by
    intro hc0; rw [hc0, mul_zero] at hxc; linarith
  have hc_ne1 : c ≠ 1 := by
    intro hc1; rw [hc1, mul_one] at hxc; exact hcomp (hxc ▸ hq)
  have hc2 : 2 ≤ c := by
    rcases c with _ | _ | c'
    · exact False.elim (hc_ne0 rfl)
    · exact False.elim (hc_ne1 rfl)
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c'))
  have h2q : 2 * q ≤ x := by
    rw [hxc]; exact (Nat.mul_le_mul_right q hc2).trans_eq (mul_comm c q)
  linarith

/-- Sharpness of the `E1` horizon at `2 * p_next`: it is composite with unseen prime factor `p_next`. -/
theorem e1_sharp_at_two_nextPrime {p_next : ℕ} (hp : Nat.Prime p_next) :
    ¬ Nat.Prime (2 * p_next) ∧ p_next ∣ 2 * p_next := by
  refine ⟨Nat.not_prime_mul (by norm_num) hp.ne_one, dvd_mul_left p_next 2⟩

/-! ## Section 3: `E2` Boundary-Carry Valuation Branch & Exact `UNIT + 13` Species Witnesses -/

/-- **`E2` Boundary-Carry Valuation Theorem (completing `StaticValuationBitmap.padicVal_wave_freeze_of_lt`):**
    Whenever `p ^ L_p ∣ r` where `L_p = eDepthExec A p` (covering BOTH `r = 0, t > 0` AND
    `r > 0, eDepthExec A p ≤ eDepthExec r p`), the exact valuation at `t * A + r` is
    `L_p + eDepthExec (t * (A / p ^ L_p) + r / p ^ L_p) p`. -/
theorem e2_padicVal_boundary_carry {A t r p : ℕ} (hp : Nat.Prime p)
    (hA : 1 ≤ A) (hx : 1 ≤ t * A + r) (hr : p ^ eDepthExec A p ∣ r) :
    eDepthExec (t * A + r) p =
      eDepthExec A p +
        eDepthExec (t * (A / p ^ eDepthExec A p) + r / p ^ eDepthExec A p) p := by
  set L := eDepthExec A p
  have hpow_pos : 1 ≤ p ^ L := Nat.one_le_pow L p hp.pos
  have hA_dvd : p ^ L ∣ A := (eDepthExec_spec hA hp.two_le).1
  have hfac : t * A + r = p ^ L * (t * (A / p ^ L) + r / p ^ L) := by
    rw [mul_add, ← mul_assoc, mul_comm (p ^ L) t, mul_assoc,
      Nat.mul_div_cancel' hA_dvd, Nat.mul_div_cancel' hr]
  have hq_pos : 1 ≤ t * (A / p ^ L) + r / p ^ L := by
    by_contra h0
    have hz : t * (A / p ^ L) + r / p ^ L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hfac
    linarith
  have hpow_depth : eDepthExec (p ^ L) p = L := by
    rw [← shadow_depth_eq_primeEX hp hpow_pos]
    exact (LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge.vpNat_eq_iff hp.two_le hpow_pos).mpr
      ⟨dvd_refl _, fun hd => by
        have hle : p ^ (L + 1) ≤ p ^ L := Nat.le_of_dvd hpow_pos hd
        have hlt : p ^ L < p ^ (L + 1) := by
          rw [pow_succ]; exact lt_mul_of_one_lt_right hpow_pos hp.one_lt
        exact Nat.not_le_of_gt hlt hle⟩
  rw [hfac, eDepthExec_mul hpow_pos hq_pos hp, hpow_depth]

/-- Explicit `E2` regression control (`A = 24, r = 8, p = 2, t = 1`):
    boundary carry gives exact `v_2(32) = 5`, strictly refuting naive frozen depth `v_2(24) = 3`. -/
theorem e2_boundary_carry_regression_24_8 :
    eDepthExec (1 * 24 + 8) 2 = 5 ∧ eDepthExec 24 2 = 3 ∧ eDepthExec (1 * 24 + 8) 2 ≠ eDepthExec 24 2 := by
  have h24 : eDepthExec 24 2 = 3 := by
    rw [← shadow_depth_eq_primeEX Nat.prime_two (by norm_num)]
    exact (LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge.vpNat_eq_iff (by norm_num) (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩
  have h32 : eDepthExec (1 * 24 + 8) 2 = 5 := by
    rw [← shadow_depth_eq_primeEX Nat.prime_two (by norm_num)]
    exact (LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge.vpNat_eq_iff (by norm_num) (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩
  exact ⟨h32, h24, by rw [h32, h24]; norm_num⟩

/-- Complete surjective classification of `UNIT` + all `13` nonunit `ExactSpecies14` classes via
    canonical `IndexedRSC5Tuple` coordinates plus direct integer evaluation on `{1, 2, 4, 6, 8, 12, 16, 24, 32, 36}`. -/
theorem e2_exactSpecies14_all14_classification :
    (exactSpeciesOf 1 = ExactSpecies14.UNIT ∧
     exactSpeciesOf 2 = ExactSpecies14.P_A ∧
     exactSpeciesOf 4 = ExactSpecies14.SQ_A ∧
     exactSpeciesOf 6 = ExactSpecies14.P_B ∧
     exactSpeciesOf 8 = ExactSpecies14.C_A ∧
     exactSpeciesOf 12 = ExactSpecies14.P_SQ ∧
     exactSpeciesOf 16 = ExactSpecies14.SQ_B ∧
     exactSpeciesOf 24 = ExactSpecies14.P_C ∧
     exactSpeciesOf 32 = ExactSpecies14.SQ_A_C_A ∧
     exactSpeciesOf 36 = ExactSpecies14.SQ_SQ) ∧
    (classify5Tuple ⟨0, 1, 1, 1, 1, 0, 1⟩ = ExactSpecies14.SQ_C ∧
     classify5Tuple ⟨0, 1, 0, 1, 0, 1, 2⟩ = ExactSpecies14.SQ_B_C_A ∧
     classify5Tuple ⟨0, 0, 0, 2, 2, 0, 0⟩ = ExactSpecies14.C_C ∧
     classify5Tuple ⟨1, 1, 1, 1, 1, 0, 1⟩ = ExactSpecies14.P_SQ_C) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## Section 4: `E6` Exact `N! → (N + 1)!` Prime-vs-Composite Bifurcation Law -/

private theorem derivedGeneratorFinset_succ (N : ℕ) :
    derivedGeneratorFinset (N + 1) =
      if Nat.Prime (N + 1) then insert (N + 1) (derivedGeneratorFinset N)
      else derivedGeneratorFinset N := by
  by_cases hp : Nat.Prime (N + 1)
  · rw [ite_eq_left hp]
    ext d
    simp only [derivedGeneratorFinset, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc,
      isFirstOwner_self_iff_prime]
    constructor
    · rintro ⟨⟨hd2, hdle⟩, hdp⟩
      rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd2, Nat.lt_succ_iff.mp hlt⟩, hdp⟩
    · rintro (rfl | ⟨⟨hd2, hdle⟩, hdp⟩)
      · exact ⟨⟨hp.two_le, le_rfl⟩, hp⟩
      · exact ⟨⟨hd2, hdle.trans (Nat.le_succ N)⟩, hdp⟩
  · rw [ite_eq_right hp]
    ext d
    simp only [derivedGeneratorFinset, Finset.mem_filter, Finset.mem_Icc, isFirstOwner_self_iff_prime]
    constructor
    · rintro ⟨⟨hd2, hdle⟩, hdp⟩
      rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
      · exact False.elim (hp hdp)
      · exact ⟨⟨hd2, Nat.lt_succ_iff.mp hlt⟩, hdp⟩
    · rintro ⟨⟨hd2, hdle⟩, hdp⟩
      exact ⟨⟨hd2, hdle.trans (Nat.le_succ N)⟩, hdp⟩

/-- **`E6` Exact `N! → (N + 1)!` Prime-vs-Composite Bifurcation Law:**
    - If `N + 1` is prime: `primorialLighthouse (N + 1) = (N + 1) * primorialLighthouse N` and
      `factorialAnchorGamma (N + 1) = factorialAnchorGamma N` (gamorial multiplier fixed).
    - If `N + 1` is composite (or `1`): `primorialLighthouse (N + 1) = primorialLighthouse N`
      (zero coprime-density thinning!) and `factorialAnchorGamma (N + 1) = (N + 1) * factorialAnchorGamma N`. -/
theorem e6_factorial_primorial_bifurcation (N : ℕ) :
    (Nat.Prime (N + 1) →
      primorialLighthouse (N + 1) = (N + 1) * primorialLighthouse N ∧
      factorialAnchorGamma (N + 1) = factorialAnchorGamma N) ∧
    (¬ Nat.Prime (N + 1) →
      primorialLighthouse (N + 1) = primorialLighthouse N ∧
      factorialAnchorGamma (N + 1) = (N + 1) * factorialAnchorGamma N) := by
  have hW_pos : 0 < primorialLighthouse N := primorialUpTo_pos N
  have hmulN : factorialAnchorGamma N * primorialLighthouse N = factorialLighthouse N :=
    Nat.div_mul_cancel (primorialLighthouse_dvd_factorialLighthouse N)
  have hmulN1 : factorialAnchorGamma (N + 1) * primorialLighthouse (N + 1) = factorialLighthouse (N + 1) :=
    Nat.div_mul_cancel (primorialLighthouse_dvd_factorialLighthouse (N + 1))
  have hfac_step : factorialLighthouse (N + 1) = (N + 1) * factorialLighthouse N := rfl
  have hnotmem : N + 1 ∉ derivedGeneratorFinset N := by
    intro hmem
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    exact Nat.not_succ_le_self N hle
  constructor
  · intro hp
    have hW1 : primorialLighthouse (N + 1) = (N + 1) * primorialLighthouse N := by
      change primorialUpTo (N + 1) = (N + 1) * primorialUpTo N
      unfold primorialUpTo
      rw [derivedGeneratorFinset_succ, ite_eq_left hp, Finset.prod_insert hnotmem]
    refine ⟨hW1, ?_⟩
    have hpos1 : 0 < (N + 1) * primorialLighthouse N := Nat.mul_pos (Nat.succ_pos N) hW_pos
    apply Nat.eq_of_mul_eq_mul_right hpos1
    rw [← hW1, hmulN1, hfac_step, ← hmulN, hW1]
    ring
  · intro hnp
    have hW1 : primorialLighthouse (N + 1) = primorialLighthouse N := by
      change primorialUpTo (N + 1) = primorialUpTo N
      unfold primorialUpTo
      rw [derivedGeneratorFinset_succ, ite_eq_right hnp]
    refine ⟨hW1, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hW_pos
    rw [← hW1, hmulN1, hfac_step, ← hmulN, hW1]
    ring

/-! ## Section 5: `E4 + B3` Maximal Aligned Factorial Telescoping & Uncovered-Edge Cap -/

/-- Exact aligned tile list of length `cnt` starting at `s0` with step `step = k!`. -/
def alignedWaveTiles (k s0 step : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | cnt + 1 => (k, s0, s0 + step) :: alignedWaveTiles k (s0 + step) step cnt

private theorem alignedWaveTiles_length (k s0 step cnt : ℕ) :
    (alignedWaveTiles k s0 step cnt).length = cnt := by
  induction cnt generalizing s0 with
  | zero => rfl
  | succ cnt ih => simp [alignedWaveTiles, ih]

private theorem alignedWaveTiles_sum_weight (g : ℕ → ℤ) (k s0 step cnt : ℕ) :
    ((alignedWaveTiles k s0 step cnt).map fun t => ∑ x ∈ Finset.Ico t.2.1 t.2.2, g x).sum =
      ∑ x ∈ Finset.Ico s0 (s0 + cnt * step), g x := by
  induction cnt generalizing s0 with
  | zero => simp [alignedWaveTiles]
  | succ cnt ih =>
    simp only [alignedWaveTiles, List.map_cons, List.sum_cons, ih]
    have h1 : s0 ≤ s0 + step := Nat.le_add_right s0 step
    have h2 : s0 + step ≤ s0 + (cnt + 1) * step := by
      rw [add_mul, one_mul, show s0 + (cnt * step + step) = s0 + step + cnt * step by ring]
      exact Nat.le_add_right _ _
    have heq : s0 + step + cnt * step = s0 + (cnt + 1) * step := by ring
    rw [heq]
    exact Finset.sum_Ico_consecutive g h1 h2

private theorem alignedWaveTiles_all_valid {k s0 step cnt : ℕ}
    (hstep : step = k.factorial) (hdiv : step ∣ s0) :
    ∀ t ∈ alignedWaveTiles k s0 step cnt,
      t.1 = k ∧ t.2.2 = t.2.1 + k.factorial ∧ k.factorial ∣ t.2.1 := by
  induction cnt generalizing s0 with
  | zero => intro _ hm; simp [alignedWaveTiles] at hm
  | succ cnt ih =>
    intro t hm
    simp only [alignedWaveTiles, List.mem_cons] at hm
    rcases hm with rfl | htail
    · exact ⟨rfl, by rw [hstep], hstep ▸ hdiv⟩
    · exact ih (dvd_add hdiv (dvd_refl step)) t htail

/-- **`E4` Constructive Maximal Aligned Factorial Telescoping (`maxK! → … → 1!`):**
    Climbs on the left, emits complete aligned `maxK!`-waves in the symmetric core, and descends on the right. -/
def factTelescope : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | 1, a, b => alignedWaveTiles 1 a 1 (b - a)
  | k + 2, a, b =>
    let step := (k + 2).factorial
    let first := ((a + step - 1) / step) * step
    let last := (b / step) * step
    if first < last then
      factTelescope (k + 1) a first ++
      alignedWaveTiles (k + 2) first step ((last - first) / step) ++
      factTelescope (k + 1) last b
    else
      factTelescope (k + 1) a b

private theorem ceil_div_mul_bounds {a step : ℕ} (hs : 0 < step) :
    a ≤ ((a + step - 1) / step) * step ∧ ((a + step - 1) / step) * step < a + step := by
  have h1 : 1 ≤ a + step := (Nat.le_add_left 1 _).trans (Nat.add_le_add_left hs a)
  have hdm : ((a + step - 1) / step) * step + (a + step - 1) % step = a + step - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (a + step - 1) step
  have hlt := Nat.mod_lt (a + step - 1) hs
  have hcan := Nat.sub_add_cancel h1
  have hle : ((a + step - 1) / step) * step ≤ a + step - 1 := Nat.div_mul_le_self (a + step - 1) step
  exact ⟨by linarith, lt_of_le_of_lt hle (by linarith)⟩

private theorem floor_div_mul_bounds {b step : ℕ} (hs : 0 < step) :
    (b / step) * step ≤ b ∧ b < (b / step) * step + step := by
  have hdm : (b / step) * step + b % step = b := by
    rw [mul_comm]; exact Nat.div_add_mod b step
  have hlt := Nat.mod_lt b hs
  exact ⟨Nat.div_mul_le_self b step, by linarith⟩

/-- Every tile emitted by `factTelescope maxK a b` is a valid aligned `k!`-wave (`1 ≤ k ≤ maxK`). -/
theorem factTelescope_all_aligned (maxK a b : ℕ) :
    ∀ t ∈ factTelescope maxK a b,
      1 ≤ t.1 ∧ t.1 ≤ maxK ∧ t.2.2 = t.2.1 + t.1.factorial ∧ t.1.factorial ∣ t.2.1 := by
  induction maxK generalizing a b with
  | zero => intro _ hm; simp [factTelescope] at hm
  | succ k ih =>
    cases k with
    | zero =>
      intro t hm
      have hv := alignedWaveTiles_all_valid (k := 1) (s0 := a) (step := 1) (cnt := b - a)
        rfl (one_dvd a) t hm
      rw [hv.1]
      exact ⟨le_rfl, le_rfl, hv.2.1, hv.2.2⟩
    | succ k' =>
      intro t hm
      simp only [factTelescope] at hm
      set step := (k' + 2).factorial
      set first := ((a + step - 1) / step) * step
      set last := (b / step) * step
      by_cases hfl : first < last
      · rw [ite_eq_left hfl] at hm
        simp only [List.mem_append] at hm
        rcases hm with (hL | hM) | hR
        · have h := ih a first t hL; exact ⟨h.1, h.2.1.trans (Nat.le_succ _), h.2.2⟩
        · have hv := alignedWaveTiles_all_valid (k := k' + 2) (s0 := first) (step := step)
            (cnt := (last - first) / step) rfl (dvd_mul_left step _) t hM
          rw [hv.1]
          exact ⟨by norm_num, le_rfl, hv.2.1, hv.2.2⟩
        · have h := ih last b t hR; exact ⟨h.1, h.2.1.trans (Nat.le_succ _), h.2.2⟩
      · rw [ite_eq_right hfl] at hm
        have h := ih a b t hm
        exact ⟨h.1, h.2.1.trans (Nat.le_succ _), h.2.2⟩

/-- Exact weighted sum conservation across `factTelescope maxK a b` for ANY `g : ℕ → ℤ` (`1 ≤ maxK`, `a ≤ b`). -/
theorem factTelescope_weighted_sum_eq (g : ℕ → ℤ) {maxK a b : ℕ}
    (hk : 1 ≤ maxK) (hab : a ≤ b) :
    ((factTelescope maxK a b).map fun t => ∑ x ∈ Finset.Ico t.2.1 t.2.2, g x).sum =
      ∑ x ∈ Finset.Ico a b, g x := by
  induction maxK generalizing a b with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [factTelescope]
      rw [alignedWaveTiles_sum_weight, mul_one, Nat.add_sub_cancel' hab]
    | succ k' =>
      simp only [factTelescope]
      set step := (k' + 2).factorial
      have hstep_pos : 0 < step := Nat.factorial_pos (k' + 2)
      set first := ((a + step - 1) / step) * step
      set last := (b / step) * step
      by_cases hfl : first < last
      · rw [ite_eq_left hfl, List.map_append, List.map_append, List.sum_append, List.sum_append]
        have haf : a ≤ first := (ceil_div_mul_bounds hstep_pos).1
        have hlb : last ≤ b := (floor_div_mul_bounds hstep_pos).1
        have hdvd_diff : step ∣ last - first := Nat.dvd_sub (dvd_mul_left step _) (dvd_mul_left step _)
        rw [ih (Nat.succ_pos k') haf, alignedWaveTiles_sum_weight,
          Nat.div_mul_cancel hdvd_diff, Nat.add_sub_cancel' hfl.le, ih (Nat.succ_pos k') hlb]
        rw [Finset.sum_Ico_consecutive g haf hfl.le,
          Finset.sum_Ico_consecutive g (haf.trans hfl.le) hlb]
      · rw [ite_eq_right hfl]
        exact ih (Nat.succ_pos k') hab

private theorem factTelescope_self_len (n x : ℕ) : (factTelescope n x x).length = 0 := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    cases m with
    | zero => simp [factTelescope, alignedWaveTiles]
    | succ m' =>
      simp only [factTelescope]
      set st := (m' + 2).factorial
      have hst : 0 < st := Nat.factorial_pos (m' + 2)
      have hge : ¬ ((x + st - 1) / st) * st < (x / st) * st := by
        linarith [(ceil_div_mul_bounds (a := x) hst).1, (floor_div_mul_bounds (b := x) hst).1]
      rw [ite_eq_right hge]
      exact ihm

private theorem factTelescope_rightAligned_len :
    ∀ (k a b : ℕ), 1 ≤ k → a ≤ b → (k + 1).factorial ∣ b → b - a < (k + 1).factorial →
      2 * (factTelescope k a b).length ≤ k * (k + 1) := by
  intro k
  induction k with
  | zero => intro _ _ hk; exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ k ih =>
    cases k with
    | zero =>
      intro a b _ _ _ hlt
      simp only [factTelescope, alignedWaveTiles_length]
      have h2 : (1 + 1).factorial = 2 := by norm_num [Nat.factorial]
      rw [h2] at hlt
      linarith
    | succ k' =>
      intro a b _ hab hdiv hlt
      simp only [factTelescope]
      set step := (k' + 2).factorial
      have hstep_pos : 0 < step := Nat.factorial_pos (k' + 2)
      have hstep_dvd_b : step ∣ b :=
        dvd_trans (by rw [Nat.factorial_succ]; exact dvd_mul_left step (k' + 3)) hdiv
      have hlast : (b / step) * step = b := Nat.div_mul_cancel hstep_dvd_b
      set first := ((a + step - 1) / step) * step
      have haf := ceil_div_mul_bounds (a := a) hstep_pos
      by_cases hfl : first < (b / step) * step
      · rw [ite_eq_left hfl, hlast, List.length_append, List.length_append, alignedWaveTiles_length]
        have hL_len := ih a first (Nat.succ_pos k') haf.1 (dvd_mul_left step _)
          (nat_sub_lt_of_lt_add haf.1 haf.2)
        have hM_lt : (b - first) / step < k' + 3 := by
          apply (Nat.div_lt_iff_lt_mul hstep_pos).mpr
          rw [← Nat.factorial_succ (k' + 2)]
          exact lt_of_le_of_lt (Nat.sub_le_sub_left haf.1 b) hlt
        have hM_le : (b - first) / step ≤ k' + 2 := Nat.lt_succ_iff.mp hM_lt
        rw [factTelescope_self_len, add_zero]
        nlinarith
      · rw [ite_eq_right hfl]
        have hb_le_first : b ≤ first := by linarith [hlast]
        have hdiff_lt : b - a < step := nat_sub_lt_of_lt_add hab (lt_of_le_of_lt hb_le_first haf.2)
        have hsub := ih a b (Nat.succ_pos k') hab hstep_dvd_b hdiff_lt
        nlinarith

private theorem factTelescope_leftAligned_len :
    ∀ (k a b : ℕ), 1 ≤ k → a ≤ b → (k + 1).factorial ∣ a → b - a < (k + 1).factorial →
      2 * (factTelescope k a b).length ≤ k * (k + 1) := by
  intro k
  induction k with
  | zero => intro _ _ hk; exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ k ih =>
    cases k with
    | zero =>
      intro a b _ _ _ hlt
      simp only [factTelescope, alignedWaveTiles_length]
      have h2 : (1 + 1).factorial = 2 := by norm_num [Nat.factorial]
      rw [h2] at hlt
      linarith
    | succ k' =>
      intro a b _ hab hdiv hlt
      simp only [factTelescope]
      set step := (k' + 2).factorial
      have hstep_pos : 0 < step := Nat.factorial_pos (k' + 2)
      have hstep_dvd_a : step ∣ a :=
        dvd_trans (by rw [Nat.factorial_succ]; exact dvd_mul_left step (k' + 3)) hdiv
      have hfirst : ((a + step - 1) / step) * step = a := by
        obtain ⟨q, rfl⟩ := hstep_dvd_a
        have hnum : step * q + step - 1 = step * q + (step - 1) := Nat.add_sub_assoc hstep_pos (step * q)
        rw [hnum, Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (Nat.sub_lt hstep_pos Nat.zero_lt_one),
          add_zero, mul_comm]
      set last := (b / step) * step
      have hlb := floor_div_mul_bounds (b := b) hstep_pos
      by_cases hfl : ((a + step - 1) / step) * step < last
      · rw [ite_eq_left hfl, hfirst, List.length_append, List.length_append, alignedWaveTiles_length]
        have hR_len := ih last b (Nat.succ_pos k') hlb.1 (dvd_mul_left step _)
          (nat_sub_lt_of_lt_add hlb.1 hlb.2)
        have hM_lt : (last - a) / step < k' + 3 := by
          apply (Nat.div_lt_iff_lt_mul hstep_pos).mpr
          rw [← Nat.factorial_succ (k' + 2)]
          exact lt_of_le_of_lt (Nat.sub_le_sub_right hlb.1 a) hlt
        have hM_le : (last - a) / step ≤ k' + 2 := Nat.lt_succ_iff.mp hM_lt
        rw [factTelescope_self_len, zero_add]
        nlinarith
      · rw [ite_eq_right hfl]
        have hlast_le_a : last ≤ a := by linarith [hfirst]
        have hdiff_lt : b - a < step := nat_sub_lt_of_lt_add hab (lt_of_lt_of_le hlb.2 (Nat.add_le_add_right hlast_le_a step))
        have hsub := ih a b (Nat.succ_pos k') hab hstep_dvd_a hdiff_lt
        nlinarith

/-- General tile-count bound for `factTelescope`: for `1 ≤ k`, `1 ≤ m`, `a ≤ b`,
    if `b - a < m * k!` then `(factTelescope k a b).length ≤ (m - 1) + (k - 1) * k`. -/
theorem factTelescope_len_le_general :
    ∀ (k m a b : ℕ), 1 ≤ k → 1 ≤ m → a ≤ b → b - a < m * k.factorial →
      (factTelescope k a b).length ≤ (m - 1) + (k - 1) * k := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ k ih =>
    cases k with
    | zero =>
      intro m a b _ _ _ hlt
      simp only [factTelescope, alignedWaveTiles_length, Nat.sub_self, zero_mul, add_zero]
      have hlt' : b - a < m := by simpa [Nat.factorial] using hlt
      exact Nat.le_sub_one_of_lt hlt'
    | succ k' =>
      intro m a b _ hm hab hlt
      simp only [factTelescope]
      set step := (k' + 2).factorial
      have hstep_pos : 0 < step := Nat.factorial_pos (k' + 2)
      set first := ((a + step - 1) / step) * step
      set last := (b / step) * step
      have haf := ceil_div_mul_bounds (a := a) hstep_pos
      have hlb := floor_div_mul_bounds (b := b) hstep_pos
      by_cases hfl : first < last
      · rw [ite_eq_left hfl, List.length_append, List.length_append, alignedWaveTiles_length]
        have hL := factTelescope_rightAligned_len (k' + 1) a first (Nat.succ_pos k') haf.1
          (dvd_mul_left step _) (nat_sub_lt_of_lt_add haf.1 haf.2)
        have hR := factTelescope_leftAligned_len (k' + 1) last b (Nat.succ_pos k') hlb.1
          (dvd_mul_left step _) (nat_sub_lt_of_lt_add hlb.1 hlb.2)
        have hM_lt : (last - first) / step < m := by
          apply (Nat.div_lt_iff_lt_mul hstep_pos).mpr
          have hsub : last - first ≤ b - a :=
            (Nat.sub_le_sub_right hlb.1 first).trans (Nat.sub_le_sub_left haf.1 b)
          exact lt_of_le_of_lt hsub hlt
        have hM_le : (last - first) / step ≤ m - 1 := Nat.le_sub_one_of_lt hM_lt
        have hsubk : (k' + 2) - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
        rw [hsubk]
        nlinarith
      · rw [ite_eq_right hfl]
        have hsubk : (k' + 2) - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
        rw [hsubk]
        rcases Nat.eq_or_lt_of_le hm with rfl | hm2
        · have hlt' : b - a < (k' + 2) * (k' + 1).factorial := by
            rw [← Nat.factorial_succ (k' + 1)]; simpa using hlt
          have hrec := ih (k' + 2) a b (Nat.succ_pos k') (by linarith) hab hlt'
          have h1 : (k' + 1) - 1 = k' := Nat.add_sub_cancel k' 1
          have h2 : (k' + 2) - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
          rw [h1, h2] at hrec
          nlinarith
        · have hle : last ≤ first := Nat.le_of_not_lt hfl
          have hf_lt : first < a + step := haf.2
          have hb_lt1 : b < last + step := hlb.2
          have hb_lt : b < a + 2 * step := by linarith
          have hdiff_lt : b - a < 2 * step := nat_sub_lt_of_lt_add hab hb_lt
          have hlt' : b - a < (2 * (k' + 2)) * (k' + 1).factorial := by
            rw [mul_assoc, ← Nat.factorial_succ (k' + 1)]; exact hdiff_lt
          have hrec := ih (2 * (k' + 2)) a b (Nat.succ_pos k') (by linarith) hab hlt'
          have h1 : (k' + 1) - 1 = k' := Nat.add_sub_cancel k' 1
          rw [h1] at hrec
          have h2 : 2 * (k' + 2) - 1 = 2 * k' + 3 := by
            rw [show 2 * (k' + 2) = (2 * k' + 3) + 1 by ring, Nat.add_sub_cancel]
          rw [h2] at hrec
          have hm_sub : 1 ≤ m - 1 := Nat.le_sub_of_add_le (by linarith)
          nlinarith

/-- **`B3` Maximal Factorial Telescoping Tile Bound:**
    Setting `maxK = flog (b - a)` (with `a < b`), every `[a, b)` decomposes into at most `(flog (b - a))^2`
    aligned factorial tiles! -/
theorem b3_factTelescope_card_le_flog_sq {a b : ℕ} (hab : a < b) :
    (factTelescope (flog (b - a)) a b).length ≤ flog (b - a) * flog (b - a) := by
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
  have hbr := flog_bracket hpos
  have hf1 : 1 ≤ flog (b - a) := factorialRuler.start hpos
  have hlt : b - a < (flog (b - a) + 1) * (flog (b - a)).factorial := by
    rw [← Nat.factorial_succ, ← flexp_eq_factorial]
    exact hbr.2
  have hgen := factTelescope_len_le_general (flog (b - a)) (flog (b - a) + 1) a b
    hf1 (Nat.succ_pos _) hab.le hlt
  have hsub1 : flog (b - a) + 1 - 1 = flog (b - a) := Nat.add_sub_cancel _ 1
  rw [hsub1] at hgen
  have hmul : flog (b - a) + (flog (b - a) - 1) * flog (b - a) = flog (b - a) * flog (b - a) := by
    have hadd : 1 + (flog (b - a) - 1) = flog (b - a) := by
      rw [add_comm]; exact Nat.sub_add_cancel hf1
    calc flog (b - a) + (flog (b - a) - 1) * flog (b - a)
        = (1 + (flog (b - a) - 1)) * flog (b - a) := by ring
      _ = flog (b - a) * flog (b - a) := by rw [hadd]
  linarith

/-- **`B3` Uncovered-Edge Bound Outside Complete `k0!`-Waves:**
    For any level `k0` and any `[a, b)`, the total uncovered edge count outside complete `k0!`-aligned waves
    is at most `min (b - a) (2 * (k0! - 1))`. -/
theorem b3_uncovered_edge_bound (k0 a b : ℕ) :
    let step := k0.factorial
    let first := ((a + step - 1) / step) * step
    let last := (b / step) * step
    let uncovered := if first < last then (first - a) + (b - last) else b - a
    uncovered ≤ min (b - a) (2 * (step - 1)) := by
  dsimp only
  set step := k0.factorial
  have hstep_pos : 0 < step := Nat.factorial_pos k0
  set first := ((a + step - 1) / step) * step
  set last := (b / step) * step
  have haf := ceil_div_mul_bounds (a := a) hstep_pos
  have hlb := floor_div_mul_bounds (b := b) hstep_pos
  have hL_le : first - a ≤ step - 1 := Nat.le_sub_one_of_lt (nat_sub_lt_of_lt_add haf.1 haf.2)
  have hR_le : b - last ≤ step - 1 := Nat.le_sub_one_of_lt (nat_sub_lt_of_lt_add hlb.1 hlb.2)
  by_cases hfl : first < last
  · rw [ite_eq_left hfl, le_min_iff]
    refine ⟨?_, by linarith⟩
    have hsum : (first - a) + (last - first) + (b - last) = b - a := by
      have s1 : (first - a) + (last - first) = last - a := by
        rw [add_comm]; exact Nat.sub_add_sub_cancel hfl.le haf.1
      rw [s1, add_comm]
      exact Nat.sub_add_sub_cancel hlb.1 (haf.1.trans hfl.le)
    linarith
  · rw [ite_eq_right hfl, le_min_iff]
    refine ⟨le_rfl, ?_⟩
    have hle : last ≤ first := Nat.le_of_not_lt hfl
    have h1 : first ≤ a + (step - 1) := by
      have := Nat.add_le_add_left hL_le a
      rwa [Nat.add_sub_cancel' haf.1] at this
    have h2 : b ≤ last + (step - 1) := by
      have := Nat.add_le_add_left hR_le last
      rwa [Nat.add_sub_cancel' hlb.1] at this
    exact nat_sub_le_of_le_add (by linarith)

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge
