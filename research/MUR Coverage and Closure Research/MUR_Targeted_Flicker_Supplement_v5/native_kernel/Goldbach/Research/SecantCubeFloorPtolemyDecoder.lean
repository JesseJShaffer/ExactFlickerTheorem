module

public import Goldbach.SecantParabola
public import Goldbach.CayleyTrianglesPyelotomy
public import Goldbach.ExactFlickerGeneralizedGoldbachBinary
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import PrimePulseGenerator.PrimePulseGeneratorSource
public import Mathlib.NumberTheory.Bertrand

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.SecantCubeFloorPtolemyDecoder

@[expose] public section

open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Goldbach.limits.EvenToMidpointRelationships (MidpointWaveActivationWitness)

/-! # Secant Cube-Floor & Universal Odd-Prime Ptolemy Decoder (Pure Discrete `ℕ`) -/
-- SECTION 1: UNIVERSAL ODD-PRIME PTOLEMY / DUAL CAYLEY QUADRATIC DECODER
def secantW (M r : ℕ) : ℕ := M * M - r * r
def secantJ (q M r : ℕ) : ℕ := M * M + (q - 1) * (r * r)
def secantLegMinus (q M r : ℕ) : ℕ := (q - 4) * (r * r) + (M - r) * (M - r)
def secantLegPlus (q M r : ℕ) : ℕ := (q - 4) * (r * r) + (M + r) * (M + r)
def secantLegMinusNat (q M r : ℕ) : ℕ := (2 * q - 4) * (r * r) + (M - r) * (M - r)
def secantLegPlusNat (q M r : ℕ) : ℕ := (2 * q - 4) * (r * r) + (M + r) * (M + r)

private theorem secantW_add_eq (r s : ℕ) : secantW (r + s) r = s * (r + s + r) := by
  unfold secantW; rw [show (r + s) * (r + s) = s * (r + s + r) + r * r by ring, Nat.add_sub_cancel]

private theorem secantW_eq_secantProduct {M r : ℕ} (hrM : r ≤ M) :
    secantW M r = Goldbach.SecantParabola.secantProduct M r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  unfold Goldbach.SecantParabola.secantProduct
  rw [Nat.add_sub_cancel_left]
  exact secantW_add_eq r s

private theorem odd_prime_not_dvd_two {q : ℕ} (hq3 : 3 ≤ q) : ¬ (q ∣ 2) := fun hd =>
  Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by norm_num : 2 < 3) hq3)
    (Nat.le_of_dvd (by norm_num : 0 < 2) hd)

private theorem odd_prime_not_dvd_four {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : ¬ (q ∣ 4) := by
  intro hd
  have h22 : q ∣ 2 * 2 := hd
  rcases hq.dvd_mul.mp h22 with h2 | h2
  · exact odd_prime_not_dvd_two hq3 h2
  · exact odd_prime_not_dvd_two hq3 h2

private theorem prime_dvd_of_dvd_mul_self {q r : ℕ} (hq : Nat.Prime q) (h : q ∣ r * r) : q ∣ r := by
  rcases hq.dvd_mul.mp h with hr | hr <;> exact hr

private theorem prime_endpoint_decoder_core
    {q s r J Dm Dp : ℕ} (hq : Nat.Prime q)
    (hJ : q ∣ J ↔ q ∣ s * (s + 2 * r))
    (h_fwd_p : q ∣ (s + 2 * r) → q ∣ Dm)
    (h_bwd_p : q ∣ s → q ∣ Dm → q ∣ r)
    (h_fwd_s : q ∣ s → q ∣ Dp)
    (h_bwd_s : q ∣ (s + 2 * r) → q ∣ Dp → q ∣ r) :
    (q ∣ (s + 2 * r) ↔ q ∣ J ∧ q ∣ Dm) ∧
    (q ∣ s ↔ q ∣ J ∧ q ∣ Dp) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hqp; exact ⟨hJ.mpr (dvd_mul_of_dvd_right hqp s), h_fwd_p hqp⟩
    · rintro ⟨hJq, hDm⟩
      rcases hq.dvd_mul.mp (hJ.mp hJq) with hqs | hqp
      · exact dvd_add hqs (dvd_mul_of_dvd_right (h_bwd_p hqs hDm) 2)
      · exact hqp
  · constructor
    · intro hqs; exact ⟨hJ.mpr (dvd_mul_of_dvd_left hqs (s + 2 * r)), h_fwd_s hqs⟩
    · rintro ⟨hJq, hDp⟩
      rcases hq.dvd_mul.mp (hJ.mp hJq) with hqs | hqp
      · exact hqs
      · exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (h_bwd_s hqp hDp) 2)).mp hqp

private theorem secantLeg_decoder_of_mul_identities
    {q s r m J Dm Dp : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (hJ : q ∣ J ↔ q ∣ s * (s + 2 * r))
    (hMp : Dm + (s + 2 * r) * (4 * r) = (s + 2 * r) * (s + 2 * r) + q * (m * (r * r)))
    (hMs : Dm + 4 * (r * r) = s * s + q * (m * (r * r)))
    (hPs : Dp = s * (s + 4 * r) + q * (m * (r * r)))
    (hPp : Dp + 4 * (r * r) = (s + 2 * r) * (s + 2 * r) + q * (m * (r * r))) :
    (q ∣ (s + 2 * r) ↔ q ∣ J ∧ q ∣ Dm) ∧ (q ∣ s ↔ q ∣ J ∧ q ∣ Dp) := by
  have hnd4 : ¬ (q ∣ 4) := odd_prime_not_dvd_four hq hq3
  refine prime_endpoint_decoder_core hq hJ ?_ ?_ ?_ ?_
  · intro hqp
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqp (4 * r))).mp
      (hMp.symm ▸ dvd_add (dvd_mul_of_dvd_left hqp _) (dvd_mul_right q _))
  · intro hqs hDm
    have h4r2 : q ∣ 4 * (r * r) := (Nat.dvd_add_right hDm).mp
      (hMs.symm ▸ dvd_add (dvd_mul_of_dvd_left hqs s) (dvd_mul_right q _))
    rcases hq.dvd_mul.mp h4r2 with h4 | hr2
    · exact False.elim (hnd4 h4)
    · exact prime_dvd_of_dvd_mul_self hq hr2
  · intro hqs; exact hPs ▸ dvd_add (dvd_mul_of_dvd_left hqs _) (dvd_mul_right q _)
  · intro hqp hDp
    have h4r2 : q ∣ 4 * (r * r) := (Nat.dvd_add_right hDp).mp
      (hPp.symm ▸ dvd_add (dvd_mul_of_dvd_left hqp _) (dvd_mul_right q _))
    rcases hq.dvd_mul.mp h4r2 with h4 | hr2
    · exact False.elim (hnd4 h4)
    · exact prime_dvd_of_dvd_mul_self hq hr2

/-- **`T1.1`:** Fundamental pure-`ℕ` `secantJ` identities and exact divisibility equivalence. -/
theorem secantJ_identities_and_dvd_iff
    {q M r : ℕ} (hq1 : 1 ≤ q) (hrM : r ≤ M) :
    secantJ q M r = secantW M r + q * (r * r) ∧
    secantJ q M r + (q - 1) * secantW M r = q * (M * M) ∧
    (q ∣ secantJ q M r ↔ q ∣ (M - r) * (M + r)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hW : secantW (r + s) r = s * (r + s + r) := secantW_add_eq r s
  have hsub1 : 1 + k - 1 = k := Nat.add_sub_cancel_left 1 k
  have h1 : secantJ (1 + k) (r + s) r = secantW (r + s) r + (1 + k) * (r * r) := by
    unfold secantJ; rw [hsub1, hW]; ring
  have h2 : secantJ (1 + k) (r + s) r + (1 + k - 1) * secantW (r + s) r =
      (1 + k) * ((r + s) * (r + s)) := by
    unfold secantJ; rw [hsub1, hW]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, hW, Nat.add_sub_cancel_left]
  exact Nat.dvd_add_left (dvd_mul_right (1 + k) (r * r))

/-- **`T1.2`:** Pure-`ℕ` Ptolemy sum, difference, and product laws for all `q ≥ 5`. -/
theorem ptolemy_secant_sum_diff_product_laws
    {q M r : ℕ} (hq5 : 5 ≤ q) (hrM : r ≤ M) :
    secantLegMinus q M r + 4 * M * r = secantLegPlus q M r ∧
    secantLegMinus q M r + secantLegPlus q M r + 4 * (r * r) = 2 * secantJ q M r ∧
    secantLegMinus q M r * secantLegPlus q M r =
      secantW M r * (secantW M r + 2 * (q - 4) * (r * r)) + q * (q - 4) * (r ^ 4) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq5
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hsub4 : 5 + t - 4 = 1 + t := by
    rw [show 5 + t = 4 + (1 + t) by ring, Nat.add_sub_cancel_left]
  have hsub1 : 5 + t - 1 = 4 + t := by
    rw [show 5 + t = 1 + (4 + t) by ring, Nat.add_sub_cancel_left]
  unfold secantLegMinus secantLegPlus secantJ
  rw [hsub4, hsub1, Nat.add_sub_cancel_left, secantW_add_eq r s]
  exact ⟨by ring, by ring, by ring⟩

/-- **`T1.3`:** Unified pure-`ℕ` `(2q - 4)` Ptolemy identities valid for all odd primes `q ≥ 3`. -/
theorem ptolemy_secant_unified_nat_identities
    {q M r : ℕ} (hq3 : 3 ≤ q) (hrM : r ≤ M) :
    secantLegMinusNat q M r + 4 * M * r = secantLegPlusNat q M r ∧
    secantLegMinusNat q M r + secantLegPlusNat q M r + 4 * (r * r) =
      2 * secantJ q M r + 2 * q * (r * r) ∧
    secantLegMinusNat q M r * secantLegPlusNat q M r =
      secantW M r * (secantW M r + 2 * (2 * q - 4) * (r * r)) +
      (2 * q) * (2 * q - 4) * (r ^ 4) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq3
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hsub24 : 2 * (3 + t) - 4 = 2 + 2 * t := by
    rw [show 2 * (3 + t) = 4 + (2 + 2 * t) by ring, Nat.add_sub_cancel_left]
  have hsub1 : 3 + t - 1 = 2 + t := by
    rw [show 3 + t = 1 + (2 + t) by ring, Nat.add_sub_cancel_left]
  unfold secantLegMinusNat secantLegPlusNat secantJ
  rw [hsub24, hsub1, Nat.add_sub_cancel_left, secantW_add_eq r s]
  exact ⟨by ring, by ring, by ring⟩

/-- **`T1.4`:** Universal odd-prime endpoint decoder (`q ≥ 5`, zero primitivity assumption). -/
theorem universal_odd_prime_endpoint_decoder_iff
    {q M r : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hrM : r ≤ M) :
    (q ∣ (M + r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegMinus q M r) ∧
    (q ∣ (M - r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegPlus q M r) := by
  have hq3 : 3 ≤ q := le_trans (by norm_num : 3 ≤ 5) hq5
  have hJ_iff := (secantJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 5) hq5) hrM).2.2
  obtain ⟨t, hqt⟩ := Nat.exists_eq_add_of_le hq5
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hp_eq : r + s + r = s + 2 * r := by ring
  have hsub4 : q - 4 = 1 + t := by
    rw [hqt, show 5 + t = 4 + (1 + t) by ring, Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left, hp_eq] at hJ_iff ⊢
  refine secantLeg_decoder_of_mul_identities (m := 1) hq hq3 hJ_iff ?_ ?_ ?_ ?_
  · unfold secantLegMinus; rw [hsub4, Nat.add_sub_cancel_left, hqt]; ring
  · unfold secantLegMinus; rw [hsub4, Nat.add_sub_cancel_left, hqt]; ring
  · unfold secantLegPlus; rw [hsub4, hqt]; ring
  · unfold secantLegPlus; rw [hsub4, hqt]; ring

/-- **`T1.5`:** Unified pure-`ℕ` odd-prime endpoint decoder valid for all odd primes `q ≥ 3`. -/
theorem universal_odd_prime_unified_nat_decoder_iff
    {q M r : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hrM : r ≤ M) :
    (q ∣ (M + r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegMinusNat q M r) ∧
    (q ∣ (M - r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegPlusNat q M r) := by
  have hJ_iff := (secantJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hq3) hrM).2.2
  obtain ⟨t, hqt⟩ := Nat.exists_eq_add_of_le hq3
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hp_eq : r + s + r = s + 2 * r := by ring
  have hsub24 : 2 * q - 4 = 2 + 2 * t := by
    rw [hqt, show 2 * (3 + t) = 4 + (2 + 2 * t) by ring, Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left, hp_eq] at hJ_iff ⊢
  refine secantLeg_decoder_of_mul_identities (m := 2) hq hq3 hJ_iff ?_ ?_ ?_ ?_
  · unfold secantLegMinusNat; rw [hsub24, Nat.add_sub_cancel_left, hqt]; ring
  · unfold secantLegMinusNat; rw [hsub24, Nat.add_sub_cancel_left, hqt]; ring
  · unfold secantLegPlusNat; rw [hsub24, hqt]; ring
  · unfold secantLegPlusNat; rw [hsub24, hqt]; ring

-- SECTION 2: GEOMETRIC TRIANGLE SPECIALIZATIONS (PYTHAGOREAN, G03, EISENSTEIN)

/-- Euclidean scaled right-triangle mixed segment for `q = c1^2 + 4 * c2^2`. -/
def pythJ (c1 c2 M r : ℕ) : ℕ := (c1 * M) * (c1 * M) + (2 * c2 * r) * (2 * c2 * r)
/-- Scaled right-triangle lower opposite leg for `q = c1^2 + 4 * c2^2`. -/
def pythLegMinus (c1 c2 M r : ℕ) : ℕ := (c1 * r) * (c1 * r) + (c2 * (M - r)) * (c2 * (M - r))
/-- Scaled right-triangle upper opposite leg for `q = c1^2 + 4 * c2^2`. -/
def pythLegPlus (c1 c2 M r : ℕ) : ℕ := (c1 * r) * (c1 * r) + (c2 * (M + r)) * (c2 * (M + r))
/-- Simultaneous multi-prime `G03` mixed segment `M^2 + (2k)^2 * r^2` for primes `q ∣ (4k^2 + 1)`. -/
def g03MixedN (k M r : ℕ) : ℕ := M * M + (2 * k * r) * (2 * k * r)
/-- Simultaneous multi-prime `G03` lower opposite leg. -/
def g03LegMinus (k M r : ℕ) : ℕ := r * r + (k * (M - r)) * (k * (M - r))
/-- Simultaneous multi-prime `G03` upper opposite leg. -/
def g03LegPlus (k M r : ℕ) : ℕ := r * r + (k * (M + r)) * (k * (M + r))
/-- Pure-`ℕ` Eisenstein 120° triangle leg `(c1*r)^2 + c1*c2*r*x + (c2*x)^2`. -/
def eisLegAdd (c1 c2 r x : ℕ) : ℕ := (c1 * r) * (c1 * r) + c1 * c2 * r * x + (c2 * x) * (c2 * x)
/-- Pure-`ℕ` Eisenstein 60° triangle leg `(c1*r)^2 + (c2*x)^2 - c1*c2*r*x` (zero underflow). -/
def eisLegSub (c1 c2 r x : ℕ) : ℕ := (c1 * r) * (c1 * r) + (c2 * x) * (c2 * x) - c1 * c2 * r * x

private theorem dvd_r_of_dvd_c1r_sq {q c1 r : ℕ} (hq : Nat.Prime q)
    (hnd : ¬ (q ∣ c1)) (h : q ∣ (c1 * r) * (c1 * r)) : q ∣ r := by
  rcases hq.dvd_mul.mp (prime_dvd_of_dvd_mul_self hq h) with hc1 | hr
  · exact False.elim (hnd hc1)
  · exact hr

/-- **`T2.1`:** Pythagorean Dual Cayley decoder for every prime `q = c1^2 + 4 * c2^2` (`c1, c2 ≥ 1`). -/
theorem pythagorean_dual_cayley_decoder_iff
    {q c1 c2 M r : ℕ} (hq : Nat.Prime q) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (hq_eq : q = c1 * c1 + 4 * (c2 * c2)) (hrM : r ≤ M) :
    pythJ c1 c2 M r = c1 * c1 * secantW M r + q * (r * r) ∧
    (q ∣ (M + r) ↔ q ∣ pythJ c1 c2 M r ∧ q ∣ pythLegMinus c1 c2 M r) ∧
    (q ∣ (M - r) ↔ q ∣ pythJ c1 c2 M r ∧ q ∣ pythLegPlus c1 c2 M r) := by
  have hc1_lt_q : c1 < q := by
    rw [hq_eq]
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right c1 hc1)
      (Nat.lt_add_of_pos_right (Nat.mul_pos (by norm_num) (Nat.mul_pos hc2 hc2)))
  have hnd_c1 : ¬ (q ∣ c1) := fun hd => Nat.not_le_of_lt hc1_lt_q (Nat.le_of_dvd hc1 hd)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hp_eq : r + s + r = s + 2 * r := by ring
  have hW : secantW (r + s) r = s * (s + 2 * r) := by rw [secantW_add_eq r s, hp_eq]
  have hJ_eq : pythJ c1 c2 (r + s) r = c1 * c1 * secantW (r + s) r + q * (r * r) := by
    unfold pythJ; rw [hW, hq_eq]; ring
  have hJ_iff : q ∣ pythJ c1 c2 (r + s) r ↔ q ∣ s * (s + 2 * r) := by
    rw [hJ_eq, Nat.dvd_add_left (dvd_mul_right q (r * r)), hW]
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with hc1sq | hsp
      · exact False.elim (hnd_c1 (prime_dvd_of_dvd_mul_self hq hc1sq))
      · exact hsp
    · exact fun h => dvd_mul_of_dvd_right h (c1 * c1)
  have hMinus_p : pythLegMinus c1 c2 (r + s) r + (s + 2 * r) * (4 * (c2 * c2) * r) =
      (c2 * c2) * ((s + 2 * r) * (s + 2 * r)) + q * (r * r) := by
    unfold pythLegMinus; rw [Nat.add_sub_cancel_left, hq_eq]; ring
  have hPlus_s : pythLegPlus c1 c2 (r + s) r = s * ((c2 * c2) * (s + 4 * r)) + q * (r * r) := by
    unfold pythLegPlus; rw [hq_eq]; ring
  rw [Nat.add_sub_cancel_left, hp_eq]
  refine ⟨hJ_eq, prime_endpoint_decoder_core hq hJ_iff ?_ ?_ ?_ ?_⟩
  · intro hqp
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqp _)).mp
      (hMinus_p.symm ▸ dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqp _) _) (dvd_mul_right q _))
  · intro hqs hDm
    unfold pythLegMinus at hDm; rw [Nat.add_sub_cancel_left] at hDm
    exact dvd_r_of_dvd_c1r_sq hq hnd_c1
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs c2) _)).mp hDm)
  · intro hqs; exact hPlus_s ▸ dvd_add (dvd_mul_of_dvd_left hqs _) (dvd_mul_right q _)
  · intro hqp hDp
    unfold pythLegPlus at hDp; rw [hp_eq] at hDp
    exact dvd_r_of_dvd_c1r_sq hq hnd_c1
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqp c2) _)).mp hDp)

/-- **`T2.2`:** Simultaneous multi-prime `G03` decoder for every prime `q ∣ (4 * k^2 + 1)`. -/
theorem g03_simultaneous_multiprime_decoder_iff
    {k q M r : ℕ} (_hk : 1 ≤ k) (hq : Nat.Prime q)
    (hq_dvd : q ∣ 4 * (k * k) + 1) (hrM : r ≤ M) :
    (q ∣ (M + r) ↔ q ∣ g03MixedN k M r ∧ q ∣ g03LegMinus k M r) ∧
    (q ∣ (M - r) ↔ q ∣ g03MixedN k M r ∧ q ∣ g03LegPlus k M r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hp_eq : r + s + r = s + 2 * r := by ring
  have hN_iff : q ∣ g03MixedN k (r + s) r ↔ q ∣ s * (s + 2 * r) := by
    rw [show g03MixedN k (r + s) r = s * (s + 2 * r) + (4 * (k * k) + 1) * (r * r) by
      unfold g03MixedN; ring]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left hq_dvd (r * r))
  have hMinus_p : g03LegMinus k (r + s) r + (s + 2 * r) * (4 * (k * k) * r) =
      (k * k) * ((s + 2 * r) * (s + 2 * r)) + (4 * (k * k) + 1) * (r * r) := by
    unfold g03LegMinus; rw [Nat.add_sub_cancel_left]; ring
  have hPlus_s : g03LegPlus k (r + s) r =
      s * ((k * k) * (s + 4 * r)) + (4 * (k * k) + 1) * (r * r) := by
    unfold g03LegPlus; ring
  rw [Nat.add_sub_cancel_left, hp_eq]
  refine prime_endpoint_decoder_core hq hN_iff ?_ ?_ ?_ ?_
  · intro hqp
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqp _)).mp
      (hMinus_p.symm ▸ dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqp _) _)
        (dvd_mul_of_dvd_left hq_dvd _))
  · intro hqs hDm
    unfold g03LegMinus at hDm; rw [Nat.add_sub_cancel_left] at hDm
    exact prime_dvd_of_dvd_mul_self hq
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs k) _)).mp hDm)
  · intro hqs; exact hPlus_s ▸ dvd_add (dvd_mul_of_dvd_left hqs _) (dvd_mul_of_dvd_left hq_dvd _)
  · intro hqp hDp
    unfold g03LegPlus at hDp; rw [hp_eq] at hDp
    exact prime_dvd_of_dvd_mul_self hq
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqp k) _)).mp hDp)

/-- **`T2.3a`:** Unconditional zero-underflow guarantee for the pure-`ℕ` Eisenstein 60° leg. -/
theorem eisenstein_leg_no_underflow (c1 c2 r x : ℕ) :
    c1 * c2 * r * x ≤ (c1 * r) * (c1 * r) + (c2 * x) * (c2 * x) := by
  rw [show c1 * c2 * r * x = (c1 * r) * (c2 * x) by ring]
  rcases le_total (c1 * r) (c2 * x) with hle | hge
  · exact le_trans (Nat.mul_le_mul_right (c2 * x) hle) (Nat.le_add_left _ _)
  · exact le_trans (Nat.mul_le_mul_left (c1 * r) hge) (Nat.le_add_right _ _)

private theorem prime_not_sq_dvd_self {q : ℕ} (hq : Nat.Prime q) (hqq : q * q ∣ q) : False := by
  have hgt : q < q * q := by
    have h := Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos
    rw [mul_one] at h; exact h
  exact Nat.not_le_of_lt hgt (Nat.le_of_dvd hq.pos hqq)

private theorem prime_dvd_of_dvd_4c2_sq {q c2 : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (h : q ∣ 4 * (c2 * c2)) : q ∣ c2 := by
  rcases hq.dvd_mul.mp h with h4 | hsq
  · exact False.elim (odd_prime_not_dvd_four hq hq3 h4)
  · exact prime_dvd_of_dvd_mul_self hq hsq

private theorem eisenstein_not_dvd_c1 {q c1 c2 : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (q + 2 * c1 * c2 = c1 * c1 + 4 * (c2 * c2) → ¬ (q ∣ c1)) ∧
    (q = c1 * c1 + 2 * c1 * c2 + 4 * (c2 * c2) → ¬ (q ∣ c1)) := by
  refine ⟨fun hq_eq ⟨a, ha⟩ => ?_, fun hq_eq ⟨a, ha⟩ => ?_⟩
  · subst ha
    have hsum : q * (1 + 2 * a * c2) = q * (q * a * a) + 4 * (c2 * c2) := by
      calc q * (1 + 2 * a * c2) = q + 2 * (q * a) * c2 := by ring
        _ = (q * a) * (q * a) + 4 * (c2 * c2) := hq_eq
        _ = _ := by ring
    obtain ⟨b, rfl⟩ := prime_dvd_of_dvd_4c2_sq hq hq3
      ((Nat.dvd_add_right (dvd_mul_right q _)).mp (hsum ▸ dvd_mul_right q _))
    have hqq_sum : q + q * q * (2 * a * b) = q * q * (a * a + 4 * b * b) := by
      calc q + q * q * (2 * a * b) = q + 2 * (q * a) * (q * b) := by ring
        _ = (q * a) * (q * a) + 4 * ((q * b) * (q * b)) := hq_eq
        _ = _ := by ring
    exact prime_not_sq_dvd_self hq
      ((Nat.dvd_add_left (dvd_mul_right (q * q) _)).mp (hqq_sum ▸ dvd_mul_right (q * q) _))
  · subst ha
    have hsum : q = q * (q * a * a + 2 * a * c2) + 4 * (c2 * c2) := by
      calc q = (q * a) * (q * a) + 2 * (q * a) * c2 + 4 * (c2 * c2) := hq_eq
        _ = _ := by ring
    have hq_rhs : q ∣ q * (q * a * a + 2 * a * c2) + 4 * (c2 * c2) := by rw [← hsum]
    obtain ⟨b, rfl⟩ := prime_dvd_of_dvd_4c2_sq hq hq3
      ((Nat.dvd_add_right (dvd_mul_right q _)).mp hq_rhs)
    exact prime_not_sq_dvd_self hq ⟨a * a + 2 * a * b + 4 * b * b, by
      calc q = (q * a) * (q * a) + 2 * (q * a) * (q * b) + 4 * ((q * b) * (q * b)) := hq_eq
        _ = _ := by ring⟩

/-- **`T2.3b`:** Eisenstein 60°/120° Dual Cayley decoders (both `q + 2*c1*c2 = c1^2 + 4*c2^2`
    and `q = c1^2 + 2*c1*c2 + 4*c2^2`) in pure addition-form `ℕ`. -/
theorem eisenstein_dual_cayley_decoder_iff
    {q c1 c2 M r : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hrM : r ≤ M) :
    (q + 2 * c1 * c2 = c1 * c1 + 4 * (c2 * c2) →
      (q ∣ (M + r) ↔ q ∣ secantJ q M r ∧ q ∣ eisLegAdd c1 c2 r (M - r)) ∧
      (q ∣ (M - r) ↔ q ∣ secantJ q M r ∧ q ∣ eisLegSub c1 c2 r (M + r))) ∧
    (q = c1 * c1 + 2 * c1 * c2 + 4 * (c2 * c2) →
      (q ∣ (M + r) ↔ q ∣ secantJ q M r ∧ q ∣ eisLegSub c1 c2 r (M - r)) ∧
      (q ∣ (M - r) ↔ q ∣ secantJ q M r ∧ q ∣ eisLegAdd c1 c2 r (M + r))) := by
  have hJ_iff := (secantJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hq3) hrM).2.2
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
  have hp_eq : r + s + r = s + 2 * r := by ring
  rw [Nat.add_sub_cancel_left, hp_eq] at hJ_iff ⊢
  refine ⟨fun hq_eq => ?_, fun hq_eq => ?_⟩
  · have hnd_c1 := (eisenstein_not_dvd_c1 hq hq3).1 hq_eq
    have hsub_q : q * (r * r) + 2 * c1 * c2 * (r * r) = (c1 * c1 + 4 * (c2 * c2)) * (r * r) := by
      calc q * (r * r) + 2 * c1 * c2 * (r * r) = (q + 2 * c1 * c2) * (r * r) := by ring
        _ = _ := by rw [hq_eq]
    have hAdd_p : eisLegAdd c1 c2 r s + 4 * (c2 * c2) * r * (s + 2 * r) =
        (c2 * c2) * ((s + 2 * r) * (s + 2 * r)) + q * (r * r) + c1 * c2 * r * (s + 2 * r) := by
      apply Nat.add_right_cancel (m := 2 * c1 * c2 * (r * r)); unfold eisLegAdd
      calc _ = (c2 * c2) * ((s + 2 * r) * (s + 2 * r)) + (c1 * c1 + 4 * (c2 * c2)) * (r * r) +
              c1 * c2 * r * (s + 2 * r) := by ring
        _ = _ := by rw [← hsub_q]; ring
    have hSub_p_cancel : eisLegSub c1 c2 r (s + 2 * r) + c1 * c2 * r * (s + 2 * r) =
        (c1 * r) * (c1 * r) + (c2 * (s + 2 * r)) * (c2 * (s + 2 * r)) :=
      Nat.sub_add_cancel (eisenstein_leg_no_underflow c1 c2 r (s + 2 * r))
    have hSub_s : eisLegSub c1 c2 r (s + 2 * r) + c1 * c2 * r * s =
        s * ((c2 * c2) * (s + 4 * r)) + q * (r * r) := by
      apply Nat.add_right_cancel (m := 2 * c1 * c2 * (r * r))
      calc eisLegSub c1 c2 r (s + 2 * r) + c1 * c2 * r * s + 2 * c1 * c2 * (r * r)
          = eisLegSub c1 c2 r (s + 2 * r) + c1 * c2 * r * (s + 2 * r) := by ring
        _ = (c1 * r) * (c1 * r) + (c2 * (s + 2 * r)) * (c2 * (s + 2 * r)) := hSub_p_cancel
        _ = s * ((c2 * c2) * (s + 4 * r)) + (c1 * c1 + 4 * (c2 * c2)) * (r * r) := by ring
        _ = _ := by rw [← hsub_q]; ring
    refine prime_endpoint_decoder_core hq hJ_iff ?_ ?_ ?_ ?_
    · intro hqp
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hqp _)).mp (hAdd_p.symm ▸
        dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqp _) _) (dvd_mul_right q _))
          (dvd_mul_of_dvd_right hqp _))
    · intro hqs hDm; unfold eisLegAdd at hDm
      rw [show (c1 * r) * (c1 * r) + c1 * c2 * r * s + (c2 * s) * (c2 * s) =
          (c1 * r) * (c1 * r) + s * (c1 * c2 * r + c2 * c2 * s) by ring] at hDm
      exact dvd_r_of_dvd_c1r_sq hq hnd_c1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqs _)).mp hDm)
    · intro hqs
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hqs _)).mp
        (hSub_s.symm ▸ dvd_add (dvd_mul_of_dvd_left hqs _) (dvd_mul_right q _))
    · intro hqp hDp
      exact dvd_r_of_dvd_c1r_sq hq hnd_c1
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqp c2) _)).mp
          (hSub_p_cancel ▸ dvd_add hDp (dvd_mul_of_dvd_right hqp _)))
  · have hnd_c1 := (eisenstein_not_dvd_c1 hq hq3).2 hq_eq
    have hSub_s_cancel : eisLegSub c1 c2 r s + c1 * c2 * r * s =
        (c1 * r) * (c1 * r) + (c2 * s) * (c2 * s) :=
      Nat.sub_add_cancel (eisenstein_leg_no_underflow c1 c2 r s)
    have hSub_p : eisLegSub c1 c2 r s + (s + 2 * r) * (c1 * c2 * r + 4 * (c2 * c2) * r) =
        (c2 * c2) * ((s + 2 * r) * (s + 2 * r)) + q * (r * r) := by
      calc eisLegSub c1 c2 r s + (s + 2 * r) * (c1 * c2 * r + 4 * (c2 * c2) * r)
          = (eisLegSub c1 c2 r s + c1 * c2 * r * s) +
              2 * c1 * c2 * (r * r) + 4 * (c2 * c2) * r * (s + 2 * r) := by ring
        _ = ((c1 * r) * (c1 * r) + (c2 * s) * (c2 * s)) +
              2 * c1 * c2 * (r * r) + 4 * (c2 * c2) * r * (s + 2 * r) := by rw [hSub_s_cancel]
        _ = _ := by rw [hq_eq]; ring
    have hAdd_s : eisLegAdd c1 c2 r (s + 2 * r) =
        s * (c1 * c2 * r + (c2 * c2) * (s + 4 * r)) + q * (r * r) := by
      unfold eisLegAdd; rw [hq_eq]; ring
    refine prime_endpoint_decoder_core hq hJ_iff ?_ ?_ ?_ ?_
    · intro hqp
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqp _)).mp
        (hSub_p.symm ▸ dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqp _) _) (dvd_mul_right q _))
    · intro hqs hDm
      exact dvd_r_of_dvd_c1r_sq hq hnd_c1
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs c2) _)).mp
          (hSub_s_cancel ▸ dvd_add hDm (dvd_mul_of_dvd_right hqs _)))
    · intro hqs; exact hAdd_s ▸ dvd_add (dvd_mul_of_dvd_left hqs _) (dvd_mul_right q _)
    · intro hqp hDp; unfold eisLegAdd at hDp
      rw [show (c1 * r) * (c1 * r) + c1 * c2 * r * (s + 2 * r) +
          (c2 * (s + 2 * r)) * (c2 * (s + 2 * r)) =
          (c1 * r) * (c1 * r) + (s + 2 * r) * (c1 * c2 * r + c2 * c2 * (s + 2 * r)) by ring] at hDp
      exact dvd_r_of_dvd_c1r_sq hq hnd_c1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqp _)).mp hDp)

/-- **`T2.4`:** Channel-5 (`q = 5`) specialization recovering `Step188` Dual Cayley triangles. -/
theorem channel5_recovers_step188_cayley_decoder {M r : ℕ} (hrM : r ≤ M) :
    secantJ 5 M r = M * M + 4 * (r * r) ∧
    pythJ 1 1 M r = secantJ 5 M r ∧
    g03MixedN 1 M r = secantJ 5 M r ∧
    secantLegMinus 5 M r = r * r + (M - r) * (M - r) ∧
    pythLegMinus 1 1 M r = secantLegMinus 5 M r ∧
    g03LegMinus 1 M r = secantLegMinus 5 M r ∧
    secantLegPlus 5 M r = r * r + (M + r) * (M + r) ∧
    pythLegPlus 1 1 M r = secantLegPlus 5 M r ∧
    g03LegPlus 1 M r = secantLegPlus 5 M r ∧
    (5 ∣ (M + r) ↔ 5 ∣ (M * M + 4 * (r * r)) ∧ 5 ∣ (r * r + (M - r) * (M - r))) ∧
    (5 ∣ (M - r) ↔ 5 ∣ (M * M + 4 * (r * r)) ∧ 5 ∣ (r * r + (M + r) * (M + r))) := by
  have h5 : Nat.Prime 5 := by norm_num
  have hdec := universal_odd_prime_endpoint_decoder_iff h5 le_rfl hrM
  have hJ : secantJ 5 M r = M * M + 4 * (r * r) := rfl
  have hDm : secantLegMinus 5 M r = r * r + (M - r) * (M - r) := by unfold secantLegMinus; ring
  have hDp : secantLegPlus 5 M r = r * r + (M + r) * (M + r) := by unfold secantLegPlus; ring
  refine ⟨hJ, by unfold pythJ secantJ; ring, by unfold g03MixedN secantJ; ring,
    hDm, by unfold pythLegMinus secantLegMinus; ring, by unfold g03LegMinus secantLegMinus; ring,
    hDp, by unfold pythLegPlus secantLegPlus; ring, by unfold g03LegPlus secantLegPlus; ring,
    ?_, ?_⟩
  · rw [← hJ, ← hDm]; exact hdec.1
  · rw [← hJ, ← hDp]; exact hdec.2

-- SECTION 3: CUBE-FLOOR SEMIPRIME WITNESS PROJECTION & ZERO-OBSTRUCTION WING

/-- Exact lower radius of the Cube-Floor Secant Wing (`M^2 - r^2 < q^3`). -/
def cubeFloorWingMinR (M q : ℕ) : ℕ :=
  if M * M < q ^ 3 then 0 else Nat.sqrt (M * M - q ^ 3) + 1
/-- Pure-`ℕ` predicate: `r` lies inside the Cube-Floor Secant Wing for `(M, q)`. -/
def InCubeFloorWing (M q r : ℕ) : Prop :=
  cubeFloorWingMinR M q ≤ r ∧ r + q ≤ M ∧ (M - r) % 2 = 1
/-- Pure-`ℕ` `J_ℓ`-roughness predicate (zero primality testing above `P_n`). -/
def ClearsQuadraticDecodersBelow (q M r : ℕ) : Prop :=
  ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ secantJ ℓ M r)

/-- **`T3.1`:** Exact pure-`ℕ` bounds and sub-cubic product lock inside `InCubeFloorWing`. -/
theorem inCubeFloorWing_bounds
    {M q r : ℕ} (_hq : 3 ≤ q) (hW : InCubeFloorWing M q r) :
    r ≤ M ∧ q ≤ M - r ∧ q ≤ M + r ∧ secantW M r < q ^ 3 ∧ (M + r) % 2 = 1 := by
  obtain ⟨hMin, hrq, hOdd⟩ := hW
  have hrM : r ≤ M := le_trans (Nat.le_add_right r q) hrq
  have hqs : q ≤ M - r := Nat.le_sub_of_add_le' hrq
  have hqp : q ≤ M + r := le_trans (Nat.le_add_left q r) (le_trans hrq (Nat.le_add_right M r))
  have hOddP : (M + r) % 2 = 1 := by
    have heq : M + r = (M - r) + 2 * r := by
      calc M + r = (M - r + r) + r := by rw [Nat.sub_add_cancel hrM]
        _ = (M - r) + 2 * r := by ring
    rw [heq, Nat.add_mul_mod_self_left, hOdd]
  have hSubCube : secantW M r < q ^ 3 := by
    unfold cubeFloorWingMinR at hMin
    by_cases hlt : M * M < q ^ 3
    · exact Nat.lt_of_le_of_lt (Nat.sub_le (M * M) (r * r)) hlt
    · simp only [hlt, ↓reduceIte] at hMin
      have hge : q ^ 3 ≤ M * M := Nat.le_of_not_lt hlt
      have hsq_lt : M * M - q ^ 3 < r * r :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt (M * M - q ^ 3)) (Nat.mul_le_mul hMin hMin)
      have hM2_lt : M * M < r * r + q ^ 3 := by
        rw [← Nat.sub_add_cancel hge]; exact Nat.add_lt_add_right hsq_lt (q ^ 3)
      unfold secantW
      exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul hrM hrM) hM2_lt
  exact ⟨hrM, hqs, hqp, hSubCube, hOddP⟩

private theorem rough_odd_minFac_ge {n q : ℕ} (hn2 : 2 ≤ n) (hOdd : n % 2 = 1)
    (hrough : ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ n)) : q ≤ n.minFac := by
  have hm_pr : Nat.Prime n.minFac :=
    Nat.minFac_prime fun h1 => Nat.not_le_of_lt (by norm_num : 1 < 2) (h1 ▸ hn2)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_ge3 : 3 ≤ n.minFac := by
    rcases eq_or_lt_of_le hm_pr.two_le with h2 | hgt2
    · exfalso; have hm0 := Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd)
      rw [hOdd] at hm0; exact Nat.one_ne_zero hm0
    · exact Nat.succ_le_of_lt hgt2
  exact Nat.le_of_not_lt fun hlt => hrough n.minFac hm_pr hm_ge3 hlt hm_dvd

/-- **`T3.2`:** Core Unconditional Cube-Floor Secant Wing Zero-Obstruction Theorem (zero leaks). -/
theorem cubeFloor_secantWing_zero_obstruction
    {M q r : ℕ} (hq : 3 ≤ q)
    (hWing : InCubeFloorWing M q r)
    (hClear : ClearsQuadraticDecodersBelow q M r) :
    Nat.Prime (M - r) ∧ Nat.Prime (M + r) ∧ (M - r) + (M + r) = 2 * M := by
  obtain ⟨hrM, hqs, hqp, hSubCube, hOddP⟩ := inCubeFloorWing_bounds hq hWing
  have hs2 : 2 ≤ M - r := le_trans (by norm_num : 2 ≤ 3) (le_trans hq hqs)
  have hp2 : 2 ≤ M + r := le_trans (by norm_num : 2 ≤ 3) (le_trans hq hqp)
  have hW_eq : secantW M r = (M - r) * (M + r) := secantW_eq_secantProduct hrM
  have hmin_s : q ≤ (M - r).minFac := rough_odd_minFac_ge hs2 hWing.2.2 fun ℓ hℓ hℓ3 hℓq hd =>
    hClear ℓ hℓ hℓ3 hℓq ((secantJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hℓ3) hrM).2.2.mpr
      (dvd_mul_of_dvd_left hd (M + r)))
  have hmin_p : q ≤ (M + r).minFac := rough_odd_minFac_ge hp2 hOddP fun ℓ hℓ hℓ3 hℓq hd =>
    hClear ℓ hℓ hℓ3 hℓq ((secantJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hℓ3) hrM).2.2.mpr
      (dvd_mul_of_dvd_right hd (M - r)))
  have hs_pr : Nat.Prime (M - r) := Decidable.byContradiction fun hns => by
    have hsq : q * q ≤ M - r := le_trans (Nat.mul_le_mul hmin_s hmin_s)
      (by have h := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (by norm_num) hs2) hns; rwa [sq] at h)
    exact Nat.not_le_of_lt hSubCube
      (by rw [hW_eq, show q ^ 3 = (q * q) * q by ring]; exact Nat.mul_le_mul hsq hqp)
  have hp_pr : Nat.Prime (M + r) := Decidable.byContradiction fun hnp => by
    have hsq : q * q ≤ M + r := le_trans (Nat.mul_le_mul hmin_p hmin_p)
      (by have h := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (by norm_num) hp2) hnp; rwa [sq] at h)
    exact Nat.not_le_of_lt hSubCube
      (by rw [hW_eq, show q ^ 3 = q * (q * q) by ring]; exact Nat.mul_le_mul hqs hsq)
  have hsum : (M - r) + (M + r) = 2 * M := by
    calc (M - r) + (M + r) = (M - r + r) + M := by ring
      _ = M + M := by rw [Nat.sub_add_cancel hrM]
      _ = 2 * M := by ring
  exact ⟨hs_pr, hp_pr, hsum⟩

/-- **`T3.3`:** Exact biconditional on the Cube-Floor Secant Wing: `J_ℓ`-roughness below `q`
    is equivalent to `(M - r, M + r)` being a Goldbach prime pair. -/
theorem cubeFloor_secantWing_iff_goldbach_pair
    {M q r : ℕ} (hq : 3 ≤ q) (hWing : InCubeFloorWing M q r) :
    ClearsQuadraticDecodersBelow q M r ↔ Nat.Prime (M - r) ∧ Nat.Prime (M + r) := by
  constructor
  · intro hClear; have h := cubeFloor_secantWing_zero_obstruction hq hWing hClear; exact ⟨h.1, h.2.1⟩
  · rintro ⟨hs_pr, hp_pr⟩ ℓ hℓ hℓ3 hℓq hJ
    obtain ⟨hrM, hqs, hqp, _, _⟩ := inCubeFloorWing_bounds hq hWing
    rcases hℓ.dvd_mul.mp ((secantJ_identities_and_dvd_iff
        (le_trans (by norm_num : 1 ≤ 3) hℓ3) hrM).2.2.mp hJ) with hds | hdp
    · exact Nat.not_le_of_lt hℓq (((Nat.prime_dvd_prime_iff_eq hℓ hs_pr).mp hds) ▸ hqs)
    · exact Nat.not_le_of_lt hℓq (((Nat.prime_dvd_prime_iff_eq hℓ hp_pr).mp hdp) ▸ hqp)

/-- **`T3.4`:** Semiprime Witness Projection on the Cube-Floor Wing: `X = secantW M r` is an odd
    semiprime witness in `[q^2, q^3)` with witness delta `Y = (M + r)*(M - r - 1) - (M - r)`
    satisfying exact target recovery `X - Y = 2 * M`. -/
theorem cubeFloor_semiprime_witness_projection_eq_target
    {M q r : ℕ} (hq : 3 ≤ q)
    (hWing : InCubeFloorWing M q r)
    (hClear : ClearsQuadraticDecodersBelow q M r) :
    let X := secantW M r
    let Y := (M + r) * (M - r - 1) - (M - r)
    Nat.Prime (M - r) ∧ Nat.Prime (M + r) ∧
    X = Goldbach.SecantParabola.secantProduct M r ∧
    X = (M - r) * (M + r) ∧
    q * q ≤ X ∧ X < q ^ 3 ∧ X % 2 = 1 ∧
    X - Y = 2 * M := by
  dsimp only
  obtain ⟨hrM, hqs, hqp, hSubCube, hOddP⟩ := inCubeFloorWing_bounds hq hWing
  obtain ⟨hs_pr, hp_pr, hsum⟩ := cubeFloor_secantWing_zero_obstruction hq hWing hClear
  have hW_eq : secantW M r = (M - r) * (M + r) := secantW_eq_secantProduct hrM
  have hs3 : 3 ≤ M - r := le_trans hq hqs
  have hs_le_pm1 : M - r ≤ (M + r) * (M - r - 1) := by
    have hsm1_pos : 0 < M - r - 1 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hs3
      rw [hu, show 3 + u - 1 = 2 + u by rw [show 3 + u = 1 + (2 + u) by ring, Nat.add_sub_cancel_left]]
      exact Nat.lt_of_lt_of_le (by norm_num : 0 < 2) (Nat.le_add_right 2 u)
    exact le_trans (le_trans (Nat.sub_le M r) (Nat.le_add_right M r))
      (Nat.le_mul_of_pos_right (M + r) hsm1_pos)
  have hY_add : 2 * M + ((M + r) * (M - r - 1) - (M - r)) = secantW M r := by
    have hsm1 : M - r - 1 + 1 = M - r := Nat.sub_add_cancel (le_trans (by norm_num) hs3)
    calc 2 * M + ((M + r) * (M - r - 1) - (M - r))
        = ((M - r) + (M + r)) + ((M + r) * (M - r - 1) - (M - r)) := by rw [hsum]
      _ = ((M + r) * (M - r - 1) - (M - r) + (M - r)) + (M + r) := by ring
      _ = (M + r) * (M - r - 1) + (M + r) := by rw [Nat.sub_add_cancel hs_le_pm1]
      _ = (M + r) * (M - r - 1 + 1) := by ring
      _ = (M + r) * (M - r) := by rw [hsm1]
      _ = secantW M r := (mul_comm _ _).trans hW_eq.symm
  refine ⟨hs_pr, hp_pr, secantW_eq_secantProduct hrM, hW_eq,
    by rw [hW_eq]; exact Nat.mul_le_mul hqs hqp, hSubCube,
    by rw [hW_eq, Nat.mul_mod, hWing.2.2, hOddP], Nat.sub_eq_of_eq_add hY_add.symm⟩

/-- **`T3.5`:** Regime 3 (`Beyond_q2`) wing witnesses: even when `q^2 < 2 * M < q^2 + q`
    (`q < √(2 * M)`), any Cube-Floor Wing radius clearing `< q` certifies a prime pair with zero leaks. -/
theorem cubeFloor_beyond_q_sq_wing_witness
    {M q r : ℕ} (hq : 3 ≤ q)
    (hbeyond : q * q < 2 * M) (hupper : 2 * M < q * q + q)
    (hWing : InCubeFloorWing M q r)
    (hClear : ClearsQuadraticDecodersBelow q M r) :
    Nat.Prime (M - r) ∧ Nat.Prime (M + r) ∧ (M - r) + (M + r) = 2 * M ∧
    q * q < 2 * M ∧ 2 * M < q * q + q ∧ secantW M r < q ^ 3 := by
  obtain ⟨hs_pr, hp_pr, hsum⟩ := cubeFloor_secantWing_zero_obstruction hq hWing hClear
  obtain ⟨_, _, _, hSubCube, _⟩ := inCubeFloorWing_bounds hq hWing
  exact ⟨hs_pr, hp_pr, hsum, hbeyond, hupper, hSubCube⟩

-- SECTION 4: PURE-ℕ APEX RELAY BAND, BERTRAND STAGE OVERLAP & #113 CAPSTONE

section ApexRelayBand

attribute [local instance 10] Classical.propDecidable

/-- Lower midpoint of the Pure-`ℕ` Apex Relay Band (`9 * M^2 ≈ q^3`). -/
def apexRelayLo (q : ℕ) : ℕ := Nat.sqrt (q ^ 3 / 9)
/-- Upper midpoint of the Full-Parabola Cube-Floor Zone (`M^2 < q^3`). -/
def apexRelayHi (q : ℕ) : ℕ := Nat.sqrt (q ^ 3 - 1)
/-- Concrete finite set of odd-endpoint radii in the Full-Parabola Cube-Floor Wing. -/
def fullParabolaOddRadii (M q : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (M - q)).filter (fun r => (M - r) % 2 = 1)
/-- Exact surviving set of Cube-Floor Wing radii clearing all odd-prime `J_ℓ` decoders `< q`. -/
noncomputable def fullParabolaClearedRadii (M q : ℕ) : Finset ℕ :=
  (fullParabolaOddRadii M q).filter (fun r => ClearsQuadraticDecodersBelow q M r)
/-- Isolated Open Gate (Zero-Composite Pure-Modular Two-Sided Jacobsthal Contract). -/
def TwoSidedJacobsthalApexContract (q0 : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q0 ≤ q →
    ∀ M : ℕ, apexRelayLo q ≤ M → M ≤ apexRelayHi q →
      (fullParabolaClearedRadii M q).Nonempty

private theorem apexRelayLo_ge_self {q : ℕ} (hq11 : 11 ≤ q) : q ≤ apexRelayLo q := by
  unfold apexRelayLo
  refine Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by norm_num : 0 < 9)).mpr ?_)
  have hq3 : q ^ 3 = q * q * q := by ring
  rw [hq3]; nlinarith

/-- **`T4.1`:** Every midpoint in `[apexRelayLo q, apexRelayHi q]` (`q ≥ 11`) satisfies
    `q ≤ M`, `M^2 < q^3`, and Full-Parabola start `cubeFloorWingMinR M q = 0`. -/
theorem apexRelay_fullParabola_property
    {q M : ℕ} (hq11 : 11 ≤ q) (hLo : apexRelayLo q ≤ M) (hHi : M ≤ apexRelayHi q) :
    q ≤ M ∧ M * M < q ^ 3 ∧ cubeFloorWingMinR M q = 0 := by
  have hq3_pos : 1 ≤ q ^ 3 := by
    have hq3 : q ^ 3 = q * q * q := by ring
    rw [hq3]; nlinarith
  have hM2_lt : M * M < q ^ 3 := by
    have hsq : M * M ≤ q ^ 3 - 1 :=
      le_trans (Nat.mul_le_mul hHi hHi) (Nat.sqrt_le (q ^ 3 - 1))
    linarith [Nat.sub_add_cancel hq3_pos]
  exact ⟨le_trans (apexRelayLo_ge_self hq11) hLo, hM2_lt,
    by unfold cubeFloorWingMinR; simp only [hM2_lt, ↓reduceIte]⟩

/-- **`T4.2`:** Unconditional Pure-`ℕ` Bertrand Stage Overlap: whenever `3 ≤ q` and `q' < 2 * q`,
    `apexRelayLo q' ≤ apexRelayHi q`. -/
theorem apexRelay_bertrand_overlap
    {q q' : ℕ} (hq3 : 3 ≤ q) (hStep : q' < 2 * q) :
    apexRelayLo q' ≤ apexRelayHi q := by
  unfold apexRelayLo apexRelayHi
  apply Nat.sqrt_le_sqrt
  have hpow : q' ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left (le_of_lt hStep) 3
  have hq3_ge9 : 9 ≤ q ^ 3 := by
    have hq3 : q ^ 3 = q * q * q := by ring
    rw [hq3]; nlinarith
  have hmul : q' ^ 3 ≤ 9 * (q ^ 3 - 1) := by
    have hsub := Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 9) hq3_ge9)
    have h2q : (2 * q) ^ 3 = 8 * q ^ 3 := by ring
    linarith
  exact Nat.div_le_of_le_mul hmul

/-- Consecutive `stageNextPrime` coupling to `apexRelay_bertrand_overlap`. -/
theorem stageNextPrime_apexRelay_overlap_of_bertrand_step {s : ℕ}
    (hq3 : 3 ≤ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s)
    (hStep : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime (s + 1) <
      2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) :
    apexRelayLo (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime (s + 1)) ≤
      apexRelayHi (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) :=
  apexRelay_bertrand_overlap hq3 hStep

/-- **`T4.3`:** Complete Unconditional Stage Covering via Bertrand's Postulate: every midpoint
    `M ≥ apexRelayLo q0` (`q0 ≥ 11` prime) lies in `[apexRelayLo q, apexRelayHi q]` for some prime `q ≥ q0`. -/
theorem exists_apexRelay_stage_covering_all_midpoints
    {q0 M : ℕ} (hq0_prime : Nat.Prime q0) (hq0_ge : 11 ≤ q0)
    (hM : apexRelayLo q0 ≤ M) :
    ∃ q : ℕ, Nat.Prime q ∧ q0 ≤ q ∧ apexRelayLo q ≤ M ∧ M ≤ apexRelayHi q := by
  have hex : ∃ p : ℕ, Nat.Prime p ∧ q0 ≤ p ∧ M ≤ apexRelayHi p := by
    obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (max q0 (M + 1))
    have hp_M1 : M + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have hM2_le : M * M ≤ p ^ 3 - 1 := by
      have hp3 : p ^ 3 = p * p * p := by ring
      have hp3_ge1 : 1 ≤ p ^ 3 := by rw [hp3]; nlinarith [hp_pr.pos]
      have hsub := Nat.sub_add_cancel hp3_ge1
      have hM1_cu : (M + 1) * (M + 1) * 1 ≤ p * p * p :=
        Nat.mul_le_mul (Nat.mul_le_mul hp_M1 hp_M1) hp_pr.pos
      nlinarith
    exact ⟨p, hp_pr, le_trans (le_max_left _ _) hp_ge, Nat.le_sqrt.mpr hM2_le⟩
  set q := Nat.find hex
  obtain ⟨hq_pr, hq_ge, hq_hi⟩ := Nat.find_spec hex
  rcases eq_or_lt_of_le hq_ge with hq_eq | hq0_lt
  · exact ⟨q, hq_pr, hq_ge, by dsimp [q]; rw [← hq_eq]; exact hM, hq_hi⟩
  · set S := (Finset.Ico q0 q).filter Nat.Prime
    have hS_ne : S.Nonempty := ⟨q0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hq0_lt⟩, hq0_prime⟩⟩
    set q_prev := S.max' hS_ne
    obtain ⟨hqp_ico, hqp_pr⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    obtain ⟨hq0_le_qp, hqp_lt_q⟩ := Finset.mem_Ico.mp hqp_ico
    have hqp_ge3 : 3 ≤ q_prev := le_trans (by norm_num : 3 ≤ 11) (le_trans hq0_ge hq0_le_qp)
    obtain ⟨p_bert, hpb_pr, hqp_lt_pb, hpb_le_2qp⟩ :=
      Nat.exists_prime_lt_and_le_two_mul q_prev (by linarith)
    have hq_le_pb : q ≤ p_bert := by
      by_contra hlt
      have hpb_in_S : p_bert ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_trans hq0_le_qp (le_of_lt hqp_lt_pb), Nat.lt_of_not_ge hlt⟩, hpb_pr⟩
      linarith [Finset.le_max' S p_bert hpb_in_S]
    have hq_ne_2qp : q ≠ 2 * q_prev := fun heq => by
      have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp ⟨q_prev, heq⟩; linarith
    have hoverlap : apexRelayLo q ≤ apexRelayHi q_prev :=
      apexRelay_bertrand_overlap hqp_ge3 (lt_of_le_of_ne (le_trans hq_le_pb hpb_le_2qp) hq_ne_2qp)
    have hqp_hi_lt_M : apexRelayHi q_prev < M :=
      Nat.lt_of_not_ge fun hle => Nat.find_min hex hqp_lt_q ⟨hqp_pr, hq0_le_qp, hle⟩
    exact ⟨q, hq_pr, hq_ge, le_trans hoverlap (le_of_lt hqp_hi_lt_M), hq_hi⟩

/-- **`T4.4`:** Pure-`ℕ` `Θ(q^(3/2))` odd-endpoint wing-supply floor across the Apex Relay Band. -/
theorem apexRelay_wing_card_lower_bound
    {q M : ℕ} (hq11 : 11 ≤ q) (hLo : apexRelayLo q ≤ M) :
    (apexRelayLo q - q) / 2 ≤ (fullParabolaOddRadii M q).card := by
  have hq_le_M : q ≤ M := le_trans (apexRelayLo_ge_self hq11) hLo
  set n := (apexRelayLo q - q) / 2
  have h2n_le : 2 * n ≤ M - q :=
    le_trans (Nat.mul_div_le (apexRelayLo q - q) 2) (Nat.sub_le_sub_right hLo q)
  let off : ℕ := if M % 2 = 0 then 1 else 0
  let f : ℕ → ℕ := fun i => 2 * i + off
  have hf_inj : Function.Injective f := fun a b hab => by dsimp [f] at hab; linarith
  have hsub : (Finset.range n).image f ⊆ fullParabolaOddRadii M q := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hdiv := Nat.div_add_mod M 2
    have hsubMq := Nat.sub_add_cancel hq_le_M
    rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
    · have hfi_eq : f i = 2 * i + 1 := by dsimp [f, off]; simp only [hM0, ↓reduceIte]
      have hfi_le : f i ≤ M - q := by rw [hfi_eq]; linarith
      have hsubM := Nat.sub_add_cancel (le_trans hfi_le (Nat.sub_le M q))
      rw [hfi_eq] at hsubM; rw [hM0, add_zero] at hdiv
      have hi_lt_half : i < M / 2 := by linarith
      have h3 := Nat.sub_add_cancel (le_of_lt hi_lt_half)
      have h2 := Nat.sub_add_cancel (show 1 ≤ M / 2 - i by linarith)
      have hodd : (M - f i) % 2 = 1 := by
        rw [hfi_eq, show M - (2 * i + 1) = 2 * (M / 2 - i - 1) + 1 by linarith, Nat.mul_add_mod]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfi_le⟩, hodd⟩
    · have hfi_eq : f i = 2 * i := by dsimp [f, off]; simp only [hM1, Nat.one_ne_zero, ↓reduceIte, add_zero]
      have hfi_le : f i ≤ M - q := by rw [hfi_eq]; linarith
      have hsubM := Nat.sub_add_cancel (le_trans hfi_le (Nat.sub_le M q))
      rw [hfi_eq] at hsubM; rw [hM1] at hdiv
      have h3 := Nat.sub_add_cancel (show i ≤ M / 2 by linarith)
      have hodd : (M - f i) % 2 = 1 := by
        rw [hfi_eq, show M - 2 * i = 2 * (M / 2 - i) + 1 by linarith, Nat.mul_add_mod]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hfi_le⟩, hodd⟩
  calc n = (Finset.range n).card := (Finset.card_range n).symm
    _ = ((Finset.range n).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (fullParabolaOddRadii M q).card := Finset.card_le_card hsub

/-- **`T4.5`:** Direct weld from any nonempty `fullParabolaClearedRadii M q` into both
    `GoldbachPrimePair (2 * M)` and `#113`'s `MidpointWaveActivationWitness M`. -/
theorem goldbach_of_fullParabolaClearedRadii_nonempty
    {q M : ℕ} (hq11 : 11 ≤ q) (hLo : apexRelayLo q ≤ M) (hHi : M ≤ apexRelayHi q)
    (hNe : (fullParabolaClearedRadii M q).Nonempty) :
    Nonempty (GoldbachPrimePair (2 * M)) ∧
    Nonempty (MidpointWaveActivationWitness M) := by
  obtain ⟨r, hr_mem⟩ := hNe
  obtain ⟨hr_odd_mem, hClear⟩ := Finset.mem_filter.mp hr_mem
  obtain ⟨hr_icc, hOdd⟩ := Finset.mem_filter.mp hr_odd_mem
  obtain ⟨_, hr_le_sub⟩ := Finset.mem_Icc.mp hr_icc
  obtain ⟨hq_le_M, _, hMin0⟩ := apexRelay_fullParabola_property hq11 hLo hHi
  have hq3 : 3 ≤ q := le_trans (by norm_num : 3 ≤ 11) hq11
  have hrq : r + q ≤ M := by linarith [Nat.sub_add_cancel hq_le_M]
  obtain ⟨hs_pr, hp_pr, hsum⟩ := cubeFloor_secantWing_zero_obstruction hq3
    ⟨by rw [hMin0]; exact Nat.zero_le r, hrq, hOdd⟩ hClear
  have hr_lt_M : r < M := by linarith
  obtain ⟨G, _, _⟩ :=
    Goldbach.limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
      hr_lt_M hs_pr hp_pr
  have hs3 : 3 ≤ M - r := le_trans hq3 (by linarith [Nat.sub_add_cancel (le_of_lt hr_lt_M)])
  have hp_ge_s : M - r ≤ M + r := le_trans (Nat.sub_le M r) (Nat.le_add_right M r)
  have hpred : (M + r) - 1 + 1 = M + r := Nat.sub_add_cancel (by linarith)
  have hnext : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff
      ((M + r) - 1) (M + r) := by
    refine ⟨hp_pr, by linarith, fun m hlo hhi => ?_⟩
    have hle : (M + r) - 1 + 1 ≤ m := Nat.succ_le_of_lt hlo
    rw [hpred] at hle; exact False.elim (Nat.not_le_of_lt hhi hle)
  have hmem_wave :
      M ∈ Goldbach.limits.EvenToMidpointRelationships.midpointGenerationWave
        (M + r) ((Finset.Icc 3 ((M + r) - 1)).filter Nat.Prime) := by
    apply Finset.mem_image.mpr
    refine ⟨M - r, ?_, by rw [add_comm, hsum, Nat.mul_div_right M Nat.two_pos]⟩
    rcases eq_or_lt_of_le hp_ge_s with heq | hlt
    · exact heq ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hs3, by linarith⟩, hs_pr⟩)
  obtain ⟨W, _, _⟩ :=
    Goldbach.limits.EvenToMidpointRelationships.midpointWaveActivation_of_nextPrimeAboveCutoff
      (by linarith) hnext hmem_wave
  exact ⟨⟨G⟩, ⟨W⟩⟩

/-- **`T4.6`:** Master Apex Relay Capstone reducing Binary Goldbach and `#113`
    `MidpointWaveActivationWitness` for all `M ≥ apexRelayLo q0` to `TwoSidedJacobsthalApexContract q0`. -/
theorem binary_goldbach_above_prefix_of_twoSidedJacobsthalApexContract
    {q0 : ℕ} (hq0_prime : Nat.Prime q0) (hq0_ge : 11 ≤ q0)
    (hContract : TwoSidedJacobsthalApexContract q0) :
    ∀ M : ℕ, apexRelayLo q0 ≤ M →
      Nonempty (GoldbachPrimePair (2 * M)) ∧
      Nonempty (MidpointWaveActivationWitness M) := by
  intro M hM
  obtain ⟨q, hq_pr, hq_ge, hLo, hHi⟩ :=
    exists_apexRelay_stage_covering_all_midpoints hq0_prime hq0_ge hM
  exact goldbach_of_fullParabolaClearedRadii_nonempty (le_trans hq0_ge hq_ge) hLo hHi
    (hContract q hq_pr hq_ge M hLo hHi)

/-- Prefix-coupled corollary wiring any prime `q0 ≥ 11` with `apexRelayLo q0 ≤ 30030`
    (`q0 = 11` or `q0 = 263`) directly into `#113`'s unconditional `≤ 60,060` constructive base. -/
theorem binary_goldbach_all_even_of_twoSidedJacobsthalApexContract_le_30030
    {q0 : ℕ} (hq0_prime : Nat.Prime q0) (hq0_ge : 11 ≤ q0)
    (hLo_le : apexRelayLo q0 ≤ 30030)
    (hContract : TwoSidedJacobsthalApexContract q0) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      Nonempty (GoldbachPrimePair E) := by
  apply Goldbach.ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation
  intro M hM_gt _hres
  exact (binary_goldbach_above_prefix_of_twoSidedJacobsthalApexContract hq0_prime hq0_ge hContract
    M (le_trans hLo_le (le_of_lt hM_gt))).2

end ApexRelayBand

end

#print axioms secantJ_identities_and_dvd_iff
#print axioms ptolemy_secant_sum_diff_product_laws
#print axioms universal_odd_prime_unified_nat_decoder_iff
#print axioms pythagorean_dual_cayley_decoder_iff
#print axioms g03_simultaneous_multiprime_decoder_iff
#print axioms eisenstein_dual_cayley_decoder_iff
#print axioms cubeFloor_secantWing_zero_obstruction
#print axioms apexRelay_bertrand_overlap
#print axioms exists_apexRelay_stage_covering_all_midpoints
#print axioms binary_goldbach_above_prefix_of_twoSidedJacobsthalApexContract

end ExactFlickerTheorem.Goldbach.Research.SecantCubeFloorPtolemyDecoder
