module

public import ReciprocalPivotPairs
public import LeastBankShadowPairing

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules (lpfOf lpfCofactor lpfOf_mul_lpfCofactor)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_eq lifted_remainder_eq)

/-- The LPF exchange peels a placed source and preserves every later label. -/
theorem pivot_exchange_lpf_support {d : ℕ} (hd : 1 < d) (hsq : Squarefree d) :
    (lpfCofactor d).primeFactors = d.primeFactors.erase (lpfOf d) ∧
      ∀ p ∈ d.primeFactors.erase (lpfOf d), lpfOf d < p := by
  have hdpos : 0 < d := Nat.zero_lt_of_lt hd
  have hhits : bankPrimeHits d d = d.primeFactors := by
    unfold bankPrimeHits
    exact Finset.filter_eq_self.mpr fun p hp => Nat.le_of_dvd hdpos (Nat.mem_primeFactors.mp hp).2.1
  have hrad : bankRadical d d = d := by
    rw [bankRadical, hhits, Nat.prod_primeFactors_of_squarefree hsq]
  have hnon : bankRadical d d ≠ 1 := by
    rw [hrad]
    exact Nat.ne_of_gt hd
  obtain ⟨_, _, hs, ho⟩ := bank_lpf_peel (K := d) (x := d) hnon
  rw [hrad, hhits] at hs ho
  exact ⟨hs, ho⟩

/-- Taking a second owner extends the same least-source prefix. -/
theorem pivot_exchange_two_lpf_prefix_product (d : ℕ) :
    (lpfOf d * lpfOf (lpfCofactor d)) * lpfCofactor (lpfCofactor d) = d := by
  rw [mul_assoc, lpfOf_mul_lpfCofactor, lpfOf_mul_lpfCofactor]

/-- The integer prefix gate makes the new long axis larger and leaves
a strict upper reserve for the shifted-frame carry. -/
theorem pivot_exchange_long_axis {q d y c T : ℕ} (hyc : y * c = d)
    (hc : 0 < c) (hyq : y < q) (hcut : q * d < y * T) :
    d < q * c ∧ q * c < T := by
  refine ⟨hyc ▸ Nat.mul_lt_mul_of_pos_right hyq hc, ?_⟩
  have hxy : y * (q * c) = q * d := by rw [← hyc]; ring
  rw [← hxy] at hcut
  exact Nat.lt_of_not_ge fun h => (Nat.not_lt_of_ge (Nat.mul_le_mul_left y h)) hcut

/-- Both axes read one lifted pulse, including its exact quotient and
remainder at either endpoint of the contained wave frame. -/
theorem pivot_exchange_lifted_read {d y c : ℕ} (hyc : y * c = d)
    {q b : ℕ} (hd : 0 < d) (hq : 0 < q) (hb : 0 < b) (z : ℕ) :
    z / ((q * c) * (y * b)) = (z / (q * d)) / b ∧
      z % ((q * c) * (y * b)) = z % (q * d) + (q * d) * ((z / (q * d)) % b) := by
  have hm : (q * c) * (y * b) = b * (q * d) := by rw [← hyc]; ring
  rw [hm, lifted_quotient_eq z (q * d) b (Nat.mul_pos hq hd) hb,
    lifted_remainder_eq z (q * d) b (Nat.mul_pos hq hd) hb]
  exact ⟨rfl, rfl⟩

set_option exponentiation.threshold 5000 in
/-- Both product-level carry guards are monotone in the long axis. -/
theorem pivot_exchange_preserves_carry {d a N m : ℕ} (h : d ≤ a) :
    (m ^ 2000 ≤ N ^ 1996 * d ^ 500 → m ^ 2000 ≤ N ^ 1996 * a ^ 500) ∧
    (m ^ 3000 * N ^ 506 ≤ d ^ 4500 → m ^ 3000 * N ^ 506 ≤ a ^ 4500) := by
  exact ⟨fun hm => hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 500)),
    fun hm => hm.trans (Nat.pow_le_pow_left h 4500)⟩

/-- The signed upper estimate improves on both orientations when the
upper Euler value drops and the lower Euler value rises. -/
theorem pivot_exchange_signed_mean {oldLo oldHi newLo newHi evenMass oddMass : ℚ}
    (hlo : oldLo ≤ newLo) (hhi : newHi ≤ oldHi) (he : 0 ≤ evenMass) (ho : 0 ≤ oddMass) :
    evenMass * newHi - oddMass * newLo ≤ evenMass * oldHi - oddMass * oldLo := by
  exact sub_le_sub (mul_le_mul_of_nonneg_left hhi he) (mul_le_mul_of_nonneg_left hlo ho)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
