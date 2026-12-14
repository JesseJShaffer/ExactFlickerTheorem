module

public import ReciprocalDepthBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_eq lifted_remainder_eq)

/-- Both complementary arms in a crossing are short. Keeping the whole
reciprocal quotient also gives the lower boundary for its carry axis. -/
theorem reciprocal_whole_short_support {N x m r v : ℕ}
    (hprod : x = (m * r) * v) (hm : m ≤ N) (hcross : N < m * r)
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    v ≤ N ∧ N < r * v := by
  have hfirst := reciprocal_shell_complement_short
    (show N * N < (m * r) * v by rw [← hprod]; exact hlo)
    (show (m * r) * v < (N + 1) * (N + 1) by rw [← hprod]; exact hhi)
  have hsecond : x = m * (r * v) := by rw [hprod, mul_assoc]
  have hc := reciprocal_shell_complement_short
    (show N * N < m * (r * v) by rw [← hsecond]; exact hlo)
    (show m * (r * v) < (N + 1) * (N + 1) by rw [← hsecond]; exact hhi)
  exact ⟨hfirst.elim (fun h => False.elim ((not_lt_of_ge h.1) hcross)) And.left,
    hc.elim And.right (fun h => False.elim ((not_lt_of_ge hm) h.2))⟩

/-- The source power and the reciprocal cutoff give the two simultaneous
rank restrictions on the whole quotient. -/
theorem reciprocal_whole_short_rank_extent {P : Finset ℕ} {N r v j : ℕ}
    (hr : 0 < r) (hv : v = ∏ p ∈ P, p) (hdepth : j ≤ P.card)
    (hhead : ∀ p ∈ P, r ≤ p) (hshort : v ≤ N) (hcross : N < r * v) :
    r ^ j ≤ N ∧ (N + 1) ^ j ≤ v ^ (j + 1) := by
  have hp : r ^ j ≤ v := by
    rw [hv]
    apply (Nat.pow_le_pow_right hr hdepth).trans
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hhead
  refine ⟨hp.trans hshort, ?_⟩
  calc
    (N + 1) ^ j ≤ (r * v) ^ j := Nat.pow_le_pow_left (Nat.succ_le_of_lt hcross) j
    _ = v ^ j * r ^ j := by rw [mul_pow, mul_comm]
    _ ≤ v ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp

theorem reciprocal_least_pivot_nonunit_complement {N q d r v : ℕ}
    (hqr : q ≤ r) (hv : r * r ≤ v) (hshort : v ≤ N) (hcross : N < (q * d) * r) :
    1 < d := by
  by_contra! h
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hqr h) (le_refl r)
  exact (not_lt_of_ge ((hmul.trans_eq (by simp)).trans (hv.trans hshort))) hcross

/-- With the pivot before the first cofactor source, the square endpoints
choose exactly one of the two exchanged axes at the same address. -/
theorem reciprocal_transverse_short_axis {N x q d r v : ℕ}
    (hprod : x = (q * d * r) * v)
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    let P := if q * v ≤ N then q * v else r * d
    let D := if q * v ≤ N then r * d else q * v
    P ≤ N ∧ N < D ∧ x = P * D := by
  have hsplit : x = (q * v) * (r * d) := hprod.trans (by ring)
  rcases reciprocal_shell_complement_short (hsplit ▸ hlo) (hsplit ▸ hhi) with h | h
  · simp [h.1, h.2, hsplit]
  · have he : x = r * d * (q * v) := hsplit.trans (by ring)
    simp [not_le_of_gt h.2, h.1, h.2, he]

/-- On either exchanged long axis the attached least label recovers
uniquely together with the complementary factor. -/
theorem reciprocal_short_axis_recover_label {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hhead : ∀ l : ℕ, l.Prime → l ∣ a → p ≤ l) :
    (p * a).minFac = p ∧ (p * a) / p = a := by
  have htwo := hp.two_le.trans (Nat.le_mul_of_pos_right p ha)
  have hpr := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) htwo))
  refine ⟨le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p a)) ?_, ?_⟩
  · rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p * a)) with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hp).mp h).symm
    · exact hhead _ hpr h
  · exact Nat.mul_div_right _ hp.pos

/-- A selected axis and its attached source give the strike and exact
quotient at the same wave position. The extra mask retains both digits. -/
theorem reciprocal_short_axis_mask_read {W t s x P a u b : ℕ}
    (hw : x = W * t + s) (hx : 0 < x) (hPa : 0 < P * a) (hb : 0 < b)
    (hprod : x = (P * a) * u) (Y : ℕ) :
    bPulse (P * a) (W * t) s = 1 ∧ x / (P * a) = u ∧ x % (P * a) = 0 ∧
    Y / (b * (P * a)) = (Y / (P * a)) / b ∧
    Y % (b * (P * a)) = Y % (P * a) + (P * a) * ((Y / (P * a)) % b) := by
  have hd : P * a ∣ x := ⟨u, hprod⟩
  refine ⟨(bPulse_eq_one_iff_dvd hPa (by rw [← hw]; exact hx)).mpr (hw ▸ hd), ?_,
    Nat.mod_eq_zero_of_dvd hd, lifted_quotient_eq Y _ _ hPa hb,
    lifted_remainder_eq Y _ _ hPa hb⟩
  rw [hprod, Nat.mul_div_cancel_left _ hPa]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

