module

public import FullProperSourceFold
public import NearSquarePhaseCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (ProperFlicker)

def sharpFrontierSources (N x : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun p => ProperFlicker p x)

theorem sharp_frontier_prime_score {N x : ℕ} (hp : x.Prime) (hN : 1 ≤ N) (hNx : N < x) :
    fullShadowLow (sharpFrontierSources N x) N = 1 := by
  have hE : sharpFrontierSources N x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hdm, hdF⟩ := Finset.mem_filter.mp hd
    obtain h | h := hp.eq_one_or_self_of_dvd d hdF.2.1
    · exact hdF.1.ne_one h
    · exact (not_le_of_gt hNx) (h ▸ (Finset.mem_Icc.mp hdm).2)
  rw [hE]
  simp [fullShadowLow, shadowDivisorWeight, hN]

/-- A prime above the sharp square frontier leaves a cofactor at most
N. A composite row then has zero total cutoff score. -/
theorem sharp_frontier_zero_of_large_source {N x p : ℕ}
    (hL : N * N < x) (hU : x < (N + 1) * (N + 1))
    (hp : p.Prime) (hdvd : p ∣ x) (hbig : N < p) (hnp : ¬ x.Prime) :
    fullShadowLow (sharpFrontierSources N x) N = 0 := by
  obtain ⟨u, hxu⟩ := hdvd
  have huN : u ≤ N := by
    by_contra! h
    exact (not_le_of_gt hU) (hxu ▸ Nat.mul_le_mul (Nat.succ_le_of_lt hbig) (Nat.succ_le_of_lt h))
  have hx0 : 0 < x := Nat.zero_lt_of_lt hL
  have hu1 : u ≠ 1 := fun h => hnp (by simpa [hxu, h] using hp)
  have hu0 : u ≠ 0 := fun h => (Nat.ne_of_gt hx0) (by simp [hxu, h])
  have hu2 : 2 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · exact (hu0 h).elim
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne h hu1.symm)
  have hm := Nat.minFac_prime hu1
  have hmx : u.minFac ∣ x := hxu ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd u) p
  have hmN : u.minFac ≤ N := (Nat.minFac_le (Nat.zero_lt_of_lt hu2)).trans huN
  have hsupport := full_fold_proper_support hx0 hL.le
  have hne : (x.primeFactors.filter (fun d => d ≤ N)).Nonempty := by
    refine ⟨u.minFac, Finset.mem_filter.mpr ⟨?_, hmN⟩⟩
    exact (Nat.mem_primeFactors_of_ne_zero hx0.ne').mpr ⟨hm, hmx⟩
  have hpd : p ∣ x := ⟨u, hxu⟩
  have hxN : x ≤ N * p := by
    rw [hxu, mul_comm N p]
    exact Nat.mul_le_mul_left p huN
  unfold sharpFrontierSources
  rw [← hsupport, full_shadow_low_neg_high hne N,
    full_shadow_high_zero_of_large_prime hx0 hp hpd hbig hxN, neg_zero]

theorem sharp_frontier_even_squarefree_zero {N x : ℕ}
    (hL : N * N < x) (hU : x < (N + 1) * (N + 1)) (hsq : Squarefree x)
    (he : Even x.primeFactors.card) (hnp : ¬ x.Prime) :
    fullShadowLow (sharpFrontierSources N x) N = 0 := by
  have hx0 : 0 < x := Nat.zero_lt_of_lt hL
  by_cases h : ∀ p ∈ x.primeFactors, p ≤ N
  · have hf : x.primeFactors.filter (fun d => d ≤ N) = x.primeFactors :=
      Finset.filter_eq_self.mpr h
    have hp := Nat.prod_primeFactors_of_squarefree hsq
    have hne : x.primeFactors.Nonempty := by
      by_contra hn
      have hem := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [hem, Finset.prod_empty] at hp
      rw [← hp] at hL hU
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst N
        norm_num at hU
      · exact (not_le_of_gt hL) (Nat.mul_le_mul hN hN)
    unfold sharpFrontierSources
    rw [← full_fold_proper_support hx0 hL.le, hf]
    exact even_full_shadow_square_midpoint hne he
      (by simpa only [hp] using hL) (by simpa only [hp] using hU)
  · push Not at h
    obtain ⟨p, hmem, hpN⟩ := h
    obtain ⟨hp, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hx0.ne').mp hmem
    exact sharp_frontier_zero_of_large_source hL hU hp hpd hpN hnp

/-- A repeated source and a squarefree divisor lift to one of two
Flicker moduli, according to whether the divisor already uses the source. -/
theorem squareful_lifted_divisor_support {p d x : ℕ}
    (hp : p.Prime) (hd : Squarefree d) (hdx : d ∣ x) (hsx : p * p ∣ x) :
    (p * p) * d ∣ x ∨ (p * p) * (d / p) ∣ x := by
  by_cases hpd : p ∣ d
  · have he : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hep : ¬ p ∣ d / p := by
      intro h
      apply Nat.squarefree_iff_prime_squarefree.mp hd p hp
      rw [← he]
      exact Nat.mul_dvd_mul_left p h
    have hcop : (p * p).Coprime (d / p) := by
      simpa only [pow_two] using (hp.coprime_iff_not_dvd.mpr hep).pow_left 2
    exact Or.inr (hcop.mul_dvd_of_dvd_of_dvd hsx ((Nat.div_dvd_of_dvd hpd).trans hdx))
  · have hcop : (p * p).Coprime d := by
      simpa only [pow_two] using (hp.coprime_iff_not_dvd.mpr hpd).pow_left 2
    exact Or.inl (hcop.mul_dvd_of_dvd_of_dvd hsx hdx)

/-- Recenter the square at the source and retain the integer part
modulo the cofactor modulus. -/
theorem lifted_square_phase_remainder (p s a b : ℕ) :
    ((p + s) * (p + s) + b) % (p * a) =
      (((p + 2 * s) % a) * p + s * s + b) % (p * a) := by
  have hdm := Nat.div_add_mod (p + 2 * s) a
  have hmul := congrArg (fun z : ℕ => z * p) hdm
  have h :
      (p + s) * (p + s) + b =
        ((p + 2 * s) % a) * p + s * s + b + (p * a) * ((p + 2 * s) / a) := by
    nlinarith
  rw [h, Nat.add_mul_mod_self_left]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
