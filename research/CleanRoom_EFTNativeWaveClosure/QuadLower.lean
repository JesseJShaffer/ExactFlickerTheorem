module

public import QuadPrimeMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_lower_row {h m : ℕ} (hm : m ∈ Finset.Icc 1 h) :
    (if m=1 then slotG h 1 else 0) + (if m.Prime then slotBond h m 1 else 0) ≤
      shadowDivisorWeight m.primeFactors (slotG h)+packedSum h m/h := by
  obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp hm
  have hh : 0 < h := hp.trans hb
  have hv := div_nonneg (packed_sum_pos h m) (Nat.cast_nonneg (α:=ℚ) h)
  by_cases he : m=1
  · subst m
    simp only [ite_true,Nat.not_prime_one,ite_false,add_zero,Nat.primeFactors_one]
    simpa [shadowDivisorWeight] using hv
  rw [ite_eq_right he,zero_add]
  by_cases ht : m.Prime
  · rw [ite_eq_left ht,ht.primeFactors,shadow_divisor_weight_single_hit,slotBond,mul_one]
    exact le_add_of_nonneg_right hv
  rw [ite_eq_right ht]
  rcases lt_or_ge m.primeFactors.card 2 with hc|hc
  · exact add_nonneg (lifted_short_sign hh _ (fun _ hd => (Nat.prime_of_mem_primeFactors hd).pos)
      (by linarith)) hv
  have hs := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd m,
    (show 0<m from hp).ne'⟩
  have hw := (le_div_iff₀ (by positivity : (0:ℚ)<h)).mpr
    (packed_centered_read hp hb (Finset.Subset.refl _) hs hc)
  linarith only [(neg_le_abs _).trans hw]

theorem quad_mean_lower {h : ℕ} (hh : 16 ≤ h) :
    31/16*(slotH h-1)-12 ≤ quadMean h := by
  have hh' : 0 < h := by linarith
  have hp := (quad_harmonic h).1
  have h1 : slotH h-2 ≤
      (∑ m ∈ Finset.Icc 1 h, quadTaper h m*(if m=1 then slotG h 1 else 0)) := by
    have h0 : 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨le_rfl,hh'⟩
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_left h0]
    rw [quadTaper,Nat.cast_one,div_one,lifted_slot_one hh']
    field_simp
    linarith only [hp]
  have hw := quad_prime_clip hh
  rw [rungPrimes,Finset.sum_filter] at hw
  have hu := Finset.sum_le_sum (s:=Finset.Icc 1 h) (fun m hm =>
    mul_le_mul_of_nonneg_left (quad_lower_row hm) (quad_taper_pos hm))
  simp only [mul_add,Finset.sum_add_distrib] at hu
  have h2 : (∑ m ∈ Finset.Icc 1 h,quadTaper h m*(if m.Prime then slotBond h m 1 else 0)) ≥
      15/16*(slotH h-10) := by simpa only [mul_ite,mul_zero] using hw
  rw [quad_transpose]
  linarith only [hu,h1,h2,quad_packed_charge hh']


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
