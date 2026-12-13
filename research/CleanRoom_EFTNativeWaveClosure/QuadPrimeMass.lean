module

public import QuadGain

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def quadPrimeMass (h v : ℕ) := ∑ p ∈ rungPrimes v,slotBond h p 1/p

theorem quad_prime_mass {h v : ℕ} (hv : 0 < v) (hh : v ≤ h) :
    slotH v-5 ≤ quadPrimeMass h v := by
  have hh' := hv.trans_le hh
  have hp : v ≤ h*h := hh.trans (Nat.le_mul_of_pos_left _ hh')
  have hw := cube_prefix_lower hh' hv hp
  have ha (p : ℕ) (h1 : p ∈ rungPrimes v) :
      slotCenter h p/p ≤ slotBond h p 1/p+1/(h:ℚ) := by
    obtain ⟨h2,h3⟩ := Finset.mem_filter.mp h1
    have hb := (slot_center_range hh' h3.pos (show 0<1 by norm_num)
      (by rw [mul_one];exact (Finset.mem_Icc.mp h2).2.trans hh)).2.2
    have hm : slotCenter h p-slotBond h p 1 ≤ p*(1/(h:ℚ)) := by
      rw [mul_one_div]
      rw [Nat.cast_one,mul_one] at hb
      exact hb.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h4 := h3.pos
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity : (0:ℚ)<p),mul_comm]
    exact hm
  have hc : (↑(rungPrimes v).card:ℚ) ≤ h := by
    have he := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 v))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at he
    exact_mod_cast he.trans hh
  have he : (↑(rungPrimes v).card:ℚ)*(1/h:ℚ) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℚ)<h),one_mul]
    exact hc
  have hs := Finset.sum_le_sum ha
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  unfold quadPrimeMass
  unfold cubeMass at hw
  linarith only [he,hw,hs]

theorem quad_prime_clip {h : ℕ} (hh : 16 ≤ h) :
    15/16*(slotH h-10) ≤
      ∑ p ∈ rungPrimes h,quadTaper h p*slotBond h p 1 := by
  let v := h/16
  have hv : 0 < v := Nat.div_pos hh (by norm_num)
  have hl : v ≤ h := Nat.div_le_self _ _
  have hu : h ≤ 2^5*v := by
    have he := Nat.lt_div_mul_add (a:=h) (show 0 < 16 by norm_num)
    change h < v*16+16 at he
    norm_num
    linarith only [he,hv]
  have hw := quad_prime_mass hv hl
  have ht := dual_H_octaves hv 5
  norm_num at ht hu
  refine le_trans (b:=15/16*quadPrimeMass h v)
    (by linarith only [ht,slotH_mono hu,hw]) ?_
  unfold quadPrimeMass
  rw [Finset.mul_sum]
  have he : rungPrimes v ⊆ rungPrimes h := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hb.pos,(Finset.mem_Icc.mp ha).2.trans hl⟩,hb⟩
  have hh' := hv.trans_le hl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg he fun p hp _ =>
    mul_nonneg (quad_taper_pos (Finset.mem_filter.mp hp).1)
      (dual_bond_pos hh' (Finset.mem_filter.mp hp).2.pos (by norm_num)))
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hm : (16:ℚ)*p ≤ h := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp ha).2).trans (Nat.mul_div_le h 16)
  have h0 := hb.pos
  have hx : 15/16*(1/(p:ℚ)) ≤ quadTaper h p := by
    rw [quadTaper]
    field_simp
    linarith only [hm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx
    (dual_bond_pos hh' h0 (by norm_num : 0<1)))
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
