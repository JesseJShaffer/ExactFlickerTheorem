module

public import QuadLocal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_dual_max {N x p r : ℕ} (hn : 0<N) (hk : x.primeFactorsList.length ≤ 3)
    (hp : p ∈ x.primeFactors) (hr : r ∈ x.primeFactors.erase p) :
    shadowDivisorWeight x.primeFactors (slotG N) ≤ dualBond N p r 1 := by
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  have hr' := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos
  have hw := List.toFinset_card_le x.primeFactorsList
  rw [Nat.toFinset_factors] at hw
  have hu : ((x.primeFactors.erase p).erase r).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hp]
    exact Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add.mpr (hw.trans hk))
  rw [shadow_divisor_weight_pivot hp,shadow_divisor_weight_pivot hr]
  change shadowDivisorWeight _ (dualBond N p r) ≤ _
  rcases hu.eq_or_lt with he|he
  · obtain ⟨s,hs⟩ := Finset.card_eq_one.mp he
    have hv : s ∈ (x.primeFactors.erase p).erase r := by rw [hs];simp
    have hs' := (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).pos
    rw [hs,shadow_divisor_weight_single_hit]
    exact sub_le_self _ (dual_bond_sides hn hp' hr' hs').1
  rw [Finset.card_eq_zero.mp (show ((x.primeFactors.erase p).erase r).card=0 by linarith)]
  simp [shadowDivisorWeight]

theorem quad_primary_max {N x p : ℕ} (hn : 0<N) (hk : x.primeFactorsList.length ≤ 3)
    (hp : p ∈ x.primeFactors) :
    shadowDivisorWeight x.primeFactors (slotG N) ≤ slotBond N p 1 := by
  rcases (x.primeFactors.erase p).eq_empty_or_nonempty with he|⟨r,hr⟩
  · rw [shadow_divisor_weight_pivot hp,he]
    simp [shadowDivisorWeight,slotBond]
  refine (quad_dual_max hn hk hp hr).trans ?_
  exact (dual_bond_sides hn (Nat.prime_of_mem_primeFactors hp).pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos (show 0<1 by norm_num)).2.1

theorem quad_visible_max {N x p r : ℕ} (hn : 0<N) (hx : 0<x)
    (hk : x.primeFactorsList.length ≤ 3) (hp : p ∈ x.primeFactors)
    (hr : r ∈ quadVisible (quadGate N p) (x/p)) (he : r ≠ p) :
    shadowDivisorWeight x.primeFactors (slotG N) ≤ ((p:ℚ)-1)*r/N := by
  obtain ⟨hs,hh⟩ := Finset.mem_filter.mp hr
  have hv := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1)
    hx.ne' hs
  have ht := quad_dual_max hn hk hp (Finset.mem_erase.mpr ⟨he,hv⟩)
  have h1 := (Nat.prime_of_mem_primeFactors hp).pos
  have h2 := (Nat.prime_of_mem_primeFactors hv).pos
  have hb : p*r ≤ N := (Nat.mul_le_mul_left _ hh).trans
    ((Nat.le_mul_of_pos_left _ (show 0<64 by norm_num)).trans (quad_gate_size N p))
  have h3 := (slot_center_range hn h1 h2 hb).2.2
  have h4 := (slot_center_range hn h1 (show 0<1 by norm_num)
    (by rw [mul_one];exact (Nat.le_mul_of_pos_right _ h2).trans hb)).1
  rw [dualBond,mul_one] at ht
  linarith only [ht,h3,h4]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
