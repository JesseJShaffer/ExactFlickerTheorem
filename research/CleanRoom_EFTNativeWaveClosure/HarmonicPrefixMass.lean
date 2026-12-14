module

public import HarmonicCenterProduct

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem center_prefix_projection (Z T : ℕ) {N : ℕ} (hn : 0 < N) :
    (∑ p ∈ rungPrimes Z,(↑(T/p):ℚ)*slotCenter N p) ≤ T*slotCenter N T := by
  have he (p : ℕ) (hp : p ∈ rungPrimes Z) :
      (↑(T/p):ℚ)*slotCenter N p ≤
        ∑ x ∈ Finset.Icc 1 T,if p ∣ x then slotCenter N p else 0 := by
    have hpos := (Finset.mem_filter.mp hp).2.pos
    have hh : (Finset.Icc 1 (T/p)).card ≤ ((Finset.Icc 1 T).filter (fun x => p ∣ x)).card := by
      refine Finset.card_le_card_of_injOn (fun j => p*j) ?_
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpos h)
      intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      have hjt := (Nat.le_div_iff_mul_le hpos).mp hu
      rw [mul_comm j] at hjt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hpos hl,hjt⟩,dvd_mul_right _ _⟩
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (slot_center_nonneg _ hpos)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ Finset.Icc 1 T,slotCenter N T := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
      rw [← Finset.sum_filter]
      refine (slot_center_row hn hl ?_).trans (slot_center_mono _ hu)
      intro p hp
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hm).2,hd,Nat.ne_of_gt hl⟩
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

theorem center_prefix_mass {N : ℕ} (hn : 0 < N) (a : ℕ) :
    (∑ p ∈ rungPrimes (2^a),slotCenter N p / p) ≤ 32*((a:ℚ)+5)/31 := by
  let Z := (2:ℕ)^a
  let T := 32*Z
  have hz : 0 < Z := by unfold Z; positivity
  have hh : T = 2^(a+5) := by unfold T Z; rw [pow_add,mul_comm]; norm_num
  have hT : slotCenter N T ≤ (a:ℚ)+5 := by
    simpa only [hh,Nat.cast_add,Nat.cast_ofNat] using slot_center_octave hn (a+5)
  have hs (p : ℕ) (hp : p ∈ rungPrimes Z) :
      31*(Z:ℚ)*(slotCenter N p/p) ≤ (↑(T/p):ℚ)*slotCenter N p := by
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
    have h1 := (Finset.mem_Icc.mp hb).2
    have h2 : 31*Z ≤ T/p*p := by
      have he := Nat.lt_div_mul_add (a:=T) hp.pos
      change 32*Z < _ at he
      linarith
    have h3 : 31*(Z:ℚ)/p ≤ ↑(T/p) := by
      apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℚ)<p)).mpr
      exact_mod_cast h2
    rw [show 31*(Z:ℚ)*(slotCenter N p/p) = 31*(Z:ℚ)/p*slotCenter N p by ring]
    exact mul_le_mul_of_nonneg_right h3 (slot_center_nonneg _ hp.pos)
  have he := (Finset.sum_le_sum hs).trans
    ((center_prefix_projection Z T hn).trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)))
  rw [← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<31*Z)
  refine he.trans_eq ?_
  unfold T
  push_cast
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
