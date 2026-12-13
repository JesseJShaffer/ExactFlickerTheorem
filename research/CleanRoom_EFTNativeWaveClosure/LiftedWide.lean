module

public import LiftedDepth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem lifted_wide_mass {N a b t : ℕ} (hn : 0 < N) (ht : 2400 ≤ t)
    (he : b = a + 200*t) (hb : b ≤ 1200*t) (hh : 2^(b+10) ≤ N*N) :
    (∑ p ∈ cubeBand a b, slotCenter N p/p) ≤ 202*(t:ℚ)*slotCenter N 2 := by
  have ha : a ≤ b := by linarith
  have h1 := cube_prefix_upper hn hh
  have h2 := cube_prefix_lower hn (show 1 ≤ 2^a by exact Nat.one_le_pow _ _ (by norm_num))
    ((Nat.pow_le_pow_right (show 0<2 by norm_num) (show a ≤ b+10 by linarith)).trans hh)
  have h3 := cube_center_octaves hn a
  have h4 := (cube_octave_range hn).1
  have h5 : (b:ℚ)=(a:ℚ)+200*t := by exact_mod_cast he
  have h6 : (b:ℚ) ≤ 1200*t := by exact_mod_cast hb
  have h7 : (2400:ℚ) ≤ t := by exact_mod_cast ht
  have h8 : (2400:ℚ)*slotCenter N 2 ≤ t*slotCenter N 2 :=
    mul_le_mul_of_nonneg_right h7 (by linarith only [h4])
  have h9 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ slotCenter N 2 by linarith only [h4])
  rw [cubeBand,Finset.sum_sdiff_eq_sub (cube_bank_nested ha)]
  unfold cubeMass at h1 h2
  linarith only [h1,h2,h3,h4,congrArg (fun z => z * slotCenter N 2) h5,h8,h9]


theorem lifted_wide_step {N a b d t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N)
    (hab : b=a+200*t) (hb : b ≤ 1200*t) (hd : 0 < d)
    (he : b+d*t=2398*t) (L : ℕ) :
    phaseTriangle L N (liftedBank N (2^b)) - phaseTriangle L N (liftedBank N (2^a)) ≤
      893/864*(N:ℚ)^2*202/d := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hc : 0 < slotCenter N 2 := (by norm_num : (0:ℚ)<1/2).trans_le (cube_octave_range hn').1
  have ht' : 0 < t := by linarith
  have hd' : 0 < (d:ℚ)*t*slotCenter N 2 := by positivity
  have hh := (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show b+10 ≤ 2399*t by linarith)).trans
    (hn.trans (Nat.le_mul_of_pos_right N hn'))
  have hm := lifted_wide_mass hn' ht hab hb hh
  rw [lifted_bank_columns,lifted_bank_columns,← Finset.sum_sdiff_eq_sub (cube_bank_nested
    (show a ≤ b by linarith))]
  calc
    _ ≤ ∑ q ∈ cubeBand a b,893/864*(N:ℚ)^2*(slotCenter N q/q) /
            ((d:ℚ)*t*slotCenter N 2) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hv := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
      have hq' := hv.2.pos
      obtain ⟨h1,h2⟩ := lifted_band_height ht hn hd he hq' (Finset.mem_Icc.mp hv.1).2
      have hx := slot_center_nonneg N hq'
      exact (lifted_uniform_cell hn' hq' h1 L).trans
        (div_le_div_of_nonneg_left (by positivity) hd' h2)
    _ ≤ 893/864*(N:ℚ)^2*(202*t*slotCenter N 2)/((d:ℚ)*t*slotCenter N 2) := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hd'.le
    _ = _ := by field_simp



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
