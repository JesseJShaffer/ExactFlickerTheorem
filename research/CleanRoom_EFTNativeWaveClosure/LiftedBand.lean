module

public import LiftedCell

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_bank_columns (L N Q : ℕ) :
    phaseTriangle L N (liftedBank N Q) =
      ∑ q ∈ rungPrimes Q,phaseTriangle L N (liftedCell N q) := by
  unfold liftedBank
  simpa only [one_mul] using
    (triangle_exchange L N (rungPrimes Q) (fun _ => 1) (liftedCell N))

theorem lifted_step_price {N a b d t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N)
    (hab : b=a+200*t) (hb : b ≤ 800*t) (hd : 0 < d)
    (he : b+d*t=2398*t) (L : ℕ) :
    phaseTriangle L N (liftedBank N (2^b)) - phaseTriangle L N (liftedBank N (2^a)) ≤
      893/864*(N:ℚ)^2*201/d := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hc : 0 < slotCenter N 2 := (by norm_num : (0:ℚ)<1/2).trans_le (cube_octave_range hn').1
  have ht' : 0 < t := by linarith
  have hd' : 0 < (d:ℚ)*t*slotCenter N 2 := by positivity
  have hh := (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show b+10 ≤ 2399*t by linarith)).trans
    (hn.trans (Nat.le_mul_of_pos_right N hn'))
  have hm := cube_band_mass hn' ht hab hb hh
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
    _ ≤ 893/864*(N:ℚ)^2*(201*t*slotCenter N 2)/((d:ℚ)*t*slotCenter N 2) := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hd'.le
    _ = _ := by field_simp

theorem lifted_empty (L N : ℕ) : phaseTriangle L N (liftedBank N (2^0)) = 0 := by
  rw [lifted_bank_columns]
  refine Finset.sum_eq_zero fun q hq => False.elim ?_
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hq
  exact hp.one_lt.not_ge (Finset.mem_Icc.mp hm).2


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
