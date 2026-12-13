module

public import CubeNewtonMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem cube_prefix_upper {N a : ℕ} (hn : 0 < N) (ha : 2^(a+10) ≤ N*N) :
    cubeMass N (2^a) ≤ 1024*(1+((a:ℚ)+10)*slotCenter N 2)/1023 := by
  let Z := (2:ℕ)^a
  let T := 1024*Z
  have hz : 0 < Z := by unfold Z; positivity
  have hh : T = 2^(a+10) := by unfold T Z; rw [pow_add,mul_comm]; norm_num
  have hT : slotCenter N T ≤ 1+((a:ℚ)+10)*slotCenter N 2 := by
    rw [hh]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (cube_center_H hn (show 0<2^(a+10) by positivity)).trans (cube_H_octaves hn ha)
  have hs (p : ℕ) (hp : p ∈ rungPrimes Z) :
      1023*(Z:ℚ)*(slotCenter N p/p) ≤ (↑(T/p):ℚ)*slotCenter N p := by
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
    have h1 := (Finset.mem_Icc.mp hb).2
    have h2 : 1023*Z ≤ T/p*p := by
      have he := Nat.lt_div_mul_add (a:=T) hp.pos
      change 1024*Z < _ at he
      linarith
    have h3 : 1023*(Z:ℚ)/p ≤ ↑(T/p) := by
      apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℚ)<p)).mpr
      exact_mod_cast h2
    rw [show 1023*(Z:ℚ)*(slotCenter N p/p) = 1023*(Z:ℚ)/p*slotCenter N p by ring]
    exact mul_le_mul_of_nonneg_right h3 (slot_center_nonneg _ hp.pos)
  have he := (Finset.sum_le_sum hs).trans
    ((center_prefix_projection Z T hn).trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)))
  rw [← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<1023*Z)
  refine he.trans_eq ?_
  unfold T
  push_cast
  ring


def cubeBand (a b : ℕ) : Finset ℕ := rungPrimes (2^b) \ rungPrimes (2^a)

theorem cube_bank_nested {a b : ℕ} (h : a ≤ b) :
    rungPrimes (2^a) ⊆ rungPrimes (2^b) := by
  intro p hp
  have he := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl
    (Nat.pow_le_pow_right (by norm_num) h) he.1, he.2⟩

theorem cube_band_mass {N a b t : ℕ} (hn : 0 < N) (ht : 2400 ≤ t)
    (he : b = a + 200*t) (hb : b ≤ 800*t) (hh : 2^(b+10) ≤ N*N) :
    (∑ p ∈ cubeBand a b, slotCenter N p/p) ≤ 201*(t:ℚ)*slotCenter N 2 := by
  have ha : a ≤ b := by linarith
  have h1 := cube_prefix_upper hn hh
  have h2 := cube_prefix_lower hn (show 1 ≤ 2^a by exact Nat.one_le_pow _ _ (by norm_num))
    ((Nat.pow_le_pow_right (show 0<2 by norm_num) (show a ≤ b+10 by linarith)).trans hh)
  have h3 := cube_center_octaves hn a
  have h4 := (cube_octave_range hn).1
  have h5 : (b:ℚ)=(a:ℚ)+200*t := by exact_mod_cast he
  have h6 : (b:ℚ) ≤ 800*t := by exact_mod_cast hb
  have h7 : (2400:ℚ) ≤ t := by exact_mod_cast ht
  have h8 : (2400:ℚ)*slotCenter N 2 ≤ t*slotCenter N 2 :=
    mul_le_mul_of_nonneg_right h7 (by linarith only [h4])
  have h9 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ slotCenter N 2 by linarith only [h4])
  rw [cubeBand,Finset.sum_sdiff_eq_sub (cube_bank_nested ha)]
  unfold cubeMass at h1 h2
  linarith only [h1,h2,h3,h4,congrArg (fun z => z * slotCenter N 2) h5,h8,h9]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
