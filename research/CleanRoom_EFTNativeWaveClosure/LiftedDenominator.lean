module

public import LiftedLabels

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_height_compare {N q : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hq : 0 < q) (hle : q ≤ liftedCut N) :
    2 ≤ N/q ∧ slotH N ≤ 3*(slotH (N/q)-1) := by
  let t := cubeScale N
  obtain ⟨ht,ho,hp⟩ := cube_scale_range hn
  have hn' := lt_of_lt_of_le (by positivity) ho
  obtain ⟨hh,hv⟩ := lifted_band_height (b:=1200*t) (d:=1198) ht ho (by norm_num)
    (by unfold t; ring) hq hle
  rw [← pow_mul] at hp
  have hm : 2^(800*t*3) ≤ N*N := by
    have hs := Nat.mul_le_mul ho ho
    rw [← pow_add] at hs
    exact (Nat.pow_le_pow_right (by norm_num) (by unfold t; linarith)).trans hs
  have h1 := (slotH_mono hp.le).trans (cube_H_octaves hn' hm)
  have h2 := mul_le_mul (show (2400:ℚ) ≤ t by exact_mod_cast ht)
    (cube_octave_range hn').1 (by norm_num) (Nat.cast_nonneg _)
  change 1198*(t:ℚ)*slotCenter N 2 ≤ _ at hv
  push_cast at h1
  change slotH N ≤ 1+(800*(t:ℚ)*3)*slotCenter N 2 at h1
  exact ⟨hh,by linarith only [hv,h1,h2]⟩

theorem lifted_cell_product {N q x : ℕ} (hq : 0 < q) (hh : 2 ≤ N/q)
    (hx : 0 < x) (hd : q ∣ x) :
    (slotH (N/q)-1)*liftedCell N q x =
      slotBond N q 1 * shadowDivisorWeight (x/q).primeFactors (slotG (N/q)) := by
  have hu : 0 < x/q := Nat.div_pos (Nat.le_of_dvd hx hd) hq
  have hhp : 0 < N/q := by linarith
  have hp := lifted_height hh
  have hf : 0 < (↑(N/q).factorial:ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [liftedCell,liftedFactor,lifted_row,ite_eq_left hd,slot_full_physical hhp hu,liftedValue]
  field_simp

theorem lifted_scale_quotient {N q : ℕ} (hq : 0 < q) (hh : 2 ≤ N/q) :
    N ≤ 2*q*(N/q) := by
  have ht := Nat.lt_div_mul_add (a:=N) hq
  have hp := Nat.mul_le_mul_right q hh
  rw [mul_comm (N/q)] at ht
  rw [mul_comm (N/q)] at hp
  linarith only [ht,hp,Nat.zero_le q]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
