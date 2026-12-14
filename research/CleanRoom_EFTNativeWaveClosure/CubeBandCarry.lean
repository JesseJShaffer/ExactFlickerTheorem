module

public import CubeBandWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem cube_band_price {N t a b d : ℕ} (ht : 2400 ≤ t) (hd : 0 < d)
    (he : b=a+200*t) (hb : b ≤ 800*t) (hh : 2^(b+10) ≤ N*N)
    (hz : 2^(d*t) ≤ N) (L : ℕ) :
    (∑ x ∈ Finset.Ioc L (L+N),terminalPrice N (2^b) x) -
      (∑ x ∈ Finset.Ioc L (L+N),terminalPrice N (2^a) x) ≤
    ((N:ℚ)/((d:ℚ)*t*slotCenter N 2) + ↑((2:ℕ)^b)*(↑((2:ℕ)^(d*t)):ℚ)^2) *
      (201*(t:ℚ)*slotCenter N 2) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hz
  let Z := (2:ℕ)^b
  let D := (2:ℕ)^(d*t)
  have hD : 0 < D := by unfold D; positivity
  let c := slotCenter N 2
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (cube_octave_range hn).1
  have ht' : 0 < (t:ℚ) := by exact_mod_cast (show 0 < t by linarith)
  let R := (N:ℚ)/((d:ℚ)*t*c)+(Z:ℚ)*(D:ℚ)^2
  have hr : 0 ≤ R := by unfold R; positivity
  refine (cube_band_window N L N (a:=a) (b:=b) (by linarith) hz).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cube_band_mass hn ht he hb hh) hr)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
  have hpos : 0 < (p:ℚ) := by exact_mod_cast h2.pos
  have hle : (p:ℚ) ≤ Z := by exact_mod_cast (Finset.mem_Icc.mp h1).2
  have hh' : (d:ℚ)*t*c ≤ slotH D := by
    simpa only [Nat.cast_mul] using cube_center_octaves hn (d*t)
  have hx : (collarClearCount L N p D:ℚ) ≤ R/p := by
    refine (cube_window L N D h2.pos hD).trans ?_
    unfold R
    rw [add_div,div_right_comm (N:ℚ) (d*t*c)]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity : 0 ≤ (N:ℚ)/p) (by positivity) hh')
      ((le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (by positivity)))
  exact (mul_le_mul_of_nonneg_right hx (slot_center_nonneg N h2.pos)).trans_eq (by ring)

theorem cube_room_binary {t : ℕ} (ht : 24 ≤ t) : 201*t*1099 ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => norm_num
  | succ t h ih =>
    rw [pow_succ]
    linarith

theorem cube_room_price {N t b d : ℕ} (ht : 2400 ≤ t) (hd : 0 < d) (hu : d ≤ 1099)
    (he : b + 2*(d*t) = 2398*t) (hn : 2^(2399*t) ≤ N) :
    ((N:ℚ)/((d:ℚ)*t*slotCenter N 2) + ↑((2:ℕ)^b)*(↑((2:ℕ)^(d*t)):ℚ)^2) *
      (201*(t:ℚ)*slotCenter N 2) ≤ 202*(N:ℚ)/d := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hc := cube_octave_range hn'
  have hpos : 0 < slotCenter N 2 := by linarith only [hc.1]
  have hd' : 0 < (d:ℚ) := by positivity
  have ht' : 0 < (t:ℚ) := by exact_mod_cast (show 0 < t by linarith)
  have hb : 2^b * (2^(d*t))^2 * (201*t*d) ≤ N := by
    rw [← pow_mul,mul_comm (d*t) 2,← pow_add,he]
    refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (201*t) hu).trans
      (cube_room_binary (show 24 ≤ t by linarith)))).trans ?_
    rw [← pow_add,show 2398*t+t=2399*t by ring]
    exact hn
  let Y : ℚ := ↑((2:ℕ)^b)*(↑((2:ℕ)^(d*t)):ℚ)^2
  have hy : Y*(201*(t:ℚ)*d) ≤ N := by unfold Y; exact_mod_cast hb
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hh : Y*(201*(t:ℚ)*slotCenter N 2) ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ hd']
    refine le_trans (le_of_eq (by ring : _ = Y*(201*(t:ℚ)*d)*slotCenter N 2)) ?_
    exact (mul_le_mul_of_nonneg_left hc.2 (by positivity : 0 ≤ Y*(201*(t:ℚ)*d))).trans
      (by simpa using hy)
  rw [add_mul]
  refine (add_le_add le_rfl hh).trans_eq ?_
  field_simp
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
