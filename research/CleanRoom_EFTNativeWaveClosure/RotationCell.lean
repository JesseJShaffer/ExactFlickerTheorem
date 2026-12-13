module

public import RotationEndpoints

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_H_round {d Y N : ℕ} (hd : 0 < d) (hy : 0 < Y) (h : Y ≤ N) :
    |(slotH (N/d) - slotH (Y/d)) - (slotH N - slotH Y)| ≤ 2*d/(Y:ℚ) := by
  have h0 : 0 < N := hy.trans_le h
  have hh (v : ℕ) (hv : Y ≤ v) :
      1-(d:ℚ)/Y ≤ (↑(v/d):ℚ)*d/v ∧ (↑(v/d):ℚ)*d/v ≤ 1 := by
    have hp := hy.trans_le hv
    have hp' : (0:ℚ) < v := by exact_mod_cast hp
    have hm : (v:ℚ) ≤ ↑(v/d)*(d:ℚ)+d := by exact_mod_cast (Nat.lt_div_mul_add (a:=v) hd).le
    have hn : (↑(v/d):ℚ)*d ≤ v := by exact_mod_cast Nat.div_mul_le_self v d
    constructor
    · have hg : (d:ℚ)/v ≤ d/(Y:ℚ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hv)
      apply (sub_le_sub_left hg 1).trans
      rw [le_div_iff₀ hp',sub_mul,one_mul,div_mul_cancel₀ _ hp'.ne']
      linarith only [hm]
    · rwa [div_le_iff₀ hp',one_mul]
  have hr := grid_remainder_span hd hy h
  have hs := grid_remainder_mono hd hy h
  unfold gridRemainder slotG at hr hs
  have hm : 0 ≤ (d:ℚ)/N := by positivity
  rw [abs_le]
  have hv := hh N h
  have hw := hh Y le_rfl
  rw [show 2*d/(Y:ℚ)=2*((d:ℚ)/Y) by ring]
  constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2,hr,hs,hm]

theorem turn_cell {N D Y L d e : ℕ} (hD : 1 ≤ D) (hN : D^64 ≤ N)
    (hd : 1 ≤ d) (he : 1 ≤ e) (h1 : d ≤ D^2) (h2 : e ≤ D^2)
    (hY : N ≤ Y*D) (hy : Y ≤ N) (hl : N*N ≤ L) (hu : L+N ≤ 2*(N*N)) :
    |(nearSourceLiftedCount L (L+N) Y N d e:ℚ) - N*(slotH N-slotH Y)/(d*e:ℚ)| ≤
      60*N/(D:ℚ)^5 := by
  have hd0 : 0 < D := hD
  have hp : 0 < d := hd
  have ht : 0 < e := he
  have hn := lt_of_lt_of_le (by positivity) hN
  have hy0 : 0 < Y := Nat.pos_of_mul_pos_right (hn.trans_le hY)
  have he1 := turn_endpoint hD hN hd he h1 h2 hY hl ((Nat.le_add_right _ _).trans hu)
  have he2 := turn_endpoint hD hN hd he h1 h2 hY (hl.trans (Nat.le_add_right _ _)) hu
  have h4 := mul_le_mul_of_nonneg_left (turn_H_round hp hy0 hy)
    (by positivity : (0:ℚ) ≤ N/(d*e:ℚ))
  rw [← abs_of_nonneg (show (0:ℚ) ≤ N/(d*e:ℚ) by positivity),← abs_mul,
    abs_of_nonneg (show (0:ℚ) ≤ N/(d*e:ℚ) by positivity)] at h4
  have hx : N/(d*e:ℚ)*(2*d/(Y:ℚ)) ≤ 2*N/(D:ℚ)^5 := by
    have hm : D^6 ≤ Y*D := (Nat.pow_le_pow_right hd0 (by norm_num : 6 ≤ 64)).trans (hN.trans hY)
    rw [pow_succ] at hm
    have hs : (D:ℚ)^5 ≤ e*(Y:ℚ) := by
      exact_mod_cast (Nat.le_of_mul_le_mul_right hm hd0).trans (Nat.le_mul_of_pos_left Y ht)
    field_simp
    nlinarith only [hs]
  have h3 := h4.trans hx
  rw [turn_pair _ _ _ _ _ hy,abs_le]
  rw [show N*(slotH N-slotH Y)/(d*e:ℚ) = N/(d*e:ℚ)*(slotH N-slotH Y) by ring,
    show 60*N/(D:ℚ)^5=29*N/(D:ℚ)^5+29*N/(D:ℚ)^5+2*N/(D:ℚ)^5 by ring]
  rw [abs_le] at he1 he2 h3
  constructor <;> linarith only [he1.1,he1.2,he2.1,he2.2,h3.1,h3.2]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
