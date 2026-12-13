module

public import HarmonicPrimeTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Do not detach the label price from the reciprocal size of its cofactor interval. -/
theorem terminal_clip_price {N : ℕ} (hn : 0 < N) (a b L H : ℕ) (hb : 2^b ≤ N) :
    (∑ x ∈ Finset.Ioc L (L+H),terminalPrice N (2^a) x) ≤
      (H/(1+(b:ℚ)/2) + ↑((2:ℕ)^a:ℕ)*(↑((2:ℕ)^b):ℚ)^4) * (32*((a:ℚ)+5)/31) := by
  let Z := (2:ℕ)^a
  let D := (2:ℕ)^b
  let R := (H:ℚ)/(1+(b:ℚ)/2)+(Z:ℚ)*(D:ℚ)^4
  have hr : 0 ≤ R := by unfold R; positivity
  refine (terminal_window N Z L H hb).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (center_prefix_mass hn a) hr)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  have hpos : 0 < (p:ℚ) := by exact_mod_cast h2.pos
  have hle : (p:ℚ) ≤ Z := by exact_mod_cast (Finset.mem_Icc.mp h1).2
  have hc : (collarClearCount L H p D:ℚ) ≤ R/p := by
    refine (collar_window_bound L H b h2.pos).trans ?_
    unfold R
    rw [add_div,div_right_comm (H:ℚ)]
    exact add_le_add le_rfl ((le_div_iff₀ hpos).mpr
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (by positivity)))
  exact (mul_le_mul_of_nonneg_right hc (slot_center_nonneg N h2.pos)).trans_eq (by ring)

theorem terminal_scale_binary {a k N : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k)
    (hon : 2^(40*(k*a)) ≤ N) :
    2^a ≤ N ∧ 2^(9*(k*a)) ≤ N ∧ 256*(k*a)*2^a*(2^(9*(k*a)))^4 ≤ N := by
  have hka : a ≤ k*a := Nat.le_mul_of_pos_left _ hk
  have ht : 256*(k*a) ≤ 2^(8+k*a) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k*a)).le
  have hp {i : ℕ} (h : i ≤ 40*(k*a)) := (Nat.pow_le_pow_right (show 0<2 by norm_num) h).trans hon
  refine ⟨hp (by linarith),hp (by linarith),
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans ?_⟩
  rw [← pow_mul,← pow_add,← pow_add]
  apply hp
  linarith

theorem terminal_scale_numeric {a k N : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k)
    (hon : 2^(40*(k*a)) ≤ N) :
    (4*(k:ℚ))*((N/(1+(↑(9*(k*a):ℕ):ℚ)/2)
      + (↑((2:ℕ)^a):ℚ)*(↑((2:ℕ)^(9*(k*a))):ℚ)^4) * (32*((a:ℚ)+5)/31)) ≤ N := by
  let C := (↑((2:ℕ)^a):ℚ)*(↑((2:ℕ)^(9*(k*a))):ℚ)^4
  have he : 256*((k:ℚ)*a)*C ≤ N := by
    unfold C
    rw [← mul_assoc]
    exact_mod_cast (terminal_scale_binary ha hk hon).2.2
  have ka : 0 < (k:ℚ) := by exact_mod_cast hk
  have aa : 100 ≤ (a:ℚ) := by exact_mod_cast ha
  have ap : 0 < (a:ℚ) := by linarith
  have ht : C ≤ N/(256*((k:ℚ)*a)) := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hb : (N:ℚ)/(1+(↑(9*(k*a):ℕ):ℚ)/2) ≤ N/(9*((k:ℚ)*a)/2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add hb ht) (show (0:ℚ) ≤ 32*((a:ℚ)+5)/31 by positivity))
    (by positivity : 0 ≤ 4*(k:ℚ))).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left aa (Nat.cast_nonneg N : (0:ℚ)≤N),
    Nat.cast_nonneg N (α := ℚ)]

theorem terminal_clip_cap {N a k : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k)
    (hon : 2^(40*(k*a)) ≤ N) (L : ℕ) :
    4*(k:ℚ)*(∑ x ∈ Finset.Ioc L (L+N),terminalPrice N (2^a) x) ≤ N := by
  have hn := (by positivity : 0 < (2:ℕ)^(40*(k*a))).trans_le hon
  exact (mul_le_mul_of_nonneg_left
    (terminal_clip_price hn a (9*(k*a)) L N (terminal_scale_binary ha hk hon).2.1)
    (by positivity : (0:ℚ)≤4*k)).trans (terminal_scale_numeric ha hk hon)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
