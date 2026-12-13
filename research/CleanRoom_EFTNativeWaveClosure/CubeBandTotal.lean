module

public import CubeBandCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def cubeClip (N L a : ℕ) : ℚ :=
  ∑ x ∈ Finset.Ioc L (L+N),terminalPrice N (2^a) x

theorem cube_first_clip (N L : ℕ) : cubeClip N L 0 = 0 := by
  refine Finset.sum_eq_zero fun x _ => ite_eq_right ?_
  intro h
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h.1
  have hh := (Finset.mem_Icc.mp h1).2
  rw [pow_zero] at hh
  exact h2.one_lt.not_ge hh

theorem cube_step_price {N a b d t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N)
    (hab : b=a+200*t) (hb : b ≤ 800*t) (hd : 0 < d) (hu : d ≤ 1099)
    (he : b+2*(d*t)=2398*t) (L : ℕ) :
    cubeClip N L b - cubeClip N L a ≤ 202*(N:ℚ)/d := by
  have hn' := lt_of_lt_of_le (by positivity) hn
  have hex {i : ℕ} (h : i ≤ 2399*t) : 2^i ≤ N :=
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h).trans hn
  have hh := (hex (show b+10 ≤ 2399*t by linarith)).trans (Nat.le_mul_of_pos_right N hn')
  exact (cube_band_price ht hd hab hb hh (hex (by linarith)) L).trans
    (cube_room_price ht hd hu he hn)

/-- All four bands share the same shift. No condition on the wave phase. -/
theorem cube_clip_cost {N t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N) (L : ℕ) :
    1000*cubeClip N L (800*t) ≤ 864*(N:ℚ) := by
  have h1 := cube_step_price (a:=0) (b:=200*t) (d:=1099)
    ht hn (by ring) (by linarith) (by norm_num) le_rfl (by ring) L
  have h2 := cube_step_price (a:=200*t) (b:=400*t) (d:=999)
    ht hn (by ring) (by linarith) (by norm_num) (by norm_num) (by ring) L
  have h3 := cube_step_price (a:=400*t) (b:=600*t) (d:=899)
    ht hn (by ring) (by linarith) (by norm_num) (by norm_num) (by ring) L
  have h4 := cube_step_price (a:=600*t) (b:=800*t) (d:=799)
    ht hn (by ring) le_rfl (by norm_num) (by norm_num) (by ring) L
  rw [cube_first_clip] at h1
  push_cast at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4,Nat.cast_nonneg N (α:=ℚ)]

theorem cube_triangle_cost {N t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N) :
    1000*phaseTriangle (N*N) N (terminalPrice N (2^(800*t))) ≤ 864*(N:ℚ)^2 := by
  unfold phaseTriangle
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range N,864*(N:ℚ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [slot_rank_translate]
      exact cube_clip_cost ht hn (N*N+i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]; ring

def cubeScale (N : ℕ) := Nat.log 2 N / 2400 + 1

theorem cube_scale_range {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    2400 ≤ cubeScale N ∧ 2^(2399*cubeScale N) ≤ N ∧ N < (2^(800*cubeScale N))^3 := by
  have hp : N ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at hn
    linarith
  have ht : 2399 ≤ Nat.log 2 N/2400 :=
    (Nat.le_div_iff_mul_le (by norm_num : (0:ℕ)<2400)).mpr hn
  have h : 2400 ≤ cubeScale N := Nat.succ_le_succ ht
  refine ⟨h,?_,?_⟩
  · have he := Nat.div_mul_le_self (Nat.log 2 N) 2400
    exact (Nat.pow_le_pow_right (show 0<2 by norm_num) (show 2399*cubeScale N ≤ Nat.log 2 N by
      unfold cubeScale; linarith only [he,ht])).trans (Nat.pow_log_le_self 2 hp)
  · rw [← pow_mul]
    have he := Nat.lt_div_mul_add (a:=Nat.log 2 N) (show 0<2400 by norm_num)
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by unfold cubeScale; linarith only [he]))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
