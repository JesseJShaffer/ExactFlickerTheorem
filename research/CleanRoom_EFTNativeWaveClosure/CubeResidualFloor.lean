module

public import CubeBandTotal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem cube_combined_bound {N J t : ℕ} (ht : 2400 ≤ t) (ho : 2^(2399*t) ≤ N)
    (hs : 2^(5*slotOctave J 100) ≤ N) :
    phaseTriangle (N*N) N (taperedDebit N N.factorial) ≤
      phaseTriangle (N*N) N (slotResidual N J (800*t)) + (874:ℚ)/1000 * N.factorial * (N:ℚ)^3 := by
  have hn := lt_of_lt_of_le (by positivity) ho
  have hz : 2^(800*t) ≤ N :=
    (Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : 800*t ≤ 2399*t)).trans ho
  have hc : phaseTriangle (N*N) N (taperedDebit N N.factorial) ≤
      phaseTriangle (N*N) N (slotResidual N J (800*t)) + phaseTriangle (N*N) N (slotLowCharge N J) +
      (↑N.factorial:ℚ)*N*phaseTriangle (N*N) N (terminalPrice N (2^(800*t))) := by
    unfold phaseTriangle
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h1,h2⟩ := tapered_frame_address hi hj
    exact slot_residual_address hn hz h1 h2
  have hc1 : phaseTriangle (N*N) N (slotLowCharge N J) ≤ (↑N.factorial:ℚ)*(N:ℚ)^3/100 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<(↑(100:ℕ):ℚ))).mpr
    rw [mul_comm]
    exact slot_low_positive_cap hs
  have hc2 := mul_le_mul_of_nonneg_left (cube_triangle_cost ht ho)
    (by positivity : (0:ℚ) ≤ (↑N.factorial:ℚ)*N)
  linarith only [hc,hc1,hc2]

/-- The calibrated supply has more than four hundredths left after
the low odd ranks, quartets and the full cube-root terminal range. -/
theorem cube_residual_prime_floor {N J : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hs : 2^(5*slotOctave J 100) ≤ N) :
    (↑N.factorial:ℚ)*(N:ℚ)^3/25 -
      phaseTriangle (N*N) N (slotResidual N J (800*cubeScale N)) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have hn' : 1000 ≤ N :=
    (show 1000 ≤ (2:ℕ)^10 by norm_num).trans
      ((Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : 10 ≤ 2399*cubeScale N)).trans ho)
  have hm : 1000 ≤ (N:ℚ) := by exact_mod_cast hn'
  have hpos := Nat.factorial_pos N
  have hl : (1:ℚ)/25*N^2+874/1000*N^2 < ((N:ℚ)-1)*(11*N-1)/12 := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N (α:=ℚ))]
  have hb := mul_lt_mul_of_pos_left hl (show (0:ℚ)<(↑N.factorial:ℚ)*N by positivity)
  have h := tapered_shell_floor (show 1 ≤ N by linarith) N.factorial
  unfold taperedFloor at h
  linarith only [h,hb,cube_combined_bound ht ho hs]

theorem cube_terminal_covered {N x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hp : x.minFac.Prime) (hx : x.minFac^3 ≤ N)
    (hl : N < x/x.minFac) (hu : (x/x.minFac).Prime) :
    slotTerminal N (2^(800*cubeScale N)) x := by
  have ht := (cube_scale_range hn).2.2
  have h : x.minFac ≤ 2^(800*cubeScale N) :=
    le_of_not_gt fun hbad => (hx.trans_lt ht).not_ge (Nat.pow_le_pow_left hbad.le 3)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,h⟩,hp⟩,hl,hu⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
