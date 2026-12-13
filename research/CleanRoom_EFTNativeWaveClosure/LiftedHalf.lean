module

public import LiftedWide

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem lifted_half_price {N t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N) (L : ℕ) :
    1000*phaseTriangle L N (liftedBank N (2^(1200*t))) ≤ 768*(N:ℚ)^2 := by
  have h1 := lifted_step_price (a:=0) (b:=200*t) (d:=2198)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h2 := lifted_step_price (a:=200*t) (b:=400*t) (d:=1998)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h3 := lifted_step_price (a:=400*t) (b:=600*t) (d:=1798)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h4 := lifted_step_price (a:=600*t) (b:=800*t) (d:=1598)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h5 := lifted_wide_step (a:=800*t) (b:=1000*t) (d:=1398)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h6 := lifted_wide_step (a:=1000*t) (b:=1200*t) (d:=1198)
    ht hn (by ring) le_rfl (by norm_num) (by ring) L
  rw [lifted_empty] at h1
  linarith only [h1,h2,h3,h4,h5,h6,sq_nonneg (N:ℚ)]

theorem lifted_half_floor {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    198/1000 * (N.factorial:ℚ)*(N:ℚ)^3 -
      phaseTriangle (N*N) N (liftedRest N (2^(1200*cubeScale N))) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have hn' : 4000 ≤ N :=
    (show 4000 ≤ (2:ℕ)^12 by norm_num).trans
      ((Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : 12 ≤ 2399*cubeScale N)).trans ho)
  have h := lifted_price_floor hn' (lifted_half_price ht ho (N*N))
  rw [show (966:ℚ)-768=198 by norm_num] at h
  exact h


def liftedCut (N : ℕ) := (2:ℕ)^(1200*cubeScale N)

theorem lifted_cut_range {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    2*liftedCut N ≤ N ∧ N < liftedCut N * liftedCut N := by
  obtain ⟨ht,ho,hp⟩ := cube_scale_range hn
  unfold liftedCut
  rw [mul_comm 2,← pow_succ,← pow_add]
  rw [← pow_mul] at hp
  refine ⟨(Nat.pow_le_pow_right (by norm_num)
    (show 1200*cubeScale N+1≤2399*cubeScale N by linarith)).trans ho,?_⟩
  rwa [show 1200*cubeScale N+1200*cubeScale N=800*cubeScale N*3 by ring]

theorem lifted_half_terminal {N x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hp : x.minFac.Prime)
    (hx : x.minFac*x.minFac ≤ N) (he : N < x/x.minFac) (hr : (x/x.minFac).Prime) :
    liftedRest N (liftedCut N) x = 0 := by
  obtain ⟨ha,hb⟩ := lifted_cut_range hn
  have hle : x.minFac ≤ liftedCut N :=
    le_of_not_gt fun h => (hx.trans_lt hb).not_ge (Nat.mul_le_mul h.le h.le)
  exact lifted_terminal_zero ((Nat.mul_pos hp.pos hp.pos).trans_le hx) ha hl hu
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hle⟩,hp⟩,he,hr⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
