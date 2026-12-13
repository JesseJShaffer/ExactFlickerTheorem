module

public import LiftedBand

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_cube_price {N t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N) (L : ℕ) :
    1000*phaseTriangle L N (liftedBank N (2^(800*t))) ≤ 445*(N:ℚ)^2 := by
  have h1 := lifted_step_price (a:=0) (b:=200*t) (d:=2198)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h2 := lifted_step_price (a:=200*t) (b:=400*t) (d:=1998)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h3 := lifted_step_price (a:=400*t) (b:=600*t) (d:=1798)
    ht hn (by ring) (by linarith) (by norm_num) (by ring) L
  have h4 := lifted_step_price (a:=600*t) (b:=800*t) (d:=1598)
    ht hn (by ring) le_rfl (by norm_num) (by ring) L
  rw [lifted_empty] at h1
  linarith only [h1,h2,h3,h4,sq_nonneg (N:ℚ)]

theorem lifted_price_floor {N Q : ℕ} (hn : 4000 ≤ N) {a : ℚ}
    (h : 1000*phaseTriangle (N*N) N (liftedBank N Q) ≤ a*(N:ℚ)^2) :
    (966-a)/1000 * N.factorial*(N:ℚ)^3 - phaseTriangle (N*N) N (liftedRest N Q) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have he : phaseTriangle (N*N) N (liftedRest N Q) =
      phaseTriangle (N*N) N (taperedDebit N N.factorial) -
        (N.factorial:ℚ)*N*phaseTriangle (N*N) N (liftedBank N Q) := by
    simp only [phaseTriangle,liftedRest,Finset.sum_sub_distrib,Finset.mul_sum]
  have h1 := conductor_shell_floor hn (Nat.factorial_pos N)
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ (N.factorial:ℚ)*N by positivity)
  rw [he]
  linarith only [h1,h2]

theorem lifted_cube_floor {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    521/1000 * (N.factorial:ℚ)*(N:ℚ)^3 -
      phaseTriangle (N*N) N (liftedRest N (2^(800*cubeScale N))) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have hn' : 4000 ≤ N :=
    (show 4000 ≤ (2:ℕ)^12 by norm_num).trans
      ((Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : 12 ≤ 2399*cubeScale N)).trans ho)
  have h := lifted_price_floor hn' (lifted_cube_price ht ho (N*N))
  rw [show (966:ℚ)-445=521 by norm_num] at h
  exact h

theorem lifted_cube_terminal {N x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hp : x.minFac.Prime)
    (hx : x.minFac^3 ≤ N) (he : N < x/x.minFac) (hr : (x/x.minFac).Prime) :
    liftedRest N (2^(800*cubeScale N)) x = 0 := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have h : 2*2^(800*cubeScale N) ≤ N := by
    rw [mul_comm,← pow_succ]
    exact (Nat.pow_le_pow_right (by norm_num) (by linarith : 800*cubeScale N+1≤2399*cubeScale N)).trans ho
  exact lifted_terminal_zero (lt_of_lt_of_le (by positivity) ho) h hl hu
    (cube_terminal_covered hn hp hx he hr)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
