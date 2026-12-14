module

public import QuadComplete

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_relay_floor {N Q A : ℕ} (hn : 4000 ≤ N)
    (he : Q ≤ quadCover N) (ht : 64*A ≤ N) :
    966/1000 * (N.factorial:ℚ)*(N:ℚ)^3 - phaseTriangle (N*N) N (quadRelayRest N Q A) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have hx : phaseTriangle (N*N) N (quadRelayBank N Q A) =
      ∑ p ∈ rungPrimes A,phaseTriangle (N*N) N (quadRelayCell N Q p) := by
    unfold quadRelayBank
    simpa only [one_mul] using
      (triangle_exchange (N*N) N (rungPrimes A) (fun _ => 1) (quadRelayCell N Q))
  have hu : phaseTriangle (N*N) N (quadRelayBank N Q A) ≤ 0 := by
    rw [hx]
    refine Finset.sum_nonpos fun p hp => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    exact quad_relay_cost (by linarith) hb he
      ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp ha).2).trans ht) _
  have hw : phaseTriangle (N*N) N (quadRelayRest N Q A) =
      phaseTriangle (N*N) N (taperedDebit N N.factorial) -
        (N.factorial:ℚ)*N*phaseTriangle (N*N) N (quadRelayBank N Q A) := by
    simp only [phaseTriangle,quadRelayRest,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hw]
  have hp := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ)≤ (N.factorial:ℚ)*N by positivity) hu
  linarith only [hp,conductor_shell_floor hn (Nat.factorial_pos N)]

theorem quad_late_terminal {N x : ℕ} (hn : 64^3 ≤ N) (hl : N*N < x)
    (hu : x<(N+1)*(N+1)) (hc : ¬x.Prime) (ha : N/64 < x.minFac) :
    slotTerminal N N x := by
  have hn' : 0<N := by linarith
  obtain ⟨h1,hp,_⟩ := Finset.mem_filter.mp (port_composite_source hn' hl hu hc)
  let p := x.minFac
  let y := x/p
  have hb : p ≤ N := (Finset.mem_Icc.mp h1).2
  have hd : p*y = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hy : N < y := lt_of_not_ge fun hv => hl.not_ge (hd.symm.trans_le (Nat.mul_le_mul hb hv))
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hb⟩,hp⟩,hy,?_⟩
  change y.Prime
  by_contra h
  have hv := Nat.minFac_prime (show y ≠ 1 by linarith)
  have hw : y ∣ x := ⟨p,hd.symm.trans (mul_comm _ _)⟩
  have hs : p ≤ y.minFac := Nat.minFac_le_of_dvd hv.two_le ((Nat.minFac_dvd y).trans hw)
  have ht := (Nat.pow_le_pow_left hs 2).trans (Nat.minFac_sq_le_self (hn'.trans hy) h)
  have hm : N+1 ≤ 64*p := by
    have hlt := (Nat.div_lt_iff_lt_mul (show 0<64 by norm_num)).mp ha
    rwa [mul_comm 64]
  apply hu.not_ge
  apply le_of_mul_le_mul_left _ (show 0 < (64:ℕ)^3 by norm_num)
  calc
    _ ≤ (N+1)^3 := (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _))).trans_eq (by rw [Nat.succ_eq_add_one];ring)
    _ ≤ (64*p)^3 := Nat.pow_le_pow_left hm 3
    _ = 64^3*(p*p^2) := by ring
    _ ≤ 64^3*(p*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    _ = _ := by rw [hd]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
