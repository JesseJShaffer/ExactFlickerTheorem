module

public import QuadHorizon

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_clear_zero {N Q A x : ℕ} (hn : 0<N) (hl : N*N<x)
    (hp : x.Prime) (he : Q ≤ quadCover N) (ha : A ≤ N) :
    quadRelayRest N Q A x = 0 := by
  have hu := (Nat.le_mul_of_pos_right _ hn).trans_lt hl
  have hz : sharpFrontierSources N x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hh
    obtain ⟨hi,hp',hd,_⟩ := Finset.mem_filter.mp hh
    exact ((Finset.mem_Icc.mp hi).2.trans_lt hu).ne
      ((hp.eq_one_or_self_of_dvd _ hd).resolve_left hp'.ne_one)
  have hr : quadRelayBank N Q A x = 0 := by
    refine Finset.sum_eq_zero fun p hh => ?_
    obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hh
    refine quad_relay_off Q he hp' hp.pos fun hd => ?_
    exact (((Finset.mem_Icc.mp hi).2.trans ha).trans_lt hu).ne
      ((hp.eq_one_or_self_of_dvd _ hd).resolve_left hp'.ne_one)
  rw [quadRelayRest,hr,taperedDebit,ite_eq_left hz,mul_zero,sub_zero]

theorem quad_positive_shape {N Q x : ℕ} (hn : 64^3 ≤ N)
    (he : Q ≤ quadCover N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hv : 0 < quadRelayRest N Q (N/64) x) :
    (slotTerminal N N x ∧ N/64 < x.minFac) ∨ 4 ≤ x.primeFactorsList.length := by
  have hn' : 0 < N := by linarith
  have hc : ¬ x.Prime := fun hp => hv.ne' (quad_clear_zero hn' hl hp he (Nat.div_le_self N 64))
  rcases lt_or_ge (N/64) x.minFac with ha|ha
  · exact Or.inl ⟨quad_late_terminal hn hl hu hc ha,ha⟩
  right
  by_contra! h
  have hp := (Finset.mem_filter.mp (port_composite_source hn' hl hu hc)).2.1
  have hm := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd x,(Nat.zero_lt_of_lt hl).ne'⟩
  exact hv.not_ge (quad_low_payment hn' hl hu (Nat.le_of_lt_succ h) he (Nat.mul_div_le N 64) hm ha)

theorem quad_low_signed {N Q x : ℕ} (hn : 64^3 ≤ N)
    (he : Q ≤ quadCover N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hk : x.primeFactorsList.length = 3) :
    quadRelayRest N Q (N/64) x ≤ 0 := by
  by_contra! hv
  obtain ⟨ht,_⟩ := (quad_positive_shape hn he hl hu hv).resolve_right (by linarith)
  have hp := (Finset.mem_filter.mp ht.1).2
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero ht.2.2.ne_zero).length_eq
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd x),List.length_append,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime ht.2.2] at h
  norm_num [hk] at h


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
