module

public import QuadDual

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A single selected prime already pays the entire low-rank row. -/
theorem quad_relay_complete {N Q x p : ℕ} (hn : 0<N) (hl : N*N<x)
    (hk : x.primeFactorsList.length ≤ 3) (he : Q ≤ quadCover N)
    (hp : p ∈ x.primeFactors) (hb : 64*p ≤ N) :
    max 0 (shadowDivisorWeight x.primeFactors (slotG N)) ≤ quadRelayCell N Q p x := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hx := Nat.zero_lt_of_lt hl
  have ht := max_le (dual_bond_pos hn hp'.pos (by norm_num : 0<1)) (quad_primary_max hn hk hp)
  rcases le_or_gt p Q with ha|ha
  · have hu := quad_early_hit hn hl hk hp' he ha
    rcases (quad_visible_unique hl hk hp' hd).eq_or_lt with hc|hc
    · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
      by_cases hv : r=p
      · subst r
        exact ht.trans_eq (quad_paid_twice hn hl hk hp' hd he ha hr).symm
      have hw := quad_one_visible hx hp' (ha.trans he) hd hr
      refine le_trans (max_le hw.1 ?_) hu
      exact (quad_visible_max hn hx hk hp (by rw [hr];simp) hv).trans hw.2
    have hr := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc))
    rw [quad_zero_label hp'.pos hx (ha.trans he) hd hr] at hu
    exact ht.trans hu
  exact ht.trans_eq (quad_late_hit hn hl hk hp' hd hb ha).symm

theorem quad_low_payment {N Q A x p : ℕ} (hn : 0<N) (hl : N*N<x)
    (hu : x<(N+1)*(N+1)) (hk : x.primeFactorsList.length ≤ 3)
    (he : Q ≤ quadCover N) (hb : 64*A ≤ N) (hp : p ∈ x.primeFactors) (ha : p ≤ A) :
    quadRelayRest N Q A x ≤ 0 := by
  have hx := Nat.zero_lt_of_lt hl
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  have h0 : ¬ x.Prime := by
    intro ht
    have h1 : p = x := (Nat.prime_dvd_prime_iff_eq hp' ht).mp hd
    have h2 := Nat.le_mul_of_pos_right N hn
    linarith only [hl,h1,h2,ha,hb]
  have hm : shadowDivisorWeight x.primeFactors (slotG N) ≤ quadRelayBank N Q A x := by
    have hv := quad_relay_complete hn hl hk he hp ((Nat.mul_le_mul_left 64 ha).trans hb)
    have hw : p ∈ rungPrimes A :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos,ha⟩,hp'⟩
    refine ((le_max_right _ _).trans hv).trans (Finset.single_le_sum (f:=fun p => quadRelayCell N Q p x) ?_ hw)
    intro r hr
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
    by_cases h3 : r ∣ x
    · have hs := Nat.mem_primeFactors.mpr ⟨h2,h3,hx.ne'⟩
      exact (le_max_left _ _).trans (quad_relay_complete hn hl hk he hs
        ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp h1).2).trans hb))
    exact le_of_eq (quad_relay_off Q he h2 hx h3).symm
  have hv := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right h0,mul_zero,add_zero,slot_full_physical hn hx] at hv
  rw [quadRelayRest,← hv]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hm (by positivity))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
