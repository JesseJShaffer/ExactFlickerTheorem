module

public import LiftedSigns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_three_steps {u h : ℕ} (hh : 2 ≤ h) (hu : 2*h*h ≤ u)
    (hk : u.primeFactorsList.length ≤ 3) :
    0 ≤ taperedShadow h h.factorial u := by
  have hh' : 0 < h := by linarith
  have hu' : 0 < u := (by positivity : 0 < 2*h*h).trans_le hu
  rw [slot_full_physical (by linarith) hu']
  apply mul_nonneg (by positivity)
  have hp (p : ℕ) (he : p ∈ u.primeFactors) : 0 < p := (Nat.prime_of_mem_primeFactors he).pos
  have he := List.toFinset_card_le u.primeFactorsList
  rw [Nat.toFinset_factors] at he
  rcases (he.trans hk).eq_or_lt with h|h
  · have hd : u.primeFactorsList.dedup.length = u.primeFactorsList.length := by
      rw [← List.card_toFinset,Nat.toFinset_factors]
      linarith
    have hf := (Nat.squarefree_iff_nodup_primeFactorsList hu'.ne').mpr
      (List.dedup_eq_self.mp (u.primeFactorsList.dedup_sublist.eq_of_length hd))
    exact lifted_support_sign (by linarith) hp h (by rw [Nat.prod_primeFactors_of_squarefree hf]; exact hu)
  exact lifted_short_sign (by linarith) _ hp (Nat.le_of_lt_succ h)

theorem lifted_cell_sign {x N q : ℕ} (hl : N*N < x) (hq : q.Prime) (hQ : 2*q ≤ N)
    (hk : x.primeFactorsList.length ≤ 4) :
    0 ≤ liftedCell N q x := by
  by_cases h : q ∣ x
  · have hh := (Nat.le_div_iff_mul_le hq.pos).mpr hQ
    have hn := (Nat.mul_pos (show 0 < 2 by norm_num) hq.pos).trans_le hQ
    have hu : 0 < x/q := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hl) h) hq.pos
    have hd : q*(x/q) = x := Nat.mul_div_cancel' h
    have hk' : (x/q).primeFactorsList.length ≤ 3 := by
      have he := (Nat.perm_primeFactorsList_mul hq.ne_zero hu.ne').length_eq
      rw [hd,List.length_append,Nat.primeFactorsList_prime hq,List.length_singleton] at he
      linarith
    have hsq : 2*(N/q)*(N/q) ≤ x/q := by
      apply (Nat.le_div_iff_mul_le hq.pos).mpr
      have hm := Nat.mul_le_mul (Nat.mul_div_le N q) (Nat.mul_div_le N q)
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq.two_le))).trans ?_
      rw [show q*(N/q)*(N/q)*q = q*(N/q)*(q*(N/q)) by ac_rfl]
      exact hm.trans hl.le
    have hv := lifted_value_pos hh
    rw [liftedCell,lifted_row,ite_eq_left h]
    exact mul_nonneg (div_nonneg (dual_bond_pos hn hq.pos (by norm_num)) (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) (lifted_three_steps hh hsq hk'))
  rw [lifted_cell_clear N h]

theorem lifted_depth_four {N Q x : ℕ} (hQ : 2*Q ≤ N) (hl : N*N < x)
    (hk : x.primeFactorsList.length ≤ 4) :
    liftedRest N Q x ≤ taperedDebit N N.factorial x := by
  have hv : 0 ≤ liftedBank N Q x := by
    exact Finset.sum_nonneg fun _ hp => lifted_cell_sign hl (Finset.mem_filter.mp hp).2
      ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans hQ) hk
  exact sub_le_self _ (by positivity)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
