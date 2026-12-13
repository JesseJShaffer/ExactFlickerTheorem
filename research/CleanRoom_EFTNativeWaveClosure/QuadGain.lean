module

public import QuadFaceGain

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_cell_gain {N q x : ℕ} (hl : N*N < x)
    (hi : ∀ p ∈ x.primeFactors,p ≤ N) (hq : q.Prime) (hn : 2*q ≤ N)
    (hk : x.primeFactorsList.length ≤ 4) :
    liftedCell N q x ≤ quadCell N q x := by
  by_cases hd : q ∣ x
  · let h := N/q
    have hh : 2 ≤ h := (Nat.le_div_iff_mul_le hq.pos).mpr hn
    have hh' : 0 < h := by linarith
    have hn' := (Nat.mul_pos (show 0 < 2 by norm_num) hq.pos).trans_le hn
    have hx := Nat.zero_lt_of_lt hl
    have hy := Nat.div_pos (Nat.le_of_dvd hx hd) hq.pos
    have hy' := Nat.mul_div_cancel' hd
    have ha := (Nat.perm_primeFactorsList_mul hq.ne_zero hy.ne').length_eq
    rw [hy',List.length_append,Nat.primeFactorsList_prime hq,List.length_singleton] at ha
    have he : h*N < x/q := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
      rw [hy',← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_div_le N q)).trans_lt hl
    have hv := quad_four_gain hn' hh' he
      (fun p hp => hi p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hx.ne' hp))
      (by linarith)
    rw [lifted_slot_one hh'] at hv
    have h1 := lifted_height hh
    have h2 : 0 < (h.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos h
    have h3 := hq.pos
    have h4 := dual_bond_pos hn' h3 (show 0<1 by norm_num)
    rw [liftedCell,lifted_row,ite_eq_left hd,slot_full_physical hh' hy,quadCell,quadRay,
      ite_eq_left hd,liftedFactor,liftedValue]
    change slotBond N q 1 / ((q:ℚ)*((h.factorial:ℚ)*h*(slotH h-1))) *
      (↑q*((h.factorial:ℚ)*h*shadowDivisorWeight (x/q).primeFactors (slotG h))) ≤
      slotBond N q 1 / ((q:ℚ)*(slotH h-1)^2)*((q:ℚ)*quadRead h (x/q).primeFactors)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv h4]
  rw [lifted_cell_clear N hd,quadCell,quadRay,ite_eq_right hd,mul_zero]

theorem quad_bank_gain {N Q x : ℕ} (hl : N*N < x)
    (hi : ∀ p ∈ x.primeFactors,p ≤ N) (hn : 2*Q ≤ N)
    (hk : x.primeFactorsList.length ≤ 4) :
    quadRest N Q x ≤ liftedRest N Q x := by
  have hv : liftedBank N Q x ≤ quadBank N Q x :=
    Finset.sum_le_sum fun _ hp => quad_cell_gain hl hi (Finset.mem_filter.mp hp).2
      ((Nat.mul_le_mul_left _ (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans hn) hk
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hv (by positivity)) _


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
