module

public import QuadCell

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open ArithmeticFunction

theorem quad_small_divisor {N h y d : ℕ} (hn : 0<N) (he : h*N < y)
    (hi : ∀ p ∈ y.primeFactors,p ≤ N) (hk : y.primeFactorsList.length ≤ 3)
    (hd : 0<d) (hh : d ≤ h) (hv : d ∣ y) (ha : d ≠ 1) : d.Prime := by
  have hy := Nat.zero_lt_of_lt he
  have hc : d.primeFactorsList.length ≤ 1 := by
    by_contra hb
    obtain ⟨v,h⟩ := hv
    have hm : v ∣ y := by rw [h];exact dvd_mul_left _ _
    have ht := Nat.pos_of_dvd_of_pos hm hy
    have hl := (Nat.perm_primeFactorsList_mul hd.ne' ht.ne').length_eq
    rw [← h,List.length_append] at hl
    have hh' := matched_last hn hy hm (by linarith) hi
    exact (not_le.mpr he) (h.trans_le (Nat.mul_le_mul hh hh'))
  have hw := Nat.prod_primeFactorsList hd.ne'
  cases h : d.primeFactorsList with
  | nil => rw [h,List.prod_nil] at hw;exact (ha hw.symm).elim
  | cons p t =>
    have hp := ((Nat.mem_primeFactorsList hd.ne').mp (show p ∈ d.primeFactorsList by
      simp [h])).1
    rw [h,List.length_cons] at hc
    have ht : t=[] := List.eq_nil_of_length_eq_zero (by linarith)
    rw [h,ht,List.prod_singleton] at hw
    exact hw ▸ hp

theorem quad_four_gain {N h y : ℕ} (hn : 0<N) (hh : 0<h) (he : h*N < y)
    (hi : ∀ p ∈ y.primeFactors,p ≤ N) (hk : y.primeFactorsList.length ≤ 3) :
    slotG h 1 * shadowDivisorWeight y.primeFactors (slotG h) ≤ quadRead h y.primeFactors := by
  have hy := Nat.zero_lt_of_lt he
  rw [quadRead,quad_wave_read hy (slotG h) (fun _ hd => slotG_off hd),
    quad_wave_read hy _ (fun d hd => by rw [slotG_off hd];norm_num),Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  by_cases hv : d ∣ y
  · rw [ite_eq_left hv,ite_eq_left hv]
    by_cases ha : d=1
    · subst d;exact le_of_eq (by ring)
    obtain ⟨hp,ht⟩ := Finset.mem_Icc.mp hd
    have hu := quad_small_divisor hn he hi hk hp ht hv ha
    rw [moebius_apply_prime hu,Int.cast_neg,Int.cast_one]
    have hl := dual_bond_pos hh (show 0<d from hp) (show 0<1 by norm_num)
    rw [slotBond,mul_one] at hl
    linarith only [mul_nonneg hl (dual_G_pos (N:=h) (show 0<d from hp))]
  simp [hv]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
