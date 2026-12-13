module

public import PivotPrefixReflection
public import ReciprocalFrontierCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def prefixOddSlot (N q m : ℕ) : ℕ :=
  let a := N*N/(q*m)
  a + 1 + a%2

theorem prefix_forced_slot {N q m b : ℕ} (hb : b ≤ N) (ho : b%2 = 1)
    (hl : N*N < q*m*b) (hu : q*m*b < (N+1)*(N+1)) :
    b = prefixOddSlot N q m := by
  have h := (prefix_clip_iff hl hu).mp hb
  have hp : 0 < q*m := Nat.zero_lt_of_lt h
  let a := N*N/(q*m)
  have ha : a < b := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm b (q*m)]; exact hl)
  have ha' : N*N < q*m*(a+1) := by
    rw [mul_comm (q*m) (a+1), ← Nat.div_lt_iff_lt_mul hp]
    exact Nat.lt_succ_self _
  have le : a+1+a%2 ≤ b := by
    rcases Nat.mod_two_eq_zero_or_one a with h0|h1
    · rw [h0,add_zero]
      exact ha
    · rw [h1]
      apply Nat.succ_le_of_lt
      refine lt_of_le_of_ne ha ?_
      intro he
      rw [← he,Nat.add_mod,h1] at ho
      norm_num at ho
  have hz : (a+1+a%2)%2 = 1 := by
    rw [Nat.add_mod,Nat.add_mod a 1]
    rcases Nat.mod_two_eq_zero_or_one a with h0|h1
    · norm_num [h0]
    · norm_num [h1]
  have hz' := ha'.trans_le (Nat.mul_le_mul_left (q*m) (Nat.le_add_right (a+1) (a%2)))
  have hh : q*m*b ≤ N*N+2*N := by nlinarith
  exact (sharp_triprime_pair_odd_quotient_unique hb hl ho hz hh hl
    ((Nat.mul_le_mul_left (q*m) le).trans hh) hz').2

/-- Only prime labels strictly after q enter the other side. -/
theorem prefix_label_slot {N q m : ℕ} {v : Finset ℕ}
    (hq : 2 ≤ q) (hv : ∀ p ∈ v, p.Prime ∧ q < p)
    (hb : (∏ p ∈ v,p) ≤ N)
    (hl : N*N < q*m*(∏ p ∈ v,p)) (hu : q*m*(∏ p ∈ v,p) < (N+1)*(N+1)) :
    (∏ p ∈ v,p) = prefixOddSlot N q m := by
  apply prefix_forced_slot hb _ hl hu
  rcases Nat.mod_two_eq_zero_or_one (∏ p ∈ v,p) with h|h
  · have hh := (port_dvd_labels Nat.prime_two (fun p hp => (hv p hp).1)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    exact ((hv 2 hh).2.not_ge hq).elim
  · exact h

private theorem prefix_debit_axis {N q : ℕ} {t : Finset ℕ}
    (hN : q ≤ N) (ht : ∀ p ∈ t, q < p)
    (he : Even t.card) (h : N < q*(∏ p ∈ t,p)) :
    q^2 < (∏ p ∈ t,p) ∧ N^2 < (∏ p ∈ t,p)^3 := by
  have hpos : 0 < t.card := by
    by_contra! h0
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Finset.prod_empty,mul_one] at h
    exact h.not_ge hN
  obtain ⟨j,hj⟩ := he
  have hj' : 1 ≤ j := by linarith
  have he' : 2 ≤ t.card := by linarith
  have hbig : q^2 < ∏ p ∈ t,p := by
    calc
      _ < (q+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self q) (by norm_num)
      _ ≤ (q+1)^t.card := Nat.pow_le_pow_right (Nat.succ_pos q) he'
      _ ≤ _ := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod ht
  refine ⟨hbig,?_⟩
  have h0 := Nat.zero_lt_of_lt hbig
  have h1 := Nat.pow_lt_pow_left h (by norm_num : 2 ≠ (0:ℕ))
  rw [mul_pow] at h1
  exact h1.trans ((Nat.mul_lt_mul_of_pos_right hbig (pow_pos h0 2)).trans_eq
    (pow_succ' (∏ p ∈ t,p) 2).symm)

/-- Every loss needs two long composite prefix products, at any retained rank. -/
theorem prefix_loss_support {N q : ℕ} {t v : Finset ℕ}
    (hp : 0 < q) (hN : q ≤ N)
    (ht : ∀ p ∈ t, q < p) (hv : ∀ p ∈ v, q < p)
    (hl : N*N < q*(∏ p ∈ t,p)*(∏ p ∈ v,p))
    (hn : prefixJoint N t v < 0) :
    let m := ∏ p ∈ t,p
    let b := ∏ p ∈ v,p
    N^2 < m^3 ∧ N^2 < b^3 ∧ q^2 < m ∧ q^2 < b ∧ q^5 < q*m*b := by
  intro m b
  have hh : m ≤ N ∧ b ≤ N := by
    by_contra h
    have hr : ¬ (b ≤ N ∧ m ≤ N) := mt And.symm h
    unfold m b at h hr
    simp [prefixJoint,prefixSide,h,hr] at hn
  rw [prefix_two_signs N t v hh.1 hh.2] at hn
  have he : Even t.card ∧ Even v.card := by
    by_contra hn'
    rw [ite_eq_right hn'] at hn
    split at hn <;> norm_num at hn
  have ht' : N < q*m := lt_of_not_ge fun h => hl.not_ge (Nat.mul_le_mul h hh.2)
  have hv' : N < q*b := lt_of_not_ge fun h => hl.not_ge (by
    rw [mul_right_comm]; exact Nat.mul_le_mul h hh.1)
  obtain ⟨hm1,hm2⟩ := prefix_debit_axis hN ht he.1 ht'
  obtain ⟨hb1,hb2⟩ := prefix_debit_axis hN hv he.2 hv'
  refine ⟨hm2,hb2,hm1,hb1,?_⟩
  calc
    q^5 = q*q^2*q^2 := by ring
    _ < q*m*q^2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hm1 hp)
      (pow_pos hp 2)
    _ < q*m*b := Nat.mul_lt_mul_of_pos_left hb1 (Nat.mul_pos hp (Nat.zero_lt_of_lt hm1))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
