module

public import QuadFour

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_short {h : ℕ} (hh : 0 < h) {S : Finset ℕ} (hp : ∀ p ∈ S, 0 < p)
    (hs : S.card ≤ 2) : 0 ≤ quadRead h S := by
  rcases hs.eq_or_lt with he|he
  · obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp he
    have ha := hp p (by simp)
    have hb := hp q (by simp)
    have hv := dual_bond_pos hh ha (show 0<1 by norm_num)
    have hw := dual_bond_pos hh hb (show 0<1 by norm_num)
    simp only [slotBond,mul_one] at hv hw
    have hu := quad_pair hh ha hb
    have ht := mul_nonneg hv hw
    rw [quadRead,shadow_divisor_weight_double_hit hpq.symm]
    rcases le_total (slotG h 1) (slotG h p+slotG h q) with hd|hd
    · linarith only [ht,quad_edge hd hu]
    linarith only [sq_nonneg (slotG h (p*q)),
      mul_nonneg (dual_G_pos (N:=h) ha) (dual_G_pos (N:=h) hb),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ slotG h 1+(slotG h p+slotG h q) by
        linarith only [dual_G_pos (N:=h) (show 0<1 by norm_num),dual_G_pos (N:=h) ha,
          dual_G_pos (N:=h) hb])]
  rcases (show S.card ≤ 1 from Nat.le_of_lt_succ he).eq_or_lt with hk|hk
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hk
    rw [quadRead,shadow_divisor_weight_single_hit]
    have hx := hp p (by simp)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (dual_G_pos hx)
      (matched_drop hh (show 0<1 by norm_num) hx hx) 2)
  rw [Finset.card_eq_zero.mp (show S.card=0 by linarith)]
  simp [quadRead,shadowDivisorWeight,sq_nonneg]

theorem quad_three_fit {h N y a b c : ℕ} (hn : 0 < N) (hy : 0 < y)
    (he : h*N ≤ y) (hi : ∀ p ∈ y.primeFactors,p ≤ N)
    (hk : y.primeFactorsList.length ≤ 4)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : a*b*c ∣ y) :
    h ≤ a*b*c := by
  obtain ⟨v,hv⟩ := hd
  have hm : v ∣ y := by rw [hv]; exact dvd_mul_left _ _
  have hv' := Nat.pos_of_dvd_of_pos hm hy
  have hab := Nat.mul_pos ha.pos hb.pos
  rw [hv,(Nat.perm_primeFactorsList_mul (Nat.mul_pos hab hc.pos).ne' hv'.ne').length_eq,
    List.length_append,(Nat.perm_primeFactorsList_mul hab.ne' hc.ne_zero).length_eq,
    List.length_append,(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
    List.length_append,Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb,
    Nat.primeFactorsList_prime hc] at hk
  simp only [List.length_singleton] at hk
  have h := matched_last hn hy hm (by linarith only [hk]) hi
  exact le_of_mul_le_mul_right ((he.trans_eq hv).trans (Nat.mul_le_mul_left _ h)) hn


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
