module

public import LiftedProduct

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_short_sign {h : ℕ} (hh : 0 < h) (T : Finset ℕ)
    (hp : ∀ p ∈ T,0 < p) (hk : T.card ≤ 2) :
    0 ≤ shadowDivisorWeight T (slotG h) := by
  rcases hk.eq_or_lt with he|he
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp he
    have hv := (dual_bond_sides hh (hp a (by simp)) (hp b (by simp)) (show 0<1 by norm_num)).1
    rw [shadow_divisor_weight_double_hit hab.symm]
    simp only [dualBond,slotBond,mul_one] at hv
    linarith only [hv]
  rcases (show T.card ≤ 1 from Nat.le_of_lt_succ he).eq_or_lt with he'|he'
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp he'
    rw [shadow_divisor_weight_single_hit]
    simpa only [slotBond,mul_one] using dual_bond_pos hh (hp a (by simp)) (show 0 < 1 by norm_num)
  rw [Finset.card_eq_zero.mp (show T.card = 0 by linarith)]
  simpa [shadowDivisorWeight] using (dual_G_pos (N:=h) (show 0<1 by norm_num))

theorem lifted_drop_off {h : ℕ} (hh : 0 < h) {T : Finset ℕ}
    (hp : ∀ p ∈ T,0 < p) (hk : T.card ≤ 3) {q : ℕ} (hq : q ∈ T) (ho : h < q) :
    0 ≤ shadowDivisorWeight T (slotG h) := by
  have hn : (T.erase q).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hq]
    exact Nat.sub_le_iff_le_add.mpr hk
  rw [shadow_divisor_weight_pivot hq]
  apply le_of_le_of_eq (lifted_short_sign hh _ (fun p h => hp p (Finset.mem_of_mem_erase h)) hn)
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd : 0 < ∏ p ∈ t,p := Finset.prod_pos fun p h =>
    hp p (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht h))
  simp only [slotG_off (ho.trans_le (Nat.le_mul_of_pos_right _ hd)),sub_zero]

theorem lifted_support_sign {h : ℕ} (hh : 0 < h) {T : Finset ℕ}
    (hp : ∀ p ∈ T,0 < p) (hk : T.card = 3) (hm : 2*h*h ≤ ∏ p ∈ T,p) :
    0 ≤ shadowDivisorWeight T (slotG h) := by
  by_cases he : ∀ p ∈ T, p ≤ h
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hk
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hc := hp c (by simp)
    have han : a ∉ ({b,c}:Finset ℕ) := by simp [hab,hac]
    simp only [Finset.prod_insert han,Finset.prod_insert (show b ∉ ({c}:Finset ℕ) by simpa using hbc),
      Finset.prod_singleton,← mul_assoc] at hm
    have hv := lifted_triple ha hb hc (he a (by simp)) (he b (by simp)) (he c (by simp)) hm
    have hu : h < a*(b*c) := by rw [← mul_assoc]; nlinarith
    rw [shadow_divisor_weight_pivot (Finset.mem_insert_self a {b,c}),Finset.erase_insert han,
      shadow_divisor_weight_double_hit hbc.symm]
    simp only [mul_one,slotG_off hu]
    linarith only [hv,dual_G_pos (N:=h) (Nat.mul_pos ha hb),
      dual_G_pos (N:=h) (Nat.mul_pos ha hc),dual_G_pos (N:=h) (Nat.mul_pos hb hc)]
  push Not at he
  obtain ⟨q,hq,ho⟩ := he
  exact lifted_drop_off hh hp hk.le hq ho


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
