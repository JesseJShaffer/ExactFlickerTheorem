module

public import RotationCover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_partition {f g : ℕ → ℚ} {η : ℚ} {J : ℕ}
    (hη : 0 ≤ η) (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, |f i| ≤ 1)
    (k n : ℕ)
    (hc : ∀ v, k ≤ v → ∃ t : ℕ, 0 < t ∧ t ≤ J ∧
      |∑ i ∈ Finset.range t, f (v+i)| ≤ t*η + ∑ i ∈ Finset.range t, g (v+i)) :
    |∑ i ∈ Finset.range n, f (k+i)| ≤ (J:ℚ)+n*η + ∑ i ∈ Finset.range n,g (k+i) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n ≤ J
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity))
        (Finset.sum_nonneg fun _ _ => hg _)
      simpa using (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hf (k+i))).trans
        (show (∑ _i ∈ Finset.range n,(1:ℚ)) ≤ J by simpa using hn)
    obtain ⟨t,ht,hj,hblock⟩ := hc k le_rfl
    have hl := hj.trans (le_of_not_ge hn)
    have hn' := lt_of_not_ge hn
    have hi := ih (n-t) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hn') ht)
      (k+t) (fun v hv => hc v (le_trans (Nat.le_add_right k t) hv))
    have hsplit (u : ℕ → ℚ) : (∑ i ∈ Finset.range n,u (k+i)) =
        (∑ i ∈ Finset.range t,u (k+i)) + ∑ i ∈ Finset.range (n-t),u (k+t+i) := by
      have hh := Finset.sum_range_add (fun i => u (k+i)) t (n-t)
      rw [Nat.add_sub_of_le hl] at hh
      simpa only [add_assoc] using hh
    rw [hsplit f,hsplit g]
    refine (abs_add_le _ _).trans ((add_le_add hblock hi).trans_eq ?_)
    rw [Nat.cast_sub hl]
    ring

theorem turn_tag_count {z σ : ℚ} {k n J : ℕ} (_hj : 0 < J) (hs : 0 < σ)
    (hgap : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≤ j →
      (j-i:ℚ)*σ ≤ turnSlope z (k+j) - turnSlope z (k+i))
    (c : ℕ × ℤ) (ht : 1 ≤ c.1) :
    (∑ i ∈ Finset.range n, if turnClose z J (k+i) c then (1:ℚ) else 0) ≤
      1 + 2/J/σ := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  let S := (Finset.range n).filter fun i => turnClose z J (k+i) c
  change (S.card : ℚ) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := S.min'_mem h
  have hb : b ∈ S := S.max'_mem h
  have hab := S.min'_le b hb
  have hc : S.card ≤ b+1-a := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card (fun i hi => Finset.mem_Icc.mpr ⟨S.min'_le i hi,S.le_max' i hi⟩)
  have hc' : (S.card:ℚ) ≤ b+1-(a:ℚ) := by
    rw [← Nat.cast_one (R:=ℚ),← Nat.cast_add,← Nat.cast_sub (Nat.le_succ_of_le hab)]
    exact_mod_cast hc
  obtain ⟨hia,hta⟩ := Finset.mem_filter.mp ha
  obtain ⟨hib,htb⟩ := Finset.mem_filter.mp hb
  have hd := hgap a hia b hib hab
  have h0 := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab : (a:ℚ) ≤ b)) hs.le
  have hu := le_mul_of_one_le_left (h0.trans hd) (by exact_mod_cast ht : (1:ℚ) ≤ c.1)
  have hspan : (b:ℚ)-a ≤ 2/J/σ := by
    rw [le_div_iff₀ hs]
    unfold turnClose at hta htb
    rw [show (2:ℚ)/J=1/J+1/J by ring]
    linarith only [hd,hu,(abs_le.mp hta).1,(abs_le.mp htb).2]
  linarith only [hc',hspan]

theorem turn_total_crowd {z σ : ℚ} {k n J : ℕ} (_hj : 0 < J) (hs : 0 < σ)
    (hgap : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≤ j →
      (j-i:ℚ)*σ ≤ turnSlope z (k+j) - turnSlope z (k+i)) (T A : ℕ) :
    (∑ i ∈ Finset.range n, turnCrowd z J T A (k+i)) ≤
      T*(2*(A:ℚ)+1)*(1+2/J/σ) := by
  unfold turnCrowd
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s:=turnTags T A) (fun c hc =>
    turn_tag_count _hj hs hgap c (Finset.mem_Icc.mp (Finset.mem_product.mp hc).1).1)).trans_eq ?_
  have hn : (Finset.Icc (-(A:ℤ)) A).card = 2*A+1 := by
    rw [Int.card_Icc,show (A:ℤ)+1-(-A)=↑(2*A+1:ℕ) by push_cast; ring,Int.toNat_natCast]
  simp only [Finset.sum_const,nsmul_eq_mul,turnTags,Finset.card_product,Nat.card_Icc,
    Nat.add_sub_cancel,hn]
  push_cast
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
