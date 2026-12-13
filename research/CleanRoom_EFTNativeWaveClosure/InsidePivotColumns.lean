module

public import InsideColumnFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem inside_leave_one {S : Finset ℕ} {N J p : ℕ}
    (hp : p ∈ S) (hpos : ∀ v ∈ S, 0 < v)
    (ho : Odd S.card) (h1 : 1 < S.card) (h2 : S.card < 2*J)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    2 * (∑ m ∈ (S.erase p).powerset, insideColumn N J m) =
      (1-insideAxis J (S.card-1)) * insideRead N J S := by
  have hn : (S.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]; exact Nat.sub_pos_of_lt h1)
  have he : Even (S.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    obtain ⟨m,hm⟩ := ho
    rw [hm,Nat.add_sub_cancel]
    exact even_two_mul m
  have hlt : 0 < ∏ i ∈ S.erase p, i := Finset.prod_pos (fun i hi =>
    hpos i (Finset.mem_of_mem_erase hi))
  have heq := odd_full_shadow_midpoint_peel hp hn he hl hu
  have hle : (∏ v ∈ S.erase p, v) ≤ ∏ v ∈ S, v :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _) (fun i h _ => hpos i h)
  have h0 : insideMask J 0 0 = 1 := by rw [insideMask,insideEdge,ite_eq_left rfl]
  have hh : insideTarget J S.card = 1 := ite_eq_left ⟨h1,h2⟩
  rw [← free_column_sum,freeRead,free_inside_eval (inside_mask_step J) hn hlt
    (hle.trans_lt hu),inside_rank_projection J ⟨p,hp⟩ hl hu,hh,heq,h0,
    Finset.card_erase_of_mem hp,insideAxis]
  ring

/-- Deleting a pivot retains a second reading through the smaller quotient. -/
theorem inside_pivot_step {S : Finset ℕ} {p : ℕ} (N : ℕ) (hp : p ∈ S) (hz : 0 < p) :
    fullShadowLow S N =
      fullShadowLow (S.erase p) N - fullShadowLow (S.erase p) (N/p) := by
  unfold fullShadowLow
  rw [shadow_divisor_weight_pivot hp]
  simp only [shadowDivisorWeight,mul_sub,Finset.sum_sub_distrib,
    Nat.le_div_iff_mul_le hz,mul_comm p]

theorem inside_complement_read {T : Finset ℕ} {N a : ℕ}
    (hs : T.Nonempty) (ha : 0 < a)
    (hl : N*N < a*(∏ v ∈ T, v)) (hu : a*(∏ v ∈ T, v) < (N+1)*(N+1)) :
    fullShadowLow T N = -((-1:ℚ)^T.card * fullShadowLow T (N/a)) := by
  rw [full_shadow_low_neg_high hs,shadow_divisor_reverse,fullShadowLow,shadowDivisorWeight]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  have h : (a * ∏ v ∈ t, v)*(∏ v ∈ T \ t, v) = a*(∏ v ∈ T, v) := by
    rw [mul_assoc,mul_comm (∏ v ∈ t, v),Finset.prod_sdiff (Finset.mem_powerset.mp ht)]
  have hh : N < (∏ v ∈ T \ t, v) ↔ (∏ v ∈ t, v) ≤ N/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm _ a]
    constructor
    · intro hv
      exact le_of_not_gt fun hg => hu.not_ge ((Nat.mul_le_mul hg hv).trans_eq h)
    · intro hv
      exact lt_of_not_ge fun hg => hl.not_ge (h.symm.le.trans (Nat.mul_le_mul hv hg))
  simp only [hh]

/-- On odd ranks the two pivot readings are exact. On even ranks the
remaining correction uses just the smaller joint quotient. -/
theorem inside_two_pivot_read {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hp0 : 0 < p) (hr0 : 0 < r)
    (hs : ((S.erase p).erase r).Nonempty)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    let T := (S.erase p).erase r;
    -fullShadowLow S N =
      fullShadowLow (S.erase p) (N/p) + fullShadowLow (S.erase r) (N/r) +
        (1+(-1:ℚ)^T.card)*fullShadowLow T (N/(p*r)) := by
  intro T
  have ht : p ∈ S.erase r := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1.symm,hp⟩
  have he : p*r*(∏ v ∈ T, v) = ∏ v ∈ S, v := by
    rw [mul_assoc,show r*(∏ v ∈ T, v) = ∏ v ∈ S.erase p, v from
      Finset.mul_prod_erase _ id hr]
    exact Finset.mul_prod_erase _ id hp
  have hc := inside_complement_read hs (Nat.mul_pos hp0 hr0) (hl.trans_eq he.symm) (he.trans_lt hu)
  have hv := inside_pivot_step (N/r) ht hp0
  rw [Finset.erase_right_comm,Nat.div_div_eq_div_mul,mul_comm r p] at hv
  rw [inside_pivot_step N hp hp0,inside_pivot_step N hr hr0,hv,hc]
  ring

/-- Use the two greatest labels. The next exponent is governed by
the rank with one source removed, even on a very uneven row. -/
theorem inside_pivot_birth {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hpN : p ≤ N) (hrp : r ≤ p)
    (hrmax : ∀ v ∈ S.erase p, v ≤ r)
    (hl : N*N < ∏ v ∈ S, v) :
    N*N < p^S.card ∧ N < r^(S.card-1) ∧ N^4 < (p*r)^S.card := by
  have hpp : ∀ v ∈ S, v ≤ p := by
    intro v hv
    rcases eq_or_ne v p with h|h
    · exact h.le
    · exact (hrmax v (Finset.mem_erase.mpr ⟨h,hv⟩)).trans hrp
  have hmain : N*N < p^S.card := hl.trans_le (by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod hpp)
  have hsecond : (∏ v ∈ S.erase p, v) ≤ r^(S.card-1) := by
    rw [← Finset.card_erase_of_mem hp,← Finset.prod_const]
    exact Finset.prod_le_prod hrmax
  have hrank : N < r^(S.card-1) := by
    apply lt_of_not_ge
    intro hn
    have he := Nat.mul_le_mul hpN (hsecond.trans hn)
    rw [show p*(∏ v ∈ S.erase p, v) = ∏ v ∈ S, v from Finset.mul_prod_erase S id hp] at he
    exact hl.not_ge he
  refine ⟨hmain,hrank,?_⟩
  have hpair : (∏ v ∈ S, v)^2 ≤ (p*r)^S.card := by
    have hb := Nat.pow_le_pow_left hsecond 2
    rw [← show p*(∏ v ∈ S.erase p, v) = ∏ v ∈ S, v from Finset.mul_prod_erase S id hp]
    have hc : (S.erase p).card = ((S.erase p).erase r).card + 1 :=
      (Finset.card_erase_add_one hr).symm
    have ht : S.card = ((S.erase p).erase r).card + 2 := by
      rw [← Finset.card_erase_add_one hp,hc]
    rw [ht,show ((S.erase p).erase r).card + 2 - 1 = ((S.erase p).erase r).card + 1 by rfl] at hb
    have hy := Nat.mul_le_mul_left (p^2) hb
    rw [mul_pow]
    refine hy.trans ?_
    rw [ht,pow_add (p*r)]
    calc
      _ = (r*r)^((S.erase p).erase r).card * (p*r)^2 := by rw [mul_pow r r]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right r hrp) _)
  have ht := (Nat.pow_lt_pow_left hl (by norm_num : (2:ℕ) ≠ 0)).trans_le hpair
  exact (show N^4=(N*N)^2 by ring).trans_lt ht

private theorem inside_division_power {a b n k j : ℕ} (hn : 0 < n)
    (h : n^j < b^k) (ha : a*b ≤ n) (hj : j ≤ k) : a^k < n^(k-j) := by
  by_contra! hbad
  have hv := (Nat.mul_lt_mul_of_pos_left h (pow_pos hn (k-j))).trans_le
    (Nat.mul_le_mul_right _ hbad)
  rw [← pow_add,Nat.sub_add_cancel hj,← mul_pow] at hv
  exact hv.not_ge (Nat.pow_le_pow_left ha _)

theorem inside_two_pivot_limits {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hpN : p ≤ N) (hrp : r ≤ p)
    (hrmax : ∀ v ∈ S.erase p, v ≤ r) (hr0 : 0 < r)
    (hk : S.card ≤ 5) (hl : N*N < ∏ v ∈ S, v) :
    (N/p)^5 < N^3 ∧ (N/r)^4 < N^3 := by
  have hn := (hr0.trans_le hrp).trans_le hpN
  obtain ⟨ha,hb,_⟩ := inside_pivot_birth hp hr hpN hrp hrmax hl
  have ha' : N^2 < p^5 := by
    rw [sq]
    exact ha.trans_le (Nat.pow_le_pow_right (hr0.trans_le hrp) hk)
  have hb' : N^1 < r^4 := by
    rw [pow_one]
    exact hb.trans_le (Nat.pow_le_pow_right hr0 (Nat.sub_le_sub_right hk 1))
  exact ⟨inside_division_power hn ha' (Nat.div_mul_le_self _ _) (by norm_num),
    inside_division_power hn hb' (Nat.div_mul_le_self _ _) (by norm_num)⟩

theorem inside_joint_through_twelve {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hpN : p ≤ N) (hrp : r ≤ p)
    (hrmax : ∀ v ∈ S.erase p, v ≤ r) (hr0 : 0 < r)
    (hk : S.card ≤ 12) (hl : N*N < ∏ v ∈ S, v) :
    (N/(p*r))^3 < N^2 := by
  have hn := (hr0.trans_le hrp).trans_le hpN
  have hc := (inside_pivot_birth hp hr hpN hrp hrmax hl).2.2
  have hb := hc.trans_le (Nat.pow_le_pow_right (Nat.mul_pos (hr0.trans_le hrp) hr0) hk)
  have ht := inside_division_power hn hb (Nat.div_mul_le_self _ _) (by norm_num)
  by_contra! h
  have hh := Nat.pow_le_pow_left h 4
  rw [← pow_mul,← pow_mul] at hh
  exact ht.not_ge hh

theorem inside_three_to_five {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hpN : p ≤ N) (hrp : r ≤ p)
    (hrmax : ∀ v ∈ S.erase p, v ≤ r) (hr0 : 0 < r)
    (hk : 3 ≤ S.card) (hk' : S.card ≤ 5)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    insideRead N 3 S =
      fullShadowLow (S.erase p) (N/p) + fullShadowLow (S.erase r) (N/r) := by
  let T := (S.erase p).erase r
  have ht : T.card = S.card-2 := by
    unfold T
    rw [Finset.card_erase_of_mem hr,
      Finset.card_erase_of_mem hp,Nat.sub_sub]
  have hs : T.Nonempty := Finset.card_pos.mp (by rw [ht]; exact Nat.sub_pos_of_lt hk)
  have hm : insideTarget 3 S.card = 1 := ite_eq_left (by constructor <;> linarith)
  have he := inside_two_pivot_read hp hr (hr0.trans_le hrp) hr0 hs hl hu
  change -fullShadowLow S N = _ + (1+(-1:ℚ)^T.card)*fullShadowLow T (N/(p*r)) at he
  rw [inside_rank_projection 3 ⟨p,hp⟩ hl hu,hm,mul_one,he]
  suffices (1+(-1:ℚ)^T.card)*fullShadowLow T (N/(p*r)) = 0 by rw [this,add_zero]
  have hc : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by
    rcases eq_or_ne S.card 3 with h|h
    · exact Or.inl h
    rcases eq_or_ne S.card 4 with h'|h'
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (by grind))
  rcases hc with h|h|h
  · norm_num [ht,h]
  · have hv := (inside_pivot_birth hp hr hpN hrp hrmax hl).2.2
    rw [h] at hv
    have hj : N < p*r := lt_of_not_ge fun hc' => hv.not_ge (Nat.pow_le_pow_left hc' _)
    rw [Nat.div_eq_of_lt hj]
    have hpos : ∀ i ∈ S, 0 < i := fun i hi =>
      Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem id hi) (Nat.zero_lt_of_lt hl)
    have hh : fullShadowLow T 0 = 0 := by
      unfold fullShadowLow shadowDivisorWeight
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha' : 0 < ∏ i ∈ a, i := Finset.prod_pos fun i hi =>
        hpos i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ha hi)))
      simp only [ite_eq_right ha'.not_ge,mul_zero]
    rw [hh,mul_zero]
  · norm_num [ht,h]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
