module

public import PivotShortExpense

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- Only positive faces are truncated. All of the loss survives. -/
def earnedEdge (T : Finset ℕ) (L q b : ℕ) : ℚ :=
  ∑ t ∈ T.powerset, if t.card ≤ b then
    max ((-1:ℚ)^t.card * pivotEdge L q (∏ a ∈ t, a)) 0 else 0

theorem earned_zero (T : Finset ℕ) (L q : ℕ) :
    earnedEdge T L q 0 = pivotEdge L q 1 := by
  rw [earnedEdge,Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty,pow_zero,Finset.prod_empty,one_mul,ite_eq_left le_rfl]
    exact max_eq_left (by unfold pivotEdge; split <;> norm_num)
  · intro t _ ht
    rw [ite_eq_right (fun h => ht (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)))]
  · exact fun h => False.elim (h (Finset.mem_powerset.mpr (Finset.empty_subset T)))

theorem earned_mono (T : Finset ℕ) (L q : ℕ) {b c : ℕ} (h : b ≤ c) :
    earnedEdge T L q b ≤ earnedEdge T L q c := by
  unfold earnedEdge
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h' : t.card ≤ b
  · rw [ite_eq_left h',ite_eq_left (h'.trans h)]
  · rw [ite_eq_right h']
    split
    · exact le_max_right _ _
    · exact le_rfl

theorem earned_cap (T : Finset ℕ) (L q b : ℕ) :
    earnedEdge T L q b ≤ edgeCharge T L q 1 := by
  unfold earnedEdge edgeCharge
  refine Finset.sum_le_sum fun t _ => ?_
  rw [one_mul]
  split
  · exact le_rfl
  · exact le_max_right _ _

/-- The complement of a nonempty short face outside the two
extreme sources must have at least two labels. -/
theorem earned_complement {S t : Finset ℕ} {N p q : ℕ}
    (hp : p ∈ S) (hq : q ∈ S.erase p)
    (hp0 : 0 < p) (hq0 : 0 < q)
    (hmin : ∀ v ∈ (S.erase p).erase q, q ≤ v)
    (hmax : ∀ v ∈ (S.erase p).erase q, v ≤ p)
    (hl : N*N < ∏ v ∈ S, v) (ht : t ⊆ (S.erase p).erase q)
    (hn : t.Nonempty) (hshort : (∏ v ∈ t, v) ≤ N/p) :
    2 ≤ (((S.erase p).erase q) \ t).card := by
  let V := (S.erase p).erase q
  have he : p*(∏ v ∈ t, v) * (q*(∏ v ∈ V \ t, v)) = ∏ v ∈ S, v := by
    calc
      _ = p*(q*((∏ v ∈ V \ t, v)*(∏ v ∈ t, v))) := by ring
      _ = ∏ v ∈ S, v := by
        rw [Finset.prod_sdiff ht]
        have hq' : q*(∏ v ∈ V, v) = ∏ v ∈ S.erase p, v := Finset.mul_prod_erase _ id hq
        rw [hq']
        exact Finset.mul_prod_erase _ id hp
  have hq' : q ≤ ∏ v ∈ t, v := by
    obtain ⟨u,hu⟩ := hn
    have hpos : 0 < ∏ v ∈ t, v := Finset.prod_pos (fun v hv => hq0.trans_le (hmin v (ht hv)))
    exact (hmin u (ht hu)).trans (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hu))
  have hsmall := (Nat.le_div_iff_mul_le hp0).mp hshort
  rw [mul_comm] at hsmall
  change 2 ≤ (V \ t).card
  by_contra! hh
  have hm : (∏ v ∈ V \ t, v) ≤ p := by
    calc
      _ ≤ p^(V \ t).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun v hv => hmax v (Finset.mem_sdiff.mp hv).1)
      _ ≤ p^1 := Nat.pow_le_pow_right hp0 (Nat.le_of_lt_succ hh)
      _ = p := pow_one p
  have hother := (Nat.mul_le_mul hq' hm).trans ((Nat.le_div_iff_mul_le hp0).mp hshort)
  exact hl.not_ge (he.symm.le.trans (Nat.mul_le_mul hsmall hother))

theorem earned_exact {S : Finset ℕ} {N p q b : ℕ}
    (hp : p ∈ S) (hq : q ∈ S.erase p)
    (hp0 : 0 < p) (hq0 : 0 < q)
    (hmin : ∀ v ∈ (S.erase p).erase q, q ≤ v)
    (hmax : ∀ v ∈ (S.erase p).erase q, v ≤ p)
    (hl : N*N < ∏ v ∈ S, v) (hb : Even b) (hk : S.card ≤ b+5) :
    earnedEdge ((S.erase p).erase q) (N/p) q b =
      edgeCharge ((S.erase p).erase q) (N/p) q 1 := by
  unfold earnedEdge edgeCharge
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [one_mul]
  by_cases hs : t.card ≤ b
  · rw [ite_eq_left hs]
  rw [ite_eq_right hs]
  rcases Nat.even_or_odd t.card with he|ho
  · have hnh : ¬(∏ v ∈ t, v) ≤ N/p := by
      intro hsmall
      have hs' := Finset.mem_powerset.mp ht
      have hn : t.Nonempty := Finset.card_pos.mp ((Nat.zero_le b).trans_lt (lt_of_not_ge hs))
      have hf := earned_complement hp hq hp0 hq0 hmin hmax hl hs' hn hsmall
      have hs1 := Finset.card_erase_add_one hp
      have hs2 := Finset.card_erase_add_one hq
      have hc := Finset.card_sdiff_add_card_eq_card hs'
      obtain ⟨i,hi⟩ := he
      obtain ⟨j,hj⟩ := hb
      have hv : j < i := lt_of_not_ge fun h => hs (by linarith only [hi,hj,h])
      linarith only [hc,hf,hs1,hs2,hi,hj,hv,hk]
    simp [pivotEdge,hnh]
  · rw [ho.neg_one_pow,neg_one_mul,max_eq_right]
    exact neg_nonpos.mpr (by unfold pivotEdge; split <;> norm_num)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
