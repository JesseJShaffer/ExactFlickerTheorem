module

public import MatchedInteriorRepeat

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_sorted_three {S : Finset ℕ} (hs : S.card = 3) :
    ∃ q r s, S = {q,r,s} ∧ q < r ∧ r < s := by
  have h : S.Nonempty := Finset.card_pos.mp (by rw [hs]; norm_num)
  let q := S.min' h
  have hq : q ∈ S := Finset.min'_mem S h
  have hc : (S.erase q).card = 2 := by rw [Finset.card_erase_of_mem hq,hs]
  have hu (p : ℕ) (hp : p ∈ S.erase q) : q < p :=
    lt_of_le_of_ne (Finset.min'_le S p (Finset.mem_of_mem_erase hp))
      (Finset.mem_erase.mp hp).1.symm
  obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hc
  have hd := (Finset.insert_erase hq).symm
  rw [he] at hu hd
  rcases lt_or_gt_of_ne hrs with hab|hab
  · exact ⟨q,r,s,hd,hu r (by simp),hab⟩
  exact ⟨q,s,r,by rw [Finset.pair_comm s r]; exact hd,hu s (by simp),hab⟩

theorem matched_in_three {N D Q x : ℕ} (hn : 0 < N) (hd : D ≤ Q) (hQ : 2*Q ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hk : x.primeFactorsList.length ≤ 4)
    (hi : ∀ p ∈ x.primeFactors,p ≤ N) (hf : Squarefree x) (hc : x.primeFactors.card = 3) :
    liftedRest N Q x ≤ (↑N.factorial:ℚ)*N*matchedLow N D x := by
  by_cases h : matchedClear D x
  · have hv := slot_low_debit (J:=3) hn hl hu ⟨hf,hc.ge,hc.le,Or.inl (by rw [hc]; exact ⟨1,rfl⟩)⟩
    rw [Nat.sub_self,pow_zero] at hv
    refine (lifted_depth_four hQ hl hk).trans
      (hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [matchedLow,ite_eq_left h]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg
      (matched_power_pos _ _) (rep_height_pos _ _ _)))
  obtain ⟨q,r,s,hS,hqr,hrs⟩ := matched_sorted_three hc
  have hq := Nat.prime_of_mem_primeFactors (show q ∈ x.primeFactors by rw [hS]; simp)
  have hr := Nat.prime_of_mem_primeFactors (show r ∈ x.primeFactors by rw [hS]; simp)
  have hs : s ∈ x.primeFactors := by rw [hS]; simp
  have hp : q ≤ Q := by
    unfold matchedClear at h
    push Not at h
    obtain ⟨p,hp,hdv⟩ := h
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    have hmem := Nat.mem_primeFactors.mpr ⟨hp2,hdv,(Nat.zero_lt_of_lt hl).ne'⟩
    have hb := (Finset.mem_Icc.mp hp1).2.trans hd
    rw [hS] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h|h|h <;> subst p
    · exact hb
    · exact hqr.le.trans hb
    exact (hqr.trans hrs).le.trans hb
  have he := Nat.prod_primeFactors_of_squarefree hf
  rw [hS] at he
  simp [Finset.prod_insert,hqr.ne,hrs.ne,(hqr.trans hrs).ne] at he
  have hm := matched_interior_three hQ hq hr (Nat.prime_of_mem_primeFactors hs)
    hqr hrs hp (hl.trans_eq he.symm) (he.trans_lt hu) (hi s hs)
  rw [he] at hm
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (dual_G_pos hr.pos) (dual_G_pos (Nat.prime_of_mem_primeFactors hs).pos)))).trans
      (hm.trans (mul_nonneg (by positivity) (matched_low_pos _ _ _)))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
