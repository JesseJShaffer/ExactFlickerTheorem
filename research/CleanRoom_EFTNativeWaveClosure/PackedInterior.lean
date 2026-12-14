module

public import PackedTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem packed_radical_birth {N x J a : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hl : N*N < x) (hh : x < (N+1)*(N+1)) (hr : ¬packedScope N J a x) :
    let d := ∏ p ∈ x.primeFactors,p
    N < d ∧ x ≤ (2^packedHeight x.primeFactors.card)^2*d := by
  intro d
  let T := 2^packedHeight x.primeFactors.card
  have hx := Nat.zero_lt_of_lt hl
  obtain ⟨e,r,he,hfree⟩ := exists_sq_mul_squarefree x
  have hv : e^2 ∣ x := ⟨r,he.symm⟩
  have ht : e ≤ T := by
    by_contra! h
    have he' : e ≤ x := Nat.le_of_dvd hx ((dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hv)
    exact hr (Or.inr (Or.inl ⟨e,Finset.mem_Ioc.mpr ⟨h,he'⟩,by rw [← pow_two]; exact hv⟩))
  have hd : r ≤ d := by
    have hs := Nat.primeFactors_mono (show r ∣ x by rw [← he]; exact dvd_mul_left _ _) hx.ne'
    exact (Nat.prod_primeFactors_of_squarefree hfree).symm.le.trans
      (Finset.prod_le_prod_of_subset_of_one_le hs (fun _ h _ => (Nat.prime_of_mem_primeFactors h).pos))
  have hle : x ≤ T^2*d := he.symm.le.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) hd)
  refine ⟨?_,hle⟩
  by_contra! h
  have he' : T^2 ≤ N :=
    (Nat.pow_le_pow_right (by unfold T; positivity) (by norm_num : 2 ≤ 3)).trans
      (rep_rank_cut hn hx hh)
  exact hl.not_ge (hle.trans (Nat.mul_le_mul he' h))

theorem packed_inside_rank {N x J a : ℕ} (hj : 5 ≤ J)
    (hn : 5757600 ≤ Nat.log 2 N) (hl : N*N < x)
    (hr : ¬packedScope N J a x) (he : ¬packedExterior N x) :
    6 ≤ x.primeFactors.card ∧
      (x.primeFactors.card ≤ J → Squarefree x ∧ Even x.primeFactors.card ∧ 2^a < x.minFac) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.log_zero_right] at hn; norm_num at hn)
  have hbound : ∀ p ∈ x.primeFactors,p ≤ N := fun p hp =>
    le_of_not_gt (fun h => he ⟨p,hp,h⟩)
  have hm (hk : x.primeFactors.card ≤ J) :
      Squarefree x ∧ Even x.primeFactors.card ∧ 2^a < x.minFac ∧ 6 ≤ x.primeFactors.card := by
    have h0 : ¬(slotLow J x ∨ x.minFac ≤ 2^a ∨ ¬Squarefree x) :=
      fun h => hr (Or.inl (Or.inl ⟨hk,h⟩))
    push Not at h0
    obtain ⟨h1,h2,h3⟩ := h0
    have hmin : 3 ≤ x.primeFactors.card := by
      by_contra! h
      have hu : (∏ p ∈ x.primeFactors,p) ≤ N^x.primeFactors.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod hbound
      rw [Nat.prod_primeFactors_of_squarefree h3] at hu
      exact hl.not_ge (hu.trans ((Nat.pow_le_pow_right hN (show x.primeFactors.card ≤ 2 by linarith)).trans_eq (pow_two _)))
    have ho : ¬Odd x.primeFactors.card := fun h => h1 ⟨h3,hmin,hk,Or.inl h⟩
    have h4 : x.primeFactors.card ≠ 4 := fun h => h1 ⟨h3,hmin,hk,Or.inr h⟩
    have hE := (Nat.even_or_odd x.primeFactors.card).resolve_right ho
    refine ⟨h3,hE,h2,?_⟩
    obtain ⟨i,hi⟩ := hE
    rcases lt_trichotomy i 2 with h|h|h
    · linarith only [hi,hmin,show i ≤ 1 from Nat.le_of_lt_succ h]
    · exact (h4 (by rw [hi,h])).elim
    · linarith only [hi,show 3 ≤ i from h]
  refine ⟨?_,fun h => ⟨(hm h).1,(hm h).2.1,(hm h).2.2.1⟩⟩
  exact (le_or_gt x.primeFactors.card J).elim (fun h => (hm h).2.2.2) (fun h => hj.trans_lt h)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
