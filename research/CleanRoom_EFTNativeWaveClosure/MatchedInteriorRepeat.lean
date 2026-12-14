module

public import MatchedRepeat

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_small_repeat {N D x : ℕ} (hn : 0 < N) (hd : 2^64*D ≤ N)
    (hl : N*N < x) (hk : x.primeFactorsList.length ≤ 4)
    (hi : ∀ r ∈ x.primeFactors,r ≤ N) (p : ℕ) (hp : p.Prime)
    (hs : p*p ∣ x) (ht : p ≤ 2^32) : matchedMask D p x := by
  refine ⟨hs,?_⟩
  intro r hr hx
  obtain ⟨hr',hrp⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hr'
  have hnr : ¬ r ∣ p := fun h => hrp
    (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hb hp).mp h))
  obtain ⟨u,hu⟩ := hs
  rw [hu] at hx
  obtain ⟨v,hv⟩ := (hb.dvd_mul.mp hx).resolve_left
    (fun h => (hb.dvd_mul.mp h).elim hnr hnr)
  rw [hv] at hu
  have hxx := Nat.zero_lt_of_lt hl
  have hvx : v ∣ x := by rw [hu]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hv' := Nat.pos_of_dvd_of_pos hvx hxx
  rw [hu,(Nat.perm_primeFactorsList_mul (Nat.mul_pos hp.pos hp.pos).ne'
    (Nat.mul_pos hb.pos hv').ne').length_eq,List.length_append,
    (Nat.perm_primeFactorsList_mul hp.ne_zero hp.ne_zero).length_eq,List.length_append,
    (Nat.perm_primeFactorsList_mul hb.ne_zero hv'.ne').length_eq,List.length_append,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hb,List.length_singleton,List.length_singleton] at hk
  have hvn := matched_last hn hxx hvx (by linarith only [hk]) hi
  have he : p*p*r ≤ N := (Nat.mul_le_mul (Nat.mul_le_mul ht ht)
    (Finset.mem_Icc.mp ha).2).trans hd
  rw [hu,← mul_assoc (p*p)] at hl
  exact hl.not_ge (Nat.mul_le_mul he hvn)

theorem matched_interior_repeat {N D x : ℕ} (hn : 0 < N) (hd : 2^64*D ≤ N)
    (hq : 2*liftedCut N ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hk : x.primeFactorsList.length ≤ 4) (hi : ∀ r ∈ x.primeFactors,r ≤ N)
    (hf : ¬ Squarefree x) :
    liftedRest N (liftedCut N) x ≤ (↑N.factorial:ℚ)*N*matchedLow N D x :=
  (lifted_depth_four hq hl hk).trans (matched_repeat_price hn hl hu
    (matched_repeat_rank (Nat.zero_lt_of_lt hl) hk hf) hf (matched_small_repeat hn hd hl hk hi))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
