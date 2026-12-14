module

public import QuadShort

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_depth_read {h y N : ℕ} (hn : 0 < N) (hh : 0 < h)
    (he : h*N ≤ y) (hs : 2*h*h ≤ y)
    (hi : ∀ p ∈ y.primeFactors,p ≤ N) (hk : y.primeFactorsList.length ≤ 4) :
    0 ≤ quadRead h y.primeFactors := by
  have hy := (Nat.mul_pos hh hn).trans_le he
  have hj := List.toFinset_card_le y.primeFactorsList
  rw [Nat.toFinset_factors] at hj
  rcases (hj.trans hk).eq_or_lt with hc|hc
  · have hf : Squarefree y := by
      by_contra hr
      linarith only [hc,matched_repeat_rank hy hk hr]
    have hd := Nat.prod_primeFactors_of_squarefree hf
    obtain ⟨a,b,c,d,hS,hab,hbc,hcd⟩ := slot_four_sorted hc
    have ha := Nat.prime_of_mem_primeFactors (show a ∈ y.primeFactors by rw [hS]; simp)
    have hb := Nat.prime_of_mem_primeFactors (show b ∈ y.primeFactors by rw [hS]; simp)
    have hc := Nat.prime_of_mem_primeFactors (show c ∈ y.primeFactors by rw [hS]; simp)
    rw [hS] at hd ⊢
    simp [Finset.prod_insert,hab.ne,hbc.ne,hcd.ne,(hab.trans hbc).ne,
      (hbc.trans hcd).ne,((hab.trans hbc).trans hcd).ne,← mul_assoc] at hd
    exact quad_four hh ha.pos hab hbc hcd
      (quad_three_fit hn hy he hi hk ha hb hc ⟨d,hd.symm⟩) (hs.trans_eq hd.symm)
  rcases (show y.primeFactors.card ≤ 3 from Nat.le_of_lt_succ hc).eq_or_lt with hc|hc
  · obtain ⟨a,b,c,hS,hab,hbc⟩ := matched_sorted_three hc
    have ha := Nat.prime_of_mem_primeFactors (show a ∈ y.primeFactors by rw [hS]; simp)
    have hb := Nat.prime_of_mem_primeFactors (show b ∈ y.primeFactors by rw [hS]; simp)
    have hc := Nat.prime_of_mem_primeFactors (show c ∈ y.primeFactors by rw [hS]; simp)
    have hd := Nat.prod_primeFactors_dvd y
    rw [hS] at hd ⊢
    simp [Finset.prod_insert,hab.ne,hbc.ne,(hab.trans hbc).ne,← mul_assoc] at hd
    exact quad_three hh ha.pos hab hbc (quad_three_fit hn hy he hi hk ha hb hc hd)
  exact quad_short hh (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos) (Nat.le_of_lt_succ hc)

def quadRay (h q x : ℕ) : ℚ :=
  if q ∣ x then (q:ℚ)*quadRead h (x/q).primeFactors else 0

theorem quad_lifted_sign {N x q : ℕ} (hl : N*N < x)
    (hi : ∀ p ∈ x.primeFactors,p ≤ N) (hq : q.Prime) (hn : q ≤ N)
    (hk : x.primeFactorsList.length ≤ 5) :
    0 ≤ quadRay (N/q) q x := by
  rw [quadRay]
  split
  · rename_i hd
    have hx := Nat.zero_lt_of_lt hl
    have hv := Nat.mul_div_cancel' hd
    have hm := Nat.mul_div_le N q
    have hy : 0 < x/q := Nat.div_pos (Nat.le_of_dvd hx hd) hq.pos
    apply mul_nonneg (by positivity)
    apply quad_depth_read (hq.pos.trans_le hn) (Nat.div_pos hn hq.pos)
    · apply le_of_mul_le_mul_left _ hq.pos
      rw [hv,← mul_assoc]
      exact (Nat.mul_le_mul_right _ hm).trans hl.le
    · apply le_of_mul_le_mul_left _ hq.pos
      rw [hv]
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hq.two_le))) ?_
      rw [show q*(q*(N/q)*(N/q)) = q*(N/q)*(q*(N/q)) by ring]
      exact (Nat.mul_le_mul hm hm).trans hl.le
    · exact fun p hp => hi p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hx.ne' hp)
    have he := (Nat.perm_primeFactorsList_mul hq.ne_zero hy.ne').length_eq
    rw [hv,List.length_append,Nat.primeFactorsList_prime hq,List.length_singleton] at he
    linarith
  exact le_rfl


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
