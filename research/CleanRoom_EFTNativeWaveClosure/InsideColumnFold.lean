module

public import InsideQuotientGrid

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A single coefficient for all marked orientations of a common product. -/
def insideColumn (N J : ℕ) (T : Finset ℕ) : ℚ :=
  ∑ a ∈ T.powerset, markedFee N J a (T \ a)

theorem free_column_sum (N J : ℕ) (S : Finset ℕ) :
    freeRead N J S = ∑ t ∈ S.powerset, insideColumn N J t := by
  rw [freeRead,freeInside,three_last,three_swap,threeSum,
    ← three_complement S (insideColumn N J)]
  rfl

theorem column_reciprocal_test {T a : Finset ℕ} {N : ℕ}
    (ha : a ∈ T.powerset) (hp : ∀ p ∈ T, 0 < p) :
    (∏ p ∈ a, p) ≤ (∏ p ∈ T, p)/(N+1) ↔ N < ∏ p ∈ T \ a, p := by
  have hs := Finset.mem_powerset.mp ha
  have he : (∏ p ∈ T \ a, p)*(∏ p ∈ a, p) = ∏ p ∈ T, p := Finset.prod_sdiff hs
  have hz : 0 < ∏ p ∈ a, p := Finset.prod_pos fun p h => hp p (hs h)
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos N),← he,mul_comm (∏ p ∈ a, p),
    Nat.mul_le_mul_right_iff hz]
  exact Iff.rfl

def omittedPrice (N J : ℕ) (T a : Finset ℕ) : ℚ :=
  if (∏ p ∈ a, p) ≤ (∏ p ∈ T, p)/(N+1)
  then insideMask J a.card (T \ a).card + insideMask J (T \ a).card a.card else 0

/-- Both excluded ends are evaluated on the short complementary
divisor. No long product can be excluded twice. -/
theorem inside_column_fold {N : ℕ} (J : ℕ) {T : Finset ℕ}
    (hp : ∀ p ∈ T, 0 < p)
    (hl : N < ∏ p ∈ T, p) (hu : (∏ p ∈ T, p) < (N+1)*(N+1)) :
    insideColumn N J T = (-1:ℚ)^T.card -
      ∑ a ∈ T.powerset, omittedPrice N J T a := by
  have hz : insideMask J 0 0 = 1 := by rw [insideMask,insideEdge,ite_eq_left rfl]
  have hh : threeStep (fun _ i j => insideMask J i j) := by
    intro i j k
    have ht := inside_mask_step J j k i
    dsimp only at ht
    linarith only [ht]
  have he := three_split_eval hh T 0 0 0
  simp only [Nat.zero_add,hz,mul_one] at he
  let f (a : Finset ℕ) := if N < (∏ p ∈ a, p) then insideMask J a.card (T \ a).card else 0
  have hc := three_complement T f
  apply eq_of_sub_eq_zero
  rw [← he,insideColumn]
  suffices hv : (∑ a ∈ T.powerset, markedFee N J a (T \ a)) -
      ((∑ a ∈ T.powerset, insideMask J a.card (T \ a).card) -
        ∑ a ∈ T.powerset, omittedPrice N J T a) =
      (∑ a ∈ T.powerset, f (T \ a)) - ∑ a ∈ T.powerset, f a by
    rw [hv,hc,sub_self]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hs := Finset.mem_powerset.mp ha
  have hm : (∏ p ∈ T \ a, p)*(∏ p ∈ a, p) = ∏ p ∈ T, p := Finset.prod_sdiff hs
  have hnot : N < (∏ p ∈ a, p) → N < (∏ p ∈ T \ a, p) → False :=
    fun h1 h2 => hu.not_ge ((Nat.mul_le_mul h2 h1).trans_eq hm)
  have hf : N < markedModulus a (T \ a) := by
    rwa [markedModulus,mul_comm,hm]
  simp only [markedFee,omittedPrice,column_reciprocal_test ha hp,hf,and_true,f,
    Finset.sdiff_sdiff_eq_self hs]
  split_ifs <;> first | ring1 | grind

theorem inside_column_unit_cut {N y : ℕ} (J : ℕ) {T : Finset ℕ}
    (hp : ∀ p ∈ T, y < p)
    (hl : N < ∏ p ∈ T, p) (hu : (∏ p ∈ T, p) < (N+1)*(N+1))
    (ht : (∏ p ∈ T, p) ≤ N*(y+1)) :
    insideColumn N J T = (-1:ℚ)^T.card -
      (insideMask J 0 T.card + insideMask J T.card 0) := by
  have hh : ∀ p ∈ T, 0 < p := fun p h => Nat.zero_lt_of_lt (hp p h)
  rw [inside_column_fold J hh hl hu,
    Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset T))]
  · have h0 : 1 ≤ (∏ p ∈ T, p)/(N+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mpr (by rwa [one_mul])
    simp only [omittedPrice,Finset.prod_empty,ite_eq_left h0,Finset.card_empty,Finset.sdiff_empty]
  · intro a ha hne
    obtain ⟨p,h⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hv : y < ∏ p ∈ a, p := (hp p (Finset.mem_powerset.mp ha h)).trans_le
      (Nat.le_of_dvd (Finset.prod_pos fun p hm => hh p (Finset.mem_powerset.mp ha hm))
        (Finset.dvd_prod_of_mem id h))
    have hz : (∏ p ∈ T, p)/(N+1) < y+1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos N),mul_comm]
      exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos y))
    exact ite_eq_right (show ¬ (∏ p ∈ a, p) ≤ (∏ p ∈ T, p)/(N+1) from
      fun h => (Nat.not_lt_of_ge hv) (h.trans_lt hz))

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
