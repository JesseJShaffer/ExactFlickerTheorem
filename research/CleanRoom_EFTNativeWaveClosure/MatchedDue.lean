module

public import MatchedOne

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def matchedDue (N D x : ℕ) : ℚ :=
  7*(N.factorial:ℚ)*matchedOuter N x + (N.factorial:ℚ)*N*matchedLow N D x

def matchedSurplus (N D x : ℕ) : ℚ :=
  let R := liftedRest N (liftedCut N) x
  max (min R 0) (R-matchedDue N D x)

theorem matched_receipt (N D x : ℕ) :
    liftedRest N (liftedCut N) x ≤ matchedSurplus N D x+matchedDue N D x ∧
    matchedSurplus N D x ≤ liftedRest N (liftedCut N) x := by
  have hp : 0 ≤ matchedDue N D x := add_nonneg
    (mul_nonneg (by positivity) (matched_outer_pos _ _))
    (mul_nonneg (by positivity) (matched_low_pos _ _ _))
  exact ⟨sub_le_iff_le_add.mp (le_max_right _ _),
    max_le (min_le_left _ _) (sub_le_self _ hp)⟩

theorem matched_outside {N D x : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (hd : D ≤ N)
    (hN : 200 ≤ N) (hl : N*N < x) (hh : x < (N+1)*(N+1))
    (hex : packedExterior N x) (h : 0 < matchedSurplus N D x) :
    slotTerminal N N x ∧ liftedCut N < x.minFac := by
  have hdue : matchedDue N D x < liftedRest N (liftedCut N) x :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (not_lt.mpr (min_le_right _ _)))
  obtain ⟨p,hp,hg⟩ := hex
  obtain ⟨hpr,⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p*u by rw [← he]; exact Nat.zero_lt_of_lt hl)
  have hv : u ≤ N := by
    by_contra! k
    exact hh.not_ge ((Nat.mul_le_mul hg k).trans_eq he.symm)
  have ha := lifted_outer_bank hn le_rfl hpr hg hu hv
  have hb := matched_divisor_price hN hpr hg hu hv (he.symm.trans_lt hh)
  rw [← he] at ha hb
  have ht : (↑N.factorial:ℚ)*packedSum N u + (↑N.factorial:ℚ)*N*matchedLow N D x <
      taperedDebit N N.factorial x := by
    unfold liftedRest matchedDue at hdue
    have hm := Nat.cast_nonneg (α:=ℚ) N.factorial
    linarith only [hdue,mul_le_mul_of_nonneg_left ha hm,mul_le_mul_of_nonneg_left hb hm]
  have hc : (sharpFrontierSources N x).card ≤ 1 := by
    by_contra! k
    have hp' := packed_physical hu hv hl (packed_outer_source hpr hg he.symm hu) k
    exact ht.not_ge ((le_abs_self _).trans (hp'.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (matched_low_pos _ _ _)))))
  have hs := (matched_one (hu.trans_le hv) hd hl hh ⟨p,hp,hg⟩ hc).resolve_left
    (not_le_of_gt ((le_add_of_nonneg_left (mul_nonneg (by positivity)
      (packed_sum_pos _ _))).trans_lt ht))
  refine ⟨hs,lt_of_not_ge ?_⟩
  intro hk
  have hm := Finset.mem_filter.mp hs.1
  have hq : slotTerminal N (liftedCut N) x :=
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.2.pos,hk⟩,hm.2⟩,hs.2⟩
  exact (h.trans_le (matched_receipt N D x).2).ne
    (lifted_terminal_zero (hu.trans_le hv) (lifted_cut_range hn).1 hl hh hq).symm


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
