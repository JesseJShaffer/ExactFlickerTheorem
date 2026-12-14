module

public import InsidePivotColumns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- The sole divisor interval on the labels outside the two pivots. -/
def pivotBand (T : Finset ℕ) (p r N : ℕ) : ℚ :=
  shadowDivisorWeight T fun d => if p*d ≤ N ∧ N < p*r*d then 1 else 0

theorem pivot_band_difference (T : Finset ℕ) {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (N : ℕ) :
    pivotBand T p r N =
      fullShadowLow T (N/p) - fullShadowLow T (N/(p*r)) := by
  unfold pivotBand fullShadowLow shadowDivisorWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Nat.le_div_iff_mul_le hp,Nat.le_div_iff_mul_le (Nat.mul_pos hp hr),
    mul_comm _ p,mul_comm _ (p*r)]
  let d := ∏ v ∈ t, v
  have ht : p*d ≤ p*r*d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right p hr)
  by_cases h : p*d ≤ N
  · by_cases he : p*r*d ≤ N
    · simp [d] at h he
      simp [h,he]
    · have ht' := lt_of_not_ge he
      simp [d] at h ht'
      simp [h,ht',ht'.not_ge]
  · have hn := not_le.mpr ((lt_of_not_ge h).trans_le ht)
    simp [d] at h hn
    simp [h.not_ge,hn.not_ge]

theorem pivot_band_first {S : Finset ℕ} {p r : ℕ} (N : ℕ)
    (hr : r ∈ S.erase p) (hp0 : 0 < p) (hr0 : 0 < r) :
    pivotBand ((S.erase p).erase r) p r N = fullShadowLow (S.erase p) (N/p) := by
  rw [pivot_band_difference _ hp0 hr0,inside_pivot_step (N/p) hr hr0,Nat.div_div_eq_div_mul]

/-- Every retained rank uses the first interval twice or cancels.
The formula includes the joint quotient when the pivots have short product. -/
theorem pivot_band_complete {S : Finset ℕ} {p r N : ℕ} (J : ℕ)
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hp0 : 0 < p) (hr0 : 0 < r)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    insideRead N J S = (if S.card < 2*J ∧ Odd S.card then
      2 * pivotBand ((S.erase p).erase r) p r N else 0) := by
  have hs : S.Nonempty := ⟨p,hp⟩
  have he : (S.erase p).Nonempty := ⟨r,hr⟩
  have hk : 1 < S.card := by
    rw [← Finset.card_erase_add_one hp]
    exact Nat.succ_lt_succ (Finset.card_pos.mpr he)
  rw [inside_rank_projection J hs hl hu,pivot_band_first N hr hp0 hr0]
  rcases Nat.even_or_odd S.card with hv|ho
  · simp [even_full_shadow_square_midpoint hs hv hl hu, Nat.not_odd_iff_even.mpr hv]
  have ht : Even (S.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    obtain ⟨j,hj⟩ := ho
    rw [hj,Nat.add_sub_cancel]
    exact even_two_mul j
  have hf := odd_full_shadow_midpoint_peel hp he ht hl hu
  have hq := inside_pivot_step N hp hp0
  by_cases hh : S.card < 2*J
  · rw [insideTarget,ite_eq_left ⟨hk,hh⟩,ite_eq_left ⟨hh,ho⟩,mul_one]
    linarith only [hf,hq]
  · simp [insideTarget,hh]

/-- Both ports cancel without computing the rank if the joint modulus is long. -/
theorem pivot_long_pair {S : Finset ℕ} {p r N : ℕ}
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hp0 : 0 < p) (hr0 : 0 < r)
    (hs : ((S.erase p).erase r).Nonempty) (hv : ∀ v ∈ S, 0 < v)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1))
    (hc : N < p*r) :
    -fullShadowLow S N =
      fullShadowLow (S.erase p) (N/p) + fullShadowLow (S.erase r) (N/r) := by
  have hz : fullShadowLow ((S.erase p).erase r) (N/(p*r)) = 0 := by
    unfold fullShadowLow shadowDivisorWeight
    rw [Nat.div_eq_of_lt hc]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hp' : 0 < ∏ v ∈ t, v :=
      Finset.prod_pos fun v hv' => hv v (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase ((Finset.mem_powerset.mp ht) hv')))
    simp only [ite_eq_right hp'.not_ge,mul_zero]
  have hb := inside_two_pivot_read hp hr hp0 hr0 hs hl hu
  simpa only [hz,mul_zero,add_zero] using hb

theorem pivot_band_mirror {N p r d e : ℕ} (hrp : r ≤ p)
    (hl : N*N < (p*d)*(r*e)) (hu : (p*d)*(r*e) < (N+1)*(N+1))
    (ha : p*d ≤ N) (hb : N < p*r*d) :
    d < e ∧ e ≤ N ∧ r*d ≤ N ∧ N < r*e ∧ N < p*e ∧ d*d < d*e := by
  have hn : N < r*e := lt_of_not_ge fun h => hl.not_ge (Nat.mul_le_mul ha h)
  have hs : r*d ≤ N := (Nat.mul_le_mul_right _ hrp).trans ha
  have hd : d < e := lt_of_not_ge fun h => hn.not_ge ((Nat.mul_le_mul_left _ h).trans hs)
  have he : e ≤ N := by
    by_contra! hg
    exact hu.not_ge ((Nat.mul_le_mul hb hg).trans_eq (by ring))
  have hp : 0 < d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hb
    exact hb.not_ge (Nat.zero_le _)
  exact ⟨hd,he,hs,hn,hn.trans_le (Nat.mul_le_mul_right e hrp),Nat.mul_lt_mul_of_pos_left hd hp⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
