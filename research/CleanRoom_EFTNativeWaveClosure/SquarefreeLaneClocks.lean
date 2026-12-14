module

public import JointPowerRelease

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open FlickerWaveform.PrimeFlicker_Definitions

@[expose] public section

/-- The unfrozen repeat on the single allowed anchor label. -/
def laneAnchorRepeats (A X Y p : ℕ) : Finset ℕ :=
  (Finset.range (2*Y)).filter fun i => p*p ∣ A*i+X ∧ ¬ p*p ∣ A

/-- Two adjacent positions cannot both lift at this label. -/
theorem lane_anchor_repeat_cap (A X Y p : ℕ) : (laneAnchorRepeats A X Y p).card ≤ Y := by
  let S := laneAnchorRepeats A X Y p
  have sep (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (h : i/2=j/2) : j ≤ i := by
    by_contra h'
    have he : j = i+1 := by
      have ha := Nat.mod_lt i (by norm_num : 0 < 2)
      have hb := Nat.mod_lt j (by norm_num : 0 < 2)
      have hiq := Nat.div_add_mod i 2
      rw [h] at hiq
      linarith [Nat.div_add_mod j 2, Nat.le_of_lt_succ hb, Nat.zero_le (i % 2)]
    have hd := (Finset.mem_filter.mp hj).2.1
    rw [he,show A*(i+1)+X=A*i+X+A by ring] at hd
    exact (Finset.mem_filter.mp hi).2.2 ((Nat.dvd_add_right (Finset.mem_filter.mp hi).2.1).mp hd)
  have hcard : S.card ≤ (Finset.range Y).card := by
    refine Finset.card_le_card_of_injOn (fun i => i/2) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2),mul_comm]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    · exact fun i hi j hj h => le_antisymm (sep j i hj hi h.symm) (sep i j hi hj h)
  exact hcard.trans_eq (Finset.card_range Y)

/-- All off-anchor prime-square hits in one clipped lane. -/
def laneMiddleHits (A X Y p : ℕ) : Finset ℕ :=
  if p.Prime ∧ ¬ p ∣ A then
    (Finset.range (2*Y)).filter fun i => p*p ∣ A*i+X
  else ∅

theorem lane_middle_clock {A p : ℕ} (hp : p.Prime) (ha : ¬ p ∣ A) (X Y : ℕ) :
    (laneMiddleHits A X Y p).card = shiftedClockCountNat A (p*p) 0 (2*Y) (X : ℤ) := by
  rw [laneMiddleHits,ite_eq_left (And.intro hp ha),
    (shiftedClockCountNat_eq_intFloor_and_card (X : ℤ) (Nat.mul_pos hp.pos hp.pos)).2,
    zero_add,Nat.Ico_zero_eq_range]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  exact_mod_cast (Iff.rfl : p*p ∣ A*i+X ↔ p*p ∣ A*i+X)

theorem lane_middle_count (A X Y p : ℕ) (hpos : 0 < p) :
    ((laneMiddleHits A X Y p).card : ℚ) ≤ 1 + (2*Y : ℚ)/(p*p) := by
  by_cases h : p.Prime ∧ ¬ p ∣ A
  · have hc : A.gcd (p*p) = 1 := by
      rw [← pow_two]
      exact ((h.1.coprime_iff_not_dvd.mpr h.2).pow_left 2).symm
    have ht : clockPeriod A (p*p) = p*p := by rw [clockPeriod,hc,Nat.div_one]
    have hb : (laneMiddleHits A X Y p).card * (p*p) ≤ 2*Y+p*p := by
      rw [lane_middle_clock h.1 h.2]
      unfold shiftedClockCountNat
      simp only [hc,ht,Nat.cast_one,one_dvd,ite_true,zero_add]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        ((Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    have hb' : ((laneMiddleHits A X Y p).card : ℚ) * (p*p) ≤ 2*Y+p*p := by exact_mod_cast hb
    have hh : (0 : ℚ) < p*p := by positivity
    rw [← sub_le_iff_le_add',le_div_iff₀ hh]
    linarith
  · rw [laneMiddleHits,ite_eq_right h,Finset.card_empty,Nat.cast_zero]
    positivity

def laneMiddleUnion (A X Y : ℕ) : Finset ℕ :=
  (Finset.range (Y/2)).biUnion (fun i => laneMiddleHits A X Y (2*i+5))

/-- Summing all possible odd clocks from five upward by a telescoping
rational majorant costs at most three quarters of Y on the 2Y copies. -/
theorem lane_middle_union_cap (A X Y : ℕ) :
    4*(laneMiddleUnion A X Y).card ≤ 3*Y := by
  let T := fun i : ℕ => (Y : ℚ)/(2*(i+2))
  have localCap (i : ℕ) :
      ((laneMiddleHits A X Y (2*i+5)).card : ℚ) ≤ 1 + (T i - T (i+1)) := by
    apply (lane_middle_count A X Y (2*i+5) (by positivity)).trans
    apply add_le_add_right
    unfold T
    push_cast
    field_simp
    nlinarith
  have hu : (laneMiddleUnion A X Y).card ≤
      ∑ i ∈ Finset.range (Y/2), (laneMiddleHits A X Y (2*i+5)).card := Finset.card_biUnion_le
  have hc : ((laneMiddleUnion A X Y).card : ℚ) ≤
      ∑ i ∈ Finset.range (Y/2), (1+(T i-T (i+1))) := by
    apply le_trans _ (Finset.sum_le_sum fun i _ => localCap i)
    exact_mod_cast hu
  rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hc
  have h0 : T 0 = (Y : ℚ)/4 := by norm_num [T]
  have ht : 0 ≤ T (Y/2) := by unfold T; positivity
  have hy : ((Y/2 : ℕ) : ℚ)*2 ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y 2
  have hs : 4*((laneMiddleUnion A X Y).card : ℚ) ≤ 3*Y := by linarith
  exact_mod_cast hs

theorem lane_middle_cover {p A : ℕ} (hp : p.Prime) (ha : ¬ p ∣ A)
    (h6 : 6 ∣ A) {i X Y : ℕ} (hy : p ≤ Y) (hi : i < 2*Y) (hd : p*p ∣ A*i+X) :
    i ∈ laneMiddleUnion A X Y := by
  have h2 : p ≠ 2 := by rintro rfl; exact ha ((by norm_num : 2 ∣ 6).trans h6)
  have h3 : p ≠ 3 := by rintro rfl; exact ha ((by norm_num : 3 ∣ 6).trans h6)
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two h2
  have hge : 2 ≤ j := by
    by_contra h
    rcases Nat.eq_zero_or_pos j with he | he
    · linarith [hp.two_le]
    · exact h3 (by linarith)
  have he : 2*(j-2)+5 = p := by linarith [Nat.sub_add_cancel hge]
  have hj' : j-2 < Y/2 := by
    have hr := Nat.mod_lt Y (by norm_num : 0 < 2)
    linarith [Nat.div_add_mod Y 2]
  refine Finset.mem_biUnion.mpr ⟨j-2,Finset.mem_range.mpr hj',?_⟩
  rw [he,laneMiddleHits,ite_eq_left (And.intro hp ha)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hd⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
