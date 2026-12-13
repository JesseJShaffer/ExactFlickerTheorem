module

public import SquarefreeLaneClocks
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

@[expose] public section

/-- A fixed quotient t identifies at most one address, even when the
square base is allowed to be composite. -/
def laneQuotientFiber (N A X Y t : ℕ) : Finset ℕ :=
  (Finset.range (2*Y)).filter fun i =>
    A*i+X ∈ (Finset.range (N+1)).image (fun p => p^2*t)

def laneHighCover (N A X Y : ℕ) : Finset ℕ :=
  (Finset.range (A^2/6)).biUnion fun j => laneQuotientFiber N A X Y (6*j+X%6)

theorem lane_high_cap {N A X Y : ℕ} (hA : 1 ≤ A)
    (hrow : ∀ i < 2*Y, N^2 < A*i+X ∧ A*i+X ≤ N^2+2*N) :
    (laneHighCover N A X Y).card ≤ A^2/6 := by
  have hf (d : ℕ) : (laneQuotientFiber N A X Y d).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp hp
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
    obtain ⟨q,_,he'⟩ := Finset.mem_image.mp hq
    have hx := hrow i (Finset.mem_range.mp hi)
    have hy := hrow j (Finset.mem_range.mp hj)
    rw [← he] at hx
    rw [← he'] at hy
    have hd : 1 ≤ d := by
      by_contra h
      have h0 : d = 0 := Nat.eq_zero_of_not_pos h
      rw [h0, mul_zero] at hx
      exact Nat.not_lt_zero _ hx.1
    have hpq := shell_fixed_cofactor_square_unique hd hx hy
    rw [hpq] at he
    exact Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel (he.symm.trans he'))
  unfold laneHighCover
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => hf (6*j+X%6))).trans_eq
    (by simp))

theorem lane_high_mem {N A X Y p i : ℕ} (h6 : 6 ∣ A) (hy : 6 ≤ Y)
    (hcut : N+1 ≤ A*(Y+1)) (hi : i < 2*Y)
    (hx : N^2 < A*i+X ∧ A*i+X ≤ N^2+2*N)
    (hp : p.Prime) (hl : Y < p) (hd : p*p ∣ A*i+X) :
    i ∈ laneHighCover N A X Y := by
  obtain ⟨d,he⟩ := hd
  have hpos : 0 < A*i+X := lt_of_le_of_lt (Nat.zero_le _) hx.1
  have hpp := Nat.le_of_dvd hpos (show p*p ∣ A*i+X from ⟨d,he⟩)
  have hpN : p < N+1 := by
    by_contra h
    have hge := Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt h)
    nlinarith [hx.2]
  have hdA : d < A^2 := by
    by_contra h
    have hab : N+1 ≤ A*p := hcut.trans (Nat.mul_le_mul_left A hl)
    have hhi := Nat.mul_le_mul_left (p*p) (Nat.le_of_not_gt h)
    nlinarith [Nat.mul_le_mul hab hab, hx.2]
  have hpc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr fun h =>
    (lt_of_le_of_lt hy hl).not_ge (Nat.le_of_dvd (by norm_num : 0 < 6) h)
  have hmod : (p*p)%6=1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 6 ∣ 24),mod24_exclusive_one_square_lock p hpc]
  have hres : d%6 = X%6 := by
    have h1 : (A*i+X)%6 = X%6 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (h6.trans (dvd_mul_right _ _)),zero_add,
          Nat.mod_mod]
    rw [he,Nat.mul_mod, hmod, one_mul, Nat.mod_mod] at h1
    exact h1
  have h6sq : 6 ∣ A^2 := by rw [pow_two]; exact h6.trans (dvd_mul_right _ _)
  have hj : d/6 < A^2/6 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6), Nat.div_mul_cancel h6sq]
    exact hdA
  refine Finset.mem_biUnion.mpr ⟨d/6, Finset.mem_range.mpr hj,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr hpN,?_⟩⟩⟩
  rw [← hres, Nat.div_add_mod, pow_two, he]

/-- The first Y is the integer quotient N/A. A single unfrozen head
label may repeat. All the other head squares must already be excluded. -/
def laneDepthCondition (A X p₀ : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ A → p ∣ X →
    (p = p₀ ∧ ¬ p*p ∣ A) ∨ (p*p ∣ A ∧ ¬ p*p ∣ X)

def squarefreeLane (A X Y : ℕ) : Finset ℕ :=
  (Finset.range (2*Y)).filter fun i => Squarefree (A*i+X)

private theorem lane_cover {N A X Y p₀ : ℕ} (h6 : 6 ∣ A) (hy : 6 ≤ Y)
    (hcut : N+1 ≤ A*(Y+1)) (hhead : laneDepthCondition A X p₀)
    (hrow : ∀ i < 2*Y, N^2 < A*i+X ∧ A*i+X ≤ N^2+2*N) :
    Finset.range (2*Y) ⊆ squarefreeLane A X Y ∪
      (laneAnchorRepeats A X Y p₀ ∪ (laneMiddleUnion A X Y ∪ laneHighCover N A X Y)) := by
  intro i hi
  have hlt := Finset.mem_range.mp hi
  by_cases hs : Squarefree (A*i+X)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs⟩)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  apply Finset.mem_union_right
  by_cases ha : p ∣ A
  · have hx := (Nat.dvd_add_right (ha.trans (dvd_mul_right A i))).mp
      ((dvd_mul_right p p).trans hd)
    rcases hhead p hp ha hx with ⟨rfl,hn⟩|⟨h₂,hn⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hd,hn⟩)
    · exact False.elim (hn ((Nat.dvd_add_right (h₂.trans (dvd_mul_right A i))).mp hd))
  · apply Finset.mem_union_right
    rcases le_or_gt p Y with h|h
    · exact Finset.mem_union_left _ (lane_middle_cover hp ha h6 h hlt hd)
    · exact Finset.mem_union_right _ (lane_high_mem h6 hy hcut hlt (hrow i hlt) hp h hd)

/-- An explicit bound on all repeated sources in a physical lane.
The first term keeps the actual early clock, so a unit lane saves Y. -/
theorem squarefree_lane_ledger {N A X Y p₀ : ℕ} (h6 : 6 ∣ A) (hA : 1 ≤ A) (hy : 6 ≤ Y)
    (hcut : N+1 ≤ A*(Y+1)) (hhead : laneDepthCondition A X p₀)
    (hrow : ∀ i < 2*Y, N^2 < A*i+X ∧ A*i+X ≤ N^2+2*N) :
    15*Y ≤ 12*(squarefreeLane A X Y).card +
      12*(laneAnchorRepeats A X Y p₀).card + 2*A^2 := by
  have hc := Finset.card_le_card (lane_cover h6 hy hcut hhead hrow)
  rw [Finset.card_range] at hc
  have hf := hc.trans (Finset.card_union_le _ _)
  have hm := Finset.card_union_le (laneMiddleUnion A X Y) (laneHighCover N A X Y)
  have hh := Finset.card_union_le (laneAnchorRepeats A X Y p₀)
    (laneMiddleUnion A X Y ∪ laneHighCover N A X Y)
  linarith [lane_middle_union_cap A X Y,lane_high_cap hA hrow,Nat.div_mul_le_self (A^2) 6]

theorem lane_placement {N A r : ℕ} (hA : 1 ≤ A) (hc : A^3 ≤ N)
    (_hr : 1 ≤ r) (hra : r ≤ A) :
    let t := (N^2-r)/A+1
    let X := A*t+r
    N^2 < X ∧ X ≤ N^2+A ∧
      ∀ i < 2*(N/A), N^2 < A*i+X ∧ A*i+X ≤ N^2+2*N := by
  intro t X
  have hAN : A ≤ N := (Nat.le_self_pow (by norm_num : 3 ≠ 0) A).trans hc
  have hle : r ≤ N^2 := hra.trans (hAN.trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) N))
  have hsub := Nat.sub_add_cancel hle
  have hl : N^2 < X := by
    unfold X t
    linarith [Nat.lt_mul_div_succ (N^2-r) hA]
  have hu : X ≤ N^2+A := by
    unfold X t
    nlinarith [Nat.mul_div_le (N^2-r) A]
  refine ⟨hl,hu,fun i hi => ⟨hl.trans_le (Nat.le_add_left _ _),?_⟩⟩
  have hi' : i+1 ≤ 2*(N/A) := hi
  nlinarith [Nat.mul_le_mul_left A hi',Nat.mul_div_le N A]

theorem lane_depth_shift {A r p₀ : ℕ} (h : laneDepthCondition A r p₀) (t : ℕ) :
    laneDepthCondition A (A*t+r) p₀ := by
  intro p hp ha hx
  rcases h p hp ha ((Nat.dvd_add_right (ha.trans (dvd_mul_right A t))).mp hx) with h'|⟨h₂,hn⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h₂,fun hd => hn ((Nat.dvd_add_right (h₂.trans (dvd_mul_right A t))).mp hd)⟩

/-- Every eligible residue has a positive squarefree supply from the
cubic horizon onward. The representative of the zero slot may be A. -/
theorem squarefree_lane_cubic {N A r p₀ : ℕ} (h6 : 6 ∣ A) (hA : 1 ≤ A) (hc : A^3 ≤ N)
    (hr : 1 ≤ r) (hra : r ≤ A) (hhead : laneDepthCondition A r p₀) :
    let X := A*((N^2-r)/A+1)+r
    N/A ≤ 12*(squarefreeLane A X (N/A)).card := by
  intro X
  have hy : A^2 ≤ N/A := (Nat.le_div_iff_mul_le hA).mpr (by rwa [← pow_succ])
  have hA6 := Nat.le_of_dvd hA h6
  have hY : 6 ≤ N/A := by nlinarith
  have h := squarefree_lane_ledger h6 hA hY (Nat.lt_mul_div_succ N hA)
    (lane_depth_shift hhead _) (lane_placement hA hc hr hra).2.2
  change 15*(N/A) ≤ 12*(squarefreeLane A X (N/A)).card +
    12*(laneAnchorRepeats A X (N/A) p₀).card + 2*A^2 at h
  linarith [lane_anchor_repeat_cap A X (N/A) p₀]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
