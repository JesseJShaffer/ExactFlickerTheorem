module

public import UnliftedPairPromotion
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
  (bonfPoly bonfPoly_even_nonneg_and_ge_ind bonfPoly_odd_le_ind)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_eq lifted_remainder_eq)

/-- Half-degree and head labels on each band. The quotient's
actual hits determine its rank. -/
def bandRank (v : ℕ) (A : Finset ℕ) : ℕ := (A.filter (fun p => p ∣ v)).card

def bandClear (v : ℕ) : List (ℕ × Finset ℕ) → ℤ
  | [] => 1
  | (_,A) :: xs => (if bandRank v A = 0 then 1 else 0) * bandClear v xs

/-- The first component is the lower polynomial. Use the higher
odd order on just one band at a time. -/
def bandBracket (v : ℕ) : List (ℕ × Finset ℕ) → ℤ × ℤ
  | [] => (1,1)
  | (j,A) :: xs =>
    let r := bandRank v A
    let U := bonfPoly (2*j) r
    let L := bonfPoly (2*j+1) r
    let T := bandBracket v xs
    (U*T.1-(U-L)*T.2,U*T.2)

theorem partial_band_bracket (v : ℕ) (bands : List (ℕ × Finset ℕ)) :
    (bandBracket v bands).1 ≤ bandClear v bands ∧ 0 ≤ bandClear v bands ∧
    bandClear v bands ≤ (bandBracket v bands).2 := by
  induction bands with
  | nil => simp [bandBracket, bandClear]
  | cons item xs ih =>
    obtain ⟨j,A⟩ := item
    have hu := bonfPoly_even_nonneg_and_ge_ind j (bandRank v A)
    have hl := bonfPoly_odd_le_ind j (bandRank v A)
    have hz : (0:ℤ) ≤ if bandRank v A = 0 then 1 else 0 := by split <;> norm_num
    have h₁ := mul_le_mul_of_nonneg_left ih.1 hu.1
    have h₂ := mul_le_mul_of_nonneg_left ih.2.2 (sub_nonneg.mpr (hl.trans hu.2))
    have h₃ := mul_le_mul_of_nonneg_right hl ih.2.1
    simp only [bandBracket,bandClear]
    exact ⟨by linarith only [h₁,h₂,h₃],mul_nonneg hz ih.2.1,
      mul_le_mul hu.2 ih.2.2 ih.2.1 hu.1⟩

theorem partial_band_signed (v : ℕ) (bands : List (ℕ × Finset ℕ)) (w : ℤ) :
    w * (if 0 ≤ w then (bandBracket v bands).1 else (bandBracket v bands).2) ≤
      w * bandClear v bands := by
  obtain ⟨h,_,h'⟩ := partial_band_bracket v bands
  split
  next hw => exact mul_le_mul_of_nonneg_left h hw
  next hw => exact mul_le_mul_of_nonpos_left h' (le_of_not_ge hw)

/-- Exact scaled tangent remainder on a hyperbola block.
Multiplying by all denominators leaves an integer identity. -/
theorem head_quotient_tangent (X n s : ℕ) :
    X*n*n + s*X*(n+s) = X*n*(n+s) + X*s*s := by ring

theorem head_slope_spacing {X n : ℕ} (h : 1 ≤ n) :
    X*n ≤ X*((n+1)*(n+1)-n*n) := by
  exact Nat.mul_le_mul_left _ (by
    have hh : n*n ≤ (n+1)*(n+1) := by nlinarith
    linarith [Nat.sub_add_cancel hh])

/-- A two-axis mask modifies both coordinates of the quotient.
Its inverse reading gives the exact number of physical slots. -/
theorem band_two_axis_quotient {X d e n : ℕ} (hd : 0 < d) (he : 0 < e) (hn : 0 < n) :
    X/(d*e*n) = ((X/d)/e)/n ∧
      X%(d*e*n) = X%d + d*((X/d)%e + e*(((X/d)/e)%n)) := by
  rw [show d*e*n = (n*e)*d by ring, lifted_quotient_eq _ _ _ hd (Nat.mul_pos hn he),
    lifted_remainder_eq _ _ _ hd (Nat.mul_pos hn he),
    lifted_quotient_eq _ _ _ he hn,lifted_remainder_eq _ _ _ he hn]
  exact ⟨rfl,rfl⟩

/-- Split a future-column price at the actual first head label
of each promoted row. The sign of a removed term is retained. -/
def futureHeadRow (N C q y : ℕ) (S : Finset ℕ) : ℤ :=
  let T := S.filter (fun p => q ≤ p)
  if ∀ p ∈ S, y < p then 1 - (T.card : ℤ) + ((unliftedEdges N C q T).card : ℤ) else 0

def headOwnerLoss (N C q y : ℕ) (S : Finset ℕ) (p : ℕ) : ℤ :=
  if y < p ∧ p < q ∧ (∀ t ∈ S, p ≤ t) then futureHeadRow N C q y S else 0

theorem partial_head_first_owner {N C q y : ℕ} (hy : y < q) (S : Finset ℕ) :
    futureHeadRow N C q y S = unliftedPrice N C q S +
      ∑ p ∈ S, headOwnerLoss N C q y S p := by
  by_cases hq : ∀ p ∈ S, q ≤ p
  · have h : ∀ p ∈ S, y < p := fun p hp => hy.trans_le (hq p hp)
    have he : S.filter (fun p => q ≤ p) = S := Finset.filter_eq_self.mpr hq
    have hz : ∑ p ∈ S, headOwnerLoss N C q y S p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp [headOwnerLoss,(hq p hp).not_gt]
    simp only [unliftedPrice,futureHeadRow,ite_eq_left hq,ite_eq_left h,he,hz,add_zero]
  · unfold unliftedPrice
    rw [ite_eq_right hq,zero_add]
    by_cases hy' : ∀ p ∈ S, y < p
    · obtain ⟨p,hp,hp'⟩ := not_forall.mp hq |>.imp fun p h => by simpa using h
      have hs : S.Nonempty := ⟨p,hp⟩
      let a := S.min' hs
      have ha : a ∈ S := S.min'_mem hs
      have hmin : ∀ t ∈ S, a ≤ t := fun t ht => S.min'_le t ht
      have hlt : a < q := (hmin p hp).trans_lt (by simpa using hp')
      rw [Finset.sum_eq_single_of_mem a ha]
      · rw [headOwnerLoss,ite_eq_left (show y < a ∧ a < q ∧ (∀ t ∈ S, a ≤ t)
          from ⟨hy' _ ha,hlt,hmin⟩)]
      · intro t ht hne
        unfold headOwnerLoss
        split
        next ht' => exact (hne (Nat.le_antisymm (ht'.2.2 _ ha) (hmin _ ht))).elim
        next => rfl
    · have he : futureHeadRow N C q y S = 0 := by simp [futureHeadRow,hy']
      rw [he]
      exact (Finset.sum_eq_zero fun p _ => by simp [headOwnerLoss,he]).symm

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
