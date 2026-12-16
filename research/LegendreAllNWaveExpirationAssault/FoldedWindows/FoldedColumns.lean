import ScaledReflection
import NewtonFold
import FoldRays
import WindowRead
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x m e d r : ℕ} {S : Finset ℕ} {α : Type} [DecidableEq α]

/-- At any modulus m, retain precisely the quotients in the specified cell.
The carrier is selected independently of the pulse calculation. -/
def clippedQuotients (N m : ℕ) (S : Finset ℕ) :=
  (Ioc (N*N/m) ((N*N+2*N)/m)).filter fun u => m*u ∈ S

def foldColumnMass (N r : ℕ) (S : Finset ℕ) :=
  ∑ e ∈ foldScales r, ∑ d ∈ Ioc 0 (N/e), (clippedQuotients N (e^2*d) S).card

def foldReading (N r : ℕ) (S : Finset ℕ) (label : ℕ → α) :=
  ∑ a ∈ S.image label, foldColumnMass N r (S.filter fun x => label x = a) % 2

theorem clipped_quotient_card (hs : S ⊆ shellSet N) (hm : 0 < m) :
    (clippedQuotients N m S).card = (S.filter (m ∣ ·)).card := by
  refine card_bij' (fun u _ => m*u) (fun x _ => x/m) ?_ ?_
    (fun u _ => Nat.mul_div_cancel_left u hm)
    (fun x hx => Nat.mul_div_cancel' (mem_filter.mp hx).2)
  · exact fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).2,dvd_mul_right ..⟩
  intro x hx
  obtain ⟨hi,hd⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (hs hi)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [Nat.div_mul_cancel hd]; exact hl),Nat.div_le_div_right hu⟩,
    by rwa [Nat.mul_div_cancel' hd]⟩

theorem scale_column_swap (hs : S ⊆ shellSet N) (he : 0 < e) :
    (∑ d ∈ Ioc 0 (N/e), (clippedQuotients N (e^2*d) S).card) =
    ∑ x ∈ S, (scaledMarks N x e).card := by
  have hd (d : ℕ) (hd : d ∈ Ioc 0 (N/e)) :
      (clippedQuotients N (e^2*d) S).card =
      ∑ x ∈ S, if d ∈ scaledMarks N x e then 1 else 0 := by
    rw [clipped_quotient_card hs (Nat.mul_pos (pow_pos he _) (mem_Ioc.mp hd).1),
      sum_boole,Nat.cast_id]
    apply congrArg card
    exact filter_congr fun x hx => by
      rw [scaled_marks_iff (hs hx) he]
      simp only [(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2,true_and]
  rw [sum_congr rfl hd,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (filter_mem_eq_inter .. |>.trans <|
    inter_eq_right.mpr (filter_subset ..))

theorem fold_column_swap (hs : S ⊆ shellSet N) (r : ℕ) :
    foldColumnMass N r S = ∑ x ∈ S, foldPulse N r x := by
  unfold foldColumnMass foldPulse
  rw [sum_comm (s:=S)]
  exact sum_congr rfl fun _ h => scale_column_swap hs (mem_Icc.mp (mem_filter.mp h).1).1

theorem fold_reading_le (hs : S ⊆ shellSet N) (r : ℕ) (label : ℕ → α) :
    foldReading N r S label ≤ (S ∩ litRows N r).card := by
  let f : ℕ → ℕ := fun x => if x ∈ litRows N r then 1 else 0
  calc
    _ ≤ ∑ a ∈ S.image label, ∑ x ∈ S with label x = a, f x := by
      apply sum_le_sum
      intro a _
      rw [fold_column_swap ((filter_subset ..).trans hs)]
      refine (add_mark_bits _ _ f ?_).le.trans (Nat.mod_le ..)
      intro x hx
      have hi := hs (mem_filter.mp hx).1
      rcases Nat.mod_two_eq_zero_or_one (foldPulse N r x) with h|h
      · simp [f,litRows,hi,h]
      · simp [f,litRows,hi,h]
    _ = ∑ x ∈ S, f x := sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) f
    _ = _ := by simp only [f,sum_boole,Nat.cast_id,filter_mem_eq_inter]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
