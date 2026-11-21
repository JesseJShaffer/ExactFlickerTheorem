import Goldbach.Research.PairedContinuation.OverlapCredit
import Mathlib.Tactic.NormNum.Prime

/-! Overlap credit beyond the verified consecutive prefix. The carrier lists
physical addresses in tile 2869 of width 2310 on lane 1 modulo 30. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

def tile2869 : Finset ℕ :=
  {6627391, 6627571, 6627661, 6627781, 6627871, 6627991, 6628051, 6628381,
   6628441, 6628651, 6628681, 6629281, 6629431, 6629551, 6629671}

theorem tile2869_addresses :
    ∀ a ∈ tile2869, a / 2310 = 2869 ∧ a % 30 = 1 ∧ a ∈ Finset.Icc 2 (13286660 / 2) := by
  intro a ha
  simp only [tile2869, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst a <;> norm_num

set_option maxRecDepth 65536 in
theorem tile2869_charges : tile2869.card = 15 ∧ (lowerCharges tile2869).card = 8 ∧
    (upperCharges 13286660 tile2869).card = 7 := by
  norm_num [tile2869, lowerCharges, upperCharges, Finset.filter_insert, Finset.filter_singleton]

/-- The smaller frame reads 9349 + 9391 at 18740. Its lower factor places
the overlap at 6628441, inside the prescribed physical carrier. -/
theorem tile2869_lift : 6628441 ∈ liftedRows 2310 13286660 709 tile2869 := by
  have h : 9349 ∈ frameWinners 2310 (13286660 / 709) :=
    (mem_frameWinners (by norm_num : 0 < 2310)).mpr (by norm_num)
  exact Finset.mem_image.mpr ⟨9349,
    Finset.mem_filter.mpr ⟨h, by norm_num, by norm_num [tile2869]⟩, by norm_num⟩

/-- Fifteen positions and fifteen side charges. The single scaled smaller
pair certifies a positive receiver count without choosing a winning row. -/
theorem tile2869_goldbach : (tile2869 ∩ frameWinners 2310 13286660).Nonempty ∧
    Nonempty (GoldbachPrimePair 13286660) := by
  apply goldbach_of_lifted_credit (by norm_num) tile2869 {709}
    (fun _ ha => (tile2869_addresses _ ha).2.2)
  · intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    norm_num
  · have hpos : 0 < (liftedRows 2310 13286660 709 tile2869).card :=
      Finset.card_pos.mpr ⟨_, tile2869_lift⟩
    obtain ⟨hc, hl, hu⟩ := tile2869_charges
    rw [Finset.sum_singleton, hc, hl, hu]
    lia

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
