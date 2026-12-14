module

public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbachRowCutoffAnd4WOverlapBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
open scoped BigOperators
@[expose] public section

/-- A priori schedule, independent of destination labels and adaptive row-mask search. -/
def rowCutoff (E a q cU : ℕ) : ℕ :=
  min (Nat.sqrt (E - a)) (cU + Nat.sqrt ((E - a) / q))

theorem rowCutoff_le_horizon (E a q cU : ℕ) :
    rowCutoff E a q cU ≤ Nat.sqrt (E - a) := by
  exact min_le_left _ _

theorem rowCutoff_ge_base (E a q cU : ℕ)
    (hc : cU ≤ Nat.sqrt (E - a)) : cU ≤ rowCutoff E a q cU := by
  exact le_min hc (Nat.le_add_right _ _)

/-- The established native head capacity, lifted exactly four times. -/
theorem four_tile_head_capacity (H : Finset ℕ) (W : ℕ) (hW : 0 < W) :
    ((Finset.range (4 * W)).filter
      (fun x => ∀ h ∈ H, Nat.Coprime (x + h) W)).card =
        4 * (multiOffsetSurvMod H W).card :=
  card_multiOffsetSurv_lifted H 4 W hW

/-- Conditional clipped head lower bound: full tiles and certified boundary supply. -/
theorem clipped_overlap_receiver (head debit credit : ℕ)
    (h : credit + debit ≤ head) : credit ≤ head - debit := by
  exact Nat.le_sub_of_add_le h

/-- Each cross-arm owner pair credits a disjoint intersection. -/
theorem selected_rows_credit (V Lidx Uidx : Finset ℕ)
    (Ls Us : ℕ → Finset ℕ) (edges : Finset (ℕ × ℕ))
    (hL : ∀ p ∈ Lidx, ∀ q ∈ Lidx, p ≠ q → Disjoint (Ls p) (Ls q))
    (hU : ∀ p ∈ Uidx, ∀ q ∈ Uidx, p ≠ q → Disjoint (Us p) (Us q))
    (he : ∀ e ∈ edges, e.1 ∈ Lidx ∧ e.2 ∈ Uidx) :
    (∑ e ∈ edges, (V ∩ Ls e.1 ∩ Us e.2).card) ≤
      ((V ∩ Lidx.biUnion Ls) ∩ (V ∩ Uidx.biUnion Us)).card :=
  markedTwoArmFirstOwner_overlap_credit V Lidx Uidx Ls Us edges hL hU he

/-- Positive balance avoids premature natural subtraction. -/
theorem positive_row_credit (F L U P C credit : ℕ)
    (balance : P + L + U = F + C) (hc : credit ≤ C) :
    F + credit ≤ P + L + U := by linarith

theorem strict_row_credit (F L U P C credit : ℕ)
    (balance : P + L + U = F + C) (hc : credit ≤ C)
    (surplus : L + U < F + credit) : 0 < P := by linarith

/-- Affine transport of the two signed mirror phases. -/
theorem mirror_affine (E A δ a j : ℤ) :
    (j * A + δ + a) + (E - (j * A + δ + a)) = E := by ring

/-- Simultaneous Pven frame intersection, retaining both arm labels. -/
theorem bilateral_frame_blocked (S : Finset ℕ) (L U : ℕ → Set ℕ)
    (j : ℕ) :
    (∀ a ∈ S, j ∈ L a ∪ U a) ↔
      (∀ a ∈ S, j ∈ L a ∨ j ∈ U a) := by rfl

/-- A selected live offset contradicts total bilateral obstruction. -/
theorem selected_live_offset (S : Finset ℕ) (L U : ℕ → Set ℕ)
    (j a : ℕ) (ha : a ∈ S) (hL : j ∉ L a) (hU : j ∉ U a) :
    ¬ (∀ b ∈ S, j ∈ L b ∪ U b) := by
  intro h
  exact (h a ha).elim hL hU

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbachRowCutoffAnd4WOverlapBridge
