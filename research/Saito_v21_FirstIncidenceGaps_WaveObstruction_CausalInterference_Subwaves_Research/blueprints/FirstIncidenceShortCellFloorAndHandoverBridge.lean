import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run39A.FirstIncidence

open ExactFlickerTheorem.LimitsAndBounds
open MaxNextPrimeGapInjectivity MaxPrimeGapGenerator

theorem short_cell_first_owner_floor
    {W Q lo : ℕ} (s : Finset ℕ)
    (hodd : ∀ x ∈ s, x % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x)
    (hrough : ∀ x ∈ s, Q ≤ LPFownershipRules.lpfOf x)
    (hw : ∀ x ∈ s, lo ≤ x ∧ x < lo+2*Q) :
    Set.InjOn LPFownershipRules.lpfOf (↑s : Set ℕ) ∧
    s.card ≤ (s.image LPFownershipRules.lpfOf).card :=
  rough_odd_composite_lpf_injOn_short_cell (W_s := W) s hodd hrough hw

theorem short_cell_cofactor_floor
    {Q lo p g x y a b : ℕ}
    (hx : x % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x)
    (hy : y % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite y)
    (ha : a = LPFownershipRules.lpfOf x) (hb : b = LPFownershipRules.lpfOf y)
    (hd : b ∣ y) (ho : b % 2 = 1) (hQ : Q ≤ a) (hlt : a < b)
    (hxc : lo ≤ x ∧ x < lo+2*Q) (hyc : lo ≤ y ∧ y < lo+2*Q)
    (hcap : y ≤ p+g) :
    y/b+2 ≤ x/a ∧ b*b ≤ p+g :=
  rough_cell_antitone_cofactor_spacing_and_upper_floor hx hy ha hd ho hQ hlt hxc hyc hcap hb

theorem future_capacity_required_of_closed_cell {Q lo hi : ℕ}
    (hempty : ((Finset.Icc lo hi).filter (fun p => p % 2 = 1 ∧ Nat.Prime p)).card = 0) :
    (smallRootSurvivorSetRQ Q lo hi).card ≤ rawFutureStrikeBudgetTQ Q lo hi := by
  have h := rq_minus_tq_certifies_prime_survivors (Q := Q) (lo := lo) (hi := hi)
  rw [hempty] at h
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero h)

theorem owner_square_fits_activation {x : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite x) :
    LPFownershipRules.lpfOf x * LPFownershipRules.lpfOf x ≤ x := by
  obtain ⟨_,h,_⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc
  exact (Nat.mul_le_mul_left _ h).trans (LPFownershipRules.lpfOf_mul_lpfCofactor x).le

theorem square_floor_pushes_left_endpoint {A p g q : ℕ}
    (hq : q*q ≤ p+g) (hA : g ≤ q*q) (hmin : A ≤ q*q-g) : A ≤ p := by
  have h := Nat.sub_add_cancel hA
  linarith

theorem earlier_bank_suffices_before_square {P x : ℕ}
    (hx : x < P*P) (hc : CompositeKnowledgeRules.IsProperComposite x) :
    LPFownershipRules.lpfOf x < P := by
  by_contra! h
  have hsq := Nat.mul_le_mul h h
  exact (not_lt_of_ge (hsq.trans (owner_square_fits_activation hc))) hx

end Saito.Run39A.FirstIncidence
