module

public import CubeBandMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
theorem cube_band_window (N L H : ℕ) {a b D : ℕ} (hab : a ≤ b) (hD : D ≤ N) :
    (∑ x ∈ Finset.Ioc L (L+H),terminalPrice N (2^b) x) -
      (∑ x ∈ Finset.Ioc L (L+H),terminalPrice N (2^a) x) ≤
    ∑ p ∈ cubeBand a b, (collarClearCount L H p D:ℚ) * slotCenter N p := by
  let X := Finset.Ioc L (L+H)
  let hits (p x : ℕ) := slotTerminal N (2^b) x ∧ x.minFac = p
  let _ : ∀ p x, Decidable (hits p x) := fun p x => by unfold hits; infer_instance
  let g (p x : ℕ) := if hits p x then slotCenter N p else 0
  have hrow (x : ℕ) : terminalPrice N (2^b) x - terminalPrice N (2^a) x =
      ∑ p ∈ cubeBand a b,g p x := by
    unfold terminalPrice
    by_cases h : slotTerminal N (2^b) x
    · rw [ite_eq_left h]
      by_cases hx : x.minFac ∈ rungPrimes (2^a)
      · rw [ite_eq_left (show slotTerminal N (2^a) x from ⟨hx,h.2⟩),sub_self]
        symm
        exact Finset.sum_eq_zero (fun p hp => by
          have ht : x.minFac ≠ p := fun he => (Finset.mem_sdiff.mp hp).2 (he ▸ hx)
          simp [g,hits,ht])
      · have hp : x.minFac ∈ cubeBand a b := Finset.mem_sdiff.mpr ⟨h.1,hx⟩
        have he : ¬slotTerminal N (2^a) x := fun h' => hx h'.1
        rw [ite_eq_right he,sub_zero,Finset.sum_eq_single_of_mem x.minFac hp
          (fun p _ h' => by simp [g,hits,h'.symm])]
        simp [g,hits,h]
    have hn : ¬slotTerminal N (2^a) x := fun h' => h ⟨cube_bank_nested hab h'.1,h'.2⟩
    simp [h,hn,g,hits]
  rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl (fun x _ => hrow x),Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hh {x : ℕ} (h : x ∈ X.filter (hits p)) :
      p ∣ x ∧ N < x/p ∧ (x/p).Prime := by
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp h
    rw [← hb]
    exact ⟨Nat.minFac_dvd _,ha.2⟩
  have hc : (X.filter (hits p)).card ≤ collarClearCount L H p D := by
    unfold collarClearCount sieveCoprimeCount
    refine Finset.card_le_card_of_injOn (fun x => x/p) ?_ ?_
    · intro x h
      obtain ⟨hd,h1,h2⟩ := hh h
      have h3 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hp'.pos).mpr (by rw [Nat.div_mul_cancel hd]; exact h3.1),
         Nat.div_le_div_right h3.2⟩,?_⟩
      intro t htm hdiv
      have he := Finset.mem_filter.mp htm
      have heq := (h2.eq_one_or_self_of_dvd _ hdiv).resolve_left he.2.ne_one
      exact h1.not_ge (heq ▸ ((Finset.mem_Icc.mp he.1).2.trans hD) : x/p ≤ N)
    · intro x hx y hy he
      change x/p=y/p at he
      rw [← Nat.div_mul_cancel (hh hx).1,← Nat.div_mul_cancel (hh hy).1,he]
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (slot_center_nonneg _ hp'.pos)



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
