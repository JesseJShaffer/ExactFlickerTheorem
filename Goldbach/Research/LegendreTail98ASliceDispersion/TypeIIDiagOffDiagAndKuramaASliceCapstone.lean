import Goldbach.Research.LegendreTail98ASliceDispersion.Cap2ASlicePartitionAndPureRatCS
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhOwners
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhM6Split
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreTail98ASliceDispersion

open Finset FirstWave Park01Legendre942 GoldbachO1GreedyDualOffDiag
open LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

def aSliceTerm (n t : ℕ) (D : Finset ℕ) (a m : ℕ) : ℚ :=
  lambda2Weight D m * cap2ASliceErrOne n t a m

def diagAt (n t : ℕ) (D : Finset ℕ) (a : ℕ) :=
  ∑ m ∈ cap2LcmImage D, (aSliceTerm n t D a m)^2

/-- Both orientations of every distinct modulus pair occur. Keep the signs. -/
def offAt (n t : ℕ) (D : Finset ℕ) (a : ℕ) :=
  ∑ m ∈ cap2LcmImage D, ∑ k ∈ (cap2LcmImage D).erase m,
    aSliceTerm n t D a m * aSliceTerm n t D a k

def aSliceDiag (n t : ℕ) (D : Finset ℕ) := ∑ a ∈ activeAShell n t, diagAt n t D a
def aSliceOffDiag (n t : ℕ) (D : Finset ℕ) := ∑ a ∈ activeAShell n t, offAt n t D a

def aSliceWeightedDiag (n t : ℕ) (D : Finset ℕ) :=
  ∑ a ∈ activeAShell n t, diagAt n t D a / (cap2ASliceCard n t a : ℚ)

def aSliceWeightedOffDiag (n t : ℕ) (D : Finset ℕ) :=
  ∑ a ∈ activeAShell n t, offAt n t D a / (cap2ASliceCard n t a : ℚ)

theorem aSlice_expand_at (n t : ℕ) (D : Finset ℕ) (a : ℕ) :
    cap2ASliceErr n t D a ^ 2 = diagAt n t D a + offAt n t D a := by
  change (∑ m ∈ cap2LcmImage D, aSliceTerm n t D a m)^2 = _
  rw [sq,sum_mul_sum,diagAt,offAt,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [sq,add_comm]
  exact (sum_erase_add _ (fun k => aSliceTerm n t D a m * aSliceTerm n t D a k) hm).symm

theorem aSlice_sq_eq_diag_add_offDiag (n t : ℕ) (D : Finset ℕ) :
    ∑ a ∈ activeAShell n t, (cap2ASliceErr n t D a)^2 =
      aSliceDiag n t D + aSliceOffDiag n t D := by
  simp only [aSlice_expand_at, sum_add_distrib, aSliceDiag, aSliceOffDiag]

theorem aSlice_weighted_sq_eq_diag_add_offDiag (n t : ℕ) (D : Finset ℕ) :
    ∑ a ∈ activeAShell n t, (cap2ASliceErr n t D a)^2 / (cap2ASliceCard n t a : ℚ) =
      aSliceWeightedDiag n t D + aSliceWeightedOffDiag n t D := by
  simp only [aSlice_expand_at, add_div, sum_add_distrib, aSliceWeightedDiag, aSliceWeightedOffDiag]

theorem signed_balance {S H B P C F : ℕ} (a : S + H = P + B) (b : P + C = F) :
    (S : ℤ) - B = (F : ℤ) - ((C : ℤ) + H) := by
  have e : (S : ℤ) + H = (P : ℤ) + B := by exact_mod_cast a
  have f : (P : ℤ) + C = F := by exact_mod_cast b
  linarith only [e,f]

theorem headSupply_sub_headBill_eq_two_totient_sub_shadow_add_spill {W t z y n : ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hc : (t+2)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    (headSupply W t 2 q z : ℤ) - headBill W t 2 q z y =
      ↑(2*W.totient) - (↑(shadow (board W t 2)).card + (headSpill W t 2 q z y : ℤ)) := by
  have hW : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  exact signed_balance (cofactor_head_balance (h := 2) hw ht hc hy)
    (blockPure_add_composites_eq_two_totient hW ht)

theorem headSupply_sub_splitBill_eq_two_totient_sub_shadow_add_spill {W t z y n : ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hc : (t+2)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    (headSupply W t 2 q z : ℤ) - splitBill W t 2 q z y =
      ↑(2*W.totient) - (↑(shadow (board W t 2)).card + (wideSpill W t 2 q z y : ℤ)) := by
  have hW : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  exact signed_balance (split_balance (h := 2) hw ht hc hy)
    (blockPure_add_composites_eq_two_totient hW ht)

def aSliceDispersionSq (n t : ℕ) (D : Finset ℕ) :=
  (cap2Card n t : ℚ) * (aSliceWeightedDiag n t D + aSliceWeightedOffDiag n t D)

theorem coherent_sq_le_dispersion (n t : ℕ) (D : Finset ℕ) :
    cap2CoherentErr n t D ^ 2 ≤ aSliceDispersionSq n t D := by
  rw [aSliceDispersionSq, ← aSlice_weighted_sq_eq_diag_add_offDiag]
  exact cap2CoherentErr_sq_le_aSlice_weighted_cs n t D

theorem coherent_le_of_dispersion {n t : ℕ} {D : Finset ℕ} {B : ℚ}
    (hb : 0 ≤ B) (h : aSliceDispersionSq n t D ≤ B^2) :
    cap2CoherentErr n t D ≤ B := by
  have hsq := (coherent_sq_le_dispersion n t D).trans h
  nlinarith only [hsq,hb]

/-- A single support and a rational budget on each actual dual trough. -/
def ASliceDispersionBudget (n : ℕ) : Prop :=
  ∀ t ∈ freshGaps n 2, dualTrough n t →
    ∃ (cut : ℕ) (B : ℚ), 1 ≤ cut ∧ 0 ≤ B ∧
      let D := cap2SetSelbergSupport n cut
      aSliceDispersionSq n t D ≤ B^2 ∧
      mainMass n t D + B < (blockPure (genPrimorial n) t 2 : ℚ)

theorem cap2_trough_budget_of_aSlice_dispersion_sq {n : ℕ}
    (h : ASliceDispersionBudget n) : Cap2TroughBudget n := by
  intro t ht hm
  obtain ⟨c,B,hc,hb,hd,hp⟩ := h t ht hm
  exact ⟨c,hc,lt_of_le_of_lt (add_le_add le_rfl (coherent_le_of_dispersion hb hd)) hp⟩

/-- Eliminate the existential rational B without losing any strict slack. -/
theorem rational_budget_iff (A P S : ℚ) (hs : 0 ≤ S) :
    (∃ B : ℚ, 0 ≤ B ∧ S ≤ B^2 ∧ A+B < P) ↔ A < P ∧ S < (P-A)^2 := by
  constructor
  · rintro ⟨B,hb,he,hp⟩
    have h : B < P-A := by linarith only [hp]
    exact ⟨by linarith only [h,hb],lt_of_le_of_lt he ((sq_lt_sq₀ hb (hb.trans h.le)).mpr h)⟩
  · rintro ⟨ha,h⟩
    have hd : 0 < P-A := sub_pos.mpr ha
    have hd' : 0 < 2*(P-A) := mul_pos (by norm_num) hd
    refine ⟨(S+(P-A)^2)/(2*(P-A)),div_nonneg (add_nonneg hs (sq_nonneg _)) hd'.le,?_,?_⟩
    · rw [div_pow,le_div_iff₀ (pow_pos hd' 2)]
      linarith only [sq_nonneg (S-(P-A)^2)]
    · have e : (S+(P-A)^2)/(2*(P-A)) < P-A :=
        (div_lt_iff₀ hd').mpr (by linarith only [h])
      linarith only [e]

/-- Exact signed allowance for the ordered unequal-modulus sum. The gap
    must first be positive. No division by the row count is needed. -/
def signedCrossRoom (n t : ℕ) (D : Finset ℕ) : Prop :=
  let P := (blockPure (genPrimorial n) t 2 : ℚ)
  let M := mainMass n t D
  let A := (cap2Card n t : ℚ)
  M < P ∧ A * aSliceWeightedOffDiag n t D <
    (P-M)^2 - A * aSliceWeightedDiag n t D

theorem signedCrossRoom_iff (n t : ℕ) (D : Finset ℕ) :
    signedCrossRoom n t D ↔ ∃ B : ℚ, 0 ≤ B ∧ aSliceDispersionSq n t D ≤ B^2 ∧
      mainMass n t D + B < (blockPure (genPrimorial n) t 2 : ℚ) := by
  have h := (sq_nonneg _).trans (coherent_sq_le_dispersion n t D)
  rw [rational_budget_iff _ _ _ h]
  dsimp only [signedCrossRoom, aSliceDispersionSq]
  rw [lt_sub_iff_add_lt',mul_add]

theorem aSlice_budget_iff_signed_cross_room (n : ℕ) :
    ASliceDispersionBudget n ↔ ∀ t ∈ freshGaps n 2, dualTrough n t →
      ∃ c : ℕ, 1 ≤ c ∧ signedCrossRoom n t (cap2SetSelbergSupport n c) := by
  constructor
  · intro h t ht hm
    obtain ⟨c,B,hc,hb,he⟩ := h t ht hm
    exact ⟨c,hc,(signedCrossRoom_iff _ _ _).mpr ⟨B,hb,he⟩⟩
  · intro h t ht hm
    obtain ⟨c,hc,hs⟩ := h t ht hm
    obtain ⟨B,hb,he⟩ := (signedCrossRoom_iff _ _ _).mp hs
    exact ⟨c,B,hc,hb,he⟩

theorem kurama_tail98_aSlice_dispersion_capstone
    (remaining : Tail99BlockPureFloor 3 ∧ ∀ n : ℕ, 4 ≤ n → ASliceDispersionBudget n) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply legendre_v347b_selberg_relay_capstone
  intro n hn
  rcases hn.eq_or_lt with rfl|h
  · exact cap2_budget_from_both (by norm_num : 2 ≤ 3) tail98_stage_three remaining.1
  · exact cap2_trough_budget_of_aSlice_dispersion_sq (remaining.2 n h)

/-- Also support the sealed two-tail interface with its original all-cuts test. -/
theorem kurama_all_cuts_via_aSlice
    (remaining : (∀ n : ℕ, 4 ≤ n → ∀ t ∈ freshGaps n 2, dualTrough n t →
      ∀ c ∈ Icc 1 (scanY n 2), let D := cap2SetSelbergSupport n c
      aSliceDispersionSq n t D ≤ (mainMass n t D)^2) ∧
      (∀ n : ℕ, 3 ≤ n → Tail99BlockPureFloor n)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  refine kurama_remaining_after_three ⟨?_,remaining.2⟩
  intro n hn t ht hm c hc
  dsimp only
  rw [← cap2_signed_split]
  have hg := totalG_pos (cap2Set_quadSupport n c (mem_Icc.mp hc).1)
  exact coherent_le_of_dispersion (div_nonneg (Nat.cast_nonneg _) hg.le)
    (remaining.1 n hn t ht hm c hc)

end
end ExactFlickerTheorem.Research.LegendreTail98ASliceDispersion
