import UnitStrikeStep
import WaveStageMass
import DualRead
import Goldbach.Research.JhObstruction.JhBoard
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n t m c r : ℕ}

def ClearLabel (n c r : ℕ) : Prop :=
  0 < r ∧ r.Coprime (genPrimorial n) ∧
    ∀ i ∈ cap2SetSelbergSupport n c, r.Coprime i

noncomputable def unitColumn (n t c r : ℕ) :=
  ∑ x ∈ board (genPrimorial n) t 2 with r ∣ x, laneSquare n c x

noncomputable def uniformSupply (n c : ℕ) : ℚ :=
  2*((genPrimorial n).totient:ℚ)/totalG (cap2SetSelbergSupport n c) idQ

noncomputable def unitRemainder (n t c r : ℕ) :=
  let W := genPrimorial n
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ cap2LcmImage D, lambda2Weight D m * strikeError W (t*W-1) ((t+2)*W-1) (r*m)

theorem clear_product (hr : ClearLabel n c r)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    0 < m ∧ r.Coprime m ∧ (r*m).Coprime (genPrimorial n) := by
  obtain ⟨⟨i,k⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hi,hk⟩ := mem_product.mp h
  have h0 := Nat.lcm_pos (show 0 < i from (mem_Icc.mp (mem_filter.mp hi).1).1)
    (show 0 < k from (mem_Icc.mp (mem_filter.mp hk).1).1)
  have hd : i.lcm k ∣ i*k := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hu := (mem_filter.mp (wave_support_pulse hi).1).2
  have hv := (mem_filter.mp (wave_support_pulse hk).1).2
  exact ⟨h0,((hr.2.2 _ hi).mul_right (hr.2.2 _ hk)).of_dvd_right hd,
    hr.2.1.mul_left ((hu.mul_left hv).of_dvd_left hd)⟩

theorem unit_column_cells (ht : 1 ≤ t) (hr : ClearLabel n c r)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    let W := genPrimorial n
    ((board W t 2).filter (r ∣ ·)).filter (m ∣ ·) =
      unitStrikes W (t*W-1) ((t+2)*W-1) (r*m) := by
  intro W
  have hw : 0 < W := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have hs := Nat.mul_pos ht hw
  have hu := Nat.mul_pos (show 0 < t+2 by linarith) hw
  have hc := (clear_product hr hm).2.1
  ext x
  have es := Nat.sub_add_cancel (show 1 ≤ t*W from hs)
  have eu := Nat.sub_add_cancel (show 1 ≤ (t+2)*W from hu)
  have hl : t*W-1 < x ↔ t*W ≤ x := by exact ⟨fun h => by linarith,fun h => by linarith⟩
  have hh : x ≤ (t+2)*W-1 ↔ x < (t+2)*W := by exact ⟨fun h => by linarith,fun h => by linarith⟩
  have he : r*m ∣ x ↔ r ∣ x ∧ m ∣ x :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
     fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [mem_filter,board,spanW,mem_Ico,unitStrikes,ExactSpecies.SignedRSC_CarrierBridge.powerStrikeInterval,
    mem_Ioc,he,hl,hh]
  tauto

theorem unit_column_read (ht : 1 ≤ t) (hr : ClearLabel n c r) :
    let D := cap2SetSelbergSupport n c
    let W := genPrimorial n
    unitColumn n t c r =
      ∑ m ∈ cap2LcmImage D, lambda2Weight D m *
        ((unitStrikes W (t*W-1) ((t+2)*W-1) (r*m)).card:ℚ) := by
  intro D W
  let S := (board W t 2).filter (r ∣ ·)
  have h := lcm_expansion D (best D idQ) S id
  have he := lambda2_group D (fun m => ((S.filter (m ∣ ·)).card:ℚ))
  refine (h.trans he.symm).trans ?_
  exact sum_congr rfl fun _ hm => by rw [show S.filter _ = _ from unit_column_cells ht hr hm]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
