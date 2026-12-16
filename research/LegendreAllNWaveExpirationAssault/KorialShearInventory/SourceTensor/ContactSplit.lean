import SourceWindow
import SignedPolarity
import UnitProjectionRead
import UnitProjectionBound
import UnitStrikeStep
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open Park01Legendre942
variable {p : ℕ}

def contactCard (n t p : ℕ) := ((board (genPrimorial n) t 2).filter (p ∣ ·)).card

def innerLabels (n t : ℕ) := (windowLabels n t).filter (· ≤ (scanY n 2)^2)

def outerContacts (n t : ℕ) :=
  ∑ p ∈ windowLabels n t with (scanY n 2)^2 < p, contactCard n t p

def innerRate (n : ℕ) :=
  ∑ p ∈ Ioc (scanY n 2) ((scanY n 2)^2) with p.Prime, 1/(p:ℚ)

theorem source_split (ht : t ∈ freshGaps n 2) :
    (sourceSum n t:ℚ) + 2*((genPrimorial n).totient:ℚ) =
      (∑ p ∈ innerLabels n t, (contactCard n t p:ℚ)) + outerContacts n t := by
  let W := genPrimorial n
  have hw : 0 < genPrimorial n := lt_of_lt_of_le Nat.two_pos (genPrimorial_two_le _)
  have hf : (∑ p ∈ innerLabels n t, contactCard n t p) + outerContacts n t =
      ∑ p ∈ windowLabels n t, contactCard n t p := by
    rw [innerLabels,outerContacts,← sum_filter_add_sum_filter_not (windowLabels n t)
      (· ≤ (scanY n 2)^2) (contactCard n t)]
    simp
  rw [← Nat.cast_sum,← Nat.cast_add,hf]
  have he : ∑ p ∈ windowLabels n t, contactCard n t p =
      ∑ x ∈ board W t 2, (afterBank n x).card := by
    simp only [contactCard,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sources_on_window ht hx,card_filter]
  rw [he,sourceSum]
  simp only [sourceDigit,Int.cast_sum,Int.cast_sub,Int.cast_natCast,W,
    Nat.cast_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,board_card hw,Nat.cast_mul,
    Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,mul_one,sub_add_cancel]

theorem contact_period (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hp : p ∈ windowLabels n t) :
    |(contactCard n t p:ℚ)-2*(genPrimorial n).totient*(1/(p:ℚ))| ≤ (2:ℚ)^(n+1) := by
  let W := genPrimorial n
  have h1 : 1 ∈ cap2SetSelbergSupport n 1 := by simp [cap2SetSelbergSupport]
  have hm : 1 ∈ cap2LcmImage (cap2SetSelbergSupport n 1) :=
    mem_image.mpr ⟨(1,1),mem_product.mpr ⟨h1,h1⟩,rfl⟩
  have hr := window_clear hn hp 1
  have ha := (mem_Icc.mp (mem_filter.mp ht).1).1
  have he := unit_column_cells ha hr hm
  have h := unit_strike_value ha hr hm
  dsimp only at he h
  simp only [one_dvd,filter_true,mul_one] at he
  simp only [mul_one,Nat.cast_one,div_one] at h
  have hl : t*W-1 ≤ (t+2)*W-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_add_right t 2)) 1
  rw [contactCard,he,h,mul_one_div,add_sub_cancel_left]
  exact strike_error_generated n hl hr.1 hr.2.1

theorem inner_label_subset (n t : ℕ) :
    innerLabels n t ⊆ (Ioc (scanY n 2) ((scanY n 2)^2)).filter Nat.Prime := by
  intro p hp
  obtain ⟨hp,hu⟩ := mem_filter.mp hp
  obtain ⟨hl,pp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Icc.mp hl).1,hu⟩,pp⟩

theorem inner_contact_upper (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) :
    (∑ p ∈ innerLabels n t, (contactCard n t p : ℚ)) ≤
      2*(genPrimorial n).totient*innerRate n + (2:ℚ)^(n+1)*(scanY n 2:ℚ)^2 := by
  have ha := inner_label_subset n t
  have hc : (innerLabels n t).card ≤ (scanY n 2)^2 :=
    (card_le_card (ha.trans (filter_subset _ _))).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
  refine (sum_le_sum (fun p hp => sub_le_iff_le_add'.mp
    (abs_le.mp (contact_period hn ht (mem_filter.mp hp).1)).2)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ ((2:ℚ)^(n+1))]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
