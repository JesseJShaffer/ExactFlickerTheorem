import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhCapacity
import Goldbach.Research.JhObstruction.JhOwners
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhM6Trough
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure

open LegendreHeadCapAndAdaptiveGeode LegendreCubeLPFGeode
open Finset FirstWave Park01Legendre942 LegendreQuadMajorantAndSqfreeDepth
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

theorem blockPure_add_composites_eq_two_totient {W t : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) :
    blockPure W t 2 + (shadow (board W t 2)).card = 2 * W.totient := by
  have hp : 0 < W := Nat.lt_of_lt_of_le (by norm_num) hw
  rw [← prime_fiber_count hp,lane_balance hw ht (Finset.Subset.refl _), board_card hp]

theorem blockPure_prime_set {W t : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) :
    primeLanes (board W t 2) =
      (Ico (t*W) ((t+2)*W)).filter (fun x => x.Prime ∧ W < x) := by
  ext x
  constructor
  · intro h
    have hb : x ∈ board W t 2 := (mem_filter.mp h).1
    obtain ⟨hle,hx⟩ := board_lower hw ht hb
    have hp := ((prime_lane_mem hx).mp h).2
    refine mem_filter.mpr ⟨(mem_filter.mp hb).1,hp,lt_of_le_of_ne hle ?_⟩
    exact fun he => (hp.coprime_iff_not_dvd.mp (mem_filter.mp hb).2) (he ▸ dvd_refl x)
  · intro h
    obtain ⟨hi,hp,hl⟩ := mem_filter.mp h
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge
      (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num) hw) hd))
    exact (prime_lane_mem hp.two_le).mpr ⟨mem_filter.mpr ⟨hi,hc⟩,hp⟩

/-- Stage zero has ruler 2. Only its first positive wave loses a prime at the left edge. -/
theorem blockPure_eq_prime_count_Ico {n t : ℕ} (ht : 1 ≤ t) (hstart : 1 ≤ n ∨ 1 < t) :
    blockPure (genPrimorial n) t 2 =
      ((Ico (t * genPrimorial n) ((t+2) * genPrimorial n)).filter Nat.Prime).card := by
  have hw := genPrimorial_two_le n
  have hp : 0 < genPrimorial n := Nat.lt_of_lt_of_le (by norm_num) hw
  rw [← prime_fiber_count hp,blockPure_prime_set hw ht]
  apply congrArg Finset.card
  refine filter_congr fun x hx => ⟨And.left,fun h => ⟨h,?_⟩⟩
  have hl := (mem_Ico.mp hx).1
  rcases hstart with hn|hs
  · have he : genPrimorial n ≤ x := (by simpa using Nat.mul_le_mul_right (genPrimorial n) ht :
      genPrimorial n ≤ t * genPrimorial n).trans hl
    refine lt_of_le_of_ne he fun heq => ?_
    rw [← heq] at h
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hn).elim
    | succ i =>
      rw [genPrimorial_succ] at h
      exact Nat.not_prime_mul (genPrimeAt_prime _).ne_one (Nat.ne_of_gt (genPrimorial_two_le i)) h
  · simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hs hp).trans_le hl

theorem first_ruler_left_edge :
    blockPure (genPrimorial 0) 1 2 + 1 =
      ((Ico (1 * genPrimorial 0) ((1+2) * genPrimorial 0)).filter Nat.Prime).card := by
  let S := (Ico (1*2) ((1+2)*2)).filter Nat.Prime
  have h : 2 ∈ S := mem_filter.mpr ⟨mem_Ico.mpr (by norm_num),Nat.prime_two⟩
  have he : primeLanes (board 2 1 2) = S.erase 2 := by
    rw [blockPure_prime_set le_rfl le_rfl]
    ext x
    simp only [S,mem_erase,mem_filter,mem_Ico,one_mul]
    constructor
    · rintro ⟨hi,hp,hx⟩
      exact ⟨hx.ne',hi,hp⟩
    · rintro ⟨hx,hi,hp⟩
      exact ⟨hi,hp,lt_of_le_of_ne hi.1 hx.symm⟩
  rw [genPrimorial_zero,← prime_fiber_count (by norm_num : 0 < 2),he]
  exact card_erase_add_one h

def dualTrough (n t : ℕ) : Prop :=
  marginTrough (freshGaps n 2) (fun i => blockPure (genPrimorial n) i 2) (spill4 n 2) t

def mainMass (n t : ℕ) (D : Finset ℕ) : ℚ := (cap2Card n t : ℚ) / totalG D idQ

/-- A one-sided dispersion test. The right side has no prime count. -/
def Tail98DispersionBound (n : ℕ) : Prop :=
  ∀ t ∈ freshGaps n 2, dualTrough n t →
    ∀ c ∈ Icc 1 (scanY n 2),
      let D := cap2SetSelbergSupport n c
      cap2SmallLcmErr n t D + cap2LargeLcmErr n t D ≤ mainMass n t D

/-- Below 38, a nonunit support element cannot even reach the square
of its first eligible prime. -/
theorem three_support_prime {c p : ℕ} (hc : c ≤ scanY 3 2)
    (hp : p ∈ cap2SetSelbergSupport 3 c) (hne : p ≠ 1) :
    p.Prime ∧ genPrimeAt 3 < p ∧ p ≤ scanY 3 2 := by
  obtain ⟨hi,_,hall⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hf := (hall p.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hne,Nat.minFac_dvd _,Nat.ne_of_gt hl⟩)).1
  have hb := hu.trans hc
  have hg : genPrimeAt 3 = 7 := rfl
  have hmin : genPrimeAt 3 < p := hf.trans_le (Nat.le_of_dvd hl (Nat.minFac_dvd p))
  refine ⟨?_,hmin,hb⟩
  by_contra h
  rw [head_stage_3.2] at hb
  rw [hg] at hf
  nlinarith only [hb,hf,Nat.minFac_sq_le_self hl h]

theorem three_totalG_le_two {c : ℕ} (hc : c ∈ Icc 1 (scanY 3 2)) :
    totalG (cap2SetSelbergSupport 3 c) idQ ≤ 2 := by
  obtain ⟨hpos,hc⟩ := mem_Icc.mp hc
  let D := cap2SetSelbergSupport 3 c
  have hs := cap2Set_quadSupport 3 c hpos
  have hb (p : ℕ) (hp : p ∈ D.erase 1) :
      p.Prime ∧ p ∈ ({11,13,17,19,23,29,31,37} : Finset ℕ) ∧ 11 ≤ p := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hh,hl,hu⟩ := three_support_prime hc hp hne
    rw [head_stage_3.2] at hu
    change 7 < p at hl
    refine ⟨hh,?_⟩
    interval_cases p <;> norm_num at *
  have hk : (D.erase 1).card ≤ 8 :=
    (card_le_card (show D.erase 1 ⊆ ({11,13,17,19,23,29,31,37} : Finset ℕ)
      from fun p hp => (hb p hp).2.1)).trans (by norm_num)
  have h : (∑ p ∈ D.erase 1, 1 / kernelG idQ p) ≤ ∑ _p ∈ D.erase 1, (1/10 : ℚ) := by
    refine sum_le_sum fun p hp => ?_
    rw [kernelG_id_eq_totient,Nat.totient_prime (hb p hp).1]
    have hlo : (10 : ℚ) ≤ ((p-1 : ℕ) : ℚ) := by
      exact_mod_cast (show 10 ≤ p - 1 from Nat.le_sub_of_add_le (hb p hp).2.2)
    exact one_div_le_one_div_of_le (by norm_num) hlo
  rw [sum_const,nsmul_eq_mul] at h
  unfold totalG
  rw [← sum_erase_add _ _ hs.unit,kernelG_id_eq_totient,Nat.totient_one,Nat.cast_one]
  have hc' : ((D.erase 1).card : ℚ) ≤ 8 := by exact_mod_cast hk
  change (∑ p ∈ D.erase 1, 1 / kernelG idQ p) + 1/1 ≤ 2
  linarith only [h,hc']

theorem three_row_square {c b : ℕ} (hc : c ∈ Icc 1 (scanY 3 2))
    (hr : midBankOmega (genPrimeAt 3) (scanY 3 2) b ≤ 2) :
    let D := cap2SetSelbergSupport 3 c
    (scanWeight D (best D idQ) b)^2 ≤ 1 := by
  intro D
  obtain ⟨hpos,hc⟩ := mem_Icc.mp hc
  have hs := cap2Set_quadSupport 3 c hpos
  let S := (D.filter (· ∣ b)).erase 1
  have sub : S ⊆ (((Ioc (genPrimeAt 3) (scanY 3 2)).filter Nat.Prime).filter (· ∣ b)) := by
    intro p hp
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    obtain ⟨hd,hb⟩ := mem_filter.mp hmem
    obtain ⟨hprim,hint⟩ := three_support_prime hc hd hne
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hint,hprim⟩,hb⟩
  have hcard : S.card ≤ 2 := (card_le_card sub).trans hr
  have he : scanWeight D (best D idQ) b = (∑ p ∈ S, best D idQ p) + 1 := by
    unfold scanWeight
    rw [← sum_erase_add _ _ (mem_filter.mpr ⟨hs.unit,one_dvd b⟩),best_unit hs]
  have hh : (∑ p ∈ S, best D idQ p) ≤ 0 := by
    refine sum_nonpos fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hd := (mem_filter.mp hmem).1
    exact (best_at_prime_neg hs (three_support_prime hc hd hne).1 hd).le
  have hl : (∑ _p ∈ S, (-1 : ℚ)) ≤ ∑ p ∈ S, best D idQ p :=
    sum_le_sum fun _ hp => (abs_le.mp
      (best_abs_le_one hs (mem_filter.mp (mem_erase.mp hp).2).1)).1
  rw [sum_const,nsmul_eq_mul] at hl
  have hk : (S.card : ℚ) ≤ 2 := by exact_mod_cast hcard
  rw [he]
  nlinarith only [hk,hl,hh]

theorem bound_projected_rows {n t c : ℕ}
    (h : ∀ v ∈ cap2Rows n t, midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 ≤ 2)
    (hs : ∀ b, midBankOmega (genPrimeAt n) (scanY n 2) b ≤ 2 →
      let D := cap2SetSelbergSupport n c
      (scanWeight D (best D idQ) b)^2 ≤ 1) :
    let D := cap2SetSelbergSupport n c
    cap2Form n t D (best D idQ) ≤ (cap2Card n t : ℚ) := by
  intro D
  rw [← cap2_projection]
  calc
    _ ≤ ∑ _v ∈ cap2Rows n t, (1 : ℚ) := sum_le_sum fun v hv => hs v.2.2 (h v hv)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,cap2Card]

/-- All fresh starts, even away from troughs. No numerical replay enters here. -/
theorem three_dispersion_all {t c : ℕ} (ht : t ∈ freshGaps 3 2)
    (hc : c ∈ Icc 1 (scanY 3 2)) :
    let D := cap2SetSelbergSupport 3 c
    cap2SmallLcmErr 3 t D + cap2LargeLcmErr 3 t D ≤ mainMass 3 t D := by
  intro D
  have hs := cap2Set_quadSupport 3 c (mem_Icc.mp hc).1
  have hr := generated_mid_rank_le 3 2 (by norm_num)
    (by rw [head_stage_3.2]; exact Nat.le_of_ble_eq_true rfl) t ht
  have hf : cap2Form 3 t D (best D idQ) ≤ (cap2Card 3 t : ℚ) := by
    exact bound_projected_rows (n := 3) (t := t) (c := c) hr (fun _ => three_row_square hc)
  have hg := totalG_pos hs
  have h : (cap2Card 3 t : ℚ) ≤ 2 * mainMass 3 t D := by
    rw [mainMass,← mul_div_assoc,le_div_iff₀ hg,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (three_totalG_le_two hc) (Nat.cast_nonneg _)
  rw [selberg_cap2set_main_plus_err_decomp _ _ hs,cap2_signed_split] at hf
  change mainMass 3 t D + (cap2SmallLcmErr 3 t D + cap2LargeLcmErr 3 t D) ≤ _ at hf
  linarith only [h,hf]

theorem tail98_stage_three : Tail98DispersionBound 3 :=
  fun _ ht _ _ hc => three_dispersion_all ht hc

/-- Use the least of the dispersion, collision and physical certificates. -/
def errorBudget (n t : ℕ) (D : Finset ℕ) : ℚ :=
  min (mainMass n t D) (min (cap2GroupedTri n t D)
    (cap2SmallLcmErr n t D + largeLcmUpper n t D))

def Tail99BlockPureFloor (n : ℕ) : Prop :=
  ∀ t ∈ freshGaps n 2, dualTrough n t →
    ∃ c ∈ Icc 1 (scanY n 2),
      let D := cap2SetSelbergSupport n c
      mainMass n t D + errorBudget n t D +
        ((shadow (board (genPrimorial n) t 2)).card : ℚ) < ↑(2 * (genPrimorial n).totient)

theorem cap2_budget_from_both {n : ℕ} (hn : 2 ≤ n)
    (he : Tail98DispersionBound n) (hf : Tail99BlockPureFloor n) : Cap2TroughBudget n := by
  intro t ht hm
  obtain ⟨c,hc,h⟩ := hf t ht hm
  let D := cap2SetSelbergSupport n c
  have hp := blockPure_add_composites_eq_two_totient (genPrimorial_two_le n)
    (mem_Icc.mp (mem_filter.mp ht).1).1
  have hcst : mainMass n t D + errorBudget n t D < (blockPure (genPrimorial n) t 2 : ℚ) := by
    change mainMass n t D + errorBudget n t D + _ < _ at h
    rw [← hp,Nat.cast_add] at h
    exact lt_of_add_lt_add_right h
  refine ⟨c,(mem_Icc.mp hc).1,lt_of_le_of_lt (add_le_add le_rfl ?_) hcst⟩
  obtain ⟨hs,_,_,_,hl⟩ := cap2CoherentErr_two_regime_split_and_large_lcm_bound hn ht c
  refine le_min (hs.le.trans (he t ht hm c hc)) (le_min ?_ ?_)
  · exact (le_abs_self _).trans (cap2GroupedTri_bounds n t D).1
  · exact hs.le.trans (add_le_add le_rfl hl)

theorem kurama_tail98_tail99_legendre_capstone
    (tails : ∀ n : ℕ, 3 ≤ n → Tail98DispersionBound n ∧ Tail99BlockPureFloor n) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N :=
  legendre_v347b_selberg_relay_capstone fun n hn =>
    cap2_budget_from_both (le_trans (by norm_num) hn) (tails n hn).1 (tails n hn).2

theorem kurama_remaining_after_three
    (remaining : (∀ n : ℕ, 4 ≤ n → Tail98DispersionBound n) ∧
      (∀ n : ℕ, 3 ≤ n → Tail99BlockPureFloor n)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply kurama_tail98_tail99_legendre_capstone
  intro n hn
  refine ⟨?_,remaining.2 n hn⟩
  rcases hn.eq_or_lt with rfl|h
  · exact tail98_stage_three
  · exact remaining.1 n h

end
end ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure
