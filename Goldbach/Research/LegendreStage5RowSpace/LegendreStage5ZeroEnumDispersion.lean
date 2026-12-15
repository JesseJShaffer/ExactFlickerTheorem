import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreTail98ASliceDispersion.TypeIIDiagOffDiagAndKuramaASliceCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreStage4ZeroEnum.LegendreStage4ZeroEnumD117Dispersion
import Goldbach.Research.LegendreStage5RowSpace.LegendreASliceRowSpaceDualAndMobiusCoprimeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
open LegendreCubeLPFGeode LegendreHeadCapAndAdaptiveGeode LegendreTail98ASliceDispersion
open Park01Legendre942 Finset FirstWave LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreStage4ZeroEnumAndTwinTilts

noncomputable section

theorem five_midBankOmega_le_three (t : ℕ) (ht : t ∈ freshGaps 5 2) :
    ∀ v ∈ cap2Rows 5 t, midBankOmega (genPrimeAt 5) (scanY 5 2) v.2.2 ≤ 3 :=
  generated_mid_rank_le 5 3 (by norm_num)
    (by rw [head_stage_5.2]; exact Nat.le_of_ble_eq_true rfl) t ht

def bank5 (c : ℕ) := (Ioc 13 c).filter Nat.Prime
def pairs5 (c : ℕ) := ((cap2SetSelbergSupport 5 c).erase 1).filter (fun d => ¬d.Prime)

theorem prime_part5 {c : ℕ} (hc : c ≤ 412) :
    ((cap2SetSelbergSupport 5 c).erase 1).filter Nat.Prime = bank5 c := by
  ext p
  constructor
  · intro h
    obtain ⟨hd,hp⟩ := mem_filter.mp h
    obtain ⟨hi,_,hl⟩ := mem_filter.mp (mem_erase.mp hd).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hl p (by simp [hp.primeFactors])).1,(mem_Icc.mp hi).2⟩,hp⟩
  · intro h
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hp.ne_one,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.pos,hu⟩,?_⟩⟩,hp⟩
    rw [hp.primeFactors,prod_singleton]
    exact ⟨rfl,fun a ha => (mem_singleton.mp ha).symm ▸ ⟨hl,head_stage_5.2.symm ▸ hu.trans hc⟩⟩

theorem pair_part5 {c : ℕ} (hc : c ≤ 412) : pairs5 c ⊆ {323,391} := by
  intro d h
  obtain ⟨hd,hn⟩ := mem_filter.mp h
  obtain ⟨hu,hm⟩ := mem_erase.mp hd
  obtain ⟨hi,hs,hp⟩ := mem_filter.mp hm
  obtain ⟨hl,ht⟩ := mem_Icc.mp hi
  have hf : Squarefree d := hs ▸ Nat.squarefree_prod_primeFactors d
  have hq := Nat.minFac_prime hu
  have h₁ : 13 < d.minFac := (hp _ (Nat.mem_primeFactors.mpr
    ⟨hq,Nat.minFac_dvd _,Nat.ne_of_gt hl⟩)).1
  have h₂ : d.minFac ≤ 20 := by nlinarith [Nat.minFac_sq_le_self hl hn]
  have h₃ : d.minFac = 17 ∨ d.minFac = 19 := by interval_cases d.minFac <;> norm_num at *
  obtain ⟨p,he⟩ := Nat.minFac_dvd d
  have hp₁ : d.minFac ≤ p := by
    have hh := Nat.minFac_le_div hl hn
    nth_rw 2 [he] at hh
    rwa [Nat.mul_div_cancel_left _ hq.pos] at hh
  have hp₂ : p ≤ 24 := by nlinarith [show 17 ≤ d.minFac by rcases h₃ with h|h <;> linarith]
  have hp₃ : p.Prime := by
    by_contra hnp
    have hb : p.minFac ≤ 4 := by nlinarith [Nat.minFac_sq_le_self (by linarith : 0 < p) hnp]
    have hdiv : p.minFac ∣ d := he.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
    have hv : 13 < p.minFac := (hp _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by linarith),hdiv,Nat.ne_of_gt hl⟩)).1
    linarith
  have hne : p ≠ d.minFac := fun h => Nat.squarefree_iff_prime_squarefree.mp hf _ hq
    (dvd_of_eq (by rw [h] at he; exact he.symm))
  have hlt := lt_of_le_of_ne hp₁ hne.symm
  have hh : p = 19 ∨ p = 23 := by
    have ht : 17 < p := (show 17 ≤ d.minFac by rcases h₃ with h|h <;> linarith).trans_lt hlt
    interval_cases p <;> norm_num at *
  change d ∈ ({323,391} : Finset ℕ)
  simp only [mem_insert,mem_singleton]
  rcases h₃ with h|h <;> rcases hh with rfl|rfl <;> rw [h] at he hlt <;> subst_vars <;> norm_num at *; linarith

theorem five_support_317_prime {d : ℕ} (hd : d ∈ cap2SetSelbergSupport 5 317) (hne : d ≠ 1) :
    d.Prime ∧ 13 < d ∧ d ≤ 317 := by
  have hu := (mem_Icc.mp (mem_filter.mp hd).1).2
  have hp : d.Prime := by
    by_contra hn
    have h := pair_part5 (by norm_num : 317 ≤ 412) (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hd⟩,hn⟩)
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num at hu
  exact ⟨hp,((mem_filter.mp hd).2.2 _ (by simp [hp.primeFactors])).1,hu⟩

theorem split5 {c : ℕ} (h : 1 ≤ c) (hc : c ≤ 412) (f : ℕ → ℚ) :
    ∑ d ∈ cap2SetSelbergSupport 5 c, f d =
      (∑ p ∈ bank5 c, f p) + (∑ d ∈ pairs5 c, f d) + f 1 := by
  rw [← sum_erase_add _ _ (cap2Set_quadSupport 5 c h).unit,
    ← sum_filter_add_sum_filter_not _ Nat.Prime, prime_part5 hc]
  rfl

/-- The factorial is split into rising products to keep kernel evaluation shallow. -/
def ruler5 := (60).factorial * (61).ascFactorial 60 * (121).ascFactorial 60 * (181).ascFactorial 60 * (241).ascFactorial 60 * (301).ascFactorial 60 * (361).ascFactorial 51
def slot5 (p : ℕ) := !(p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 || p % 17 == 0 && p != 17 || p % 19 == 0 && p != 19)
def part5 (a : ℕ) : ℕ → ℕ := Nat.rec 0 fun i s => s + (if slot5 (a+i+1) then ruler5 / (a+i) else 0)

theorem ruler5_eq : ruler5 = (411).factorial := by
  unfold ruler5
  exact (by
    rw [Nat.factorial_mul_ascFactorial 60 60,Nat.factorial_mul_ascFactorial 120 60,
      Nat.factorial_mul_ascFactorial 180 60,Nat.factorial_mul_ascFactorial 240 60,
      Nat.factorial_mul_ascFactorial 300 60,Nat.factorial_mul_ascFactorial 360 51])

theorem slot5_iff (p : ℕ) (hl : 13 < p) (hu : p ≤ 412) :
    slot5 p = true ↔ p.Prime := by
  simp only [slot5,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  have h (hp : p.Prime) (a : ℕ) (ha : a ≠ 1) (he : a ≠ p) : p % a ≠ 0 :=
    fun hd => (hp.eq_one_or_self_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hd)).elim ha he
  constructor
  · intro hs
    by_contra hn
    have hf := Nat.minFac_prime (show p ≠ 1 by linarith)
    have hb : p.minFac ≤ 20 := by nlinarith [Nat.minFac_sq_le_self (by linarith) hn]
    have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p)
    have hv : p.minFac ≠ p := fun he => hn (Nat.prime_def_minFac.mpr ⟨by linarith,he⟩)
    interval_cases p.minFac <;> norm_num at hf <;> simp_all
  · intro hp
    have h' (a : ℕ) (ha : a ≠ 1) : (p % a == 0 && p != a) = false := by
      by_cases he : p = a
      · simp [he]
      · simp [h hp a ha (Ne.symm he)]
    simp only [h' 17 (by norm_num),h' 19 (by norm_num),and_true]
    repeat' constructor
    all_goals apply h hp <;> linarith

def primeG5 (c : ℕ) : ℚ := ∑ p ∈ bank5 c, 1 / kernelG idQ p

theorem part5_exact (a n : ℕ) (ha : 13 ≤ a) (hn : a+n ≤ 412) :
    primeG5 (a+n)*ruler5 = primeG5 a*ruler5 + ↑(part5 a n) := by
  induction n with
  | zero => simp [part5]
  | succ i ih =>
    have hi : a+i ≤ 411 := Nat.le_of_succ_le_succ hn
    have hp : 0 < a+i := by linarith
    change primeG5 (a+i+1)*ruler5 = primeG5 a*ruler5 +
      (↑(part5 a i + (if slot5 (a+i+1) then ruler5 / (a+i) else 0)) : ℚ)
    have hh : primeG5 (a+i+1) = primeG5 (a+i) +
        if (a+i+1).Prime then 1 / kernelG idQ (a+i+1) else 0 := by
      simp only [primeG5,bank5,sum_filter,sum_Ioc_succ_top (show 13 ≤ a+i by linarith)]
    rw [hh,add_mul,ih (by linarith),Nat.cast_add,add_assoc]
    simp only [slot5_iff _ (by linarith : 13 < a+i+1) hn]
    congr 1
    split
    · next h =>
      have hd : a+i ∣ ruler5 := ruler5_eq.symm ▸ Nat.dvd_factorial hp hi
      rw [kernelG_id_eq_totient,Nat.totient_prime h,Nat.add_sub_cancel,
        Nat.cast_div hd (by exact_mod_cast hp.ne'),one_div,div_eq_mul_inv,mul_comm]
    · simp

def firstSum5 := part5 13 76 + part5 89 76 + part5 165 76 + part5 241 76
def fullSum5 := firstSum5 + part5 317 47 + part5 364 48

theorem primeG5_bounds {c : ℕ} (hl : 317 ≤ c) (hu : c ≤ 412) :
    69/100 < primeG5 c ∧ primeG5 c ≤ 9/10 := by
  have lo : 69*ruler5 < 100*firstSum5 := Nat.le_of_ble_eq_true rfl
  have hi : 10*fullSum5 ≤ 9*ruler5 := Nat.le_of_ble_eq_true rfl
  have l : (69:ℚ)*ruler5 < 100*firstSum5 := by exact_mod_cast lo
  have u : (10:ℚ)*fullSum5 ≤ 9*ruler5 := by exact_mod_cast hi
  have hz : primeG5 13 = 0 := by simp [primeG5,bank5]
  have step (a b : ℕ) (ha : 13 ≤ a) (hb : a+b ≤ 412) := part5_exact a b ha hb
  have e : primeG5 317*ruler5 = (firstSum5:ℚ) := by
    unfold firstSum5
    rw [step 241 76 (by norm_num) (by norm_num),step 165 76 (by norm_num) (by norm_num),
      step 89 76 (by norm_num) (by norm_num),step 13 76 (by norm_num) (by norm_num),hz]
    simp only [Nat.cast_add,zero_mul,zero_add]
  have f : primeG5 412*ruler5 = (fullSum5:ℚ) := by
    unfold fullSum5
    rw [step 364 48 (by norm_num) (by norm_num),step 317 47 (by norm_num) (by norm_num),e]
    simp only [Nat.cast_add]
  have mon : Monotone primeG5 := by
    intro i j h
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc le_rfl h))
      fun p hp _ => (one_div_pos.mpr (by rw [kernelG_id_eq_totient,Nat.cast_pos,Nat.totient_pos]
                                         exact (mem_filter.mp hp).2.pos)).le
  have hp : (0:ℚ) < ruler5 := by rw [ruler5_eq]; exact_mod_cast Nat.factorial_pos _
  refine ⟨lt_of_lt_of_le ?_ (mon hl),le_trans (mon hu) ?_⟩
  · rw [← mul_lt_mul_iff_left₀ hp,e]; linarith only [l]
  · rw [← mul_le_mul_iff_left₀ hp,f]; linarith only [u]

theorem five_mass_bounds {c : ℕ} (hl : 317 ≤ c) (hu : c ≤ 412) :
    169/100 < totalG (cap2SetSelbergSupport 5 c) idQ ∧
    totalG (cap2SetSelbergSupport 5 c) idQ ≤ 2 := by
  have hh : ∀ d ∈ pairs5 c, 0 ≤ 1 / kernelG idQ d ∧ 1 / kernelG idQ d ≤ 1/100 := by
    intro d hd
    have h := pair_part5 hu hd
    simp only [mem_insert,mem_singleton] at h
    rw [kernelG_id_eq_totient]
    rcases h with rfl|rfl
    · rw [show 323 = 17*19 by rfl,Nat.totient_mul (by norm_num),Nat.totient_prime (by norm_num : Nat.Prime 17),
        Nat.totient_prime (by norm_num : Nat.Prime 19)]; norm_num
    · rw [show 391 = 17*23 by rfl,Nat.totient_mul (by norm_num),Nat.totient_prime (by norm_num : Nat.Prime 17),
        Nat.totient_prime (by norm_num : Nat.Prime 23)]; norm_num
  have hc : ((pairs5 c).card : ℚ) ≤ 2 := by
    exact_mod_cast (card_le_card (pair_part5 hu)).trans (by norm_num : ({323,391}:Finset ℕ).card ≤ 2)
  have hn := sum_nonneg fun d hd => (hh d hd).1
  have hm := sum_le_sum fun d hd => (hh d hd).2
  rw [sum_const,nsmul_eq_mul] at hm
  obtain ⟨ha,hb⟩ := primeG5_bounds hl hu
  unfold primeG5 at ha hb
  unfold totalG
  rw [split5 (by linarith) hu,kernelG_id_eq_totient,Nat.totient_one,Nat.cast_one]
  constructor <;> linarith only [ha,hb,hn,hm,hc]

theorem five_totalG_317_bounds :
    169/100 < totalG (cap2SetSelbergSupport 5 317) idQ ∧
    totalG (cap2SetSelbergSupport 5 317) idQ ≤ 2 :=
  five_mass_bounds le_rfl (by norm_num)

theorem bank5_valid (c : ℕ) : ∀ s ∈ bank5 c, Nat.Prime s ∧ 17 ≤ s := by
  intro p hp
  obtain ⟨hi,h⟩ := mem_filter.mp hp
  have hl := (mem_Ioc.mp hi).1
  refine ⟨h,le_of_not_gt fun hn => ?_⟩
  interval_cases p <;> norm_num at h

theorem five_row_band {c : ℕ} (hl : 317 ≤ c) (hu : c ≤ 412) (b : ℕ)
    (hr : midBankOmega (genPrimeAt 5) (scanY 5 2) b ≤ 3) :
    let D := cap2SetSelbergSupport 5 c
    (scanWeight D (best D idQ) b)^2 ≤ 1 := by
  intro D
  have hm : 1 ≤ c := by linarith
  have hs : (bank5 c).filter (· ∣ b) ⊆
      ((Ioc (genPrimeAt 5) (scanY 5 2)).filter Nat.Prime).filter (· ∣ b) := by
    rw [head_stage_5.2]
    exact filter_subset_filter _ (filter_subset_filter _ (Ioc_subset_Ioc le_rfl hu))
  have hH : ∀ m ∈ pairs5 c, ∃ p ∈ bank5 c, ∃ q ∈ bank5 c, p ≠ q ∧ m = p*q := by
    intro m hd
    have h := pair_part5 hu hd
    simp only [mem_insert,mem_singleton] at h
    have h17 : 17 ∈ bank5 c := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by norm_num,by linarith⟩,by norm_num⟩
    rcases h with rfl|rfl
    · exact ⟨17,h17,19,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by norm_num,by linarith⟩,by norm_num⟩,by norm_num,rfl⟩
    · exact ⟨17,h17,23,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by norm_num,by linarith⟩,by norm_num⟩,by norm_num,rfl⟩
  obtain ⟨ha,hb⟩ := two_pair_columns b (bank5_valid c) hH
    ((card_le_card (pair_part5 hu)).trans (by norm_num)) ((card_le_card hs).trans hr)
  have hw := scaled_cost_sum (cap2Set_quadSupport 5 c hm) b
  rw [split5 hm hu,rowCost_unit,add_zero] at hw
  have hg : 169/100 < totalG D idQ := (five_mass_bounds hl hu).1
  have hp : 0 < totalG D idQ := by linarith only [hg]
  have hlw : -1 ≤ scanWeight D (best D idQ) b := by
    rw [← mul_le_mul_iff_left₀ hp]; linarith only [hw,hb,hg]
  have hhw : scanWeight D (best D idQ) b ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ hp]; linarith only [hw,ha]
  nlinarith only [hlw,hhw]

theorem five_row_square_317 (b : ℕ) (hr : midBankOmega (genPrimeAt 5) (scanY 5 2) b ≤ 3) :
    let D := cap2SetSelbergSupport 5 317
    (scanWeight D (best D idQ) b)^2 ≤ 1 :=
  five_row_band le_rfl (by norm_num) b hr

theorem five_dispersion_band {c : ℕ} (hl : 317 ≤ c) (hu : c ≤ 412) :
    ∀ t ∈ freshGaps 5 2, let D := cap2SetSelbergSupport 5 c
    cap2SmallLcmErr 5 t D + cap2LargeLcmErr 5 t D ≤ mainMass 5 t D := by
  intro t ht D
  have hs := cap2Set_quadSupport 5 c (by linarith)
  have hf := project_unit 5 t D 3 (five_midBankOmega_le_three t ht) (five_row_band hl hu)
  have h : (cap2Card 5 t : ℚ) ≤ 2 * mainMass 5 t D := by
    rw [mainMass,← mul_div_assoc,le_div_iff₀ (totalG_pos hs),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (five_mass_bounds hl hu).2 (Nat.cast_nonneg _)
  rw [selberg_cap2set_main_plus_err_decomp _ _ hs,cap2_signed_split] at hf
  change mainMass 5 t D + (cap2SmallLcmErr 5 t D + cap2LargeLcmErr 5 t D) ≤ _ at hf
  linarith only [h,hf]

theorem five_dispersion_d317 :
    ∀ t ∈ freshGaps 5 2, let D := cap2SetSelbergSupport 5 317
    cap2SmallLcmErr 5 t D + cap2LargeLcmErr 5 t D ≤ mainMass 5 t D :=
  five_dispersion_band le_rfl (by norm_num)

theorem five_dispersion_d412 :
    ∀ t ∈ freshGaps 5 2, let D := cap2SetSelbergSupport 5 412
    cap2SmallLcmErr 5 t D + cap2LargeLcmErr 5 t D ≤ mainMass 5 t D :=
  five_dispersion_band (by norm_num) le_rfl

def StageFiveFloor : Prop :=
  ∀ t ∈ freshGaps 5 2, dualTrough 5 t →
    2 * mainMass 5 t (cap2SetSelbergSupport 5 317) < (blockPure (genPrimorial 5) t 2 : ℚ)

theorem kurama_remaining_after_five
    (remaining : Tail99BlockPureFloor 3 ∧ StageFourFloor ∧ StageFiveFloor ∧
      ∀ n : ℕ, 6 ≤ n → ASliceDispersionBudget n) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply legendre_v347b_selberg_relay_capstone
  intro n hn
  rcases hn.eq_or_lt with rfl|h
  · exact cap2_budget_from_both (by norm_num : 2 ≤ 3) tail98_stage_three remaining.1
  rcases (show 4 ≤ n from h).eq_or_lt with rfl|h5
  · intro t ht hm
    refine ⟨117,by norm_num,?_⟩
    dsimp only
    rw [cap2_signed_split]
    have hh := remaining.2.1 t ht hm
    rw [two_mul] at hh
    exact lt_of_le_of_lt (add_le_add le_rfl (four_dispersion_d117 t ht)) hh
  rcases (show 5 ≤ n from h5).eq_or_lt with rfl|h6
  · intro t ht hm
    refine ⟨317,by norm_num,?_⟩
    dsimp only
    rw [cap2_signed_split]
    have hh := remaining.2.2.1 t ht hm
    rw [two_mul] at hh
    exact lt_of_le_of_lt (add_le_add le_rfl (five_dispersion_d317 t ht)) hh
  · exact cap2_trough_budget_of_aSlice_dispersion_sq (remaining.2.2.2 n h6)

/-- A three-source cofactor. The incomplete head at 23 reverses the unit bound. -/
theorem five_cut_witness :
    (let D := cap2SetSelbergSupport 5 23
     scanWeight D (best D idQ) 7429 < -1) ∧
    (let D := cap2SetSelbergSupport 5 317
     (scanWeight D (best D idQ) 7429)^2 ≤ 1) := by
  constructor
  · intro D
    have e : pairs5 23 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
      have h := pair_part5 (by norm_num : 23 ≤ 412) hm
      have hl := (mem_Icc.mp (mem_filter.mp (mem_erase.mp (mem_filter.mp hm).1).2).1).2
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> norm_num at hl
    have hs := cap2Set_quadSupport 5 23 (by norm_num)
    have he : bank5 23 = {17,19,23} := by
      ext p
      simp only [bank5,mem_filter,mem_Ioc,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨ha,hb⟩,hp⟩; interval_cases p <;> norm_num at *
      · rintro (rfl|rfl|rfl) <;> norm_num
    rw [← mul_lt_mul_iff_left₀ (totalG_pos hs),scaled_cost_sum hs]
    unfold totalG
    simp only [split5 (by norm_num : 1 ≤ 23) (by norm_num : 23 ≤ 412),he,e,sum_empty]
    norm_num [rowCost_unit,kernelG_id_eq_totient,Nat.totient_prime,
      rowCost_prime (by norm_num : Nat.Prime 17),rowCost_prime (by norm_num : Nat.Prime 19),
      rowCost_prime (by norm_num : Nat.Prime 23)]
  · exact five_row_square_317 _ (Nat.le_of_lt_succ (mid_bank_depth_sqfree (k := 4)
      (Nat.coprime_iff_gcd_eq_one.mpr rfl) (by norm_num) (Nat.le_of_ble_eq_true rfl)))

end
end ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
