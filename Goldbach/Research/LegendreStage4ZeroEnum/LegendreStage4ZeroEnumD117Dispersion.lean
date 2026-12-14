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

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
open LegendreCubeLPFGeode LegendreHeadCapAndAdaptiveGeode LegendreTail98ASliceDispersion
open Park01Legendre942 Finset FirstWave LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

theorem four_midBankOmega_le_three (t : ℕ) (ht : t ∈ freshGaps 4 2) :
    ∀ v ∈ cap2Rows 4 t, midBankOmega (genPrimeAt 4) (scanY 4 2) v.2.2 ≤ 3 :=
  generated_mid_rank_le 4 3 (by norm_num)
    (by rw [head_stage_4.2]; exact Nat.le_of_ble_eq_true rfl) t ht

theorem four_support_prime {c p : ℕ} (hc : c ≤ 117)
    (hp : p ∈ cap2SetSelbergSupport 4 c) (hne : p ≠ 1) :
    p.Prime ∧ 11 < p ∧ p ≤ c := by
  obtain ⟨hi,_,hall⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hf : 11 < p.minFac := (hall p.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hne,Nat.minFac_dvd _,Nat.ne_of_gt hl⟩)).1
  refine ⟨?_,hf.trans_le (Nat.le_of_dvd hl (Nat.minFac_dvd p)),hu⟩
  by_contra h
  nlinarith only [hu,hc,hf,Nat.minFac_sq_le_self hl h]

theorem four_prime_support {c p : ℕ} (hc : c ≤ 117) (hp : p.Prime)
    (hl : 11 < p) (hu : p ≤ c) : p ∈ cap2SetSelbergSupport 4 c := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hu⟩,?_⟩
  rw [hp.primeFactors,prod_singleton]
  refine ⟨rfl,fun a ha => ?_⟩
  rw [mem_singleton.mp ha,head_stage_4.2]
  exact ⟨hl,hu.trans hc⟩

/-- Primality inside this one finite support only. -/
def slot (j : ℕ) : Bool :=
  !(j % 2 == 0 || j % 3 == 0 || j % 5 == 0 || j % 7 == 0)

theorem slot_iff (j : ℕ) (hl : 11 < j) (hu : j ≤ 117) :
    slot j = true ↔ j.Prime := by
  have hj : j ≠ 1 := by linarith
  simp only [slot,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨h₂,h₃⟩,h₅⟩,h₇⟩
    by_contra hn
    have hm := Nat.minFac_prime hj
    have hb : j.minFac ≤ 10 := by nlinarith [Nat.minFac_sq_le_self (by linarith) hn]
    have h : j.minFac = 2 ∨ j.minFac = 3 ∨ j.minFac = 5 ∨ j.minFac = 7 := by
      interval_cases j.minFac <;> norm_num at *
    have hd := Nat.minFac_dvd j
    rcases h with h|h|h|h <;> rw [h,Nat.dvd_iff_mod_eq_zero] at hd <;> contradiction
  · intro hp
    have h (p : ℕ) (h1 : p ≠ 1) (h2 : p < j) : j % p ≠ 0 :=
      fun hd => (hp.eq_one_or_self_of_dvd p (Nat.dvd_iff_mod_eq_zero.mpr hd)).elim h1 h2.ne
    exact ⟨⟨⟨h 2 (by norm_num) (by linarith),h 3 (by norm_num) (by linarith)⟩,
      h 5 (by norm_num) (by linarith)⟩,h 7 (by norm_num) (by linarith)⟩

def scaled : ℕ → ℕ := Nat.rec 0 fun i a =>
  a + (if slot (11+i+1) then (116).factorial / (11+i) else 0)

theorem scaled_eq (n : ℕ) (hn : 11+n ≤ 117) :
    (scaled n : ℚ) = (∑ j ∈ Ioc 11 (11+n), if j.Prime then
      (1:ℚ) / ↑(j-1) else 0) * ↑(116).factorial := by
  induction n with
  | zero => simp [scaled]
  | succ i ih =>
    have hi : 11+i ≤ 116 := Nat.le_of_succ_le_succ hn
    have hp : 0 < 11+i := Nat.add_pos_left (by norm_num) _
    rw [show 11+(i+1) = 11+i+1 by rfl,sum_Ioc_succ_top (Nat.le_add_right 11 i),add_mul]
    change (↑(scaled i + (if slot (11+i+1) then (116).factorial / (11+i) else 0)) : ℚ) = _
    rw [Nat.cast_add,ih (hi.trans (by norm_num))]
    simp only [slot_iff (11+i+1) (by linarith) (by linarith)]
    congr 1
    split
    · rw [Nat.cast_div (Nat.dvd_factorial hp hi) (by exact_mod_cast hp.ne'),
        Nat.add_sub_cancel,div_eq_mul_inv,one_div,mul_comm]
    · simp

theorem four_mass {n : ℕ} (hn : 11+n ≤ 117) :
    totalG (cap2SetSelbergSupport 4 (11+n)) idQ * ↑(116).factorial =
      ↑((116).factorial + scaled n) := by
  let D := cap2SetSelbergSupport 4 (11+n)
  have hs := cap2Set_quadSupport 4 (11+n) (by linarith)
  have he : D.erase 1 = (Ioc 11 (11+n)).filter Nat.Prime := by
    ext p
    constructor
    · intro h
      obtain ⟨hne,hd⟩ := mem_erase.mp h
      obtain ⟨hp,hi⟩ := four_support_prime hn hd hne
      exact mem_filter.mpr ⟨mem_Ioc.mpr hi,hp⟩
    · intro h
      obtain ⟨hi,hp⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨hp.ne_one,four_prime_support hn hp
        (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2⟩
  have hh : (∑ p ∈ D.erase 1, (1:ℚ) / kernelG idQ p) =
      ∑ p ∈ (Ioc 11 (11+n)).filter Nat.Prime, (1:ℚ) / ↑(p-1) := by
    rw [he]
    refine sum_congr rfl fun p hp => ?_
    rw [kernelG_id_eq_totient,Nat.totient_prime (mem_filter.mp hp).2]
  unfold totalG
  rw [← sum_erase_add _ _ hs.unit,hh,kernelG_id_eq_totient,Nat.totient_one,
    Nat.cast_one,sum_filter,Nat.cast_add,scaled_eq n hn]
  ring

theorem four_totalG_117_bounds :
    1600695 / 1000000 < totalG (cap2SetSelbergSupport 4 117) idQ ∧
    totalG (cap2SetSelbergSupport 4 117) idQ ≤ 2 := by
  have hl : 1600695*(116).factorial < 1000000*((116).factorial + scaled 106) :=
    Nat.le_of_ble_eq_true rfl
  have hu : (116).factorial + scaled 106 ≤ 2*(116).factorial :=
    Nat.le_of_ble_eq_true rfl
  have hf : (0:ℚ) < ↑(116).factorial := by exact_mod_cast Nat.factorial_pos _
  have h := four_mass (n := 106) (by norm_num)
  change totalG (cap2SetSelbergSupport 4 117) idQ * _ = _ at h
  rw [← mul_lt_mul_iff_left₀ hf,← mul_le_mul_iff_left₀ hf,h]
  replace hl : (1600695:ℚ)*↑(116).factorial < 1000000*↑((116).factorial + scaled 106) :=
    by exact_mod_cast hl
  exact ⟨by linarith only [hl],by exact_mod_cast hu⟩

def hits (c b : ℕ) := ((cap2SetSelbergSupport 4 c).filter (· ∣ b)).erase 1
def fee (p : ℕ) : ℚ := ↑p / ↑(p-1)

theorem hit_valid {c b p : ℕ} (hc : c ≤ 117) (hp : p ∈ hits c b) :
    p.Prime ∧ 11 < p ∧ p ≤ c :=
  four_support_prime hc (mem_filter.mp (mem_erase.mp hp).2).1 (mem_erase.mp hp).1

theorem four_fee {c p : ℕ} (h1 : 1 ≤ c) (hc : c ≤ 117)
    (hd : p ∈ cap2SetSelbergSupport 4 c) (hne : p ≠ 1) :
    let D := cap2SetSelbergSupport 4 c
    best D idQ p * totalG D idQ = -fee p := by
  intro D
  have hp := (four_support_prime hc hd hne).1
  have he : D.filter (p ∣ ·) = {p} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨hq,hdq⟩ := mem_filter.mp h
      have hn : q ≠ 1 := fun heq => hne (Nat.eq_one_of_dvd_one (heq ▸ hdq))
      exact ((Nat.prime_dvd_prime_iff_eq hp (four_support_prime hc hq hn).1).mp hdq).symm
    · rintro rfl
      exact mem_filter.mpr ⟨hd,dvd_refl _⟩
  have hg : totalG D idQ ≠ 0 := (totalG_pos (cap2Set_quadSupport 4 c h1)).ne'
  rw [best,ArithmeticFunction.moebius_apply_prime hp,he,sum_singleton,kernelG_id_eq_totient,
    Nat.totient_prime hp,show idQ p = (p : ℚ) by rw [idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply],Int.cast_neg,Int.cast_one,fee]
  field_simp

theorem four_weight {c : ℕ} (h1 : 1 ≤ c) (hc : c ≤ 117) (b : ℕ) :
    let D := cap2SetSelbergSupport 4 c
    scanWeight D (best D idQ) b * totalG D idQ =
      totalG D idQ - ∑ p ∈ hits c b, fee p := by
  intro D
  have hs := cap2Set_quadSupport 4 c h1
  have he : scanWeight D (best D idQ) b = (∑ p ∈ hits c b, best D idQ p) + 1 := by
    unfold scanWeight
    rw [← sum_erase_add _ _ (mem_filter.mpr ⟨hs.unit,one_dvd b⟩),best_unit hs]
    rfl
  rw [he,add_mul,one_mul,sum_mul,add_comm,sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hp => four_fee h1 hc
    (mem_filter.mp (mem_erase.mp hp).2).1 (mem_erase.mp hp).1)

theorem four_fee_cap (p : ℕ) (hp : p.Prime) (hl : 11 < p) :
    fee p ≤ 19/18 + (if p = 13 then 1/36 else 0) +
      (if p = 17 then 1/144 else 0) := by
  by_cases h : 19 ≤ p
  · rw [ite_eq_right (show p ≠ 13 by linarith),ite_eq_right (show p ≠ 17 by linarith),
      fee,Nat.cast_sub hp.pos,Nat.cast_one]
    have hi : (19 : ℚ) ≤ ↑p := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : (0:ℚ) < ↑p-1)]
    linarith
  · have hu : p ≤ 18 := Nat.le_of_lt_succ (lt_of_not_ge h)
    interval_cases p <;> norm_num [fee] at *

theorem four_row_square_117 (b : ℕ)
    (hr : midBankOmega (genPrimeAt 4) (scanY 4 2) b ≤ 3) :
    let D := cap2SetSelbergSupport 4 117
    (scanWeight D (best D idQ) b)^2 ≤ 1 := by
  intro D
  let S := hits 117 b
  have sub : S ⊆ (((Ioc (genPrimeAt 4) (scanY 4 2)).filter Nat.Prime).filter (· ∣ b)) := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := hit_valid le_rfl hp
    rw [head_stage_4.2]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,h⟩,
      (mem_filter.mp (mem_erase.mp hp).2).2⟩
  have hcard : S.card ≤ 3 := (card_le_card sub).trans hr
  have hk : (S.card : ℚ) ≤ 3 := by exact_mod_cast hcard
  have hfee : (∑ p ∈ S, fee p) ≤ 13/12 + 17/16 + 19/18 := by
    have h := sum_le_sum (s := S) fun p hp =>
      four_fee_cap p (hit_valid le_rfl hp).1 (hit_valid le_rfl hp).2.1
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',sum_ite_eq'] at h
    split_ifs at h <;> linarith only [hk,h]
  have hn : 0 ≤ ∑ p ∈ S, fee p :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg : 1600695 / 1000000 < totalG D idQ := four_totalG_117_bounds.1
  have hp : 0 < totalG D idQ := by linarith only [hg]
  have hw : scanWeight D (best D idQ) b * totalG D idQ = totalG D idQ - ∑ p ∈ S, fee p :=
    four_weight (by norm_num) le_rfl b
  have hu := (mul_le_mul_iff_left₀ hp).mp
    (show scanWeight D (best D idQ) b * totalG D idQ ≤ 1 * totalG D idQ by
      linarith only [hw,hn])
  have hl := (mul_le_mul_iff_left₀ hp).mp
    (show -1 * totalG D idQ ≤ scanWeight D (best D idQ) b * totalG D idQ by
      linarith only [hw,hfee,hg])
  nlinarith only [hl,hu]

/-- The three primes can all strike. The incomplete normalization at 19 fails. -/
theorem four_cut_witness :
    (let D := cap2SetSelbergSupport 4 19
     scanWeight D (best D idQ) 4199 < -1) ∧
    (let D := cap2SetSelbergSupport 4 117
     (scanWeight D (best D idQ) 4199)^2 ≤ 1) := by
  constructor
  · intro D
    have hsmall : 2 * ((116).factorial + scaled 8) < 3 * (116).factorial :=
      Nat.le_of_ble_eq_true rfl
    have hf : (0:ℚ) < ↑(116).factorial := by exact_mod_cast Nat.factorial_pos _
    have hg : 2 * totalG D idQ < 3 := by
      rw [← mul_lt_mul_iff_left₀ hf,mul_assoc,four_mass (n := 8) (by norm_num)]
      exact_mod_cast hsmall
    have hs : ({13,17,19} : Finset ℕ) ⊆ hits 19 4199 := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨four_prime_support (by norm_num) ?_ ?_ ?_,?_⟩⟩
      all_goals rcases hp with rfl|rfl|rfl <;> norm_num
    have he : (3:ℚ) ≤ ∑ p ∈ hits 19 4199, fee p := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      norm_num [fee]
    have hp : 0 < totalG D idQ := totalG_pos (cap2Set_quadSupport 4 19 (by norm_num))
    rw [← mul_lt_mul_iff_left₀ hp,four_weight (by norm_num) (by norm_num)]
    change totalG D idQ - _ < _ * totalG D idQ
    linarith only [hg,he]
  · exact four_row_square_117 _ (Nat.le_of_lt_succ (mid_bank_depth_sqfree (k := 4)
      (Nat.coprime_iff_gcd_eq_one.mpr rfl) (by norm_num) (Nat.le_of_ble_eq_true rfl)))

theorem project_unit (n t : ℕ) (D : Finset ℕ) (k : ℕ)
    (h : ∀ v ∈ cap2Rows n t, midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 ≤ k)
    (hs : ∀ b, midBankOmega (genPrimeAt n) (scanY n 2) b ≤ k →
      (scanWeight D (best D idQ) b)^2 ≤ 1) :
    cap2Form n t D (best D idQ) ≤ (cap2Card n t : ℚ) := by
  rw [← cap2_projection]
  calc
    _ ≤ ∑ _v ∈ cap2Rows n t, (1 : ℚ) := sum_le_sum fun v hv => hs v.2.2 (h v hv)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,cap2Card]

theorem four_dispersion_d117 :
    ∀ t ∈ freshGaps 4 2, let D := cap2SetSelbergSupport 4 117
    cap2SmallLcmErr 4 t D + cap2LargeLcmErr 4 t D ≤ mainMass 4 t D := by
  intro t ht D
  have hs := cap2Set_quadSupport 4 117 (by norm_num)
  have hf : cap2Form 4 t D (best D idQ) ≤ (cap2Card 4 t : ℚ) :=
    project_unit 4 t D 3 (four_midBankOmega_le_three t ht) four_row_square_117
  have h : (cap2Card 4 t : ℚ) ≤ 2 * mainMass 4 t D := by
    rw [mainMass,← mul_div_assoc,le_div_iff₀ (totalG_pos hs),mul_comm 2]
    exact mul_le_mul_of_nonneg_left four_totalG_117_bounds.2 (Nat.cast_nonneg _)
  rw [selberg_cap2set_main_plus_err_decomp _ _ hs,cap2_signed_split] at hf
  change mainMass 4 t D + (cap2SmallLcmErr 4 t D + cap2LargeLcmErr 4 t D) ≤ _ at hf
  linarith only [h,hf]

def StageFourFloor : Prop :=
  ∀ t ∈ freshGaps 4 2, dualTrough 4 t →
    2 * mainMass 4 t (cap2SetSelbergSupport 4 117) < (blockPure (genPrimorial 4) t 2 : ℚ)

/-- Reduced normalization and an integer-only form of the outstanding floor. -/
theorem four_exact_mass :
    totalG (cap2SetSelbergSupport 4 117) idQ = 855010383582227 / 532748591575200 := by
  have h : ((116).factorial + scaled 106) * 532748591575200 =
      855010383582227 * (116).factorial :=
    le_antisymm (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have hm := four_mass (n := 106) (by norm_num)
  change totalG (cap2SetSelbergSupport 4 117) idQ * _ = _ at hm
  have hf : (0:ℚ) < ↑(116).factorial := by exact_mod_cast Nat.factorial_pos _
  apply mul_right_cancel₀ hf.ne'
  rw [hm,div_mul_eq_mul_div,eq_div_iff (by norm_num : (532748591575200:ℚ) ≠ 0)]
  have hc (a b : ℕ) (hab : a * 532748591575200 = 855010383582227 * b) :
      (a:ℚ) * 532748591575200 = 855010383582227 * (b:ℚ) := by exact_mod_cast hab
  exact hc _ _ h

theorem four_floor_integer_iff :
    StageFourFloor ↔ ∀ t ∈ freshGaps 4 2, dualTrough 4 t →
      1065497183150400 * cap2Card 4 t < 855010383582227 * blockPure (genPrimorial 4) t 2 := by
  unfold StageFourFloor
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [mainMass,four_exact_mass,div_div_eq_mul_div,← mul_div_assoc,
    div_lt_iff₀ (by norm_num : (0:ℚ) < 855010383582227),
    mul_comm _ (855010383582227:ℚ)]
  rw [show 2 * ((cap2Card 4 t:ℚ)*532748591575200) =
      1065497183150400 * (cap2Card 4 t:ℚ) by ring]
  exact_mod_cast Iff.rfl

theorem kurama_remaining_after_four
    (remaining : Tail99BlockPureFloor 3 ∧ StageFourFloor ∧
      ∀ n : ℕ, 5 ≤ n → ASliceDispersionBudget n) :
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
    have he := four_dispersion_d117 t ht
    dsimp only at he
    have hh := remaining.2.1 t ht hm
    rw [two_mul] at hh
    exact lt_of_le_of_lt (add_le_add le_rfl he) hh
  · exact cap2_trough_budget_of_aSlice_dispersion_sq (remaining.2.2 n h5)

end
end ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
