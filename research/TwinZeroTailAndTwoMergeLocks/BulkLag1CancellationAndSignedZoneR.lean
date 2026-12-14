import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.Ch0BulkAndCh1ThreeGapIdentity
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.PureRatZoneRExpMarkovTail
import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
import TwinPrimes.Research.InductiveFq.InductiveTransferCapstone
import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
import TwinPrimes.Research.InductiveFq.QuantitativeFqFloor
import TwinPrimes.Research.WakeBitmap.UniversalWOrthLaplaceNegativity

import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
noncomputable section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT TwinGrowthAndResonanceLocks
open TwinInductiveFqFloor PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

variable {X Y : GapCycle} {l β : ℚ} {p : ℕ}

theorem bulk_plus_ch1_lag1_exact_and_neg (h5 : 5 ≤ p) (hl : 0 ≤ l) (hc : gapCov X l ≤ 0) :
    let B := bulk X l p + 4/((p:ℚ)-2) * moment X l * gapCov X l
    B = (4*(p:ℚ)^2*moment X l - 12*p + 8) / ((p:ℚ)^2*(p-2)) * gapCov X l ∧
    B ≤ 4*((p:ℚ)-1)/(p:ℚ)^2 * gapCov X l ∧
    4*((p:ℚ)-1)/(p:ℚ)^2 * gapCov X l ≤ 0 ∧ (gapCov X l < 0 → B < 0) := by
  have hp : (5:ℚ) ≤ p := by exact_mod_cast h5
  have h0 : (0:ℚ) < p := by linarith
  have h2 : (0:ℚ) < p-2 := by linarith
  have hm : 0 ≤ moment X l - 1 := by
    rw [moment,add_sub_cancel_left]
    exact div_nonneg (sum_nonneg fun i _ => gain_nonneg X hl i) (Nat.cast_nonneg _)
  have ht : 0 < 4*((p:ℚ)-1)/(p:ℚ)^2 :=
    div_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
  have hb : bulk X l p + 4/((p:ℚ)-2)*moment X l*gapCov X l =
      4*((p:ℚ)-1)/(p:ℚ)^2 * gapCov X l +
        (4/((p:ℚ)-2)*(moment X l - 1))*gapCov X l := by
    unfold bulk
    field_simp
    ring
  have hle := le_of_eq_of_le hb
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc))
  refine ⟨?_,hle,mul_nonpos_of_nonneg_of_nonpos ht.le hc,
    fun h => lt_of_le_of_lt hle (mul_neg_of_pos_of_neg ht h)⟩
  unfold bulk
  field_simp
  ring

def q11 (Y : GapCycle) (a b : ℕ) :=
  (∑ i ∈ range Y.count, survived Y a i * survived Y b (i+1)) / Y.count

def q00 (Y : GapCycle) (a b : ℕ) :=
  (∑ i ∈ range Y.count, (1 - survived Y a i) * (1 - survived Y b (i+1))) / Y.count

theorem q00_complement (Y : GapCycle) (a b : ℕ) :
    q00 Y a b = 1 - marginal Y a - marginal Y b + q11 Y a b := by
  have hn : (Y.count:ℚ) ≠ 0 := by exact_mod_cast Y.pos.ne'
  have rot : ∑ i ∈ range Y.count, survived Y b (i+1) =
      ∑ i ∈ range Y.count, survived Y b i := by
    simp_rw [Nat.add_comm _ 1]
    exact rotated_sum _ _ (fun i => by simp only [survived,Nat.add_mod_right]) 1
  have h (i : ℕ) : (1 - survived Y a i)*(1 - survived Y b (i+1)) =
      1 - survived Y a i - survived Y b (i+1) + survived Y a i * survived Y b (i+1) := by ring
  unfold q00 q11 marginal
  simp only [h,sum_add_distrib,sum_sub_distrib,rot,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem table_bounds (Y : GapCycle) (a b : ℕ) :
    0 ≤ q11 Y a b ∧ 0 ≤ q00 Y a b ∧ q00 Y a b ≤ 1 ∧
    q11 Y a b ≤ marginal Y a ∧ q11 Y a b ≤ marginal Y b := by
  have hn : (0:ℚ) < Y.count := by exact_mod_cast Y.pos
  have rot := rotated_sum (survived Y b) Y.count
    (fun i => by simp only [survived,Nat.add_mod_right]) 1
  simp_rw [Nat.add_comm 1] at rot
  unfold q11 q00 marginal
  refine ⟨div_nonneg (sum_nonneg fun i _ => ?_) hn.le,
          div_nonneg (sum_nonneg fun i _ => ?_) hn.le, (div_le_iff₀ hn).mpr ?_,
          div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn.le, ?_⟩
  · unfold survived; split_ifs <;> norm_num
  · unfold survived; split_ifs <;> norm_num
  · calc
      _ ≤ ∑ _i ∈ range Y.count, (1:ℚ) := sum_le_sum fun _ _ => by
        unfold survived; split_ifs <;> norm_num
      _ = _ := by simp
  · unfold survived; split_ifs <;> norm_num
  · rw [← rot]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => by
      unfold survived; split_ifs <;> norm_num) hn.le

theorem cell_le_q11_mul_q00 (Y : GapCycle) (hl : 0 ≤ l) (a b : ℕ) :
    max 0 (cell Y l a b) ≤ Y.w l a * Y.w l b * q11 Y a b * q00 Y a b := by
  obtain ⟨hu,hv,_,ha,hb⟩ := table_bounds Y a b
  have hw := mul_nonneg (Y.rising l hl a) (Y.rising l hl b)
  have det : q11 Y a b * q00 Y a b - rawDelta Y a b =
      (marginal Y a - q11 Y a b)*(marginal Y b - q11 Y a b) := by
    rw [q00_complement]
    change _ - (q11 Y a b - marginal Y a * marginal Y b) = _
    ring
  rw [cell_is_weighted_delta,mul_assoc (_ * _)]
  exact max_le (mul_nonneg hw (mul_nonneg hu hv)) (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (det.symm ▸ mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))) hw)

def T0_q00 (Y : GapCycle) (l : ℚ) (p : ℕ) :=
  ∑ a ∈ range Y.K, ∑ b ∈ range Y.K,
    if zoneR p a b then Y.w l a * Y.w l b * q11 Y a b * q00 Y a b else 0

theorem zoneR_det_bounds (Y : GapCycle) (hl : 0 ≤ l) (p : ℕ) :
    zoneRPos Y l p ≤ T0_q00 Y l p ∧ T0_q00 Y l p ≤ T0 Y l p := by
  constructor
  · unfold zoneRPos zoneSumR zoneSum T0_q00
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    · exact cell_le_q11_mul_q00 Y hl a b
    · exact le_rfl
  unfold T0_q00 T0
  rw [sum_comm (s := range Y.count)]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := range Y.count)]
  refine sum_le_sum fun b _ => ?_
  by_cases h : zoneR p a b
  · simp only [ite_eq_left h]
    obtain ⟨hu,_,hv,_⟩ := table_bounds Y a b
    apply le_trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (Y.rising l hl a) (Y.rising l hl b)) hu) hv)
    have hw (d i : ℕ) : tailAt Y l d i = Y.w l d * survived Y d i := by
      simp only [tailAt,survived,mul_ite,mul_one,mul_zero]
    apply le_of_eq
    unfold q11 jointAt
    rw [div_eq_mul_inv,← mul_assoc,mul_sum,← sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [hw,hw]; ring
  · simp [h]

theorem zoneR_negative_vanishes (Y : GapCycle) (hl : 0 ≤ l) (he : energy Y l = 0) (p : ℕ) :
    zoneSumR Y l p (min 0) = 0 := by
  have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hg : (∑ i ∈ range Y.count, gain Y l i) / Y.count = 0 := by
    unfold moment at hm
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => gain_nonneg Y hl i)).mp
    ((div_eq_zero_iff.mp hg).resolve_right (by exact_mod_cast Y.pos.ne'))
  unfold zoneSumR zoneSum
  refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
  have hv (i : ℕ) (hi : i ∈ range Y.count) : tailAt Y l a i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun d _ => tailAt_nonneg Y hl d i)).mp (hz i hi) a ha
  have hc : cell Y l a b = 0 := by
    unfold cell adjacent
    rw [sum_eq_zero fun i hi => by rw [hv i hi,zero_mul],sum_eq_zero hv]
    simp
  simp [hc]

/-- Spend the signed far zone once. The negative part increases the short-pair
weight by exactly the amount needed to restore the original positive-tail field. -/
theorem oneStep_with_signed_zoneR {u v : ℕ} {r γ a b : ℚ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hl : 0 ≤ l)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (core : zoneSumS Y l p id + zoneSumM Y l p id ≤ γ * gapCov X l +
      energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v))
    (pay : zoneSumR Y l p id + γ * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) :
    OneStep X Y p l β := by
  let neg := zoneSumR Y l p (min 0)
  let cost := 4 / ((p:ℚ)-2)^2
  have hneg : neg ≤ 0 := by
    unfold neg zoneSumR zoneSum
    exact sum_nonpos fun _ _ => sum_nonpos fun _ _ => by
      split
      · exact min_le_left _ _
      · exact le_rfl
  have hsplit : zoneSumR Y l p id = neg + zoneRPos Y l p := by
    unfold neg zoneRPos zoneSumR zoneSum
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      split <;> simp [min_add_max]
  have hcost : 0 < cost := by
    have h : (5:ℚ) ≤ p := by exact_mod_cast h5
    exact div_pos (by norm_num) (pow_pos (by linarith) _)
  have he : 0 ≤ energy Y l := sq_nonneg _
  let extra := -neg / (energy Y l * cost)
  have hx : 0 ≤ extra := div_nonneg (neg_nonneg.mpr hneg) (mul_nonneg he hcost.le)
  have charge : extra * (energy Y l * cost) = -neg := by
    rcases he.eq_or_lt with hz|hz
    · have h : neg = 0 := zoneR_negative_vanishes Y hl hz.symm p
      simp [h,← hz]
    · exact div_mul_cancel₀ _ (mul_pos hz hcost).ne'
  have hshort : shortCov p u v = -cost := by
    rw [(short_pair_laws hp h5 hu hv hs).1,neg_div]
  rw [hsplit] at pay
  refine ⟨u,v,r,γ,a,b+extra,hu,hv,hs,hr,hr1,hg,ha,add_pos_of_pos_of_nonneg hb hx,?_,?_⟩
  · rw [hshort] at core ⊢
    change _ + neg ≤ _
    linarith only [core,charge]
  · unfold cost at charge
    linarith only [pay,charge]

/-- For an incoming generated stage the short pair (1,1) is available
automatically. This transfer pays only the signed tail. -/
theorem generated_signed_zone_step (D : ℕ → GapCycle) (n : ℕ) (hl : 0 ≤ l)
    (h17 : 17 ≤ genPrimeAt (n+1)) (prev : gapCov (D n) l ≤ β * energy (D n) l)
    {r γ a b : ℚ} (hr : 0 < r) (hr1 : r < 1) (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (core : let p := genPrimeAt (n+1)
            let Y := D (n+1)
            zoneSumS Y l p id + zoneSumM Y l p id ≤ γ * gapCov (D n) l +
              energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p 1 1))
    (pay : let p := genPrimeAt (n+1)
           let Y := D (n+1)
           zoneSumR Y l p id + γ * (β * energy (D n) l) ≤ β * energy Y l +
             energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) :
    gapCov (D (n+1)) l ≤ β * energy (D (n+1)) l := by
  have hp := genPrimeAt_prime (n+1)
  have h5 : 5 ≤ genPrimeAt (n+1) := by linarith
  have hs := (twin_span_bounds hp h5).2.1
  exact inductive_step h17 prev (oneStep_with_signed_zoneR (u := 1) (v := 1)
    hp h5 hl one_pos one_pos (by linarith) hr hr1 hg ha hb core pay)

end
end ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
