module

public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.InductiveFq.InductiveTransferCapstone
public import TwinPrimes.Research.InductiveFq.QuantitativeFqFloor
public import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
public import TwinPrimes.Research.WakeBitmap.UniversalWOrthLaplaceNegativity
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import TwinPrimes.TwinWaveFunctions
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT

@[expose] public section
open Finset TwinWakeAndBitmapRuns TwinInductiveFqFloor
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open TwinPrimes.TwinWaveFunctions

variable {X Y : GapCycle} {l β γ a b r : ℚ} {p u v : ℕ}

def gammaNat (p : ℕ) : ℚ := (1 - 2/(p:ℚ))^2
def gammaCh0 (p : ℕ) : ℚ := ((p:ℚ)-6)/((p:ℚ)-2)

theorem retention (h5 : 5 ≤ p) : 0 < 1-2/(p:ℚ) ∧ 1-2/(p:ℚ) < 1 := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hp : (0:ℚ) < p := by linarith
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

theorem gamma_ch0_range (h7 : 7 ≤ p) : 0 < gammaCh0 p ∧ gammaCh0 p < gammaNat p := by
  have h : (7:ℚ) ≤ p := by exact_mod_cast h7
  have h0 : (0:ℚ) < p := by linarith
  have h2 : (0:ℚ) < p-2 := by linarith
  unfold gammaCh0 gammaNat
  refine ⟨div_pos (by linarith) h2,?_⟩
  field_simp
  linarith

theorem oneStep_of_four_channel_crt (ch : ℕ → Fin 4)
    (splitY : gapCov Y l = signedRest Y l p + zoneRPos Y l p)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : (oldChannelCov Y X l ch 0 - γ * gapCov X l) + oldChannelCov Y X l ch 1 -
      zoneRPos Y l p ≤ energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v))
    (pay : zoneRPos Y l p + γ * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) : OneStep X Y p l β := by
  refine ⟨u,v,r,γ,a,b,hu,hv,hs,hr,hr1,hg,ha,hb,?_,pay⟩
  linarith only [gapCov_eq_four_channel_old_mean_sub_mean_shift X Y l ch,splitY,sink,contract]

/-- Every incoming prime, even without choosing its generated index. -/
theorem oneStep_of_four_channel_crt_and_gamma_nat (hp : p.Prime) (h5 : 5 ≤ p)
    (ch : ℕ → Fin 4) (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : (oldChannelCov Y X l ch 0 - gammaNat p * gapCov X l) +
      oldChannelCov Y X l ch 1 - zoneRPos Y l p ≤
        energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v))
    (pay : zoneRPos Y l p + gammaNat p * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) : OneStep X Y p l β := by
  refine oneStep_of_four_channel_crt ch ?_ hu hv hs hr hr1
    (pow_pos (retention h5).1 2) ha hb sink contract pay
  rw [(beta_eff_three_zone_split hp h5 Y l).1]
  unfold signedRest zoneRPos
  rw [add_assoc (_ + _)]
  congr 1
  simp only [zoneSumR,zoneSum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [min_add_max]

theorem four_channel_twin_transfer {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ} {α : ℚ}
    (anchor : 17 ≤ genPrimeAt n₀) (H : WakeEvolution n₀ D μ β)
    (window : WindowReadout n₀ D μ β) (budget : α ≤ β) (base : BasePass n₀ D μ α)
    (rows : ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l * μ (n+1) ≤ 13/20 →
      let p := genPrimeAt (n+1)
      let X := D n
      let Y := D (n+1)
      ∃ (ch : ℕ → Fin 4) (u v : ℕ) (r a b : ℚ), 0 < u ∧ 0 < v ∧ u+v < twinArcA p ∧
        0 < r ∧ r < 1 ∧ 0 < a ∧ 0 < b ∧
        oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤ (meanGain Y l - meanGain X l)^2 ∧
        (oldChannelCov Y X l ch 0 - gammaNat p * gapCov X l) +
          oldChannelCov Y X l ch 1 - zoneRPos Y l p ≤
            energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v) ∧
        zoneRPos Y l p + gammaNat p * (α * energy X l) ≤ α * energy Y l +
          energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) :
    ∀ K : ℕ, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k ∧ Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  refine twin_of_inductive_transfer anchor H window budget base ?_
  intro n hn l hl ht
  have h5 := H.stage n hn
  obtain ⟨ch,u,v,r,a,b,hu,hv,hs,hr,hr1,ha,hb,hm,hc,hp⟩ := rows n hn l hl ht
  exact oneStep_of_four_channel_crt ch (incoming_split D l n h5) hu hv hs hr hr1
    (pow_pos (retention h5).1 2) ha hb hm hc hp

theorem payment_cushion (h5 : 5 ≤ p) (hβ : 0 ≤ β)
    (hs : energy X l ≤ gammaNat p * energy Y l) :
    (1-gammaNat p * (1-2/(p:ℚ))^2) * β * energy Y l =
      β * (1-(1-2/(p:ℚ))^4) * energy Y l ∧
    2/(p:ℚ) * β * energy Y l ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l ∧
    β * (1-(1-2/(p:ℚ))^4) * energy Y l ≤
      β * energy Y l - gammaNat p * (β * energy X l) := by
  obtain ⟨hl,hr⟩ := retention h5
  have hd := pow_le_of_le_one hl.le hr.le (by norm_num : 4 ≠ 0)
  have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (1-2/(p:ℚ))) hβ)
  unfold gammaNat at *
  refine ⟨by ring,?_,by linarith only [ht]⟩
  rw [mul_comm _ β]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hd]) hβ)
    (sq_nonneg _)

theorem production_cushion (h5 : 5 ≤ p) (he : 0 < energy Y l)
    (hs : energy X l ≤ gammaNat p * energy Y l) :
    0 < 4/(13*(p:ℚ)) * energy Y l ∧
    4/(13*(p:ℚ)) * energy Y l ≤ 2/13 * (1-(1-2/(p:ℚ))^4) * energy Y l ∧
    2/13 * (1-(1-2/(p:ℚ))^4) * energy Y l ≤
      2/13 * energy Y l - gammaNat p * (2/13 * energy X l) := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hp : (0:ℚ) < p := by linarith
  rw [show 4/(13*(p:ℚ)) = 2/(p:ℚ)*(2/13) by ring]
  exact ⟨by positivity,(payment_cushion h5 (by norm_num : (0:ℚ) ≤ 2/13) hs).2⟩

theorem zoneR_payment (hp : p.Prime) (h5 : 5 ≤ p) (hβ : 0 ≤ β)
    (hs : energy X l ≤ gammaNat p * energy Y l) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hr1 : r < 1)
    (hR : zoneRPos Y l p ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l) :
    zoneRPos Y l p + gammaNat p * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2)) := by
  have h := hR.trans (payment_cushion h5 hβ hs).2.2
  have hF := floorMass_pos hp hr hr1
  exact (le_sub_iff_add_le.mp h).trans (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (by positivity)))

/-- A strictly positive Channel-0+1 margin permits shrinking both witness weights.
The relative weights 1/8 and 1/5 stay fixed. The tail is paid before rescaling. -/
theorem oneStep_of_strict_channel_margin (hp : p.Prime) (h5 : 5 ≤ p) (ch : ℕ → Fin 4)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (hβ : 0 ≤ β)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 <
      gammaNat p * gapCov X l + zoneRPos Y l p)
    (growth : energy X l ≤ gammaNat p * energy Y l)
    (tail : zoneRPos Y l p ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l) :
    OneStep X Y p l β := by
  let D := gammaNat p * gapCov X l + zoneRPos Y l p -
    (oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1)
  let F := finiteF p p r / (1-r^p)
  let C := -(energy Y l * (F/8 + shortCov p u v/5))
  let t := D / (1 + |C|)
  have hd : 0 < D := sub_pos.mpr contract
  have ht : 0 < t := div_pos hd (by positivity)
  have ha : 0 < t/8 := by positivity
  have hb : 0 < t/5 := by positivity
  refine oneStep_of_four_channel_crt_and_gamma_nat hp h5 ch hu hv hs hr hr1 ha hb sink ?_
    (zoneR_payment hp h5 hβ growth ha hb hr hr1 tail)
  have h : t * C ≤ D := calc
    t * C ≤ t * (1+|C|) := mul_le_mul_of_nonneg_left
      ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)) ht.le
    _ = D := div_mul_cancel₀ _ (by positivity)
  dsimp only [C,F,D] at h
  linarith only [h]

/-- The two marginals use the same cycle, including the wrap at count−1. -/
def survived (D : GapCycle) (a i : ℕ) : ℚ := if a < D.gap (i%D.count) then 1 else 0

def marginal (D : GapCycle) (a : ℕ) := (∑ i ∈ range D.count, survived D a i) / D.count

def rawDelta (D : GapCycle) (a b : ℕ) :=
  (∑ i ∈ range D.count, survived D a i * survived D b (i+1)) / D.count -
    marginal D a * marginal D b

theorem cell_is_weighted_delta (D : GapCycle) (l : ℚ) (a b : ℕ) :
    cell D l a b = D.w l a * D.w l b * rawDelta D a b := by
  have hn : (D.count : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have hx : survived D b D.count = survived D b 0 := by
    have hz : D.count % D.count = 0 % D.count := by simp
    exact congrArg (fun i => if b < D.gap i then (1:ℚ) else 0) hz
  have hs := sum_range_succ' (survived D b) D.count
  rw [sum_range_succ,hx] at hs
  have h (a i : ℕ) : tailAt D l a i = D.w l a * survived D a i := by
    simp only [tailAt,survived,mul_ite,mul_one,mul_zero]
  have ht (i : ℕ) : tailAt D l a i * tailAt D l b (i+1) =
      D.w l a * D.w l b * (survived D a i * survived D b (i+1)) := by rw [h,h]; ring
  unfold cell adjacent rawDelta marginal
  simp only [ht]
  simp only [h,← mul_sum,(add_right_cancel hs).symm]
  field_simp

theorem unit_cell_eq_rawDelta (D : GapCycle) (l : ℚ) (a b : ℕ)
    (ha : D.w l a = 1) (hb : D.w l b = 1) :
    cell D l a b = rawDelta D a b := by rw [cell_is_weighted_delta,ha,hb,one_mul,one_mul]

def islandQ (Δ A B : ℚ) := (Δ+A*B)/(A*B)

theorem zoneS_island_three_factor_ratio_identity {A B C D ΔX ΔY : ℚ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hx : ΔX ≠ 0) :
    (islandQ ΔY C D - 1) / (islandQ ΔX A B - 1) = ΔY / ΔX * ((A*B)/(C*D)) := by
  have sub (x y z : ℚ) (h : y*z ≠ 0) : islandQ x y z - 1 = x / (y*z) := by
    rw [islandQ,add_div,div_self h,add_sub_cancel_right]
  rw [sub _ _ _ (mul_pos hc hd).ne',sub _ _ _ (mul_pos ha hb).ne']
  field_simp

theorem cycle_island_ratio (a b : ℕ) (ha : 0 < marginal X a) (hb : 0 < marginal X b)
    (hc : 0 < marginal Y a) (hd : 0 < marginal Y b) (hx : rawDelta X a b ≠ 0) :
    let Q := fun D => islandQ (rawDelta D a b) (marginal D a) (marginal D b)
    (Q Y-1)/(Q X-1) = rawDelta Y a b / rawDelta X a b *
      ((marginal X a * marginal X b)/(marginal Y a * marginal Y b)) :=
  zoneS_island_three_factor_ratio_identity ha hb hc hd hx

/-- Energy scaling alone cannot control the positive far tail on arbitrary cycles.
At p=19, two adjacent gaps reach threshold 7 with a single nonzero increment. -/
theorem payment_requires_tail_control :
    ∃ X Y : GapCycle, 0 < energy Y 1 ∧ energy X 1 ≤ gammaNat 19 * energy Y 1 ∧
      2/13 * energy Y 1 + energy Y 1 * (1/8 * floorMass 19 (1/2) + 1/5 * (4/(19-2:ℚ)^2)) <
      zoneRPos Y 1 19 + gammaNat 19 * (2/13 * energy X 1) := by
  let X : GapCycle := ⟨8,1,fun _ => 1,fun _ _ => 0,by norm_num,
    fun _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ _ => le_rfl⟩
  let Y : GapCycle := ⟨8,7,fun i => if i < 2 then 7 else 1,fun _ i => if i = 6 then 1 else 0,
    by norm_num,fun _ _ => by split <;> norm_num, fun _ _ _ => by split <;> norm_num⟩
  have hx : energy X 1 = 0 := by simp [X,energy,moment,gain,tailAt]
  have hy : energy Y 1 = 1/16 := by
    simp only [Y,energy,moment,gain,tailAt,sum_range_succ,sum_range_zero]
    norm_num
  have hc : cell Y 1 6 6 = 1/16 := by
    simp only [cell,adjacent,Y,tailAt,sum_range_succ,sum_range_zero]
    norm_num
  have hz : cell Y 1 6 6 ≤ zoneRPos Y 1 19 := by
    have h : 6 ∈ range Y.K := mem_range.mpr (by norm_num [Y])
    have hr : zoneR 19 6 6 := by norm_num [zoneR,twinArcB,twinArcA]
    unfold zoneRPos zoneSumR zoneSum
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => ?_) h)
    · refine le_trans ?_ (single_le_sum (fun _ _ => ?_) h)
      · rw [ite_eq_left hr]; exact le_max_right _ _
      · split <;> simp
    · split <;> simp
  rw [hc] at hz
  refine ⟨X,Y,?_,?_,?_⟩ <;> norm_num [hx,hy,gammaNat,floorMass]
  linarith

end
end ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT
