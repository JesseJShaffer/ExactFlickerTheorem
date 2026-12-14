module

public import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
public import TwinPrimes.Research.InductiveFq.InductiveTransferCapstone
public import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import TwinPrimes.TwinWaveFunctions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks

@[expose] public section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
open TwinInductiveFqFloor TwinPrimes.TwinWaveFunctions
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

variable {X Y : GapCycle} {l r β : ℚ} {p : ℕ}

def jointAt (Y : GapCycle) (l : ℚ) (a b i : ℕ) :=
  tailAt Y l a i * tailAt Y l b (i+1)

def T0 (Y : GapCycle) (l : ℚ) (p : ℕ) :=
  (∑ i ∈ range Y.count, ∑ a ∈ range Y.K, ∑ b ∈ range Y.K,
    if zoneR p a b then jointAt Y l a b i else 0) / Y.count

def T1 (Y : GapCycle) (l : ℚ) (p : ℕ) :=
  (∑ i ∈ range Y.count, if twinArcB p ≤ widthAt Y i + widthAt Y (i+1)
    then gain Y l i * gain Y l (i+1) else 0) / Y.count

def pairMoment (Y : GapCycle) (l r : ℚ) :=
  (∑ i ∈ range Y.count, gain Y l i * gain Y l (i+1) *
    r ^ (widthAt Y i + widthAt Y (i+1))) / Y.count

theorem tailAt_nonneg (Y : GapCycle) (hl : 0 ≤ l) (a i : ℕ) : 0 ≤ tailAt Y l a i := by
  unfold tailAt
  split
  · exact Y.rising l hl a
  · exact le_rfl

theorem positive_cell_le_joint (Y : GapCycle) (hl : 0 ≤ l) (a b : ℕ) :
    max 0 (cell Y l a b) ≤ (∑ i ∈ range Y.count, jointAt Y l a b i) / Y.count := by
  have hn : (0:ℚ) < Y.count := by exact_mod_cast Y.pos
  refine max_le (div_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (tailAt_nonneg Y hl a i) (tailAt_nonneg Y hl b (i+1))) hn.le) ?_
  have h : 0 ≤ (∑ i ∈ range Y.count, tailAt Y l a i) *
      (∑ i ∈ range Y.count, tailAt Y l b (i+1)) :=
    mul_nonneg (sum_nonneg fun _ _ => tailAt_nonneg Y hl _ _)
      (sum_nonneg fun _ _ => tailAt_nonneg Y hl _ _)
  unfold cell adjacent jointAt
  rw [sq,div_mul_eq_div_div,div_le_div_iff_of_pos_right hn,div_le_iff₀ hn]
  linarith only [h]

theorem zoneRPos_le_T0 (Y : GapCycle) (hl : 0 ≤ l) (p : ℕ) :
    zoneRPos Y l p ≤ T0 Y l p := by
  unfold T0 zoneRPos zoneSumR zoneSum
  rw [sum_comm (s := range Y.count)]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := range Y.count)]
  refine sum_le_sum fun b _ => ?_
  by_cases h : zoneR p a b
  · simpa only [ite_eq_left h,div_eq_mul_inv,sum_mul] using positive_cell_le_joint Y hl a b
  · simp [h]

theorem T0_le_T1 (Y : GapCycle) (hl : 0 ≤ l) (p : ℕ) : T0 Y l p ≤ T1 Y l p := by
  unfold T0 T1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  split
  · rw [gain,gain,sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    split
    · exact le_refl (jointAt Y l a b i)
    · exact mul_nonneg (tailAt_nonneg Y hl _ _) (tailAt_nonneg Y hl _ _)
  · rename_i h
    apply le_of_eq
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    split
    · rename_i hm
      unfold widthAt Topologies.CoordinateGridTopology.toGridCoord at h
      unfold jointAt tailAt
      unfold zoneR at hm
      split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | exfalso; apply h; linarith
    · rfl

theorem T1_le_power_cost (Y : GapCycle) (hl : 0 ≤ l) (p : ℕ) (hr : 1 < r) :
    T1 Y l p ≤ (r ^ twinArcB p)⁻¹ * pairMoment Y l r := by
  have h0 : 0 < r := zero_lt_one.trans hr
  rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos h0 _),T1,pairMoment,div_mul_eq_mul_div,
    sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  have hn := mul_nonneg (gain_nonneg Y hl i) (gain_nonneg Y hl (i+1))
  split
  · rename_i he
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le he) hn
  · rw [zero_mul]
    exact mul_nonneg hn (pow_pos h0 _).le

theorem zoneRPos_le_exp_markov_pure_rat (Y : GapCycle) (hl : 0 ≤ l) (p : ℕ) (hr : 1 < r) :
    zoneRPos Y l p ≤ T0 Y l p ∧ T0 Y l p ≤ T1 Y l p ∧
    T1 Y l p ≤ (r ^ twinArcB p)⁻¹ * pairMoment Y l r :=
  ⟨zoneRPos_le_T0 Y hl p,T0_le_T1 Y hl p,T1_le_power_cost Y hl p hr⟩

theorem tail_of_rat_cutoff (hl : 0 ≤ l) (hr : 1 < r)
    (cut : (r ^ twinArcB p)⁻¹ * pairMoment Y l r ≤
      β * (1-(1-2/(p:ℚ))^4) * energy Y l) :
    zoneRPos Y l p ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l := by
  obtain ⟨h0,h1,h2⟩ := zoneRPos_le_exp_markov_pure_rat Y hl p hr
  exact h0.trans (h1.trans (h2.trans cut))

/-- The exact covariance tail remains available before any chosen crossover. -/
def TailPayment (Y : GapCycle) (p : ℕ) (l β : ℚ) : Prop :=
  zoneRPos Y l p ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l ∨
    ∃ r : ℚ, 1 < r ∧ (r ^ twinArcB p)⁻¹ * pairMoment Y l r ≤
      β * (1-(1-2/(p:ℚ))^4) * energy Y l

theorem oneStep_with_payment (hp : p.Prime) (h17 : 17 ≤ p) (hl : 0 ≤ l) (hb : 0 ≤ β)
    (M : MergePartition X Y p) (mono : Monotone (X.w l)) (ch : ℕ → Fin 4)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 <
      gammaNat p * gapCov X l + zoneRPos Y l p)
    (tail : TailPayment Y p l β) : OneStep X Y p l β := by
  have h5 : 5 ≤ p := by linarith
  have hs := (twin_span_bounds hp h5).2.1
  refine oneStep_of_merge_partition_three_bounds (u := 1) (v := 1) (r := 1/2) hp h5 ch
    one_pos one_pos (by linarith) (by norm_num) (by norm_num) hb hl M mono sink contract ?_
  rcases tail with h|⟨r,hr,h⟩
  · exact h
  · exact tail_of_rat_cutoff hl hr h

variable {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ}

/-- A zero-energy row already satisfies the target by the kernel zero-gain law.
The strict inequality is needed only on rows with positive energy. -/
def PositiveRows (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l * μ (n+1) ≤ 13/20 →
    let X := D n
    let Y := D (n+1)
    let p := genPrimeAt (n+1)
    0 < energy Y l → Nonempty (MergePartition X Y p) ∧ Monotone (X.w l) ∧
      ∃ ch : ℕ → Fin 4,
        oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤ (meanGain Y l - meanGain X l)^2 ∧
        oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 <
          gammaNat p * gapCov X l + zoneRPos Y l p ∧ TailPayment Y p l β

theorem twins_of_positive_rows (anchor : 17 ≤ genPrimeAt n₀)
    (H : WakeEvolution n₀ D μ β) (window : WindowReadout n₀ D μ β)
    (base : BasePass n₀ D μ β) (rows : PositiveRows n₀ D μ β) :
    ∀ K : ℕ, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k ∧ Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  apply twin_wake_phi_beta_capstone H _ window
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    intro l hl ht
    have he : 0 ≤ energy (D (i+1)) l := sq_nonneg _
    rcases he.eq_or_lt with h|h
    · have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
      rw [zero_gain_cov _ hl hm,hm]
      simp
    obtain ⟨⟨M⟩,mono,ch,hs,hc,htail⟩ := rows i hi l hl ht h
    have hm : μ i ≤ μ (i+1) := by
      rw [H.next i hi]
      exact mul_le_of_le_one_left (H.pos _ (Nat.le.step hi)).le (sub_le_self _ (by positivity))
    have hp := anchor.trans (genPrimeAt_strictMono.monotone (Nat.le.step hi))
    exact inductive_step hp (ih l hl ((mul_le_mul_of_nonneg_left hm hl).trans ht))
      (oneStep_with_payment (genPrimeAt_prime _) hp hl
        (le_trans (by norm_num : (0:ℚ) ≤ 2/13) H.scale) M mono ch hs hc htail)

end
end ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
