import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import TwinPrimes.Research.TwinContinuousTiltCerts.Post17TiltCertificates
import TwinPrimes.Research.TwinContinuousTiltCerts.TwinContinuousTiltPolyCertVerifier
import TwinPrimes.Research.TwinZeroTailAndTwoMergeLocks.PureRatTwoMergeSurplusAndCh2Multiplicity
import TwinPrimes.Research.TwinZeroTailAndTwoMergeLocks.ZeroTailFourChannelBypass
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
open Finset TwinZeroTailAndTwoMergeLocks TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
open TwinGrowthAndResonanceLocks TwinInductiveFqFloor

variable {X Y : GapCycle} {p W : ℕ} {r : TiltLift} {t l : ℚ}

def gapSum (X : GapCycle) (l : ℚ) := ∑ i ∈ range X.count, gain X l i

def pairDet (X : GapCycle) (l : ℚ) :=
  X.count * (∑ i ∈ range X.count, gain X l i * gain X l (i+1)) - gapSum X l ^ 2

def oldRaw (Y X : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) (c : Fin 4) :=
  ∑ i ∈ channelSet Y ch c, (X.count * gain Y l i - gapSum X l) *
    (X.count * gain Y l (i+1) - gapSum X l)

def rawShift (X : GapCycle) (l : ℚ) (p : ℕ) :=
  2 * gapSum X l + ∑ i ∈ range X.count,
    (twoMergeMult p (widthAt X i) (widthAt X (i+1)) : ℚ) * pairSurplus X l i

def shiftFloor (X : GapCycle) (l : ℚ) (p : ℕ) :=
  2/((p:ℚ)-2)*meanGain X l + twoMergeSurplus X l p

def noTailGap (M : MergePartition X Y p) (l : ℚ) :=
  gammaNat p * gapCov X l -
    (oldChannelCov Y X l (mergeChannel M) 0 + oldChannelCov Y X l (mergeChannel M) 1)

def sinkGap (M : MergePartition X Y p) (l : ℚ) :=
  shiftFloor X l p ^ 2 -
    (oldChannelCov Y X l (mergeChannel M) 2 + oldChannelCov Y X l (mergeChannel M) 3)

theorem gapSum_mean (X : GapCycle) (l : ℚ) :
    gapSum X l = meanGain X l * X.count := by
  rw [meanGain_sum,div_mul_cancel₀ _ (by exact_mod_cast X.pos.ne')]
  rfl

theorem pairDet_cov (X : GapCycle) (l : ℚ) :
    pairDet X l = gapCov X l * (X.count:ℚ)^2 := by
  rw [gapCov,adjacent,cyclic_gain_sum,div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast X.pos.ne'))]
  unfold pairDet gapSum
  rw [sq]

theorem raw_old_cov (X Y : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) (c : Fin 4) :
    oldRaw Y X l ch c = oldChannelCov Y X l ch c * Y.count * (X.count:ℚ)^2 := by
  rw [oldChannelCov,div_mul_cancel₀ _ (by exact_mod_cast Y.pos.ne'),sum_mul,oldRaw]
  refine sum_congr rfl fun i _ => ?_
  rw [gapSum_mean]
  ring

theorem raw_shift_eq (M : MergePartition X Y p) (hp : 5 ≤ p) (l : ℚ) :
    rawShift X l p = shiftFloor X l p * Y.count := by
  have hc : (Y.count:ℚ) = ((p:ℚ)-2)*X.count := by
    rw [M.count,Nat.cast_mul,Nat.cast_sub (by linarith : 2 ≤ p),Nat.cast_ofNat]
  have hp' : (5:ℚ) ≤ p := by exact_mod_cast hp
  have hd : (p:ℚ)-2 ≠ 0 := by linarith
  have hy : ((p:ℚ)-2)*X.count ≠ 0 := by rw [← hc]; exact_mod_cast Y.pos.ne'
  rw [shiftFloor,rawShift,gapSum_mean,hc,add_mul,twoMergeSurplus,div_mul_cancel₀ _ hy]
  congr 1
  field_simp

/-- The physical input consists of equalities of the cleared polynomials.
The four channels all come from one actual merge, including its cyclic seam. -/
def MomentMatch (M : MergePartition X Y p) (r : TiltLift) (l t : ℚ) : Prop :=
  let a := (X.count:ℚ)
  let b := (Y.count:ℚ)
  let f := oldRaw Y X l (mergeChannel M)
  let B := gapSum Y l
  r.prime = p ∧ r.count = Y.count ∧
  b * (b * ((p:ℚ)-2)^2 * pairDet X l - (p:ℚ)^2 * (f 0 + f 1)) =
    noRatio r t * ((p:ℚ)^2 * a^2 * B^2) ∧
  a^2 * rawShift X l p ^ 2 - b * (f 2 + f 3) = sinkRatio r t * (a^2 * B^2) ∧
  -pairDet Y l = negRatio r t * B^2

theorem moment_match_transfer {M : MergePartition X Y p} (hp : 5 ≤ p)
    (h : MomentMatch M r l t) :
    noTailGap M l = noRatio r t * energy Y l ∧
    sinkGap M l = sinkRatio r t * energy Y l ∧
    -gapCov Y l = negRatio r t * energy Y l := by
  obtain ⟨_,_,hd,hs,hn⟩ := h
  have hx : (0:ℚ) < X.count := by exact_mod_cast X.pos
  have hy : (0:ℚ) < Y.count := by exact_mod_cast Y.pos
  have hp' : (0:ℚ) < p := by exact_mod_cast (show 0 < p by linarith)
  have he : energy Y l = (meanGain Y l)^2 := rfl
  have hg : gammaNat p * (p:ℚ)^2 = ((p:ℚ)-2)^2 := by
    rw [gammaNat,← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hp'.ne']
  rw [pairDet_cov,raw_old_cov,raw_old_cov,gapSum_mean,← hg] at hd
  rw [raw_shift_eq M hp,raw_old_cov,raw_old_cov,gapSum_mean] at hs
  rw [pairDet_cov,gapSum_mean] at hn
  rw [noTailGap,sinkGap,he]
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ (show (p:ℚ)^2 * (X.count:ℚ)^2 * (Y.count:ℚ)^2 ≠ 0 by positivity)
    linarith only [hd]
  · apply mul_right_cancel₀ (show (X.count:ℚ)^2 * (Y.count:ℚ)^2 ≠ 0 by positivity)
    linarith only [hs]
  · apply mul_right_cancel₀ (show (Y.count:ℚ)^2 ≠ 0 by positivity)
    linarith only [hn]

def StrictMargins (M : MergePartition X Y p) (l : ℚ) : Prop :=
  energy Y l / 625 < noTailGap M l ∧ energy Y l / 800 < sinkGap M l ∧
    energy Y l / 100 < -gapCov Y l

theorem post17_geometric_margins {M : MergePartition X Y p} (hp : 5 ≤ p)
    (hr : r ∈ post17) (ht : 0 ≤ t) (hi : t ≤ maxTilt r)
    (h : MomentMatch M r l t) (he : 0 < energy Y l) : StrictMargins M l := by
  obtain ⟨hd,hs,hn⟩ := moment_match_transfer hp h
  obtain ⟨ha,hb,hc⟩ := post17_continuous_tilt_certificates r hr t ht hi
  have hz : 0 ≤ tiltCost r := by unfold tiltCost gridCost; positivity
  rw [StrictMargins,hd,hs,hn]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right (ha.trans_le (sub_le_self _ hz)) he]
  · linarith only [mul_lt_mul_of_pos_right (hb.trans_le (sub_le_self _ hz)) he]
  · linarith only [mul_lt_mul_of_pos_right (hc.trans_le (sub_le_self _ hz)) he]

variable {A e g : ℚ}

theorem mean_bounds (D : GapCycle)
    (h : ∀ i, GainBounds A e (gain D l i) (gain D g i)) :
    GainBounds A e (meanGain D l) (meanGain D g) := by
  have hn : (0:ℚ) < D.count := by exact_mod_cast D.pos
  rw [GainBounds,meanGain_sum,meanGain_sum,← sub_div,← sum_sub_distrib]
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) hn.le,
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => (h i).2.1) hn.le,?_,?_⟩
  · rw [div_le_iff₀ hn,mul_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range D.count) fun i _ => (h i).2.2.1)
  · rw [div_le_iff₀ hn,mul_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range D.count) fun i _ => (h i).2.2.2)

theorem centered_error (D : GapCycle) {b c : ℚ} (hb : GainBounds A e b c)
    (h : ∀ i, GainBounds A e (gain D l i) (gain D g i))
    (S : Finset ℕ) (hs : S ⊆ range D.count) :
    |(∑ i ∈ S, (gain D l i-b)*(gain D l (i+1)-b)) / D.count -
     (∑ i ∈ S, (gain D g i-c)*(gain D g (i+1)-c)) / D.count| ≤ 2*e*A := by
  have hn : (0:ℚ) < D.count := by exact_mod_cast D.pos
  have hA : 0 ≤ A := hb.1.trans (hb.2.1.trans hb.2.2.1)
  have he : 0 ≤ e := (sub_nonneg.mpr hb.2.1).trans hb.2.2.2
  have hk (i : ℕ) := centered_bound (h i) hb
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm _ (D.count:ℚ)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    product_error (hk i).1 (hk (i+1)).2.1 (hk i).2.2 (hk (i+1)).2.2).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans (card_range _).le)
    (by positivity)

theorem covariance_error (D : GapCycle)
    (h : ∀ i, GainBounds A e (gain D l i) (gain D g i)) :
    |gapCov D l - gapCov D g| ≤ 2*e*A := by
  have hc := centered_error D (mean_bounds D h) h (range D.count) (Subset.refl _)
  simpa only [centered_cycle,sub_self,zero_pow (by norm_num : 2 ≠ 0),add_zero] using hc

theorem shift_error (M : MergePartition X Y p) (P : PairPlacement M W)
    (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (hl : 0 ≤ l) (hg : 0 ≤ g) (ml : Monotone (X.w l)) (mg : Monotone (X.w g))
    (hx : ∀ i, GainBounds A e (gain X l i) (gain X g i))
    (hy : ∀ i, GainBounds A e (gain Y l i) (gain Y g i))
    (hw : ∀ i, let w := widthAt X i + widthAt X (i+1)
      GainBounds A e (widthGain X l w) (widthGain X g w)) :
    |shiftFloor X l p ^ 2 - shiftFloor X g p ^ 2| ≤ 8*e*A := by
  have hm := mean_bounds X hx
  have he : 0 ≤ e := (sub_nonneg.mpr hm.2.1).trans hm.2.2.2
  have hv := centered_bound (mean_bounds Y hy) hm
  have h1 : |shiftFloor X l p| ≤ A :=
    (sq_le_sq.mp (mean_shift_twoMerge_lower hp h5 hc hl M P ml)).trans hv.1
  have h2 : |shiftFloor X g p| ≤ A :=
    (sq_le_sq.mp (mean_shift_twoMerge_lower hp h5 hc hg M P mg)).trans hv.2.1
  have hd (i : ℕ) : |pairSurplus X l i - pairSurplus X g i| ≤ 3*e := by
    have h := hw i
    have h' := hx i
    have h'' := hx (i+1)
    rw [gain_by_width,gain_by_width] at h' h''
    unfold pairSurplus
    rw [abs_le]
    constructor <;> linarith only [h.2.1,h.2.2.2,h'.2.1,h'.2.2.2,h''.2.1,h''.2.2.2,he]
  have hn : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hx' : (0:ℚ) < X.count := by exact_mod_cast X.pos
  have h3 : |twoMergeSurplus X l p - twoMergeSurplus X g p| ≤ 3*e := by
    have hp' : 0 < ((p:ℚ)-2)*X.count := mul_pos (by linarith) hx'
    rw [twoMergeSurplus,twoMergeSurplus,← sub_div,abs_div,abs_of_pos hp',div_le_iff₀ hp',
      ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _i ∈ range X.count, 2*(3*e)) (sum_le_sum fun i _ => ?_) ?_
    · rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast (pair_multiplicities_le_two hp h5 _ _).1) (hd i)
        (abs_nonneg _) (by norm_num)
    · rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left (show (2:ℚ) ≤ p-2 by linarith)
        (mul_nonneg hx'.le he)]
  have h4 : |shiftFloor X l p - shiftFloor X g p| ≤ 4*e := by
    have hu : 2/((p:ℚ)-2) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hh : 0 ≤ 2/((p:ℚ)-2) := div_nonneg (by norm_num) (by linarith)
    rw [shiftFloor,shiftFloor,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hh,abs_of_nonneg (sub_nonneg.mpr hm.2.1)]
    linarith only [h3,mul_le_mul hu hm.2.2.2 (sub_nonneg.mpr hm.2.1) one_pos.le]
  rw [sq,sq,show 8*e*A = 2*(4*e)*A by ring]
  exact product_error h1 h2 h4 h4

theorem margin_losses (M : MergePartition X Y p) (h5 : 5 ≤ p)
    (hx : ∀ i, GainBounds A e (gain X l i) (gain X g i))
    (hy : ∀ i, GainBounds A e (gain Y l i) (gain Y g i))
    (hs : |shiftFloor X l p ^ 2 - shiftFloor X g p ^ 2| ≤ 8*e*A) :
    noTailGap M l - noTailGap M g ≤ 20*e*A ∧
    sinkGap M l - sinkGap M g ≤ 20*e*A ∧
    -gapCov Y l - -gapCov Y g ≤ 20*e*A := by
  have hγ : 0 ≤ gammaNat p := sq_nonneg _
  have hu : gammaNat p ≤ 1 := by
    obtain ⟨h1,h2⟩ := retention h5
    unfold gammaNat
    nlinarith only [h1,h2]
  have hcov := (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (covariance_error X hx)).1 hγ).trans
    (mul_le_of_le_one_left ((abs_nonneg _).trans (covariance_error X hx)) hu)
  have ho (i : Fin 4) :
      oldChannelCov Y X g (mergeChannel M) i - oldChannelCov Y X l (mergeChannel M) i ≤ 2*e*A :=
    (abs_sub_le_iff.mp (centered_error Y (mean_bounds X hx) hy
      (channelSet Y (mergeChannel M) i) (filter_subset _ _))).2
  have he := (abs_nonneg _).trans hs
  have hh := (abs_sub_le_iff.mp (covariance_error Y hy)).2
  unfold noTailGap sinkGap
  refine ⟨?_,?_,?_⟩
  · linarith only [hcov,he,ho 0,ho 1]
  · linarith only [(le_abs_self _).trans hs,he,ho 2,ho 3]
  · linarith only [he,hh]

def ReadWidths (X : GapCycle) (r : TiltLift) (l g t : ℚ) : Prop :=
  ∀ d ≤ r.width, widthGain X l d = idealGain t d ∧ widthGain X g d = gridGain t d

def maxGain (r : TiltLift) (t : ℚ) := gainCap r * t
def gainDrift (r : TiltLift) (t : ℚ) := ((r.width:ℚ)/10^20)*maxGain r t

theorem width_read {d : ℕ} (hw : ReadWidths X r l g t)
    (ht : 0 ≤ t) (hi : t ≤ maxTilt r) (hd : d ≤ r.width) :
    GainBounds (maxGain r t) (gainDrift r t) (widthGain X l d) (widthGain X g d) := by
  rw [(hw d hd).1,(hw d hd).2]
  exact ⟨(grid_gain_control t ht d).1,width_error ht hi hd⟩

theorem post17_grid_margins (M : MergePartition X Y p) (P : PairPlacement M W)
    (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (hl : 0 ≤ l) (hg : 0 ≤ g) (ml : Monotone (X.w l)) (mg : Monotone (X.w g))
    (hr : r ∈ post17) (ht : 0 ≤ t) (hi : t ≤ maxTilt r)
    (hw : ReadWidths X r l g t) (h : MomentMatch M r l t)
    (hwx : ∀ i, widthAt X i + widthAt X (i+1) ≤ r.width)
    (hwy : ∀ i, widthAt Y i ≤ r.width) (he : 0 < energy Y g) :
    StrictMargins M g := by
  have wy : ReadWidths Y r l g t := by
    intro d hd
    unfold widthGain
    rw [M.same]
    exact hw d hd
  let A := maxGain r t
  let e := gainDrift r t
  have hx (i : ℕ) : GainBounds A e (gain X l i) (gain X g i) := by
    rw [gain_by_width,gain_by_width]
    exact width_read hw ht hi ((Nat.le_add_right _ _).trans (hwx i))
  have hy (i : ℕ) : GainBounds A e (gain Y l i) (gain Y g i) := by
    rw [gain_by_width,gain_by_width]
    exact width_read wy ht hi (hwy i)
  have hh := shift_error M P hp h5 hc hl hg ml mg hx hy
    (fun i => width_read hw ht hi (hwx i))
  have hcost : 20*e*A = gridCost r.width (gainCap r)*t^2 := by
    unfold e A gainDrift maxGain gridCost
    ring
  obtain ⟨hD,hS,hC⟩ := margin_losses M h5 hx hy hh
  rw [hcost] at hD hS hC
  have hm := mean_bounds Y hy
  have hE : energy Y g ≤ energy Y l := pow_le_pow_left₀ hm.1 hm.2.1 _
  have hT : t^2 ≤ energy Y g := by
    apply pow_le_pow_left₀ ht (show t ≤ meanGain Y g from ?_)
    rw [meanGain_sum,le_div_iff₀ (by exact_mod_cast Y.pos : (0:ℚ) < Y.count),mul_comm]
    have hu (i : ℕ) : t ≤ gain Y g i := by
      rw [gain_by_width,(wy _ (hwy i)).2]
      exact gridGain_floor t ht _ (Y.covers _ (Nat.mod_lt i Y.pos)).1
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range Y.count) fun i _ => hu i)
  have hne := (he.trans_le hE).ne'
  obtain ⟨hd,hs,hn⟩ := moment_match_transfer h5 h
  obtain ⟨ha,hb,hc'⟩ := post17_continuous_tilt_certificates r hr t ht hi
  rw [← mul_div_cancel_right₀ (noRatio r t) hne,← hd] at ha
  rw [← mul_div_cancel_right₀ (sinkRatio r t) hne,← hs] at hb
  rw [← mul_div_cancel_right₀ (negRatio r t) hne,← hn] at hc'
  refine ⟨?_,?_,?_⟩
  · linarith only [grid_transfer (by norm_num) he hE hT le_rfl ha hD]
  · linarith only [grid_transfer (by norm_num) he hE hT le_rfl hb hS]
  · linarith only [grid_transfer (by norm_num) he hE hT le_rfl hc' hC]

theorem step_from_margins {β : ℚ} (M : MergePartition X Y p) (P : PairPlacement M W)
    (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p) (hl : 0 ≤ l) (hb : 0 ≤ β)
    (mono : Monotone (X.w l)) (prev : gapCov X l ≤ β * energy X l)
    (h : StrictMargins M l) : gapCov Y l ≤ β * energy Y l := by
  obtain ⟨hd,hs,_⟩ := h
  have he : 0 ≤ energy Y l := sq_nonneg _
  refine step_of_sink_and_noTail_contract h5 hl hb M mono (mergeChannel M) prev ?_ ?_
  · refine le_trans ?_ (mean_shift_twoMerge_lower hp h5 hc hl M P mono)
    exact sub_nonneg.mp ((div_nonneg he (by norm_num : (0:ℚ) ≤ 800)).trans hs.le)
  · exact sub_nonneg.mp ((div_nonneg he (by norm_num : (0:ℚ) ≤ 625)).trans hd.le)

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- The only numerical input at the cycle interface is agreement of the
raw moments and widths. The old-mean inequalities are consequences. -/
theorem generated_grid_step (n : ℕ) (lo : 6 ≤ n) (hi : n ≤ 10)
    (hd : W ∣ genPrimorial n) (M : MergePartition X Y (genPrimeAt (n+1)))
    (P : PairPlacement M W) (a β : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hl : 0 ≤ l) (hg : 0 ≤ g) (ml : Monotone (X.w l)) (mg : Monotone (X.w g))
    (input : ∀ r ∈ post17, r.prime = genPrimeAt (n+1) →
      a * (20*r.period:ℚ) ≤ 13*r.count ∧ ReadWidths X r l g (gridTilt a) ∧
      MomentMatch M r l (gridTilt a) ∧
      (∀ i, widthAt X i + widthAt X (i+1) ≤ r.width) ∧ (∀ i, widthAt Y i ≤ r.width))
    (he : 0 < energy Y g) (prev : gapCov X g ≤ β * energy X g) :
    StrictMargins M g ∧ gapCov Y g ≤ β * energy Y g := by
  obtain ⟨r,hr,_,hp,_,_⟩ := five_generated_lifts n lo hi
  obtain ⟨ha',hw,hm,hx,hy⟩ := input r hr hp
  have hv := post17_checked hr
  simp only [checkLift,Bool.and_eq_true] at hv
  obtain ⟨ht,ht'⟩ := gridTilt_mem hv.1.1.1 a ha ha'
  have hq := genPrimeAt_prime (n+1)
  have hc : W.Coprime (genPrimeAt (n+1)) := by
    apply Nat.Coprime.coprime_dvd_left hd
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd,(genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hq]
    exact not_le_of_gt (genPrimeAt_step_lt n)
  have h5 : 5 ≤ genPrimeAt (n+1) :=
    genPrimeAt_small_values.2.1 ▸ genPrimeAt_strictMono.monotone (show 2 ≤ n+1 by linarith)
  have h := post17_grid_margins M P hq h5 hc hl hg ml mg hr ht ht' hw hm hx hy he
  exact ⟨h,step_from_margins M P hq h5 hc hg hb mg prev h⟩

theorem homogeneous_at_right (f : ℤ × ℤ → ℤ) (b : ℚ)
    (l : List (ℤ × ℤ)) (a : ℤ × ℤ) :
    homogeneous f b 0 (l ++ [a]) = b^l.length * (f a:ℚ) := by
  induction l with
  | nil => simp [homogeneous]
  | cons u l ih =>
    rw [List.cons_append,homogeneous,ih,List.length_append,List.length_singleton,
      zero_pow (Nat.succ_ne_zero _),mul_zero,zero_add,List.length_cons,pow_succ']
    ring

theorem leading_pair (c : TiltPolyCert) (b : ℚ) (hb : 0 < b)
    (l : List (ℤ × ℤ)) (a : ℤ × ℤ) (h : c.coeffs = l ++ [a]) :
    tiltRatio c b (b-b) = (a.1 : ℚ) / a.2 := by
  rw [tiltRatio,h,sub_self,homogeneous_at_right,homogeneous_at_right,
    mul_div_mul_left _ _ (pow_pos hb _).ne']

theorem post17_order50 {r : TiltLift} (hr : r ∈ post17)
    (θ : ℚ) (hl : 0 ≤ θ) (hu : θ ≤ 13/20) :
    let t := gridTilt (θ * r.count / r.period)
    0 ≤ t ∧ t ≤ maxTilt r ∧ 1/625 < noRatio r t - tiltCost r ∧
      1/800 < sinkRatio r t - tiltCost r ∧ 1/100 < negRatio r t - tiltCost r := by
  intro t
  have hv := post17_checked hr
  simp only [checkLift,Bool.and_eq_true] at hv
  have hc := hv.1.1.1
  simp only [checkRange,Bool.and_eq_true,Nat.ble_eq] at hc
  have hp : 0 < r.period := by
    have ht : 0 < tDen r := hc.1.1.1.1.2
    exact Nat.pos_of_ne_zero fun he => by simp [tDen,he] at ht
  have ha : θ * r.count / r.period * (20*r.period:ℚ) ≤ 13*r.count := by
    rw [mul_comm (20:ℚ),← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℚ) r.count)]
  obtain ⟨ht,he⟩ := gridTilt_mem hv.1.1.1 _ (by positivity) ha
  exact ⟨ht,he,post17_continuous_tilt_certificates r hr t ht he⟩

end ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
