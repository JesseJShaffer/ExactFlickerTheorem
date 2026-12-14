module

public import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.OneStepCRT.Lifted163ChannelMultiplicity
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks

@[expose] public section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
open Topologies.CoordinateGridTopology
variable {X Y : GapCycle} {l : ℚ} {p W : ℕ} {ch : ℕ → Fin 4}

def centered (X : GapCycle) (l : ℚ) (i : ℕ) := gain X l i - meanGain X l

theorem centered_lag_one (X : GapCycle) (l : ℚ) :
    (∑ i ∈ range X.count, centered X l i * centered X l (i+1)) / X.count = gapCov X l := by
  simpa only [centered,sub_self,zero_pow (by norm_num : 2 ≠ 0),add_zero] using
    centered_cycle X l (meanGain X l)

theorem ch0_bulk_sub_gammaNat_exact (h5 : 5 ≤ p) :
    gammaCh0 p - gammaNat p = -(12*(p:ℚ)-8)/((p:ℚ)^2*(p-2)) := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hp : (0:ℚ) < p := by linarith
  have hd : (0:ℚ) < p-2 := by linarith
  unfold gammaCh0 gammaNat
  field_simp
  ring

/-- Multiplicity in the rational ring also handles the negative bulk at p = 5. -/
theorem copies_plus_excess (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p) (k x y : ℕ) :
    ((unchanged W p k x y).card : ℚ) = (p:ℚ)-6+resonanceExcess W p k x y := by
  have h := two_strikes hp h5 hc
  let A := struck W p k
  let B := struck W p (k+x)
  let C := struck W p (k+x+y)
  have sub : A ∪ B ∪ C ⊆ range p :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h6 : (A ∪ B ∪ C).card ≤ 6 := by
    have ha : A.card = 2 := h _
    have hb : B.card = 2 := h _
    have hx : C.card = 2 := h _
    linarith [card_union_le A B,card_union_le (A ∪ B) C]
  have hs := card_le_card sub
  rw [card_range] at hs
  unfold unchanged resonanceExcess tripleStrikes
  rw [card_sdiff_of_subset sub,card_range,Nat.cast_sub hs,Nat.cast_sub h6]
  norm_num

/-- Each unchanged child has one parent edge with its two original widths.
Multiplicity counts child indices only. No moment estimate enters the map. -/
structure UnchangedFibers (X Y : GapCycle) (W p : ℕ) (ch : ℕ → Fin 4) where
  start : ℕ → GridCoord W
  parent : ℕ → ℕ
  maps : ∀ j ∈ channelSet Y ch 0, parent j ∈ range X.count
  widths : ∀ j ∈ channelSet Y ch 0, widthAt Y j = widthAt X (parent j) ∧
    widthAt Y (j+1) = widthAt X (parent j+1)
  copies : ∀ i < X.count, ((channelSet Y ch 0).filter fun j => parent j = i).card =
    (unchanged W p ((start i).r_slot+1) (widthAt X i) (widthAt X (i+1))).card

def resE (F : UnchangedFibers X Y W p ch) (l : ℚ) :=
  (∑ i ∈ range X.count, (resonanceExcess W p ((F.start i).r_slot+1)
    (widthAt X i) (widthAt X (i+1)) : ℚ) * (centered X l i * centered X l (i+1))) / Y.count

def bulk (X : GapCycle) (l : ℚ) (p : ℕ) :=
  -(12*(p:ℚ)-8)/((p:ℚ)^2*(p-2)) * gapCov X l

theorem ch0_unchanged_sum (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (M : MergePartition X Y p) (F : UnchangedFibers X Y W p ch) (l : ℚ) :
    oldChannelCov Y X l ch 0 = gammaCh0 p * gapCov X l + resE F l := by
  let f := fun j => (gain Y l j - meanGain X l) * (gain Y l (j+1) - meanGain X l)
  let g := fun i => centered X l i * centered X l (i+1)
  let e := fun i => resonanceExcess W p ((F.start i).r_slot+1) (widthAt X i) (widthAt X (i+1))
  have row (i : ℕ) (hi : i ∈ range X.count) :
      ∑ j ∈ (channelSet Y ch 0).filter (fun j => F.parent j = i), f j =
        ((p:ℚ)-6)*g i + e i*g i := by
    rw [← add_mul,← copies_plus_excess hp h5 hc,← F.copies i (mem_range.mp hi),← nsmul_eq_mul,
      ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    obtain ⟨ha,hb⟩ := F.widths j hj'
    simp only [f,g,centered,gain_by_width,ha,hb,he,widthGain,M.same]
  change (∑ j ∈ channelSet Y ch 0, f j) / Y.count = _
  rw [← sum_fiberwise_of_maps_to F.maps f,sum_congr rfl row,sum_add_distrib,← mul_sum,add_div]
  congr 1
  rw [← centered_lag_one,M.count,Nat.cast_mul,Nat.cast_sub (by linarith : 2 ≤ p),Nat.cast_ofNat]
  unfold gammaCh0
  dsimp only [g]
  rw [div_mul_div_comm]

theorem ch0_bulk_decomposition (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (M : MergePartition X Y p) (F : UnchangedFibers X Y W p ch) (l : ℚ) :
    oldChannelCov Y X l ch 0 - gammaNat p * gapCov X l = bulk X l p + resE F l ∧
    (oldChannelCov Y X l ch 0 ≤ gammaNat p * gapCov X l ↔ resE F l ≤ -bulk X l p) := by
  have h : oldChannelCov Y X l ch 0 - gammaNat p * gapCov X l = bulk X l p + resE F l := by
    rw [ch0_unchanged_sum hp h5 hc M F,bulk,← ch0_bulk_sub_gammaNat_exact h5]
    ring
  exact ⟨h,by constructor <;> intro he <;> linarith⟩

def covLag2 (X : GapCycle) (l : ℚ) :=
  (∑ i ∈ range X.count, centered X l i * centered X l (i+2)) / X.count

def kappa3 (X : GapCycle) (l : ℚ) :=
  (∑ i ∈ range X.count, centered X l i * centered X l (i+1) * centered X l (i+2)) / X.count

def ch1Bulk (X : GapCycle) (l : ℚ) (p : ℕ) :=
  4/((p:ℚ)-2) * ((∑ i ∈ range X.count,
    (widthGain X l (widthAt X i + widthAt X (i+1)) - meanGain X l) *
      centered X l (i+2)) / X.count)

/-- Keep the survey's rounding difference on its own summand. -/
def mergeError (X : GapCycle) (l : ℚ) (i : ℕ) :=
  1 + widthGain X l (widthAt X i + widthAt X (i+1)) -
    (1 + gain X l i) * (1 + gain X l (i+1))

def gridCorrection (X : GapCycle) (l : ℚ) :=
  (∑ i ∈ range X.count, mergeError X l i * centered X l (i+2)) / X.count

theorem centered_period (X : GapCycle) (l : ℚ) (i : ℕ) :
    centered X l (i+X.count) = centered X l i := by rw [centered,centered,gain_period]

theorem ch1_three_gap_with_correction (X : GapCycle) (l : ℚ) (p : ℕ) :
    ch1Bulk X l p = 4/((p:ℚ)-2) * (moment X l * gapCov X l +
      moment X l * covLag2 X l + kappa3 X l + gridCorrection X l) := by
  let z := centered X l
  have hz : (∑ i ∈ range X.count, z (i+2)) = 0 := by
    simp_rw [add_comm _ 2]
    rw [rotated_sum _ _ (centered_period X l)]
    have hn : (X.count:ℚ) ≠ 0 := by exact_mod_cast X.pos.ne'
    simp only [centered,meanGain_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  have h1 : ∑ i ∈ range X.count, z (i+1)*z (i+2) = ∑ i ∈ range X.count, z i*z (i+1) := by
    have h := rotated_sum (fun i => z i*z (i+1)) X.count
      (fun i => by simp only [z,add_right_comm i X.count 1,centered_period]) 1
    simpa only [add_comm 1,← add_assoc] using h
  have row (i : ℕ) :
      (widthGain X l (widthAt X i + widthAt X (i+1)) - meanGain X l) * z (i+2) =
        moment X l * (z (i+1) * z (i+2)) + moment X l * (z i * z (i+2)) +
        z i * z (i+1) * z (i+2) + mergeError X l i * z (i+2) +
        (moment X l * meanGain X l) * z (i+2) := by
    unfold z centered mergeError meanGain
    ring
  unfold ch1Bulk
  congr 1
  rw [sum_congr rfl (fun i _ => row i)]
  simp only [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero,h1,← centered_lag_one,
    covLag2,kappa3,gridCorrection,z,add_div,mul_div_assoc]

def GeometricGain (X : GapCycle) (l : ℚ) : Prop :=
  ∀ a b, 1 + widthGain X l (a+b) = (1 + widthGain X l a)*(1 + widthGain X l b)

theorem ch1_three_gap_exponential_identity (p : ℕ) (h : GeometricGain X l) :
    ch1Bulk X l p = 4/((p:ℚ)-2) *
      (moment X l * gapCov X l + moment X l * covLag2 X l + kappa3 X l) := by
  have gz : gridCorrection X l = 0 := by
    unfold GeometricGain at h
    simp only [gridCorrection,mergeError,gain_by_width,h,sub_self,zero_mul,sum_const_zero,zero_div]
  rw [ch1_three_gap_with_correction,gz,add_zero]

/-- Exact marginal effect of deleting lag two while holding the third moment fixed. -/
theorem negative_lag_strictly_lowers_bulk (h5 : 5 ≤ p) (hl : 0 ≤ l)
    (h : GeometricGain X l) (hneg : covLag2 X l < 0) :
    ch1Bulk X l p < 4/((p:ℚ)-2) * (moment X l * gapCov X l + kappa3 X l) := by
  have hp : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hn : 0 ≤ ∑ i ∈ range X.count, gain X l i :=
    sum_nonneg fun i _ => by rw [gain_by_width]; exact sum_nonneg fun j _ => X.rising l hl j
  have hm : 0 < moment X l := by
    unfold moment
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg hn (Nat.cast_nonneg _))
  rw [ch1_three_gap_exponential_identity p h]
  exact mul_lt_mul_of_pos_left (by linarith only [mul_neg_of_pos_of_neg hm hneg])
    (div_pos (by norm_num) (by linarith))

theorem ch0_bulk_sub_gammaNat_and_ch1_three_gap_identity
    (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p) (M : MergePartition X Y p)
    (F : UnchangedFibers X Y W p ch) (h : GeometricGain X l) :
    gammaCh0 p - gammaNat p = -(12*(p:ℚ)-8)/((p:ℚ)^2*(p-2)) ∧
    oldChannelCov Y X l ch 0 - gammaNat p * gapCov X l = bulk X l p + resE F l ∧
    ch1Bulk X l p = 4/((p:ℚ)-2) *
      (moment X l * gapCov X l + moment X l * covLag2 X l + kappa3 X l) :=
  ⟨ch0_bulk_sub_gammaNat_exact h5,(ch0_bulk_decomposition hp h5 hc M F l).1,
    ch1_three_gap_exponential_identity p h⟩

end
end ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
