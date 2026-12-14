module

public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
public import TwinPrimes.Research.InductiveFq.InductiveTransferCapstone
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks

@[expose] public section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
open TwinInductiveFqFloor Topologies.CoordinateGridTopology
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

variable {X Y : GapCycle} {l : ℚ} {p : ℕ}

/-- The offset is free. The last merge can cross the parent cycle seam. -/
def widthAt (D : GapCycle) (i : ℕ) :=
  D.gap (toGridCoord D.count D.pos i).r_slot

structure MergePartition (X Y : GapCycle) (p : ℕ) where
  cut : ℕ → ℕ
  len : ℕ → ℕ
  count : Y.count = (p-2)*X.count
  same : Y.w = X.w
  step : ∀ i < Y.count, cut (i+1) = cut i + len i
  finish : cut Y.count = cut 0 + p*X.count
  merge : ∀ i < Y.count, Y.gap i = ∑ j ∈ range (len i), widthAt X (cut i+j)

def widthGain (D : GapCycle) (l : ℚ) (a : ℕ) := ∑ i ∈ range a, D.w l i

theorem gain_by_width (D : GapCycle) (l : ℚ) (i : ℕ) :
    gain D l i = widthGain D l (widthAt D i) := by
  have h := (D.covers (i%D.count) (Nat.mod_lt _ D.pos)).2
  unfold gain tailAt widthGain widthAt
  simp only [toGridCoord,← sum_filter]
  have hf : ((range D.K).filter fun a => a < D.gap (i%D.count)) =
      range (D.gap (i%D.count)) := by
    ext a
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun ha => ha.trans_le h
  rw [hf]

theorem gain_by_index (D : GapCycle) (l : ℚ) {i : ℕ} (hi : i < D.count) :
    gain D l i = widthGain D l (D.gap i) := by
  rw [gain_by_width]
  simp only [widthAt,toGridCoord,Nat.mod_eq_of_lt hi]

theorem gain_superadditive (mono : Monotone (X.w l)) (a b : ℕ) :
    widthGain X l a + widthGain X l b ≤ widthGain X l (a+b) := by
  unfold widthGain
  rw [sum_range_add]
  exact add_le_add (le_refl _) (sum_le_sum fun i _ => mono (Nat.le_add_left i a))

theorem gain_of_block (mono : Monotone (X.w l)) (s m : ℕ) :
    (∑ j ∈ range m, gain X l (s+j)) ≤
      widthGain X l (∑ j ∈ range m, widthAt X (s+j)) := by
  induction m with
  | zero => simp [widthGain]
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,gain_by_width X l (s+m)]
    exact (add_le_add ih le_rfl).trans (gain_superadditive mono _ _)

theorem gain_period (X : GapCycle) (l : ℚ) (i : ℕ) :
    gain X l (i+X.count) = gain X l i := by
  simp only [gain_by_width,widthAt,toGridCoord,Nat.add_mod_right]

theorem rotated_sum (f : ℕ → ℚ) (n : ℕ) (hf : ∀ i, f (i+n) = f i) (s : ℕ) :
    ∑ i ∈ range n, f (s+i) = ∑ i ∈ range n, f i := by
  have h := sum_range_add f s n
  rw [Nat.add_comm s n,sum_range_add f n s] at h
  simp only [show ∀ i, f (n+i) = f i from fun i => (Nat.add_comm n i) ▸ hf i] at h
  linarith

theorem merge_total (M : MergePartition X Y p) :
    (∑ i ∈ range Y.count, ∑ j ∈ range (M.len i), gain X l (M.cut i+j)) =
      p * (∑ i ∈ range X.count, gain X l i) := by
  let F := fun n => ∑ i ∈ range n, gain X l i
  have step (i : ℕ) (hi : i ∈ range Y.count) :
      (∑ j ∈ range (M.len i), gain X l (M.cut i+j)) = F (M.cut (i+1)) - F (M.cut i) := by
    rw [M.step i (mem_range.mp hi)]
    unfold F
    rw [sum_range_add,add_sub_cancel_left]
  rw [sum_congr rfl step,sum_range_sub (fun i => F (M.cut i)) Y.count,M.finish]
  suffices h : ∀ k : ℕ, F (M.cut 0 + k * X.count) = F (M.cut 0) + k * F X.count by
    rw [h,add_sub_cancel_left]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    have hadd (a : ℕ) : F (a+X.count) = F a + F X.count := by
      unfold F
      rw [sum_range_add,rotated_sum _ _ (gain_period X l)]
    rw [hadd,ih,Nat.cast_succ]
    ring

def deltaSup (X Y : GapCycle) (l : ℚ) (p : ℕ) :=
  meanGain Y l - (p:ℚ)/(p-2)*meanGain X l

theorem deltaSup_expansion (h5 : 5 ≤ p) (M : MergePartition X Y p) :
    deltaSup X Y l p =
      (∑ i ∈ range Y.count, (gain Y l i -
        ∑ j ∈ range (M.len i), gain X l (M.cut i+j))) / Y.count := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have h2 : (0:ℚ) < p-2 := by linarith
  have hx : (0:ℚ) < X.count := by exact_mod_cast X.pos
  rw [deltaSup,meanGain_sum,meanGain_sum,sum_sub_distrib,merge_total M,M.count,
    Nat.cast_mul,Nat.cast_sub (by linarith : 2 ≤ p),Nat.cast_ofNat]
  field_simp

theorem meanGain_superadditivity_surplus (h5 : 5 ≤ p) (M : MergePartition X Y p)
    (mono : Monotone (X.w l)) :
    meanGain Y l = (p:ℚ)/(p-2)*meanGain X l + deltaSup X Y l p ∧
    0 ≤ deltaSup X Y l p := by
  refine ⟨by unfold deltaSup; ring,?_⟩
  rw [deltaSup_expansion h5 M]
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
  rw [gain_by_index Y l (mem_range.mp hi),M.merge i (mem_range.mp hi)]
  simpa only [widthGain,M.same] using
    (show (∑ j ∈ range (M.len i), gain X l (M.cut i+j)) ≤
       ∑ a ∈ range (∑ j ∈ range (M.len i), widthAt X (M.cut i+j)), X.w l a
       from gain_of_block mono _ _)

theorem energy_surplus_identity (hl : 0 ≤ l) (h5 : 5 ≤ p) (M : MergePartition X Y p)
    (mono : Monotone (X.w l)) :
    energy Y l - energy X l / gammaNat p =
      2*((p:ℚ)/(p-2))*meanGain X l*deltaSup X Y l p + deltaSup X Y l p ^ 2 ∧
    0 ≤ energy Y l - energy X l / gammaNat p := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have h2 : (0:ℚ) < p-2 := by linarith
  have h0 : (0:ℚ) < p := by linarith
  have hx : 0 ≤ meanGain X l := by
    rw [meanGain_sum]
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun i _ => by
      rw [gain_by_width]
      exact sum_nonneg fun j _ => X.rising l hl j
  obtain ⟨he,hd⟩ := meanGain_superadditivity_surplus h5 M mono
  have hq : gammaNat p = ((p-2:ℚ)/p)^2 := by
    rw [gammaNat,sub_div,div_self h0.ne']
  have e : energy Y l - energy X l / gammaNat p =
      2*((p:ℚ)/(p-2))*meanGain X l*deltaSup X Y l p + deltaSup X Y l p ^ 2 := by
    change meanGain Y l ^ 2 - meanGain X l ^ 2 / gammaNat p = _
    rw [he,hq]
    field_simp
    ring
  exact ⟨e,e.symm ▸ (show 0 ≤ 2*((p:ℚ)/(p-2))*meanGain X l*deltaSup X Y l p +
    deltaSup X Y l p ^ 2 by positivity)⟩

theorem energy_growth_of_nondecreasing_merge_partition (h5 : 5 ≤ p) (hl : 0 ≤ l)
    (M : MergePartition X Y p) (mono : Monotone (X.w l)) :
    energy X l ≤ gammaNat p * energy Y l := by
  have h := sub_nonneg.mp (energy_surplus_identity hl h5 M mono).2
  rw [mul_comm]
  exact (div_le_iff₀ (pow_pos (retention h5).1 2)).mp h

theorem oneStep_of_merge_partition_three_bounds {β r : ℚ} {u v : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ch : ℕ → Fin 4)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (hβ : 0 ≤ β)
    (hl : 0 ≤ l) (M : MergePartition X Y p) (mono : Monotone (X.w l))
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 <
      gammaNat p * gapCov X l + zoneRPos Y l p)
    (tail : zoneRPos Y l p ≤ β * (1-(1-2/(p:ℚ))^4) * energy Y l) :
    OneStep X Y p l β :=
  oneStep_of_strict_channel_margin hp h5 ch hu hv hs hr hr1 hβ sink contract
    (energy_growth_of_nondecreasing_merge_partition h5 hl M mono) tail

end
end ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
