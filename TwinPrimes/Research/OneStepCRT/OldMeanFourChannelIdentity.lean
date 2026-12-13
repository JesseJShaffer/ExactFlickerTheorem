module

public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import Topologies.CoordinateGridTopology
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT

@[expose] public section
open Finset TwinWakeAndBitmapRuns Topologies.CoordinateGridTopology

/-- Channels 0, 1, 2, 3 are unchanged, single, bilateral, and one-sided multiple. -/
def channelSet (Y : GapCycle) (ch : ℕ → Fin 4) (c : Fin 4) :=
  (range Y.count).filter fun i => ch i = c

def meanGain (D : GapCycle) (l : ℚ) := moment D l - 1

def oldChannelCov (Y X : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) (c : Fin 4) : ℚ :=
  (∑ i ∈ channelSet Y ch c,
    (gain Y l i - meanGain X l) * (gain Y l (i+1) - meanGain X l)) / Y.count

/-- The next endpoint of the last pair is the first physical slot. -/
theorem gain_grid (D : GapCycle) (l : ℚ) (i : ℕ) :
    gain D l i = gain D l (toGridCoord D.count D.pos i).r_slot := by
  simp only [toGridCoord,gain,tailAt,Nat.mod_mod]

theorem cyclic_gain_sum (D : GapCycle) (l : ℚ) :
    ∑ i ∈ range D.count, gain D l (i+1) = ∑ i ∈ range D.count, gain D l i := by
  have hw := gain_grid D l D.count
  simp only [toGridCoord,Nat.mod_self] at hw
  have hs := sum_range_succ' (gain D l) D.count
  rw [sum_range_succ,hw] at hs
  exact (add_right_cancel hs).symm

theorem four_channel_sum (N : ℕ) (ch : ℕ → Fin 4) (f : ℕ → ℚ) :
    let A := fun c => ∑ i ∈ (range N).filter (fun i => ch i = c), f i
    A 0 + A 1 + A 2 + A 3 = ∑ i ∈ range N, f i := by
  have h := sum_fiberwise (range N) ch f
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty, add_zero] at h
  dsimp only
  rw [add_assoc,add_assoc]
  exact h

theorem meanGain_sum (D : GapCycle) (l : ℚ) :
    meanGain D l = (∑ i ∈ range D.count, gain D l i) / D.count := by
  unfold meanGain moment
  ring

theorem centered_cycle (Y : GapCycle) (l a : ℚ) :
    (∑ i ∈ range Y.count, (gain Y l i - a) * (gain Y l (i+1) - a)) / Y.count =
      gapCov Y l + (meanGain Y l - a)^2 := by
  have hn : (Y.count : ℚ) ≠ 0 := by exact_mod_cast Y.pos.ne'
  have h (i : ℕ) : (gain Y l i - a) * (gain Y l (i+1) - a) =
      gain Y l i * gain Y l (i+1) - a * gain Y l (i+1) - gain Y l i * a + a*a := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,card_range,nsmul_eq_mul,gapCov,adjacent,meanGain_sum,cyclic_gain_sum]
  field_simp
  ring

theorem gapCov_eq_four_channel_old_mean_sub_mean_shift
    (X Y : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) :
    gapCov Y l = oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 +
      oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 -
      (meanGain Y l - meanGain X l)^2 := by
  unfold oldChannelCov channelSet
  rw [← add_div,← add_div,← add_div]
  have h := four_channel_sum Y.count ch
    (fun i => (gain Y l i - meanGain X l) * (gain Y l (i+1) - meanGain X l))
  dsimp only at h
  rw [h,centered_cycle,add_sub_cancel_right]

def channelDrift (Y X : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) (c : Fin 4) : ℚ :=
  (∑ i ∈ channelSet Y ch c, (meanGain X l + meanGain Y l - gain Y l i - gain Y l (i+1))) /
    Y.count

theorem new_mean_channel_shift (Y X : GapCycle) (l : ℚ) (ch : ℕ → Fin 4) (c : Fin 4) :
    oldChannelCov Y Y l ch c = oldChannelCov Y X l ch c +
      (meanGain Y l - meanGain X l) * channelDrift Y X l ch c := by
  unfold oldChannelCov channelDrift
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- TP-GUARD-SURVEY1-01. The channel's endpoint deficit fixes the sign of the correction. -/
theorem channel_zero_sign_flip_iff (Y X : GapCycle) (l : ℚ) (ch : ℕ → Fin 4)
    (h : meanGain X l < meanGain Y l) (h0 : oldChannelCov Y X l ch 0 < 0) :
    (oldChannelCov Y X l ch 0 < 0 ∧ 0 < oldChannelCov Y Y l ch 0) ↔
      -oldChannelCov Y X l ch 0 / (meanGain Y l - meanGain X l) < channelDrift Y X l ch 0 := by
  rw [and_iff_right h0,new_mean_channel_shift Y X,div_lt_iff₀ (sub_pos.mpr h),mul_comm (channelDrift _ _ _ _ _)]
  constructor <;> intro he <;> linarith only [he]

/-- Both cycles have unit increments. Only the common ordered pair (1,2)
is selected. Its endpoints straddle the old mean and lie below the new one. -/
theorem channel_zero_sign_flip_witness :
    ∃ (X Y : GapCycle) (ch : ℕ → Fin 4),
      meanGain X 1 = 3/2 ∧ meanGain Y 1 = 7/3 ∧
      oldChannelCov Y X 1 ch 0 = -1/12 ∧ oldChannelCov Y Y 1 ch 0 = 4/27 := by
  let X : GapCycle := ⟨2,2,fun i => i+1,fun _ _ => 1,by norm_num,
    fun i hi => ⟨Nat.succ_pos _,hi⟩, fun _ _ _ => zero_le_one⟩
  let Y : GapCycle := ⟨3,4,fun i => if i = 2 then 4 else i+1, fun _ _ => 1,by norm_num,
    fun i hi => by split <;> constructor <;> linarith, fun _ _ _ => zero_le_one⟩
  refine ⟨X,Y,fun i => if i = 0 then 0 else 1,?_⟩
  simp only [oldChannelCov,channelSet,meanGain,moment,gain,tailAt,X,Y,
    sum_filter,sum_range_succ,sum_range_zero]
  norm_num

def mergeClass (L R : ℕ) : Fin 4 :=
  if L+R = 0 then 0 else if L+R = 1 then 1 else if 0 < L ∧ 0 < R then 2 else 3

theorem merge_class_exact (L R : ℕ) :
    (mergeClass L R = 0 ∧ L = 0 ∧ R = 0) ∨
    (mergeClass L R = 1 ∧ L+R = 1) ∨
    (mergeClass L R = 2 ∧ 0 < L ∧ 0 < R) ∨
    (mergeClass L R = 3 ∧ 2 ≤ L+R ∧ (L = 0 ∨ R = 0)) := by
  unfold mergeClass
  split
  · exact .inl ⟨rfl,by linarith,by linarith⟩
  split
  · exact .inr (.inl ⟨rfl,by assumption⟩)
  split
  · exact .inr (.inr (.inl ⟨rfl,by assumption⟩))
  · rename_i h0 h1 h2
    refine .inr (.inr (.inr ⟨rfl,?_,?_⟩))
    · have h := Nat.pos_of_ne_zero h0
      exact Nat.succ_le_of_lt (lt_of_le_of_ne h (Ne.symm h1))
    · by_cases hl : L = 0
      · exact .inl hl
      · exact .inr (Nat.eq_zero_of_not_pos (fun hr => h2 ⟨Nat.pos_of_ne_zero hl,hr⟩))

/-- Directed positive distance, with one complete period to return to the same site. -/
def roundStep (T i j : ℕ) : ℕ := if i < j then j-i else T-i+j

/-- All deleted centers encountered strictly before the first surviving neighbor. -/
def skipped (T : ℕ) (old kept : Finset ℕ) (k : ℕ) (back : Bool) : ℕ :=
  let d := fun i => if back then roundStep T i k else roundStep T k i
  ((old \ kept).filter fun i => ∀ j ∈ kept, d i < d j).card

def physicalChannel (T : ℕ) (old kept : Finset ℕ) (k : ℕ) : Fin 4 :=
  mergeClass (skipped T old kept k true) (skipped T old kept k false)

theorem channels_card (I : Finset ℕ) (ch : ℕ → Fin 4) :
    let A := fun c => (I.filter (fun i => ch i = c)).card
    A 0 + A 1 + A 2 + A 3 = I.card := by
  have h := sum_fiberwise I ch (fun _ => (1:ℕ))
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,
    sum_const,smul_eq_mul,mul_one] at h
  dsimp only
  rw [add_assoc,add_assoc]
  exact h

/-- A nearest old center lies before the first survivor exactly when it was deleted.
Strict distance handles the last-to-first seam and one-center cycles. -/
def closest (S : Finset ℕ) (d : ℕ → ℕ) (v : ℕ) :=
  v ∈ S ∧ ∀ i ∈ S, i ≠ v → d v < d i

theorem skipped_zero {S T : Finset ℕ} {d : ℕ → ℕ} {v : ℕ}
    (sub : T ⊆ S) (h : closest S d v) :
    ((S \ T).filter fun i => ∀ j ∈ T, d i < d j).card = 0 ↔ v ∈ T := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro e
    by_contra hn
    exact e v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.1,hn⟩,fun j hj =>
      h.2 j (sub hj) (fun he => hn (he ▸ hj))⟩)
  · intro hv i hi
    obtain ⟨hi',hl⟩ := mem_filter.mp hi
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hi'
    exact (hl v hv).not_ge (h.2 i hs (fun he => ht (he.symm ▸ hv))).le

theorem physical_zero_iff {T k a b : ℕ} {S L : Finset ℕ} (sub : L ⊆ S)
    (left : closest S (fun i => roundStep T i k) a)
    (right : closest S (roundStep T k) b) :
    physicalChannel T S L k = 0 ↔ a ∈ L ∧ b ∈ L := by
  have hz (i j : ℕ) : mergeClass i j = 0 ↔ i = 0 ∧ j = 0 := by
    unfold mergeClass
    split
    · rename_i h
      exact iff_of_true rfl (Nat.add_eq_zero_iff.mp h)
    · rename_i h
      exact iff_of_false (by split_ifs <;> norm_num) (mt Nat.add_eq_zero_iff.mpr h)
  rw [physicalChannel,hz,← skipped_zero sub left,← skipped_zero sub right]
  rfl

end
end ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT
