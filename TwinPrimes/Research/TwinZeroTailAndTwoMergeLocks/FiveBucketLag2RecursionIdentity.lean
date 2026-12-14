import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.Ch0BulkAndCh1ThreeGapIdentity
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
import TwinPrimes.Research.OneStepCRT.Lifted163ChannelMultiplicity
import TwinPrimes.TwinWaveFunctions
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import TwinPrimes.Research.TwinZeroTailAndTwoMergeLocks.PureRatTwoMergeSurplusAndCh2Multiplicity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
noncomputable section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT TwinGrowthAndResonanceLocks
open TwinPrimes.TwinWaveFunctions PrimePulseGenerator.RecursivePrimeWaveBankPromotion

variable {X Y : GapCycle} {l β : ℚ} {p : ℕ}

def spanLen (M : MergePartition X Y p) (i : ℕ) := M.len (i % Y.count)

/-- Unchanged, middle single, outer single, bilateral outer, remaining multiple. -/
def bucketOf (d₀ d₁ d₂ : ℕ) : Fin 5 :=
  if d₀ + d₁ + d₂ = 0 then 0
  else if d₁ = 1 ∧ d₀ + d₂ = 0 then 1
  else if d₁ = 0 ∧ d₀ + d₂ = 1 then 2
  else if 0 < d₀ ∧ 0 < d₂ then 3 else 4

def lagBucket (M : MergePartition X Y p) (i : ℕ) :=
  bucketOf (spanLen M i - 1) (spanLen M (i+1) - 1) (spanLen M (i+2) - 1)

def lagProduct (Y X : GapCycle) (l : ℚ) (i : ℕ) :=
  (gain Y l i - meanGain X l) * (gain Y l (i+2) - meanGain X l)

def bkt (M : MergePartition X Y p) (l : ℚ) (b : Fin 5) :=
  (∑ i ∈ (range Y.count).filter (fun i => lagBucket M i = b), lagProduct Y X l i) / Y.count

theorem centered_lag_two_old_mean (X Y : GapCycle) (l : ℚ) :
    (∑ i ∈ range Y.count, lagProduct Y X l i) / Y.count =
      covLag2 Y l + (meanGain Y l - meanGain X l)^2 := by
  have hn : (Y.count:ℚ) ≠ 0 := by exact_mod_cast Y.pos.ne'
  have hz : ∑ i ∈ range Y.count, centered Y l i = 0 := by
    simp only [centered,meanGain_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  have hz' : ∑ i ∈ range Y.count, centered Y l (i+2) = 0 := by
    simp_rw [add_comm _ 2]
    rw [rotated_sum _ _ (centered_period Y l),hz]
  let d := meanGain Y l - meanGain X l
  have expand (i : ℕ) : lagProduct Y X l i =
      centered Y l i * centered Y l (i+2) + centered Y l i*d +
        d * centered Y l (i+2) + d^2 := by
    unfold lagProduct centered d
    ring
  unfold covLag2
  simp only [expand,sum_add_distrib,← sum_mul,← mul_sum,hz,hz',sum_const,card_range,
    nsmul_eq_mul,mul_zero,zero_mul,add_zero]
  rw [add_div,mul_div_cancel_left₀ _ hn]

theorem covLag2_eq_five_bucket_old_mean_sub_mshift (M : MergePartition X Y p) (l : ℚ) :
    covLag2 Y l = bkt M l 0 + bkt M l 1 + bkt M l 2 + bkt M l 3 + bkt M l 4 -
      (meanGain Y l - meanGain X l)^2 := by
  have hs := sum_fiberwise (range Y.count) (lagBucket M) (lagProduct Y X l)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero] at hs
  unfold bkt
  rw [← add_div,← add_div,← add_div,← add_div,add_assoc,add_assoc,add_assoc]
  erw [hs,centered_lag_two_old_mean,add_sub_cancel_right]

def phaseCut (M : MergePartition X Y p) (i : ℕ) := M.cut (i % Y.count)

theorem phaseCut_step (M : MergePartition X Y p) (i : ℕ) :
    phaseCut M (i+1) ≡ phaseCut M i + spanLen M i [MOD X.count] := by
  unfold phaseCut spanLen
  rw [← M.step _ (Nat.mod_lt _ Y.pos),← Nat.mod_add_mod]
  rcases (Nat.succ_le_of_lt (Nat.mod_lt i Y.pos)).eq_or_lt with he|he
  · change i % Y.count + 1 = Y.count at he
    rw [he,Nat.mod_self,M.finish]
    exact (Nat.add_mul_mod_self_right _ _ _).symm
  · rw [Nat.mod_eq_of_lt he]

theorem gain_single_span (M : MergePartition X Y p) {i : ℕ} (h : spanLen M i = 1) (l : ℚ) :
    gain Y l i = gain X l (phaseCut M i) := by
  have g : gain Y l i = gain Y l (i % Y.count) := gain_grid Y l i
  rw [g,block_surplus M l (Nat.mod_lt _ Y.pos),gain_by_width X]
  unfold spanLen at h
  rw [h,sum_range_one,add_zero]
  rfl

/-- A single middle deletion brings lag three into lag two, even at wrap. -/
theorem middle_single_lag_three (M : MergePartition X Y p) (l : ℚ) (i : ℕ)
    (ha : spanLen M i = 1) (hb : spanLen M (i+1) = 2) (hc : spanLen M (i+2) = 1) :
    lagBucket M i = 1 ∧ lagProduct Y X l i =
      centered X l (phaseCut M i) * centered X l (phaseCut M i + 3) := by
  have he := (phaseCut_step M (i+1)).trans ((phaseCut_step M i).add_right _)
  rw [ha,hb,add_assoc] at he
  have hg : gain X l (phaseCut M (i+2)) = gain X l (phaseCut M i + 3) := by
    rw [gain_grid X l (phaseCut M (i+2)),gain_grid X l (phaseCut M i + 3)]
    exact congrArg (gain X l) he
  constructor
  · rw [lagBucket,ha,hb,hc]; norm_num [bucketOf]
  · rw [lagProduct,gain_single_span M ha,gain_single_span M hc,hg]
    rfl

variable {W : ℕ}

def fourStrikes (W p k x y z : ℕ) :=
  tripleStrikes W p k x y ∪ struck W p (k+x+y+z)

def intactThree (W p k x y z : ℕ) := range p \ fourStrikes W p k x y z

def e4 (W p k x y z : ℕ) := 8 - (fourStrikes W p k x y z).card

theorem intactThree_iff (hp : p.Prime) (h5 : 5 ≤ p) {k j : ℕ}
    (hk : 1 ≤ k) (hj : j < p) (x y z : ℕ) :
    j ∈ intactThree W p k x y z ↔
      ¬ WaveObstructsSlot p (k+W*j) ∧ ¬ WaveObstructsSlot p (k+x+W*j) ∧
      ¬ WaveObstructsSlot p (k+x+y+W*j) ∧ ¬ WaveObstructsSlot p (k+x+y+z+W*j) := by
  have ht : 1 ≤ k+x+y+z := by linarith
  simp only [intactThree,fourStrikes,tripleStrikes,mem_sdiff,mem_union,mem_range,hj,true_and,
    not_or,and_assoc,strike_on_arms hp h5 hk hj,strike_on_arms hp h5 (by linarith : 1 ≤ k+x) hj,
    strike_on_arms hp h5 (by linarith : 1 ≤ k+x+y) hj,strike_on_arms hp h5 ht hj]

/-- Add before subtracting in naturals. The exact identity includes p=5,7. -/
theorem unchanged_triple_multiplicity (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (k x y z : ℕ) :
    let c := (intactThree W p k x y z).card
    let e := e4 W p k x y z
    c + 8 = p + e ∧ c = p + e - 8 ∧ 0 ≤ e ∧ e ≤ 6 ∧ (8 ≤ p → c = p - 8 + e) := by
  let A := struck W p k
  let B := struck W p (k+x)
  let C := struck W p (k+x+y)
  let D := struck W p (k+x+y+z)
  have h := two_strikes hp h5 hc
  have size : (A ∪ B ∪ C ∪ D).card ≤ 8 := by
    have hA : A.card = 2 := h _
    have hB : B.card = 2 := h _
    have hC : C.card = 2 := h _
    have hD : D.card = 2 := h _
    linarith [card_union_le A B,card_union_le (A ∪ B) C,card_union_le (A ∪ B ∪ C) D]
  have low : 2 ≤ (A ∪ B ∪ C ∪ D).card :=
    (h _).ge.trans (card_le_card (subset_union_right : D ⊆ A ∪ B ∪ C ∪ D))
  have one (a : ℕ) : struck W p a ⊆ range p := filter_subset _ _
  have sub : fourStrikes W p k x y z ⊆ range p :=
    union_subset (union_subset (union_subset (one _) (one _)) (one _)) (one _)
  have top := card_le_card sub
  rw [card_range] at top
  dsimp only [intactThree,e4]
  rw [card_sdiff_of_subset sub,card_range]
  change (fourStrikes W p k x y z).card ≤ 8 at size
  change 2 ≤ (fourStrikes W p k x y z).card at low
  have key := Nat.sub_add_cancel top
  have key' := Nat.sub_add_cancel size
  have h8 : 8 ≤ p + (8 - (fourStrikes W p k x y z).card) := by linarith
  refine ⟨by linarith,by linarith [Nat.sub_add_cancel h8],Nat.zero_le _,
    by linarith,fun h8 => by linarith [Nat.sub_add_cancel h8]⟩

theorem generated_unchanged_triple (n : ℕ) (hd : W ∣ genPrimorial n)
    (h5 : 5 ≤ genPrimeAt (n+1)) (k x y z : ℕ) :
    let p := genPrimeAt (n+1)
    (intactThree W p k x y z).card + 8 = p + e4 W p k x y z ∧ e4 W p k x y z ≤ 6 := by
  have hp := genPrimeAt_prime (n+1)
  have hc : W.Coprime (genPrimeAt (n+1)) := by
    apply Nat.Coprime.coprime_dvd_left hd
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,(genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp]
    exact not_le_of_gt (genPrimeAt_step_lt n)
  have h := unchanged_triple_multiplicity hp h5 hc k x y z
  exact ⟨h.1,h.2.2.2.1⟩

end
end ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
