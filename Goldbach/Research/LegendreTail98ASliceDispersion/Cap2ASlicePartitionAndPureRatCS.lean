import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Topologies.CoordinateGridTopology
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreTail98ASliceDispersion

open Finset FirstWave Park01Legendre942 LegendreCubeLPFGeode
open LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open Topologies.CoordinateGridTopology PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

noncomputable section

abbrev cap2AShell (n t : ℕ) := aShell (genPrimorial n) t 2 (scanCut n 2) (scanY n 2)

def cap2ASlice (n t a : ℕ) := (cap2Rows n t).filter fun v => v.1 = a

def cap2ASliceCard (n t a : ℕ) := (cap2ASlice n t a).card

def activeAShell (n t : ℕ) := (cap2AShell n t).filter fun a => 0 < cap2ASliceCard n t a

def cap2ASliceDivCount (n t a m : ℕ) :=
  ((cap2ASlice n t a).filter fun v => m ∣ v.2.2).card

def cap2ASliceErrOne (n t a m : ℕ) : ℚ :=
  (cap2ASliceDivCount n t a m : ℚ) - (cap2ASliceCard n t a : ℚ) / m

def cap2ASliceErr (n t : ℕ) (D : Finset ℕ) (a : ℕ) : ℚ :=
  ∑ m ∈ cap2LcmImage D, lambda2Weight D m * cap2ASliceErrOne n t a m

/-- Keep the source label p even when two rows share a physical address. -/
theorem cap2ASlice_grid {n t a p b m : ℕ} (hm : 0 < m)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ cap2ASlice n t a) :
    let U := (t+2)*genPrimorial n-1
    ∃ ha : 0 < a, let g := toGridCoord a ha U
                  b = U / (p*a) ∧
                    (m ∣ b ↔ U % (m*(p*a)) = g.r_slot + a*(g.t_wave % p)) := by
  have hr := (mem_filter.mp hx).1
  have ha := (mem_filter.mp (mem_sigma.mp hr).1).2.pos
  have hp := (trimmed_prime (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hr).2).1).1).pos
  obtain ⟨hb,hg⟩ := cap2_address_lift hm ha hr
  exact ⟨ha,hb.trans (lifted_quotient_eq _ a p ha hp).symm,hg⟩

theorem cap2ASlice_maps (n t : ℕ) :
    Set.MapsTo (fun v : (_ : ℕ) × (_ : ℕ) × ℕ => v.1) ↑(cap2Rows n t) ↑(cap2AShell n t) :=
  fun _ hx => (mem_sigma.mp hx).1

theorem cap2Card_eq_sum_aSliceCard (n t : ℕ) :
    cap2Card n t = ∑ a ∈ cap2AShell n t, cap2ASliceCard n t a :=
  card_eq_sum_card_fiberwise (cap2ASlice_maps n t)

theorem cap2DivCount_eq_sum_aSliceDivCount (n t m : ℕ) :
    cap2DivCount n t m = ∑ a ∈ cap2AShell n t, cap2ASliceDivCount n t a m := by
  have h : Set.MapsTo (fun v : (_ : ℕ) × (_ : ℕ) × ℕ => v.1) ↑((cap2Rows n t).filter fun v => m ∣ v.2.2)
      ↑(cap2AShell n t) := fun _ hx => cap2ASlice_maps n t (mem_filter.mp hx).1
  rw [cap2DivCount, card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun a _ => by
    simp only [cap2ASliceDivCount, cap2ASlice, filter_filter, and_comm]

/-- Direct evaluation on the upper endpoint. The physical digit test keeps
    exactly the divisor fiber of the original row, including multiplicities. -/
theorem cap2ASliceDivCount_eq_grid (n t a : ℕ) {m : ℕ} (hm : 0 < m) :
    let U := (t+2)*genPrimorial n-1
    cap2ASliceDivCount n t a m = ((cap2ASlice n t a).filter fun v =>
      U % (m*(v.2.1*a)) = U % a + a * ((U/a) % v.2.1)).card := by
  dsimp only [cap2ASliceDivCount]
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨a',p,b⟩ hx
  have he : a' = a := (mem_filter.mp hx).2
  subst a'
  obtain ⟨_,_,hg⟩ := cap2ASlice_grid hm hx
  exact hg

theorem cap2DivCount_eq_sum_grid (n t : ℕ) {m : ℕ} (hm : 0 < m) :
    let U := (t+2)*genPrimorial n-1
    cap2DivCount n t m = ∑ a ∈ cap2AShell n t, ((cap2ASlice n t a).filter fun v =>
      U % (m*(v.2.1*a)) = U % a + a * ((U/a) % v.2.1)).card := by
  exact (cap2DivCount_eq_sum_aSliceDivCount n t m).trans
    (sum_congr rfl fun a _ => cap2ASliceDivCount_eq_grid n t a hm)

theorem cap2Err_eq_sum_aSliceErrOne (n t m : ℕ) :
    cap2Err n t m = ∑ a ∈ cap2AShell n t, cap2ASliceErrOne n t a m := by
  simp only [cap2Err, cap2ASliceErrOne, cap2DivCount_eq_sum_aSliceDivCount,
    cap2Card_eq_sum_aSliceCard, sum_sub_distrib, Nat.cast_sum, div_eq_mul_inv, sum_mul]

theorem cap2CoherentErr_eq_sum_aSliceErr (n t : ℕ) (D : Finset ℕ) :
    cap2CoherentErr n t D = ∑ a ∈ cap2AShell n t, cap2ASliceErr n t D a := by
  rw [cap2CoherentErr_eq_lcm_grouped]
  simp_rw [cap2Err_eq_sum_aSliceErrOne, mul_sum, cap2ASliceErr]
  rw [sum_comm]

theorem cap2ASliceErr_empty {n t a : ℕ} (D : Finset ℕ) (h : cap2ASliceCard n t a = 0) :
    cap2ASliceErr n t D a = 0 := by
  have he : cap2ASlice n t a = ∅ := card_eq_zero.mp h
  simp [cap2ASliceErr, cap2ASliceErrOne, cap2ASliceDivCount, h, he]

theorem cap2_active_sums (n t : ℕ) (D : Finset ℕ) :
    cap2CoherentErr n t D = ∑ a ∈ activeAShell n t, cap2ASliceErr n t D a ∧
    (cap2Card n t : ℚ) = ∑ a ∈ activeAShell n t, (cap2ASliceCard n t a : ℚ) := by
  rw [cap2CoherentErr_eq_sum_aSliceErr, cap2Card_eq_sum_aSliceCard, Nat.cast_sum]
  have hz (a : ℕ) (ha : a ∈ cap2AShell n t) (hn : a ∉ activeAShell n t) :
      cap2ASliceCard n t a = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨ha,hp⟩)
  constructor
  · exact (sum_subset (filter_subset _ _) fun a ha hn => cap2ASliceErr_empty D (hz a ha hn)).symm
  · exact (sum_subset (filter_subset _ _) fun a ha hn => by rw [hz a ha hn,Nat.cast_zero]).symm

/-- Pairwise squares give the rational inequality even on an empty carrier. -/
theorem rat_weighted_cs {ι : Type*} (s : Finset ι) (f g w : ι → ℚ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, f i * g i)^2 ≤ (∑ i ∈ s, f i ^ 2 / w i) * (∑ i ∈ s, w i * g i ^ 2) := by
  have step (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * ((f i * g i) * (f j * g j)) ≤
        f i^2 / w i * (w j * g j^2) + (w i * g i^2) * (f j^2 / w j) := by
    have hwi := hw i hi
    have hwj := hw j hj
    field_simp
    linarith only [sq_nonneg (w j * f i * g j - w i * f j * g i)]
  have h := sum_le_sum fun i hi => sum_le_sum (step i hi)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith only [h]

theorem cap2CoherentErr_sq_le_aSlice_unweighted_cs (n t : ℕ) (D : Finset ℕ) :
    (cap2CoherentErr n t D)^2 ≤ ((activeAShell n t).card : ℚ) *
      ∑ a ∈ activeAShell n t, (cap2ASliceErr n t D a)^2 := by
  rw [(cap2_active_sums n t D).1, mul_comm]
  simpa using rat_weighted_cs (activeAShell n t) (cap2ASliceErr n t D)
    (fun _ => 1) (fun _ => 1) (fun _ _ => zero_lt_one)

theorem cap2CoherentErr_sq_le_aSlice_weighted_cs (n t : ℕ) (D : Finset ℕ) :
    (cap2CoherentErr n t D)^2 ≤ (cap2Card n t : ℚ) *
      ∑ a ∈ activeAShell n t, (cap2ASliceErr n t D a)^2 / (cap2ASliceCard n t a : ℚ) := by
  obtain ⟨he,hc⟩ := cap2_active_sums n t D
  rw [he,hc,mul_comm]
  simpa using rat_weighted_cs (activeAShell n t) (cap2ASliceErr n t D)
    (fun _ => 1) (fun a => (cap2ASliceCard n t a : ℚ))
    (fun _ ha => Nat.cast_pos.mpr (mem_filter.mp ha).2)

theorem cap2Err_one (n t : ℕ) : cap2Err n t 1 = 0 := by
  simp [cap2Err, cap2DivCount, cap2Card]

theorem cap2Err_zero (n t : ℕ) : cap2Err n t 0 = 0 := by
  have h : ((cap2Rows n t).filter fun v => 0 ∣ v.2.2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,p,b⟩ hx
    obtain ⟨hr,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,hp⟩ := mem_sigma.mp hr
    have hab := (mem_filter.mp (mem_sigma.mp hp).2).2.1
    have hpos : 0 < b := lt_of_lt_of_le (mem_filter.mp ha).2.pos
      (le_trans (le_max_left _ _) hab)
    exact hpos.ne' (zero_dvd_iff.mp hb)
  rw [cap2Err, cap2DivCount, h]
  simp

theorem erase_zero (s : Finset ℕ) (f : ℕ → ℚ) (i : ℕ) (h : f i = 0) :
    ∑ m ∈ s.erase i, f m = ∑ m ∈ s, f m := by
  refine sum_subset (erase_subset _ _) ?_
  intro m hm hn
  by_cases he : m = i
  · exact he.symm ▸ h
  · exact (hn (mem_erase.mpr ⟨he,hm⟩)).elim

/-- Erasing a possible zero modulus too makes this valid for arbitrary D. -/
theorem cap2CoherentErr_sq_le_weighted_m_cs (n t : ℕ) (D : Finset ℕ) :
    (cap2CoherentErr n t D)^2 ≤
      (∑ m ∈ (cap2LcmImage D).erase 1, (lambda2Weight D m)^2 / (m : ℚ)) *
      (∑ m ∈ (cap2LcmImage D).erase 1, (m : ℚ) * (cap2Err n t m)^2) := by
  let s := (cap2LcmImage D).erase 1
  have h := rat_weighted_cs (s.erase 0) (lambda2Weight D) (cap2Err n t)
    (fun m => (m : ℚ)) (fun _ hm => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_erase.mp hm).1))
  rw [erase_zero s (fun m => lambda2Weight D m * cap2Err n t m) 0
        (by simp [cap2Err_zero]),
      erase_zero s (fun m => (lambda2Weight D m)^2 / (m : ℚ)) 0 (by simp),
      erase_zero s (fun m => (m : ℚ) * (cap2Err n t m)^2) 0 (by simp)] at h
  unfold s at h
  rw [erase_zero _ (fun m => lambda2Weight D m * cap2Err n t m) 1
        (by simp [cap2Err_one]), ← cap2CoherentErr_eq_lcm_grouped] at h
  exact h

end
end ExactFlickerTheorem.Research.LegendreTail98ASliceDispersion
