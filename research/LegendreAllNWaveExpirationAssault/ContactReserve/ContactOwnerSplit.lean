import ContactPriorPrice
import ContactCommonEnds
import ContactScale
import ContactStackScale
import CrossingRulerThreshold
import LagScale
import LimitsAndBounds.LPFownershipRules
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LimitsAndBounds.LPFownershipRules

variable {N b y H M k p D : ℕ} {X : Finset ℕ}

/-- The least label forces a clear signal through any shorter head.
    This holds before suppressing any upper hits. -/
theorem prior_owner_screen (hx : X ⊆ shellSet N) (hd : D < p) :
    priorOwner X p ⊆ (shellSet N).filter (fun x => p ∣ x ∧ isZRough D x) := by
  intro x ha
  obtain ⟨h,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hx h,(mem_filter.mp (prior_owner_support X p ha)).2,
    above_bank_iff.mpr (fun q hq hq' => hd.trans_le ?_)⟩
  rw [←he]
  exact Nat.minFac_le_of_dvd hq.two_le hq'

theorem prior_slot_budget (hh : 0 < H) (M : ℕ) : sourcePrice H M ≤ 4*M*H^2 := by
  unfold sourcePrice
  have ht := sum_le_card_nsmul (Ioc (H/2) H)
    (fun W => 2*M*W.totient - 2*M) (2*M*H)
    (fun W hw => (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ ((Nat.totient_le W).trans
      (mem_Ioc.mp hw).2)))
  rw [smul_eq_mul,Nat.card_Ioc] at ht
  have hs : 1 ≤ H^2 := Nat.pow_pos hh
  linarith only [ht,Nat.mul_le_mul_right (2*M*H) (Nat.sub_le H (H/2)),
    Nat.mul_le_mul_left M hs]

theorem prior_split_cost (X : Finset ℕ) (b K y M : ℕ) (hh : 0 < H) :
    priorPrice X b y H M ≤
      4*M*H^2*K + ∑ p ∈ gapPrimes K y, (priorOwner X p).card := by
  have hs : gapPrimes b y ⊆ Ioc 0 K ∪ gapPrimes K y := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    rcases le_or_gt p K with h|h
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hi).2⟩,hp⟩)
  unfold priorPrice
  have hd : Disjoint (Ioc 0 K) (gapPrimes K y) := by
    refine disjoint_left.mpr fun p h1 h2 => ?_
    exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Ioc.mp h1).2
  refine (sum_le_sum_of_subset hs).trans ?_
  rw [sum_union hd]
  refine Nat.add_le_add ?_ (sum_le_sum fun _ _ => min_le_left ..)
  refine (sum_le_card_nsmul _ _ (4*M*H^2)
    (fun _ _ => (min_le_right ..).trans (prior_slot_budget hh M))).trans_eq ?_
  rw [Nat.card_Ioc,Nat.sub_zero,smul_eq_mul,mul_comm]

/-- The entire family may select different windows on the same shell. -/
def stackFrames (N k : ℕ) := 2^(stackIndex N k/2)

theorem prior_frame_room (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    128 ≤ stackIndex N k ∧ 256000*k*lagScale N ≤ stackFrames N k ∧
    stackFrames N k * stackFrames N k ≤ stackWidth N k := by
  let a := stackIndex N k
  let c := a/2
  let j := Nat.log 2 N/2840
  have hk := h.1
  have ha : 64+k^2 ≤ a := (stack_index_room h).1
  have ht : j < 128*k*(a+1) := Nat.lt_mul_div_succ j (by positivity)
  have hn : Nat.log 2 N < 2840*(j+1) := Nat.lt_mul_div_succ _ (by norm_num)
  have hh : 128 ≤ a := by
    rcases le_total k 16 with hk'|hk'
    · linarith only [hn,ht,hl,Nat.mul_le_mul_right (a+1) hk']
    nlinarith only [hk',ha]
  have hu : a < 2*(c+1) := Nat.lt_mul_div_succ a (by norm_num)
  have hd : 64 ≤ c := by linarith only [hu,hh]
  refine ⟨hh,?_,?_⟩
  · have hr : lagScale N ≤ 256*k*(2840*(c+1)+2) := by
      unfold lagScale
      linarith only [ht,hn,hk,Nat.mul_le_mul_left k hu]
    have hb : k^2 ≤ 2840*(c+1)+2 := by linarith only [ha,hu]
    refine (Nat.mul_le_mul_left (256000*k) hr).trans (le_trans ?_ (ruler_square_control hd))
    change 256000*k*(256*k*(2840*(c+1)+2)) ≤ 117600000*(2840*(c+1)+2)^2
    linarith only [Nat.mul_le_mul_right (2840*(c+1)+2) hb,Nat.zero_le ((2840*(c+1)+2)^2)]
  · unfold stackFrames stackWidth
    rw [←pow_add,←two_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le ..)

theorem prior_low_cost (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    {m : ℕ} (hm : m ≤ stackFrames N k) :
    64000*k*lagScale N * (4*(m*stackDepth N k) * stackWidth N k ^ 2 * stackCut N k) ≤ N := by
  obtain ⟨_,hr,hf⟩ := prior_frame_room hl h
  have hh := (Nat.mul_le_mul hr hm).trans hf
  have hp := Nat.mul_le_mul_right
    (contactDepth N * stackWidth N k ^ 3 * stackCut N k) hh
  have he := (contact_order hl).2.1
  rw [←(stack_cut_exact h).1] at he
  unfold stackDepth
  linarith only [hp,he]

/-- Choose the support before seeing any cofactor. It fits all labels
    above K and satisfies D² p ≤ N at the upper cut. -/
theorem prior_support_room (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (hp : p ∈ gapPrimes (stackCut N k) (contactTop N)) :
    phaseFactor N ^ 790 < p ∧ (phaseFactor N ^ 790)^2*p ≤ N := by
  obtain ⟨hp1,hp2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  refine ⟨lt_of_le_of_lt ?_ hp1,?_⟩
  · rw [phaseFactor,←pow_mul,stackCut]
    apply Nat.pow_le_pow_right (by norm_num)
    have hh := (stack_index_room h).2
    have hw : stackIndex N k ≤ Nat.log 2 N / 2840 :=
      (Nat.le_mul_of_pos_left _ (by have := h.1; positivity : 0 < 128*k)).trans hh
    exact Nat.le_sub_of_add_le (by linarith only [hw])
  · rw [←pow_mul,show (790:ℕ)*2 = 1580 by norm_num,mul_comm]
    exact (Nat.mul_le_mul_right _ hp2).trans (contact_order hl).2.1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
