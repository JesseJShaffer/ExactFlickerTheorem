module

public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.JhObstruction.JhOwners
public import Goldbach.Research.JhObstruction.JhHeadSteps
public import Goldbach.Research.JhObstruction.JhReciprocal
public import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
public import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
public import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
public import Goldbach.Research.PowerBitmapClock.BitmapClockSynthesis
public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreM7

@[expose] public section

open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

variable {W t h p u y q z : ℕ}

/-- Read the actual bank difference, retaining both the wide test and its address. -/
theorem read_wide (hu : u ∈ wideLeaks W t h p y) :
    2 ≤ u ∧ ¬ u.Prime ∧ isZRough y u ∧ 2*p ≤ u ∧ p*u ≤ (t+h)*W-1 := by
  obtain ⟨hs,hw⟩ := mem_filter.mp hu
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
  obtain ⟨hc,hd⟩ := mem_filter.mp ha
  have hl := (le_max_left _ _).trans (mem_Icc.mp hc).1
  refine ⟨by linarith,fun hp => hb (mem_filter.mpr ⟨hc,hp⟩),?_,hw,?_⟩
  · intro a he
    exact hd a (mem_filter.mp he).1 (mem_filter.mp he).2
  · rw [mul_comm]
    exact (Nat.mul_le_mul_right p (mem_Icc.mp hc).2).trans (Nat.div_mul_le_self _ _)

theorem wide_minimum (hu : u ∈ wideLeaks W t h p y) :
    y < u.minFac ∧ (y+1)^2 ≤ u := by
  obtain ⟨hl,hn,hr,_⟩ := read_wide hu
  have hp := Nat.minFac_prime (show u ≠ 1 by linarith)
  have hg : y < u.minFac := lt_of_not_ge fun he =>
    hr _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,he⟩,hp⟩) (Nat.minFac_dvd u)
  exact ⟨hg,(Nat.pow_le_pow_left hg 2).trans (Nat.minFac_sq_le_self (by linarith) hn)⟩

theorem wide_support (hu : u ∈ wideLeaks W t h p y) :
    p * max (2*p) ((y+1)^2) ≤ (t+h)*W-1 := by
  obtain ⟨_,_,_,hw,hx⟩ := read_wide hu
  exact (Nat.mul_le_mul_left p (max_le hw (wide_minimum hu).2)).trans hx

theorem wideLeaks_empty_of_y_rough_cutoff
    (hc : (t+h)*W-1 < p*(y+1)^2) : wideLeaks W t h p y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact hc.not_ge ((Nat.mul_le_mul_left p (le_max_right _ _)).trans (wide_support hu))

/-- Both integer endpoints are closed. The gate is necessary for a leak. -/
theorem wide_gate_iff (p U y : ℕ) :
    p * max (2*p) ((y+1)^2) ≤ U ↔
      p ≤ min (Nat.sqrt (U/2)) (U/(y+1)^2) := by
  rw [le_min_iff,Nat.le_sqrt',Nat.le_div_iff_mul_le (by norm_num : 0 < 2),
    Nat.le_div_iff_mul_le (show 0 < (y+1)^2 by positivity)]
  constructor
  · intro ha
    have hl := (Nat.mul_le_mul_left p (le_max_left _ _)).trans ha
    exact ⟨by nlinarith only [hl],(Nat.mul_le_mul_left p (le_max_right _ _)).trans ha⟩
  · rintro ⟨hl,hr⟩
    rcases le_total (2*p) ((y+1)^2) with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]
      nlinarith only [hl]

/-- Once the late threshold passes the head square divided by two,
    the second test saves no further source checks on this stage. -/
theorem wide_gate_redundant {U : ℕ} (hp : z < p) (hy : (y+1)^2 ≤ 2*(z+1)) :
    p * max (2*p) ((y+1)^2) ≤ U ↔ p*(2*p) ≤ U := by
  rw [max_eq_left (hy.trans (Nat.mul_le_mul_left 2 hp))]

def trimmedSources (W t h q z y : ℕ) :=
  (sourceBank q ((t+h)*W-1)).filter fun p =>
    z < p ∧ p * max (2*p) ((y+1)^2) ≤ (t+h)*W-1

def trimmedSpill (W t h q z y : ℕ) :=
  ∑ p ∈ trimmedSources W t h q z y, (wideLeaks W t h p y).card

theorem wideSpill_trim (W t h q z y : ℕ) :
    wideSpill W t h q z y = trimmedSpill W t h q z y := by
  unfold wideSpill trimmedSpill trimmedSources
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ≤ z
  · rw [ite_eq_left hp, ite_eq_right (fun ha => hp.not_gt ha.1)]
  rw [ite_eq_right hp]
  split
  · rfl
  · rename_i hn
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun _ hu => hn ⟨lt_of_not_ge hp,wide_support hu⟩)

theorem wide_cube_ceiling (hu : u ∈ wideLeaks W t h p y)
    (hc : (t+h)*W-1 < p*(y+1)^3) : u < (y+1)^3 :=
  lt_of_not_ge fun he => hc.not_ge ((Nat.mul_le_mul_left p he).trans (read_wide hu).2.2.2.2)

/-- The two factors can coincide. The exclusion of squares from the physical
    shell cannot be transferred to the cofactor by division. -/
theorem wideLeaks_pure_two_factor_of_cube_cutoff (hu : u ∈ wideLeaks W t h p y)
    (hc : (t+h)*W-1 < p*(y+1)^3) :
    bigOmega u = 2 ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ y < a ∧ a ≤ b ∧ u = a*b := by
  obtain ⟨hl,hn,hr,_⟩ := read_wide hu
  have ha := Nat.minFac_prime (show u ≠ 1 by linarith)
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have hab : u.minFac ≤ u / u.minFac := by
    apply Nat.le_of_mul_le_mul_left _ ha.pos
    rw [he,←sq]
    exact Nat.minFac_sq_le_self (by linarith) hn
  have hb := (factor_forced ha.one_lt (ha.one_lt.trans_le hab)
    (by rw [he]; exact wide_cube_ceiling hu hc)
    (by rw [he]; exact hr)).2
  refine ⟨?_,u.minFac,_,ha,hb,(wide_minimum hu).1,hab,he.symm⟩
  exact he ▸ (show bigOmega (u.minFac * (u/u.minFac)) = 2 by
    rw [(clock_hyperbola ha.pos hb.pos).1,bigOmega_prime_eq_one ha,bigOmega_prime_eq_one hb])

theorem wide_bitmap {A j r : ℕ} (hr : 1 ≤ r) (hu : j*A+r ∈ wideLeaks W t h p y)
    (hc : (t+h)*W-1 < p*(y+1)^3) :
    smallOmega (j*A+r) + (forcedSources A r).card < 3 := by
  have ht := wide_cube_ceiling hu hc
  have hl := (wide_minimum hu).2
  have hy : 1 ≤ y := by
    by_contra ha
    have : y = 0 := by linarith
    rw [this] at ht
    norm_num at ht
    linarith
  apply bitmap_backfill hy (by norm_num : 2 ≤ 3) hr
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨show y^2 < j*A+r by nlinarith,ht⟩,(read_wide hu).2.2.1⟩

/-- On the cofactor's own open square shell, the bilateral pulse removes the leak. -/
theorem wide_cofactor_pulses {A N : ℕ} (ha : 2 ∣ A) (hs : u ∈ unitShell A N)
    (hu : u ∈ wideLeaks W t h p y) :
    u ∈ pulse1Survivors A N y ∧ u ∈ pulse2Image A N y := by
  have hy : y ≤ N*N := by
    have hm := (mem_Ioc.mp (mem_filter.mp hs).1).2
    have hl := (wide_minimum hu).2
    by_contra hb
    have : N < y := by nlinarith
    nlinarith
  have hf : u ∈ pulse1Survivors A N y := mem_filter.mpr ⟨hs,(read_wide hu).2.2.1⟩
  refine ⟨hf,?_⟩
  by_contra hb
  have hd := mem_sdiff.mpr ⟨hf,hb⟩
  rw [pulse1_sdiff_pulse2_eq_primes ha hy] at hd
  exact (read_wide hu).2.1 (mem_filter.mp hd).2

end
end ExactFlickerTheorem.Research.LegendreM7
