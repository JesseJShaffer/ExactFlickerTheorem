import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Topologies.CoordinateGridTopology
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure

open Finset LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open Topologies.CoordinateGridTopology PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

noncomputable section

def cap2LcmImage (D : Finset ℕ) : Finset ℕ :=
  (D ×ˢ D).image fun p => p.1.lcm p.2

def lambda2Weight (D : Finset ℕ) (m : ℕ) : ℚ :=
  ∑ p ∈ (D ×ˢ D).filter (fun p => p.1.lcm p.2 = m), best D idQ p.1 * best D idQ p.2

def cap2GroupedTri (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ m ∈ cap2LcmImage D, |lambda2Weight D m * cap2Err n t m|

/-- Transport both strikes to one quotient digit of the same placed row. -/
theorem cap2_lcm_address_lift {n t a p b d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : 0 < a) (hx : ⟨a,⟨p,b⟩⟩ ∈ cap2Rows n t) :
    let U := (t+2)*genPrimorial n-1
    let g := toGridCoord a ha U
    b = U / (p*a) ∧
      (d ∣ b ∧ e ∣ b ↔ U % (d.lcm e * (p*a)) = g.r_slot + a * (g.t_wave % p)) := by
  obtain ⟨hb,hg⟩ := cap2_address_lift (Nat.lcm_pos hd he) ha hx
  refine ⟨?_, Nat.lcm_dvd_iff.symm.trans hg⟩
  have hp := (LegendreCubeLPFGeode.trimmed_prime
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).1).1).pos
  exact hb.trans (lifted_quotient_eq _ a p ha hp).symm

theorem lcm_fiber_sum (D : Finset ℕ) (F : ℕ × ℕ → ℚ) :
    (∑ m ∈ cap2LcmImage D, ∑ p ∈ (D ×ˢ D).filter (fun p => p.1.lcm p.2 = m), F p) =
      ∑ d ∈ D, ∑ e ∈ D, F (d,e) := by
  have h (p : ℕ × ℕ) (hp : p ∈ D ×ˢ D) : p.1.lcm p.2 ∈ cap2LcmImage D :=
    mem_image_of_mem _ hp
  rw [sum_fiberwise_of_maps_to h, sum_product]

theorem lambda2_group (D : Finset ℕ) (F : ℕ → ℚ) :
    (∑ m ∈ cap2LcmImage D, lambda2Weight D m * F m) =
      ∑ d ∈ D, ∑ e ∈ D, best D idQ d * best D idQ e * F (d.lcm e) := by
  refine Eq.trans ?_ (lcm_fiber_sum D
    (fun p => best D idQ p.1 * best D idQ p.2 * F (p.1.lcm p.2)))
  refine sum_congr rfl fun m _ => ?_
  rw [lambda2Weight, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem cap2CoherentErr_eq_lcm_grouped (n t : ℕ) (D : Finset ℕ) :
    cap2CoherentErr n t D = ∑ m ∈ cap2LcmImage D, lambda2Weight D m * cap2Err n t m :=
  (lambda2_group D (cap2Err n t)).symm

theorem cap2GroupedTri_bounds (n t : ℕ) (D : Finset ℕ) :
    |cap2CoherentErr n t D| ≤ cap2GroupedTri n t D ∧
      cap2GroupedTri n t D ≤ cap2WeightedTri n t D := by
  rw [cap2CoherentErr_eq_lcm_grouped]
  refine ⟨abs_sum_le_sum_abs _ _, le_of_le_of_eq ?_ (lcm_fiber_sum D
    (fun p => |best D idQ p.1 * best D idQ p.2 * cap2Err n t (p.1.lcm p.2)|))⟩
  refine sum_le_sum fun m _ => ?_
  rw [lambda2Weight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]

theorem lambda2Weight_one {D : Finset ℕ} (hs : QuadSupport D idQ) :
    lambda2Weight D 1 = 1 := by
  have h : (D ×ˢ D).filter (fun p => p.1.lcm p.2 = 1) = {(1,1)} := by
    ext ⟨d,e⟩
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      change d.lcm e = 1 at h
      have h₁ := Nat.dvd_lcm_left d e
      have h₂ := Nat.dvd_lcm_right d e
      rw [h] at h₁ h₂
      exact Prod.ext (Nat.eq_one_of_dvd_one h₁) (Nat.eq_one_of_dvd_one h₂)
    · rintro he
      rw [he]
      simp [hs.unit]
  rw [lambda2Weight,h,sum_singleton]
  simp [best_unit hs]

theorem lcm_prime_pairs {D : Finset ℕ} (hs : QuadSupport D idQ)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    (D ×ˢ D).filter (fun v => v.1.lcm v.2 = p) = {(1,p),(p,1),(p,p)} := by
  ext ⟨d,e⟩
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    have h₁ := Nat.dvd_lcm_left d e
    have h₂ := Nat.dvd_lcm_right d e
    rw [h] at h₁ h₂
    rcases (Nat.dvd_prime hp).mp h₁ with rfl|rfl <;>
      rcases (Nat.dvd_prime hp).mp h₂ with rfl|rfl <;> simp_all [hp.ne_one.symm]
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hs.unit,hD]

theorem lambda2Weight_prime {D : Finset ℕ} (hs : QuadSupport D idQ)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    lambda2Weight D p = 2 * best D idQ p + (best D idQ p)^2 := by
  rw [lambda2Weight,lcm_prime_pairs hs hp hD]
  simp [hp.ne_one,hp.ne_one.symm,best_unit hs]
  ring

theorem lambda2_main_conservation {D : Finset ℕ} (hs : QuadSupport D idQ) :
    ∑ m ∈ cap2LcmImage D, lambda2Weight D m / (m : ℚ) = 1 / totalG D idQ := by
  have h := lambda2_group D (fun m => 1 / (m : ℚ))
  simp only [mul_one_div] at h
  rw [h,← (main_minimum hs (best_unit hs)).1]
  simp only [mainForm,idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply]

theorem best_at_prime_neg {D : Finset ℕ} (hs : QuadSupport D idQ)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) : best D idQ p < 0 := by
  rw [best,ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,neg_one_mul]
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (hs.pos p hp.pos) (totalG_pos hs)))
  refine sum_pos' (fun m hm => (one_div_pos.mpr (hs.good m (mem_filter.mp hm).1)).le) ?_
  exact ⟨p,mem_filter.mpr ⟨hD,dvd_refl _⟩,one_div_pos.mpr (hs.good p hD)⟩

def fiberTriangle (n t : ℕ) (D : Finset ℕ) (m : ℕ) : ℚ :=
  ∑ v ∈ (D ×ˢ D).filter (fun v => v.1.lcm v.2 = m),
    |best D idQ v.1 * best D idQ v.2 * cap2Err n t (v.1.lcm v.2)|

/-- At every prime the diagonal pays back precisely twice its absolute charge. -/
theorem prime_collision_credit (n t : ℕ) {D : Finset ℕ} (hs : QuadSupport D idQ)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    fiberTriangle n t D p = |lambda2Weight D p * cap2Err n t p| +
      2 * (best D idQ p)^2 * |cap2Err n t p| := by
  have hn := best_at_prime_neg hs hp hD
  have hl := (abs_le.mp (best_abs_le_one hs hD)).1
  have hw : 2 * best D idQ p + (best D idQ p)^2 ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn.le
      (show 0 ≤ 2 + best D idQ p by linarith only [hl])]
  rw [fiberTriangle,lcm_prime_pairs hs hp hD, lambda2Weight_prime hs hp hD]
  simp [hp.ne_one,hp.ne_one.symm,best_unit hs,abs_mul,abs_of_neg hn,abs_of_nonpos hw]
  ring

theorem cap2GroupedTri_strict {n t p : ℕ} {D : Finset ℕ} (hs : QuadSupport D idQ)
    (hp : p.Prime) (hD : p ∈ D) (he : cap2Err n t p ≠ 0) :
    cap2GroupedTri n t D < cap2WeightedTri n t D := by
  have h : cap2WeightedTri n t D = ∑ m ∈ cap2LcmImage D, fiberTriangle n t D m :=
    (lcm_fiber_sum D (fun v => |best D idQ v.1 * best D idQ v.2 *
      cap2Err n t (v.1.lcm v.2)|)).symm
  rw [h,cap2GroupedTri]
  apply sum_lt_sum
  · intro m _
    rw [lambda2Weight,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun v hv => by rw [(mem_filter.mp hv).2]
  · refine ⟨p,mem_image.mpr ⟨(p,p),mem_product.mpr ⟨hD,hD⟩,by simp⟩,?_⟩
    rw [prime_collision_credit n t hs hp hD]
    exact lt_add_of_pos_right _ (mul_pos
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (best_at_prime_neg hs hp hD).ne))
      (abs_pos.mpr he))

end
end ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure
