import DivisorClock
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
variable {n c p m b : ℕ}

def clockBorder (n c p : ℕ) :=
  ((cap2SetSelbergSupport n c).filter fun m => ¬ p ∣ m).filter fun m => c < p*m

theorem clock_extend_support (hc : 1 ≤ c)
    (hp : p.Prime) (hr : genPrimeAt n < p ∧ p ≤ scanY n 2)
    (hm : m ∈ cap2SetSelbergSupport n c) (h : ¬ p ∣ m) (he : p*m ≤ c) :
    p*m ∈ cap2SetSelbergSupport n c := by
  have hs := cap2Set_quadSupport n c hc
  have hf := Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr h,hp.squarefree,hs.free _ hm⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos (support_pos hs hm),he⟩,
    Nat.prod_primeFactors_of_squarefree hf,?_⟩
  intro u hu
  rw [Nat.primeFactors_mul hp.ne_zero (support_pos hs hm).ne',hp.primeFactors] at hu
  rcases mem_union.mp hu with h1|h1
  · rwa [mem_singleton.mp h1]
  · exact (mem_filter.mp hm).2.2 u h1

theorem clock_pair_image (hc : 1 ≤ c)
    (hp : p.Prime) (hr : genPrimeAt n < p ∧ p ≤ scanY n 2) :
    let D := cap2SetSelbergSupport n c
    D.filter (p ∣ ·) = ((D.filter fun m => ¬ p ∣ m).filter fun m => p*m ≤ c).image (p*·) := by
  intro D
  have hs := cap2Set_quadSupport n c hc
  ext m
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hm,k,rfl⟩
    have hf := Nat.squarefree_mul_iff.mp (hs.free _ hm)
    have hk := hs.closed (dvd_mul_left k p) hm
    exact ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hp.coprime_iff_not_dvd.mp hf.1⟩,
      (mem_Icc.mp (mem_filter.mp hm).1).2⟩,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    simp only [mem_filter] at hk
    exact ⟨clock_extend_support hc hp hr hk.1.1 hk.1.2 hk.2,dvd_mul_right _ _⟩

/-- Exact for any struck prime in the band, without a restriction on the
    number of other strikes or on the exponent of the chosen prime. -/
theorem clock_border_projection (hc : 1 ≤ c)
    (hp : p.Prime) (hr : genPrimeAt n < p ∧ p ≤ scanY n 2) (hb : p ∣ b) :
    let D := cap2SetSelbergSupport n c
    scanWeight D (best D idQ) b * totalG D idQ =
      ∑ m ∈ clockBorder n c p, clockColumn m b := by
  intro D
  have hs := cap2Set_quadSupport n c hc
  let B := D.filter fun m => ¬ p ∣ m
  rw [clock_projection hs,← sum_filter_add_sum_filter_not D (p ∣ ·),clock_pair_image hc hp hr]
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have he : ∑ m ∈ B.filter (fun m => p*m ≤ c), clockColumn (p*m) b =
      -∑ m ∈ B.filter (fun m => p*m ≤ c), clockColumn m b := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨h0,h1⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact clock_hit_turn hp (hp.coprime_iff_not_dvd.mpr h1) (support_pos hs h0).ne' hb
  rw [he]
  have h := sum_filter_add_sum_filter_not B (fun m => p*m ≤ c) (fun m => clockColumn m b)
  simp only [not_le] at h
  change _ + ∑ m ∈ B, clockColumn m b = ∑ m ∈ B.filter (fun m => c < p*m), clockColumn m b
  rw [← h,neg_add_cancel_left]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
