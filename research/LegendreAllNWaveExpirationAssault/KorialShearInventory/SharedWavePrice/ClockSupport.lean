import ClockFibers
import ClockBoundary
import DivisorClock
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
variable {n c p m b : ℕ}
open LegendreCubeLPFGeode
variable {j : ℕ}

theorem clock_fiber_card (hc : 1 ≤ c)
    (hp : p.Prime) (hr : genPrimeAt n < p ∧ p ≤ scanY n 2) (hb : p ∣ b) :
    (clockFibers n c p b).card ≤ 2 ^ (midBankOmega (genPrimeAt n) (scanY n 2) b - 1) := by
  let S := ((Ioc (genPrimeAt n) (scanY n 2)).filter Nat.Prime).filter (· ∣ b)
  have hS : p ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hr,hp⟩,hb⟩
  have sub : clockFibers n c p b ⊆ (S.erase p).powerset.image (fun F => ∏ r ∈ F, r) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hn⟩ := mem_filter.mp (mem_filter.mp hm).1
    have hf := (cap2Set_quadSupport n c hc).free _ hm
    have hx := hf.squarefree_of_dvd (Nat.gcd_dvd_left m b)
    refine mem_image.mpr ⟨(m.gcd b).primeFactors,mem_powerset.mpr ?_,
      Nat.prod_primeFactors_of_squarefree hx⟩
    intro r h
    obtain ⟨hu,hr',_⟩ := Nat.mem_primeFactors.mp h
    have hv := hr'.trans (Nat.gcd_dvd_left m b)
    have ht := (mem_filter.mp hm).2.2 _ (Nat.mem_primeFactors.mpr
      ⟨hu,hv,Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1⟩)
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hv),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ht,hu⟩,hr'.trans (Nat.gcd_dvd_right m b)⟩⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_powerset,card_erase_of_mem hS]
  exact le_rfl

theorem clock_strike_bound (hn : 256 ≤ n) (hc : 1 ≤ c)
    (hp : p.Prime) (hr : genPrimeAt n < p ∧ p ≤ scanY n 2) (hb : p ∣ b)
    (hj : p ≤ genPrimeAt (n+1)^j) :
    let D := cap2SetSelbergSupport n c
    |scanWeight D (best D idQ) b * totalG D idQ| ≤
      32/15*((j*2^(midBankOmega (genPrimeAt n) (scanY n 2) b-1) : ℕ):ℚ) := by
  intro D
  have h := clock_border_projection hc hp hr hb
  dsimp only at h
  unfold D
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ((clock_fiber_total hn hc hj b).trans ?_)
  have hcard : ((clockFibers n c p b).card:ℚ) ≤
      ((2^(midBankOmega (genPrimeAt n) (scanY n 2) b - 1):ℕ):ℚ) :=
    Nat.cast_le.mpr (clock_fiber_card hc hp hr hb)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℚ) ≤ 32/15*j)).trans_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
