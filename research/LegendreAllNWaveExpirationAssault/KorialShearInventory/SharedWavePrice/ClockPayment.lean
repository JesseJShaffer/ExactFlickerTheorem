import ClockSupport
import WaveScanScale
import WaveRepeatedLimit
import WaveTerminalDecay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
variable {n c p m b : ℕ}
open FirstWave LegendreCubeLPFGeode
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {a K t : ℕ}

def ClockCovered (n K b : ℕ) : Prop :=
  ∃ p j : ℕ, p.Prime ∧ (genPrimeAt n < p ∧ p ≤ scanY n 2) ∧ p ∣ b ∧
    p ≤ genPrimeAt (n+1)^j ∧ j*2^(midBankOmega (genPrimeAt n) (scanY n 2) b-1) ≤ K

theorem clock_covered_price (hn : 256 ≤ n) (hc : 1 ≤ c) (h : ClockCovered n K b) :
    let D := cap2SetSelbergSupport n c
    (scanWeight D (best D idQ) b)^2 ≤ (32/15*(K:ℚ))^2/(totalG D idQ)^2 := by
  intro D
  obtain ⟨p,j,hp,hr,hb,hj,he⟩ := h
  have hg := totalG_pos (cap2Set_quadSupport n c hc)
  refine (le_div_iff₀ (pow_pos hg _)).mpr ?_
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((clock_strike_bound hn hc hp hr hb hj).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num))) _

theorem clock_covered_grid (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c)
    {S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ)} (hS : S ⊆ cap2Rows n t)
    (hd : ∀ v ∈ S, ClockCovered n K v.2.2) :
    let D := cap2SetSelbergSupport n c
    ∑ v ∈ S, (scanWeight D (best D idQ) v.2.2)^2 ≤
      (K:ℚ)^2 * (5*(genPrimorial n:ℚ)/(2*(totalG D idQ)^2)) := by
  intro D
  have hs := (Nat.mul_le_mul_left 100 (card_le_card hS)).trans (wave_surface_minority hn ht)
  have h1 : (100:ℚ)*S.card ≤ 41*(genPrimorial n:ℚ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ _v ∈ S, (32/15*(K:ℚ))^2/(totalG D idQ)^2 :=
      sum_le_sum fun _ h => clock_covered_price hn hc (hd _ h)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hg : 0 < totalG D idQ := totalG_pos (cap2Set_quadSupport n c hc)
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (K:ℚ)),
        mul_nonneg (Nat.cast_nonneg (α := ℚ) (genPrimorial n)) (sq_nonneg (K:ℚ))]

/-- One payment for the entire covered part, even with growing K. -/
theorem clock_covered_decay (ha : 1 ≤ a) (hk : 1 ≤ K) (hn : (48*(a*K^2))^3 ≤ n)
    (ht : t ∈ freshGaps n 2) {S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ)} (hS : S ⊆ cap2Rows n t)
    (hd : ∀ v ∈ S, ClockCovered n K v.2.2) :
    let D := cap2SetSelbergSupport n (scanY n 2)
    ∑ v ∈ S, (scanWeight D (best D idQ) v.2.2)^2 ≤
      (genPrimorial n:ℚ)/(a*harmonicQ (scanY n 2)) := by
  intro D
  have hv : 1 ≤ a*K^2 := Nat.mul_pos ha (Nat.pow_pos hk)
  have hn' : 256 ≤ n := le_trans (by norm_num : 256 ≤ (48*1)^3)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) 3).trans hn)
  have hc := (genPrimeAt_prime _).one_le.trans (wave_next_head (show 3 ≤ n by linarith))
  refine (clock_covered_grid hn' ht hc hS hd).trans ?_
  have hr := wave_terminal_rung hv hn
  dsimp only at hr
  refine (mul_le_mul_of_nonneg_left hr (sq_nonneg (K:ℚ))).trans_eq ?_
  have hK : (0:ℚ) < K := Nat.cast_pos.mpr hk
  push_cast
  field_simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
