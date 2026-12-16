import SurfaceSources
import WaveAddressPairs
import Goldbach.Research.JhObstruction.JhBoard
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n t x p a b d c : ℕ}

theorem source_avoids_support {m : ℕ} (hp : p ∈ afterBank n x)
    (hm : m ∈ cap2SetSelbergSupport n c) : m.Coprime p := by
  obtain ⟨hp,hy,_⟩ := mem_after_bank.mp hp
  have h0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  exact (hp.coprime_iff_not_dvd.mpr fun hd => hy.not_ge
    ((mem_filter.mp hm).2.2 _ (Nat.mem_primeFactors.mpr ⟨hp,hd,h0.ne'⟩)).2).symm

theorem surface_clear_transport (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    {v : WaveMark} (hv : v ∈ cap2Rows n t) (c : ℕ) (w : ℕ → ℚ) :
    let D := cap2SetSelbergSupport n c
    scanWeight D w (waveAddress v) = scanWeight D w v.2.2 := by
  rcases v with ⟨a,d,b⟩
  intro D
  obtain ⟨ha,hd,_⟩ := surface_mark_sources hn ht hv
  have he : D.filter (· ∣ d*a*b) = D.filter (· ∣ b) := by
    apply filter_congr
    intro m hm
    have hc := (source_avoids_support hd hm).mul_right (source_avoids_support ha hm)
    exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  unfold scanWeight
  change ∑ m ∈ D.filter (· ∣ d*a*b), w m = _
  rw [he]

theorem surface_onto_board (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (v : WaveMark) (hv : v ∈ cap2Rows n t) : waveAddress v ∈ board (genPrimorial n) t 2 := by
  rcases v with ⟨a,d,b⟩
  exact (surface_mark_sources hn ht hv).2.2.2

theorem surface_weighted_projection (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (c : ℕ) (w : ℕ → ℚ) :
    let D := cap2SetSelbergSupport n c
    cap2Form n t D w =
      ∑ x ∈ board (genPrimorial n) t 2, ((surfaceAt n t x).card:ℚ)*(scanWeight D w x)^2 := by
  intro D
  rw [← cap2_projection,← sum_fiberwise_of_maps_to (surface_onto_board hn ht)]
  refine sum_congr rfl fun x _ => ?_
  trans ∑ _v ∈ surfaceAt n t x, (scanWeight D w x)^2
  · refine sum_congr rfl fun v hv => ?_
    rw [← (mem_filter.mp hv).2,surface_clear_transport hn ht (mem_filter.mp hv).1]
  rw [sum_const,nsmul_eq_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
