import WaveAddressPairs
import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhOwners
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth LegendreCubeLPFGeode
variable {n t x p a b d c : ℕ}

/-- Proper sources strictly after the stage's cofactor bank. -/
def afterBank (n x : ℕ) := (sourceBank (scanY n 2+1) x).filter (· ∣ x)

theorem mem_after_bank :
    p ∈ afterBank n x ↔ p.Prime ∧ scanY n 2 < p ∧ p ∣ x ∧ p*p ≤ x := by
  simp only [afterBank,sourceBank,mem_filter,mem_Icc,Nat.le_sqrt,Nat.succ_le_iff]
  tauto

def surfaceAt (n t x : ℕ) := (cap2Rows n t).filter fun v => waveAddress v = x

theorem source_is_unit (hn : 3 ≤ n) (hp : p ∈ afterBank n x) :
    p.Coprime (genPrimorial n) := by
  obtain ⟨pp,hs,_⟩ := mem_after_bank.mp hp
  have he := (genPrimeAt_strictMono (Nat.lt_succ_self n)).trans_le (wave_next_head hn)
  exact pp.coprime_iff_not_dvd.mpr fun h => (he.trans hs).not_ge
    (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p pp).mp h)

theorem surface_mark_sources (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hv : (⟨a,d,b⟩ : WaveMark) ∈ cap2Rows n t) :
    a ∈ afterBank n (d*a*b) ∧ d ∈ afterBank n (d*a*b) ∧ a < d ∧
      d*a*b ∈ board (genPrimorial n) t 2 := by
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have he : (t+2)*genPrimorial n-1 ≤ scanTop n 2 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 2)) 1
  have haz := cap2set_a_le_z (he.trans_lt (wave_cut_bracket n).2) hv
  obtain ⟨ha,hd⟩ := mem_sigma.mp hv
  obtain ⟨hd,hb⟩ := mem_sigma.mp hd
  have hp := (mem_filter.mp ha).2
  have hq := trimmed_prime (mem_filter.mp hd).1
  have hy := (mem_Ioc.mp (mem_filter.mp ha).1).1
  obtain ⟨⟨hl,hu'⟩,⟨hab,hdb⟩,hc⟩ := (mem_unitB hp.pos hq.pos).mp hb
  have ha' : a ∈ afterBank n (d*a*b) := mem_after_bank.mpr ⟨hp,hy,
    dvd_mul_of_dvd_left (dvd_mul_left a d) b,Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hq.pos) hab⟩
  have hd' : d ∈ afterBank n (d*a*b) := by
    refine mem_after_bank.mpr ⟨hq,hy.trans haz.2,dvd_mul_of_dvd_left (dvd_mul_right d a) b,?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left d ((Nat.le_mul_of_pos_left d (by norm_num : 0 < 2)).trans hdb)
  refine ⟨ha',hd',haz.2,mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,?_⟩,?_⟩⟩
  · have hw : 0 < (t+2)*genPrimorial n := Nat.mul_pos (by linarith) (lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n))
    exact hu'.trans_lt (Nat.sub_lt hw Nat.one_pos)
  · exact ((source_is_unit hn hd').mul_left (source_is_unit hn ha')).mul_left hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
