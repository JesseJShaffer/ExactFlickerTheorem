import WaveExterior
import WaveExteriorCount
import WaveRadii
import WaveScanScale
import WaveCapSurface
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FirstWave LegendreCubeLPFGeode Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open CubicRSCTrapezoidGrammar
variable {n t R x a b d : ℕ}

def waveBase (n t : ℕ) := waveSupply (spanW (genPrimorial n) t 2) (scanCut n 2)
def waveOuter (n t R : ℕ) :=
  waveExterior (spanW (genPrimorial n) t 2) (scanCut n 2) (scanY n 2) R

theorem wave_span_top (ht : t ∈ freshGaps n 2) (hx : x ∈ spanW (genPrimorial n) t 2) :
    x ≤ scanTop n 2 :=
  Nat.le_sub_one_of_lt ((mem_Ico.mp hx).2.trans_le (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (mem_Icc.mp (mem_filter.mp ht).1).2 _)))

theorem wave_grid_balance (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (R : ℕ) :
    (waveOuter n t R).card + blockPure (genPrimorial n) t 2 =
    (waveBase n t).card + (waveOuter n t R \ waveBase n t).card := by
  have hz := (genPrimeAt_prime (n+1)).one_le.trans ((wave_next_head hn).trans (wave_head_le_cut n))
  rw [blockPure_eq_prime_count_Ico (mem_Icc.mp (mem_filter.mp ht).1).1
    (Or.inl (show 1 ≤ n by linarith))]
  exact waveExterior_balance hz (wave_head_le_cut n)
    (fun _ h => wave_cut_before hn ht (mem_Ico.mp h).1)

/-- A surface row has all three coordinates strictly below the long exterior
    prime. This includes the composite labels allowed by a finite radius. -/
theorem wave_surface_outside (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : (⟨a,d,b⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ waveSurface n t R) (S : ℕ) :
    d*a*b ∉ waveOuter n t S := by
  intro he
  let x := d*a*b
  let z := scanCut n 2
  let y := scanY n 2
  obtain ⟨hf,e,hd⟩ := waveExterior_mem.mp he
  have hu : x ≤ scanTop n 2 := wave_span_top ht hf
  have hz := (genPrimeAt_prime (n+1)).one_le.trans ((wave_next_head hn).trans (wave_head_le_cut n))
  obtain ⟨ha,ha',hd',_,_,_,_,_,hab,hdb⟩ := waveSurface_bounds ht hr
  let u := x/e
  have hp : u.Prime := exterior_long_prime hz (hu.trans_lt (wave_cut_bracket n).2) hd
  have hue : e*u = x := Nat.mul_div_cancel' hd.2.2.1
  have heu : e ≤ u := hd.2.1
  have he1 : z < e := hd.1
  have hda : d*a > e := by
    by_contra! h
    have hl : (z+1)*(y+1) ≤ e := (Nat.mul_le_mul hd' ha).trans h
    have hlt : e*e < (z+1)*(y+1)^3 := ((Nat.mul_le_mul_left e heu).trans_eq hue).trans_lt
      (hu.trans_lt (yCubeAll_spec z (scanTop n 2)).2)
    apply hlt.not_ge
    calc
      _ ≤ ((z+1)*(y+1))*((z+1)*(y+1)) := by
        have h' : y+1 ≤ z+1 := Nat.succ_le_succ (wave_head_le_cut n)
        nlinarith only [Nat.mul_le_mul_left ((z+1)*(y+1)^2) h']
      _ ≤ _ := Nat.mul_le_mul hl hl
  have hb : b < u := lt_of_not_ge fun h =>
    (Nat.mul_lt_mul_of_lt_of_le hda h (hp.pos.trans_le h)).ne hue
  have hdlt : d < u := by
    by_contra! h
    have h1 : 0 < d := (Nat.zero_le _).trans_lt hd'
    have hs := Nat.mul_le_mul_left d hdb
    rw [← mul_assoc d a b] at hs
    have hs' : x ≤ d*d := hue ▸ Nat.mul_le_mul (heu.trans h) h
    change d*(2*d) ≤ x at hs
    nlinarith
  have hb0 : 0 < b := (Nat.zero_le _).trans_lt (ha.trans_le hab)
  have hdiv : u ∣ d*a*b := ⟨e,by rw [mul_comm u]; exact hue.symm⟩
  rcases hp.dvd_mul.mp hdiv with hl|hl
  · rcases hp.dvd_mul.mp hl with h|h
    · exact hdlt.not_ge (Nat.le_of_dvd ((Nat.zero_le _).trans_lt hd') h)
    · exact (hab.trans_lt hb).not_ge (Nat.le_of_dvd ((Nat.zero_le _).trans_lt ha) h)
  · exact hb.not_ge (Nat.le_of_dvd hb0 hl)

/-- A finite radius depending only on stage makes both tallies exact. -/
theorem wave_grid_exact (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : (scanTop n 2).sqrt ≤ (scanY n 2+1)*(scanY n 2+1+2*R)) :
    (waveOuter n t R).card + blockPure (genPrimorial n) t 2 = (waveBase n t).card ∧
    waveSurface n t R = cap2Rows n t := by
  have hy := (genPrimeAt_prime _).two_le.trans (wave_next_head hn)
  have hz : 1 ≤ scanCut n 2 := le_trans (by norm_num : 1 ≤ 2) (hy.trans (wave_head_le_cut n))
  have hs : waveOuter n t R ⊆ waveBase n t :=
    waveExterior_no_extra hz hy (wave_cut_bracket n).2 (fun _ h => wave_span_top ht h)
      (wave_short_ceiling hn) hr
  refine ⟨by rw [wave_grid_balance hn ht,sdiff_eq_empty_iff_subset.mpr hs,card_empty,add_zero],?_⟩
  rw [waveSurface_exact n t R]
  symm
  apply filter_eq_self.mpr
  rintro ⟨a,d,b⟩ h
  obtain ⟨_,_,hd,hg,_,htop,_⟩ := waveSurface_bounds ht h
  exact of_not_not fun he => (waveGate_wall (hz.trans_lt hd) he hy
    (htop.trans_lt (wave_short_ceiling hn)) hg).not_ge (htop.trans hr)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
