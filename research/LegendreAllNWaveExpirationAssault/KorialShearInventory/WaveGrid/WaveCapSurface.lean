import WaveRadii
import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreM7.WideLeakYRoughCutoffs
import Goldbach.Research.JhObstruction.JhOwners

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FirstWave LegendreCubeLPFGeode Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth LegendreM7
variable {n t R a d b : ℕ}

/-- Keep both endpoint clips. Replace the external prime label by a small
    head followed by the same radius test as on the exterior columns. -/
def waveDivisors (n t R a : ℕ) :=
  let W := genPrimorial n
  let U := (t+2)*W-1
  let y := scanY n 2
  (Icc (genPrimeAt (n+1)) U.sqrt).filter fun d =>
    waveGate y R d ∧ (scanCut n 2 < d ∧ d * max (2*d) ((y+1)^2) ≤ U) ∧ d ≤ U/a^2

def waveSurface (n t R : ℕ) :=
  let W := genPrimorial n
  (aShell W t 2 (scanCut n 2) (scanY n 2)).sigma fun a =>
    (waveDivisors n t R a).sigma fun d => unitB W t 2 d a

def waveSurvivors (n t R : ℕ) :=
  (waveSurface n t R).filter fun v => ¬ genPrimeAt (n+1) ∣ v.2.2

theorem waveSurface_exact (n t R : ℕ) :
    cap2Rows n t = (waveSurface n t R).filter fun v => v.2.1.Prime := by
  ext ⟨a,d,b⟩
  simp only [cap2Rows,Cap2Set,waveSurface,mem_sigma,mem_filter,waveDivisors,pShell,
    trimmedSources,sourceBank]
  constructor
  · rintro ⟨ha,⟨⟨⟨hd,hp⟩,hz,hh⟩,he⟩,hb⟩
    exact ⟨⟨ha,⟨hd,waveGate_prime hp ((wave_head_le_cut n).trans_lt hz),⟨hz,hh⟩,he⟩,hb⟩,hp⟩
  · rintro ⟨⟨ha,⟨hd,_,hc,he⟩,hb⟩,hp⟩
    exact ⟨ha,⟨⟨⟨hd,hp⟩,hc⟩,he⟩,hb⟩

theorem waveSurface_prices (n t R : ℕ) :
    cap2Card n t ≤ (waveSurface n t R).card ∧
    cap2Card n t - cap2DivCount n t (genPrimeAt (n+1)) ≤ (waveSurvivors n t R).card := by
  have hs : cap2Rows n t ⊆ waveSurface n t R := by
    rw [waveSurface_exact n t R]
    exact filter_subset _ _
  refine ⟨card_le_card hs,?_⟩
  let p := fun v : (Σ _ : ℕ, Σ _ : ℕ, ℕ) => genPrimeAt (n+1) ∣ v.2.2
  have h := card_filter_add_card_filter_not (s := cap2Rows n t) p
  change (cap2Rows n t).card - ((cap2Rows n t).filter p).card ≤ _
  rw [← h,Nat.add_sub_cancel_left]
  exact card_le_card (filter_subset_filter _ hs)

theorem waveSurface_bounds (ht : t ∈ freshGaps n 2)
    (h : (⟨a,d,b⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ waveSurface n t R) :
    scanY n 2 < a ∧ a ≤ scanCut n 2 ∧ scanCut n 2 < d ∧ waveGate (scanY n 2) R d ∧
    2*genPrimorial n < d*a ∧ d ≤ (scanTop n 2).sqrt ∧
    t*genPrimorial n ≤ d*a*b ∧ d*a*b ≤ (t+2)*genPrimorial n-1 ∧ a ≤ b ∧ 2*d ≤ a*b := by
  simp only [waveSurface,mem_sigma,aShell,mem_filter,waveDivisors] at h
  obtain ⟨⟨hai,hp⟩,⟨hdi,hg,⟨hd,_⟩,_⟩,hb⟩ := h
  have ha := (mem_Ioc.mp hai).1
  have hu := Nat.sub_le_sub_right (Nat.mul_le_mul_right (genPrimorial n)
    (Nat.add_le_add_right (mem_Icc.mp (mem_filter.mp ht).1).2 2)) 1
  have hs := (scan_unitB_single_digit (t := t) (n := n) (h := 2) (by norm_num) ha hd).1
  obtain ⟨⟨hl,hx⟩,hc,_⟩ := (mem_unitB hp.pos ((Nat.zero_le _).trans_lt hd)).mp hb
  have hda := (Nat.mul_le_mul_left (d*a) hc.1).trans hx
  refine ⟨ha,?_,hd,hg,hs,(mem_Icc.mp hdi).2.trans (Nat.sqrt_le_sqrt hu),hl,hx,hc⟩
  by_contra! h'
  have hlt := (hda.trans hu).trans_lt (wave_cut_bracket n).2
  rw [pow_succ,pow_two] at hlt
  exact hlt.not_ge (Nat.mul_le_mul (Nat.mul_le_mul hd h') h')

theorem waveSurface_one_digit (ha : scanY n 2 < a) (hd : scanCut n 2 < d) :
    (unitB (genPrimorial n) t 2 d a).card ≤ 1 := by
  have h := (scan_unitB_single_digit (t := t) (n := n) (h := 2) (by norm_num) ha hd).2
  rw [h]
  split <;> simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
