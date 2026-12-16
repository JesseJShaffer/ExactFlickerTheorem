import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open LegendreHeadCapAndAdaptiveGeode LegendreCubeLPFGeode
variable {n t c b : ℕ}

def struckRows (n t : ℕ) :=
  (cap2Rows n t).filter fun v => 0 < midBankOmega (genPrimeAt n) (scanY n 2) v.2.2

noncomputable def struckMass (n t c : ℕ) :=
  let D := cap2SetSelbergSupport n c
  ∑ v ∈ struckRows n t, (scanWeight D (best D idQ) v.2.2)^2

theorem clear_weight {D : Finset ℕ} (hD : D = cap2SetSelbergSupport n c)
    (hc : 1 ≤ c) (hb : midBankOmega (genPrimeAt n) (scanY n 2) b = 0) :
    scanWeight D (best D idQ) b = 1 := by
  subst D
  have hs := cap2Set_quadSupport n c hc
  rw [scanWeight,sum_eq_single_of_mem 1 (show 1 ∈ (cap2SetSelbergSupport n c).filter (· ∣ b) from
    mem_filter.mpr ⟨hs.unit,one_dvd b⟩)]
  · exact best_unit hs
  intro d hd hn
  obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
  let p := d.minFac
  have hp := Nat.minFac_prime hn
  have h0 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have he := (mem_filter.mp hd).2.2 p
    (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd _,Nat.ne_of_gt h0⟩)
  exact (ne_of_gt (show 0 < midBankOmega (genPrimeAt n) (scanY n 2) b from
    by
      unfold midBankOmega bankOmega
      apply card_pos.mpr
      exact ⟨p,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr he,hp⟩,(Nat.minFac_dvd d).trans hdiv⟩⟩) hb).elim

theorem clear_rows_spill (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    spill4 n 2 t =
      ((cap2Rows n t).filter fun v => midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 = 0).card := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hbase := scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ))
  have hb (p : ℕ) (hp : p.Prime) (dv : p ∣ genPrimorial n) : p ≤ scanY n 2 :=
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp |>.mp dv).trans hbase
  have wh : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  rw [spill4,spill_eq_prime_cap_card wh hl hb hc]
  refine congrArg Finset.card (filter_congr ?_)
  rintro ⟨a,p,b⟩ hx
  obtain ⟨h0,hy,hb',hu'⟩ := cap_bounds hc hx
  exact (mid_bank_zero_iff_prime hb' h0 hy hu').symm

/-- Each clear row contributes exactly one. The whole projection surplus
    comes from the complementary set of physically struck cofactors. -/
theorem projection_spill_struck (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    cap2Form n t D (best D idQ) = spill4 n 2 t + struckMass n t c := by
  intro D
  rw [← cap2_projection,clear_rows_spill hn ht]
  rw [← sum_filter_add_sum_filter_not _ (fun v => midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 = 0)]
  apply congrArg₂ (· + ·)
  · let S := (cap2Rows n t).filter fun v => midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 = 0
    trans ∑ _x ∈ S, (1:ℚ)
    · refine sum_congr rfl fun v hv => ?_
      rw [clear_weight (D := D) rfl hc (mem_filter.mp hv).2,one_pow]
    · rw [sum_const,nsmul_eq_mul,mul_one]
  · unfold struckMass struckRows
    refine sum_congr (filter_congr fun v _ => Nat.pos_iff_ne_zero.symm) fun _ _ => rfl
    

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
