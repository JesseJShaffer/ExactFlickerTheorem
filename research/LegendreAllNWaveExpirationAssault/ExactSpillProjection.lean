import FullBankProjection
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreCubeLPFGeode FirstWave Park01Legendre942 LegendreHeadCapAndAdaptiveGeode
open GoldbachO1GreedyDualOffDiag LegendreQuadMajorantAndSqfreeDepth
noncomputable section

theorem full_support_ok (n : ℕ) : QuadSupport (fullCut n).divisors idQ := by
  rw [← complete_support]
  exact cap2Set_quadSupport n _ (fullCut_pos n)

theorem bank_empty_iff (n b : ℕ) : (fullCut n).Coprime b ↔
    midBankOmega (genPrimeAt n) (scanY n 2) b = 0 := by
  unfold fullCut midBankOmega bankOmega
  rw [Nat.coprime_prod_left_iff,card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_filter]
  constructor
  · rintro h p ⟨⟨hi,hp⟩,dv⟩
    exact hp.coprime_iff_not_dvd.mp (h p ⟨hi,hp⟩) dv
  · intro h p hp
    exact hp.2.coprime_iff_not_dvd.mpr fun dv => h p ⟨hp,dv⟩

variable {n t : ℕ}

theorem cap2_read_exact (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    {v : Σ _ : ℕ, Σ _ : ℕ, ℕ} (hv : v ∈ cap2Rows n t) :
    scanWeight (fullCut n).divisors (best (fullCut n).divisors idQ) v.2.2 =
      if v.2.2.Prime then 1 else 0 := by
  obtain ⟨a,p,b⟩ := v
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  obtain ⟨hb,hy,hw,hup⟩ := cap_bounds hc hv
  simp only [reflected_read (full_support_ok n),bank_empty_iff,
    mid_bank_zero_iff_prime (y := scanY n 2) hw hb hy hup]

/-- All physical labels remain in the carrier. A surviving quotient contributes
once per label, including the boundary row with coincident factors. -/
theorem spill_projection (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    cap2Form n t (fullCut n).divisors (best (fullCut n).divisors idQ) =
      (spill4 n 2 t : ℚ) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hb (p : ℕ) (hp : p.Prime) (dv : p ∣ genPrimorial n) : p ≤ scanY n 2 :=
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp |>.mp dv).trans
      (scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ)))
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have h : (spill4 n 2 t : ℤ) = ∑ v ∈ cap2Rows n t, if v.2.2.Prime then (1:ℤ) else 0 :=
    spill_indicator_sum hw hl hb hc
  have e : (spill4 n 2 t : ℚ) = ∑ v ∈ cap2Rows n t, if v.2.2.Prime then (1:ℚ) else 0 := by
    exact_mod_cast h
  rw [e,← cap2_projection]
  refine sum_congr rfl fun v hv => ?_
  rw [cap2_read_exact hn ht hv]
  split <;> norm_num

/-- The unrestricted coherent optimum is attained at a specified cut for
every stage and start, independently of any existence of a prime. -/
theorem full_cut_minimizes (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    IsLeast {x : ℚ | ∃ c : ℕ, 1 ≤ c ∧
      x = (cap2Card n t : ℚ) / totalG (cap2SetSelbergSupport n c) idQ +
        cap2CoherentErr n t (cap2SetSelbergSupport n c)} (spill4 n 2 t : ℚ) := by
  constructor
  · refine ⟨fullCut n,fullCut_pos n,?_⟩
    rw [complete_support,← selberg_cap2set_main_plus_err_decomp n t (full_support_ok n)]
    exact (spill_projection hn ht).symm
  · rintro _ ⟨c,hc,rfl⟩
    have hs := cap2Set_quadSupport n c hc
    rw [← selberg_cap2set_main_plus_err_decomp n t hs]
    exact shieldSpill_le_selberg_cap2set_lcmForm hn ht hc (best_unit hs)

/-- A dual trough test with no real or rational budget variables. -/
theorem coherent_all_starts_iff (hn : 2 ≤ n) :
    Cap2TroughBudget n ↔
      ∀ t ∈ freshGaps n 2, spill4 n 2 t < blockPure (genPrimorial n) t 2 := by
  rw [← trough_reduction]
  constructor
  · intro h t ht hm
    obtain ⟨c,hc,hc'⟩ := h t ht hm
    exact Nat.cast_lt.mp (lt_of_le_of_lt
      ((full_cut_minimizes hn ht).2 ⟨c,hc,rfl⟩) hc')
  · intro h t ht hm
    obtain ⟨c,hc,he⟩ := (full_cut_minimizes hn ht).1
    refine ⟨c,hc,?_⟩
    dsimp only
    rw [← he]
    exact_mod_cast h t ht hm

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
