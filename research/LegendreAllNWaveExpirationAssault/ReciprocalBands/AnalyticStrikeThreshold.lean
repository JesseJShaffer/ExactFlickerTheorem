import AnalyticStrikeSpread
import AnalyticStrikeDrop
import AnalyticAdaptiveHead
import AnalyticPhaseReserve
import AnalyticBandReserve
import AnalyticSignedHead
import ReciprocalPhaseDepth
import ReciprocalFixedRoots
import ReciprocalBandBalance
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
noncomputable section

variable {N : ℕ}

theorem phase_half_mass (hl : 4000000000 ≤ Nat.log 2 N)
    (hy : phaseHead N ≤ N.sqrt) :
    (∑ p ∈ priceBand (phaseHead N) N.sqrt, 1/(p:ℝ)) ≤ 63/10 := by
  let s := phaseHead N
  obtain ⟨hs,ht,_⟩ := phase_head_size hl
  have hh : 0 < Real.log s := by unfold s; linarith
  have hp := Nat.zero_lt_of_lt hs
  have hy' := hp.trans_le hy
  have hpow := (Nat.sqrt_le N).trans (phase_head_horizon hl).le
  rw [← sq] at hpow
  have he := (Nat.cast_le (α := ℝ)).mpr hpow
  rw [Nat.cast_pow,Nat.cast_pow] at he
  have hr := Real.log_le_log (by positivity : 0 < (N.sqrt:ℝ)^2) he
  rw [Real.log_pow,Real.log_pow] at hr
  norm_num at hr
  change 2 * Real.log N.sqrt ≤ 947 * Real.log s at hr
  have hv : Real.log N.sqrt / Real.log s ≤ (2:ℝ)^9 := by
    rw [div_le_iff₀ hh]
    linarith
  have hc := Real.log_le_log (div_pos (hh.trans_le (Real.log_le_log
    (by positivity : 0 < (s:ℝ)) (by exact_mod_cast hy : (s:ℝ) ≤ N.sqrt))) hh) hv
  rw [Real.log_pow] at hc
  norm_num at hc
  have hf : 3 / Real.log s ≤ 3/2000 := by
    rw [div_le_iff₀ hh]
    unfold s
    linarith
  refine (reciprocal_prime_sum_elementary_bounds (le_trans (by norm_num) hs) hy).2.trans ?_
  dsimp only [s] at hf hc
  linarith only [hf,hc,log_two_atanh_threeTerm_sandwich.2]

/-- Sparse high-loss primes cannot exhaust the reserve. The mixed term is
    retained, including on the two sides of the cube cut. -/
theorem heavy_strike_balance (hl : 4000000000 ≤ Nat.log 2 N) :
    let s := phaseHead N
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(76/1000) + headGain s * screenSum N s (mixCredit y z) ≤
      headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) +
      2*N*(425/100)*(∑ p ∈ heavyLabels N s y y z, 1/(p:ℝ)) := by
  intro s y z
  have hy := (last_root_place (le_trans (by norm_num) hl)).2.1
  have hs : s ≤ y := (phase_head_place hl).trans hy
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hc := shell_cross_cut N
  have hv := phase_screen_reserve hl hs hz (Nat.sqrt_le_self N)
    (by rw [sq]; exact (Nat.lt_succ_sqrt N).le)
  have hr := positive_spread hl (le_refl s) hs (le_refl y) hc
  have h0 : headGain s * screenSum N s (bandValue y z) ≤ positiveHead N s y z :=
    le_max_left ..
  have h1 : positiveHead N y y z ≤ headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) := by
    apply max_le
    · apply mul_le_mul_of_nonneg_left _ (gain_pos _).le
      have h := phase_terminal_read (Nat.sqrt_le_self N) hc (icbrtNat_spec _).2
      exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => Nat.cast_nonneg _))).trans h.le
    exact mul_nonneg (gain_pos _).le (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (phase_half_mass hl hs) (Nat.cast_nonneg (α:=ℝ) N)
  dsimp only [s,y,z] at h0 h1 hv hr ⊢
  linarith only [hv,hr,h0,h1,hh]

theorem missed_shell_many_heavy (hl : 4000000000 ≤ Nat.log 2 N) (hm : ¬ShellPrime N) :
    let s := phaseHead N
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    1/56 < ∑ p ∈ heavyLabels N s y y z, 1/(p:ℝ) := by
  have h := heavy_strike_balance hl
  have hp : (shellSet N).filter Nat.Prime = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact hm ⟨x,hp,(mem_Ioc.mp hx).1,by nlinarith [(mem_Ioc.mp hx).2]⟩
  have hn : 0 < N := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hl
  dsimp only at h ⊢
  rw [hp,card_empty,Nat.cast_zero,mul_zero,zero_add] at h
  have ht := (le_add_of_nonneg_right (mul_nonneg (gain_pos _).le
    (sum_nonneg (fun _ _ => by unfold mixCredit; positivity)))).trans h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (N:ℝ) by positivity)
  linarith only [ht,show 0 < (N:ℝ) by positivity]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
