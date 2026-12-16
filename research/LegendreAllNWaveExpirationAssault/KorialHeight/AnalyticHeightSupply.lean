import AnalyticKorialMoments
import AnalyticKorialFlow
import AnalyticHeightClip
import AnalyticRailBand
import AnalyticClipSupports
import AnalyticBeltReturn
import AnalyticBeltGain
import AnalyticRailWidth
import AnalyticRailGram
import AnalyticSignedHead
import AnalyticStrikeFold
import AnalyticStrikeLedger
import SupportCombs
import RiemannHypothesis.Research.PegBoard.Erdos1141MertensThird
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}
open PegBoard
variable {c N : ℕ}

theorem tower_mass_cap (hb : 3 ≤ b) : headGain b ≤ 3 * Real.log b := by
  have he : headGain b * wheelProd b = 1 := by
    have hset : b.primesLE = pulseBank b := by
      ext p
      rw [Nat.mem_primesLE,pulseBank,mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [wheelProd,hset,headGain,←prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hv : (1:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
  have hl := Real.log_pos (show 1<(b:ℝ) by exact_mod_cast (by linarith : 1<b))
  have h : 1/(3*Real.log b) ≤ wheelProd b := erdos_1141_mertens_third b hb
  rw [div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ (wheelProd_pos b)
  linarith only [he,h]

theorem clipped_moment_cap (hb : 3 ≤ b) (hl : L ≤ Real.log b) :
    stepMoment b L 1 ≤ 3*(Real.log b)^2 := by
  have hh := sum_le_sum (s:=(pulseBank b).powerset) fun S _ =>
    mul_le_mul_of_nonneg_left (show railTop L S ^ 1 ≤ Real.log b by
      rw [pow_one]; exact max_le ((sub_le_self _ (rail_log_nonneg S)).trans hl)
        (Real.log_natCast_nonneg b)) (rail_mass_nonneg S)
  rw [←sum_mul,mass_all] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (tower_mass_cap hb)
    (Real.log_natCast_nonneg b)).trans_eq (by ring))

theorem height_window_balance (hc : 10^12 ≤ Real.log c) (hcb : c ≤ b)
    (hs : b ≤ c^2) (hn : b*c^2 ≤ N) (A : ℕ) :
    let P := pulseBank b
    let L := strikeHeight (Real.log c)
    let T := Ioc A (A+2*N)
    2*(N:ℝ)*railFlow P L + strikeRefund b L T ≤
      ((T.filter (isZRough b)).card:ℝ)*stepMoment b L 1 ^ 2 + 3*N := by
  let P := pulseBank b
  let L := strikeHeight (Real.log c)
  let T := Ioc A (A+2*N)
  have ha := Nat.le_add_right A (2*N)
  have h1 := (abs_le.mp (rail_gram_clip ha (pulse_rails b)
    (f:=railTop L) (fun S => le_max_right ..))).1
  have h2 := supported_strike_cost hc hcb hs ha
  have h3 := strike_ledger b L T
  have hv : 0 ≤ railBill P (railTop L) := by
    unfold railBill railArea
    refine sum_nonneg fun S _ => mul_nonneg (rail_mass_nonneg S) ?_
    exact mul_nonneg (le_max_right ..) (Nat.cast_nonneg _)
  have h4 := pow_le_pow_left₀ hv (supported_bill hc hcb) 2
  have h5 : (b:ℝ)*c^2 ≤ N := by exact_mod_cast hn
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by linarith [bank_onset hc])
  have h6 := le_mul_of_one_le_left (sq_nonneg (c:ℝ)) hb
  have hw : ((↑(A+2*N:ℕ):ℝ)-A) = 2*N := by push_cast; ring
  have hm : stepMoment b L 1 = railArea P (railTop L) := by simp [P,stepMoment]
  dsimp only
  rw [hm]
  dsimp only [L,P,T,railFlow] at *
  rw [hw] at h1 h2
  linarith only [h1,h2,h3,h4,h5,h6]

theorem height_supply (hc : 10^12 ≤ Real.log c) (hcb : c ≤ b)
    (hs : b ≤ c^2) (hn : b*c^2 ≤ N) (hr : 6*Real.log b ≤ 7*Real.log c) (A : ℕ) :
    (N:ℝ) ≤ 1000*Real.log b*(((Ioc A (A+2*N)).filter (isZRough b)).card:ℝ) := by
  let L := strikeHeight (Real.log c)
  let J := stepMoment b L 1
  let T := Ioc A (A+2*N)
  let M := ((T.filter (isZRough b)).card:ℝ)
  have hb : 3 ≤ b := by linarith [bank_onset hc]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (by linarith [bank_onset hc] : 0<c))
    (Nat.cast_le.mpr hcb)
  have hx := hc.trans hlog
  have hl : L ≤ Real.log b := by unfold L strikeHeight; linarith
  have hp : 0 < L := by unfold L strikeHeight; linarith
  have h : 59999994 * Real.log b ≤ 70000000 * L := by unfold L strikeHeight; linarith
  have hg := korial_flow_relative hx (by linarith) h hl
  have hf := korial_flow_gain hx (by linarith) h hl
  have h0 : 0 ≤ strikeRefund b L T :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 : 24 ≤ railFlow (pulseBank b) L := by
    linarith only [hf,pow_le_pow_left₀ (show (0:ℝ)≤10^12 by norm_num) hx 3]
  have h2 : 3/1000*Real.log b*J ≤ 2*railFlow (pulseBank b) L - 3 := by
    unfold J; linarith only [h1,hg]
  have h3 : 0 < J := lt_of_lt_of_le (by positivity) (moment_first_lower (by linarith) hp hl)
  have h4 : 3/1000*Real.log b*J*N ≤ M*J^2 := by
    have h5 := height_window_balance hc hcb hs hn A
    dsimp only at h5
    unfold M J L T at *
    linarith only [h5,h0,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)]
  have h6 : (0:ℝ) < Real.log b := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 3/1000*Real.log b*J by positivity)
  change _ ≤ _ * (1000*Real.log b*M)
  have hcap : J ≤ 3*(Real.log b)^2 := clipped_moment_cap hb hl
  linarith only [h4,mul_le_mul_of_nonneg_left hcap
    (show 0 ≤ M*J by unfold M; positivity)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
