import AnalyticPositiveStack
import AnalyticColumnScale
import AnalyticLayerDensity
import AnalyticLayerStart
import RulerPulsePromotion
import RankRulerSchedule
import CrossingRulerThreshold
import LayeredBank
import BandSchedule
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

theorem positive_read_ext {A : (ℕ → ℤ) →+ ℝ}
    (ha : ∀ f g : ℕ → ℤ, (∀ j, 1 ≤ j → |f j| ≤ g j) → |A f| ≤ A g)
    {f g : ℕ → ℤ} (he : ∀ j, 1 ≤ j → f j = g j) : A f = A g := by
  have h := ha (f-g) 0 fun j hj => by simp [he j hj]
  rw [map_zero,map_sub,abs_nonpos_iff,sub_eq_zero] at h
  exact h

/-- The same local error certificate handles the price on prime rays
and the reference grid, with separate masses on the same support. -/
theorem weighted_gate {A : (ℕ → ℤ) →+ ℝ} {N : ℕ} {T B : ℝ}
    (hl : 568000 ≤ Nat.log 2 N) (ht : 0 ≤ T) (htb : T ≤ B)
    (ha : ∀ f g : ℕ → ℤ, (∀ j, 1 ≤ j → |f j| ≤ g j) → |A f| ≤ A g)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ phaseFactor N →
      phaseFactor N*|d*A (fun j => b_pulse_z j d)-T| ≤ B) :
    (bankExponent N:ℝ)*1024*|A (waveGate (rankRuler N) 1)-unitShare (rankRuler N)*T| ≤ B := by
  let F := phaseFactor N
  have hf : 1 ≤ F := le_trans (by norm_num) (phase_factor_room (le_trans (by norm_num) hl)).1
  have hh : (0:ℝ)<F := by exact_mod_cast hf
  have hb : (0:ℝ)<bankExponent N := by unfold bankExponent;positivity
  rw [mul_comm,←le_div_iff₀ (by positivity : (0:ℝ)<bankExponent N*1024)]
  have hx := weighted_stack (d:=1) (i:=0) (a:=Nat.log 2 (Nat.log 2 N/568000)) ht htb hf ha
  suffices hh' : |(1:ℕ)*A (waveGate (rankRuler N) 1)-unitShare (rankRuler N)*T| ≤
      columnSlack (bankExponent N) 0 B by simpa [columnSlack,layerWeight] using hh'
  refine hx ?_ le_rfl (Nat.coprime_one_left _) (bank_power_room hl)
  intro v hv hu hc
  have he : unitShare 2 = 1/2 := by
    have h' := unit_share_eq 2
    rw [double_ruler,Nat.totient_prime Nat.prime_two] at h'
    norm_num at h'
    linarith
  have hh0 : A (waveGate 2 v) = A (fun j => b_pulse_z j v) -
      A (fun j => b_pulse_z j (2*v)) := by
    rw [←map_sub]
    apply positive_read_ext ha
    intro j hj
    rw [double_ruler] at hc
    have ht' := prefix_pulse_promote hj hv Nat.prime_two hc.symm 1
    rw [mul_one] at ht'
    rw [waveGate,double_ruler,ht',Pi.sub_apply]
    have aux (d : ℕ) (hd : 1 ≤ d) : prefixPulse 1 d j = b_pulse_z j d := by
      rw [prefix_pulse_eq hj hd]
      by_cases hh' : d ∣ j
      · simp [hh',(b_pulse_z_eq_one_iff_dvd hj hd).mpr hh']
      simp [hh',(b_pulse_z_eq_zero_iff_not_dvd hj hd).mpr hh']
    rw [aux v hv,aux _ (Nat.mul_pos (by norm_num) hv)]
  have h1 := h v hv (le_trans (by linarith only [hv]) hu)
  have h2 := h (2*v) (Nat.mul_pos (by norm_num) hv) hu
  rw [Nat.cast_mul,Nat.cast_ofNat] at h2
  rw [hh0,he,le_div_iff₀ hh,mul_comm]
  rw [←abs_of_pos hh,←abs_mul,abs_le] at h1 h2 ⊢
  have hl' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ v by exact_mod_cast hv) (ht.trans htb)
  constructor <;> linarith only [h1,h2,hl',ht.trans htb]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
