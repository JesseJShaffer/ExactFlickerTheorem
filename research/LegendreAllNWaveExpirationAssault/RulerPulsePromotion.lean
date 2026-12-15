import PrefixUnitCrest
import FlickerWaveform.PrefixCoset_Definition
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open FlickerWaveform.PrefixCoset_Definition

def prefixPulse (W d j : ℕ) : ℤ := bFilterW W j * b_pulse_z j d

theorem prefix_pulse_eq {j d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (W : ℕ) :
    prefixPulse W d j = if j.Coprime W ∧ d ∣ j then 1 else 0 := by
  rw [prefixPulse,prefix_indicator]
  by_cases h : d ∣ j
  · rw [(b_pulse_z_eq_one_iff_dvd hj hd).mpr h]
    simp [h]
  rw [(b_pulse_z_eq_zero_iff_not_dvd hj hd).mpr h]
  simp [h]

theorem prefix_pulse_promote {j q d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d)
    (hq : q.Prime) (hc : q.Coprime d) (W : ℕ) :
    prefixPulse (q*W) d j = prefixPulse W d j - prefixPulse W (q*d) j := by
  have hqj : j.Coprime q ↔ ¬q ∣ j := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
  have hq' : q*d ∣ j ↔ q ∣ j ∧ d ∣ j :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [prefix_pulse_eq hj hd,prefix_pulse_eq hj hd,prefix_pulse_eq hj (Nat.mul_pos hq.pos hd)]
  simp only [Nat.coprime_mul_iff_right,hqj,hq']
  by_cases h : q ∣ j <;> simp [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
