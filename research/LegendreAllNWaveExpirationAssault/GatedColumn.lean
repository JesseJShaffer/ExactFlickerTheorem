import RulerPulsePromotion
import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open ExactSpecies.SignedRSC_CarrierBridge

def gatedColumn (x T W d : ℕ) :=
  (Ioc x (x+T)).filter (fun j => j.Coprime W ∧ d ∣ j)

theorem gated_column_pulse {d : ℕ} (hd : 0 < d) (x T W : ℕ) :
    ∑ j ∈ Ioc x (x+T), prefixPulse W d j = ((gatedColumn x T W d).card : ℤ) := by
  have he : ∀ j ∈ Ioc x (x+T), prefixPulse W d j =
      if j.Coprime W ∧ d ∣ j then (1:ℤ) else 0 :=
    fun j hj => prefix_pulse_eq ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1) hd _
  rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem gated_double_debit {d : ℕ} (hd : 0 < d) (hc : d.Coprime 2) (x T : ℕ) :
    (gatedColumn x T 2 d).card+(gatedColumn x T 1 (2*d)).card =
      (gatedColumn x T 1 d).card := by
  have h2 := Nat.mul_pos (by norm_num : 0<2) hd
  have he : ∀ j ∈ Ioc x (x+T), prefixPulse 2 d j =
      prefixPulse 1 d j - prefixPulse 1 (2*d) j := fun j hj => by
    simpa using prefix_pulse_promote ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)
      hd Nat.prime_two hc.symm 1
  have h := sum_congr (s₁:=Ioc x (x+T)) rfl he
  rw [sum_sub_distrib,gated_column_pulse hd,gated_column_pulse hd,gated_column_pulse h2,
    eq_sub_iff_add_eq] at h
  exact_mod_cast h

theorem gated_single_shift {d : ℕ} (hd : 0 < d) (x T : ℕ) :
    d*(gatedColumn x T 1 d).card+(x+T)%d = T+x%d := by
  have he : gatedColumn x T 1 d = powerStrikeInterval x (x+T) d := by
    simp [gatedColumn,powerStrikeInterval]
  rw [he,powerStrikeInterval_card_eq_floor_diff (Nat.le_add_right _ _) hd]
  have h := Nat.sub_add_cancel (Nat.div_le_div_right (Nat.le_add_right x T) (c:=d))
  linarith only [Nat.mod_add_div x d,Nat.mod_add_div (x+T) d,
    congrArg (fun t => d*t) h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
