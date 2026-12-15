import GatedColumn
import LayeredBank
import AnalyticLayerDensity
import AnalyticLayerStart
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


noncomputable def columnRead (x T : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ((∑ a ∈ Ioc x (x+T), f a:ℤ):ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

theorem column_dominates (x T : ℕ) (f g : ℕ → ℤ)
    (h : ∀ j, 1 ≤ j → |f j| ≤ g j) :
    |columnRead x T f| ≤ columnRead x T g := by
  simp only [columnRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  exact_mod_cast (abs_sum_le_sum_abs f (Ioc x (x+T))).trans
    (sum_le_sum fun j hj => h j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1))

theorem column_read_eq (x T y : ℕ) {d : ℕ} (hd : 0 < d) :
    columnRead x T (waveGate y d) = ((gatedColumn x T (primorialUpTo y) d).card:ℝ) := by
  simp only [columnRead,waveGate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    gated_column_pulse hd,Int.cast_natCast]

theorem column_seed (x T d : ℕ) (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo 2)) :
    |d*columnRead x T (waveGate 2 d)-unitShare 2*T| ≤ 3*d := by
  have he : unitShare 2 = 1/2 := by
    have h := unit_share_eq 2
    rw [double_ruler,Nat.totient_prime Nat.prime_two] at h
    norm_num at h
    linarith
  rw [column_read_eq x T 2 hd,double_ruler,he,abs_le]
  rw [double_ruler] at hc
  have hp : 0 < 2*d := Nat.mul_pos (by norm_num) hd
  have hh : |2*(d:ℤ)*(gatedColumn x T 2 d).card-T| ≤ 6*d := by
    have ha := gated_double_debit hd hc x T
    have hb := gated_single_shift hd x T
    have hc' := gated_single_shift hp x T
    have hh := congrArg (fun t => d*t) ha
    have hw := Nat.mod_lt x hd
    have hw' := Nat.mod_lt x hp
    have hm := Nat.mod_lt (x+T) hd
    have hm' := Nat.mod_lt (x+T) hp
    rw [abs_le]
    have hm1 := Nat.zero_le (x%d)
    have hm2 := Nat.zero_le (x%(2*d))
    have hm3 := Nat.zero_le ((x+T)%d)
    have hm4 := Nat.zero_le ((x+T)%(2*d))
    zify at hh hb hc' hw hw' hm hm' hm1 hm2 hm3 hm4
    constructor <;> linarith only [hh,hb,hc',hw,hw',hm,hm',hm1,hm2,hm3,hm4]
  have hreal : |2*(d:ℝ)*(gatedColumn x T 2 d).card-T| ≤ 6*d := by exact_mod_cast hh
  constructor <;> linarith only [abs_le.mp hreal]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
