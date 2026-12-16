import Goldbach.Research.LegendreGammaCrossing.NormScale
import Goldbach.Research.LegendreGammaCrossing.InertMarks
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import Goldbach.Research.FLogCurves.ReciprocalRungs
import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open FLogPLogGLogCurves CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem norm_slot_scales {s N x : ℕ} (hs : 1 ≤ s) (hx : x ∈ normSlots N s) :
    flog s.factorial = s ∧ plog (primorialUpTo s) = (pulseBank s).card ∧
    (gammaScale s x).num = (x:ℤ) ∧ (gammaScale s x).den = s.factorial :=
  ⟨first_owner_flog hs,first_owner_plog s,
    (gamma_scale_unit s x).mpr ((first_owner_clear s x).mpr (norm_slot_head hx))⟩

/-- One factorial step records the off-diagonal over the physical address.
A simultaneous coordinate dilation leaves the rational value unchanged. -/
def gammaEntry (x a b : ℕ) := gammaScale x (2*a*b) / (1+gLogQ (x-1))

theorem gamma_entry_read {x : ℕ} (hx : 0 < x) (a b : ℕ) :
    gammaEntry x a b = ((2*a*b:ℕ):ℚ)/x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have hn : (n.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  rw [gammaEntry,gammaScale,Nat.succ_sub_one,reciprocal_mark,reciprocal_mark,
    flexp_eq_factorial,flexp_eq_factorial,Nat.factorial_succ]
  rw [Nat.cast_mul (n+1) n.factorial]
  have ht : (↑(n+1:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem gamma_entry_scale {x t : ℕ} (hx : 0 < x) (ht : 0 < t) (a b : ℕ) :
    gammaEntry (t^2*x) (t*a) (t*b) = gammaEntry x a b := by
  rw [gamma_entry_read (by positivity),gamma_entry_read hx]
  push_cast
  field_simp

theorem gamma_entry_full {x a b : ℕ} (hx : 0 < x) :
    ((gammaEntry x a b).num = ((2*a*b:ℕ):ℤ) ∧ (gammaEntry x a b).den = x) ↔
    x.Coprime (2*a*b) := by
  constructor
  · rintro ⟨hn,hd⟩
    simpa only [hn,hd,Int.natAbs_natCast] using (gammaEntry x a b).reduced.symm
  intro h
  have hi : (0:ℤ) < x := by exact_mod_cast hx
  have hc : ((2*a*b:ℕ):ℤ).natAbs.Coprime (x:ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using h.symm
  rw [gamma_entry_read hx]
  constructor
  · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hi hc
  · apply Int.ofNat_inj.mp
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hi hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
