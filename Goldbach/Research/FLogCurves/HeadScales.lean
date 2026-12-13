module

public import Goldbach.Research.FLogCurves.StageRulers
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Exact scale test. Equality at the cube belongs to the new head. -/
theorem cube_head_iff (y U : ℕ) : y ≤ icbrtNat U ↔ y^3 ≤ U :=
  ⟨fun h => (Nat.pow_le_pow_left h 3).trans (icbrtNat_spec U).1, le_icbrtNat_of_cube_le⟩

theorem strict_cube_head_iff (y U : ℕ) : y < icbrtNat U ↔ (y+1)^3 ≤ U :=
  cube_head_iff (y+1) U

/-- Both arithmetic hypotheses of JhHeadTurnover.cofactor_head_balance. -/
theorem block_head_inputs (W t h y : ℕ) (hy : y^3 ≤ (t+h)*W - 1) :
    let U := (t+h)*W - 1
    let z := icbrtNat U
    U < (z+1)*(z+1)*(z+1) ∧ y ≤ z := by
  dsimp only
  exact ⟨by simpa only [pow_succ, pow_zero, one_mul] using (icbrtNat_spec ((t+h)*W-1)).2,
    (cube_head_iff _ _).mpr hy⟩

/-- Quantified headroom. For any prescribed ratio R, an eligible head
    below the square-root cut fits R times once the ruler passes R⁶. -/
theorem square_head_separation {R W y U : ℕ} (hr : R^6 ≤ W)
    (hy : y ≤ W.sqrt) (hu : W^2 ≤ U) : R*y ≤ icbrtNat U := by
  apply (cube_head_iff _ _).mpr
  have hs := Nat.le_sqrt'.mp hy
  have hsq : ((R*y)^3)^2 ≤ (W^2)^2 := by
    calc
      ((R*y)^3)^2 = R^6 * (y^2)^3 := by ring
      _ ≤ W * W^3 := Nat.mul_le_mul hr (Nat.pow_le_pow_left hs 3)
      _ = (W^2)^2 := by ring
  exact ((Nat.pow_le_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp hsq).trans hu

/-- A sufficient stage for every subsequent Jh block with t ≥ W and h ≥ 1.
    This compares head sizes. The local prime margin is a separate test. -/
theorem stage_head_separation {R n t h y : ℕ} (hr : 0 < R)
    (hn : plog (R^6) ≤ n) (ht : genPrimorial n ≤ t) (hh : 1 ≤ h)
    (hy : y ≤ (genPrimorial n).sqrt) :
    R*y ≤ icbrtNat ((t+h)*genPrimorial n-1) := by
  have hW : R^6 ≤ genPrimorial n := by
    rw [generated_mark]
    exact le_of_lt (lt_of_not_ge fun he =>
      Nat.not_succ_le_self n (((plog_galois (pow_pos hr _) _).mp he).trans hn))
  apply square_head_separation hW hy
  have hw := (genPrimeAt_and_genPrimorial_spec n).1
  have ha := Nat.mul_le_mul_right (genPrimorial n) (Nat.add_le_add ht hh)
  rw [Nat.add_mul, one_mul] at ha
  rw [pow_two]
  exact Nat.le_sub_one_of_lt (by linarith)

/-- Every active relay with d ≥ 2 begins past the t ≥ W cutoff. -/
theorem relay_head_separation {d R n N h y : ℕ} (hd : 2 ≤ d)
    (ha : plog (2*N/d) = n+1) (hr : 0 < R) (hn : plog (R^6) ≤ n)
    (hh : 1 ≤ h) (hy : y ≤ (genPrimorial n).sqrt) :
    R*y ≤ icbrtNat ((N^2 / genPrimorial n + 1 + h) * genPrimorial n - 1) := by
  have hl := ((relay_stage_iff (by linarith : 0 < d) n N).mp ha).1
  have hw : genPrimorial n ≤ N :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hd).trans hl) (by norm_num)
  have hw0 : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num : 0 < 2)
    (genPrimeAt_and_genPrimorial_spec n).1
  apply stage_head_separation hr hn _ hh hy
  refine Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hw0).mpr ?_)
  rw [pow_two]
  exact Nat.mul_le_mul hw hw

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
