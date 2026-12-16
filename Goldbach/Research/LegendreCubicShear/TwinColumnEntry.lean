import Goldbach.Research.LegendreCubicShear.FixedColumnCompensation
import Goldbach.Research.LegendreCubicShear.CrossingBalance
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import TwinPrimes.TwinWaveFunctions

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock TwinPrimes.TwinWaveFunctions
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b : ℕ}

theorem entry_address (hn : 4 ≤ N) (hb : N.sqrt ≤ b) :
    x ∈ (headRows N b).filter (N ∣ ·) ↔ x = N*(N+2) ∧ isZRough b (N*(N+2)) := by
  rw [mem_filter,headRows,mem_filter]
  constructor
  · rintro ⟨⟨hs,hr⟩,⟨u,rfl⟩⟩
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hs
    have h1 := Nat.lt_of_mul_lt_mul_left hl
    have h2 : u ≤ N+2 := Nat.le_of_mul_le_mul_left (by nlinarith) (by linarith)
    have hne : u ≠ N+1 := by
      intro h
      subst u
      apply (above_bank_iff.mp hr 2 Nat.prime_two
        (even_iff_two_dvd.mp (Nat.even_mul_succ_self N))).not_ge
      exact (Nat.le_sqrt.mpr hn).trans hb
    have he : u = N+2 := le_antisymm h2 (Nat.succ_le_of_lt (lt_of_le_of_ne h1 hne.symm))
    subst u
    exact ⟨rfl,hr⟩
  · rintro ⟨rfl,hr⟩
    exact ⟨⟨mem_Ioc.mpr ⟨by nlinarith,by nlinarith⟩,hr⟩,Nat.dvd_mul_right ..⟩

theorem entry_prime_clear (hp : x.Prime) (h : b < x) : isZRough b x :=
  above_bank_iff.mpr fun _ hq hd => ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm ▸ h

theorem entry_cofactor_square (hn : 4 ≤ N) (hr : isZRough N.sqrt (N+2))
    (hc : ¬ (N+2).Prime) :
    (N.sqrt+1).Prime ∧ N+2 = (N.sqrt+1)*(N.sqrt+1) := by
  let p := (N+2).minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  have hs : N.sqrt+1 ≤ p := above_head (by linarith) hr
  have he : p*((N+2)/p) = N+2 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hc' : p ≤ (N+2)/p := Nat.minFac_le_div (by linarith) hc
  have hN : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
  have hu : (N+2)/p ≤ N.sqrt+1 := by
    by_contra! h
    have h' := Nat.mul_le_mul hs (show N.sqrt+1+1 ≤ (N+2)/p from h)
    nlinarith only [h',he,hN,(show 2 ≤ N.sqrt from Nat.le_sqrt.mpr hn)]
  have hr' := le_antisymm (hc'.trans hu) hs
  rw [le_antisymm hu (hs.trans hc'),hr'] at he
  exact ⟨hr' ▸ hp,he.symm⟩

theorem entry_at_short_head (hn : 4 ≤ N) :
    x ∈ screenedColumn N N ↔ x = N*(N+2) ∧ N.Prime ∧
      ((N+2).Prime ∨ ((N.sqrt+1).Prime ∧ N+2 = (N.sqrt+1)*(N.sqrt+1))) := by
  have hl : N.sqrt < N := Nat.sqrt_lt.mpr (by nlinarith)
  refine ⟨fun hx => ?_,?_⟩
  · obtain ⟨he,hr⟩ := (entry_address hn le_rfl).mp hx
    have h := (bilateral_read.mp hr).2
    refine ⟨he,cleared_digit_prime (mem_filter.mp hx).1 (mem_filter.mp hx).2
      (by linarith) le_rfl, or_iff_not_imp_left.mpr (entry_cofactor_square hn h)⟩
  · rintro ⟨he,hp,h⟩
    refine (entry_address hn le_rfl).mpr ⟨he,bilateral_read.mpr ⟨entry_prime_clear hp hl,?_⟩⟩
    rcases h with h|⟨hq,heq⟩
    · exact entry_prime_clear h (by linarith)
    rw [heq,bilateral_read]
    exact ⟨entry_prime_clear hq (Nat.lt_succ_self _),entry_prime_clear hq (Nat.lt_succ_self _)⟩

theorem grid_entry_lt (hn : 4 ≤ N) : gridRoot N < N := by
  by_contra! hh
  have hu := (Nat.pow_le_pow_left hh 3).trans (icbrtNat_spec _).1
  nlinarith only [hu,Nat.mul_le_mul_right (N*N) hn,hn]

/-- The entry is one physical address witnessing exactly the native twin predicate. -/
theorem entry_at_cube_head (hn : 4 ≤ N) :
    x ∈ (headRows N (gridRoot N)).filter (N ∣ ·) ↔ x = N*(N+2) ∧ TwinAt N := by
  rw [entry_address hn (show N.sqrt ≤ gridRoot N from outer_cut_ge N)]
  apply and_congr_right
  intro _
  have h := grid_entry_lt hn
  exact ⟨factor_forced (by linarith) (by linarith)
    (show N*(N+2) < (gridRoot N+1)^3 from
      (show N*(N+2) ≤ N*N+2*N by nlinarith).trans_lt (icbrtNat_spec _).2),
    fun he => bilateral_read.mpr ⟨entry_prime_clear he.1 h,
      entry_prime_clear he.2 (by linarith)⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
