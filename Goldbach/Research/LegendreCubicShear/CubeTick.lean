import Goldbach.Research.LegendreCubicShear.CrossingBalance
import Goldbach.Research.LegendreCubicShear.MovingDigitRead
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x a b d p : ℕ}

/-- Two distinct short divisors require at least the product m²(m+1), where m is the owner. -/
theorem extra_digit_floor (hx : x ∈ headRows N N.sqrt)
    (hd : d ∈ (placedDigits N x N.sqrt N).erase x.minFac) :
    x.minFac*x.minFac*(x.minFac+1) ≤ x := by
  have hs := (mem_filter.mp hx).1
  obtain ⟨hne,hh⟩ := mem_erase.mp hd
  obtain ⟨ha,hb,hc⟩ := (placed_digit_iff hs).mp hh
  have h1 : 1 ≤ N.sqrt := Nat.le_sqrt.mpr
    (by simpa only [one_mul] using (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt ha)).trans hb)
  have dp := cleared_digit_prime hx hc (h1.trans_lt ha) hb
  have mp := Nat.minFac_prime (show 1 < x from (shell_bounds hs).1).ne'
  have hl := (Nat.minFac_le_of_dvd dp.two_le hc).lt_of_ne hne.symm
  obtain ⟨u,hu⟩ := ((Nat.coprime_primes mp dp).mpr hne.symm).mul_dvd_of_dvd_of_dvd
    (Nat.minFac_dvd x) hc
  have hgt : 1 < u := by
    by_contra! he
    apply (mem_Ioc.mp hs).1.not_ge
    rw [hu]
    exact (Nat.mul_le_mul_left _ he).trans (by rw [mul_one]; exact Nat.mul_le_mul (hl.le.trans hb) hb)
  have hmu : x.minFac ≤ u := Nat.minFac_le_of_dvd hgt ⟨_,hu.trans (mul_comm ..)⟩
  calc
    _ ≤ x.minFac*u*d := Nat.mul_le_mul (Nat.mul_le_mul_left _ hmu) hl
    _ = x := by rw [mul_right_comm, ← hu]

theorem no_extra_on_exit (ha : N.sqrt ≤ a) (hw : N*N+2*N < (a+1)*(a+1)*(a+2))
    (he : x ∈ headRows N a \ headRows N b) :
    (placedDigits N x a N).erase x.minFac = ∅ := by
  obtain ⟨hs,hm,_⟩ := row_exit_iff.mp he
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hne,h⟩ := mem_erase.mp hd
  obtain ⟨hd1,hd2⟩ := (placed_digit_iff hs).mp h
  have hf := extra_digit_floor (row_subset ha (mem_sdiff.mp he).1)
    (mem_erase.mpr ⟨hne,(placed_digit_iff hs).mpr ⟨ha.trans_lt hd1,hd2⟩⟩)
  exact hw.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul hm hm)
    (Nat.succ_le_succ hm)).trans (hf.trans (mem_Ioc.mp hs).2))

theorem moving_read_plateau (h1 : 1 ≤ a) (ha : N.sqrt ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hw : N*N+2*N < (a+1)*(a+1)*(a+2)) :
    movingRead N b = movingRead N a := by
  rw [moving_read_gain h1 hab hb]
  exact add_eq_left.mpr (sum_eq_zero fun _ hx => by simp [no_extra_on_exit ha hw hx])

theorem cube_tick_bounds (hp : 5 ≤ p) (hx : p^3 ∈ shellSet N) :
    2*N < p*p ∧ N.sqrt < p ∧ gridRoot N = p ∧ p ≤ N := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hw : 2*N < p*p := by
    by_contra! hh
    nlinarith only [hl,Nat.mul_le_mul hh hh,Nat.mul_le_mul_right (p^3) hp]
  have hs : N.sqrt < p := lt_of_not_ge fun h =>
    (show N < p*p by linarith).not_ge (Nat.le_sqrt.mp h)
  have he : gridRoot N = p := by
    apply Nat.le_antisymm _ (le_icbrtNat_of_cube_le hu)
    by_contra! ht
    have hl' := (Nat.pow_le_pow_left (show p+1 ≤ gridRoot N from ht) 3).trans
      (icbrtNat_spec (N*N+2*N)).1
    nlinarith only [hl,hw,hl',hp,sq_nonneg p]
  exact ⟨hw,hs,he,he ▸ grid_root_le N⟩

theorem cube_tick_unchanged (hp : 5 ≤ a+1) (hx : (a+1)^3 ∈ shellSet N) :
    movingRead N (a+1) = movingRead N a := by
  obtain ⟨hw,hs,_,hn⟩ := cube_tick_bounds hp hx
  apply moving_read_plateau (by linarith) (Nat.le_of_lt_succ hs) a.le_succ hn
  nlinarith only [hw,(mem_Ioc.mp hx).1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
