import SquareRebase
import PowerHalf
import PowerGuard
import TrimAddresses
import NewtonFold
import FoldRays
import SquareBitmapCost
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
variable {N r x y : ℕ}

theorem amplitude_rank_iff (hx : x ∈ shellSet N) (ht : sqRootAmpNat x ≤ r) :
    foldPulse N r x % 2 = 1 ↔ smallOmega x = 1 := by
  rw [amplitude_rebase hx ht]
  have hw := unitary_grid_count hx
  constructor
  · intro hl
    by_contra h
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ smallOmega x from
      lt_of_le_of_ne (clock_nonunit (shell_bounds hx).1) (Ne.symm h))
    rw [hj,pow_add] at hw
    have hd : 2 ∣ (unitaryDigits N x).card := ⟨2^j,by linarith only [hw]⟩
    rw [Nat.mod_eq_zero_of_dvd hd] at hl
    contradiction
  intro h
  rw [h,pow_one] at hw
  rw [show (unitaryDigits N x).card = 1 by linarith]

theorem shell_amplitude_le (hx : x ∈ shellSet N) : sqRootAmpNat x ≤ N := by
  obtain ⟨hd,_,he,_⟩ := shell_newton hx
  apply le_of_not_gt
  intro ht
  have hg := Nat.mul_le_mul hd.le (Nat.pow_le_pow_left ht 2)
  nlinarith only [hg,he,(mem_Ioc.mp hx).2]

def tipSlots (N : ℕ) := (Ioc 0 (powerRungs N 1)).image (tipAddress N)

theorem amplitude_tip (hx : x ∈ litRows N r) (hn : ¬ x.Prime)
    (ht : sqRootAmpNat x ≤ r) : x ∈ tipSlots N := by
  obtain ⟨hi,hf⟩ := mem_filter.mp hx
  have hw := (amplitude_rank_iff hi ht).mp hf
  have hm : x ∈ isolatedPowers N 1 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨hi,above_bank_iff.mpr fun _ hp _ => hp.one_lt⟩,hw,hn⟩
  exact mem_image.mpr (isolated_power_tip le_rfl hm)

/-- The one-address rule applies to every Newton kernel, regardless of rank. -/
theorem same_kernel_address (hx : x ∈ shellSet N) (hy : y ∈ shellSet N)
    (he : sqFreeKernelNat x = sqFreeKernelNat y) : x = y := by
  have hm (t : ℕ) (ht : t ∈ shellSet N) : N < sqFreeKernelNat t * sqRootAmpNat t := by
    have hu := (mem_Ioc.mp ht).1.trans_eq (shell_newton ht).2.2.1.symm
    refine lt_of_not_ge fun h => hu.not_ge (le_trans ?_ (Nat.mul_le_mul h h))
    rw [mul_mul_mul_comm,sq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_self _)
  have ha := (shell_newton hx).2.2.1
  have hb := (shell_newton hy).2.2.1
  have hr := hm y hy
  rw [sq] at ha
  rw [sq,←he] at hb
  rw [←he] at hr
  exact quadratic_slot_unique hx hy (hm x hx) hr ha hb

def excessRows (N r : ℕ) := (litRows N r).filter fun x => ¬ x.Prime

theorem excess_kernel (hx : x ∈ excessRows N r) : (sqFreeKernelNat x).Prime := by
  obtain ⟨hi,hf⟩ := mem_filter.mp (mem_filter.mp hx).1
  by_contra h
  rw [cancelled_kernel hi h] at hf
  contradiction

theorem excess_injection {A : Finset ℕ} {v : ℕ} (h : A ⊆ excessRows N r)
    (hv : ∀ x ∈ A, sqFreeKernelNat x ≤ v) : A.card ≤ (gapPrimes 0 v).card := by
  have hi := fun x hx => (mem_filter.mp (mem_filter.mp (h (x:=x) hx)).1).1
  exact card_le_card_of_injOn sqFreeKernelNat
    (fun x hx => mem_filter.mpr ⟨mem_Ioc.mpr ⟨(excess_kernel (h hx)).pos,hv x hx⟩,
      excess_kernel (h hx)⟩)
    (fun _ hx _ hy he => same_kernel_address (hi _ hx) (hi _ hy) he)

/-- At an arbitrary cutoff only odd power tips escape the improved prime price. -/
theorem excess_after_tips (N r : ℕ) :
    (excessRows N r \ tipSlots N).card ≤ (gapPrimes 0 ((N*N+2*N)/(r+1)^2)).card := by
  refine excess_injection sdiff_subset fun x hx => ?_
  obtain ⟨hy,ht⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hn⟩ := mem_filter.mp hy
  have hi := (mem_filter.mp hl).1
  have hu : r < sqRootAmpNat x := lt_of_not_ge (fun h => ht (amplitude_tip hl hn h))
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans
    ((shell_newton hi).2.2.1.le.trans (mem_Ioc.mp hi).2)

/-- Before the cube frontier, the user's prime price covers even the pure powers. -/
theorem excess_below_cube (hr : r^3 ≤ N*N+2*N) :
    (excessRows N r).card ≤ (gapPrimes 0 ((N*N+2*N)/r^2)).card := by
  refine excess_injection (N:=N) (r:=r) (Subset.refl _) fun x hx => ?_
  obtain ⟨hl,hn⟩ := mem_filter.mp hx
  obtain ⟨hi,hf⟩ := mem_filter.mp hl
  have ht : r ≤ sqRootAmpNat x ∨ sqFreeKernelNat x ≤ r := by
    by_cases h : r ≤ sqRootAmpNat x
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun hd => hn (short_fold_prime hi hf
      ((lt_of_not_ge h).trans hd) (lt_of_not_ge h).le))
  by_cases h0 : r = 0
  · subst r
    have hem : foldScales 0 = ∅ := by simp [foldScales]
    simp [foldPulse,hem] at hf
  apply (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero h0) _)).mpr
  rcases ht with h|h
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans
      ((shell_newton hi).2.2.1.le.trans (mem_Ioc.mp hi).2)
  exact (Nat.mul_le_mul_right _ h).trans (by rwa [←pow_succ'])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
