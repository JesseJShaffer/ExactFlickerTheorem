import Goldbach.Research.LegendrePowerFold.NewtonFold
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
import Topologies.Domains.NaturalNumbers

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar Topologies.Domains.NaturalNumbers
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

section
variable {N p q r x y : ℕ}

theorem quadratic_slot_unique (hx : x ∈ shellSet N) (hy : y ∈ shellSet N)
    (hq : N < p*q) (hr : N < p*r) (he : p*(q*q) = x) (hf : p*(r*r) = y) :
    x = y := by
  have ht : ∀ i j : ℕ, N < p*i → p*(i*i) ∈ shellSet N →
      p*(j*j) ∈ shellSet N → ¬i < j := by
    intro i j hi ha hc hij
    have h := Nat.mul_le_mul_left p (Nat.mul_le_mul hij hij)
    nlinarith only [h,hi,(mem_Ioc.mp ha).1,(mem_Ioc.mp hc).2,Nat.zero_le p]
  subst x y
  rw [le_antisymm (not_lt.mp (ht r q hr hy hx)) (not_lt.mp (ht q r hq hx hy))]

end

def smallRays (N : ℕ) :=
  (Icc 1 (gridRoot N)).filter fun D =>
    isqrtExec (N*N/D) < isqrtExec ((N*N+2*N)/D)

def smallKernelRows (N : ℕ) :=
  (shellSet N).filter fun x => sqFreeKernelNat x ≤ gridRoot N

def litRows (N r : ℕ) :=
  (shellSet N).filter fun x => foldPulse N r x % 2 = 1

variable {N r x : ℕ}

theorem kernel_amplitude_limit (hx : x ∈ shellSet N)
    (h : gridRoot N < sqFreeKernelNat x) : sqRootAmpNat x ≤ gridRoot N := by
  have hl : x < (gridRoot N + 1)^3 := (mem_Ioc.mp hx).2.trans_lt (icbrtNat_spec _).2
  refine le_of_not_gt fun hh => hl.not_ge ?_
  rw [pow_succ,mul_comm]
  exact (Nat.mul_le_mul h (Nat.pow_le_pow_left hh 2)).trans (shell_newton hx).2.2.1.le

/-- With the full cube rung, only a prime kernel no larger than that rung
can yield an extra lit address. The coordinate t may contain that prime. -/
theorem full_fold_exception (hx : x ∈ litRows N (gridRoot N)) (hn : ¬x.Prime) :
    (sqFreeKernelNat x).Prime ∧ sqFreeKernelNat x ≤ gridRoot N ∧
      sqFreeKernelNat x * (sqRootAmpNat x)^2 = x := by
  obtain ⟨hi,hf⟩ := mem_filter.mp hx
  refine ⟨?_,?_,(shell_newton hi).2.2.1⟩
  · by_contra h
    rw [cancelled_kernel hi h] at hf
    contradiction
  exact le_of_not_gt fun h =>
    hn (short_fold_prime hi hf ((kernel_amplitude_limit hi h).trans_lt h)
      (kernel_amplitude_limit hi h))

theorem kernel_ray_injection : (smallKernelRows N).card ≤ (smallRays N).card := by
  have hm (x : ℕ) (hx : x ∈ shellSet N) : N < sqFreeKernelNat x * sqRootAmpNat x := by
    obtain ⟨_,_,he,_⟩ := shell_newton hx
    have hu : N*N < sqFreeKernelNat x * (sqRootAmpNat x)^2 :=
      (mem_Ioc.mp hx).1.trans_eq he.symm
    refine lt_of_not_ge fun h => hu.not_ge (le_trans ?_ (Nat.mul_le_mul h h))
    rw [mul_mul_mul_comm,sq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_self _)
  apply card_le_card_of_injOn sqFreeKernelNat
  · intro x hx
    obtain ⟨hi,hc⟩ := mem_filter.mp hx
    obtain ⟨hp,_,he,_⟩ := shell_newton hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [sq] at he
    have hr := shadowBomb_clipped_root_window_card (D := sqFreeKernelNat x)
      (lo:=N*N+1) (hi:=N*N+2*N) (le_of_lt hp) (Nat.succ_pos _) (sqRootAmpNat x)
      (by rwa [he]) (by rwa [he])
    rw [Nat.add_sub_cancel] at hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.le,hc⟩,hr.1.trans hr.2⟩
  intro x hx y hy he
  have hi := (mem_filter.mp hx).1
  have hj := (mem_filter.mp hy).1
  have hr := hm y hj
  have ha := (shell_newton hi).2.2.1
  have hb := (shell_newton hj).2.2.1
  rw [sq] at ha
  rw [sq,←he] at hb
  rw [←he] at hr
  exact quadratic_slot_unique hi hj (hm x hi) hr ha hb

def midRays (N r : ℕ) :=
  (Ioc r (gridRoot N)).biUnion fun t => (shellSet N).filter (t^2 ∣ ·)

/-- Moving the cutoff down charges the intermediate square multiples only. -/
theorem fold_cover :
    litRows N r ⊆ (shellSet N).filter Nat.Prime ∪ smallKernelRows N ∪ midRays N r := by
  intro x hx
  obtain ⟨hi,hf⟩ := mem_filter.mp hx
  by_cases hh : sqFreeKernelNat x ≤ gridRoot N
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hh⟩))
  have ht := kernel_amplitude_limit hi (lt_of_not_ge hh)
  rcases le_or_gt (sqRootAmpNat x) r with h|h
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hi,short_fold_prime hi hf (lt_of_le_of_lt ht (lt_of_not_ge hh)) h⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_Ioc.mpr ⟨h,ht⟩,
    mem_filter.mpr ⟨hi,(dvd_mul_left _ _).trans (dvd_of_eq (shell_newton hi).2.2.1)⟩⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
