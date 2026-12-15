import OrderedPayments
import PowerChange
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import LimitsAndBounds.GPFownershipRules
import Operations.OMC.QuotientWaveShearCRT
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

open LimitsAndBounds.GPFownershipRules Operations.OMC.QuotientWaveShearCRT
open Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)

/-- The upper corner need not itself be a hit. A strict rise in both
coordinates already crosses the next square. -/
theorem shell_product_order {N p q j k : ℕ} (ha : N*N < q*k) (hb : p*j ≤ shellTop N)
    (hq : q < p) : j ≤ k := by
  by_contra! hk
  have he : 2*N < q+k := by
    by_contra! h
    nlinarith only [ha,Nat.pow_le_pow_left h 2,sq_nonneg ((q:ℤ)-k)]
  have hi := Nat.mul_le_mul (Nat.succ_le_of_lt hq) (Nat.succ_le_of_lt hk)
  rw [shell_top_eval] at hb
  nlinarith only [ha,hb,he,hi]

theorem exterior_source {N p : ℕ} (h : p ∈ oldExterior N) :
    N < p ∧ p ≤ shellTop N/6 ∧ p.Prime :=
  ⟨(mem_filter.mp h).2,mem_derivedGeneratorFinset_iff_prime.mp (mem_filter.mp h).1⟩

theorem exterior_ceiling {N p : ℕ} (h : p ∈ oldExterior N) :
    6 ≤ shellTop N / p ∧ shellTop N / p ≤ N := by
  obtain ⟨ha,hb,hp⟩ := exterior_source h
  have hl := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hb
  refine ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by linarith),
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_)⟩
  rw [shell_top_eval]
  nlinarith only [Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt ha)]

/-- Index i represents the true cofactor i+1. -/
def cofactorCells (N p : ℕ) := Ico (N*N / p) (shellTop N / p)

theorem grid_cell_iff {N p i : ℕ} (hp : 0 < p) :
    i ∈ cofactorCells N p ↔ p*(i+1) ∈ shellIoc N := by
  rw [cofactorCells,mem_Ico,shellIoc,mem_Ioc,← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hp,show i < shellTop N/p ↔ i+1 ≤ shellTop N/p from Iff.rfl,
    Nat.le_div_iff_mul_le hp, mul_comm p (i+1)]
  rfl

theorem exterior_GPF {N p j : ℕ} (hs : p ∈ oldExterior N) (hx : p*j ∈ shellIoc N) :
    gpfMaxSupport (p*j) = p ∧ quotientShearCofactor (p*j) = j := by
  obtain ⟨hn,_,hp⟩ := exterior_source hs
  have h := mem_Ioc.mp hx
  have hj : 0 < j := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at h; exact h.1.not_ge (Nat.zero_le _)
  have ht : 2 ≤ p*j := hp.two_le.trans (Nat.le_mul_of_pos_right _ hj)
  have hu : j < p := by
    have htop : p*j ≤ shellTop N := h.2
    have hh := Nat.sqrt_lt.mp (show (shellTop N).sqrt < p by rwa [shell_top_root])
    exact Nat.lt_of_mul_lt_mul_left (htop.trans_lt hh)
  have hg := gpfOf_prime_and_dvd ht
  have hi : p ≤ gpfOf (p*j) := mem_primeSupport_le_gpfOf
    ((mem_primeSupportFinset_iff (by linarith : 1 ≤ p*j)).mpr ⟨hp,dvd_mul_right _ _⟩)
  have he : gpfOf (p*j) = p := by
    rcases hg.1.dvd_mul.mp hg.2.1 with hd|hd
    · exact le_antisymm (Nat.le_of_dvd hp.pos hd) hi
    · exact False.elim ((hu.trans_le hi).not_ge (Nat.le_of_dvd hj hd))
  rw [quotientShearCofactor,gpfMaxSupport_eq_gpfOf,he,Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨rfl,rfl⟩

theorem exterior_unique_address {N p q i j : ℕ}
    (hp : p ∈ oldExterior N) (hq : q ∈ oldExterior N)
    (hi : i ∈ cofactorCells N p) (hj : j ∈ cofactorCells N q)
    (he : p*(i+1) = q*(j+1)) : p = q ∧ i = j := by
  have a := exterior_GPF hp ((grid_cell_iff (exterior_source hp).2.2.pos).mp hi)
  have b := exterior_GPF hq ((grid_cell_iff (exterior_source hq).2.2.pos).mp hj)
  rw [he] at a
  exact ⟨a.1.symm.trans b.1,Nat.succ.inj (a.2.symm.trans b.2)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
