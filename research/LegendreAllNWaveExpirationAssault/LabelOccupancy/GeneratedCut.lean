import UnitDensityPacking
import UnitColumnPacking
import Mathlib.NumberTheory.Primorial
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion
variable {n D k : ℕ}

theorem prefix_divides_mark (h : genPrimeAt n ≤ D) : genPrimorial n ∣ primorial D := by
  induction n with
  | zero => exact Nat.prime_two.dvd_primorial_iff.mpr h
  | succ n ih =>
    rw [genPrimorial_succ]
    have hp := genPrimeAt_prime (n+1)
    have ht := genPrimeAt_step_lt n
    have hc := hp.coprime_iff_not_dvd.mpr
      (mt ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp ht.not_ge)
    exact hc.mul_dvd_of_dvd_of_dvd (hp.dvd_primorial_iff.mpr h) (ih (ht.le.trans h))

theorem last_generated_prefix (hd : 2 ≤ D) :
    ∃ n, genPrimorial n ≤ 4^D ∧ ∀ p : ℕ, p.Prime → p ≤ D → p ∣ genPrimorial n := by
  let T := (range (D+1)).filter (fun m => genPrimeAt m ≤ D)
  have hT : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),hd⟩⟩
  let n := T.max' hT
  have hm : genPrimeAt n ≤ D := (mem_filter.mp (T.max'_mem hT)).2
  have h := Nat.le_of_dvd (primorial_pos D) (prefix_divides_mark hm)
  refine ⟨n,h.trans (primorial_le_four_pow _),?_⟩
  intro p hp hl
  apply ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mpr
  by_contra! ht
  have hx : genPrimeAt (n+1) ≤ p := le_of_not_gt fun h =>
    (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 p ht h hp
  have hn := hx.trans hl
  have hn' := (genPrimeAt_strictMono.le_apply (x:=n+1)).trans hn
  have he : n+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn'),hn⟩
  exact (Nat.lt_succ_self n).not_ge (T.le_max' _ he)

/-- No gap estimate for the next generated prime is needed. -/
theorem generated_density (hk : 1 ≤ k) :
    ∃ n, genPrimorial n ≤ 4^(2^k) ∧
      (k+2)*(genPrimorial n).totient ≤ 2*genPrimorial n := by
  obtain ⟨n,hn,hp⟩ := last_generated_prefix
    (show 2 ≤ 2^k from (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by norm_num) hk))
  refine ⟨n,hn,?_⟩
  have hw := (show 1 ≤ 2 by norm_num).trans (genPrimorial_two_le n)
  have he := multipleSlots_density hw hp
  have hc := Nat.mul_le_mul_right (genPrimorial n).totient (early_lower k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  linarith only [he,hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
