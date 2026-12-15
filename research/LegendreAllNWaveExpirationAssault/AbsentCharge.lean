import MissingSourceBank
import PriceShift
import OwnerPrice
import SignedCrest
import OrderedPayments
import ExteriorGrid
import PowerChange
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem price_bit_lower {p : ℕ} (hp : 2^10 ≤ p) :
    p^199 ≤ 2^(10*ownerPrice p) := by
  have h := Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p^20)).le 10
  rw [← pow_mul,← pow_mul,show (20:ℕ)*10=199+1 by norm_num,
    show (Nat.log 2 (p^20)+1)*10 = 10*ownerPrice p + 10 by unfold ownerPrice; ring,
    pow_add,pow_add,pow_one] at h
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hp).trans h) (by norm_num)

theorem absent_bits {N x : ℕ} (hn : 2^25 ≤ N) :
    (∏ p ∈ absentSources N x, p)^199 ≤ 2^(10 * ∑ p ∈ absentSources N x, ownerPrice p) := by
  rw [← prod_pow,mul_sum,← prod_pow_eq_pow_sum]
  refine prod_le_prod fun p hp => price_bit_lower ?_
  have h := (mem_filter.mp hp).2.1
  linarith

theorem absent_trace {N x : ℕ} (hn : 10 ≤ N) (hl : N*N ≤ x) (hu : x ≤ shellTop N) :
    priceTrace N x + (↑(∑ p ∈ absentSources N x, ownerPrice p) : ℤ) ≤ 0 := by
  let f := fun p => (ownerPrice p : ℤ) * (crest30 (max 5 (min N (x/p))) - 1)
  have h : priceTrace N x ≤ ∑ p ∈ absentSources N x, f p := by
    apply sum_le_sum_of_subset_of_nonpos (absent_subset hu)
    intro p _ _
    apply mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (ownerPrice p))
    rcases crest_values (max 5 (min N (x/p))) with h|h <;> linarith
  apply (add_le_add_left h _).trans
  rw [Nat.cast_sum,← sum_add_distrib]
  apply sum_nonpos
  intro p hp
  have ha := absent_subset hu hp
  obtain ⟨_,hy,hp'⟩ := exterior_source ha
  have ht := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hy
  rw [shell_top_eval] at ht
  have h1 : 5 ≤ x/p := (Nat.le_div_iff_mul_le hp'.pos).mpr
    (by nlinarith only [hl,ht,Nat.mul_le_mul_right N hn])
  have h2 := (Nat.div_le_div_right hu).trans (exterior_ceiling ha).2
  unfold f
  rw [min_eq_right h2,max_eq_right h1,← first_cast,(mem_filter.mp hp).2.2]
  simp

theorem charge_deficit {N x : ℕ} (hn : 2^25 ≤ N)
    (hp : 2^(36*x/25) ≤ primorialUpTo x)
    (hc : crestValue x ≤ 2^(4*x/3+N)) :
    199*(36*x/25) ≤ 199*(4*x/3+3*N) + 10 * ∑ p ∈ absentSources N x, ownerPrice p := by
  have hs : primorialUpTo x ≤ 2^(4*x/3+3*N) * ∏ p ∈ absentSources N x, p := by
    refine (absent_product N x).trans (Nat.mul_le_mul_right _ ?_)
    refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
    rw [show (4:ℕ) = 2^2 by norm_num,← pow_mul,← pow_add]
    congr 1; ring
  have he := Nat.pow_le_pow_left (hp.trans hs) 199
  rw [mul_pow,← pow_mul,← pow_mul] at he
  have hh := he.trans (Nat.mul_le_mul_left _ (absent_bits (x := x) hn))
  rw [← pow_add,mul_comm _ 199,mul_comm _ 199] at hh
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1<2)).mp hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
