import RootBudget
import InteriorPrice
import InteriorPressure
import ExteriorFloor
import OrderedPayments
import OwnerPrice
import PriceShift
import ReversePrices
import ExteriorGrid
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def bandPrice (N B : ℕ) := ∑ p ∈ oldExterior N with p ≤ B, ownerPrice p

theorem price_extension {N B : ℕ} (hb : N ≤ B) :
    (primorialUpTo N)^20 * 2^(bandPrice N B) ≤ (primorialUpTo B)^20 := by
  let s := (oldExterior N).filter (· ≤ B)
  have h : Disjoint (derivedGeneratorFinset N) s := by
    refine disjoint_left.mpr fun p hp hs => ?_
    exact (exterior_source (mem_filter.mp hs).1).1.not_ge
      (mem_derivedGeneratorFinset_iff_prime.mp hp).1
  have ht : derivedGeneratorFinset N ∪ s ⊆ derivedGeneratorFinset B := by
    intro p hp
    apply mem_derivedGeneratorFinset_iff_prime.mpr
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hl,hp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
      exact ⟨hl.trans hb,hp⟩
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact ⟨hl,(exterior_source hp).2.2⟩
  have hf : (∏ p ∈ derivedGeneratorFinset N ∪ s, p) ≤ primorialUpTo B :=
    prod_le_prod_of_subset_of_one_le ht (fun _ hu _ =>
      (mem_derivedGeneratorFinset_iff_prime.mp hu).2.pos)
  rw [prod_union h] at hf
  refine le_trans ?_ (Nat.pow_le_pow_left hf 20)
  rw [mul_pow,bandPrice,←prod_pow_eq_pow_sum,←prod_pow s]
  exact Nat.mul_le_mul_left _ (prod_le_prod (fun p hp =>
    Nat.pow_log_le_self _ (pow_ne_zero _ (exterior_source (mem_filter.mp hp).1).2.2.ne_zero)))

theorem extended_reserve {N B C x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : chargedWidth N x y)
    (hb : N ≤ B) (hc : primorialUpTo B ≤ 2^C) :
    20*(2*(N:ℤ)+↑(3*N/20)) + bandPrice N B <
      20*(C:ℤ) + (priceTrace N y - priceTrace N x) + ↑(y-x) := by
  have hn' : 10 ≤ N := by linarith
  have he : x ≤ y := by rcases hw with h|⟨_,h⟩ <;> linarith
  have h := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (paid_partition hn hd hx hy hw) (by norm_num : 20 ≠ 0))
    (pow_pos (by norm_num : 0 < 2) (sumPrice N x))
  rw [mul_pow,mul_pow,mul_assoc (primorialUpTo N ^ 20)] at h
  have ht := h.trans_le (Nat.mul_le_mul_left _ (interior_charge hx he hy))
  rw [mul_right_comm _ ((exteriorPhase N x)^20),←mul_assoc ((primorialUpTo N)^20),
    mul_right_comm ((primorialUpTo N)^20)] at ht
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right ht)
    (pow_pos (by norm_num : 0 < 2) (bandPrice N B))
  rw [mul_right_comm ((primorialUpTo N)^20)] at hu
  have hv := hu.trans_le (Nat.mul_le_mul_right _
    ((price_extension hb).trans (Nat.pow_le_pow_left hc 20)))
  rw [←pow_mul,←pow_add,←pow_add,←pow_mul,←pow_add] at hv
  have hh := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hv
  rw [price_trace_position hn' (hx.trans he) hy,price_trace_position hn' hx (he.trans hy)]
  have pp := Int.ofNat_lt.mpr hh
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at pp
  linarith only [pp]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
