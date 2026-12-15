import SmallMarkBudget
import InteriorPrice
import InteriorPressure
import ReversePrices
import ExteriorFloor
import OwnerPrice
import SignedCrest
import PowerChange
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

theorem interior_partition (N x : ℕ) :
    exteriorPhase N x ≤ depthProduct (shellTop N/6) (firstMark x) ∧
    depthProduct (shellTop N/6) (firstMark x) ≤ primorialUpTo N * exteriorPhase N x := by
  let V := shellTop N/6
  have hv : ∀ p ∈ derivedGeneratorFinset V, Nat.Prime p :=
    fun _ h => (mem_derivedGeneratorFinset_iff_prime.mp h).2
  constructor
  · refine prod_le_prod fun p hp => Nat.pow_le_pow_right (hv p hp).pos ?_
    split <;> simp
  let low := (derivedGeneratorFinset V).filter (fun p => ¬ N < p)
  have hh : low ⊆ derivedGeneratorFinset N := by
    intro p h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨le_of_not_gt he,hv _ hs⟩
  have hl : (∏ p ∈ low, p) ≤ primorialUpTo N :=
    prod_le_prod_of_subset_of_one_le hh (fun _ hp _ =>
      (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos)
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  unfold low
  rw [prod_filter,exteriorPhase,depthProduct,depthProduct,← prod_mul_distrib]
  refine prod_le_prod fun p hp => ?_
  by_cases h : N < p
  · simp [h]
  · have ha : firstMark x p ≤ 1 := by
      rcases crest_values (x/p) with e|e <;> simp [firstMark,e]
    simpa [h] using Nat.pow_le_pow_right (hv _ hp).pos ha


theorem paid_partition {N x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : chargedWidth N x y) :
    2^(2*N+3*N/20) * exteriorPhase N x < primorialUpTo N * exteriorPhase N y := by
  obtain ⟨hb,hu⟩ := icbrtNat_spec (shellTop N)
  have hf := charged_price hn hb hx hy hw
  have hg := subinterval_pressure (show 10 ≤ N by linarith) hd hu hx hy (by rcases hw with h|⟨_,h⟩ <;> linarith)
  have ha := (Nat.mul_lt_mul_of_pos_right hf
    (depth_pos (shellTop N/6) (firstMark x))).trans_le hg
  rw [mul_right_comm (crestValue x) _ ((shellTop N*N)^_),mul_assoc (crestValue x * _) (2^_)] at ha
  exact (Nat.mul_le_mul_left (2^(2*N+3*N/20)) (interior_partition N x).1).trans_lt
    ((Nat.lt_of_mul_lt_mul_left ha).trans_le (interior_partition N y).2)

theorem bank_demand {N x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : chargedWidth N x y) :
    2^(N/2) * exteriorPhase N x < exteriorPhase N y := by
  have h := (paid_partition hn hd hx hy hw).trans_le
    (Nat.mul_le_mul_right _ (small_bank_limit hn))
  have hf' : 33*N/20 + N/2 ≤ 2*N+3*N/20 := by
    have hl := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 20)).mp (Nat.lt_succ_self (3*N/20))
    apply Nat.le_of_lt_succ
    linarith only [Nat.div_mul_le_self (33*N) 20,Nat.div_mul_le_self N 2,hl]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(33*N/20))
  rw [←mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hf')).trans_lt h

theorem bank_price {N x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : chargedWidth N x y) :
    10*(N:ℤ) < (sumPrice N y : ℤ) - sumPrice N x + ↑(y-x) + 10 := by
  have hs := bank_demand hn hd hx hy hw
  have ha := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hs (by norm_num : 20 ≠ 0))
    (pow_pos (by norm_num : 0 < 2) (sumPrice N x))
  have he := ha.trans_le (interior_charge hx (by rcases hw with h|⟨_,h⟩ <;> linarith) hy)
  rw [mul_pow,mul_comm ((2^(N/2))^20),mul_assoc,←pow_mul,←pow_add] at he
  have hl := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left he)
  have hr := Nat.div_add_mod N 2
  have hm : N%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  linarith only [hr,hm,hl]

theorem clip_octaves {N i : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) (hi : i ≤ N/25) :
    8*(N:ℤ)-19 < clipScore N i := by
  have hv : 25*(N/25) ≤ N := Nat.mul_div_le N 25
  have hw : clipWidth N + N/25 = 2*N := Nat.sub_add_cancel (by linarith)
  have ht := shell_top_eval N
  have h0 := Nat.zero_le (N*N)
  have h1 : N*N ≤ shellTop N - (i+clipWidth N) := Nat.le_sub_of_add_le (by linarith)
  have h2 : N*N ≤ shellTop N - i := Nat.le_sub_of_add_le (by linarith)
  have ha := Nat.sub_add_cancel (show i+clipWidth N ≤ shellTop N by linarith)
  have hb := Nat.sub_add_cancel (show i ≤ shellTop N by linarith)
  have h := bank_price hn hd h1 (Nat.sub_le (shellTop N) i) (.inl (by linarith))
  have hj : shellTop N-i-(shellTop N-(i+clipWidth N)) ≤ 2*N :=
    Nat.sub_le_iff_le_add.mpr (by linarith)
  rw [clipScore,backwardValue,backwardValue,
    price_trace_position (by linarith) h2 (Nat.sub_le _ _),
    price_trace_position (by linarith) h1 (Nat.sub_le _ _)]
  linarith only [h,hj]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
