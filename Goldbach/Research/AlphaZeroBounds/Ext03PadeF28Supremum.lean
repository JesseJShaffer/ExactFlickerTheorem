module

public import Topologies.EuclideanFractionSignatures
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PronicPairBudget.PronicRungBracket

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331
@[expose] public section

open Finset Topologies.EuclideanFractionSignatures GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge

def pade22Lo (x : ℚ) := 3*(x^2-1)/(x^2+4*x+1)
def pade11Hi (x : ℚ) := (x-1)*(x+5)/(2*(2*x+1))
def ln2Lo : ℚ := 842/1215
def ln2Hi : ℚ := 23581/34020

/-- Pure rational order and exact gap between the two EXT-03 functions. -/
theorem ext03_pade_order {x : ℚ} (hx : 1 ≤ x) :
    0 ≤ pade22Lo x ∧ pade22Lo x ≤ pade11Hi x := by
  have h : 0 < x := lt_of_lt_of_le (by norm_num) hx
  unfold pade22Lo pade11Hi
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have gap : 0 ≤ (x-1)^4 := by positivity
  linarith only [gap]

/-- n divided by the last binary rung of the #150 radix sequence. -/
def ext03Mantissa (n : ℕ) : ℚ :=
  (n:ℚ) / ((radixAnchor 2 (by norm_num)).prod (Nat.log 2 n) : ℚ)

theorem ext03_mantissa_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ ext03Mantissa n ∧ ext03Mantissa n < 2 := by
  rw [ext03Mantissa,radixAnchor_prod]
  have hp : (0:ℚ) < ↑((2:ℕ)^(Nat.log 2 n)) := by positivity
  rw [one_le_div hp,div_lt_iff₀ hp]
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ,mul_comm] at h
  exact ⟨Nat.cast_le.mpr (Nat.pow_log_le_self 2 hn.ne'),by exact_mod_cast h⟩

def ext03Lo (n : ℕ) : ℚ := Nat.log 2 n * ln2Lo + pade22Lo (ext03Mantissa n)
def ext03Hi (n : ℕ) : ℚ := Nat.log 2 n * ln2Hi + pade11Hi (ext03Mantissa n)

theorem ext03_scale_order {n : ℕ} (hn : 2 ≤ n) :
    0 < ext03Lo n ∧ ext03Lo n ≤ ext03Hi n := by
  obtain ⟨h0,h⟩ := ext03_pade_order (ext03_mantissa_bounds (by linarith : 0 < n)).1
  have hp : 0 < Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hn : 2^1 ≤ n)
  have hp' : (0:ℚ) < ↑(Nat.log 2 n) := Nat.cast_pos.mpr hp
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos hp' (by norm_num [ln2Lo])) h0,
    add_le_add (mul_le_mul_of_nonneg_left (by norm_num [ln2Lo,ln2Hi]) hp'.le) h⟩

/-- Each late source lies between the strict cube and inclusive square cutoffs. -/
theorem ext03_late_cuts {E q : ℕ} (hq : q ∈ extremisLateUnshieldedBank E) :
    q^2 ≤ E ∧ E < q^3 := by
  have hs : q ≤ E.sqrt := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
  exact ⟨by rw [sq]; exact Nat.le_sqrt.mp hs,
    (extremisP0_cube_gt E).trans_le (Nat.pow_le_pow_left (late_prime_bounds hq).2.2.1 3)⟩

def ext03AlphaHi (E q : ℕ) : ℚ := min (1/2) (ext03Hi q / ext03Lo E)

theorem ext03_alpha_bounds {E q : ℕ} (hq : q ∈ extremisLateUnshieldedBank E) :
    0 ≤ ext03AlphaHi E q ∧ ext03AlphaHi E q ≤ 1/2 := by
  have hp := (late_prime_bounds hq).1.two_le
  have he : 2 ≤ E := (show 2 ≤ q^2 by nlinarith).trans (ext03_late_cuts hq).1
  obtain ⟨hl,hu⟩ := ext03_scale_order hp
  exact ⟨le_min (by norm_num)
    (div_nonneg (hl.trans_le hu).le (ext03_scale_order he).1.le),min_le_left _ _⟩

/-- Survey 2 uses only the lower binary constant in this denominator. -/
def rF28Pade (α : ℚ) := 1 / ((1+ln2Lo)*(1-α))

theorem ext03_f28_pade_linear_sup_bound {α : ℚ} (_h0 : 0 ≤ α) (hα : α ≤ 1/2) :
    rF28Pade α ≤ 2430/2057 := by
  calc
    rF28Pade α ≤ rF28Pade (1/2) := one_div_le_one_div_of_le
      (by norm_num [ln2Lo]) (mul_le_mul_of_nonneg_left (sub_le_sub_left hα _) (by norm_num [ln2Lo]))
    _ = _ := by norm_num [rF28Pade,ln2Lo]

theorem ext03_f28_sup_attained : rF28Pade (1/2) = 2430/2057 := by
  norm_num [rF28Pade,ln2Lo]

theorem ext03_f28_pade_sum (E : ℕ) (α : ℕ → ℚ)
    (ha : ∀ q ∈ extremisLateUnshieldedBank E, 0 ≤ α q ∧ α q ≤ 1/2) :
    (∑ q ∈ extremisLateUnshieldedBank E, rF28Pade (α q)) ≤
      (2430/2057:ℚ) * (extremisLateUnshieldedBank E).card := by
  refine (sum_le_sum fun q hq =>
    ext03_f28_pade_linear_sup_bound (ha q hq).1 (ha q hq).2).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem ext03_late_linear_bound (E : ℕ) :
    (∑ q ∈ extremisLateUnshieldedBank E, rF28Pade (ext03AlphaHi E q)) ≤
      (2430/2057:ℚ) * (extremisLateUnshieldedBank E).card :=
  ext03_f28_pade_sum E _ fun _ hq => ext03_alpha_bounds hq

end
end ExactFlickerTheorem.Research.V331
