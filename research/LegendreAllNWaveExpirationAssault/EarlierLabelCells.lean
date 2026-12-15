import ColumnSupport
import ChargedColumns
import OwnerPrice
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource

/-- Only proper earlier cells. The first column contains the target addresses. -/
def earlierCells (N p : ℕ) :=
  (range N).filter (fun i => 0 < i ∧ p ∈ markedColumn (N*N) (2*N) (i+1))

def heldTime (N p i : ℕ) :=
  ((range (N/3)).filter fun s =>
    p ∈ markedColumn (N*N+s) (2*N-N/3) (i+1)).card

def earlierToll (N p : ℕ) : ℤ :=
  (if p ∈ derivedGeneratorFinset ((N*N+2*N)/2) then (ownerPrice p:ℤ) else 0) - 29

def earlierRead (N : ℕ) (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  earlierToll N p * ∑ i ∈ earlierCells N p, (heldTime N p i:ℤ)*a (i+1)

theorem cell_swap {x H p j : ℕ} (hp : 0 < p) (hj : 0 < j) :
    p ∈ markedColumn x H j ↔ j ∈ markedColumn x H p := by
  simp only [markedColumn,mem_Ioc,Nat.div_lt_iff_lt_mul hj,Nat.le_div_iff_mul_le hj,
    Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm p j]

theorem earlier_at_most_two {N p : ℕ} (hp : p ∈ columnLabels N) :
    (earlierCells N p).card ≤ 2 := by
  have h := label_lower hp
  have hl : 0 < p := (Nat.zero_le _).trans_lt h
  have he : (earlierCells N p).image Nat.succ ⊆ markedColumn (N*N) (2*N) p := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (cell_swap hl (Nat.succ_pos i)).mp (mem_filter.mp hi).2.2
  have hc := card_le_card he
  rw [card_image_of_injective _ Nat.succ_injective] at hc
  have hv : 2*N/p < 2 := (Nat.div_lt_iff_lt_mul hl).mpr (by linarith)
  linarith only [hc,marked_count hl (N*N) (2*N),hv]

theorem earlier_price {N : ℕ} (hn : 2 ≤ N) (p : ℕ) :
    |earlierToll N p| ≤ 40*(Nat.log 2 N:ℤ)+40 := by
  unfold earlierToll
  rw [abs_le]
  split
  next h =>
    have hl := (mem_derivedGeneratorFinset_iff_prime.mp h).1
    have hb : p ≤ N^2 := by
      have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mp hl
      nlinarith
    have hh := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left hb 20)
    have he := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    have hc : N^(2*20) ≤ 2^((Nat.log 2 N+1)*(2*20)) := by
      rw [pow_mul (2:ℕ) (Nat.log 2 N+1)]
      exact Nat.pow_le_pow_left he.le _
    rw [←pow_mul] at hh
    have ht := hh.trans (Nat.log_mono_right hc)
    rw [Nat.log_pow (by norm_num : 1 < 2)] at ht
    unfold ownerPrice
    constructor <;> linarith
  constructor <;> linarith

theorem earlier_price_square {N p : ℕ} (hn : 2 ≤ N) (hp : p ∈ columnLabels N)
    (a : ℕ → ℤ) :
    earlierRead N a p ^ 2 ≤ 2*(40*(Nat.log 2 N:ℤ)+40)^2*(↑(N/3):ℤ)^2 *
      ∑ i ∈ earlierCells N p, (a (i+1))^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (earlierCells N p)
    (fun i => (heldTime N p i:ℤ)) (fun i => a (i+1))
  have hh : (∑ i ∈ earlierCells N p, (heldTime N p i:ℤ)^2) ≤ 2*(↑(N/3):ℤ)^2 := by
    refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (Int.natCast_nonneg (heldTime N p i))
      (Int.ofNat_le.mpr (show heldTime N p i ≤ N/3 by
        simpa only [card_range,heldTime] using card_filter_le (range (N/3))
          (fun s => p ∈ markedColumn (N*N+s) (2*N-N/3) (i+1)))) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast earlier_at_most_two hp) (sq_nonneg _)
  have hf : earlierToll N p ^ 2 ≤ (40*(Nat.log 2 N:ℤ)+40)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (earlier_price hn p) _
  rw [earlierRead,mul_pow]
  apply (mul_le_mul hf h (sq_nonneg _) (sq_nonneg _)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (40*(Nat.log 2 N:ℤ)+40))])
    (sum_nonneg fun _ _ => sq_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
