import HeightInterior
import SparseRungs
import KorialContacts
import KorialChart
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}
open CubicRSCTrapezoidGrammar
variable {g k P : ℕ}

def heightRoot (N : ℕ) := 2^(Nat.log 2 N / 19)
def heightSpan (N : ℕ) := 2^sparseIndex N / 1000000000
def heightStart (N : ℕ) := 40000000000000 ≤ Nat.log 2 N

theorem height_root_rung (hn : 1 < N) :
    heightRoot N ^ 19 ≤ N ∧ N < (2*heightRoot N)^19 := by
  unfold heightRoot
  constructor
  · rw [←pow_mul]
    exact (Nat.pow_le_pow_right Nat.two_pos (Nat.div_mul_le_self ..)).trans
      (Nat.pow_log_le_self _ (by linarith))
  rw [←pow_succ',←pow_mul,mul_comm (Nat.log 2 N / 19 + 1)]
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (Nat.lt_mul_div_succ _ (by norm_num)))

theorem height_fit (hn : 1 < N) (hs : heightStart N) :
    4 ≤ 2^sparseIndex N ∧ 4^(2^sparseIndex N) ≤ heightRoot N^7 ∧
    7 ≤ Nat.log 2 (Nat.log 2 N) := by
  have h0 := Nat.log_pos Nat.one_lt_two hn
  have h1 : 9 ≤ Nat.log 2 (Nat.log 2 N) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two h0.ne').mpr
      ((by norm_num : (2:ℕ)^9 ≤ 40000000000000).trans hs)
  refine ⟨Nat.pow_le_pow_right Nat.two_pos (show 2 ≤ sparseIndex N from
    Nat.le_sub_of_add_le h1),?_,by linarith⟩
  have h2 : 128*2^sparseIndex N ≤ Nat.log 2 N := by
    rw [mul_comm,show 128=2^7 by norm_num,←pow_add,sparseIndex,Nat.sub_add_cancel (by linarith)]
    exact Nat.pow_log_le_self _ h0.ne'
  have h3 : 2*2^sparseIndex N ≤ Nat.log 2 N/19 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [h2])
  rw [heightRoot,show (4:ℕ)=2^2 by norm_num,←pow_mul]
  exact (Nat.pow_le_pow_right Nat.two_pos h3).trans (Nat.le_self_pow (by norm_num) _)

/-- The number of paid octaves grows at least linearly in the bit length. -/
theorem height_paid_span (hn : 1 < N) (hs : heightStart N) :
    Nat.log 2 N ≤ 512000000000 * heightSpan N := by
  have hl := (sparse_bracket hn (height_fit hn hs).2.2).2
  have hu := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by linarith : N≠0)).mpr hl
  have hh := Nat.lt_mul_div_succ (2^sparseIndex N) (by norm_num : 0 < 1000000000)
  unfold heightSpan
  unfold heightStart at hs
  linarith only [hu,hh,hs]

theorem height_rung_price (hn : 1 < N) (hs : heightStart N) :
    heightTail N (heightRoot N^7) (heightCut N (heightSpan N)) ≤
      (heightSpan N:ℚ)*(5*N/((2:ℚ)^sparseIndex N)^2) := by
  obtain ⟨hg,hb,hj⟩ := height_fit hn hs
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    height_tail_price hg rfl (sparse_bracket hn hj).1 hb
      (show heightSpan N ≤ 2^sparseIndex N from Nat.div_le_self ..)

theorem height_gap_suffices (N b P : ℕ)
    (h : heightDebt N b P + heightTail N b P <
      (1-heightRate (heightInterior N b P))*(bundleRows N b).card) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have he : (0:ℚ) < ((shellSet N).filter Nat.Prime).card := by
    linarith only [height_shell N b P,h]
  exact_mod_cast he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
