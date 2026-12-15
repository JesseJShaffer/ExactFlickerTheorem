import VerticalCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

open Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge

/-- A shared prefix of first owners. The function is a tower depth. -/
def depthProduct (V : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ p ∈ derivedGeneratorFinset V, p ^ f p

theorem depth_pos (V : ℕ) (f : ℕ → ℕ) : 0 < depthProduct V f :=
  prod_pos fun _ h => pow_pos (mem_derivedGeneratorFinset_iff_prime.mp h).2.pos _

theorem depth_at {V p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) :
    (depthProduct V f).factorization p = if p ≤ V then f p else 0 := by
  have h : ∀ q ∈ derivedGeneratorFinset V, q ^ f q ≠ 0 := fun _ hq =>
    pow_ne_zero _ (mem_derivedGeneratorFinset_iff_prime.mp hq).2.ne_zero
  rw [depthProduct,Nat.factorization_prod_apply h]
  have hzero (q : ℕ) (hq : q ∈ derivedGeneratorFinset V) (he : q ≠ p) :
      (q^f q).factorization p = 0 := by
    have hq' := (mem_derivedGeneratorFinset_iff_prime.mp hq).2
    simp [Nat.factorization_pow,hq'.factorization,he]
  by_cases hv : p ≤ V
  · rw [ite_eq_left hv,sum_eq_single_of_mem p
      (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hv,hp⟩) hzero]
    simp [Nat.factorization_pow,hp.factorization_self]
  · rw [ite_eq_right hv]
    exact sum_eq_zero fun q hq => hzero q hq (by
      rintro rfl
      exact hv (mem_derivedGeneratorFinset_iff_prime.mp hq).1)

def firstMark (x p : ℕ) := (crest30 (x / p)).toNat

def aboveMark (x p : ℕ) := (crestValue x).factorization p - firstMark x p

theorem first_cast (x p : ℕ) : (firstMark x p : ℤ) = crest30 (x/p) := by
  unfold firstMark
  rcases crest_values (x/p) with h|h <;> simp [h]

theorem first_signed {X Y : ℕ} (hx : X ≤ Y) (p : ℕ) :
    (firstMark Y p : ℤ) - firstMark X p = clippedJumps X Y 0 p := by
  rw [first_cast,first_cast,clippedJumps_telescope,zero_max,min_eq_right (Nat.div_le_div_right hx)]

theorem crest_split (x : ℕ) {p : ℕ} (hp : p.Prime) :
    (crestValue x).factorization p = firstMark x p + aboveMark x p := by
  suffices h : firstMark x p ≤ (crestValue x).factorization p from
    (Nat.add_sub_of_le h).symm
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [first_cast,crest_height x hp]
  rcases lt_or_ge x p with h|h
  · rw [Nat.log_of_lt h,Nat.div_eq_of_lt h]
    norm_num [crest30]
  have hm : 1 ∈ Ico 1 (Nat.log p x + 1) := by
    exact mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by simpa))⟩
  have hn : ∀ e ∈ Ico 1 (Nat.log p x + 1), 0 ≤ crest30 (x/p^e) := by
    intro e _
    rcases crest_values (x/p^e) with he|he <;> simp [he]
  simpa using single_le_sum hn hm

theorem above_below_square {p x : ℕ} (hp : Nat.Prime p) (hx : x < p*p) :
    aboveMark x p = 0 := by
  have he := crest_single_rung hp hx
  rw [crest_split x hp, Nat.cast_add,first_cast] at he
  exact_mod_cast (add_left_cancel (he.trans (add_zero _).symm))

theorem above_below_cube {p x : ℕ} (hp : Nat.Prime p) (hx : x < p^3) :
    (aboveMark x p : ℤ) = crest30 (x/(p*p)) := by
  rcases lt_or_ge x (p*p) with h|h
  · rw [above_below_square hp h,Nat.div_eq_of_lt h]
    norm_num [crest30]
  have hl : Nat.log p x = 2 := (Nat.log_eq_iff (Or.inl (by norm_num))).mpr
    ⟨by simpa [sq] using h,hx⟩
  have he := crest_height x hp
  rw [crest_split x hp,Nat.cast_add,first_cast,hl] at he
  rw [show Ico 1 (2+1 : ℕ) = {1,2} by
    ext i
    simp only [mem_Ico,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hi,hu⟩; interval_cases i <;> simp
    · rintro (rfl|rfl) <;> norm_num] at he
  simp [sq] at he
  exact he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
