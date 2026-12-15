import OrderedFourOwners
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Products are ordered and a label disappears on its first selection. -/
def distinctRead (w : ℕ → ℤ) : ℕ → Finset ℕ → ℤ
  | 0, _ => 1
  | j+1, S => ∑ p ∈ S, w p * distinctRead w j (S.erase p)

theorem distinct_step (w : ℕ → ℤ) (j : ℕ) (S : Finset ℕ) :
    distinctRead w (j+1) S = ∑ p ∈ S, w p * distinctRead w j (S.erase p) := by
  rw [distinctRead]

theorem distinct_one (S : Finset ℕ) (w : ℕ → ℤ) :
    distinctRead w 1 S = ∑ p ∈ S, w p := by
  simp [distinctRead]

theorem distinct_four (S : Finset ℕ) (w : ℕ → ℤ) :
    distinctRead w 4 S = orderedFour S w := by
  simp only [orderedFour,separateTriples,distinctRead,mul_one]

theorem distinct_erase {p : ℕ} (w : ℕ → ℤ) (j : ℕ) (S : Finset ℕ) (hp : p ∈ S) :
    distinctRead w (j+1) S - distinctRead w (j+1) (S.erase p) =
      (j+1:ℤ)*w p*distinctRead w j (S.erase p) := by
  induction j generalizing S with
  | zero =>
    rw [distinct_one,distinct_one,← sum_erase_add _ w hp,distinctRead]
    norm_num
  | succ j ih =>
    rw [distinct_step w (j+1) S,distinct_step w (j+1) (S.erase p),
      ← sum_erase_add _ (fun i => w i * distinctRead w (j+1) (S.erase i)) hp,
      add_sub_right_comm,← sum_sub_distrib]
    have h (i : ℕ) (hi : i ∈ S.erase p) :
        w i * distinctRead w (j+1) (S.erase i) -
        w i * distinctRead w (j+1) ((S.erase p).erase i) =
        ((j:ℤ)+1)*w p*(w i*distinctRead w j ((S.erase p).erase i)) := by
      rw [← mul_sub,show (S.erase p).erase i = (S.erase i).erase p from erase_right_comm,
        ih _ (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hp⟩)]
      ring
    rw [sum_congr rfl h,← mul_sum,← distinct_step]
    push_cast
    ring

theorem distinct_recurrence (S : Finset ℕ) (w : ℕ → ℤ) (j : ℕ) :
    distinctRead w (j+2) S =
    (∑ p ∈ S, w p) * distinctRead w (j+1) S -
      ((j:ℤ)+1)*∑ p ∈ S, w p^2*distinctRead w j (S.erase p) := by
  rw [distinct_step w (j+1) S,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  linarith only [congrArg (fun v => w p * v) (distinct_erase w j S hp)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
