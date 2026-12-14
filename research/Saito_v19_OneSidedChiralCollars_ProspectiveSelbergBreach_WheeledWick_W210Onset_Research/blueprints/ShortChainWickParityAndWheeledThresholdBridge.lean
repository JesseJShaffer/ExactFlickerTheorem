import Mathlib.Data.Rat.Order
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

namespace Saito.Run36.ChainWick

theorem s_three_halves_integer_cube_criterion {N z : ℕ} (hn : 1 ≤ N)
    (hz : (2*N)^2 < z^3) : N^2+2*N < z^3 := by
  have h := Nat.mul_le_mul_left N hn
  nlinarith

theorem short_chain_chen_wick_prime_witness {L P U2 : ℚ}
    (h : L ≤ P+U2) (hc : U2 < L) : 0 < P := by linarith

inductive Price : ℤ → ℤ → ℤ → Prop where
  | leaf (x : ℤ) : Price x x x
  | clip (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ 1) : Price x 0 1
  | split {a l u b v w} : Price a l u → Price b v w → Price (a-b) (l-w) (u-v)

theorem wheeled_reordered_wick_soundness (onRail survives : Bool) {l u : ℤ}
    (h : Price (if survives then 1 else 0) l u) :
    (if onRail then l else 0) ≤ (if onRail && survives then 1 else 0) := by
  have sound : ∀ {a b c : ℤ}, Price a b c → b ≤ a ∧ a ≤ c := by
    intro a b c tree
    induction tree with
    | leaf x => exact ⟨le_rfl,le_rfl⟩
    | clip x lo hi => exact ⟨lo,hi⟩
    | split _ _ left right =>
      exact ⟨sub_le_sub left.1 right.2, sub_le_sub left.2 right.1⟩
  cases onRail with
  | false => simp
  | true => simpa using (sound h).1

def slots (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => slots n m + 2*(n+m)

theorem pure_prime_chain_monotonicity_in_M (n : ℕ) :
    Monotone (slots n) ∧ ∀ m, slots n m + m = 2*n*m + m^2 := by
  constructor
  · exact monotone_nat_of_le_succ (fun m => Nat.le_add_right _ _)
  · intro m
    induction m with
    | zero => simp [slots]
    | succ m ih => rw [slots]; nlinarith

end Saito.Run36.ChainWick
