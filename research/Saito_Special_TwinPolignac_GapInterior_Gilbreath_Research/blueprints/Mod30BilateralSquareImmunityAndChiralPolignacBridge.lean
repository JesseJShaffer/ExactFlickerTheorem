import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace Saito.TwinPolignac.ChiralRails

theorem mod30_coprime_squares {n : ℕ} (h : Nat.Coprime n 30) :
    n^2%30=1 ∨ n^2%30=19 := by
  have hg : Nat.gcd (n%30) 30=1 := by rw [← Nat.gcd_rec 30 n]; exact h.symm
  rw [pow_two,Nat.mul_mod]
  set r := n%30 at *
  have hr : r<30 := Nat.mod_lt _ (by norm_num)
  interval_cases r <;> norm_num [Nat.gcd] at hg ⊢

theorem chiral_mod4_heterogeneous {p d : ℕ} (hp : p%2=1) (hd : d%4=2) :
    (p%4=1 ∧ (p+d)%4=3) ∨ (p%4=3 ∧ (p+d)%4=1) := by
  rw [Nat.add_mod,hd]
  have ho : (p%4)%2=1 := by rw [Nat.mod_mod_of_dvd p (by norm_num : 2∣4),hp]
  set r := p%4 at *
  have hr : r<4 := Nat.mod_lt _ (by norm_num)
  interval_cases r <;> norm_num at ho ⊢

theorem chiral_mod4_homogeneous {p d : ℕ} (_hp : p%2=1) (hd : d%4=0) :
    p%4=(p+d)%4 := by rw [Nat.add_mod,hd,Nat.add_zero,Nat.mod_mod]

private def immune (r : ℕ) : Bool :=
  Nat.gcd r 30 == 1 && r%30 != 1 && r%30 != 19

private def surviving (d : ℕ) : ℕ :=
  ((List.range 30).filter fun r => immune r && immune (r+d)).length

theorem mod30_bilateral_immune_counts :
    [2,4,6,12,30].map surviving=[1,2,4,3,6] := by
  first | rfl | norm_num [surviving,immune,List.range_succ,Nat.gcd]

end Saito.TwinPolignac.ChiralRails
