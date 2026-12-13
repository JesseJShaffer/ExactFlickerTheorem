module

public import TangentCycle

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentSum (A B : ℕ) (F : ℕ → ℕ → ℚ) :=
  ∑ i∈Finset.range A,∑ j∈Finset.range B,F i j

theorem tangent_swap (A B : ℕ) (F : ℕ → ℕ → ℚ) :
    tangentSum A B F = tangentSum B A (fun i j => F j i) := Finset.sum_comm

theorem tangent_end (A B k : ℕ) (F : ℕ → ℕ → ℚ) (hf : ∀ i j,|F i j|≤1) :
    |tangentSum A B F - tangentSum A B (fun i j => F (k+i) j)| ≤ 2*k*(B:ℚ) := by
  let f i := ∑ j∈Finset.range B,F i j
  have h (t : ℕ) : |∑ i∈Finset.range k, f (t+i)| ≤ (k:ℚ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (i : ℕ) : |f (t+i)| ≤ (B:ℚ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        simpa using Finset.sum_le_sum (s:=Finset.range B) (fun j _ => hf (t+i) j))
    simpa using Finset.sum_le_sum (s:=Finset.range k) (fun i _ => he i)
  have hx := Finset.sum_range_add f A k
  rw [Nat.add_comm A k,Finset.sum_range_add] at hx
  have he : tangentSum A B F - tangentSum A B (fun i j => F (k+i) j) =
      (∑ i∈Finset.range k, f (0+i))-(∑ i∈Finset.range k, f (A+i)) := by
    simp only [zero_add]
    change (∑ i∈Finset.range A,f i)-(∑ i∈Finset.range A,f (k+i)) = _
    linarith only [hx]
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [h 0,h A])

theorem tangent_shift {m i j : ℕ} (hi : i<m) (hj : j<m) (A B : ℕ)
    (F : ℕ → ℕ → ℚ) (hf : ∀ k l,|F k l|≤1) :
    |tangentSum A B F - tangentSum A B (fun k l => F (i+k) (j+l))| ≤
      2*m*((A:ℚ)+B) := by
  have h := tangent_end A B i F hf
  have g := tangent_end B A j (fun l k => F (i+k) l) (fun _ _ => hf _ _)
  rw [tangent_swap B A,tangent_swap B A] at g
  refine (abs_sub_le _ (tangentSum A B (fun k l => F (i+k) l)) _).trans ?_
  have hi' : (i:ℚ)≤m := by exact_mod_cast hi.le
  have hj' : (j:ℚ)≤m := by exact_mod_cast hj.le
  linarith only [h,g,mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℚ) B),
    mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α:=ℚ) A)]

theorem tangent_swap_blocks (A B m : ℕ) (F : ℕ → ℕ → ℚ) :
    tangentSum m m (fun i j => tangentSum A B (fun k l => F (i+k) (j+l))) =
    tangentSum A B (fun k l => tangentSum m m (fun i j => F (i+k) (j+l))) := by
  let P (u v : ℕ × ℕ) := F (u.1+v.1) (u.2+v.2)
  have h := Finset.sum_comm (s:=Finset.range m ×ˢ Finset.range m)
    (t:=Finset.range A ×ˢ Finset.range B) (f:=P)
  simp only [Finset.sum_product,P] at h
  exact h

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
