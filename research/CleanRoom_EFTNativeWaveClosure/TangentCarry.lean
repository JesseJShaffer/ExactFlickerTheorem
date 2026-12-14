module

public import TangentShift

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_average {m : ℕ} (hm : 0<m) (A B : ℕ)
    (F : ℕ → ℕ → ℚ) (hf : ∀ k l,|F k l|≤1)
    (ht : ∀ k l, tangentSum m m (fun i j => F (i+k) (j+l)) = m) :
    |tangentSum A B F-(A:ℚ)*B/m| ≤ 2*m*((A:ℚ)+B) := by
  let Z := tangentSum A B F
  let f (i j : ℕ) := tangentSum A B (fun k l => F (i+k) (j+l))
  have hw : tangentSum m m f = (A:ℚ)*B*m := by
    unfold f
    rw [tangent_swap_blocks]
    unfold tangentSum at ht
    simp only [ht,tangentSum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  let E := 2*m*((A:ℚ)+B)
  have hh : |tangentSum m m (fun i j => Z-f i j)| ≤ (m:ℚ)*m*E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (i : ℕ) (hi : i∈Finset.range m) :
        |∑ j∈Finset.range m,(Z-f i j)|≤(m:ℚ)*E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa [E,f,Z] using Finset.sum_le_sum (s:=Finset.range m)
        (fun j hj => tangent_shift (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) A B F hf)
    simpa [mul_assoc] using Finset.sum_le_sum (s:=Finset.range m) hb
  have hq : 0 < (m:ℚ) := by exact_mod_cast hm
  have hi : tangentSum m m (fun i j => Z-f i j) =
      (m:ℚ)*m*(Z-(A:ℚ)*B/m) := by
    unfold tangentSum at hw ⊢
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range,hw]
    field_simp
  rw [hi,abs_mul,abs_of_pos (mul_pos hq hq)] at hh
  exact le_of_mul_le_mul_left hh (mul_pos hq hq)

theorem tangent_cell_carry {a b c d f g : ℕ} (he : a*d=b*c+1)
    (hf : 0<f) (hg : 0<g) (P U : ℤ) (A B : ℕ) :
    |tangentSum A B (tangentCell a b c d f g P U) - (A:ℚ)*B/((f:ℚ)*g)| ≤
      2*((f:ℚ)*g)*((A:ℚ)+B) := by
  rw [← Nat.cast_mul f g]
  refine tangent_average (Nat.mul_pos hf hg) A B (tangentCell a b c d f g P U) ?_ ?_
  · intro k l
    unfold tangentCell tangentHit
    split <;> split <;> norm_num
  intro k l
  rw [Nat.cast_mul f g,← tangent_cycle he hf hg (tangentX b d P k l) (tangentY a c U k l)]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tangentCell tangentX tangentY
  push_cast
  congr 2 <;> ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
