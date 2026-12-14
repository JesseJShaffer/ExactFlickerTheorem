module

public import ExteriorChargeMatch

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- An ordered pair count, including coincident rays. -/
def rayIncidences {ι : Type} (S : Finset ι) (f g : ι → ℕ) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if f i = g j then 1 else 0

theorem ray_incidence_product {ι : Type} (S : Finset ι) (f g : ι → ℕ) (U : Finset ℕ)
    (hf : ∀ i ∈ S, f i ∈ U) :
    rayIncidences S f g =
      ∑ x ∈ U, (S.filter (fun i => f i = x)).card * (S.filter (fun j => g j = x)).card := by
  unfold rayIncidences
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  apply Finset.sum_congr rfl
  intro x _
  have h : ∀ i ∈ S.filter (fun i => f i = x),
      (∑ j ∈ S, if f i = g j then 1 else 0 : ℕ) = (S.filter (fun j => g j = x)).card := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    simp only [eq_comm (a := x),Finset.sum_boole,Nat.cast_id]
  rw [Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul]

/-- Every fixed translation costs at most the energy at zero separation. -/
theorem ray_shifted_incidence {ι : Type} (S : Finset ι) (f : ι → ℕ) (n : ℕ) :
    rayIncidences S f (fun j => f j + n) ≤ rayIncidences S f f := by
  let g := fun j => f j + n
  let U := S.image f ∪ S.image g
  have hf (i : ι) (hi : i ∈ S) : f i ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hg (i : ι) (hi : i ∈ S) : g i ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have he : rayIncidences S g g = rayIncidences S f f := by
    simp [g,rayIncidences]
  have ht : 2 * rayIncidences S f g ≤ rayIncidences S f f + rayIncidences S g g := by
    rw [ray_incidence_product S f g U hf,ray_incidence_product S f f U hf,
      ray_incidence_product S g g U hg,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    exact_mod_cast (show 2 * (((S.filter (fun i => f i = x)).card : ℤ) *
      (S.filter (fun i => g i = x)).card) ≤
      ((S.filter (fun i => f i = x)).card : ℤ) * (S.filter (fun i => f i = x)).card +
      ((S.filter (fun i => g i = x)).card : ℤ) * (S.filter (fun i => g i = x)).card by
        nlinarith [sq_nonneg (((S.filter (fun i => f i = x)).card : ℤ) -
          (S.filter (fun i => g i = x)).card)])
  rw [he] at ht
  change rayIncidences S f g ≤ _
  linarith

def crossedRayCount (H D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ h ∈ H, ∑ b ∈ D, ∑ k ∈ H, ∑ d ∈ D, if h*d = k*b + n then 1 else 0

theorem crossed_ray_energy (H D : Finset ℕ) (n : ℕ) :
    crossedRayCount H D n ≤ crossedRayCount H D 0 := by
  let f := fun x : ℕ × ℕ => x.1*x.2
  have he (j : ℕ) :
      crossedRayCount H D j = rayIncidences (H ×ˢ D) f (fun x => f x + j) := by
    simp only [crossedRayCount,rayIncidences,Finset.sum_product,f]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_comm (s := D) (t := H)]
    conv => rhs; rw [Finset.sum_comm (s := D) (t := H)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  rw [he,he]
  simpa using ray_shifted_incidence (H ×ˢ D) f n

def reciprocalRayCell (B K h b : ℕ) := h*B*B/(b*K)

/-- A single common quotient cell restricts the signed cross product
to fewer than four times its integer resolution on each side. -/
theorem reciprocal_cell_determinant {B K h k b d : ℕ}
    (hB : 0 < B) (hK : 0 < K) (hb : B ≤ b) (hb' : b < 2*B)
    (hd : B ≤ d) (hd' : d < 2*B)
    (hc : reciprocalRayCell B K h b = reciprocalRayCell B K k d) :
    h*d < k*b + 4*K := by
  unfold reciprocalRayCell at hc
  have hl := Nat.lt_div_mul_add (a := h*B*B) (Nat.mul_pos (hB.trans_le hb) hK)
  rw [hc] at hl
  have h1 := Nat.mul_lt_mul_of_pos_right hl (hB.trans_le hd)
  have h2 := Nat.mul_le_mul_right b (Nat.div_mul_le_self (k*B*B) (d*K))
  have h3 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hb' hd') hK
  apply Nat.lt_of_mul_lt_mul_right (a := B*B)
  nlinarith

/-- These five losses include the full number of nonzero frequency indices.
Here b is the exponent of the shorter factor and t the excess above one. -/
theorem reciprocal_ray_reserve {m a b : ℚ} (hm : 4/5 ≤ m) (ha : 0 ≤ a) (ha' : a ≤ 1/6)
    (ht : 1 ≤ m+a) (hle : 7*m+6*a < 8) (hb : m/4 ≤ b) (hb' : b ≤ m/2) :
    let t := m+a-1
    let r := (2-m)/6
    0 ≤ t ∧ 0 < r ∧ r ≤ b ∧ t+1/2-3*m/4 < 0 ∧ t-(2-m-a)/2 < 0 ∧
    (t-r)/2 < 0 ∧ t+(1+r-b)/4-(m+a-b)/2 ≤ (t-r)/2 ∧
    t-(1+r-b)/4 ≤ t-r := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
