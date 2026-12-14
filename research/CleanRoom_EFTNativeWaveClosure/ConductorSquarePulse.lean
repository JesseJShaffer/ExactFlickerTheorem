module

public import ConductorCubicSum

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def conductorFilter (d : ℕ) : Prop := ¬ 4 ∣ d ∧ ¬ 9 ∣ d

instance conductorFilterTest (d : ℕ) : Decidable (conductorFilter d) := by
  unfold conductorFilter
  infer_instance

def conductorGrid (N k : ℕ) := (Finset.Icc 1 (N/k)).filter conductorFilter

theorem conductor_free_label {r : ℕ} {t : Finset ℕ} (ht : t ∈ r.primeFactors.powerset) :
    conductorFilter (rayProduct t) := by
  have hd : rayProduct t ∣ ∏ p ∈ r.primeFactors,p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp ht)
  have hf := Nat.squarefree_iff_prime_squarefree.mp
    ((Nat.squarefree_prod_primeFactors _).squarefree_of_dvd hd)
  exact ⟨hf 2 Nat.prime_two,hf 3 Nat.prime_three⟩

theorem conductor_filter_row (d : ℕ) (z : ℚ) :
    (if conductorFilter d then z else 0) =
    z-(if 4 ∣ d then z else 0)-(if 9 ∣ d then z else 0)+(if 36 ∣ d then z else 0) := by
  have hc : Nat.Coprime 4 9 := Nat.Coprime.pow 2 2
    (Nat.coprime_two_left.mpr (show Odd 3 from ⟨1,rfl⟩))
  have hh : 36 ∣ d ↔ 4 ∣ d ∧ 9 ∣ d :=
    ⟨fun h => ⟨(dvd_mul_right 4 9).trans h,(dvd_mul_left 9 4).trans h⟩,
     fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hh,conductorFilter]
  by_cases h1 : 4 ∣ d <;> by_cases h2 : 9 ∣ d <;> simp [h1,h2]

theorem conductor_dilate (N k : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ Finset.Icc 1 (N/k), if m ∣ d then conductorCell N k d else 0) =
      m*conductorSum N (k*m) := by
  rw [← Finset.sum_filter,conductorSum,Finset.mul_sum,← Nat.div_div_eq_div_mul]
  symm
  refine Finset.sum_bij (fun i _ => i*m) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hl hm,
      (Nat.le_div_iff_mul_le hm).mp hu⟩,dvd_mul_left _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hm h
  · intro d hd
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hd
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hd
    exact ⟨d/m,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl he) hm,
      Nat.div_le_div_right hu⟩,Nat.div_mul_cancel he⟩
  · intro i _
    unfold conductorCell
    push_cast
    ring

theorem conductor_grid_sum (N k : ℕ) :
    (∑ d ∈ conductorGrid N k,conductorCell N k d) =
    conductorSum N k - 4*conductorSum N (k*4) - 9*conductorSum N (k*9) +
      36*conductorSum N (k*36) := by
  rw [conductorGrid,Finset.sum_filter]
  simp_rw [conductor_filter_row,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [conductor_dilate N k (by norm_num : 0 < 4),conductor_dilate N k (by norm_num : 0 < 9),
      conductor_dilate N k (by norm_num : 0 < 36)]
  norm_num [conductorSum]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
