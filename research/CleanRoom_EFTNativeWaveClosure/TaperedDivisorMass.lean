module

public import TaperedPhasePulse

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem taper_icc_next (n : ℕ) :
    Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
  ext a
  simp only [Finset.mem_Icc,Finset.mem_insert]
  constructor
  · rintro ⟨ha,hb⟩
    exact hb.eq_or_lt.imp id fun h => ⟨ha,Nat.le_of_lt_succ h⟩
  · rintro (h|h)
    · rw [h]
      exact ⟨by linarith,le_rfl⟩
    · exact ⟨h.1,h.2.trans (Nat.le_succ n)⟩

theorem taper_reciprocal_squares {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.Icc 1 n, (1:ℚ)/((i:ℚ)^2)) ≤ 2-1/(n:ℚ) := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    rw [taper_icc_next,Finset.sum_insert (by simp)]
    have hp : (0:ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply (add_le_add_right (ih (Nat.pos_of_ne_zero hk)) _).trans
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith

def rayProduct (t : Finset ℕ) : ℕ := ∏ p ∈ t,p

theorem ray_product_label {r : ℕ} (hr : 0 < r) {t : Finset ℕ}
    (ht : t ∈ r.primeFactors.powerset) :
    rayProduct t ∣ r ∧ 0 < rayProduct t ∧
    (∀ p ∈ t, p.Prime) ∧ r/rayProduct t ∈ Finset.Icc 1 r := by
  have hd : rayProduct t ∣ r := (Finset.prod_dvd_prod_of_subset _ _ id
    (Finset.mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd _)
  have hp := Nat.pos_of_dvd_of_pos hd hr
  refine ⟨hd,hp,fun p h => ((Nat.mem_primeFactors_of_ne_zero hr.ne').mp
    (Finset.mem_powerset.mp ht h)).1,Finset.mem_Icc.mpr ⟨?_,Nat.div_le_self _ _⟩⟩
  exact Nat.div_pos (Nat.le_of_dvd hr hd) hp

theorem ray_quotient_inj {r : ℕ} (hr : 0 < r) :
    Set.InjOn (fun t => r/rayProduct t) (r.primeFactors.powerset : Set (Finset ℕ)) := by
  intro s hs t ht he
  obtain ⟨h1,_,h2,h3⟩ := ray_product_label hr hs
  obtain ⟨h4,_,h5,_⟩ := ray_product_label hr ht
  change r/rayProduct s = r/rayProduct t at he
  have eq : rayProduct s = rayProduct t := by
    apply Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp h3).1
    rw [Nat.div_mul_cancel h1,he,Nat.div_mul_cancel h4]
  ext p
  constructor
  · intro h
    apply (port_dvd_labels (h2 p h) h5).mp
    rw [← show (∏ i ∈ s,i) = ∏ i ∈ t,i from eq]
    exact Finset.dvd_prod_of_mem id h
  · intro h
    apply (port_dvd_labels (h5 p h) h2).mp
    rw [show (∏ i ∈ s,i) = ∏ i ∈ t,i from eq]
    exact Finset.dvd_prod_of_mem id h

theorem ray_square_mass {r : ℕ} (hr : 0 < r) :
    (∑ t ∈ r.primeFactors.powerset, (rayProduct t:ℚ)^2) ≤ 2*(r:ℚ)^2 := by
  let f (j : ℕ) := (r:ℚ)^2 * (1/(j:ℚ)^2)
  let P := r.primeFactors.powerset
  let g (t : Finset ℕ) := r/rayProduct t
  have hsub : P.image g ⊆ Finset.Icc 1 r := by
    intro a h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    exact (ray_product_label hr hs).2.2.2
  have he : (∑ t ∈ P,(rayProduct t:ℚ)^2) = ∑ j ∈ P.image g,f j := by
    rw [Finset.sum_image (ray_quotient_inj hr)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := ray_product_label hr ht
    have hp : (0:ℚ) < g t := by exact_mod_cast (Finset.mem_Icc.mp h.2.2.2).1
    have hmul : (g t:ℚ)*(rayProduct t:ℚ)=r := by exact_mod_cast Nat.div_mul_cancel h.1
    change _ = (r:ℚ)^2 * (1/(g t:ℚ)^2)
    rw [← hmul]
    field_simp
  rw [he]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=f) (by intros; unfold f; positivity)).trans
  unfold f
  rw [← Finset.mul_sum,mul_comm (2:ℚ)]
  exact mul_le_mul_of_nonneg_left ((taper_reciprocal_squares hr).trans
    (sub_le_self _ (by positivity))) (sq_nonneg _)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
