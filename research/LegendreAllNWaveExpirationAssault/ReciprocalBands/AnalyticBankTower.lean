import AnalyticSignedHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

noncomputable section
variable {B b p : ℕ} {a : ℝ}

/-- Positive addresses reconstructible using exactly the permitted prime bank. -/
def towerCells (B b : ℕ) := (Icc 1 B).filter fun m => m.primeFactors ⊆ pulseBank b

def towerMass (B b : ℕ) (a : ℝ) :=
  ∑ m ∈ towerCells B b, max (a-Real.log m) 0 / m

def towerPrice (b : ℕ) := ∑ p ∈ pulseBank b, Real.log p / (p-1:ℝ)

theorem tower_one (h : 0 < B) (b : ℕ) (a : ℝ) : a ≤ towerMass B b a := by
  have hm : 1 ∈ towerCells B b := by simp [towerCells,show 1 ≤ B from h]
  have ht := single_le_sum (f := fun m : ℕ => max (a-Real.log m) 0 / (m:ℝ))
    (fun m _ => div_nonneg (le_max_right ..) (by positivity)) hm
  exact le_trans (le_max_left a 0) (by simpa [towerMass] using ht)

/-- Either a source is absent or peel its first copy and retain every deeper rung. -/
theorem tower_lift (hp : (b+1).Prime) (B : ℕ) (a : ℝ) :
    towerMass B b a + towerMass (B/(b+1)) (b+1) (a-Real.log (b+1:ℕ)) / (b+1:ℕ) ≤
      towerMass B (b+1) a := by
  let p := b+1
  have he : pulseBank (b+1) = insert p (pulseBank b) := by
    rw [head_step, ite_eq_left hp]
  have hn : p ∉ pulseBank b := fun h =>
    (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  let S := towerCells B b
  let T := towerCells (B/p) p
  let f (m : ℕ) := p*m
  have hm (m : ℕ) (h : m ∈ T) : (f m).primeFactors = insert p m.primeFactors := by
    have h1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp h).1).1
    rw [show f m = p*m from rfl,Nat.primeFactors_mul hp.pos.ne' (Nat.ne_of_gt h1),
      hp.primeFactors,singleton_union]
  have hd : Disjoint S (T.image f) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨m,h,rfl⟩ := mem_image.mp hx'
    exact hn ((mem_filter.mp hx).2 (by rw [hm m h]; exact mem_insert_self ..))
  have hs : S ∪ T.image f ⊆ towerCells B p := by
    intro m hm'
    rcases mem_union.mp hm' with h | h
    · have hc := mem_filter.mp h
      exact mem_filter.mpr ⟨hc.1,hc.2.trans (he.symm ▸ subset_insert _ _)⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hi,ht⟩ := mem_filter.mp hu
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos h1,?_⟩,?_⟩
    · exact (Nat.mul_comm p u).le.trans ((Nat.le_div_iff_mul_le hp.pos).mp h2)
    · rw [hm u hu]
      exact insert_subset (he.symm ▸ mem_insert_self ..) ht
  have hi : Set.InjOn f T := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hv := sum_le_sum_of_subset_of_nonneg hs
    (f := fun m : ℕ => max (a-Real.log m) 0 / (m:ℝ))
    (fun _ _ _ => div_nonneg (le_max_right ..) (by positivity))
  rw [sum_union hd,sum_image hi] at hv
  refine le_trans (le_of_eq ?_) hv
  unfold towerMass
  rw [div_eq_mul_inv,sum_mul]
  congr 1
  apply sum_congr rfl
  intro m hm'
  have h1 : 0 < m := (mem_Icc.mp (mem_filter.mp hm').1).1
  have hp' : 0 < p := hp.pos
  change max (a-Real.log p-Real.log m) 0 / (m:ℝ) * (p:ℝ)⁻¹ =
    max (a-Real.log (p*m:ℕ)) 0 / ↑(p*m:ℕ)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),sub_sub]
  ring

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
