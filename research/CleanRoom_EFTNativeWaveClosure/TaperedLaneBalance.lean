module

public import TaperedLanePulse

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

def rayMain (W r : ℕ) : ℚ := if freeRayLabels W r = ∅ then 1 else 0
def rayLoss (W r : ℕ) : ℚ := if freeRayLabels W r = ∅ then 0 else (r:ℚ)^2/2

theorem lane_ray_frozen {A W r : ℕ} (hw : 0 < W) (hr : 0 < r) (ha : A.Coprime W)
    (hf : freeRayLabels W r = ∅) {z : ℕ} (hz : 0 < z) :
    placedRay r (A+W*z) = 1 := by
  rw [lane_collapse hr hw ha hz,hf]
  have hp := placed_ray_unit (A+W*z) (by linarith [Nat.mul_pos hw hz])
  simpa only [placedRay,Nat.primeFactors_one] using hp

theorem lane_ray_bound {A W r : ℕ} (hw : 0 < W) (hr : 0 < r)
    (ha : A.Coprime W) (h : ℕ) :
    |laneTriangle A W h (placedRay r) - rayMain W r*(h:ℚ)^2| ≤ rayLoss W r := by
  by_cases hf : freeRayLabels W r = ∅
  · have he : laneTriangle A W h (placedRay r) = (h:ℚ)^2 := by
      unfold laneTriangle phaseTriangle
      simp_rw [lane_ray_frozen hw hr ha hf (Nat.succ_pos _)]
      simp [pow_two]
    simp [he,rayMain,rayLoss,hf]
  have sub : (freeRayLabels W r).powerset ⊆ r.primeFactors.powerset :=
    fun _ ht => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans (Finset.filter_subset _ _))
  let T := (freeRayLabels W r).powerset
  let s (t : Finset ℕ) := (-1:ℚ)^t.card
  let P (t : Finset ℕ) (z : ℕ) :=
    (rayProduct t:ℚ)*↑(bPulse (rayProduct t) (A+W*z) 0)
  have he : laneTriangle A W h (placedRay r) =
      phaseTriangle 0 h (fun z => ∑ t ∈ T,s t*P t z) := by
    unfold laneTriangle phaseTriangle
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact lane_collapse hr hw ha (Nat.succ_pos _)
  have hmean : (∑ t ∈ T,s t*(h:ℚ)^2) = rayMain W r*(h:ℚ)^2 := by
    rw [rayMain,ite_eq_right hf,zero_mul]
    exact shadow_constant_zero (Finset.nonempty_iff_ne_empty.mpr hf) _
  rw [he,triangle_exchange,← hmean,← Finset.sum_sub_distrib,rayLoss,ite_eq_right hf]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t ∈ T, (rayProduct t:ℚ)^2/4 := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← mul_sub,abs_mul]
      have hs : |s t| = 1 := by simp [s,abs_pow]
      rw [hs,one_mul]
      have hb : W.Coprime (rayProduct t) := by
        rw [rayProduct,Nat.coprime_prod_right_iff]
        intro p hp
        have hpr := (ray_product_label hr (sub ht)).2.2.1 _ hp
        exact (hpr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp
          (Finset.mem_powerset.mp ht hp)).2).symm
      exact lane_triangle_pulse_bound (ray_product_label hr (sub ht)).2.1 hw hb A h
    _ ≤ (r:ℚ)^2/2 := by
      have h1 : (∑ t ∈ T, (rayProduct t:ℚ)^2) ≤ 2*(r:ℚ)^2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans (ray_square_mass hr)
      rw [← Finset.sum_div]
      linarith only [h1]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
