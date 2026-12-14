module

public import TaperedLaneBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


def laneMain (W h B : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 h,taperedWeight h B r * rayMain W r

def laneLoss (W h B : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 h,taperedWeight h B r * rayLoss W r

def laneFloor (W h B : ℕ) : ℚ := laneMain W h B * (h:ℚ)^2 - laneLoss W h B

theorem lane_triangle_error {A W : ℕ} (hw : 0 < W) (ha : A.Coprime W) (h B : ℕ) :
    |laneTriangle A W h (taperedShadow h B) - laneMain W h B * (h:ℚ)^2| ≤ laneLoss W h B := by
  change |phaseTriangle 0 h (fun z => ∑ r ∈ Finset.Icc 1 h, taperedWeight h B r *
    (fun z => placedRay r (A+W*z)) z) - _| ≤ _
  rw [triangle_exchange,laneMain,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun r hr => ?_
  have ht := (tapered_weight_bounds B hr).1
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (lane_ray_bound hw (Finset.mem_Icc.mp hr).1 ha h) ht

theorem lane_main_at_least {h : ℕ} (hh : 1 ≤ h) (W B : ℕ) :
    (B:ℚ)*(h-1:ℚ) ≤ laneMain W h B := by
  have h1 : 1 ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨le_rfl,hh⟩
  have hz : ∀ r ∈ Finset.Icc 1 h, 0 ≤ taperedWeight h B r * rayMain W r := by
    intro r hr
    apply mul_nonneg (tapered_weight_bounds B hr).1
    unfold rayMain
    split <;> norm_num
  simpa [tapered_weight_first,rayMain,freeRayLabels,laneMain] using
    Finset.single_le_sum hz h1

theorem lane_loss_cap (W h B : ℕ) :
    laneLoss W h B ≤ (B:ℚ)*h*((h:ℚ)^2-1)/12 := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 h, (B:ℚ)/2 * ((r:ℚ)*(h-r:ℚ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨ha,hb⟩ := tapered_weight_bounds B hr
      have hg : rayLoss W r ≤ (r:ℚ)^2/2 := by
        unfold rayLoss
        split
        · positivity
        · exact le_rfl
      refine (mul_le_mul_of_nonneg_left hg ha).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg r : (0:ℚ) ≤ r)]
    _ = _ := by rw [← Finset.mul_sum,taper_total_cost]; ring

theorem lane_floor_ge {h : ℕ} (hh : 1 ≤ h) (W B : ℕ) :
    taperedFloor h B ≤ laneFloor W h B := by
  unfold taperedFloor laneFloor
  linarith only [mul_le_mul_of_nonneg_right (lane_main_at_least hh W B) (sq_nonneg (h:ℚ)),
    lane_loss_cap W h B]

theorem lane_supply_floor {A W : ℕ} (hw : 0 < W) (ha : A.Coprime W) (h B : ℕ) :
    laneFloor W h B ≤ laneTriangle A W h (taperedShadow h B) := by
  unfold laneFloor
  linarith only [(abs_le.mp (lane_triangle_error hw ha h B)).1]

theorem lane_supply_positive {A W h B : ℕ} (hw : 0 < W) (ha : A.Coprime W)
    (hh : 2 ≤ h) (hb : 0 < B) :
    0 < laneTriangle A W h (taperedShadow h B) :=
  (tapered_floor_positive hh hb).trans_le
    ((lane_floor_ge (by linarith : 1 ≤ h) W B).trans (lane_supply_floor hw ha h B))

theorem lane_freeze_exact {A W h : ℕ} (hw : 0 < W) (ha : A.Coprime W)
    (hf : ∀ p, Nat.Prime p → p < h → p ∣ W) (B : ℕ) :
    laneTriangle A W h (taperedShadow h B) = laneFloor W h B := by
  have hz : laneLoss W h B = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hr
    rcases hu.eq_or_lt with he|he
    · subst r
      simp [taperedWeight,Nat.mul_div_cancel _ hp]
    have ht : freeRayLabels W r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hg
      obtain ⟨hh,hd⟩ := Finset.mem_filter.mp hg
      have hpr := (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hp)).mp hh
      exact hd (hf p hpr.1 ((Nat.le_of_dvd hp hpr.2).trans_lt he))
    simp [rayLoss,ht]
  have hs := lane_triangle_error hw ha h B
  rw [hz,abs_nonpos_iff,sub_eq_zero] at hs
  rw [laneFloor,hz,sub_zero,hs]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
