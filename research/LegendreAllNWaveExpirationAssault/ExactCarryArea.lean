import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

def extraCell (H j t : ℕ) := if j ≤ t%j+H%j then 1 else 0

theorem extraCell_cycle (H j t : ℕ) : extraCell H j (t+j) = extraCell H j t := by
  simp [extraCell]

theorem extraCell_period {j : ℕ} (hj : 0 < j) (H : ℕ) :
    windowSum (extraCell H j) 0 j = H%j := by
  have h : ((range j).filter fun i => j ≤ (0+i)%j+H%j) = Ico (j-H%j) j := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico,zero_add]
    constructor
    · rintro ⟨hi,ht⟩
      rw [Nat.mod_eq_of_lt hi] at ht
      exact ⟨Nat.sub_le_iff_le_add.mpr ht,hi⟩
    rintro ⟨ht,hi⟩
    rw [Nat.mod_eq_of_lt hi]
    exact ⟨hi,Nat.sub_le_iff_le_add.mp ht⟩
  unfold windowSum extraCell
  rw [sum_boole,h,Nat.card_Ico,Nat.sub_sub_self (Nat.mod_lt H hj).le,Nat.cast_id]

theorem extraCell_cap (H j a m : ℕ) :
    windowSum (extraCell H j) a m ≤ m := by
  have hh : (∑ _i ∈ range m,(1:ℕ)) = m := by simp
  apply le_trans _ hh.le
  unfold windowSum extraCell
  exact sum_le_sum fun i _ => by split <;> norm_num

theorem carry_corners {j : ℕ} (hj : 0 < j) (H a m : ℕ) :
    let r := m%j
    let u := windowSum (extraCell H j) a r
    u ≤ r ∧ u ≤ H%j ∧ r-u ≤ j-H%j := by
  intro r u
  have h := windowSum_periodic_period _ j (extraCell_cycle H j) a
  rw [extraCell_period hj] at h
  have hr : r ≤ j := (Nat.mod_lt _ hj).le
  have ht := windowSum_add (extraCell H j) a r (j-r)
  rw [Nat.add_sub_of_le hr,h] at ht
  have hu : u ≤ r := extraCell_cap _ _ _ _
  unfold u at *
  have hi := extraCell_cap H j (a+r) (j-r)
  refine ⟨hu,by linarith,?_⟩
  apply (Nat.le_sub_iff_add_le (Nat.mod_lt H hj).le).mpr
  linarith only [ht,hi,Nat.sub_add_cancel hu,Nat.sub_add_cancel hr]

theorem carry_rectangle {u r d j : ℕ} (ha : u ≤ r) (hb : u ≤ d) :
    4*(j*u) ≤ j*j+4*(r*d) := by
  have he : (4:ℤ)*(j:ℤ)*u ≤ (j:ℤ)*j+4*(u:ℤ)*u := by
    linarith only [sq_nonneg ((j:ℤ)-2*u)]
  rw [mul_assoc,mul_assoc (4:ℤ)] at he
  have hv : 4*(j*u) ≤ j*j+4*(u*u) := by exact_mod_cast he
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)) _)

def phaseArea (a H m j : ℕ) := m*(H/j)+windowSum (extraCell H j) a m

theorem phase_area_tail {j : ℕ} (hj : 0 < j) (H a m : ℕ) :
    phaseArea a H m j = m*(H/j)+(m/j)*(H%j)+windowSum (extraCell H j) a (m%j) := by
  have hv := anchored_prefix_tail_bisection_sum _ a 0 j (m/j) (m%j) (extraCell_cycle H j)
  rw [zero_add,add_zero,mul_comm (m/j),Nat.div_add_mod,extraCell_period hj] at hv
  have hz : windowSum (extraCell H j) a 0 = 0 := by simp [windowSum]
  rw [phaseArea,hv,hz,zero_add,add_assoc]

/-- The signed discrepancy of the integer grid is at most j/4 per
cofactor, regardless of the position or number of full periods. -/
theorem phase_area_residual {j : ℕ} (hj : 0 < j) (H a m : ℕ) :
    4*|((j:ℤ)*phaseArea a H m j - (m:ℤ)*H)| ≤ (j:ℤ)*j := by
  let u := windowSum (extraCell H j) a (m%j)
  obtain ⟨hu,hv,hw⟩ := carry_corners hj H a m
  have h1 : 4*(j*u) ≤ j*j+4*(m%j*(H%j)) := carry_rectangle hu hv
  have h2 : 4*(j*(m%j-u)) ≤ j*j+4*(m%j*(j-H%j)) :=
    carry_rectangle (Nat.sub_le _ _) hw
  have hm : j*phaseArea a H m j + m%j*(H%j) = m*H+j*u := by
    rw [phase_area_tail hj]
    have h := Nat.div_add_mod m j
    have h' := Nat.div_add_mod H j
    unfold u
    linarith only [congrArg (fun b => b*(H%j)) h,congrArg (fun b => m*b) h']
  have ht : 4*(m%j*(H%j)) ≤ j*j+4*(j*u) := by
    linarith only [h2,congrArg (fun b => j*b) (Nat.sub_add_cancel hu),
      congrArg (fun b => (m%j)*b) (Nat.sub_add_cancel (Nat.mod_lt H hj).le)]
  rcases le_total ((j:ℤ)*phaseArea a H m j) ((m:ℤ)*H) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [ht,hm]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h1,hm]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
