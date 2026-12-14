module

public import ExteriorFactorialRay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd)

@[expose] public section

def exteriorSix (s : ℕ) : ℤ :=
  (1-2*b_pulse_z s 2)*(1-3*b_pulse_z s 3)

def exteriorSixRay (N A B d : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ v ∈ (Finset.Icc 1 N).filter (fun u => d ∣ u),
    exteriorSix (v/d) * ∑ p ∈ gpfTerminals N v (Finset.Ioc A B), a p

private theorem pulse_as_flag {v m : ℕ} (hv : 1 ≤ v) (hm : 1 ≤ m) :
    b_pulse_z v m = if m ∣ v then 1 else 0 := by
  split
  next h => exact (b_pulse_z_eq_one_iff_dvd hv hm).mpr h
  next h => exact (b_pulse_z_eq_zero_iff_not_dvd hv hm).mpr h

theorem exterior_six_classes {s : ℕ} (hs : 1 ≤ s) :
    exteriorSix s = 1 - (if 2 ∣ s then 2 else 0) - (if 3 ∣ s then 3 else 0)
      + (if 6 ∣ s then 6 else 0) := by
  have he : 6 ∣ s ↔ 2 ∣ s ∧ 3 ∣ s := by
    have hp : Nat.Coprime 2 3 := by norm_num
    exact ⟨fun h => ⟨dvd_trans (by norm_num : 2 ∣ 6) h,dvd_trans (by norm_num : 3 ∣ 6) h⟩,
      fun h => hp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [exteriorSix,pulse_as_flag hs (by norm_num : 1 ≤ 2),
    pulse_as_flag hs (by norm_num : 1 ≤ 3)]
  by_cases h2 : 2 ∣ s <;> by_cases h3 : 3 ∣ s <;> norm_num [he,h2,h3]

theorem exterior_six_clean {v d : ℕ} (hv : 1 ≤ v)
    (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) (hdv : d ∣ v) : exteriorSix (v/d) = 1 := by
  have hd := Nat.div_dvd_of_dvd hdv
  have hp : 1 ≤ v/d := Nat.pos_of_mul_pos_left
    (show 0 < d*(v/d) by rw [Nat.mul_div_cancel' hdv]; exact hv)
  rw [exteriorSix,(b_pulse_z_eq_zero_iff_not_dvd hp (by norm_num : 1 ≤ 2)).mpr
    (fun h => h2 (dvd_trans h hd)),(b_pulse_z_eq_zero_iff_not_dvd hp (by norm_num : 1 ≤ 3)).mpr
    (fun h => h3 (dvd_trans h hd))]
  norm_num

private theorem six_point {v d : ℕ} (hv : 1 ≤ v) (hd : 0 < d) (w : ℤ) :
    (if d ∣ v then exteriorSix (v/d)*w else 0) =
      (if d ∣ v then w else 0) - 2*(if d*2 ∣ v then w else 0) -
      3*(if d*3 ∣ v then w else 0) + 6*(if d*6 ∣ v then w else 0) := by
  by_cases h : d ∣ v
  · obtain ⟨s,rfl⟩ := h
    have hs : 1 ≤ s := Nat.pos_of_mul_pos_left hv
    simp only [Nat.mul_div_cancel_left s hd,exterior_six_classes hs,dvd_mul_right,
      ite_true,Nat.mul_dvd_mul_iff_left hd]
    split_ifs <;> ring
  · have hn (k : ℕ) : ¬ d*k ∣ v := fun e => h (dvd_trans (dvd_mul_right d k) e)
    simp [h,hn]

theorem exterior_six_transfer (N A B : ℕ) {d : ℕ} (hd : 0 < d) (a : ℕ → ℤ) :
    exteriorSixRay N A B d a =
      exteriorRay N A B d a - 2*exteriorRay N A B (d*2) a -
      3*exteriorRay N A B (d*3) a + 6*exteriorRay N A B (d*6) a := by
  simp only [exteriorSixRay,exteriorRay,Finset.sum_filter,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.mul_sum]
  exact six_point (Finset.mem_Icc.mp hv).1 hd _

/-- Two independent additive shifts cancel before the absolute value.
Each error here is in the original column units. -/
theorem exterior_six_affine (C u v r s t w : ℚ) :
    (C+r) - 2*((C-u)/2+s) - 3*((C-v)/3+t) + 6*((C-u-v)/6+w) =
    r - 2*s - 3*t + 6*w := by ring

/-- The first two losses come from a long unweighted factor.
The remaining three come from shifting the shorter factor with
length one quarter of the product exponent. -/
theorem exterior_shift_reserve {m a b : ℚ} (hm : m ≤ 1) (ha : a < 1/8)
    (hb : b ≤ m/2) :
    let t := m+a-1
    t+1/2-3*m/4 < 0 ∧ t-(2-m-a)/2 < 0 ∧
    t-m/8 < 0 ∧ t+(1+m/4+b)/4-(m+a)/2 < 0 ∧
    t+(b-(2-m-a)-m/4)/4 < 0 := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
