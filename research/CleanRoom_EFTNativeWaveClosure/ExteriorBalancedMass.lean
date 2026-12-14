module

public import ExteriorHarmonicCredit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The upper endpoint of the cofactor window in the physical clip. -/
def dyadicWindowEnd (N B R : ℕ) : ℕ := min N (B/(R+1))

theorem dyadic_balanced_size {N B R Z h : ℕ} (hn : 1 ≤ N) (hb : N*N ≤ B)
    (hz : Z^18 ≤ N) (hr : 1 ≤ R) (hr' : R^18 ≤ N^19)
    (hh : (192*h)^9 ≤ N^7) :
    96*h*Z^3 ≤ dyadicWindowEnd N B R := by
  have hp : 192*h*Z^3*R ≤ N*N := by
    have he : (192*h*Z^3*R)^18 ≤ (N*N)^18 := calc
      _ = ((192*h)^9)^2 * (Z^18)^3 * R^18 := by ring
      _ ≤ (N^7)^2 * N^3 * N^19 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hh 2) (Nat.pow_le_pow_left hz 3)) hr'
      _ = _ := by ring
    exact le_of_not_gt fun ht => he.not_gt (Nat.pow_lt_pow_left ht (by norm_num))
  have hM : 96*h*Z^3 ≤ N := by
    have he : (192*h*Z^3)^18 ≤ N^18 := calc
      _ = ((192*h)^9)^2 * (Z^18)^3 := by ring
      _ ≤ (N^7)^2 * N^3 := Nat.mul_le_mul
        (Nat.pow_le_pow_left hh 2) (Nat.pow_le_pow_left hz 3)
      _ = N^17 := by ring
      _ ≤ N^18 := Nat.pow_le_pow_right hn (by norm_num)
    have hg : 192*h*Z^3 ≤ N :=
      le_of_not_gt fun ht => he.not_gt (Nat.pow_lt_pow_left ht (by norm_num))
    nlinarith
  refine le_min hM ((Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr ?_)
  calc
    _ ≤ 96*h*Z^3*(2*R) := Nat.mul_le_mul_left _ (by linarith)
    _ = 192*h*Z^3*R := by ring
    _ ≤ B := hp.trans hb

/-- A two-sided rational estimate. The index h may grow with N. -/
theorem dyadic_balanced_mass {N B R Z h : ℕ} (hn : 1 ≤ N) (hb : N*N ≤ B)
    (hz : 1 ≤ Z) (hz' : Z^18 ≤ N) (hr : 1 ≤ R) (hr' : R^18 ≤ N^19)
    (hh : 1 ≤ h) (hh' : (192*h)^9 ≤ N^7) :
    |1 - ∑ v ∈ Finset.Ioc Z (dyadicWindowEnd N B R), dyadicWeight Z 1 v * (1 / (v:ℚ))|
        ≤ 1/(2*h:ℚ) := by
  have hm := dyadic_balanced_size hn hb hz' hr hr' hh'
  have hm' : 6*h*Z^2*(16*Z) ≤ dyadicWindowEnd N B R := by
    rw [show 6*h*Z^2*(16*Z) = 96*h*Z^3 by ring]
    exact hm
  refine (dyadic_harmonic_credit hz (by positivity : 0 < 6*h*Z^2) hm').trans ?_
  have hk : dyadicStep Z 1 ≤ Z := by
    unfold dyadicStep
    rw [Nat.div_one]
    exact Nat.log_lt_self 2 (Nat.ne_of_gt hz)
  have h1 : (dyadicStep Z 1:ℚ) ≤ Z := by exact_mod_cast hk
  have h2 : (1:ℚ) ≤ Z := by exact_mod_cast hz
  push_cast
  field_simp
  linarith

theorem dyadic_balanced_from_1024 {N B R Z : ℕ} (hn : 1024 ≤ N) (hb : N*N ≤ B)
    (hz : 1 ≤ Z) (hz' : Z^18 ≤ N) (hr : 1 ≤ R) (hr' : R^18 ≤ N^19) :
    1/2 ≤ ∑ v ∈ Finset.Ioc Z (dyadicWindowEnd N B R), dyadicWeight Z 1 v * (1 / (v:ℚ)) := by
  have hh : (192*1)^9 ≤ N^7 :=
    le_trans (by norm_num : (192*1:ℕ)^9 ≤ 1024^7) (Nat.pow_le_pow_left hn 7)
  have h := (abs_le.mp (dyadic_balanced_mass (by linarith) hb hz hz' hr hr' le_rfl hh)).2
  norm_num at h ⊢
  linarith


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

