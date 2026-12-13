module

public import ExteriorSixTransfer
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A lower binary tick at precision K. The projection itself works
for any rational assignment on the multiplier alphabet. -/
def exteriorSlope (K j : ℕ) : ℚ := (Nat.log 2 (j^K) : ℚ) / K

def rayBit (v d : ℕ) : ℚ := if d ∣ v then 1 else 0

def rayTranslate (B : ℕ) (l F : ℕ → ℚ) (d : ℕ) : ℚ :=
  let J := B/d
  F d - (J : ℚ)⁻¹ * ∑ j ∈ Finset.Ioc J (2*J),
    (j : ℚ)*((1+l j)*F (d*j) - 2*l j*F (d*j*2))

def rayTransform (N : ℕ) (R : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ v ∈ Finset.Icc 1 N, rayBit v d * R v

def rayFirst (g : ArithmeticFunction ℚ) : ArithmeticFunction ℚ :=
  g * (ArithmeticFunction.moebius : ArithmeticFunction ℚ)

def rayRemainder (B : ℕ) (l : ℕ → ℚ) (g : ArithmeticFunction ℚ) (v : ℕ) : ℚ :=
  g v - ∑ d ∈ Finset.Icc 1 B, rayFirst g d * rayTranslate B l (rayBit v) d

theorem ray_translate_range {B d j : ℕ} (hd : 0 < d)
    (hj : j ∈ Finset.Ioc (B/d) (2*(B/d))) :
    B < d*j ∧ d*j ≤ d*j*2 ∧ d*j*2 ≤ 4*B := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hj
  have hl := (Nat.div_lt_iff_lt_mul hd).mp h1
  have hu := Nat.mul_le_mul_left d h2
  have he := Nat.mul_div_le B d
  refine ⟨by simpa [mul_comm] using hl,by linarith,?_⟩
  linarith

theorem ray_translate_small {v B d : ℕ} (l : ℕ → ℚ) (hv : 1 ≤ v) (hB : v ≤ B)
    (hd : 0 < d) : rayTranslate B l (rayBit v) d = rayBit v d := by
  unfold rayTranslate
  dsimp only
  have he : ∀ j ∈ Finset.Ioc (B/d) (2*(B/d)), (j : ℚ)*
      ((1+l j)*rayBit v (d*j) - 2*l j*rayBit v (d*j*2)) = 0 := by
    intro j hj
    obtain ⟨hl,hm,_⟩ := ray_translate_range hd hj
    have h1 : ¬ d*j ∣ v := fun ha => hl.not_ge ((Nat.le_of_dvd hv ha).trans hB)
    have h2 : ¬ d*j*2 ∣ v := fun ha => hl.not_ge (hm.trans ((Nat.le_of_dvd hv ha).trans hB))
    simp [rayBit,h1,h2]
  rw [Finset.sum_eq_zero he,mul_zero,sub_zero]

theorem ray_first_recovers (g : ArithmeticFunction ℚ) {v B : ℕ} (hv : 1 ≤ v) (hB : v ≤ B) :
    (∑ d ∈ Finset.Icc 1 B, rayFirst g d * rayBit v d) = g v := by
  have hs : ((Finset.Icc 1 B).filter fun d => d ∣ v) = v.divisors := by
    ext d
    rw [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hv⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hv,
      (Nat.le_of_dvd hv h.1).trans hB⟩,h.1⟩⟩
  simp only [rayBit,mul_ite,mul_one,mul_zero,← Finset.sum_filter,hs]
  have h : rayFirst g * (ArithmeticFunction.zeta : ArithmeticFunction ℚ) = g := by
    rw [rayFirst,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,mul_one]
  rw [← ArithmeticFunction.coe_mul_zeta_apply,h]

/-- Includes the unit cofactor, hence also a price supported only at one. -/
theorem ray_remainder_zero {v B : ℕ} (l : ℕ → ℚ) (g : ArithmeticFunction ℚ)
    (hv : 1 ≤ v) (hB : v ≤ B) : rayRemainder B l g v = 0 := by
  apply sub_eq_zero.mpr
  exact (ray_first_recovers g hv hB).symm.trans (Finset.sum_congr rfl fun d hd => by
    rw [ray_translate_small l hv hB (Finset.mem_Icc.mp hd).1])

theorem ray_transpose (N B d : ℕ) (l R : ℕ → ℚ) :
    (∑ v ∈ Finset.Icc 1 N, rayTranslate B l (rayBit v) d * R v) =
    rayTranslate B l (rayTransform N R) d := by
  simp only [rayTranslate,sub_mul,Finset.sum_sub_distrib,mul_assoc,
    Finset.sum_mul,← Finset.mul_sum]
  unfold rayTransform
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]

/-- Exact relocation of a finite cofactor functional. All residual
charges have cofactor strictly larger than B. -/
theorem exterior_short_projection (N B : ℕ) (l R : ℕ → ℚ) (g : ArithmeticFunction ℚ) :
    (∑ v ∈ Finset.Icc 1 N, g v * R v) =
      (∑ v ∈ Finset.Ioc B N, rayRemainder B l g v * R v) +
      ∑ d ∈ Finset.Icc 1 B, rayFirst g d * rayTranslate B l (rayTransform N R) d := by
  have he : (∑ v ∈ Finset.Ioc B N, rayRemainder B l g v * R v) =
      ∑ v ∈ Finset.Icc 1 N, rayRemainder B l g v * R v := by
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hv).1,
        (Finset.mem_Ioc.mp hv).2⟩
    · intro v hv hh
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hv
      have h : v ≤ B := le_of_not_gt fun ht => hh (Finset.mem_Ioc.mpr ⟨ht,hb⟩)
      rw [ray_remainder_zero l g ha h,zero_mul]
  rw [he]
  simp only [rayRemainder,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 B)]
  simp_rw [← Finset.mul_sum,ray_transpose]
  exact (sub_add_cancel _ _).symm

theorem ray_affine_shift (C s h : ℚ) {j : ℚ} (hj : 0 < j) :
    C - j*((1+h)*((C-s)/j) - 2*h*((C-s-1)/(j*2))) = s-h := by
  field_simp
  ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
