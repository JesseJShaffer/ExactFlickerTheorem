module

public import QuadPrimeRay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def quadPlainRay (h q x : ℕ) : ℚ :=
  (1/((h.factorial:ℚ)*h))*liftedTaper h h.factorial q x

theorem quad_plain_price {h q N : ℕ} (hh : 2 ≤ h) (hq : 0 < q) (hn : 64*(q*h) ≤ N)
    (L : ℕ) : phaseTriangle L N (quadPlainRay h q) ≤ 1001/1000*(N:ℚ)^2 := by
  let B := h.factorial
  have hb' : 0 < (B:ℚ) := by exact_mod_cast Nat.factorial_pos h
  have hh' : 0 < h := by linarith
  have he := lifted_triangle_error hh hq L N B
  have hu := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℚ)≤864)).trans he
  have hv : (64:ℚ)*((q:ℚ)*h) ≤ N := by exact_mod_cast hn
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 2)
    (show (0:ℚ)≤B*(29*(h:ℚ)+468) by positivity)
  have ht : phaseTriangle L N (quadPlainRay h q) =
      (1/((B:ℚ)*h))*phaseTriangle L N (liftedTaper h B q) := by
    simp only [phaseTriangle,quadPlainRay,B,Finset.mul_sum]
  rw [ht,one_div,inv_mul_le_iff₀ (by positivity : (0:ℚ)<B*h)]
  linarith only [hu,hb,show (0:ℚ)≤B*(N:ℚ)^2 by positivity,
    show (0:ℚ)≤B*h*(N:ℚ)^2 by positivity]

theorem quad_lower_price {h q N : ℕ} (hh : 16 ≤ h) (hq : 0 < q) (hn : 64*(q*h) ≤ N)
    (L : ℕ) : (31/16*(slotH h-1)-13)*(N:ℚ)^2 ≤ phaseTriangle L N (quadRay h q) := by
  have hv : (64:ℚ)*((q:ℚ)*h) ≤ N := by exact_mod_cast hn
  have hb := pow_le_pow_left₀ (by positivity) hv 2
  have he := (abs_le.mp (quad_triangle_error (h:=h) hq L N)).1
  linarith only [hb,he,mul_le_mul_of_nonneg_right (quad_mean_lower hh) (sq_nonneg (N:ℚ)),
    sq_nonneg (N:ℚ)]

def quadMirror (h q x : ℕ) : ℚ :=
  2*(slotH h-1)*quadPlainRay h q x - quadRay h q x - 1/3*quadSmallRay h q x

theorem quad_mirror_bill {h q N : ℕ} (hh : 16 ≤ h) (hq : 0 < q) (hn : 64*(q*h) ≤ N)
    (hm : 63 ≤ slotH h-1) (L : ℕ) : phaseTriangle L N (quadMirror h q) ≤ 0 := by
  have he : phaseTriangle L N (quadMirror h q) =
      2*(slotH h-1)*phaseTriangle L N (quadPlainRay h q) - phaseTriangle L N (quadRay h q)
        - 1/3*phaseTriangle L N (quadSmallRay h q) := by
    simp only [phaseTriangle,quadMirror,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (quad_plain_price (by linarith : 2 ≤ h) hq hn L)
    (by linarith only [hm] : 0 ≤ 2*(slotH h-1))
  have h2 := quad_lower_price hh hq hn L
  have h3 := quad_small_price hq (show 0<h by linarith) hn L
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hm (sq_nonneg (N:ℚ)),sq_nonneg (N:ℚ)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
