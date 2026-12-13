module

public import ExteriorJumpSupport

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def movingReference (V : ℕ → ℕ) (i v : ℕ) : ℚ := if v ≤ V i then 1/(v:ℚ) else 0

private theorem clipped_reference_ray {N V : ℕ} (hv : V ≤ N) :
    rayTransform N (fun v => if v ≤ V then 1/(v:ℚ) else 0) =
    rayTransform V (fun v => 1/(v:ℚ)) := by
  funext m
  unfold rayTransform
  have hs : (Finset.Icc 1 N).filter (fun v => v ≤ V) = Finset.Icc 1 V := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hv⟩,h.2⟩⟩
  simp only [mul_ite,mul_zero,← Finset.sum_filter,hs]

private theorem clipped_reference_calibration {s Z M V : ℕ} (hs : s ≤ Z) (hm : 1 ≤ M)
    (hv : M*(16*Z) ≤ V) :
    |movingCalibration s (rayTransform V (fun v => 1/(v:ℚ)))| ≤
      (Z:ℚ)*((2*Z+1)*(1/(M:ℚ))) := by
  by_cases h : s = 0
  · simp [movingCalibration,h]
    positivity
  have hp : 1 ≤ s := Nat.pos_of_ne_zero h
  have hv1 := (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 16 hs)).trans hv
  have hV : 1 ≤ V := (Nat.mul_pos hm (Nat.mul_pos (by norm_num : 0 < 16) hp)).trans_le hv1
  have he := dyadic_projection V s 1 (fun v => 1/(v:ℚ))
  have hi : (∑ v ∈ Finset.Icc 1 V, (1 : ArithmeticFunction ℚ) v * (1/(v:ℚ))) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hV⟩)]
    · simp
    · intro v _ hne
      rw [ArithmeticFunction.one_apply_ne hne,zero_mul]
  rw [hi,show rayFirst 1 = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) by
    rw [rayFirst,one_mul]] at he
  unfold movingCalibration
  rw [← sub_eq_iff_eq_add'.mpr he]
  refine (dyadic_harmonic_credit hp hm hv1).trans ?_
  have hh : dyadicStep s 1 ≤ s := by
    rw [dyadicStep,Nat.div_one]
    exact Nat.log_lt_self 2 h
  have ha : (s:ℚ) ≤ Z := by exact_mod_cast hs
  have hb : (dyadicStep s 1:ℚ) ≤ Z := by exact_mod_cast hh.trans hs
  gcongr

/-- Each level uses its own terminal width. A common lower floor suffices
for convergence of the entire signed reference to one. -/
theorem moving_harmonic_mass {Z N M : ℕ} (V : ℕ → ℕ)
    (hz : 1 ≤ Z) (hn : Z ≤ N) (hm : 1 ≤ M)
    (hv : ∀ i < Z, M*(16*Z) ≤ V i ∧ V i ≤ N) :
    |1 - movingLongSum Z N (movingReference V)| ≤
        2*(Z:ℚ)^2*(2*Z+1)/M := by
  have hc (i : ℕ) (hi : i < Z) (v : ℕ) (h : v ∈ Finset.Icc 1 Z) :
      movingReference V i v = 1/(v:ℚ) := by
    have hx : Z ≤ V i :=
      (show Z ≤ M*(16*Z) by nlinarith [Nat.mul_le_mul_right Z hm]).trans (hv i hi).1
    rw [movingReference,ite_eq_left ((Finset.mem_Icc.mp h).2.trans hx)]
  have hp := moving_ray_projection hz hn (movingReference V) (fun v => 1/(v:ℚ)) hc
  norm_num only [Nat.cast_one,div_one] at hp
  rw [sub_eq_iff_eq_add'.mpr hp]
  let C := (Z:ℚ)*((2*Z+1)*(1/(M:ℚ)))
  have ht : (∑ _i ∈ Finset.range Z, (C+C)) = 2*(Z:ℚ)^2*(2*Z+1)/M := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold C
    ring
  unfold movingCorrection
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht.le)
  apply Finset.sum_le_sum
  intro i hi
  have h0 := Finset.mem_range.mp hi
  obtain ⟨h1,h2⟩ := hv i h0
  have he : rayTransform N (movingReference V i) =
      rayTransform (V i) (fun v => 1/(v:ℚ)) := clipped_reference_ray h2
  dsimp only
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    (clipped_reference_calibration h0 hm h1) (clipped_reference_calibration h0.le hm h1))

theorem moving_harmonic_uniform {Z N h : ℕ} (V : ℕ → ℕ)
    (hz : 1 ≤ Z) (hn : Z ≤ N) (hh : 1 ≤ h)
    (hv : ∀ i < Z, 192*h*Z^4 ≤ V i ∧ V i ≤ N) :
    |1 - movingLongSum Z N (movingReference V)| ≤ 1/(2*h:ℚ) := by
  have hm (i : ℕ) (hi : i < Z) : 12*h*Z^3*(16*Z) ≤ V i ∧ V i ≤ N := by
    rw [show 12*h*Z^3*(16*Z) = 192*h*Z^4 by ring]
    exact hv i hi
  refine (moving_harmonic_mass V hz hn (by positivity : 0 < 12*h*Z^3) hm).trans ?_
  have h1 : (1:ℚ) ≤ Z := by exact_mod_cast hz
  push_cast
  field_simp
  linarith

theorem moving_window_size {N Z B h R : ℕ} (hz : Z^20 ≤ N^3)
    (hr : 1 ≤ R) (hr' : R^140 ≤ N^159) (hn : N ≤ R) (hb : N*N ≤ B)
    (hh : (384*h)^140 ≤ N^37) :
    192*h*Z^4 ≤ dyadicWindowEnd N B R := by
  have h1 : 384*h*Z^4*R ≤ N*N := by
    have hp : (384*h*Z^4*R)^140 ≤ (N*N)^140 := calc
      _ = (384*h)^140 * (Z^20)^28 * R^140 := by ring
      _ ≤ N^37 * (N^3)^28 * N^159 := Nat.mul_le_mul
        (Nat.mul_le_mul hh (Nat.pow_le_pow_left hz 28)) hr'
      _ = _ := by ring
    exact le_of_not_gt fun hgt => hp.not_gt (Nat.pow_lt_pow_left hgt (by norm_num))
  have h2 : 192*h*Z^4*(R+1) ≤ N*N := calc
    _ ≤ 192*h*Z^4*(2*R) := Nat.mul_le_mul_left _ (by linarith)
    _ = 384*h*Z^4*R := by ring
    _ ≤ _ := h1
  refine le_min ?_ ((Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr (h2.trans hb))
  exact Nat.le_of_mul_le_mul_right (h2.trans
    (Nat.mul_le_mul_left N (hn.trans (Nat.le_succ _)))) (Nat.succ_pos R)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
