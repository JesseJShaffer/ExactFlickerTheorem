module

public import ExteriorHarmonicStrip

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

theorem ray_reciprocal_mass (V : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    rayTransform V (fun v => 1 / (v:ℚ)) d = reciprocalMass (V/d) / d := by
  simp only [rayTransform,rayBit,ite_mul,one_mul,zero_mul,← Finset.sum_filter,
    reciprocalMass,Finset.sum_div]
  apply Finset.sum_bij (fun v _ => v/d)
  · intro v hv
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hv
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Ioc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
      simpa using Nat.le_of_dvd hl hy),Nat.div_le_div_right hr⟩
  · intro v hv w hw he
    exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hv).2).symm.trans
      ((congrArg (d*·) he).trans (Nat.mul_div_cancel' (Finset.mem_filter.mp hw).2))
  · intro t ht
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp ht
    exact ⟨t*d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hl hd,(Nat.le_div_iff_mul_le hd).mp hr⟩,dvd_mul_left d t⟩,
      Nat.mul_div_cancel t hd⟩
  · intro v hv
    rw [← div_mul_eq_div_div, ← Nat.cast_mul, Nat.div_mul_cancel (Finset.mem_filter.mp hv).2]

private theorem level_error (i : ℕ) (F : ℕ → ℚ) (E : ℚ)
    (he : ∀ t < 2^i, |F (2^i+t)| ≤ E) : |dyadicAverage i F| ≤ E := by
  rw [dyadicAverage,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℚ)^i)⁻¹)]
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.range (2^i)) (fun t ht => he t (Finset.mem_range.mp ht)))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℚ)^i)⁻¹)).trans ?_
  rw [inv_mul_cancel_left₀ (by positivity)]

private theorem box_error (i j : ℕ) (F : ℕ → ℚ) (E : ℚ)
    (he : ∀ a < 2^i, ∀ b < 2^j,
      |F ((2^i+a)*(2^j+b)) - (F (2^i+a) + F (2^j+b) - F 1)| ≤ E) :
    |dyadicBox i j F - (dyadicAverage i F + dyadicAverage j F - F 1)| ≤ E := by
  let D (a b : ℕ) := F (a*b) - (F a - (F 1 - F b))
  have h (a : ℕ) : dyadicAverage j (D a) =
      dyadicAverage j (fun b => F (a*b)) - (F a - (F 1 - dyadicAverage j F)) := by
    unfold D
    rw [dyadic_difference _ (fun b => F (a*b)) (fun b => F a - (F 1 - F b)),
      dyadic_difference _ (fun _ => F a) (fun b => F 1 - F b),
      dyadic_difference _ (fun _ => F 1) F,dyadic_constant,dyadic_constant]
  have ht := level_error i (fun a => dyadicAverage j (D a)) E (by
    intro a ha
    apply level_error
    intro b hb
    unfold D
    rw [show F (2^i+a) - (F 1 - F (2^j+b)) = F (2^i+a)+F (2^j+b)-F 1 by ring]
    exact he a ha b hb)
  simp_rw [h] at ht
  rw [dyadic_difference i (fun a => dyadicAverage j (fun b => F (a*b)))
    (fun a => F a - (F 1 - dyadicAverage j F)),
    dyadic_difference i F (fun _ => F 1 - dyadicAverage j F),dyadic_constant] at ht
  rw [dyadicBox,show dyadicAverage i F + dyadicAverage j F - F 1 =
    dyadicAverage i F - (F 1 - dyadicAverage j F) by ring]
  exact ht

private theorem adjacent_error (K : ℕ) (F : ℕ → ℚ) (E : ℚ)
    (he : ∀ i j : ℕ, K ≤ i+j → i+j ≤ K+1 →
      |dyadicBox i j F - (dyadicAverage i F + dyadicAverage j F - F 1)| ≤ E) :
    |F 1 - dyadicAdjacent K F| ≤ (2*K+1 : ℚ)*E := by
  let G := fun i => dyadicAverage i F
  have hz : G 0 = F 1 := by simp [G,dyadicAverage]
  have h0 := he K 0 (by simp) (by simp)
  change |dyadicBox K 0 F - (G K + G 0 - F 1)| ≤ E at h0
  rw [hz,add_sub_cancel_right] at h0
  let T (i : ℕ) := dyadicBox i (K-i) F - dyadicBox (i+1) (K-i) F
  have h1 (i : ℕ) (hi : i ∈ Finset.range K) : |G i - G (i+1) - T i| ≤ 2*E := by
    have hi' := Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hx := abs_le.mp (he i (K-i) (by linarith) (by linarith))
    have hy := abs_le.mp (he (i+1) (K-i) (by linarith) (by linarith))
    dsimp only [G,T]
    rw [abs_le]
    constructor <;> linarith
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub',hz,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at ht
  change |F 1 - (dyadicBox K 0 F + ∑ i ∈ Finset.range K, T i)| ≤ _
  have hx := abs_le.mp h0
  have hy := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith

theorem dyadic_reciprocal_shift {Z V M d : ℕ} (hm : 1 ≤ M)
    (hv : M*(16*Z) ≤ V) (hd : 1 ≤ d) (hz : d ≤ Z) :
    |dyadicShift Z d (rayTransform V (fun v => 1 / (v:ℚ)))| ≤
      (2*(dyadicStep Z d : ℚ)+1)*(1/(M:ℚ)) := by
  let F (n : ℕ) := reciprocalMass (V/(d*n)) / (d:ℚ)
  have he : dyadicShift Z d (rayTransform V (fun v => 1 / (v:ℚ))) =
      F 1 - dyadicAdjacent (dyadicStep Z d) F := by
    have hF : (fun n : ℕ => (n:ℚ)*rayTransform V (fun v => 1 / (v:ℚ)) (d*n)) = F := by
      funext n
      by_cases h : n = 0
      · simp [F,h,reciprocalMass]
      · have hn := Nat.pos_of_ne_zero h
        rw [ray_reciprocal_mass V (Nat.mul_pos hd hn)]
        unfold F
        rw [Nat.cast_mul]
        field_simp
    rw [dyadicShift,hF,ray_reciprocal_mass V hd]
    simp [F]
  rw [he]
  apply adjacent_error
  intro i j hl hu
  apply box_error
  intro a ha b hb
  have hr := (dyadic_partner_window hd hz hl hu ha hb).2
  have hx := harmonic_double_step hm hd (by positivity : 0 < 2^i+a)
    (by positivity : 0 < 2^j+b) ((Nat.mul_le_mul_left M hr.le).trans hv)
  unfold F
  rw [mul_one,← add_div,← sub_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (d:ℚ))]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hd : (1:ℚ) ≤ d)).trans hx


/-- A uniform signed bound on the full cofactor reference measure.
No assumption is made on prime placement. -/
theorem dyadic_harmonic_credit {Z V M : ℕ} (hz : 1 ≤ Z) (hm : 1 ≤ M)
    (hv : M*(16*Z) ≤ V) :
    |1 - ∑ v ∈ Finset.Ioc Z V, dyadicWeight Z 1 v * (1 / (v:ℚ))| ≤
      (Z:ℚ)*((2*(dyadicStep Z 1 : ℚ)+1)*(1/(M:ℚ))) := by
  have hv1 : 1 ≤ V := (Nat.mul_pos hm (Nat.mul_pos (by norm_num : 0 < 16) hz)).trans_le hv
  have h := dyadic_projection V Z 1 (fun v => 1 / (v:ℚ))
  have he : (∑ v ∈ Finset.Icc 1 V, (1 : ArithmeticFunction ℚ) v * (1 / (v:ℚ))) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hv1⟩)]
    · simp
    · intro v _ hv'
      rw [ArithmeticFunction.one_apply_ne hv',zero_mul]
  rw [he,show rayFirst 1 = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) by
    rw [rayFirst,one_mul]] at h
  rw [sub_eq_iff_eq_add'.mpr h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let C := (2*(dyadicStep Z 1 : ℚ)+1)*(1/(M:ℚ))
  have hc : (∑ _d ∈ Finset.Icc 1 Z, C) = (Z:ℚ)*C := by
    rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  refine le_trans ?_ hc.le
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hd
  have h3 : dyadicStep Z d ≤ dyadicStep Z 1 := by
    unfold dyadicStep
    rw [Nat.div_one]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.div_le_self Z d))
  have hs : |(ArithmeticFunction.moebius : ArithmeticFunction ℚ) d| ≤ 1 := by
    rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans
    ((dyadic_reciprocal_shift hm hv h1 h2).trans ?_)
  unfold C
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h3) 1)) (by positivity)

theorem dyadic_harmonic_half {Z V : ℕ} (hz : 1 ≤ Z) (hv : 96*Z^3 ≤ V) :
    1/2 ≤ ∑ v ∈ Finset.Ioc Z V, dyadicWeight Z 1 v * (1 / (v:ℚ)) := by
  have h0 : 6*Z^2*(16*Z) ≤ V := by rw [show 6*Z^2*(16*Z) = 96*Z^3 by ring]; exact hv
  have h := (abs_le.mp (dyadic_harmonic_credit hz (by positivity : 0 < 6*Z^2) h0)).2
  have h1 : dyadicStep Z 1 ≤ Z := by
    unfold dyadicStep
    rw [Nat.div_one]
    exact Nat.log_lt_self 2 (Nat.ne_of_gt hz)
  have h2 : (Z:ℚ)*((2*(dyadicStep Z 1 : ℚ)+1)*(1/↑(6*Z^2 : ℕ))) ≤ 1/2 := by
    push_cast
    have h3 : (dyadicStep Z 1:ℚ) ≤ Z := by exact_mod_cast h1
    have h4 : (1:ℚ) ≤ Z := by exact_mod_cast hz
    field_simp
    linarith
  linarith


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

