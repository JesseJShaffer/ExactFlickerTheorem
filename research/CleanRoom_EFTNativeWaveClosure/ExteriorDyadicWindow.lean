module

public import ExteriorDyadicDiagonal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def dyadicWeight (Z : ℕ) (g : ArithmeticFunction ℚ) (v : ℕ) : ℚ :=
  g v - ∑ d ∈ Finset.Icc 1 Z, rayFirst g d * dyadicShift Z d (rayBit v)

theorem dyadic_short_pulse {v Z d : ℕ} (hv : 1 ≤ v) (hs : v ≤ Z)
    (hd : 1 ≤ d) (hz : d ≤ Z) :
    dyadicShift Z d (rayBit v) = rayBit v d := by
  let K := dyadicStep Z d
  let F (n : ℕ) := (n : ℚ) * rayBit v (d*n)
  have he (i j : ℕ) (hl : K ≤ i+j) (hu : i+j ≤ K+1) :
      dyadicBox i j F = 0 := by
    unfold dyadicBox dyadicAverage
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a ha
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro b hb
    have hlt := (dyadic_partner_window hd hz hl hu
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).1
    have hnd : ¬ d*((2^i+a)*(2^j+b)) ∣ v :=
      fun h => hlt.not_ge ((Nat.le_of_dvd hv h).trans hs)
    simp [F,rayBit,hnd]
  have ht : dyadicAdjacent K F = 0 := by
    rw [dyadicAdjacent,he K 0 (by simp) (by simp),zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    have h := Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hi))
    rw [he i (K-i) (by linarith) (by linarith),he (i+1) (K-i)
      (by linarith) (by linarith),sub_zero]
  exact (congrArg (rayBit v d - ·) ht).trans (sub_zero _)

theorem dyadic_weight_zero {v Z : ℕ} (g : ArithmeticFunction ℚ)
    (hv : 1 ≤ v) (hs : v ≤ Z) : dyadicWeight Z g v = 0 := by
  refine sub_eq_zero.mpr ((ray_first_recovers g hv hs).symm.trans ?_)
  apply Finset.sum_congr rfl
  intro d hd
  rw [dyadic_short_pulse hv hs (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2]

private theorem level_exchange (i N : ℕ) (F : ℕ → ℕ → ℚ) (R : ℕ → ℚ) :
    (∑ v ∈ Finset.Icc 1 N, dyadicAverage i (F v) * R v) =
    dyadicAverage i (fun a => ∑ v ∈ Finset.Icc 1 N, F v a * R v) := by
  simp only [dyadicAverage,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem box_exchange (i j N : ℕ) (F : ℕ → ℕ → ℚ) (R : ℕ → ℚ) :
    (∑ v ∈ Finset.Icc 1 N, dyadicBox i j (F v) * R v) =
    dyadicBox i j (fun a => ∑ v ∈ Finset.Icc 1 N, F v a * R v) := by
  simp only [dyadicBox]
  rw [level_exchange i N (fun v a => dyadicAverage j (fun b => F v (a*b))) R]
  congr 1
  funext a
  exact level_exchange j N (fun v b => F v (a*b)) R

theorem dyadic_transpose (N Z d : ℕ) (R : ℕ → ℚ) :
    (∑ v ∈ Finset.Icc 1 N, dyadicShift Z d (rayBit v) * R v) =
    dyadicShift Z d (rayTransform N R) := by
  let F (v a : ℕ) := (a : ℚ)*rayBit v (d*a)
  have h (i j : ℕ) : (∑ v ∈ Finset.Icc 1 N, dyadicBox i j (F v) * R v) =
      dyadicBox i j (fun a => (a : ℚ) * rayTransform N R (d*a)) := by
    rw [box_exchange i j N F R]
    simp only [F,rayTransform,mul_assoc,← Finset.mul_sum]
  let K := dyadicStep Z d
  change (∑ v ∈ Finset.Icc 1 N, (rayBit v d - dyadicAdjacent K (F v)) * R v) = _
  simp only [dyadicShift,dyadicAdjacent,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_mul]
  rw [h K 0, Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.range K)]
  rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.range K)]
  simp only [h]
  rfl

theorem dyadic_projection (N Z : ℕ) (g : ArithmeticFunction ℚ) (R : ℕ → ℚ) :
    (∑ v ∈ Finset.Icc 1 N, g v * R v) =
      (∑ v ∈ Finset.Ioc Z N, dyadicWeight Z g v * R v) +
      ∑ d ∈ Finset.Icc 1 Z, rayFirst g d * dyadicShift Z d (rayTransform N R) := by
  have he : (∑ v ∈ Finset.Ioc Z N, dyadicWeight Z g v * R v) =
      ∑ v ∈ Finset.Icc 1 N, dyadicWeight Z g v * R v := by
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hv).1,
        (Finset.mem_Ioc.mp hv).2⟩
    · intro v hv hh
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hv
      have h : v ≤ Z := le_of_not_gt fun ht => hh (Finset.mem_Ioc.mpr ⟨ht,hb⟩)
      rw [dyadic_weight_zero g ha h,zero_mul]
  rw [he]
  simp only [dyadicWeight,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 Z)]
  simp_rw [← Finset.mul_sum,dyadic_transpose]
  exact (sub_add_cancel _ _).symm

def terminalBeyond (R : ℕ) (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  if R < p then a p else 0

/-- The unit is recovered from a strict inner cofactor window and
the shared translations. Equality at the terminal cut stays outside. -/
theorem dyadic_terminal_window {N A B R : ℕ} (Z : ℕ) (hn : 1 ≤ N)
    (ha : R ≤ A) (hu : B ≤ N*N+2*N) (a : ℕ → ℤ) :
    ((∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p : ℤ) : ℚ) =
      (∑ v ∈ Finset.Ioc Z (min N (B/(R+1))), dyadicWeight Z 1 v *
        rayTerminal N A B (terminalBeyond R a) v) +
      ∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius : ArithmeticFunction ℚ) d *
        dyadicShift Z d (fun m => (exteriorRay N A B m (terminalBeyond R a) : ℚ)) := by
  let b := terminalBeyond R a
  have h := dyadic_projection N Z 1 (rayTerminal N A B b)
  have he : rayTransform N (rayTerminal N A B b) = fun m => (exteriorRay N A B m b : ℚ) :=
    funext fun d => ray_terminal_transform N A B d b
  rw [he,show rayFirst 1 = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) by
    rw [rayFirst,one_mul]] at h
  have hm : (∑ v ∈ Finset.Ioc Z (min N (B/(R+1))), dyadicWeight Z 1 v * rayTerminal N A B b v) =
      ∑ v ∈ Finset.Ioc Z N, dyadicWeight Z 1 v * rayTerminal N A B b v := by
    apply Finset.sum_subset
    · intro v hv
      obtain ⟨hx,hy⟩ := Finset.mem_Ioc.mp hv
      exact Finset.mem_Ioc.mpr ⟨hx,hy.trans (min_le_left _ _)⟩
    · intro v hv hvm
      obtain ⟨hx,hy⟩ := Finset.mem_Ioc.mp hv
      have ht : ¬ v ≤ B/(R+1) := fun h0 => hvm (Finset.mem_Ioc.mpr ⟨hx,le_min hy h0⟩)
      have h0 : (∑ p ∈ gpfTerminals N v (Finset.Ioc A B), b p) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hvp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).2.2).2
        exact ite_eq_right (show ¬ R < p from fun h1 => ht
          ((Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr ((Nat.mul_le_mul_left v h1).trans hvp)))
      simp [rayTerminal,h0]
  rw [← hm] at h
  refine Eq.trans ?_ h
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)]
  · simp only [ArithmeticFunction.one_apply,ite_true,one_mul,rayTerminal,ray_terminal_unit A hu]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    exact (ite_eq_left (ha.trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)).symm
  · intro v _ he'
    rw [ArithmeticFunction.one_apply_ne he',zero_mul]


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

