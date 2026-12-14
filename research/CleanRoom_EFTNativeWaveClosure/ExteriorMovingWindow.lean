module

public import ExteriorCrossedRays

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
@[expose] public section

def movingWeight (i v : ℕ) : ℚ := dyadicWeight (i+1) 1 v - dyadicWeight i 1 v

def movingLongSum (Z N : ℕ) (F : ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range Z, ∑ v ∈ Finset.Ioc Z N, movingWeight i v * F i v

def movingCalibration (s : ℕ) (T : ℕ → ℚ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius : ArithmeticFunction ℚ) d *
    dyadicShift s d T

def movingCorrection (Z : ℕ) (T : ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range Z, (movingCalibration (i+1) (T i) - movingCalibration i (T i))

theorem moving_initial_weight (v : ℕ) : dyadicWeight 0 1 v = if v = 1 then 1 else 0 := by
  simp [dyadicWeight,ArithmeticFunction.one_apply]

theorem moving_calibration_eq {N : ℕ} (hn : 1 ≤ N) (s : ℕ) (F : ℕ → ℚ) :
    movingCalibration s (rayTransform N F) =
      F 1 - ∑ v ∈ Finset.Icc 1 N, dyadicWeight s 1 v * F v := by
  have h := dyadic_projection N s 1 F
  have he : (∑ v ∈ Finset.Ioc s N, dyadicWeight s 1 v * F v) =
      ∑ v ∈ Finset.Icc 1 N, dyadicWeight s 1 v * F v := by
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hv).1,
        (Finset.mem_Ioc.mp hv).2⟩
    · intro v hv hh
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hv
      have hs : v ≤ s := le_of_not_gt fun ht => hh (Finset.mem_Ioc.mpr ⟨ht,hb⟩)
      rw [dyadic_weight_zero 1 ha hs,zero_mul]
  have hf : (∑ v ∈ Finset.Icc 1 N, (1 : ArithmeticFunction ℚ) v * F v) = F 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)]
    · simp
    · intro v _ hne
      rw [ArithmeticFunction.one_apply_ne hne,zero_mul]
  rw [he,hf,show rayFirst 1 = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) by
    rw [rayFirst,one_mul]] at h
  rw [h,add_sub_cancel_left]
  rfl

/-- As long as the first Z reads coincide, the other rows can have
a different cut on every step of the cofactor projection. -/
theorem moving_ray_projection {Z N : ℕ} (hz : 1 ≤ Z) (hn : Z ≤ N)
    (F : ℕ → ℕ → ℚ) (G : ℕ → ℚ)
    (hc : ∀ i < Z, ∀ v ∈ Finset.Icc 1 Z, F i v = G v) :
    G 1 = movingLongSum Z N F +
      movingCorrection Z (fun i => rayTransform N (F i)) := by
  have hsplit (i : ℕ) (hi : i ∈ Finset.range Z) :
      (∑ v ∈ Finset.Ioc Z N, movingWeight i v * F i v) +
      (movingCalibration (i+1) (rayTransform N (F i)) -
        movingCalibration i (rayTransform N (F i))) =
      -(∑ v ∈ Finset.Icc 1 Z, movingWeight i v * G v) := by
    have hs : (∑ v ∈ Finset.Icc 1 Z, movingWeight i v * G v) +
        (∑ v ∈ Finset.Ioc Z N, movingWeight i v * F i v) =
        ∑ v ∈ Finset.Icc 1 N, movingWeight i v * F i v := by
      have hw : (∑ v ∈ Finset.Icc 1 Z, movingWeight i v * G v) =
          ∑ v ∈ Finset.Icc 1 Z, movingWeight i v * F i v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hc i (Finset.mem_range.mp hi) v hv]
      rw [hw]
      exact Finset.sum_Ioc_consecutive (fun v => movingWeight i v * F i v) (Nat.zero_le Z) hn
    rw [moving_calibration_eq (hz.trans hn), moving_calibration_eq (hz.trans hn)]
    have ht : (∑ v ∈ Finset.Icc 1 N, movingWeight i v * F i v) =
        (∑ v ∈ Finset.Icc 1 N, dyadicWeight (i+1) 1 v * F i v) -
        ∑ v ∈ Finset.Icc 1 N, dyadicWeight i 1 v * F i v := by
      simp only [movingWeight,sub_mul,Finset.sum_sub_distrib]
    rw [ht] at hs
    linarith
  rw [movingLongSum,movingCorrection,← Finset.sum_add_distrib,
      Finset.sum_congr rfl hsplit,Finset.sum_neg_distrib,Finset.sum_comm]
  have he (v : ℕ) (hv : v ∈ Finset.Icc 1 Z) :
      (∑ i ∈ Finset.range Z, movingWeight i v * G v) = -(if v = 1 then G v else 0) := by
    rw [← Finset.sum_mul]
    unfold movingWeight
    rw [Finset.sum_range_sub (fun j => dyadicWeight j 1 v),
      dyadic_weight_zero 1 (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2,
      moving_initial_weight]
    split <;> simp
  rw [Finset.sum_congr rfl he,Finset.sum_neg_distrib,neg_neg,
      Finset.sum_ite_eq',ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl,hz⟩)]

/-- Successive cutoffs need only leave all short cofactors untouched.
On the remaining addresses use the proper Newton charge for every read. -/
theorem moving_flicker_recovery {N A B Z : ℕ} (k : ℕ) (a : ℕ → ℤ) (R : ℕ → ℕ)
    (hz : 1 ≤ Z) (hn : Z ≤ N) (hl : N*N ≤ A) (hu : B ≤ N*N+2*N)
    (hr : ∀ i < Z, Z * R i ≤ A) :
    ((∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p : ℤ) : ℚ) =
      movingLongSum Z N (fun i => flickerTerminalRead N A B (R i) k a) +
      movingCorrection Z (fun i m => (exteriorRay N A B m (terminalBeyond (R i) a) : ℚ)) := by
  let F := fun i => rayTerminal N A B (terminalBeyond (R i) a)
  have hc (i : ℕ) (hi : i < Z) (v : ℕ) (hv : v ∈ Finset.Icc 1 Z) :
      F i v = rayTerminal N A B a v := by
    unfold F rayTerminal
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).2.2).1
    have ht : R i < p := lt_of_not_ge fun he => hx.not_ge
      ((Nat.mul_le_mul (Finset.mem_Icc.mp hv).2 he).trans (hr i hi))
    simp [terminalBeyond,ht]
  have he : movingLongSum Z N F =
      movingLongSum Z N (fun i => flickerTerminalRead N A B (R i) k a) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hv1,hvn⟩ := Finset.mem_Ioc.mp hv
    rw [show F i v = _ from flicker_terminal_read (R i) k a (hz.trans_lt hv1) hvn hl hu]
  have hh := moving_ray_projection hz hn F (rayTerminal N A B a) hc
  rw [he,show (fun i => rayTransform N (F i)) =
    fun i m => (exteriorRay N A B m (terminalBeyond (R i) a) : ℚ) from
      funext fun i => funext fun m => ray_terminal_transform N A B m _] at hh
  simpa only [rayTerminal,ray_terminal_unit A hu] using hh

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
