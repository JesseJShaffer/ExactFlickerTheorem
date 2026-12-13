module

public import ExteriorShortProjection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The representative v = 1 reads prime weights directly.
Every v exceeding one reads composite addresses only. -/
def rayTerminal (N A B : ℕ) (a : ℕ → ℤ) (v : ℕ) : ℚ :=
  ((∑ p ∈ gpfTerminals N v (Finset.Ioc A B), a p : ℤ) : ℚ)

theorem ray_terminal_transform (N A B d : ℕ) (a : ℕ → ℤ) :
    rayTransform N (rayTerminal N A B a) d = (exteriorRay N A B d a : ℚ) := by
  simp only [rayTransform,rayTerminal,rayBit,exteriorRay,Finset.sum_filter,Int.cast_sum,
    apply_ite (Int.cast : ℤ → ℚ),Int.cast_zero,ite_mul,one_mul,zero_mul]

theorem ray_terminal_unit {N B : ℕ} (A : ℕ) (hu : B ≤ N*N+2*N) :
    gpfTerminals N 1 (Finset.Ioc A B) = (Finset.Ioc A B).filter Nat.Prime := by
  ext p
  simp only [gpfTerminals,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,one_mul]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨⟨h.2.two_le,h.1.2.trans hu⟩,h.2,h.1⟩⟩

theorem ray_tail_is_composite {N A B v p : ℕ}
    (hv : 2 ≤ v) (hp : p ∈ gpfTerminals N v (Finset.Ioc A B)) :
    A < v*p ∧ v*p ≤ B ∧ ¬ (v*p).Prime := by
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp h2
  refine ⟨hl,hu,fun h => ?_⟩
  rcases h.eq_one_or_self_of_dvd v (dvd_mul_right v p) with he|he
  · linarith
  · nlinarith [Nat.mul_le_mul_left v h1.two_le]

/-- The only discrepancy outside the long composite read is a weighted
sum of the low-modulus factorial translations. -/
theorem exterior_unit_recovery {N B : ℕ} (A Z : ℕ) (hn : 1 ≤ N)
    (hu : B ≤ N*N+2*N) (a : ℕ → ℤ) (l : ℕ → ℚ) :
    ((∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p : ℤ) : ℚ) =
      (∑ v ∈ Finset.Ioc Z N, rayRemainder Z l 1 v * rayTerminal N A B a v) +
      ∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius : ArithmeticFunction ℚ) d *
        rayTranslate Z l (fun m => (exteriorRay N A B m a : ℚ)) d := by
  have h := exterior_short_projection N Z l (rayTerminal N A B a) 1
  have he : rayTransform N (rayTerminal N A B a) = fun m => (exteriorRay N A B m a : ℚ) :=
    funext fun d => ray_terminal_transform N A B d a
  rw [he,show rayFirst 1 = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) by
    rw [rayFirst,one_mul]] at h
  refine Eq.trans ?_ h
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)]
  · simp only [ArithmeticFunction.one_apply,ite_true,one_mul,rayTerminal,ray_terminal_unit A hu]
  · intro v _ he'
    rw [ArithmeticFunction.one_apply_ne he',zero_mul]

/-- Integer inequalities checking the precision of the binary interpolation. -/
theorem exterior_slope_bracket {K j : ℕ} (hj : 0 < j) :
    2 ^ Nat.log 2 (j^K) ≤ j^K ∧ j^K < 2^(Nat.log 2 (j^K)+1) :=
  ⟨Nat.pow_log_le_self 2 (by positivity), Nat.lt_pow_succ_log_self Nat.one_lt_two _⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
