module

public import FlickerWaveform.Evolution.FibonacciGearTransitions
public import Topologies.PureBaseN

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters

@[expose] public section

/-- Constructive Lucas sequence `lucasExec 0 = 2, lucasExec 1 = 1, lucasExec (n + 2) = lucasExec n + lucasExec (n + 1)`. -/
def lucasExec : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasExec n + lucasExec (n + 1)

/-- Re-exported linear difference-of-squares wave sums from `Topologies.PureBaseN` (`#005`, `GUARD-33`),
    plus step-offset convenience wrappers `(A, g) ↦ [A, A + g]`. -/
abbrev interiorGapSum : ℕ → ℕ → ℕ := Topologies.PureBaseN.interiorGapSum
abbrev trapezoidWaveSum : ℕ → ℕ → ℕ := Topologies.PureBaseN.trapezoidWaveSum

/-- Signed reflected Fibonacci/MUR stream `X_n(p_0) = 2 * F_n - p_0 ∈ ℤ` (`IdeasConvoContinued.pdf` p. 12). -/
def reflectedFibStreamInt (p_0 : ℤ) (n : ℕ) : ℤ :=
  2 * (FibonacciGearTransitions.fibExec n : ℤ) - p_0

/-- Stride-`h` Fibonacci value `a_j = F_{r + h * j}` and open-interior gap `g_j = a_{j+1} - a_j - 1` (`Gear` §10). -/
def fibStrideValue (r h j : ℕ) : ℤ :=
  FibonacciGearTransitions.fibExec (r + h * j)

def fibStrideOpenGap (r h j : ℕ) : ℤ :=
  fibStrideValue r h (j + 1) - fibStrideValue r h j - 1

private theorem lucasExec_eq_fib_add_pair (n : ℕ) :
    lucasExec (n + 1) = FibonacciGearTransitions.fibExec n + FibonacciGearTransitions.fibExec (n + 2) ∧
    lucasExec (n + 2) = FibonacciGearTransitions.fibExec (n + 1) + FibonacciGearTransitions.fibExec (n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change lucasExec (k + 3) =
      FibonacciGearTransitions.fibExec (k + 2) + FibonacciGearTransitions.fibExec (k + 4)
    have hl : lucasExec (k + 3) = lucasExec (k + 1) + lucasExec (k + 2) := rfl
    have hf2 : FibonacciGearTransitions.fibExec (k + 2) =
        FibonacciGearTransitions.fibExec k + FibonacciGearTransitions.fibExec (k + 1) := rfl
    have hf4 : FibonacciGearTransitions.fibExec (k + 4) =
        FibonacciGearTransitions.fibExec (k + 2) + FibonacciGearTransitions.fibExec (k + 3) := rfl
    rw [hl, ih.1, ih.2, hf4, hf2]
    ring

theorem lucasExec_eq_fib_add (n : ℕ) :
    lucasExec (n + 1) = FibonacciGearTransitions.fibExec n + FibonacciGearTransitions.fibExec (n + 2) :=
  (lucasExec_eq_fib_add_pair n).1

/-- **Four-Step Lucas-Square Factorization (`IdeasConvoContinued.pdf` p. 2 & `Gear` §2):**
    `F_{n+4}^2 - F_n^2 = (F_n + 3 F_{n+1}) * (3 F_n + 3 F_{n+1}) = 3 * F_{n+2} * L_{n+2}`! -/
theorem fib_four_step_sq_diff_eq_three_fib_mul_lucas (n : ℕ) :
    let a := FibonacciGearTransitions.fibExec n
    let b := FibonacciGearTransitions.fibExec (n + 1)
    FibonacciGearTransitions.fibExec (n + 4) ^ 2 - a ^ 2 = (a + 3 * b) * (3 * a + 3 * b) ∧
    FibonacciGearTransitions.fibExec (n + 4) ^ 2 - a ^ 2 =
      3 * FibonacciGearTransitions.fibExec (n + 2) * lucasExec (n + 2) := by
  dsimp only
  set a := FibonacciGearTransitions.fibExec n
  set b := FibonacciGearTransitions.fibExec (n + 1)
  have hf2 : FibonacciGearTransitions.fibExec (n + 2) = a + b := rfl
  have hf3 : FibonacciGearTransitions.fibExec (n + 3) = b + (a + b) := rfl
  have hf4 : FibonacciGearTransitions.fibExec (n + 4) = (a + b) + (b + (a + b)) := rfl
  have hL2 : lucasExec (n + 2) = b + (b + (a + b)) := by
    rw [lucasExec_eq_fib_add (n + 1), hf3]
  have h1 : FibonacciGearTransitions.fibExec (n + 4) ^ 2 - a ^ 2 = (a + 3 * b) * (3 * a + 3 * b) := by
    apply Nat.sub_eq_of_eq_add
    rw [hf4]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hf2, hL2]
  ring

/-- **Reflected Stream Multi-Step Jumps & 2/3-Step Persistence (`Gear` §§6–7):**
    `X_{n+2} - X_n = 2 F_{n+1}`, `X_{n+3} - X_n = 4 F_{n+1}`, and `X_{n+4} - X_n = 2 L_{n+2} = 6 F_{n+1} + 2 F_n`. -/
theorem reflectedFibStream_jumps_and_persistence (p_0 : ℤ) (n : ℕ) :
    let X := reflectedFibStreamInt p_0
    X (n + 2) - X n = 2 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) ∧
    X (n + 3) - X n = 4 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) ∧
    X (n + 4) - X n = 2 * (lucasExec (n + 2) : ℤ) ∧
    2 * (lucasExec (n + 2) : ℤ) =
      6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) + 2 * (FibonacciGearTransitions.fibExec n : ℤ) := by
  dsimp only
  unfold reflectedFibStreamInt
  have hf2 : FibonacciGearTransitions.fibExec (n + 2) =
      FibonacciGearTransitions.fibExec n + FibonacciGearTransitions.fibExec (n + 1) := rfl
  have hf3 : FibonacciGearTransitions.fibExec (n + 3) =
      FibonacciGearTransitions.fibExec (n + 1) + FibonacciGearTransitions.fibExec (n + 2) := rfl
  have hf4 : FibonacciGearTransitions.fibExec (n + 4) =
      FibonacciGearTransitions.fibExec (n + 2) + FibonacciGearTransitions.fibExec (n + 3) := rfl
  have hL2 : lucasExec (n + 2) =
      FibonacciGearTransitions.fibExec (n + 1) + FibonacciGearTransitions.fibExec (n + 3) :=
    lucasExec_eq_fib_add (n + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf2]; push_cast; ring
  · rw [hf3, hf2]; push_cast; ring
  · rw [hL2, hf4, hf3, hf2]; push_cast; ring
  · rw [hL2, hf3, hf2]; push_cast; ring

/-- **Unconditional Four-Step Lucas Escape Theorem (`IdeasConvoContinued.pdf` p. 2 & p. 12!):**
    For any odd prime `q` and integer `p_0`, `q ∣ X_n ∧ (q ∣ X_{n+2} ∨ q ∣ X_{n+3}) → q ∣ F_{n+1} ∧ ¬ (q ∣ X_{n+4})`
    without requiring `q^2 ∣ X_n`! -/
theorem unconditional_four_step_lucas_escape {q n : ℕ} (p_0 : ℤ)
    (hq : Nat.Prime q) (hq_odd : q % 2 = 1)
    (h0 : (q : ℤ) ∣ reflectedFibStreamInt p_0 n)
    (h23 : (q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 2) ∨
           (q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 3)) :
    q ∣ FibonacciGearTransitions.fibExec (n + 1) ∧
    ¬ ((q : ℤ) ∣ reflectedFibStreamInt p_0 (n + 4)) := by
  obtain ⟨hj2, hj3, hj4, hL_lin⟩ := reflectedFibStream_jumps_and_persistence p_0 n
  have hcop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hd => by
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hge : 2 ≤ q := hq.two_le
    have hq2 : q = 2 := le_antisymm hle hge
    rw [hq2] at hq_odd
    norm_num at hq_odd
  have hcop4 : Nat.Coprime q 4 := by
    simpa using hcop2.pow_right 2
  have hq_fn1 : q ∣ FibonacciGearTransitions.fibExec (n + 1) := by
    rcases h23 with h2 | h3
    · have hdZ : (q : ℤ) ∣ 2 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) :=
        hj2 ▸ Int.dvd_sub h2 h0
      have hdN : q ∣ 2 * FibonacciGearTransitions.fibExec (n + 1) := by exact_mod_cast hdZ
      exact hcop2.dvd_of_dvd_mul_left hdN
    · have hdZ : (q : ℤ) ∣ 4 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) :=
        hj3 ▸ Int.dvd_sub h3 h0
      have hdN : q ∣ 4 * FibonacciGearTransitions.fibExec (n + 1) := by exact_mod_cast hdZ
      exact hcop4.dvd_of_dvd_mul_left hdN
  refine ⟨hq_fn1, ?_⟩
  intro h4
  have hd_diff : (q : ℤ) ∣
      6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) + 2 * (FibonacciGearTransitions.fibExec n : ℤ) := by
    rw [← hL_lin, ← hj4]
    exact Int.dvd_sub h4 h0
  have hd_6fn1 : (q : ℤ) ∣ 6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) := by
    have hdZ : (q : ℤ) ∣ (FibonacciGearTransitions.fibExec (n + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hq_fn1
    exact dvd_mul_of_dvd_right hdZ 6
  have hd_2fn_Z : (q : ℤ) ∣ 2 * (FibonacciGearTransitions.fibExec n : ℤ) := by
    have hsub := Int.dvd_sub hd_diff hd_6fn1
    have hrew : (6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) +
        2 * (FibonacciGearTransitions.fibExec n : ℤ)) -
        6 * (FibonacciGearTransitions.fibExec (n + 1) : ℤ) =
        2 * (FibonacciGearTransitions.fibExec n : ℤ) := by ring
    exact hrew ▸ hsub
  have hd_2fn : q ∣ 2 * FibonacciGearTransitions.fibExec n := by exact_mod_cast hd_2fn_Z
  have hq_fn : q ∣ FibonacciGearTransitions.fibExec n := hcop2.dvd_of_dvd_mul_left hd_2fn
  have hgcd := Nat.dvd_gcd hq_fn hq_fn1
  rw [(FibonacciGearTransitions.fibExec_coprime_succ n).gcd_eq_one] at hgcd
  exact hq.not_dvd_one hgcd

private theorem fibStrideValue_rec_step (r h j : ℕ) (hh : 1 ≤ h) :
    fibStrideValue r h (j + 2) =
      (lucasExec h : ℤ) * fibStrideValue r h (j + 1) -
        ((-1 : ℤ) ^ h) * fibStrideValue r h j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 1 := ⟨h - 1, (Nat.sub_add_cancel hh).symm⟩
  unfold fibStrideValue
  set m := r + (k + 1) * j
  have hm1 : r + (k + 1) * (j + 1) = m + k + 1 := by ring
  have hm2 : r + (k + 1) * (j + 2) = (m + k + 1) + k + 1 := by ring
  rw [hm1, hm2]
  have ha1 := FibonacciGearTransitions.fibExec_add m k
  have ha1_succ : FibonacciGearTransitions.fibExec (m + k + 2) =
      FibonacciGearTransitions.fibExec (m + 1) * FibonacciGearTransitions.fibExec k +
        (FibonacciGearTransitions.fibExec m + FibonacciGearTransitions.fibExec (m + 1)) *
          FibonacciGearTransitions.fibExec (k + 1) := by
    have h := FibonacciGearTransitions.fibExec_add (m + 1) k
    have hm2_def : FibonacciGearTransitions.fibExec (m + 2) =
        FibonacciGearTransitions.fibExec m + FibonacciGearTransitions.fibExec (m + 1) := rfl
    rw [show (m + 1) + k + 1 = m + k + 2 by ring, hm2_def] at h
    exact h
  have ha2 := FibonacciGearTransitions.fibExec_add (m + k + 1) k
  have hLk : lucasExec (k + 1) =
      FibonacciGearTransitions.fibExec k + FibonacciGearTransitions.fibExec (k + 2) :=
    lucasExec_eq_fib_add k
  have hfk2 : FibonacciGearTransitions.fibExec (k + 2) =
      FibonacciGearTransitions.fibExec k + FibonacciGearTransitions.fibExec (k + 1) := rfl
  have hcass := FibonacciGearTransitions.fibExec_cassini_int k
  rw [hfk2] at hLk hcass
  push_cast at hcass
  rw [ha2, ha1_succ, ha1, hLk]
  push_cast
  calc
    ((FibonacciGearTransitions.fibExec m : ℤ) * (FibonacciGearTransitions.fibExec k : ℤ) +
        (FibonacciGearTransitions.fibExec (m + 1) : ℤ) * (FibonacciGearTransitions.fibExec (k + 1) : ℤ)) *
        (FibonacciGearTransitions.fibExec k : ℤ) +
      ((FibonacciGearTransitions.fibExec (m + 1) : ℤ) * (FibonacciGearTransitions.fibExec k : ℤ) +
        ((FibonacciGearTransitions.fibExec m : ℤ) + (FibonacciGearTransitions.fibExec (m + 1) : ℤ)) *
          (FibonacciGearTransitions.fibExec (k + 1) : ℤ)) *
        (FibonacciGearTransitions.fibExec (k + 1) : ℤ)
      = ((FibonacciGearTransitions.fibExec k : ℤ) +
          ((FibonacciGearTransitions.fibExec k : ℤ) + (FibonacciGearTransitions.fibExec (k + 1) : ℤ))) *
        ((FibonacciGearTransitions.fibExec m : ℤ) * (FibonacciGearTransitions.fibExec k : ℤ) +
          (FibonacciGearTransitions.fibExec (m + 1) : ℤ) * (FibonacciGearTransitions.fibExec (k + 1) : ℤ)) -
        (((FibonacciGearTransitions.fibExec k : ℤ) + (FibonacciGearTransitions.fibExec (k + 1) : ℤ)) *
          (FibonacciGearTransitions.fibExec k : ℤ) -
          (FibonacciGearTransitions.fibExec (k + 1) : ℤ) ^ 2) *
          (FibonacciGearTransitions.fibExec m : ℤ) := by ring
    _ = ((FibonacciGearTransitions.fibExec k : ℤ) +
          ((FibonacciGearTransitions.fibExec k : ℤ) + (FibonacciGearTransitions.fibExec (k + 1) : ℤ))) *
        ((FibonacciGearTransitions.fibExec m : ℤ) * (FibonacciGearTransitions.fibExec k : ℤ) +
          (FibonacciGearTransitions.fibExec (m + 1) : ℤ) * (FibonacciGearTransitions.fibExec (k + 1) : ℤ)) -
        (-1 : ℤ) ^ (k + 1) * (FibonacciGearTransitions.fibExec m : ℤ) := by rw [hcass]

/-- **Stride-`h` Lucas Value & Open-Gap Recurrence (`IdeasConvoContinued.pdf` p. 2 & `Gear` §10):**
    `a_{j+2} = L_h * a_{j+1} - (-1)^h * a_j` and `g_{j+2} = L_h * g_{j+1} - (-1)^h * g_j + L_h - (-1)^h - 1`
    (specializing at `r = 6, h = 12, L_{12} = 322` to `g_{j+2} = 322 * g_{j+1} - g_j + 320`!). -/
theorem fibStride_lucas_value_and_gap_recurrence (r h j : ℕ) (hh : 1 ≤ h) :
    let eps : ℤ := (-1 : ℤ) ^ h
    let Lh : ℤ := lucasExec h
    fibStrideValue r h (j + 2) = Lh * fibStrideValue r h (j + 1) - eps * fibStrideValue r h j ∧
    fibStrideOpenGap r h (j + 2) =
      Lh * fibStrideOpenGap r h (j + 1) - eps * fibStrideOpenGap r h j + Lh - eps - 1 ∧
    fibStrideOpenGap 6 12 (j + 2) = 322 * fibStrideOpenGap 6 12 (j + 1) - fibStrideOpenGap 6 12 j + 320 := by
  dsimp only
  have hgap : ∀ r₀ h₀ : ℕ, 1 ≤ h₀ →
      fibStrideOpenGap r₀ h₀ (j + 2) =
        (lucasExec h₀ : ℤ) * fibStrideOpenGap r₀ h₀ (j + 1) -
          ((-1 : ℤ) ^ h₀) * fibStrideOpenGap r₀ h₀ j +
          (lucasExec h₀ : ℤ) - ((-1 : ℤ) ^ h₀) - 1 := by
    intro r₀ h₀ hh₀
    unfold fibStrideOpenGap
    have hv0 := fibStrideValue_rec_step r₀ h₀ j hh₀
    have hv1 := fibStrideValue_rec_step r₀ h₀ (j + 1) hh₀
    rw [show j + 1 + 2 = j + 2 + 1 by ring, show j + 1 + 1 = j + 2 by ring] at hv1
    rw [hv1, hv0]
    ring
  have hL12 : lucasExec 12 = 322 := by
    have hg11 : FibonacciGearTransitions.fibGearStep^[11] (0, 1) = (89, 144) := rfl
    have hg12 : FibonacciGearTransitions.fibGearStep^[12] (0, 1) = (144, 233) := rfl
    have hf11 : FibonacciGearTransitions.fibExec 11 = 89 :=
      congrArg Prod.fst ((FibonacciGearTransitions.fibGearStep_iter 11).symm.trans hg11)
    have hf13 : FibonacciGearTransitions.fibExec 13 = 233 :=
      congrArg Prod.snd ((FibonacciGearTransitions.fibGearStep_iter 12).symm.trans hg12)
    rw [lucasExec_eq_fib_add 11, hf11, hf13]
  refine ⟨fibStrideValue_rec_step r h j hh, hgap r h hh, ?_⟩
  have h12 := hgap 6 12 (by norm_num)
  rw [hL12] at h12
  calc
    fibStrideOpenGap 6 12 (j + 2)
        = (322 : ℤ) * fibStrideOpenGap 6 12 (j + 1) - (-1 : ℤ) ^ 12 * fibStrideOpenGap 6 12 j +
            (322 : ℤ) - (-1 : ℤ) ^ 12 - 1 := h12
    _ = 322 * fibStrideOpenGap 6 12 (j + 1) - fibStrideOpenGap 6 12 j + 320 := by norm_num; ring

theorem sq_eq_add_trapezoidWaveSum (A g : ℕ) :
    (A + g) * (A + g) = A * A + trapezoidWaveSum A (A + g) := by
  rcases eq_or_lt_of_le (Nat.zero_le g) with rfl | hg_pos
  · unfold trapezoidWaveSum Topologies.PureBaseN.trapezoidWaveSum
    simp
  · have hlt : A < A + g := by linarith [hg_pos]
    have htrap := (Topologies.PureBaseN.diff_sq_eq_endpoints_add_two_mul_interiorGapSum hlt).2
    have hle : A * A ≤ (A + g) * (A + g) :=
      Nat.mul_le_mul (Nat.le_add_right A g) (Nat.le_add_right A g)
    unfold trapezoidWaveSum
    rw [← htrap, add_comm (A * A), Nat.sub_add_cancel hle]

theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum (A d : ℕ) :
    (A + (d + 1)) * (A + (d + 1)) - A * A =
      (A + (A + (d + 1))) + 2 * interiorGapSum A (A + (d + 1)) :=
  (Topologies.PureBaseN.diff_sq_eq_endpoints_add_two_mul_interiorGapSum (by linarith)).1

theorem add_sq_sub_sq_eq_mul (a g : ℕ) :
    (a + g) * (a + g) - a * a = g * (a + (a + g)) := by
  apply Nat.sub_eq_of_eq_add
  ring

end

end ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters
