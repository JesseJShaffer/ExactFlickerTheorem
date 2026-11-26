module

public import FlickerWaveform.ExactFlicker
public import ExactSpecies.Catalan.AdditionalCatalan

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions

@[expose] public section

/-- Constructive Fibonacci sequence `fibExec 0 = 0, fibExec 1 = 1, fibExec (n + 2) = fibExec n + fibExec (n + 1)`. -/
def fibExec : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibExec n + fibExec (n + 1)

/-- First gear step `(a, b) ↦ (b, a + b)` (`Q = [[0,1],[1,1]]`, `det Q = -1`, `gcd(b, a+b) = gcd(a, b)`). -/
def fibGearStep (state : ℕ × ℕ) : ℕ × ℕ := (state.2, state.1 + state.2)

/-- Second gear `3 × 3` square-state update `(F_n^2, F_n F_{n+1}, F_{n+1}^2) ↦ (F_{n+1}^2, F_{n+1} F_{n+2}, F_{n+2}^2)` (`F44`). -/
def fibSquareGearStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.2, s.2.1 + s.2.2, s.1 + 2 * s.2.1 + s.2.2)

/-- Third gear `4 × 4` cube-state update (`5UP_Fibonacci_Gear_Equations` §3). -/
def fibCubeGearStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.2.2.2, s.2.2.1 + s.2.2.2, s.2.1 + 2 * s.2.2.1 + s.2.2.2,
   s.1 + 3 * s.2.1 + 3 * s.2.2.1 + s.2.2.2)

/-- Truncated Fibonacci power-gear timing polynomial `S_{d, N}(t) = ∑_{n=0}^N F_n^d t^n ∈ Polynomial ℤ` (`d = 1, 2, 3, ...`). -/
noncomputable def fibGearTimingPolyTrunc (d N : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (N + 1), Polynomial.C ((fibExec n : ℤ) ^ d) * (Polynomial.X : Polynomial ℤ) ^ n

/-- Fibonacci midpoint shell cover `(n, s)` for `M = F_n + s` (`0 ≤ s < F_{n-1}`) and reflected endpoint `X_{n,s}(a) = 2(F_n + s) - a` (`p. 12`). -/
def fibReflectedEndpoint (n s a : ℕ) : ℕ := 2 * (fibExec n + s) - a

theorem fibGearStep_iter (n : ℕ) :
    fibGearStep^[n] (0, 1) = (fibExec n, fibExec (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- **`F44` & `5UP_Fibonacci_Gear_Equations` §2–§3:** Iterated second (`3 × 3` square) and third (`4 × 4` cube)
    Fibonacci gear operators generate `(F_n^2, F_n F_{n+1}, F_{n+1}^2)` and `(F_n^3, F_n^2 F_{n+1}, F_n F_{n+1}^2, F_{n+1}^3)`. -/
theorem fibSquareGearStep_and_cubeGearStep_iter (n : ℕ) :
    fibSquareGearStep^[n] (0, 0, 1) =
      (fibExec n ^ 2, fibExec n * fibExec (n + 1), fibExec (n + 1) ^ 2) ∧
    fibCubeGearStep^[n] (0, 0, 0, 1) =
      (fibExec n ^ 3, fibExec n ^ 2 * fibExec (n + 1),
       fibExec n * fibExec (n + 1) ^ 2, fibExec (n + 1) ^ 3) := by
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; unfold fibSquareGearStep
      have h2 : fibExec (k + 2) = fibExec k + fibExec (k + 1) := rfl
      dsimp only; rw [h2]; exact Prod.ext rfl (Prod.ext (by ring) (by ring))
  · induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; unfold fibCubeGearStep
      have h2 : fibExec (k + 2) = fibExec k + fibExec (k + 1) := rfl
      dsimp only; rw [h2]
      exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

theorem fibExec_coprime_succ (n : ℕ) :
    Nat.Coprime (fibExec n) (fibExec (n + 1)) := by
  induction n with
  | zero => exact (Nat.coprime_zero_left 1).mpr rfl
  | succ k ih =>
    have h :=
      ((PrefixCoset_Definition.coprime_add_mul_self (fibExec k) 1 (fibExec (k + 1))).mpr ih).symm
    rwa [one_mul] at h

theorem fibExec_cassini_int (n : ℕ) :
    (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h2 : fibExec (k + 2) = fibExec k + fibExec (k + 1) := rfl
    have h3 : fibExec (k + 3) = fibExec (k + 1) + fibExec (k + 2) := rfl
    have hstep : (fibExec (k + 3) : ℤ) * (fibExec (k + 1) : ℤ) - (fibExec (k + 2) : ℤ) ^ 2 =
        -((fibExec (k + 2) : ℤ) * (fibExec k : ℤ) - (fibExec (k + 1) : ℤ) ^ 2) := by
      rw [h3, h2]
      push_cast
      ring
    rw [hstep, ih, pow_succ]
    ring

private theorem fibExec_pos_pair (k : ℕ) : 1 ≤ fibExec (k + 1) ∧ 1 ≤ fibExec (k + 2) := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    exact ⟨ih.2, by show 1 ≤ fibExec (m + 1) + fibExec (m + 2); linarith [ih.1, ih.2]⟩

theorem fibExec_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fibExec n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact (fibExec_pos_pair k).1

theorem fib_weighted_gap_generating_rec (n : ℕ) :
    fibExec (n + 2) = fibExec (n + 1) + fibExec n :=
  Nat.add_comm _ _

theorem fibExec_add (m n : ℕ) :
    fibExec (m + n + 1) = fibExec m * fibExec n + fibExec (m + 1) * fibExec (n + 1) := by
  induction n generalizing m with
  | zero => simp [fibExec]
  | succ k ih =>
    have hrew : m + (k + 1) + 1 = (m + 1) + k + 1 := by ring
    rw [hrew, ih (m + 1)]
    have hm2 : fibExec (m + 2) = fibExec m + fibExec (m + 1) := rfl
    have hk2 : fibExec (k + 2) = fibExec k + fibExec (k + 1) := rfl
    rw [hm2, hk2]
    ring

/-- **`F43` & `F46` (`Step231.fibonacci_square_cube_recurrences`):** -/
theorem fib_second_and_third_gear_scalar_recurrences (n : ℕ) :
    fibExec (n + 3) ^ 2 + fibExec n ^ 2 = 2 * (fibExec (n + 2) ^ 2 + fibExec (n + 1) ^ 2) ∧
    (fibExec (n + 4) : ℤ) ^ 3 =
      3 * (fibExec (n + 3) : ℤ) ^ 3 + 6 * (fibExec (n + 2) : ℤ) ^ 3 -
      3 * (fibExec (n + 1) : ℤ) ^ 3 - (fibExec n : ℤ) ^ 3 := by
  have h2 : fibExec (n + 2) = fibExec n + fibExec (n + 1) := rfl
  have h3 : fibExec (n + 3) = fibExec (n + 1) + fibExec (n + 2) := rfl
  have h4 : fibExec (n + 4) = fibExec (n + 2) + fibExec (n + 3) := rfl
  refine ⟨?_, ?_⟩
  · rw [h3, h2]; ring
  · rw [h4, h3, h2]; push_cast; ring

/-- **`F45` (`Step231.powerGear_update` — Universal `d`-th Power Gear Binomial Law):** -/
theorem f45_general_power_gear_binomial_update (a b d i : ℕ) :
    b ^ (d - i) * (a + b) ^ i =
      ∑ h ∈ Finset.range (i + 1), Nat.choose i h * (a ^ (i - h) * b ^ (d - i + h)) := by
  rw [add_comm a b, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Nat.cast_id]
  rw [pow_add]
  ring

/-- **Fibonacci Shell Cover (`Step231.fibShell_cover` & `IdeasConvoContinued.pdf` p. 12):** -/
theorem fibShell_midpoint_cover {M : ℕ} (hM : 1 ≤ M) :
    ∃ k s : ℕ, M = fibExec (k + 1) + s ∧ s < fibExec k := by
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, (Nat.sub_add_cancel hM).symm⟩
  induction d with
  | zero => exact ⟨1, 0, rfl, by norm_num [fibExec]⟩
  | succ m ih =>
    obtain ⟨k, s, hm_eq, hs_lt⟩ := ih (Nat.succ_pos m)
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs_lt) with hlt_next | heq_next
    · exact ⟨k, s + 1, by linarith [hm_eq], hlt_next⟩
    · refine ⟨k + 1, 0, ?_, fibExec_pos_of_pos (Nat.succ_pos k)⟩
      show m + 2 = (fibExec k + fibExec (k + 1)) + 0
      linarith [hm_eq, heq_next]

private theorem catalanWeightQ_pow (x d : ℕ) :
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (x ^ d) =
      ((Topologies.ModularSignatures.chi4Nat x : ℚ) ^ d) / ((x : ℚ) ^ (2 * d)) := by
  induction d with
  | zero =>
    unfold ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
      Topologies.ModularSignatures.chi4Nat
    norm_num
  | succ k ih =>
    rw [pow_succ', ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ_mul, ih]
    unfold ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
    rw [div_mul_div_comm, ← pow_succ', ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

private theorem mod4_of_odd {x : ℕ} (hodd : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  have hdm := Nat.div_add_mod x 4
  have hm2 : (x % 4) % 2 = 1 := by
    have : (4 * (x / 4) + x % 4) % 2 = 1 := by rw [hdm]; exact hodd
    rw [show 4 * (x / 4) + x % 4 = x % 4 + (2 * (x / 4)) * 2 by ring,
      Nat.add_mul_mod_self_right] at this
    exact this
  rcases hr : x % 4 with _ | _ | _ | _ | u
  · rw [hr] at hm2; norm_num at hm2
  · exact Or.inl rfl
  · rw [hr] at hm2; norm_num at hm2
  · exact Or.inr rfl
  · rw [hr] at hlt; linarith [hlt]

private theorem chi4Nat_two_mul_sub_odd {M a : ℕ}
    (hM1 : 1 ≤ M) (ha_odd : a % 2 = 1) (ha_lt : a < 2 * M) :
    Topologies.ModularSignatures.chi4Nat (2 * M - a) =
      ((-1 : ℤ) ^ (M - 1)) * Topologies.ModularSignatures.chi4Nat a := by
  set b := 2 * M - a
  have hab : a + b = 2 * M := Nat.add_sub_of_le (le_of_lt ha_lt)
  have hb_odd : b % 2 = 1 := by
    have h0 : (a + b) % 2 = 0 := by rw [hab, Nat.mul_mod_right]
    rw [Nat.add_mod, ha_odd] at h0
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rw [hb0] at h0; norm_num at h0
    · exact hb1
  have ha4 := mod4_of_odd ha_odd
  have hb4 := mod4_of_odd hb_odd
  have hM_dm := Nat.div_add_mod M 2
  unfold Topologies.ModularSignatures.chi4Nat
  rw [ha_odd, hb_odd]
  rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1_mod
  · have hM_pos_q : 1 ≤ M / 2 := by linarith [hM1, hM_dm, hM0]
    have hM_sub : M - 1 = 2 * (M / 2 - 1) + 1 := by
      apply Nat.sub_eq_of_eq_add
      linarith [hM_dm, hM0, Nat.sub_add_cancel hM_pos_q]
    have hpow : (-1 : ℤ) ^ (M - 1) = -1 := by rw [hM_sub, pow_add, pow_mul]; norm_num
    have hsum4 : (a % 4 + b % 4) % 4 = 0 := by
      rw [← Nat.add_mod, hab, show 2 * M = (M / 2) * 4 by linarith [hM_dm, hM0], Nat.mul_mod_left]
    rw [hpow]
    rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
    · rw [ha1, hb1] at hsum4; norm_num at hsum4
    · rw [ha1, hb3]; norm_num
    · rw [ha3, hb1]; norm_num
    · rw [ha3, hb3] at hsum4; norm_num at hsum4
  · have hM_sub : M - 1 = 2 * (M / 2) := by
      apply Nat.sub_eq_of_eq_add
      linarith [hM_dm, hM1_mod]
    have hpow : (-1 : ℤ) ^ (M - 1) = 1 := by rw [hM_sub, pow_mul]; norm_num
    have hsum4 : (a % 4 + b % 4) % 4 = 2 := by
      rw [← Nat.add_mod, hab, show 2 * M = 2 + (M / 2) * 4 by linarith [hM_dm, hM1_mod],
        Nat.add_mul_mod_self_right]
    rw [hpow]
    rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
    · rw [ha1, hb1]; norm_num
    · rw [ha1, hb3] at hsum4; norm_num at hsum4
    · rw [ha3, hb1] at hsum4; norm_num at hsum4
    · rw [ha3, hb3]; norm_num

private theorem fibExec_mod2_period : ∀ n : ℕ, fibExec (n + 3) % 2 = fibExec n % 2 := by
  intro n
  have h : fibExec (n + 3) = fibExec n + (fibExec (n + 1)) * 2 := by
    show fibExec (n + 1) + (fibExec n + fibExec (n + 1)) = _
    ring
  rw [h, Nat.add_mul_mod_self_right]

private theorem fibExec_mod2_eq_mod3 (n : ℕ) : fibExec n % 2 = fibExec (n % 3) % 2 := by
  have hstep : ∀ q r : ℕ, fibExec (r + 3 * q) % 2 = fibExec r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 3 * (q + 1) = (r + 3 * q) + 3 by ring, fibExec_mod2_period, ih]
  conv_lhs => rw [← Nat.div_add_mod n 3, Nat.add_comm]
  exact hstep (n / 3) (n % 3)

/-- **Domain-Guarded Catalan Gear Teeth & Reflection Laws (`IdeasConvoContinued.pdf` p. 1 & p. 12):** -/
theorem fib_catalan_gear_and_mod4_parity_laws {n s a B_0 d : ℕ}
    (hn1 : 1 ≤ n) (_hd1 : 1 ≤ d) (ha_odd : a % 2 = 1) (ha_lt : a < 2 * fibExec n) :
    (2 ∣ fibExec n ↔ 3 ∣ n) ∧
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (B_0 * (fibExec n ^ d)) =
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ B_0 *
        ((Topologies.ModularSignatures.chi4Nat (fibExec n) : ℚ) ^ d) / (((fibExec n : ℚ) ^ (2 * d))) ∧
    Topologies.ModularSignatures.chi4Nat (fibReflectedEndpoint n s a) =
      ((-1 : ℤ) ^ (fibExec n + s - 1)) * Topologies.ModularSignatures.chi4Nat a ∧
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) =
      ((Topologies.ModularSignatures.chi4Nat a : ℚ) * (if n % 3 == 0 then -1 else 1)) /
        (((2 * fibExec n - a : ℕ) : ℚ) ^ 2) ∧
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec (n + 3) - a) *
        (((2 * fibExec n - a + 4 * fibExec (n + 1) : ℕ) : ℚ) ^ 2) =
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) *
        (((2 * fibExec n - a : ℕ) : ℚ) ^ 2) := by
  have hFn_pos : 1 ≤ fibExec n := fibExec_pos_of_pos hn1
  have h_div2_iff : 2 ∣ fibExec n ↔ 3 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, fibExec_mod2_eq_mod3]
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    rcases hr : n % 3 with _ | _ | _ | u
    · simp [fibExec]
    · simp [fibExec]
    · simp [fibExec]
    · rw [hr] at hlt3; linarith [hlt3]
  have h_mul_pow :
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (B_0 * (fibExec n ^ d)) =
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ B_0 *
          ((Topologies.ModularSignatures.chi4Nat (fibExec n) : ℚ) ^ d) / (((fibExec n : ℚ) ^ (2 * d))) := by
    rw [ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ_mul,
      catalanWeightQ_pow, mul_div_assoc']
  have h_refl :
      Topologies.ModularSignatures.chi4Nat (fibReflectedEndpoint n s a) =
        ((-1 : ℤ) ^ (fibExec n + s - 1)) * Topologies.ModularSignatures.chi4Nat a :=
    chi4Nat_two_mul_sub_odd (by linarith [hFn_pos]) ha_odd (by linarith [ha_lt])
  have h_s0 :
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) =
        ((Topologies.ModularSignatures.chi4Nat a : ℚ) * (if n % 3 == 0 then -1 else 1)) /
          (((2 * fibExec n - a : ℕ) : ℚ) ^ 2) := by
    unfold ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
    congr 1
    rw [chi4Nat_two_mul_sub_odd hFn_pos ha_odd ha_lt, Int.cast_mul, mul_comm]
    congr 1
    by_cases hn3 : n % 3 = 0
    · have h2d : 2 ∣ fibExec n := h_div2_iff.mpr (Nat.dvd_of_mod_eq_zero hn3)
      obtain ⟨k, hk⟩ := h2d
      have hk1 : 1 ≤ k := by linarith [hFn_pos, hk]
      have hsub : fibExec n - 1 = 2 * (k - 1) + 1 := by
        apply Nat.sub_eq_of_eq_add; linarith [hk, Nat.sub_add_cancel hk1]
      simp only [beq_iff_eq.mpr hn3, ↓reduceIte]
      rw [hsub, pow_add, pow_mul]; norm_num
    · have hnot2 : ¬ (2 ∣ fibExec n) := fun h => hn3 (Nat.mod_eq_zero_of_dvd (h_div2_iff.mp h))
      have hodd_F : fibExec n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (fibExec n) with h0 | h1
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot2
        · exact h1
      have hsub : fibExec n - 1 = 2 * (fibExec n / 2) := by
        apply Nat.sub_eq_of_eq_add; linarith [hodd_F, Nat.div_add_mod (fibExec n) 2]
      simp only [beq_false_of_ne hn3, Bool.false_eq_true, ↓reduceIte]
      rw [hsub, pow_mul]; norm_num
  have h_tooth :
      ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec (n + 3) - a) *
          (((2 * fibExec n - a + 4 * fibExec (n + 1) : ℕ) : ℚ) ^ 2) =
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (2 * fibExec n - a) *
          (((2 * fibExec n - a : ℕ) : ℚ) ^ 2) := by
    have hF3 : 2 * fibExec (n + 3) = 2 * fibExec n + 4 * fibExec (n + 1) := by
      show 2 * (fibExec (n + 1) + (fibExec n + fibExec (n + 1))) = _
      ring
    have hX_shift : 2 * fibExec (n + 3) - a = (2 * fibExec n - a) + 4 * fibExec (n + 1) := by
      apply Nat.sub_eq_of_eq_add
      linarith [hF3, Nat.sub_add_cancel (le_of_lt ha_lt)]
    set X_n := 2 * fibExec n - a
    have hXn_pos : 1 ≤ X_n := Nat.sub_pos_of_lt ha_lt
    have hXn_Q : ((X_n : ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast (show X_n ≠ 0 by linarith [hXn_pos]))
    have hX3_Q : (((X_n + 4 * fibExec (n + 1) : ℕ) : ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast (show X_n + 4 * fibExec (n + 1) ≠ 0 by linarith [hXn_pos]))
    rw [hX_shift]
    unfold ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
    rw [div_mul_cancel₀ _ hX3_Q, div_mul_cancel₀ _ hXn_Q]
    congr 1
    unfold Topologies.ModularSignatures.chi4Nat
    have hm2 : (X_n + 4 * fibExec (n + 1)) % 2 = X_n % 2 := by
      rw [show X_n + 4 * fibExec (n + 1) = X_n + (2 * fibExec (n + 1)) * 2 by ring,
        Nat.add_mul_mod_self_right]
    have hm4 : (X_n + 4 * fibExec (n + 1)) % 4 = X_n % 4 := by
      rw [mul_comm 4 _, Nat.add_mul_mod_self_right]
    rw [hm2, hm4]
  exact ⟨h_div2_iff, h_mul_pow, h_refl, h_s0, h_tooth⟩

private theorem fibExec_period_pair {m P : ℕ}
    (h0 : fibExec P % m = 0) (h1 : fibExec (P + 1) % m = 1 % m) :
    ∀ n : ℕ, fibExec (n + P) % m = fibExec n % m ∧ fibExec (n + 1 + P) % m = fibExec (n + 1) % m := by
  intro n
  induction n with
  | zero =>
    simp only [zero_add, fibExec, Nat.zero_mod, Nat.add_comm 1 P]
    exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hl : fibExec (k + 2 + P) = fibExec (k + P) + fibExec (k + 1 + P) := by
      rw [show k + 2 + P = (k + P) + 2 by ring, show k + 1 + P = (k + P) + 1 by ring]
      rfl
    have hr : fibExec (k + 2) = fibExec k + fibExec (k + 1) := rfl
    rw [hl, hr, Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]

private theorem fibExec_mod_period {m P : ℕ}
    (h0 : fibExec P % m = 0) (h1 : fibExec (P + 1) % m = 1 % m) (n : ℕ) :
    fibExec n % m = fibExec (n % P) % m := by
  have hmul : ∀ q r : ℕ, fibExec (r + P * q) % m = fibExec r % m := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + P * (q + 1) = (r + P * q) + P by ring,
        (fibExec_period_pair h0 h1 _).1, ih]
  conv_lhs => rw [← Nat.div_add_mod n P, Nat.add_comm]
  exact hmul (n / P) (n % P)

private theorem mod_eq_mul_of_coprime_le {a b m₁ m₂ : ℕ}
    (hcop : Nat.Coprime m₁ m₂) (hle : b ≤ a)
    (h1 : a % m₁ = b % m₁) (h2 : a % m₂ = b % m₂) :
    a % (m₁ * m₂) = b % (m₁ * m₂) := by
  have hdvd_diff : ∀ {m : ℕ}, a % m = b % m → m ∣ (a - b) := by
    intro m hm_eq
    have ha := Nat.div_add_mod a m
    have hb := Nat.div_add_mod b m
    rw [hm_eq] at ha
    have hq_le : b / m ≤ a / m := Nat.div_le_div_right hle
    refine ⟨a / m - b / m, ?_⟩
    apply Nat.sub_eq_of_eq_add
    have hmul_eq : m * (a / m - b / m) + m * (b / m) = m * (a / m) := by
      rw [← mul_add, Nat.sub_add_cancel hq_le]
    linarith [ha, hb, hmul_eq]
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd (hdvd_diff h1) (hdvd_diff h2)
  have ha_eq : a = b + k * (m₁ * m₂) := by
    have hsub := Nat.sub_add_cancel hle
    linarith [hk, hsub, mul_comm (m₁ * m₂) k]
  rw [ha_eq, Nat.add_mul_mod_self_right]

private theorem mod_eq_mul_of_coprime {a b m₁ m₂ : ℕ}
    (hcop : Nat.Coprime m₁ m₂)
    (h1 : a % m₁ = b % m₁) (h2 : a % m₂ = b % m₂) :
    a % (m₁ * m₂) = b % (m₁ * m₂) := by
  rcases le_total b a with hle | hle
  · exact mod_eq_mul_of_coprime_le hcop hle h1 h2
  · exact (mod_eq_mul_of_coprime_le hcop hle h1.symm h2.symm).symm

/-- **Small-Prime Ranks of Apparition (`z(2)=3, z(3)=4, z(5)=5, z(7)=8`) & Period-240 Mod-840 Return (`p. 52`):** -/
theorem fib_ranks_of_apparition_and_mod840_return (n k : ℕ) :
    (3 ∣ fibExec n ↔ 4 ∣ n) ∧
    (5 ∣ fibExec n ↔ 5 ∣ n) ∧
    (7 ∣ fibExec n ↔ 8 ∣ n) ∧
    (840 ∣ fibExec (120 * k)) ∧
    fibExec (n + 240) % 840 = fibExec n % 840 := by
  have hg8 : fibGearStep^[8] (0, 1) = (21, 34) := rfl
  have hg12 : fibGearStep^[12] (0, 1) = (144, 233) := rfl
  have hg16 : fibGearStep^[16] (0, 1) = (987, 1597) := rfl
  have hg20 : fibGearStep^[20] (0, 1) = (6765, 10946) := rfl
  have hF8 : fibExec 8 = 21 ∧ fibExec 9 = 34 := by
    have h := (fibGearStep_iter 8).symm.trans hg8; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hF12 : fibExec 12 = 144 ∧ fibExec 13 = 233 := by
    have h := (fibGearStep_iter 12).symm.trans hg12; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hF16 : fibExec 16 = 987 ∧ fibExec 17 = 1597 := by
    have h := (fibGearStep_iter 16).symm.trans hg16; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hF20 : fibExec 20 = 6765 ∧ fibExec 21 = 10946 := by
    have h := (fibGearStep_iter 20).symm.trans hg20; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hp3 := fun x => fibExec_mod_period (m := 3) (P := 8)
    (by rw [hF8.1]) (by rw [hF8.2]) x
  have hp5 := fun x => fibExec_mod_period (m := 5) (P := 20)
    (by rw [hF20.1]) (by rw [hF20.2]) x
  have hp7 := fun x => fibExec_mod_period (m := 7) (P := 16)
    (by rw [hF16.1]) (by rw [hF16.2]) x
  have hp8 := fun x => fibExec_mod_period (m := 8) (P := 12)
    (by rw [hF12.1]) (by rw [hF12.2]) x
  have h_app3 : ∀ m : ℕ, 3 ∣ fibExec m ↔ 4 ∣ m := by
    intro m
    have hp3_4 : ∀ r < 8, fibExec r % 3 = 0 ↔ r % 4 = 0 := by
      intro r hr
      have hv : fibExec r = (fibGearStep^[r] (0, 1)).1 := congrArg Prod.fst (fibGearStep_iter r).symm
      rw [hv]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | u
      · norm_num [Function.iterate_zero]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · norm_num [fibGearStep]
      · linarith [hr]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hp3 m,
      hp3_4 (m % 8) (Nat.mod_lt m (by norm_num)), Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 8)]
  have h_app5 : ∀ m : ℕ, 5 ∣ fibExec m ↔ 5 ∣ m := by
    intro m
    have hstep5 : ∀ r : ℕ, 5 ∣ fibExec (r + 5) ↔ 5 ∣ fibExec r := by
      intro r
      have h5 : fibExec (r + 5) = 5 * fibExec (r + 1) + 3 * fibExec r := by
        have h := fibExec_add r 4
        have hf4 : fibExec 4 = 3 ∧ fibExec 5 = 5 := ⟨rfl, rfl⟩
        rw [show r + 4 + 1 = r + 5 by ring, hf4.1, hf4.2] at h
        linarith [h]
      rw [h5, Nat.dvd_add_right (dvd_mul_right 5 _)]
      exact ⟨fun hd => (by norm_num : Nat.Coprime 5 3).dvd_of_dvd_mul_left hd,
        fun hd => dvd_mul_of_dvd_right hd 3⟩
    have hrem5 : ∀ q r : ℕ, 5 ∣ fibExec (r + 5 * q) ↔ 5 ∣ fibExec r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [show r + 5 * (q + 1) = (r + 5 * q) + 5 by ring, hstep5, ih]
    conv_lhs => rw [← Nat.div_add_mod m 5, Nat.add_comm]
    rw [hrem5 (m / 5) (m % 5), Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hlt5 : m % 5 < 5 := Nat.mod_lt m (by norm_num)
    rcases hr : m % 5 with _ | _ | _ | _ | _ | u
    · simp [fibExec]
    · simp [fibExec]
    · simp [fibExec]
    · simp [fibExec]
    · simp [fibExec]
    · rw [hr] at hlt5; linarith [hlt5]
  have h_app7 : ∀ m : ℕ, 7 ∣ fibExec m ↔ 8 ∣ m := by
    intro m
    have hstep8 : ∀ r : ℕ, 7 ∣ fibExec (r + 8) ↔ 7 ∣ fibExec r := by
      intro r
      have h8 := fibExec_add r 7
      have hf7 : fibExec 7 = 13 ∧ fibExec 8 = 21 := ⟨rfl, hF8.1⟩
      rw [show r + 7 + 1 = r + 8 by ring, hf7.1, hf7.2] at h8
      have hrew : fibExec (r + 8) = 13 * fibExec r + 7 * (3 * fibExec (r + 1)) := by linarith [h8]
      rw [hrew, Nat.dvd_add_left (dvd_mul_right 7 _)]
      exact ⟨fun hd => (by norm_num : Nat.Coprime 7 13).dvd_of_dvd_mul_left hd,
        fun hd => dvd_mul_of_dvd_right hd 13⟩
    have hrem8 : ∀ q r : ℕ, 7 ∣ fibExec (r + 8 * q) ↔ 7 ∣ fibExec r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [show r + 8 * (q + 1) = (r + 8 * q) + 8 by ring, hstep8, ih]
    conv_lhs => rw [← Nat.div_add_mod m 8, Nat.add_comm]
    rw [hrem8 (m / 8) (m % 8), Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hlt8 : m % 8 < 8 := Nat.mod_lt m (by norm_num)
    have hv : fibExec (m % 8) = (fibGearStep^[m % 8] (0, 1)).1 :=
      congrArg Prod.fst (fibGearStep_iter (m % 8)).symm
    rw [hv]
    rcases hr : m % 8 with _ | _ | _ | _ | _ | _ | _ | _ | u
    · norm_num [Function.iterate_zero]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · norm_num [fibGearStep]
    · rw [hr] at hlt8; linarith [hlt8]
  have h120_div : 840 ∣ fibExec (120 * k) := by
    have hd8 : 8 ∣ fibExec (120 * k) := by
      rw [Nat.dvd_iff_mod_eq_zero, hp8 (120 * k), show 120 * k = (10 * k) * 12 by ring,
        Nat.mul_mod_left]; rfl
    have hd3 : 3 ∣ fibExec (120 * k) := (h_app3 _).mpr ⟨30 * k, by ring⟩
    have hd5 : 5 ∣ fibExec (120 * k) := (h_app5 _).mpr ⟨24 * k, by ring⟩
    have hd7 : 7 ∣ fibExec (120 * k) := (h_app7 _).mpr ⟨15 * k, by ring⟩
    revert hd8 hd3 hd5 hd7
    generalize fibExec (120 * k) = C
    intro hd8 hd3 hd5 hd7
    have hd24 : 24 ∣ C := by
      have h := (by norm_num : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd hd8 hd3
      rwa [show 8 * 3 = 24 by norm_num] at h
    have hd120 : 120 ∣ C := by
      have h := (by norm_num : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd hd24 hd5
      rwa [show 24 * 5 = 120 by norm_num] at h
    have hd840 := (by norm_num : Nat.Coprime 120 7).mul_dvd_of_dvd_of_dvd hd120 hd7
    rwa [show 120 * 7 = 840 by norm_num] at hd840
  have h240_ret : fibExec (n + 240) % 840 = fibExec n % 840 := by
    have hm8 : fibExec (n + 240) % 8 = fibExec n % 8 := by
      rw [hp8 (n + 240), hp8 n, show n + 240 = n + 20 * 12 by ring, Nat.add_mul_mod_self_right]
    have hm3 : fibExec (n + 240) % 3 = fibExec n % 3 := by
      rw [hp3 (n + 240), hp3 n, show n + 240 = n + 30 * 8 by ring, Nat.add_mul_mod_self_right]
    have hm5 : fibExec (n + 240) % 5 = fibExec n % 5 := by
      rw [hp5 (n + 240), hp5 n, show n + 240 = n + 12 * 20 by ring, Nat.add_mul_mod_self_right]
    have hm7 : fibExec (n + 240) % 7 = fibExec n % 7 := by
      rw [hp7 (n + 240), hp7 n, show n + 240 = n + 15 * 16 by ring, Nat.add_mul_mod_self_right]
    revert hm8 hm3 hm5 hm7
    generalize fibExec (n + 240) = A, fibExec n = B
    intro hm8 hm3 hm5 hm7
    have hm24 := mod_eq_mul_of_coprime (by norm_num : Nat.Coprime 8 3) hm8 hm3
    rw [show 8 * 3 = 24 by norm_num] at hm24
    have hm120 := mod_eq_mul_of_coprime (by norm_num : Nat.Coprime 24 5) hm24 hm5
    rw [show 24 * 5 = 120 by norm_num] at hm120
    have hm840 := mod_eq_mul_of_coprime (by norm_num : Nat.Coprime 120 7) hm120 hm7
    rwa [show 120 * 7 = 840 by norm_num] at hm840
  exact ⟨h_app3 n, h_app5 n, h_app7 n, h120_div, h240_ret⟩

/-- **`P_n+1` Part II Version 17 (Fibonacci-Indexed `P_{n+1}` Phase & Temporal-Persistence Mutually Exclusive Locks):** -/
theorem fib_indexed_pnPlusOne_phase_and_temporal_locks {q z_q k a : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hz3 : 3 ≤ z_q)
    (h_app : ∀ m : ℕ, q ∣ fibExec m ↔ z_q ∣ m)
    (hk2 : 2 ≤ k) (ha : a ≤ 2 * fibExec k) :
    ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 =
      (if z_q ∣ k then 1 else 2) ∧
    ((q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) ↔
      (q ∣ (2 * fibExec k - a) ∧ z_q ∣ (k - 1))) ∧
    ¬ (z_q ∣ k ∧ z_q ∣ (k - 1)) := by
  have hq_odd : (q % 2 == 0) = false := by
    have h := hq.eq_two_or_odd.resolve_left (by linarith [hq3])
    rw [h]; rfl
  have hcop_q2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hd => by
    linarith [hq3, Nat.le_of_dvd (by norm_num : 0 < 2) hd]
  have hFk_pos : 1 ≤ fibExec k := fibExec_pos_of_pos (by linarith [hk2])
  have h_phase :
      ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 =
        if z_q ∣ k then 1 else 2 := by
    unfold ExactSpeciesBridge.bilateralOddMURPhaseCount
    rw [hq_odd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
      (by linarith [hFk_pos] : 1 ≤ 2 * fibExec k) hq.two_le
    have h1_iff : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * fibExec k) q ↔
        z_q ∣ k := by
      rw [← h_app k]
      constructor
      · intro h1
        have hq_pow : q ∣ q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * fibExec k) q := by
          simpa only [pow_one] using pow_dvd_pow q h1
        have hdvd2 : q ∣ 2 * fibExec k := dvd_trans hq_pow hspec.1
        exact hcop_q2.dvd_of_dvd_mul_left hdvd2
      · intro hdvd
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hspec
        exact hspec.2 (dvd_mul_of_dvd_right hdvd 2)
    by_cases hzk : z_q ∣ k
    · simp [hzk, h1_iff.mpr hzk]
    · have hnot1 : ¬ (1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * fibExec k) q) :=
        fun h => hzk (h1_iff.mp h)
      simp [hzk, hnot1]
  have h_persist :
      (q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) ↔
        (q ∣ (2 * fibExec k - a) ∧ z_q ∣ (k - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk2).symm⟩
    have hsub_id : 2 * fibExec (m + 3) - a = (2 * fibExec (m + 2) - a) + 2 * fibExec (m + 1) := by
      have hf3 : fibExec (m + 3) = fibExec (m + 1) + fibExec (m + 2) := rfl
      apply Nat.sub_eq_of_eq_add
      linarith [hf3, Nat.sub_add_cancel ha]
    have hk_pred : m + 2 - 1 = m + 1 := rfl
    rw [hk_pred, hsub_id, ← h_app (m + 1)]
    refine and_congr_right fun hd0 => ?_
    rw [Nat.dvd_add_right hd0]
    exact ⟨fun hd => hcop_q2.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd 2⟩
  have h_excl : ¬ (z_q ∣ k ∧ z_q ∣ (k - 1)) := by
    rintro ⟨hdk, hdk1⟩
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith [hk2])
    rw [← hk_eq] at hdk
    have hd1 : z_q ∣ 1 := (Nat.dvd_add_right hdk1).mp hdk
    linarith [hz3, Nat.le_of_dvd (by norm_num : 0 < 1) hd1]
  exact ⟨h_phase, h_persist, h_excl⟩

end

end ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions
