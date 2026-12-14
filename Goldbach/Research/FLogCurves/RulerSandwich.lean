module

public import Goldbach.Research.FLogCurves.RulerCuts
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open ExactFlickerTheorem.Goldbach.limits.PureNDyadicPrimeSupply (centralBinomial)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- The binomial factor lost on replacing the double factorial index by a square. -/
theorem central_factor (m : ℕ) :
    flexp (2*m) = centralBinomial m * (flexp m)^2 := by
  rw [flexp_eq_factorial, flexp_eq_factorial, centralBinomial, two_mul,
    pow_two, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]

theorem central_range (m : ℕ) :
    2^m ≤ centralBinomial m ∧ centralBinomial m ≤ 4^m := by
  change 2^m ≤ m.centralBinom ∧ m.centralBinom ≤ 4^m
  refine ⟨?_, Nat.centralBinom_le_four_pow m⟩
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [pow_succ, Nat.succ_mul_centralBinom_succ]
    calc
      _ = (2*(k+1))*2^k := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by linarith) ih

theorem factorial_square_band (m : ℕ) :
    2^m * (flexp m)^2 ≤ flexp (2*m) ∧ flexp (2*m) ≤ 4^m * (flexp m)^2 := by
  rw [central_factor]
  exact ⟨Nat.mul_le_mul_right _ (central_range m).1,
    Nat.mul_le_mul_right _ (central_range m).2⟩

theorem square_factorial_sandwich (X : ℕ) : flog X / 2 ≤ sqFlog X ∧ sqFlog X ≤ flog X := by
  refine ⟨?_, flog_mono (Nat.sqrt_le_self X)⟩
  obtain rfl | hx := Nat.eq_zero_or_pos X
  · exact le_rfl
  let m := flog X / 2
  apply (sqFlog_galois hx m).mp
  exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)).trans
    ((factorial_square_band m).1.trans ((flog_galois hx _).mpr (Nat.mul_div_le _ _)))

/-- Directly invert both inequalities from the binary-depth product sandwich. -/
theorem binary_depth_cut {X : ℕ} (hx : 0 < X) (k : ℕ) :
    (8^k * (flexp k * ∏ i ∈ Finset.Icc 1 k, binDepth i) ≤ X → k ≤ plog X) ∧
    (k ≤ plog X → flexp k * (∏ i ∈ Finset.Icc 1 k, binDepth i) ≤ 10^k * X) := by
  obtain ⟨hl, _, hu⟩ := pexp_flexp_integer_sandwich k
  exact ⟨fun h => (plog_galois hx k).mp (hu.trans h),
    fun h => hl.trans (Nat.mul_le_mul_left _ ((plog_galois hx k).mpr h))⟩

/-- The next native prime cannot skip any known larger prime. -/
theorem next_native_le {k p : ℕ} (hp : p.Prime) (hlt : nativePrimeAt k < p) :
    nativePrimeAt (k+1) ≤ p := by
  obtain ⟨j,hj⟩ := genPrimeAt_surj_prime hp
  rw [genPrimeAt_eq_nativePrimeAt] at hj
  rw [← hj] at hlt ⊢
  exact nativePrimeAt_is_strictMono.monotone (nativePrimeAt_is_strictMono.lt_iff_lt.mp hlt)

theorem small_prime_pairs (k : ℕ) (hk : k < 8) :
    nativePrimeAt k ≤ (2*k+1) * (2*k+2) := by
  have h0 : nativePrimeAt 0 ≤ 2 := le_rfl
  have h1 := next_native_le (k := 0) Nat.prime_three (by linarith)
  have h2 := next_native_le (k := 1) Nat.prime_five (by linarith)
  have h3 := next_native_le (k := 2) Nat.prime_seven (by linarith)
  have h4 := next_native_le (k := 3) Nat.prime_eleven (by linarith)
  have h5 := next_native_le (k := 4) (p := 13) (by norm_num) (by linarith)
  have h6 := next_native_le (k := 5) (p := 17) (by norm_num) (by linarith)
  have h7 := next_native_le (k := 6) (p := 19) (by norm_num) (by linarith)
  norm_num at h1 h2 h3 h4 h5 h6 h7
  interval_cases k <;> norm_num <;> linarith

theorem depth_pair_cap {k : ℕ} (hk : 8 ≤ k) : 4 * binDepth (k+1) ≤ 2*k+1 := by
  have hp : ∀ j : ℕ, 4 ≤ j → 4*(j+1)+1 ≤ 2*2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [pow_succ]; linarith
  have h := (binDepth_bounds (Nat.succ_pos k)).1
  by_cases hb : 4 ≤ binDepth (k+1) - 1
  · linarith [hp _ hb, Nat.sub_add_cancel (binDepth_pos (k+1))]
  · linarith [Nat.sub_add_cancel (binDepth_pos (k+1))]

theorem native_pair_cap (k : ℕ) : nativePrimeAt k ≤ (2*k+1)*(2*k+2) := by
  rcases lt_or_ge k 8 with hk | hk
  · exact small_prime_pairs k hk
  calc
    _ ≤ _ := nativePrimeAt_binaryDepth_upper k
    _ = 4*binDepth (k+1)*(2*k+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (depth_pair_cap hk)

theorem primorial_double_factorial_index (k : ℕ) : pexp k ≤ flexp (2*k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pexp_step]
    apply (Nat.mul_le_mul ih (native_pair_cap k)).trans
    rw [flexp_eq_factorial, flexp_eq_factorial, show 2*(k+1) = 2*k+1+1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    exact le_of_eq (by ring)

/-- The inverse separation costs at most a factor two, including the first marks. -/
theorem inverse_ruler_sandwich {X : ℕ} (hx : 0 < X) :
    flog X / 2 ≤ plog X ∧ plog X + 1 ≤ flog X := by
  refine ⟨(plog_galois hx _).mp ?_, plog_lt_flog hx⟩
  exact (primorial_double_factorial_index _).trans
    ((flog_galois hx _).mpr (Nat.mul_div_le _ _))

theorem square_inverse_sandwich {X : ℕ} (hx : 0 < X) :
    sqFlog X / 2 ≤ sqPlog X ∧ sqPlog X + 1 ≤ sqFlog X :=
  inverse_ruler_sandwich (Nat.sqrt_pos.mpr hx)

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
