module

public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
public import TwinPrimes.SignedPolignacTwinBridge
public import TwinPrimes.TwinSegmentRelayAndBisection
public import TwinPrimes.TwinLowerRailSquareImmunityWeld
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SignedPolignacPsiCorrelationBridge

open Complex Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH9.1`): FINITE-CUTOFF POLIGNAC / TWIN SHIFTED CORRELATION
--                       & POST-`!0` SIGNED OMC TARGET PAIR BRIDGE
-- ============================================================================

/-- Depth-1 primary-prime von Mangoldt weight `Λ_1(n) = log n` if `n` is prime, else `0`. -/
noncomputable def depthOneVonMangoldtR (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Higher prime-power von Mangoldt weight `Λ_{≥2}(n) = Λ(n) - Λ_1(n)`. -/
noncomputable def higherPowerVonMangoldtR (n : ℕ) : ℝ :=
  if n.Prime then 0 else singleSourceVonMangoldtR n

/-- Even-depth prime-power von Mangoldt weight `Λ_even(n)` supported strictly on `n = p^{2m}`. -/
noncomputable def evenDepthVonMangoldtR (n : ℕ) : ℝ :=
  if isEvenPrimePow n then singleSourceVonMangoldtR n else 0

/-- Classical Hardy–Littlewood shifted von Mangoldt correlation at shift `E`:
    `J_E(x) = ∑_{1 ≤ n ≤ x} Λ(n) Λ(n + E)` (Twin Primes at `E = 2`). -/
noncomputable def shiftedVonMangoldtCorr (E x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, singleSourceVonMangoldtR n * singleSourceVonMangoldtR (n + E)

/-- Depth-1 primary-prime shifted correlation `T_E(x) = ∑_{p ≤ x, p+E prime} log p * log (p + E)`. -/
noncomputable def shiftedPrimeCorr (E x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, depthOneVonMangoldtR n * depthOneVonMangoldtR (n + E)

/-- Arithmetic-progression Chebyshev sum `ψ(x; q, a)` on `#119`'s single-source carrier. -/
noncomputable def psiAP (q a x : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q)),
    (singleSourceVonMangoldtR n : ℂ)

/-- Arithmetic-progression depth-1 prime sum `ϑ(x; q, a)`. -/
noncomputable def thetaAP (q a x : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q)),
    (Real.log (p : ℝ) : ℂ)

/-- Arithmetic-progression odd-depth `≥ 3` remainder sum `R_{q,a,odd≥3}(x)`. -/
noncomputable def oddDepthGeThreeAP (q a x : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => isOddPrimePowGeThree n ∧ (n : ZMod q) = (a : ZMod q)),
    (singleSourceVonMangoldtR n : ℂ)

private theorem singleSourceVonMangoldtR_eq_vm (n : ℕ) :
    singleSourceVonMangoldtR n = ArithmeticFunction.vonMangoldt n :=
  singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1 n

private theorem singleSourceVonMangoldtR_nonneg (n : ℕ) : 0 ≤ singleSourceVonMangoldtR n := by
  rw [singleSourceVonMangoldtR_eq_vm]; exact ArithmeticFunction.vonMangoldt_nonneg

private theorem singleSourceVonMangoldtR_le_log (n : ℕ) :
    singleSourceVonMangoldtR n ≤ Real.log (n : ℝ) := by
  rw [singleSourceVonMangoldtR_eq_vm]; exact ArithmeticFunction.vonMangoldt_le_log

private theorem singleSourceVonMangoldtR_eq_add_split (n : ℕ) :
    singleSourceVonMangoldtR n = depthOneVonMangoldtR n + higherPowerVonMangoldtR n := by
  unfold depthOneVonMangoldtR higherPowerVonMangoldtR
  by_cases hp : n.Prime
  · simp only [hp, ↓reduceIte, add_zero]
    rw [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ↓reduceIte, zero_add]

private theorem depthOneVonMangoldtR_nonneg (n : ℕ) : 0 ≤ depthOneVonMangoldtR n := by
  unfold depthOneVonMangoldtR
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

private theorem higherPowerVonMangoldtR_nonneg (n : ℕ) : 0 ≤ higherPowerVonMangoldtR n := by
  unfold higherPowerVonMangoldtR
  split_ifs
  · exact le_rfl
  · exact singleSourceVonMangoldtR_nonneg n

private theorem sum_higherPower_le_sqrt_mul_log {N : ℕ} (hN : 2 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, higherPowerVonMangoldtR m) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have h1 := (psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv (1 : DirichletCharacter ℂ 1)).1 N hN
  have hdiff_eq : psiChi (1 : DirichletCharacter ℂ 1) N - thetaDepthOneChi (1 : DirichletCharacter ℂ 1) N =
      ((∑ m ∈ Finset.Icc 1 N, higherPowerVonMangoldtR m : ℝ) : ℂ) := by
    unfold psiChi thetaDepthOneChi
    have hch : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := fun m => by
      have hm : (m : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hm, map_one]
    simp_rw [hch, one_mul]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [singleSourceVonMangoldtR_eq_add_split m]
    unfold depthOneVonMangoldtR higherPowerVonMangoldtR
    by_cases hp : m.Prime
    · simp only [hp, ↓reduceIte, add_zero, sub_self, Complex.ofReal_zero]
    · simp only [hp, ↓reduceIte, zero_add, sub_zero]
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun m _ => higherPowerVonMangoldtR_nonneg m)] at h1
  exact h1

/-- **`GRH9.1` (Exact Shifted Correlation Split, Post-`!0` Signed OMC Target Witness, & `GRH8` Cap):**
    For every shift `E ≥ 1` and cutoff `x : ℕ`:
    1. Every nonzero term `n ∈ [1, x]` of `shiftedPrimeCorr E x` certifies BOTH `Nat.Prime n`,
       `Nat.Prime (n + E)`, AND `#149`'s post-`!0` `IsSignedOMCTargetPair (E : ℤ) (n + E)` with
       `(E : ℤ) < ((n + E : ℕ) : ℤ)` and `signedOMCComplement E (n + E) = -(n : ℤ)`;
    2. `0 ≤ shiftedPrimeCorr E x ≤ shiftedVonMangoldtCorr E x`;
    3. For all `2 ≤ x + E`, the prime-power contamination satisfies the exact elementary cap
       `shiftedVonMangoldtCorr E x - shiftedPrimeCorr E x ≤ 2 * √(x + E) * (log (x + E))^2`. -/
theorem shiftedVonMangoldtCorr_split_and_signedOMCPair_bridge (E x : ℕ) (hE : 1 ≤ E) :
    (∀ n ∈ Finset.Icc 1 x, depthOneVonMangoldtR n * depthOneVonMangoldtR (n + E) ≠ 0 →
      Nat.Prime n ∧ Nat.Prime (n + E) ∧ IsSignedOMCTargetPair (E : ℤ) (n + E) ∧
      (E : ℤ) < ((n + E : ℕ) : ℤ) ∧ signedOMCComplement (E : ℤ) ((n + E : ℕ) : ℤ) = -(n : ℤ)) ∧
    0 ≤ shiftedPrimeCorr E x ∧
    shiftedPrimeCorr E x ≤ shiftedVonMangoldtCorr E x ∧
    (2 ≤ x + E →
      shiftedVonMangoldtCorr E x - shiftedPrimeCorr E x ≤
        2 * Real.sqrt ((x + E : ℕ) : ℝ) * (Real.log ((x + E : ℕ) : ℝ)) ^ 2) := by
  have hpos_wit : ∀ n ∈ Finset.Icc 1 x, depthOneVonMangoldtR n * depthOneVonMangoldtR (n + E) ≠ 0 →
      Nat.Prime n ∧ Nat.Prime (n + E) ∧ IsSignedOMCTargetPair (E : ℤ) (n + E) ∧
      (E : ℤ) < ((n + E : ℕ) : ℤ) ∧ signedOMCComplement (E : ℤ) ((n + E : ℕ) : ℤ) = -(n : ℤ) := by
    intro n hn hne
    have h1 : depthOneVonMangoldtR n ≠ 0 := left_ne_zero_of_mul hne
    have h2 : depthOneVonMangoldtR (n + E) ≠ 0 := right_ne_zero_of_mul hne
    have hpn : n.Prime := by
      by_contra hnp; unfold depthOneVonMangoldtR at h1; simp only [hnp, ↓reduceIte] at h1; exact h1 rfl
    have hpnE : (n + E).Prime := by
      by_contra hnp; unfold depthOneVonMangoldtR at h2; simp only [hnp, ↓reduceIte] at h2; exact h2 rfl
    have hcomp : signedOMCComplement (E : ℤ) ((n + E : ℕ) : ℤ) = -(n : ℤ) := by
      unfold signedOMCComplement; push_cast; ring
    have hpair : IsSignedOMCTargetPair (E : ℤ) (n + E) := by
      unfold IsSignedOMCTargetPair
      refine ⟨hpnE, ?_⟩
      rw [hcomp, Int.natAbs_neg, Int.natAbs_natCast]
      exact hpn
    have hgt : (E : ℤ) < ((n + E : ℕ) : ℤ) := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      push_cast; linarith
    exact ⟨hpn, hpnE, hpair, hgt, hcomp⟩
  have hT_nn : 0 ≤ shiftedPrimeCorr E x :=
    Finset.sum_nonneg fun n _ => mul_nonneg (depthOneVonMangoldtR_nonneg n) (depthOneVonMangoldtR_nonneg (n + E))
  have hdiff_id : shiftedVonMangoldtCorr E x - shiftedPrimeCorr E x =
      ∑ n ∈ Finset.Icc 1 x,
        (higherPowerVonMangoldtR n * singleSourceVonMangoldtR (n + E) +
         depthOneVonMangoldtR n * higherPowerVonMangoldtR (n + E)) := by
    unfold shiftedVonMangoldtCorr shiftedPrimeCorr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [singleSourceVonMangoldtR_eq_add_split n, singleSourceVonMangoldtR_eq_add_split (n + E)]; ring
  have hT_le_J : shiftedPrimeCorr E x ≤ shiftedVonMangoldtCorr E x := by
    have hnn : 0 ≤ shiftedVonMangoldtCorr E x - shiftedPrimeCorr E x := by
      rw [hdiff_id]
      exact Finset.sum_nonneg fun n _ => add_nonneg
        (mul_nonneg (higherPowerVonMangoldtR_nonneg n) (singleSourceVonMangoldtR_nonneg (n + E)))
        (mul_nonneg (depthOneVonMangoldtR_nonneg n) (higherPowerVonMangoldtR_nonneg (n + E)))
    linarith
  refine ⟨hpos_wit, hT_nn, hT_le_J, fun hxE2 => ?_⟩
  have hlog_nn : 0 ≤ Real.log ((x + E : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by linarith : 1 ≤ x + E))
  have hterm_le : ∀ n ∈ Finset.Icc 1 x,
      higherPowerVonMangoldtR n * singleSourceVonMangoldtR (n + E) +
      depthOneVonMangoldtR n * higherPowerVonMangoldtR (n + E) ≤
      (higherPowerVonMangoldtR n + higherPowerVonMangoldtR (n + E)) * Real.log ((x + E : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
    have hle1 : singleSourceVonMangoldtR (n + E) ≤ Real.log ((x + E : ℕ) : ℝ) :=
      (singleSourceVonMangoldtR_le_log (n + E)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast (by linarith : n + E ≤ x + E)))
    have hle2 : depthOneVonMangoldtR n ≤ Real.log ((x + E : ℕ) : ℝ) := by
      have h1 : depthOneVonMangoldtR n ≤ singleSourceVonMangoldtR n := by
        rw [singleSourceVonMangoldtR_eq_add_split n]; linarith [higherPowerVonMangoldtR_nonneg n]
      exact h1.trans ((singleSourceVonMangoldtR_le_log n).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast (by linarith : n ≤ x + E))))
    have hm1 := mul_le_mul_of_nonneg_left hle1 (higherPowerVonMangoldtR_nonneg n)
    have hm2 := mul_le_mul_of_nonneg_right hle2 (higherPowerVonMangoldtR_nonneg (n + E))
    linarith
  have hsum1 : (∑ n ∈ Finset.Icc 1 x, higherPowerVonMangoldtR n) ≤
      ∑ m ∈ Finset.Icc 1 (x + E), higherPowerVonMangoldtR m :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by linarith [(Finset.mem_Icc.mp hn).2]⟩)
      (fun m _ _ => higherPowerVonMangoldtR_nonneg m)
  have hsum2 : (∑ n ∈ Finset.Icc 1 x, higherPowerVonMangoldtR (n + E)) ≤
      ∑ m ∈ Finset.Icc 1 (x + E), higherPowerVonMangoldtR m := by
    have himg : (Finset.Icc 1 x).image (fun n => n + E) ⊆ Finset.Icc 1 (x + E) := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hn).1], by linarith [(Finset.mem_Icc.mp hn).2]⟩
    have h_eq : (∑ n ∈ Finset.Icc 1 x, higherPowerVonMangoldtR (n + E)) =
        ∑ m ∈ (Finset.Icc 1 x).image (fun n => n + E), higherPowerVonMangoldtR m := by
      symm; exact Finset.sum_image (fun a _ b _ hab => by linarith)
    rw [h_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun m _ _ => higherPowerVonMangoldtR_nonneg m)
  have hcap := sum_higherPower_le_sqrt_mul_log hxE2
  rw [hdiff_id]
  calc ∑ n ∈ Finset.Icc 1 x,
        (higherPowerVonMangoldtR n * singleSourceVonMangoldtR (n + E) +
         depthOneVonMangoldtR n * higherPowerVonMangoldtR (n + E))
      ≤ ∑ n ∈ Finset.Icc 1 x,
          (higherPowerVonMangoldtR n + higherPowerVonMangoldtR (n + E)) * Real.log ((x + E : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((∑ n ∈ Finset.Icc 1 x, higherPowerVonMangoldtR n) +
          (∑ n ∈ Finset.Icc 1 x, higherPowerVonMangoldtR (n + E))) * Real.log ((x + E : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ (Real.sqrt ((x + E : ℕ) : ℝ) * Real.log ((x + E : ℕ) : ℝ) +
          Real.sqrt ((x + E : ℕ) : ℝ) * Real.log ((x + E : ℕ) : ℝ)) * Real.log ((x + E : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    _ = 2 * Real.sqrt ((x + E : ℕ) : ℝ) * (Real.log ((x + E : ℕ) : ℝ)) ^ 2 := by ring

-- ============================================================================
-- SECTION 2 (`GRH9.2`): LOWER-RAIL EVEN-DEPTH VANISHING & `#149` WHEEL IMMUNITY
-- ============================================================================

/-- **`GRH9.2` (Exact Lower-Rail `6k - 1` Even-Depth Vanishing & `#149` `8/8` Wheel Weld):**
    Unites `#117`/`#142` (`pos_six_k_add_five_not_sq`), `#149` (`twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync`),
    and `GRH8` (`isEvenPrimePow`):
    1. Every lower-rail twin coordinate `TwinMinus k = 6k - 1` (`k ≥ 1`) is NEVER an even prime power,
       so `evenDepthVonMangoldtR (TwinMinus k) = 0` identically;
    2. The lower-rail even-depth correlation contribution vanishes identically at every `k ≥ 1`;
    3. All `8 / 8` Mod-30 wheel lanes remain 100% immune to 30-rough Negative-PseudoPrime pure-square
       obstructions on the post-`!0` Twin-Prime ray (`E = 2`). -/
theorem twin_lowerRail_evenDepth_vanishes_and_wheel_immunity :
    (∀ k : ℕ, 1 ≤ k → ¬ isEvenPrimePow (TwinMinus k) ∧ evenDepthVonMangoldtR (TwinMinus k) = 0 ∧
      evenDepthVonMangoldtR (TwinMinus k) * singleSourceVonMangoldtR (TwinPlus k) = 0) ∧
    (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes 2)).card = 8 ∧
    (∀ (p_1 T : ℕ), Membership.mem mod30WheelLanes ((p_1 : ℤ) % 30) →
      Ne (T % 2) 0 → Ne (T % 3) 0 → Ne (T % 5) 0 →
      Ne (signedOMCComplement 2 (p_1 : ℤ)) (-((T * T : ℕ) : ℤ))) := by
  have hrail : ∀ k : ℕ, 1 ≤ k → ¬ isEvenPrimePow (TwinMinus k) ∧ evenDepthVonMangoldtR (TwinMinus k) = 0 ∧
      evenDepthVonMangoldtR (TwinMinus k) * singleSourceVonMangoldtR (TwinPlus k) = 0 := by
    intro k hk
    have hnot : ¬ isEvenPrimePow (TwinMinus k) := by
      rintro ⟨p, m, _, _, hEq⟩
      have hkm : TwinMinus k = 6 * (k - 1) + 5 := by
        unfold TwinMinus
        cases k with
        | zero => linarith
        | succ j =>
          simp only [Nat.add_sub_cancel]
          have h6 : 6 * (j + 1) = (6 * j + 5) + 1 := by ring
          rw [h6, Nat.add_sub_cancel]
      have hsq : 6 * (k - 1) + 5 = (p ^ m) * (p ^ m) := by
        rw [← hkm, hEq, show 2 * m = m + m by ring, pow_add]
      exact pos_six_k_add_five_not_sq (k - 1) (p ^ m) hsq
    have hzero : evenDepthVonMangoldtR (TwinMinus k) = 0 := by
      unfold evenDepthVonMangoldtR; simp only [hnot, ↓reduceIte]
    exact ⟨hnot, hzero, by rw [hzero, zero_mul]⟩
  exact ⟨hrail, twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync.1,
    twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync.2.1⟩

-- ============================================================================
-- SECTION 3 (`GRH9.3`–`GRH9.4`): CHARACTER ORTHOGONALITY AP FOLDING &
--                                MOD-6 TWIN-RAIL EXACT EVEN-DEPTH CANCELLATION
-- ============================================================================

/-- **`GRH9.3` (Finite-Cutoff Character Orthogonality & `GRH8` 3-Way AP Folding):**
    For every modulus `q ≥ 1`, unit residue `a : ZMod q` (`IsUnit a`), and cutoff `x : ℕ`:
    1. Exact orthogonality: `psiAP q a.val x = (φ(q) : ℂ)⁻¹ * ∑ χ, χ a⁻¹ * psiChi χ x`;
    2. Exact `GRH8` 3-way even-depth folding on arithmetic progressions:
       `psiAP q a.val x = thetaAP q a.val x + (φ(q) : ℂ)⁻¹ * (∑ χ, χ a⁻¹ * psiChi (χ^2) (√x)) + oddDepthGeThreeAP q a.val x`. -/
theorem psiAP_charOrthogonality_and_evenDepth_folding {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (x : ℕ) :
    psiAP q a.val x =
      ((Nat.totient q : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi χ x ∧
    psiAP q a.val x =
      thetaAP q a.val x +
      ((Nat.totient q : ℂ)⁻¹) * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi (χ ^ 2) (Nat.sqrt x)) +
      oddDepthGeThreeAP q a.val x := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have ha_cast : ((a.val : ℕ) : ZMod q) = a := ZMod.natCast_zmod_val a
  have horth : ∀ (S : Finset ℕ) (w : ℕ → ℂ),
      (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = (a.val : ZMod q)), w n) =
      ((Nat.totient q : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (∑ n ∈ S, χ (n : ZMod q) * w n) := by
    intro S w
    have hcomm : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (∑ n ∈ S, χ (n : ZMod q) * w n)) =
        ∑ n ∈ S, ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q) * w n := by
      simp_rw [Finset.mul_sum, ← mul_assoc]; exact Finset.sum_comm
    have hinner : ∀ n ∈ S, (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q) * w n) =
        if (n : ZMod q) = (a.val : ZMod q) then (Nat.totient q : ℂ) * w n else 0 := by
      intro n _
      rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q), ha_cast]
      by_cases h : (n : ZMod q) = a
      · simp [h]
      · have hne : a ≠ (n : ZMod q) := fun he => h he.symm
        simp [h, hne]
    rw [hcomm, Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
      ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul]
  have hpsi : psiAP q a.val x = ((Nat.totient q : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi χ x := by
    unfold psiAP psiChi; exact horth (Finset.Icc 1 x) (fun n => (singleSourceVonMangoldtR n : ℂ))
  have hth : thetaAP q a.val x =
      ((Nat.totient q : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * thetaDepthOneChi χ x := by
    unfold thetaAP thetaDepthOneChi
    rw [← Finset.filter_filter]
    exact horth ((Finset.Icc 1 x).filter Nat.Prime) (fun p => (Real.log (p : ℝ) : ℂ))
  have hodd : oddDepthGeThreeAP q a.val x =
      ((Nat.totient q : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * oddDepthGeThreeChi χ x := by
    unfold oddDepthGeThreeAP oddDepthGeThreeChi
    rw [← Finset.filter_filter]
    exact horth ((Finset.Icc 1 x).filter isOddPrimePowGeThree) (fun n => (singleSourceVonMangoldtR n : ℂ))
  refine ⟨hpsi, ?_⟩
  rw [hpsi, hth, hodd]
  have hsplit : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi χ x) =
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * thetaDepthOneChi χ x) +
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi (χ ^ 2) (Nat.sqrt x)) +
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * oddDepthGeThreeChi χ x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [(psiChi_exact_three_way_even_depth_split χ x).1]; ring
  rw [hsplit]; ring

private theorem zmod6_cases (z : ZMod 6) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  have hz : z = ((z.val : ℕ) : ZMod 6) := (ZMod.natCast_zmod_val z).symm
  have hlt : z.val < 6 := ZMod.val_lt z
  rw [hz]
  rcases h : z.val with _ | _ | _ | _ | _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · linarith

/-- Non-principal odd Dirichlet character modulo `6`: `χ_6(1) = 1`, `χ_6(5) = -1`, `χ_6(else) = 0`. -/
noncomputable def char6OddC : DirichletCharacter ℂ 6 where
  toFun z := if z = (1 : ZMod 6) then 1 else if z = (5 : ZMod 6) then -1 else 0
  map_one' := by simp
  map_mul' a b := by
    have hne : ∀ x y : ZMod 6, x.val ≠ y.val → x ≠ y := fun x y h hEq => h (congrArg ZMod.val hEq)
    rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod6_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mul_zero, zero_mul, mul_one, one_mul,
        show (2 : ZMod 6) * 2 = 4 by rfl, show (2 : ZMod 6) * 3 = 0 by rfl,
        show (2 : ZMod 6) * 4 = 2 by rfl, show (2 : ZMod 6) * 5 = 4 by rfl,
        show (3 : ZMod 6) * 2 = 0 by rfl, show (3 : ZMod 6) * 3 = 3 by rfl,
        show (3 : ZMod 6) * 4 = 0 by rfl, show (3 : ZMod 6) * 5 = 3 by rfl,
        show (4 : ZMod 6) * 2 = 2 by rfl, show (4 : ZMod 6) * 3 = 0 by rfl,
        show (4 : ZMod 6) * 4 = 4 by rfl, show (4 : ZMod 6) * 5 = 2 by rfl,
        show (5 : ZMod 6) * 2 = 4 by rfl, show (5 : ZMod 6) * 3 = 3 by rfl,
        show (5 : ZMod 6) * 4 = 2 by rfl, show (5 : ZMod 6) * 5 = 1 by rfl,
        hne 0 1 (by change 0 ≠ 1; norm_num), hne 0 5 (by change 0 ≠ 5; norm_num),
        hne 2 1 (by change 2 ≠ 1; norm_num), hne 2 5 (by change 2 ≠ 5; norm_num),
        hne 3 1 (by change 3 ≠ 1; norm_num), hne 3 5 (by change 3 ≠ 5; norm_num),
        hne 4 1 (by change 4 ≠ 1; norm_num), hne 4 5 (by change 4 ≠ 5; norm_num),
        hne 5 1 (by change 5 ≠ 1; norm_num), ↓reduceIte]
    norm_num
  map_nonunit' a ha := by
    have hne1 : a ≠ (1 : ZMod 6) := fun h => ha (h ▸ isUnit_one)
    have hne5 : a ≠ (5 : ZMod 6) := fun h => ha (h ▸ isUnit_iff_exists_inv.mpr ⟨5, rfl⟩)
    simp only [hne1, hne5, ↓reduceIte]

private theorem zmod6_unit_cases (u : ZMod 6) (hu : IsUnit u) : u = 1 ∨ u = 5 := by
  rcases zmod6_cases u with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; obtain ⟨v, hv⟩ := hu.exists_right_inv; rw [zero_mul] at hv
    exact (show (0 : ZMod 6) ≠ 1 by intro h; exact absurd (congrArg ZMod.val h) (by change 0 ≠ 1; norm_num)) hv
  · exact Or.inl rfl
  · exfalso; obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h3 : (3 : ZMod 6) * ((2 : ZMod 6) * v) = (3 : ZMod 6) * 1 := congrArg ((3 : ZMod 6) * ·) hv
    rw [← mul_assoc, show (3 : ZMod 6) * 2 = 0 by rfl, zero_mul, mul_one] at h3
    exact (show (0 : ZMod 6) ≠ 3 by intro h; exact absurd (congrArg ZMod.val h) (by change 0 ≠ 3; norm_num)) h3
  · exfalso; obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h2 : (2 : ZMod 6) * ((3 : ZMod 6) * v) = (2 : ZMod 6) * 1 := congrArg ((2 : ZMod 6) * ·) hv
    rw [← mul_assoc, show (2 : ZMod 6) * 3 = 0 by rfl, zero_mul, mul_one] at h2
    exact (show (0 : ZMod 6) ≠ 2 by intro h; exact absurd (congrArg ZMod.val h) (by change 0 ≠ 2; norm_num)) h2
  · exfalso; obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h3 : (3 : ZMod 6) * ((4 : ZMod 6) * v) = (3 : ZMod 6) * 1 := congrArg ((3 : ZMod 6) * ·) hv
    rw [← mul_assoc, show (3 : ZMod 6) * 4 = 0 by rfl, zero_mul, mul_one] at h3
    exact (show (0 : ZMod 6) ≠ 3 by intro h; exact absurd (congrArg ZMod.val h) (by change 0 ≠ 3; norm_num)) h3
  · exact Or.inr rfl

private theorem dirichletChar6_eq_one_or_odd (χ : DirichletCharacter ℂ 6) :
    χ = 1 ∨ χ = char6OddC := by
  have h5_sq : (χ 5) ^ 2 = 1 := by
    rw [sq, ← map_mul, show (5 : ZMod 6) * (5 : ZMod 6) = 1 by rfl, map_one]
  rcases sq_eq_one_iff.mp h5_sq with h5 | h5
  · left; ext z
    rcases zmod6_unit_cases (z : ZMod 6) z.isUnit with hz1 | hz5
    · rw [hz1, map_one, map_one]
    · rw [hz5, h5, MulChar.one_apply (hz5 ▸ z.isUnit)]
  · right; ext z
    rcases zmod6_unit_cases (z : ZMod 6) z.isUnit with hz1 | hz5
    · rw [hz1, map_one, map_one]
    · rw [hz5, h5]
      change (-1 : ℂ) = if (5 : ZMod 6) = 1 then 1 else if (5 : ZMod 6) = 5 then -1 else 0
      have h51 : (5 : ZMod 6) ≠ 1 := fun h => absurd (congrArg ZMod.val h) (by change 5 ≠ 1; norm_num)
      simp [h51]

/-- **`GRH9.4` (Exact Mod-6 Twin-Rail Even-Depth Cancellation & Analytic Origin of Chebyshev Bias):**
    Unites `#117`/`#142`/`#149` discrete lower-rail square immunity with `GRH8` character folding:
    1. `char6OddC ^ 2 = (1 : DirichletCharacter ℂ 6)`, `char6OddC 1 = 1`, `char6OddC 5 = -1`;
    2. **Lower Twin Rail `6k - 1` (`a ≡ 5 mod 6`):** the even-depth square terms of `χ_0` and `χ_6`
       **cancel identically to `0`**, giving the exact identity
       `psiAP 6 5 x = thetaAP 6 5 x + oddDepthGeThreeAP 6 5 x` (ZERO `√x` term!);
    3. **Upper Twin Rail `6k + 1` (`a ≡ 1 mod 6`):** the even-depth square terms **add constructively**
       to `+psiChi (1 : DirichletCharacter ℂ 6) (Nat.sqrt x)`, giving
       `psiAP 6 1 x = thetaAP 6 1 x + psiChi (1 : DirichletCharacter ℂ 6) (Nat.sqrt x) + oddDepthGeThreeAP 6 1 x`;
    4. Exact Chebyshev-bias difference formula isolating the `√x` asymmetry across the two twin rails! -/
theorem mod6_twinRails_exact_evenDepth_cancellation_and_chebyshev_asymmetry (x : ℕ) :
    char6OddC ^ 2 = (1 : DirichletCharacter ℂ 6) ∧
    char6OddC 1 = 1 ∧
    char6OddC 5 = -1 ∧
    psiAP 6 5 x = thetaAP 6 5 x + oddDepthGeThreeAP 6 5 x ∧
    psiAP 6 1 x = thetaAP 6 1 x + psiChi (1 : DirichletCharacter ℂ 6) (Nat.sqrt x) + oddDepthGeThreeAP 6 1 x ∧
    (psiAP 6 1 x - thetaAP 6 1 x) - (psiAP 6 5 x - thetaAP 6 5 x) =
      psiChi (1 : DirichletCharacter ℂ 6) (Nat.sqrt x) +
        (oddDepthGeThreeAP 6 1 x - oddDepthGeThreeAP 6 5 x) := by
  have h51 : (5 : ZMod 6) ≠ 1 := fun h => absurd (congrArg ZMod.val h) (by change 5 ≠ 1; norm_num)
  have hodd1 : char6OddC 1 = 1 := by simp [char6OddC]
  have hodd5 : char6OddC 5 = -1 := by
    change (if (5 : ZMod 6) = 1 then (1 : ℂ) else if (5 : ZMod 6) = 5 then -1 else 0) = -1
    simp [h51]
  have hsq : char6OddC ^ 2 = (1 : DirichletCharacter ℂ 6) := by
    ext z; rw [sq, MulChar.mul_apply]
    rcases zmod6_unit_cases (z : ZMod 6) z.isUnit with hz1 | hz5
    · rw [hz1, hodd1, mul_one, map_one]
    · rw [hz5, hodd5]; simp [MulChar.one_apply (hz5 ▸ z.isUnit)]
  have hne : (1 : DirichletCharacter ℂ 6) ≠ char6OddC := fun h => by
    have h1 := congrArg (fun χ : DirichletCharacter ℂ 6 => χ 5) h
    have hu5 : IsUnit (5 : ZMod 6) := isUnit_iff_exists_inv.mpr ⟨5, rfl⟩
    rw [MulChar.one_apply hu5, hodd5] at h1
    norm_num at h1
  have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 6)) = {1, char6OddC} := by
    ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact dirichletChar6_eq_one_or_odd χ
  have hphi6 : Nat.totient 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three]
  have hu5 : IsUnit (5 : ZMod 6) := isUnit_iff_exists_inv.mpr ⟨5, rfl⟩
  have hu1 : IsUnit (1 : ZMod 6) := isUnit_one
  have hinv5 : (5 : ZMod 6)⁻¹ = 5 := by
    rw [ZMod.inv_eq_of_mul_eq_one 6 5 5 rfl]
  have h5_fold := (psiAP_charOrthogonality_and_evenDepth_folding hu5 x).2
  have h1_fold := (psiAP_charOrthogonality_and_evenDepth_folding hu1 x).2
  change psiAP 6 5 x = _ at h5_fold
  change psiAP 6 1 x = _ at h1_fold
  have hval5 : (5 : ZMod 6).val = 5 := rfl
  have hval1 : (1 : ZMod 6).val = 1 := rfl
  rw [hval5, huniv, Finset.sum_pair hne, hinv5, hsq, one_pow, MulChar.one_apply hu5, hodd5, hphi6] at h5_fold
  have hinv1 : (1 : ZMod 6)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one 6 1 1 rfl
  rw [hval1, huniv, Finset.sum_pair hne, hinv1, hsq, one_pow, map_one, hodd1, hphi6] at h1_fold
  simp only [Nat.cast_ofNat] at h5_fold h1_fold
  have hrail5 : psiAP 6 5 x = thetaAP 6 5 x + oddDepthGeThreeAP 6 5 x := by
    rw [h5_fold]; ring
  have hrail1 : psiAP 6 1 x =
      thetaAP 6 1 x + psiChi (1 : DirichletCharacter ℂ 6) (Nat.sqrt x) + oddDepthGeThreeAP 6 1 x := by
    rw [h1_fold]; ring
  refine ⟨hsq, hodd1, hodd5, hrail5, hrail1, ?_⟩
  rw [hrail1, hrail5]; ring

-- ============================================================================
-- SECTION 4 (`GRH9.5`): WINDOW SHIFTED-CORRELATION MARGIN → CONCRETE TWIN PRIME
-- ============================================================================

/-- **`GRH9.5` (Window Shifted-Correlation Margin Yields Concrete `#118`/`#149` Twin Prime Witness):**
    Whenever the shifted von Mangoldt correlation increment `J_2(hi) - J_2(lo)` on `(lo, hi]` exceeds
    the explicit `GRH8` prime-power cap `2 * √(hi + 2) * (log(hi + 2))^2`, there unconditionally
    EXISTS a concrete Twin Prime pair `p ∈ (lo, hi]` satisfying BOTH `#115`/`#118`'s `TwinAt p` AND
    `#149`'s post-`!0` `IsSignedOMCTargetPair 2 (p + 2)` (and lying in `#118`'s `twinSurvivors W (lo+1) hi`
    whenever `W` has all prime factors `< p`)! -/
theorem twinSurvivor_exists_of_shiftedCorr_margin {lo hi : ℕ} (h_lt : lo < hi)
    (h_margin :
      2 * Real.sqrt ((hi + 2 : ℕ) : ℝ) * (Real.log ((hi + 2 : ℕ) : ℝ)) ^ 2 <
        shiftedVonMangoldtCorr 2 hi - shiftedVonMangoldtCorr 2 lo) :
    ∃ p : ℕ, lo < p ∧ p ≤ hi ∧ TwinAt p ∧ IsSignedOMCTargetPair 2 (p + 2) ∧
      (∀ W : ℕ, (∀ q : ℕ, q.Prime → q ∣ W → q < p) → p ∈ twinSurvivors W (lo + 1) hi) := by
  have h_all := shiftedVonMangoldtCorr_split_and_signedOMCPair_bridge 2 hi (by norm_num)
  have h_lo := shiftedVonMangoldtCorr_split_and_signedOMCPair_bridge 2 lo (by norm_num)
  have hcap : shiftedVonMangoldtCorr 2 hi - shiftedPrimeCorr 2 hi ≤
      2 * Real.sqrt ((hi + 2 : ℕ) : ℝ) * (Real.log ((hi + 2 : ℕ) : ℝ)) ^ 2 :=
    h_all.2.2.2 (by linarith)
  have hT_inc : 0 < shiftedPrimeCorr 2 hi - shiftedPrimeCorr 2 lo := by linarith [h_lo.2.2.1]
  have hsub_eq : shiftedPrimeCorr 2 hi - shiftedPrimeCorr 2 lo =
      ∑ n ∈ Finset.Icc (lo + 1) hi, depthOneVonMangoldtR n * depthOneVonMangoldtR (n + 2) := by
    unfold shiftedPrimeCorr
    have hdisj : Disjoint (Finset.Icc 1 lo) (Finset.Icc (lo + 1) hi) := by
      rw [Finset.disjoint_left]
      intro n h1 h2; linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Icc.mp h2).1]
    have hunion : Finset.Icc 1 lo ∪ Finset.Icc (lo + 1) hi = Finset.Icc 1 hi := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        by_cases hle : n ≤ lo
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨by linarith, h2⟩
    rw [← hunion, Finset.sum_union hdisj]; ring
  rw [hsub_eq] at hT_inc
  have hex : ∃ p ∈ Finset.Icc (lo + 1) hi, depthOneVonMangoldtR p * depthOneVonMangoldtR (p + 2) ≠ 0 := by
    by_contra hnone; push Not at hnone
    rw [Finset.sum_eq_zero hnone] at hT_inc; exact lt_irrefl 0 hT_inc
  obtain ⟨p, hp_mem, hp_ne⟩ := hex
  have hp_lo : lo < p := by linarith [(Finset.mem_Icc.mp hp_mem).1]
  have hp_hi : p ≤ hi := (Finset.mem_Icc.mp hp_mem).2
  have hp_icc : p ∈ Finset.Icc 1 hi := Finset.mem_Icc.mpr ⟨by linarith, hp_hi⟩
  obtain ⟨hpn, hpn2, hpair, _, _⟩ := h_all.1 p hp_icc hp_ne
  have htwin : TwinAt p := ⟨hpn, hpn2⟩
  refine ⟨p, hp_lo, hp_hi, htwin, hpair, fun W hW => ?_⟩
  unfold twinSurvivors twinCandidates
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, ?_, ?_⟩, htwin⟩
  · refine (Nat.Prime.coprime_iff_not_dvd hpn).mpr fun hdvd => ?_
    exact lt_irrefl p (hW p hpn hdvd)
  · refine (Nat.Prime.coprime_iff_not_dvd hpn2).mpr fun hdvd => ?_
    have hlt := hW (p + 2) hpn2 hdvd
    linarith

end

#print axioms shiftedVonMangoldtCorr_split_and_signedOMCPair_bridge
#print axioms twin_lowerRail_evenDepth_vanishes_and_wheel_immunity
#print axioms psiAP_charOrthogonality_and_evenDepth_folding
#print axioms mod6_twinRails_exact_evenDepth_cancellation_and_chebyshev_asymmetry
#print axioms twinSurvivor_exists_of_shiftedCorr_margin

end ExactFlickerTheorem.RiemannHypothesis.Research.SignedPolignacPsiCorrelationBridge
