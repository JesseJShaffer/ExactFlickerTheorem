module

public import RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine
public import RiemannHypothesis.Research.PolarDerivAndSzegoEngine
public import RiemannHypothesis.Research.MaloSchurPolyaMultipliersEngine
public import RiemannHypothesis.Research.LaguerreSimpleRootsAndTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.MaloSchurInterlacingAndHigherTuranRow0Engine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereHermiteBiehlerAndDeBruijnNewmanBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.MaloSchurPolyaMultipliersEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LaguerreSimpleRootsAndTuranEngine

@[expose] public section

/-!
# `GRH35` (Lane S4): Malo–Schur Interlacing, Higher Turán & Global Row-0 Engine

Stage 10 `GRH35` (Lane S4) master synthesis integrating `PolarDerivAndSzegoEngine`,
`MaloSchurPolyaMultipliersEngine`, `LaguerreSimpleRootsAndTuranEngine`, and
`PolyaSchurMultipliersAndRow0GlobalEngine`:
1. **Nonzero Same-Sign Coefficient Positivity & Exact Row-0 Composition Identities:**
   All coefficients up to `natDegree` are nonzero for hyperbolic same-sign polynomials with
   `coeff 0 ≠ 0`, and `szegoComp d (jensenPoly γ₁ d n₁) (jensenPoly γ₂ d n₂) = jensenPoly (fun k => γ₁ (n₁ + k) * γ₂ (n₂ + k)) d 0`.
2. **All-Degree Simple-Root & Strict-Laguerre Closure (`eulerLaguerre`, `gaussian`, Pólya–Schur, `szegoComp`, `schurComp`, `maloComp`):**
   Derives `HasSimpleRealRoots`, degree preservation, and global strict `0 < laguerreL1` across all ten
   differential, Pólya–Schur, and Hadamard composition operators via `linearOp_preserves_simpleRealRoots_and_laguerreL1`.
3. **Beyond-Hutchinson Row-0 Stability & Global RH / DBN / HB / GRH Bridge:**
   Pairs all-degree `simpleRealRoots_turan_hankel2_necessity`, `heatFlowStep_hermiteH2_lift`, and
   `laguerreL1_strict_pos_of_simpleRealRoots` with `row0_jensen_global_rh_dbn_hb_and_grh_bridge` and `shiftedHB`.
4. **Formal `RH-GUARD-26` Obstructions (`RH-GUARD-26b` & `RH-GUARD-26d`):**
   Global `L_1 ≥ 24 > 0` with `D_1 > 0` yet `H_2 = -24 < 0` on `Q_4` (`-10 + 2i`), and mixed-sign simple-root
   quadratics failing `maloComp`, `schurComp`, and `szegoComp 2`.
-/

-- ============================================================================
-- SECTION 1: NONZERO SAME-SIGN COEFFICIENTS & ROW-0 JENSEN IDENTITIES
-- ============================================================================

/-- If `A` is hyperbolic with all real roots of one weak sign (`≤ 0` or `≥ 0`) and `A.coeff 0 ≠ 0`,
then every coefficient `A.coeff k` for `k ≤ A.natDegree` is nonzero. -/
theorem allSameSign_nonzero_coeff_ne_zero {A : Polynomial ℝ} (hA : IsHyperbolicRealPoly A)
    (hsame : (∀ r : ℝ, A.eval r = 0 → r ≤ 0) ∨ (∀ r : ℝ, A.eval r = 0 → 0 ≤ r))
    (hA0 : A.coeff 0 ≠ 0) : ∀ k ≤ A.natDegree, A.coeff k ≠ 0 := by
  rcases hsame with hneg | hpos
  · intro k hk hAk
    have hdiv := (allNegRoots_coeff_sameSign hA hneg).2 hA0 k hk
    rw [hAk, zero_div] at hdiv
    exact lt_irrefl 0 hdiv
  · set B := A.comp (-Polynomial.X)
    have hB_hyp : IsHyperbolicRealPoly B := comp_neg_X_hyperbolic hA
    have hB_neg : ∀ r : ℝ, B.eval r = 0 → r ≤ 0 := fun r hr => by
      have hrA : A.eval (-r) = 0 := by simpa [B, Polynomial.eval_comp] using hr
      linarith [hpos (-r) hrA]
    have hB0 : B.coeff 0 ≠ 0 := by simpa [B, comp_neg_X_coeff] using hA0
    have hB_deg : B.natDegree = A.natDegree := comp_neg_X_natDegree A
    intro k hk hAk
    have hdiv := (allNegRoots_coeff_sameSign hB_hyp hB_neg).2 hB0 k (hB_deg ▸ hk)
    have hBk : B.coeff k = 0 := by simp [B, comp_neg_X_coeff, hAk]
    rw [hBk, zero_div] at hdiv
    exact lt_irrefl 0 hdiv

/-- Exact coefficient formula for `jensenPoly γ d n`. -/
theorem jensenPoly_coeff (γ : ℕ → ℝ) (d n k : ℕ) :
    (jensenPoly γ d n).coeff k = if k ≤ d then (d.choose k : ℝ) * γ (n + k) else 0 := by
  unfold jensenPoly
  change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((d.choose j : ℝ) * γ (n + j)) * (Polynomial.X : Polynomial ℝ) ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) h)]
    simp
  · simp only [hkd, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj => by
      have hne : k ≠ j := fun heq => hkd (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      simp [hne]

/-- Every positive sequence `γ` whose Jensen polynomial `jensenPoly γ d n` is hyperbolic has nonzero
constant term, exact degree `d`, and strictly negative roots (`r < 0`). -/
theorem jensenPoly_positive_allNegRoots {γ : ℕ → ℝ} (hγ : ∀ k : ℕ, 0 < γ k) {d n : ℕ}
    (_hhyp : IsHyperbolicRealPoly (jensenPoly γ d n)) :
    (jensenPoly γ d n).coeff 0 ≠ 0 ∧ (jensenPoly γ d n).natDegree = d ∧
    ∀ r : ℝ, (jensenPoly γ d n).eval r = 0 → r ≤ 0 := by
  have hnd := jensenPoly_ne_zero_and_natDegree (γ := γ) (d := d) (n := n) (hγ (n + d)).ne'
  refine ⟨?_, hnd.2, fun r hr => ?_⟩
  · rw [jensenPoly_coeff]; simp [(hγ n).ne']
  · by_contra hr_pos
    have hr_gt : 0 < r := lt_of_le_of_ne (not_le.mp hr_pos).le (by
      intro h0; subst h0
      have hev0 : (jensenPoly γ d n).eval 0 = γ n := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, jensenPoly_coeff]; simp
      linarith [hγ n])
    have hev : (jensenPoly γ d n).eval r =
        ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℝ) * γ (n + j)) * r ^ j := by
      unfold jensenPoly; rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hsum_pos : 0 < ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℝ) * γ (n + j)) * r ^ j := by
      refine Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hγ (n + j)).le)
        (pow_nonneg hr_gt.le j)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos d), ?_⟩
      simpa using hγ n
    linarith

/-- Exact Szegő–Jensen Hadamard identity:
`szegoComp d (jensenPoly γ₁ d n₁) (jensenPoly γ₂ d n₂) = jensenPoly (fun k => γ₁ (n₁ + k) * γ₂ (n₂ + k)) d 0`. -/
theorem szegoComp_jensenPoly_eq (γ₁ γ₂ : ℕ → ℝ) (d n₁ n₂ : ℕ) :
    szegoComp d (jensenPoly γ₁ d n₁) (jensenPoly γ₂ d n₂) =
      jensenPoly (fun k => γ₁ (n₁ + k) * γ₂ (n₂ + k)) d 0 := by
  ext k
  rw [szegoComp_coeff, jensenPoly_coeff, jensenPoly_coeff, jensenPoly_coeff]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte, zero_add]
    have hch : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hkd))
    field_simp [hch]
  · simp [hkd]

private theorem polyApplySeq_add_C (w : ℕ → ℝ) (P : Polynomial ℝ) (c : ℝ) :
    polyApplySeq w (P + Polynomial.C c) = polyApplySeq w P + Polynomial.C (w 0 * c) := by
  ext k; simp only [polyApplySeq_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · simp [hk]

private theorem eulerShiftPos_add_C (r : ℝ) (P : Polynomial ℝ) (c : ℝ) :
    eulerShiftPos r (P + Polynomial.C c) = eulerShiftPos r P + Polynomial.C c := by
  ext k; simp only [eulerShiftPos_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private theorem eulerShiftNeg_add_C (s : ℝ) (P : Polynomial ℝ) (c : ℝ) :
    eulerShiftNeg s (P + Polynomial.C c) = eulerShiftNeg s P + Polynomial.C c := by
  ext k; simp only [eulerShiftNeg_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private theorem eulerQuadStep_add_C (a : ℝ) (P : Polynomial ℝ) (c : ℝ) :
    eulerQuadStep a (P + Polynomial.C c) = eulerQuadStep a P + Polynomial.C c := by
  ext k; simp only [eulerQuadStep_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private theorem szegoComp_add_C (d : ℕ) (A P : Polynomial ℝ) (c : ℝ) :
    szegoComp d A (P + Polynomial.C c) = szegoComp d A P + Polynomial.C (A.coeff 0 * c) := by
  ext k; simp only [szegoComp_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hkd : k ≤ d <;> by_cases hk : k = 0
  · subst hk; simp; ring
  · simp [hkd, hk]
  · exact absurd (hk ▸ Nat.zero_le d) hkd
  · simp [hkd, hk]

private theorem schurComp_add_C (A P : Polynomial ℝ) (c : ℝ) :
    schurComp A (P + Polynomial.C c) = schurComp A P + Polynomial.C (A.coeff 0 * c) := by
  ext k; simp only [schurComp_coeff_eq, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · simp [hk]

private theorem maloComp_add_C (A P : Polynomial ℝ) (c : ℝ) :
    maloComp A (P + Polynomial.C c) = maloComp A P + Polynomial.C (A.coeff 0 * c) := by
  ext k; simp only [maloComp_coeff_eq, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · simp [hk]

-- ============================================================================
-- SECTION 2: ALL-DEGREE SIMPLE-ROOT & STRICT-LAGUERRE OPERATOR CLOSURE
-- ============================================================================

/-- All eight Euler–Laguerre, Gaussian, and Pólya–Schur differential multipliers preserve
`HasSimpleRealRoots`, exact degree, and global strict Laguerre positivity `0 < laguerreL1`
for every polynomial `P` of degree `≥ 1` with simple real roots. -/
theorem eulerLaguerre_and_gaussian_preserve_simpleRealRoots_and_laguerreL1
    {P : Polynomial ℝ} (hsr : HasSimpleRealRoots P) (hdeg : 1 ≤ P.natDegree) :
    (∀ {r : ℝ}, 0 ≤ r → HasSimpleRealRoots (eulerShiftPos r P) ∧
      (eulerShiftPos r P).natDegree = P.natDegree ∧ ∀ x : ℝ, 0 < (laguerreL1 (eulerShiftPos r P)).eval x) ∧
    (∀ {s : ℝ}, 0 ≤ s → s < 1 / (P.natDegree : ℝ) → HasSimpleRealRoots (eulerShiftNeg s P) ∧
      (eulerShiftNeg s P).natDegree = P.natDegree ∧ ∀ x : ℝ, 0 < (laguerreL1 (eulerShiftNeg s P)).eval x) ∧
    (∀ {a : ℝ}, 0 ≤ a → a < 1 / (P.natDegree : ℝ) ^ 2 → HasSimpleRealRoots (eulerQuadStep a P) ∧
      (eulerQuadStep a P).natDegree = P.natDegree ∧ ∀ x : ℝ, 0 < (laguerreL1 (eulerQuadStep a P)).eval x) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ (N m : ℕ), 1 ≤ N → c * (P.natDegree : ℝ) ^ 2 < (N : ℝ) →
      HasSimpleRealRoots ((eulerQuadStep (c / (N : ℝ)))^[m] P) ∧
      ((eulerQuadStep (c / (N : ℝ)))^[m] P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 ((eulerQuadStep (c / (N : ℝ)))^[m] P)).eval x) ∧
    (∀ {c : ℝ}, 0 ≤ c →
      HasSimpleRealRoots (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P) ∧
      (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P)).eval x) ∧
    (HasSimpleRealRoots (polyApplySeq (fun k => 1 / (k.factorial : ℝ)) P) ∧
      (polyApplySeq (fun k => 1 / (k.factorial : ℝ)) P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (polyApplySeq (fun k => 1 / (k.factorial : ℝ)) P)).eval x) ∧
    (HasSimpleRealRoots (polyApplySeq (fun k => 1 / ((2 * k).factorial : ℝ)) P) ∧
      (polyApplySeq (fun k => 1 / ((2 * k).factorial : ℝ)) P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (polyApplySeq (fun k => 1 / ((2 * k).factorial : ℝ)) P)).eval x) ∧
    (HasSimpleRealRoots (polyApplySeq (fun k => (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) P) ∧
      (polyApplySeq (fun k => (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (polyApplySeq (fun k => (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) P)).eval x) := by
  refine ⟨fun {r} hr => ?_, fun {s} hs hslt => ?_, fun {a} ha halt => ?_,
    fun {c} hc N m hN hcbi => ?_, fun {c} hc => ?_, ?_, ?_, ?_⟩
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [eulerShiftPos_add_C, one_mul]) hsr hdeg
      (fun Q hQ hQd => let h := eulerShiftPos_preserves_hyperbolic hr hQ; ⟨h.1, h.2.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [eulerShiftNeg_add_C, one_mul]) hsr hdeg
      (fun Q hQ hQd => let h := eulerShiftNeg_preserves_hyperbolic hs (fun _ => hQd.symm ▸ hslt) hQ;
        ⟨h.1, h.2.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [eulerQuadStep_add_C, one_mul]) hsr hdeg
      (fun Q hQ hQd => let h := eulerQuadStep_preserves_hyperbolic ha (fun _ => hQd.symm ▸ halt) hQ;
        ⟨h.1, h.2.trans hQd⟩)
  · simp only [eulerQuadStep_iterate_eq_polyApplySeq]
    exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [polyApplySeq_add_C]; simp) hsr hdeg
      (fun Q hQ hQd => by
        have h := eulerQuadStep_iterate_preserves_hyperbolic hc m hN (fun _ => hQd.symm ▸ hcbi) hQ
        exact ⟨h.1, h.2.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [polyApplySeq_add_C]; simp) hsr hdeg
      (fun Q hQ hQd => let h := gaussianMultiplier_preserves_hyperbolic hc hQ; ⟨h.1, h.2.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [polyApplySeq_add_C]; simp) hsr hdeg
      (fun Q hQ hQd => let h := invFactorial_preserves_hyperbolic hQ; ⟨h.1, h.2.1.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [polyApplySeq_add_C]; simp) hsr hdeg
      (fun Q hQ hQd => let h := (polyaSchur_invDoubleFact_and_factRatio_hyperbolic hQ).1;
        ⟨h.1, h.2.1.trans hQd⟩)
  · exact linearOp_preserves_simpleRealRoots_and_laguerreL1 one_ne_zero
      (fun Q b => by rw [polyApplySeq_add_C]; simp) hsr hdeg
      (fun Q hQ hQd => let h := (polyaSchur_invDoubleFact_and_factRatio_hyperbolic hQ).2;
        ⟨h.1, h.2.1.trans hQd⟩)

/-- All-degree Malo, Schur-factorial, and Szegő Hadamard composition preservation of
`HasSimpleRealRoots`, exact degree, and global strict `laguerreL1 > 0`. -/
theorem malo_szego_schur_preserve_simpleRealRoots_and_laguerreL1
    {A P : Polynomial ℝ} (hA_hyp : IsHyperbolicRealPoly A)
    (hsame : (∀ r : ℝ, A.eval r = 0 → r ≤ 0) ∨ (∀ r : ℝ, A.eval r = 0 → 0 ≤ r))
    (hA0 : A.coeff 0 ≠ 0) (hsr : HasSimpleRealRoots P)
    (hPdeg1 : 1 ≤ P.natDegree) (hPA : P.natDegree ≤ A.natDegree) :
    (HasSimpleRealRoots (schurComp A P) ∧ (schurComp A P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (schurComp A P)).eval x) ∧
    (HasSimpleRealRoots (maloComp A P) ∧ (maloComp A P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (maloComp A P)).eval x) ∧
    (∀ d : ℕ, A.natDegree ≤ d →
      HasSimpleRealRoots (szegoComp d A P) ∧ (szegoComp d A P).natDegree = P.natDegree ∧
      ∀ x : ℝ, 0 < (laguerreL1 (szegoComp d A P)).eval x) := by
  have hAk : A.coeff P.natDegree ≠ 0 := allSameSign_nonzero_coeff_ne_zero hA_hyp hsame hA0 P.natDegree hPA
  refine ⟨?_, ?_, fun d hAd => ?_⟩
  · refine linearOp_preserves_simpleRealRoots_and_laguerreL1 hA0 (schurComp_add_C A) hsr hPdeg1
      (fun Q hQ hQd => ?_)
    have hQne : Q ≠ 0 := hyperbolic_ne_zero hQ
    have hQk : Q.coeff P.natDegree ≠ 0 := by rw [← hQd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hdeg_eq : schurComp A Q ≠ 0 ∧ (schurComp A Q).natDegree = P.natDegree := by
      refine ⟨fun h0 => ?_, le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
          (Polynomial.le_natDegree_of_ne_zero ?_)⟩
      · have hc : (schurComp A Q).coeff P.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [schurComp_coeff_eq] at hc
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hAk) hQk hc
      · have hQm : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQd.symm ▸ hm)
        rw [schurComp_coeff_eq, hQm, mul_zero]
      · rw [schurComp_coeff_eq]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hAk) hQk
    refine ⟨?_, hdeg_eq.2⟩
    rcases hsame with hneg | hpos
    · exact schurComp_hyperbolic_of_allNeg hA_hyp hQ hneg hdeg_eq.1
    · exact schurComp_hyperbolic_of_allPos hA_hyp hQ hpos hdeg_eq.1
  · refine linearOp_preserves_simpleRealRoots_and_laguerreL1 hA0 (maloComp_add_C A) hsr hPdeg1
      (fun Q hQ hQd => ?_)
    have hQne : Q ≠ 0 := hyperbolic_ne_zero hQ
    have hQk : Q.coeff P.natDegree ≠ 0 := by rw [← hQd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hdeg_eq : maloComp A Q ≠ 0 ∧ (maloComp A Q).natDegree = P.natDegree := by
      refine ⟨fun h0 => ?_, le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
          (Polynomial.le_natDegree_of_ne_zero ?_)⟩
      · have hc : (maloComp A Q).coeff P.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [maloComp_coeff_eq] at hc; exact mul_ne_zero hAk hQk hc
      · have hQm : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQd.symm ▸ hm)
        rw [maloComp_coeff_eq, hQm, mul_zero]
      · rw [maloComp_coeff_eq]; exact mul_ne_zero hAk hQk
    refine ⟨?_, hdeg_eq.2⟩
    rcases hsame with hneg | hpos
    · exact maloComp_hyperbolic_of_allNeg hA_hyp hQ hneg hdeg_eq.1
    · exact maloComp_hyperbolic_of_allPos hA_hyp hQ hpos hdeg_eq.1
  · refine linearOp_preserves_simpleRealRoots_and_laguerreL1 hA0 (szegoComp_add_C d A) hsr hPdeg1
      (fun Q hQ hQd => ?_)
    have hQne : Q ≠ 0 := hyperbolic_ne_zero hQ
    have hQk : Q.coeff P.natDegree ≠ 0 := by rw [← hQd]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hPd : P.natDegree ≤ d := le_trans hPA hAd
    have hch : (d.choose P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hPd))
    have htop : (szegoComp d A Q).coeff P.natDegree ≠ 0 := by
      rw [szegoComp_coeff]; simp only [hPd, ↓reduceIte]; exact div_ne_zero (mul_ne_zero hAk hQk) hch
    have hdeg_eq : szegoComp d A Q ≠ 0 ∧ (szegoComp d A Q).natDegree = P.natDegree := by
      refine ⟨fun h0 => htop (by rw [h0, Polynomial.coeff_zero]),
        le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
          (Polynomial.le_natDegree_of_ne_zero htop)⟩
      rw [szegoComp_coeff]; split_ifs with hmd
      · have hQm : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQd.symm ▸ hm)
        rw [hQm, mul_zero, zero_div]
      · rfl
    refine ⟨?_, hdeg_eq.2⟩
    rcases hsame with hneg | hpos
    · exact szegoComp_hyperbolic_of_allNeg hA_hyp hQ hAd (hQd.symm ▸ hPd) hneg hdeg_eq.1
    · exact szegoComp_hyperbolic_of_allPos hA_hyp hQ hAd (hQd.symm ▸ hPd) hpos hdeg_eq.1

-- ============================================================================
-- SECTION 3: BEYOND-HUTCHINSON ROW-0 INTEGRATION (HB / DBN / RH / GRH)
-- ============================================================================

/-- All-degree Beyond-Hutchinson Row-0 Jensen stability theorem:
for any positive moment sequences `γ₁, γ₂ : ℕ → ℝ` whose Row-0 Jensen polynomials are hyperbolic
for all `d ≥ 1`, Szegő–Jensen `jensenPoly (fun k => γ₁ k * γ₂ k) d 0`, Schur factorial, Malo, and all
Pólya–Schur multipliers stay hyperbolic for all `d ≥ 1`; under simple real roots, global strict
`laguerreL1 > 0`, all-`k` Turán & Newton, and top Hermite `H_2` dispersion all hold
and lift under `heatFlowStep`. -/
theorem row0_jensen_turan_laguerre_hermite_and_composition_stability
    {γ₁ γ₂ : ℕ → ℝ} (hγ₁ : ∀ k : ℕ, 0 < γ₁ k) (hγ₂ : ∀ k : ℕ, 0 < γ₂ k)
    (hhyp₁ : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ₁ d 0))
    (hhyp₂ : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ₂ d 0)) :
    (∀ d : ℕ, 1 ≤ d →
      IsHyperbolicRealPoly (jensenPoly (fun k => γ₁ k * γ₂ k) d 0) ∧
      IsHyperbolicRealPoly (schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)) ∧
      IsHyperbolicRealPoly (maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)) ∧
      IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / (k.factorial : ℝ)) (jensenPoly γ₁ d 0)) ∧
      IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / ((2 * k).factorial : ℝ)) (jensenPoly γ₁ d 0)) ∧
      IsHyperbolicRealPoly (polyApplySeq (fun k => (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) (jensenPoly γ₁ d 0))) ∧
    (∀ d : ℕ, 1 ≤ d → HasSimpleRealRoots (jensenPoly γ₁ d 0) →
      (∀ x : ℝ, 0 < (laguerreL1 (jensenPoly γ₁ d 0)).eval x) ∧
      (∀ x : ℝ, 0 < (laguerreL1 (jensenPoly (fun k => γ₁ k * γ₂ k) d 0)).eval x) ∧
      (∀ x : ℝ, 0 < (laguerreL1 (schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0))).eval x) ∧
      (∀ x : ℝ, 0 < (laguerreL1 (maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0))).eval x) ∧
      (∀ k : ℕ, 1 ≤ k → k < d →
        0 < (k : ℝ) * (jensenPoly γ₁ d 0).coeff k ^ 2 -
          ((k + 1 : ℕ) : ℝ) * (jensenPoly γ₁ d 0).coeff (k - 1) * (jensenPoly γ₁ d 0).coeff (k + 1) ∧
        0 < ((jensenPoly γ₁ d 0).coeff k / (d.choose k : ℝ)) ^ 2 -
          ((jensenPoly γ₁ d 0).coeff (k - 1) / (d.choose (k - 1) : ℝ)) *
          ((jensenPoly γ₁ d 0).coeff (k + 1) / (d.choose (k + 1) : ℝ))) ∧
      (2 ≤ d → ∀ {a : ℝ}, 0 ≤ a →
        let P := jensenPoly γ₁ d 0
        let Q := P - Polynomial.C a * P.derivative.derivative
        0 < ((d - 1 : ℕ) : ℝ) * P.coeff (d - 1) ^ 2 - 2 * (d : ℝ) * P.coeff d * P.coeff (d - 2) ∧
        ((d - 1 : ℕ) : ℝ) * Q.coeff (d - 1) ^ 2 - 2 * (d : ℝ) * Q.coeff d * Q.coeff (d - 2) =
          ((d - 1 : ℕ) : ℝ) * P.coeff (d - 1) ^ 2 - 2 * (d : ℝ) * P.coeff d * P.coeff (d - 2) +
          2 * a * (d : ℝ) ^ 2 * ((d : ℝ) - 1) * P.coeff d ^ 2)) := by
  refine ⟨fun d hd => ?_, fun d hd hsr₁ => ?_⟩
  · have hJ₁ := hhyp₁ d hd; have hJ₂ := hhyp₂ d hd
    have hinf₁ := jensenPoly_positive_allNegRoots hγ₁ hJ₁
    have hinf₂ := jensenPoly_positive_allNegRoots hγ₂ hJ₂
    have hsz_eq : szegoComp d (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0) =
        jensenPoly (fun k => γ₁ k * γ₂ k) d 0 := by
      simpa only [zero_add] using szegoComp_jensenPoly_eq γ₁ γ₂ d 0 0
    have hprod_ne : jensenPoly (fun k => γ₁ k * γ₂ k) d 0 ≠ 0 :=
      (jensenPoly_ne_zero_and_natDegree (γ := fun k => γ₁ k * γ₂ k) (mul_pos (hγ₁ _) (hγ₂ _)).ne').1
    have hsch_ne : schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0) ≠ 0 := fun h0 => by
      have hc : (schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [schurComp_coeff_eq, jensenPoly_coeff, jensenPoly_coeff] at hc
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, zero_add] at hc
      exact (mul_pos (hγ₁ 0) (hγ₂ 0)).ne' hc
    have hmal_ne : maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0) ≠ 0 := fun h0 => by
      have hc : (maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [maloComp_coeff_eq, jensenPoly_coeff, jensenPoly_coeff] at hc
      simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add] at hc
      exact (mul_pos (hγ₁ 0) (hγ₂ 0)).ne' hc
    refine ⟨?_, schurComp_hyperbolic_of_allNeg hJ₁ hJ₂ hinf₁.2.2 hsch_ne,
      maloComp_hyperbolic_of_allNeg hJ₁ hJ₂ hinf₁.2.2 hmal_ne,
      (invFactorial_preserves_hyperbolic hJ₁).1,
      (polyaSchur_invDoubleFact_and_factRatio_hyperbolic hJ₁).1.1,
      (polyaSchur_invDoubleFact_and_factRatio_hyperbolic hJ₁).2.1⟩
    rw [← hsz_eq]
    exact szegoComp_hyperbolic_of_allNeg hJ₁ hJ₂ hinf₁.2.1.le hinf₂.2.1.le hinf₁.2.2 (hsz_eq ▸ hprod_ne)
  · have hJ₁ := hhyp₁ d hd; have hJ₂ := hhyp₂ d hd
    have hinf₁ := jensenPoly_positive_allNegRoots hγ₁ hJ₁
    have hinf₂ := jensenPoly_positive_allNegRoots hγ₂ hJ₂
    have hm1 := malo_szego_schur_preserve_simpleRealRoots_and_laguerreL1 hJ₂ (Or.inl hinf₂.2.2) hinf₂.1
      hsr₁ (hinf₁.2.1.symm ▸ hd) (by rw [hinf₁.2.1, hinf₂.2.1])
    have hsz_eq : szegoComp d (jensenPoly γ₂ d 0) (jensenPoly γ₁ d 0) =
        jensenPoly (fun k => γ₁ k * γ₂ k) d 0 := by
      rw [szegoComp_jensenPoly_eq]; congr 1; funext k; simp only [zero_add, mul_comm]
    have hsch_comm : schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0) =
        schurComp (jensenPoly γ₂ d 0) (jensenPoly γ₁ d 0) := schurComp_comm _ _
    have hmal_comm : maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0) =
        maloComp (jensenPoly γ₂ d 0) (jensenPoly γ₁ d 0) := maloComp_comm _ _
    have hturan := simpleRealRoots_turan_hankel2_necessity hsr₁
    refine ⟨(laguerreL1_strict_pos_of_simpleRealRoots hsr₁ (hinf₁.2.1.symm ▸ hd)).1,
      ?_, ?_, ?_, fun k hk1 hkd => ?_, fun hd2 {a} ha => ?_⟩
    · rw [← hsz_eq]; exact (hm1.2.2 d hinf₂.2.1.le).2.2
    · rw [hsch_comm]; exact hm1.1.2.2
    · rw [hmal_comm]; exact hm1.2.1.2.2
    · have hpair := hturan.2.1 k hk1 (hinf₁.2.1.symm ▸ hkd)
      rw [hinf₁.2.1] at hpair; exact hpair
    · have hh2 := hturan.2.2 (hinf₁.2.1.symm ▸ hd2)
      have hlift := heatFlowStep_hermiteH2_lift hJ₁ (hinf₁.2.1.symm ▸ hd2) ha
      dsimp only at hh2 hlift ⊢
      rw [hinf₁.2.1] at hh2 hlift
      exact ⟨hh2, hlift.2.1⟩

/-- Master `GRH35` (Lane S4) RH, DBN, Hermite–Biehler Schur-Pick, and GRH Row-0 Bridge,
combining `row0_jensen_global_rh_dbn_hb_and_grh_bridge` (`PolyaSchurMultipliersAndRow0GlobalEngine`)
with all-degree Malo–Szegő–Schur Hadamard & Pólya–Schur multiplier closure and strict `L_1` / `H_2`. -/
theorem malo_szego_schur_polyaSchur_row0_rh_dbn_hb_and_grh_bridge :
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)) →
      (∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ) ∧
        (∀ z : ℂ, 0 < z.im → shiftedHB xiZ δ z ≠ 0) ∧
        AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB xiZ δ)) (ball (0 : ℂ) 1) ∧
        IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB xiZ δ))) (ball (0 : ℂ) 1)) ∧
      AllZerosReal xiZ ∧ AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0) ∧ RiemannHypothesisTarget ∧
      (BddBelow {t : ℝ | AllZerosReal (heatFlowPolyaTransform polyaKernelPhi t)} →
        HeatFlowMonotonicityContract polyaKernelPhi → deBruijnNewmanLambda polyaKernelPhi ≤ 0)) ∧
    (∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      CertifiedNoSiegelZero D χ χZ →
      (∀ d : ℕ, 1 ≤ d →
        IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ (if χ.Even then .even0 else .odd1)) d 0)) →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    (∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d 0)) →
      AllZerosReal (charZ q χ) ∧
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
       (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
    (∀ {γ₁ γ₂ : ℕ → ℝ}, (∀ k : ℕ, 0 < γ₁ k) → (∀ k : ℕ, 0 < γ₂ k) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ₁ d 0)) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ₂ d 0)) →
      ∀ d : ℕ, 1 ≤ d →
        IsHyperbolicRealPoly (jensenPoly (fun k => γ₁ k * γ₂ k) d 0) ∧
        IsHyperbolicRealPoly (schurComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)) ∧
        IsHyperbolicRealPoly (maloComp (jensenPoly γ₁ d 0) (jensenPoly γ₂ d 0)) ∧
        IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / (k.factorial : ℝ)) (jensenPoly γ₁ d 0)) ∧
        IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / ((2 * k).factorial : ℝ)) (jensenPoly γ₁ d 0)) ∧
        IsHyperbolicRealPoly (polyApplySeq (fun k => (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) (jensenPoly γ₁ d 0))) :=
  ⟨row0_jensen_global_rh_dbn_hb_and_grh_bridge.1,
   row0_jensen_global_rh_dbn_hb_and_grh_bridge.2.1,
   fun {_q} _ hq2 {_χ} hprim hnz hrow0 =>
     let h := row0_jensen_global_rh_dbn_hb_and_grh_bridge.2.2 hq2 hprim hnz hrow0
     ⟨h.1, h.2.2.2⟩,
   fun hγ₁ hγ₂ h₁ h₂ d hd => (row0_jensen_turan_laguerre_hermite_and_composition_stability hγ₁ hγ₂ h₁ h₂).1 d hd⟩

-- ============================================================================
-- SECTION 4: FORMAL `RH-GUARD-26` OBSTRUCTIONS (`RH-GUARD-26b` & `RH-GUARD-26d`)
-- ============================================================================

/-- `RH-GUARD-26b` witness: `Q_4(x) = ((x+10)^2 - 1)((x+10)^2 + 4) = x^4 + 40 x^3 + 603 x^2 + 4060 x + 10296`,
which has all positive coefficients, `L_1(Q_4)(x) ≥ 24 > 0` for all `x ∈ ℝ`, and `D_1 > 0`,
yet fails top Hermite `H_2 = -24 < 0` and has non-real root `-10 + 2i`. -/
noncomputable def guard26bPolyQ4 : Polynomial ℝ :=
  ((Polynomial.X + 10) ^ 2 - 1) * ((Polynomial.X + 10) ^ 2 + 4)

private theorem guard26bPolyQ4_expanded :
    guard26bPolyQ4 = Polynomial.X ^ 4 + Polynomial.C 40 * Polynomial.X ^ 3 +
      Polynomial.C 603 * Polynomial.X ^ 2 + Polynomial.C 4060 * Polynomial.X + Polynomial.C 10296 := by
  dsimp only [guard26bPolyQ4]
  simp only [map_ofNat]
  ring

/-- `RH-GUARD-26b`: Positive coefficients, global `L_1 ≥ 24 > 0`, and `D_1 > 0` do NOT guarantee
hyperbolicity at degree `4` (`H_2 = -24 < 0`, root `-10 + 2i`). -/
theorem rh_guard_26b_positive_strict_laguerre_obstruction :
    guard26bPolyQ4.natDegree = 4 ∧
    (∀ k ≤ 4, 0 < guard26bPolyQ4.coeff k) ∧
    (∀ x : ℝ, (24 : ℝ) ≤ (laguerreL1 guard26bPolyQ4).eval x ∧ 0 < (laguerreL1 guard26bPolyQ4).eval x) ∧
    0 < guard26bPolyQ4.coeff 1 ^ 2 - 2 * guard26bPolyQ4.coeff 0 * guard26bPolyQ4.coeff 2 ∧
    3 * guard26bPolyQ4.coeff 3 ^ 2 - 8 * guard26bPolyQ4.coeff 4 * guard26bPolyQ4.coeff 2 < 0 ∧
    Polynomial.aeval (-10 + 2 * Complex.I) guard26bPolyQ4 = 0 ∧
    ¬ IsHyperbolicRealPoly guard26bPolyQ4 := by
  have hQeq : guard26bPolyQ4 = (Polynomial.X + Polynomial.C 10) ^ 4 +
      Polynomial.C 3 * (Polynomial.X + Polynomial.C 10) ^ 2 - Polynomial.C 4 := by
    dsimp only [guard26bPolyQ4]
    simp only [map_ofNat]
    ring
  have hQ_d1 : guard26bPolyQ4.derivative =
      Polynomial.C 4 * (Polynomial.X + Polynomial.C 10) ^ 3 +
      Polynomial.C 6 * (Polynomial.X + Polynomial.C 10) := by
    rw [hQeq, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_C_mul]
    simp only [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, mul_one, Nat.cast_ofNat]
    simp only [map_ofNat]; ring
  have hQ_d2 : guard26bPolyQ4.derivative.derivative =
      Polynomial.C 12 * (Polynomial.X + Polynomial.C 10) ^ 2 + Polynomial.C 6 := by
    rw [hQ_d1, Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    simp only [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, mul_one, Nat.cast_ofNat]
    simp only [map_ofNat]; ring
  have hL1_id : laguerreL1 guard26bPolyQ4 =
      Polynomial.C 4 * (Polynomial.X + Polynomial.C 10) ^ 6 +
      Polynomial.C 6 * (Polynomial.X + Polynomial.C 10) ^ 4 +
      Polynomial.C 66 * (Polynomial.X + Polynomial.C 10) ^ 2 + Polynomial.C 24 := by
    unfold laguerreL1; rw [hQ_d2, hQ_d1, hQeq]
    simp only [map_ofNat]; ring
  have hc0 : guard26bPolyQ4.coeff 0 = 10296 := by rw [guard26bPolyQ4_expanded]; simp
  have hc1 : guard26bPolyQ4.coeff 1 = 4060 := by rw [guard26bPolyQ4_expanded]; simp
  have hc2 : guard26bPolyQ4.coeff 2 = 603 := by rw [guard26bPolyQ4_expanded]; simp
  have hc3 : guard26bPolyQ4.coeff 3 = 40 := by rw [guard26bPolyQ4_expanded]; simp
  have hc4 : guard26bPolyQ4.coeff 4 = 1 := by rw [guard26bPolyQ4_expanded]; simp
  have hdeg : guard26bPolyQ4.natDegree = 4 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hc4]; norm_num))
    rw [hQeq]
    have h1 : ((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4).natDegree ≤ 4 := by
      calc ((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4).natDegree
          ≤ 4 * (Polynomial.X + Polynomial.C (10 : ℝ)).natDegree := Polynomial.natDegree_pow_le
        _ = 4 := by rw [Polynomial.natDegree_X_add_C, mul_one]
    have h2 : (Polynomial.C (3 : ℝ) * (Polynomial.X + Polynomial.C (10 : ℝ)) ^ 2).natDegree ≤ 2 := by
      calc (Polynomial.C (3 : ℝ) * (Polynomial.X + Polynomial.C (10 : ℝ)) ^ 2).natDegree
          ≤ ((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ 2 * (Polynomial.X + Polynomial.C (10 : ℝ)).natDegree := Polynomial.natDegree_pow_le
        _ = 2 := by rw [Polynomial.natDegree_X_add_C, mul_one]
    have h3 : (((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4) +
        Polynomial.C 3 * (Polynomial.X + Polynomial.C 10) ^ 2 - Polynomial.C 4).natDegree ≤
        max (((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4 + Polynomial.C 3 * (Polynomial.X + Polynomial.C 10) ^ 2).natDegree)
          (Polynomial.C (4 : ℝ)).natDegree := Polynomial.natDegree_sub_le _ _
    have h4 : ((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4 + Polynomial.C 3 * (Polynomial.X + Polynomial.C 10) ^ 2).natDegree ≤
        max ((Polynomial.X + Polynomial.C (10 : ℝ)) ^ 4).natDegree
          (Polynomial.C (3 : ℝ) * (Polynomial.X + Polynomial.C (10 : ℝ)) ^ 2).natDegree :=
      Polynomial.natDegree_add_le _ _
    rw [Polynomial.natDegree_C] at h3
    exact le_trans h3 (max_le (le_trans h4 (max_le h1 (le_trans h2 (by norm_num)))) (by norm_num))
  have hroot : Polynomial.aeval (-10 + 2 * Complex.I) guard26bPolyQ4 = 0 := by
    dsimp only [guard26bPolyQ4]
    rw [map_mul, map_add, map_sub, map_pow, map_add, Polynomial.aeval_X]
    simp only [map_ofNat]
    have hi2 : ((-10 + 2 * Complex.I : ℂ) + 10) ^ 2 + 4 = 0 := by
      linear_combination (4 : ℂ) * Complex.I_sq
    rw [hi2, mul_zero]
  refine ⟨hdeg, fun k hk => ?_, fun x => ?_, ?_, ?_, hroot, fun hhyp => ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k'
    · rw [hc0]; norm_num
    · rw [hc1]; norm_num
    · rw [hc2]; norm_num
    · rw [hc3]; norm_num
    · rw [hc4]; norm_num
    · exact absurd hk (by linarith)
  · rw [hL1_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have h2 : 0 ≤ (x + 10) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (x + 10) ^ 4 := by positivity
    have h6 : 0 ≤ (x + 10) ^ 6 := by positivity
    constructor <;> nlinarith
  · rw [hc0, hc1, hc2]; norm_num
  · rw [hc2, hc3, hc4]; norm_num
  · have him := hhyp (-10 + 2 * Complex.I) hroot
    simp only [Complex.add_im, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, neg_zero] at him
    norm_num at him

/-- `RH-GUARD-26d` mixed-sign quadratics `(x + 1)(x - 2)` and `(x + 2)(x - 1)` having simple real roots
yet failing hyperbolicity under `maloComp`, `schurComp`, and `szegoComp 2`. -/
noncomputable def guard26dPolyP : Polynomial ℝ := (Polynomial.X + 1) * (Polynomial.X - 2)
noncomputable def guard26dPolyQ : Polynomial ℝ := (Polynomial.X + 2) * (Polynomial.X - 1)

private theorem not_hyp_quad_pos {p q r : ℝ} (hp : p ≠ 0)
    (hpos : ∀ x : ℝ, 0 < p * x ^ 2 + q * x + r) :
    ¬ IsHyperbolicRealPoly (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r) := by
  intro hhyp
  have h1 : Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r ≠ 0 :=
    hyperbolic_ne_zero hhyp
  have hev : ∀ x : ℝ, 0 < (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r).eval x :=
    fun x => by simpa [add_assoc] using hpos x
  have hdeg2 : 2 ≤ (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by simpa using hp)
  have hspl := real_splits_of_hyperbolic hhyp
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [← hspl.natDegree_eq_card_roots]; linarith)
  exact (hev z).ne' ((Polynomial.mem_roots h1).mp hz)

/-- `RH-GUARD-26d`: Mixed-sign simple-root hyperbolic quadratics do NOT stay hyperbolic under
`maloComp`, `schurComp`, or `szegoComp 2`. -/
theorem rh_guard_26d_mixedSign_malo_schur_szego_obstruction :
    HasSimpleRealRoots guard26dPolyP ∧
    HasSimpleRealRoots guard26dPolyQ ∧
    maloComp guard26dPolyP guard26dPolyQ = Polynomial.X ^ 2 - Polynomial.X + 4 ∧
    schurComp guard26dPolyP guard26dPolyQ = 2 * Polynomial.X ^ 2 - Polynomial.X + 4 ∧
    szegoComp 2 guard26dPolyP guard26dPolyQ = Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 4 ∧
    ¬ IsHyperbolicRealPoly (maloComp guard26dPolyP guard26dPolyQ) ∧
    ¬ IsHyperbolicRealPoly (schurComp guard26dPolyP guard26dPolyQ) ∧
    ¬ IsHyperbolicRealPoly (szegoComp 2 guard26dPolyP guard26dPolyQ) := by
  have hPeq : guard26dPolyP = Polynomial.X ^ 2 - Polynomial.X - 2 := by dsimp only [guard26dPolyP]; ring
  have hQeq : guard26dPolyQ = Polynomial.X ^ 2 + Polynomial.X - 2 := by dsimp only [guard26dPolyQ]; ring
  have hP0 : guard26dPolyP ≠ 0 := fun h0 => by
    have h := congrArg (fun f : Polynomial ℝ => f.eval 0) h0
    dsimp only [guard26dPolyP] at h; norm_num at h
  have hQ0 : guard26dPolyQ ≠ 0 := fun h0 => by
    have h := congrArg (fun f : Polynomial ℝ => f.eval 0) h0
    dsimp only [guard26dPolyQ] at h; norm_num at h
  have hPdeg : guard26dPolyP.natDegree = 2 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hPeq]; simp [Polynomial.coeff_X]))
    rw [hPeq]
    have h1 := Polynomial.natDegree_sub_le ((Polynomial.X : Polynomial ℝ) ^ 2 - Polynomial.X) 2
    have h2 := Polynomial.natDegree_sub_le ((Polynomial.X : Polynomial ℝ) ^ 2) Polynomial.X
    rw [Polynomial.natDegree_ofNat] at h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h2
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_refl 2) (by norm_num))) (by norm_num))
  have hQdeg : guard26dPolyQ.natDegree = 2 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hQeq]; simp [Polynomial.coeff_X]))
    rw [hQeq]
    have h1 := Polynomial.natDegree_sub_le ((Polynomial.X : Polynomial ℝ) ^ 2 + Polynomial.X) 2
    have h2 := Polynomial.natDegree_add_le ((Polynomial.X : Polynomial ℝ) ^ 2) Polynomial.X
    rw [Polynomial.natDegree_ofNat] at h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h2
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_refl 2) (by norm_num))) (by norm_num))
  have hsrP : HasSimpleRealRoots guard26dPolyP := by
    refine hasSimpleRealRoots_of_finset_card hP0 (S := {-1, 2})
      (by rw [Finset.card_pair (by norm_num), hPdeg]) ?_
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [dsimp only [guard26dPolyP]; dsimp only [guard26dPolyP]] <;> norm_num
  have hsrQ : HasSimpleRealRoots guard26dPolyQ := by
    refine hasSimpleRealRoots_of_finset_card hQ0 (S := {-2, 1})
      (by rw [Finset.card_pair (by norm_num), hQdeg]) ?_
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [dsimp only [guard26dPolyQ]; dsimp only [guard26dPolyQ]] <;> norm_num
  have hmal : maloComp guard26dPolyP guard26dPolyQ = Polynomial.X ^ 2 - Polynomial.X + 4 := by
    ext k; rw [maloComp_coeff_eq, hPeq, hQeq]
    rcases k with _ | _ | _ | k'
    · simp [Polynomial.coeff_X]; norm_num
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X]
  have hsch : schurComp guard26dPolyP guard26dPolyQ = 2 * Polynomial.X ^ 2 - Polynomial.X + 4 := by
    ext k; rw [schurComp_coeff_eq, hPeq, hQeq]
    rcases k with _ | _ | _ | k'
    · simp [Polynomial.coeff_X, Nat.factorial]; norm_num
    · simp [Polynomial.coeff_X, Nat.factorial]
    · simp [Polynomial.coeff_X, Nat.factorial]
    · simp [Polynomial.coeff_X]
  have hsze : szegoComp 2 guard26dPolyP guard26dPolyQ =
      Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 4 := by
    ext k; rw [szegoComp_coeff, hPeq, hQeq]
    rcases k with _ | _ | _ | k'
    · simp [Polynomial.coeff_X]; norm_num
    · simp [Polynomial.coeff_X]; norm_num
    · simp [Polynomial.coeff_X]
    · simp [show ¬ (k' + 3 ≤ 2) by linarith]
  refine ⟨hsrP, hsrQ, hmal, hsch, hsze, ?_, ?_, ?_⟩
  · rw [hmal]
    have heq : Polynomial.X ^ 2 - Polynomial.X + (4 : Polynomial ℝ) =
        Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C 4 := by
      simp only [Polynomial.C_neg, map_ofNat, Polynomial.C_1]; ring
    rw [heq]; exact not_hyp_quad_pos one_ne_zero fun x => by nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [hsch]
    have heq : 2 * Polynomial.X ^ 2 - Polynomial.X + (4 : Polynomial ℝ) =
        Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C 4 := by
      simp only [Polynomial.C_neg, map_ofNat, Polynomial.C_1]; ring
    rw [heq]; exact not_hyp_quad_pos (by norm_num) fun x => by nlinarith [sq_nonneg (2 * x - 1 / 2)]
  · rw [hsze]
    have heq : Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X + (4 : Polynomial ℝ) =
        Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-(1 / 2)) * Polynomial.X + Polynomial.C 4 := by
      simp only [Polynomial.C_neg, map_ofNat, Polynomial.C_1]; ring
    rw [heq]; exact not_hyp_quad_pos one_ne_zero fun x => by nlinarith [sq_nonneg (x - 1 / 4)]

end

#print axioms allSameSign_nonzero_coeff_ne_zero
#print axioms jensenPoly_positive_allNegRoots
#print axioms szegoComp_jensenPoly_eq
#print axioms eulerLaguerre_and_gaussian_preserve_simpleRealRoots_and_laguerreL1
#print axioms malo_szego_schur_preserve_simpleRealRoots_and_laguerreL1
#print axioms row0_jensen_turan_laguerre_hermite_and_composition_stability
#print axioms malo_szego_schur_polyaSchur_row0_rh_dbn_hb_and_grh_bridge
#print axioms rh_guard_26b_positive_strict_laguerre_obstruction
#print axioms rh_guard_26d_mixedSign_malo_schur_szego_obstruction

end ExactFlickerTheorem.RiemannHypothesis.Research.MaloSchurInterlacingAndHigherTuranRow0Engine
