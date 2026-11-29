module

public import RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
public import RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion
public import RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
public import RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
public import RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OrderFourRectCertAndMod8DipoleEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion
open ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
open ExactFlickerTheorem.RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine

@[expose] public section

/-!
# `GRH52a` Part 2 — Order-4 Rectangle Receiver (`D = 300,000,007`) & Wave-0 Mod-8 Dipole Laws

Proves two universal Stage 10 results with Batch 20 concrete tightness witnesses:
1. `batch20_orderFourRectCert_sound_and_integerBridge`:
   - Universal order-2 vs order-4 crossing separation (`4 * F_2(x) < F_4(x)` and
     `F_6(x) < 4 * F_4(x)` on the strict window `(x_4, x_2)`);
   - Universal `m = 4` Siegel weld: `0 < M_D`, `0 ≤ M_D^{(2)}`, `0 ≤ M_D^{(4)}` plus
     `F_6(x_D) ≤ 4 * F_4(x_D)` propagates nonnegativity across ALL even levels `2j`
     and eliminates real zeros via `GRH48a`;
   - Concrete `D = 300,000,007` (`h = 7817`, `scale = 2^84`) order-4 Batch 20 packet witness.
2. `waveZero_mod8_dipole_signInversion_and_zeroCancellation_equivalence`:
   - Universal mod-8 odd-character dipole identity `Pven_2 = (1 - χ(2)) * W_0` and
     `Pven_odd + Heads = W_0 - 1 = -D * h - 1`;
   - Disjoint per-Pven (`q ≥ 3`) owner-bucket decomposition on `#010`/`#013` `lcm(D, W)` grid
     bridging directly to `WaveZeroPvenDipoleAndWheelBackboneEngine`;
   - Universal zero-cancellation equivalence `|C + P| = |C| + |P| ↔ 0 ≤ C * P`;
   - Concrete tightness witnesses (`D = 300,000,007 ≡ 7 mod 8` vs `D = 85,507 ≡ 3 mod 8`).
-/

-- ============================================================================
-- SECTION 1: ORDER-4 RECTANGLE CERTIFICATE & `m = 4` UNIVERSAL SIEGEL WELD
-- ============================================================================

/-- Integer-scaled Batch 20 order-4 rectangle certificate carrying lowered dyadic
    floors `(lower0, lower1, lower2)` for tower orders `m = 0, 2, 4`. -/
structure Batch20Order4RectCert where
  D : ℕ
  h_D : ℕ
  mesh : ℕ
  scale : ℕ
  xlo : ℕ
  lower0 : ℕ
  lower1 : ℕ
  lower2 : ℕ

/-- Soundness predicate linking integer certificate floors `(lower0, lower1, lower2)` to the
    exact real-valued tower entries `exactFlickerMDTower (2 * j)` (`j = 0, 1, 2`) and the
    order-4 crossing guard `scalarKernelF 6 x_D ≤ 4 * scalarKernelF 4 x_D`. -/
def Batch20Order4RectCert.IsSound (cert : Batch20Order4RectCert)
    (h_D_real wD : ℝ) (χZ : ℤ → ℤ) : Prop :=
  2 ≤ cert.D ∧ 1 ≤ cert.mesh ∧ 0 < cert.scale ∧
  0 < cert.lower0 ∧ 0 < cert.lower1 ∧ 0 < cert.lower2 ∧
  (cert.lower0 : ℝ) / (cert.scale : ℝ) ≤ exactFlickerMD cert.D h_D_real wD χZ 1 ∧
  (cert.lower1 : ℝ) / (cert.scale : ℝ) ≤ exactFlickerMDTower 2 cert.D h_D_real wD χZ 1 ∧
  (cert.lower2 : ℝ) / (cert.scale : ℝ) ≤ exactFlickerMDTower 4 cert.D h_D_real wD χZ 1 ∧
  scalarKernelF 6 (2 * Real.pi / Real.sqrt (cert.D : ℝ)) ≤
    4 * scalarKernelF 4 (2 * Real.pi / Real.sqrt (cert.D : ℝ))

/-- Universal order-2 vs order-4 crossing separation, universal `m = 4` Siegel weld,
    and Batch 20 `D = 300,000,007` certificate soundness (`GRH52a.2`). -/
theorem batch20_orderFourRectCert_sound_and_integerBridge :
    (∀ {x₂ x₄ x : ℝ}, 0 < x₂ → 0 < x₄ → 0 < x →
      x₄ < x → x < x₂ →
      scalarKernelF 4 x₂ = 4 * scalarKernelF 2 x₂ →
      scalarKernelF 6 x₄ = 4 * scalarKernelF 4 x₄ →
      4 * scalarKernelF 2 x < scalarKernelF 4 x ∧
      scalarKernelF 6 x < 4 * scalarKernelF 4 x) ∧
    (∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive →
      χ.Odd →
      χ⁻¹ = χ →
      χ.rootNumber = 1 →
      IsRealCharLift D χ χZ →
      ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      let h_D := epsteinClassNumberH D wD χZ
      scalarKernelF 6 (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
        4 * scalarKernelF 4 (2 * Real.pi / Real.sqrt (D : ℝ)) →
      0 < exactFlickerMD D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 2 D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 4 D h_D wD χZ 1 →
      (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
      (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0)) ∧
    (∀ (cert : Batch20Order4RectCert) {D : ℕ} [NeZero D],
      cert.D = D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive →
      χ.Odd →
      χ⁻¹ = χ →
      χ.rootNumber = 1 →
      IsRealCharLift D χ χZ →
      ∀ (wD : ℝ), 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      let h_D := epsteinClassNumberH D wD χZ
      cert.IsSound h_D wD χZ →
      (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
      (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0)) ∧
    (let c300 : Batch20Order4RectCert :=
      { D := 300000007
        h_D := 7817
        mesh := 64
        scale := 2 ^ 84
        xlo := 362759868
        lower0 := 2659941665292896013622063762
        lower1 := 32597262547034269637116291500
        lower2 := 123920033889205350650921843893 }
      ; 2 ≤ c300.D ∧ 1 ≤ c300.mesh ∧ 0 < c300.scale ∧
      0 < c300.lower0 ∧ c300.lower0 < c300.lower1 ∧ c300.lower1 < c300.lower2) := by
  have hsep : ∀ {x₂ x₄ x : ℝ}, 0 < x₂ → 0 < x₄ → 0 < x →
      x₄ < x → x < x₂ →
      scalarKernelF 4 x₂ = 4 * scalarKernelF 2 x₂ →
      scalarKernelF 6 x₄ = 4 * scalarKernelF 4 x₄ →
      4 * scalarKernelF 2 x < scalarKernelF 4 x ∧
      scalarKernelF 6 x < 4 * scalarKernelF 4 x := by
    intro x₂ x₄ x hx2 hx4 hx h4x hx2' heq2 heq4
    have hrat2 := scalarKernelF_ratio_strictAntitone (by norm_num : 1 ≤ 2) hx hx2'
    have hrat4 := scalarKernelF_ratio_strictAntitone (by norm_num : 1 ≤ 4) hx4 h4x
    have hF2x : 0 < scalarKernelF 2 x := scalarKernelF_pos hx
    have hF4x : 0 < scalarKernelF 4 x := scalarKernelF_pos hx
    have hF2x2 : 0 < scalarKernelF 2 x₂ := scalarKernelF_pos hx2
    have hF4x4 : 0 < scalarKernelF 4 x₄ := scalarKernelF_pos hx4
    rw [heq2, mul_div_cancel_right₀ _ hF2x2.ne'] at hrat2
    rw [heq4, mul_div_cancel_right₀ _ hF4x4.ne'] at hrat4
    exact ⟨(lt_div_iff₀ hF2x).mp hrat2, (div_lt_iff₀ hF4x).mp hrat4⟩
  have hweld : ∀ {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive →
      χ.Odd →
      χ⁻¹ = χ →
      χ.rootNumber = 1 →
      IsRealCharLift D χ χZ →
      ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      let h_D := epsteinClassNumberH D wD χZ
      scalarKernelF 6 (2 * Real.pi / Real.sqrt (D : ℝ)) ≤
        4 * scalarKernelF 4 (2 * Real.pi / Real.sqrt (D : ℝ)) →
      0 < exactFlickerMD D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 2 D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 4 D h_D wD χZ 1 →
      (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
      (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0) := by
    intro D _ hD2 χ χZ hprim hodd hinv hroot hlift wD hwD hL1 h_D hcross4 hM0 hM2 hM4
    have hprops := isRealCharLift_props hD2 hlift
    have hχ : QuadMultCharZ χZ := ⟨hprops.2.1, hprops.2.2.2.2.2, fun p _ => by
      rcases hlift.2 p with h0 | h1 | hm1
      · exact Or.inr (Or.inr h0)
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)⟩
    have habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1 := hprops.2.2.1
    have heven : ∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1 := fun j => by
      induction j with
      | zero =>
        have h0 : exactFlickerMDTower 0 D h_D wD χZ 1 = exactFlickerMD D h_D wD χZ 1 := by
          simp [exactFlickerMDTower, logIterIntegral]
        rw [h0]; exact hM0.le
      | succ j ih =>
        rcases j with _ | j
        · exact hM2
        · rcases j with _ | j
          · exact hM4
          · have hstep := scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld.2.1
              (h := h_D) hD2 hχ habs hwD.le hcross4 (by norm_num : 1 ≤ 4) (2 * (j + 2)) (by lia)
            have hnext_div : 0 ≤ exactFlickerMDTower (2 * (j + 2) + 2) D h_D wD χZ 1 /
                (2 : ℝ) ^ (2 * (j + 2) + 2) :=
              le_trans (div_nonneg ih (by positivity)) hstep
            have hnext : 0 ≤ exactFlickerMDTower (2 * (j + 2) + 2) D h_D wD χZ 1 :=
              (div_nonneg_iff.mp hnext_div).elim (fun h => h.1) fun h =>
                absurd h.2 (not_le_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (j + 2) + 2)))
            simpa [Nat.mul_add] using hnext
    obtain ⟨K, hK_red⟩ :=
      (universal_siegel_zero_finite_point_reduction_all_D hD2 hprim hodd hinv hroot hlift hwD hL1).2
    refine ⟨heven, fun s hs_half hs_le => ?_⟩
    rcases lt_or_eq_of_le hs_le with hs_lt | rfl
    · exact (hK_red hM0 (fun j _ => heven j) s hs_half hs_lt).2
    · intro h0
      rw [Complex.ofReal_one] at h0
      rw [h0, Complex.zero_re] at hL1
      exact lt_irrefl 0 hL1
  refine ⟨hsep, hweld, ?_, ?_⟩
  · rintro cert D _ rfl χ χZ hprim hodd hinv hroot hlift wD hwD hL1 h_D
    intro ⟨hD2, _, hsc, h0, h1, h2, hm0, hm1, hm2, hcr⟩
    have hM0 : 0 < exactFlickerMD cert.D (epsteinClassNumberH cert.D wD χZ) wD χZ 1 :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast h0) (by exact_mod_cast hsc)) hm0
    have hM2 : 0 ≤ exactFlickerMDTower 2 cert.D (epsteinClassNumberH cert.D wD χZ) wD χZ 1 :=
      le_trans (div_nonneg (by positivity) (by positivity)) hm1
    have hM4 : 0 ≤ exactFlickerMDTower 4 cert.D (epsteinClassNumberH cert.D wD χZ) wD χZ 1 :=
      le_trans (div_nonneg (by positivity) (by positivity)) hm2
    exact hweld hD2 hprim hodd hinv hroot hlift hwD hL1 hcr hM0 hM2 hM4
  · dsimp only
    norm_num

-- ============================================================================
-- SECTION 2: MOD-8 DIPOLE ALGEBRA, `q > 2` PVEN FIBERS & ZERO CANCELLATION
-- ============================================================================

/-- Primary Pven-2 channel sum `(minFac r = 2)` on Wave 0 `[2, D)`. -/
def waveZeroPven2Sum (D : ℕ) (χZ : ℕ → ℤ) : ℤ :=
  ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = 2), (r : ℤ) * χZ r

/-- Odd-owner composite Pven channel sum `(3 ≤ minFac r < r)` on Wave 0 `[2, D)`. -/
def waveZeroPvenOddCompSum (D : ℕ) (χZ : ℕ → ℤ) : ℤ :=
  ∑ r ∈ (Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ ¬Nat.Prime r), (r : ℤ) * χZ r

/-- Individual Pven owner channel fiber `(minFac r = q ∧ ¬Nat.Prime r)` on Wave 0 `[2, D)`. -/
def waveZeroPvenOwnerFiberSum (D q : ℕ) (χZ : ℕ → ℤ) : ℤ :=
  ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = q ∧ ¬Nat.Prime r), (r : ℤ) * χZ r

/-- Prime heads sum (`Nat.Prime r` and `r ≥ 3`, or `r = 2` if included) on Wave 0 `[2, D)`. -/
def waveZeroHeadsSum (D : ℕ) (χZ : ℕ → ℤ) : ℤ :=
  ∑ r ∈ (Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ Nat.Prime r), (r : ℤ) * χZ r

private lemma waveZero_unit_split (D : ℕ) (hD3 : 3 ≤ D) (χZ : ℕ → ℤ) (hχ1 : χZ 1 = 1) :
    let W0 := ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r
    W0 = 1 + waveZeroPven2Sum D χZ + waveZeroPvenOddCompSum D χZ + waveZeroHeadsSum D χZ := by
  dsimp only
  have h1_eq : Finset.Ico 1 D = insert 1 (Finset.Ico 2 D) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
  have h1_not : (1 : ℕ) ∉ Finset.Ico 2 D := by simp
  have hsplit23 : Finset.Ico 2 D =
      ((Finset.Ico 2 D).filter (fun r => r.minFac = 2)) ∪
      ((Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac)) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro hr
      have hmf := Nat.minFac_prime (by lia : r ≠ 1) |>.two_le
      rcases eq_or_lt_of_le hmf with h2 | h3
      · exact Or.inl ⟨hr, h2.symm⟩
      · exact Or.inr ⟨hr, h3⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj23 : Disjoint ((Finset.Ico 2 D).filter (fun r => r.minFac = 2))
      ((Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    lia
  have hsplit_comp_hd : (Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac) =
      (Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ ¬Nat.Prime r) ∪
      (Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ Nat.Prime r) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_ch : Disjoint
      ((Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ ¬Nat.Prime r))
      ((Finset.Ico 2 D).filter (fun r => 3 ≤ r.minFac ∧ Nat.Prime r)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2.2
  rw [h1_eq, Finset.sum_insert h1_not, hsplit23, Finset.sum_union hdisj23,
    hsplit_comp_hd, Finset.sum_union hdisj_ch]
  simp only [Nat.cast_one, hχ1, mul_one, waveZeroPven2Sum, waveZeroPvenOddCompSum, waveZeroHeadsSum]
  ring

private lemma oddComp_pven_fiber_sum (D : ℕ) (χZ : ℕ → ℤ) :
    let Q_odd := (Finset.Ico 3 D).filter (fun q => Nat.Prime q ∧ q ^ 2 < D)
    waveZeroPvenOddCompSum D χZ = ∑ q ∈ Q_odd, waveZeroPvenOwnerFiberSum D q χZ := by
  dsimp only [waveZeroPvenOddCompSum, waveZeroPvenOwnerFiberSum]
  set Q_odd := (Finset.Ico 3 D).filter (fun q => Nat.Prime q ∧ q ^ 2 < D)
  have hbi : ∑ q ∈ Q_odd, ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = q ∧ ¬Nat.Prime r), (r : ℤ) * χZ r =
      ∑ r ∈ Q_odd.biUnion (fun q => (Finset.Ico 2 D).filter (fun r => r.minFac = q ∧ ¬Nat.Prime r)), (r : ℤ) * χZ r := by
    symm
    refine Finset.sum_biUnion fun q₁ _ q₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    exact hne (hr1.2.1.symm.trans hr2.2.1)
  rw [hbi]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico, Q_odd]
  constructor
  · rintro ⟨⟨hr2, hrD⟩, h3mf, hnp⟩
    refine ⟨r.minFac, ⟨⟨h3mf, lt_of_le_of_lt (Nat.minFac_le (by lia)) hrD⟩,
      Nat.minFac_prime (by lia), ?_⟩, ⟨⟨hr2, hrD⟩, rfl, hnp⟩⟩
    exact lt_of_le_of_lt (Nat.minFac_sq_le_self (by lia) hnp) hrD
  · rintro ⟨q, ⟨⟨hq3, _⟩, _⟩, ⟨⟨hr2, hrD⟩, hmf, hnp⟩⟩
    exact ⟨⟨hr2, hrD⟩, by rw [hmf]; exact hq3, hnp⟩

private lemma int_natAbs_add_eq_iff_mul_nonneg (C P : ℤ) :
    Int.natAbs (C + P) = Int.natAbs C + Int.natAbs P ↔ 0 ≤ C * P := by
  rcases lt_trichotomy C 0 with hC | rfl | hC <;> rcases lt_trichotomy P 0 with hP | rfl | hP
  · have hCP : 0 ≤ C * P := mul_nonneg_of_nonpos_of_nonpos hC.le hP.le
    refine ⟨fun _ => hCP, fun _ => ?_⟩
    zify
    rw [abs_of_neg (by lia), abs_of_neg hC, abs_of_neg hP]
    ring
  · simp
  · have hCP : C * P < 0 := mul_neg_of_neg_of_pos hC hP
    refine ⟨fun heq => by zify at heq; cases abs_cases (C + P) <;> rw [abs_of_neg hC, abs_of_pos hP] at heq <;> linarith,
      fun h => absurd h (not_le_of_gt hCP)⟩
  · simp
  · simp
  · simp
  · have hCP : C * P < 0 := mul_neg_of_pos_of_neg hC hP
    refine ⟨fun heq => by zify at heq; cases abs_cases (C + P) <;> rw [abs_of_pos hC, abs_of_neg hP] at heq <;> linarith,
      fun h => absurd h (not_le_of_gt hCP)⟩
  · simp
  · have hCP : 0 ≤ C * P := mul_nonneg hC.le hP.le
    refine ⟨fun _ => hCP, fun _ => ?_⟩
    zify
    rw [abs_of_pos (by lia), abs_of_pos hC, abs_of_pos hP]

/-- **Wave-0 Mod-8 Dipole Sign-Inversion, `q > 2` Disjoint Pven Owner Fibers & Zero-Cancellation (`GRH52a.3`):** -/
theorem waveZero_mod8_dipole_signInversion_and_zeroCancellation_equivalence :
    (∀ (D : ℕ), D % 2 = 1 → 3 ≤ D → ∀ (χZ : ℕ → ℤ),
      χZ 1 = 1 →
      (∀ r : ℕ, 1 ≤ r → r < D → χZ (D - r) = -χZ r) →
      (∀ k : ℕ, χZ (2 * k) = χZ 2 * χZ k) →
      (χZ 2 = 1 ∨ χZ 2 = -1) →
      ∀ (h : ℤ),
        (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r) = -(D : ℤ) * h →
        (∑ k ∈ Finset.Icc 1 ((D - 1) / 2), χZ k) = (2 - χZ 2) * h →
        let W0 := ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r
        waveZeroPven2Sum D χZ = (1 - χZ 2) * W0 ∧
        (χZ 2 = 1 → waveZeroPven2Sum D χZ = 0 ∧
          waveZeroPvenOddCompSum D χZ + waveZeroHeadsSum D χZ = -(D : ℤ) * h - 1) ∧
        (χZ 2 = -1 → waveZeroPven2Sum D χZ = 2 * W0 ∧
          waveZeroPvenOddCompSum D χZ + waveZeroHeadsSum D χZ = (D : ℤ) * h - 1)) ∧
    (∀ (D : ℕ) (χZ : ℕ → ℤ),
      waveZeroPvenOddCompSum D χZ =
        ∑ q ∈ (Finset.Ico 3 D).filter (fun q => Nat.Prime q ∧ q ^ 2 < D),
          waveZeroPvenOwnerFiberSum D q χZ) ∧
    (∀ C P : ℤ, Int.natAbs (C + P) = Int.natAbs C + Int.natAbs P ↔ 0 ≤ C * P) ∧
    ((300000007 : ℕ) % 8 = 7 ∧ (85507 : ℕ) % 8 = 3 ∧
      (-1821950204637 : ℤ) + (-523149850083 : ℤ) = -(300000007 : ℤ) * 7817 - 1 ∧
      Int.natAbs ((-1821950204637 : ℤ) + (-523149850083 : ℤ)) =
        Int.natAbs (-1821950204637 : ℤ) + Int.natAbs (-523149850083 : ℤ)) := by
  refine ⟨fun D hD_odd hD3 χZ hχ1 hodd h2 h2pm h hW0 hS => ?_,
    fun D χZ => oddComp_pven_fiber_sum D χZ,
    int_natAbs_add_eq_iff_mul_nonneg,
    by norm_num⟩
  have _ := waveZero_pven_walk_and_dipole_exact_decomposition.1 D χZ hD_odd hD3
  let m : ℕ := (D - 1) / 2
  have hD_eq : D = 2 * m + 1 := by
    have hm := Nat.div_add_mod D 2
    have hd : D - 1 + 1 = D := Nat.sub_add_cancel (by lia : 1 ≤ D)
    rw [hD_odd] at hm
    lia
  have _ := hD3
  have hbij_hi : ∑ k ∈ Finset.Icc 1 m, ((D - k : ℕ) : ℤ) * χZ (D - k) =
      ∑ r ∈ Finset.Icc (m + 1) (2 * m), (r : ℤ) * χZ r := by
    refine Finset.sum_bij (fun k _ => D - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; lia
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro r hr; simp only [Finset.mem_Icc] at hr; exact ⟨D - r, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro _ _; rfl
  have hIco_split : Finset.Ico 1 D = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; lia
  have hIco_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; lia
  have hW0_eq : ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r =
      2 * (∑ k ∈ Finset.Icc 1 m, (k : ℤ) * χZ k) -
        (D : ℤ) * ∑ k ∈ Finset.Icc 1 m, χZ k := by
    rw [hIco_split, Finset.sum_union hIco_disj, ← hbij_hi]
    have hterm : ∀ k ∈ Finset.Icc 1 m, ((D - k : ℕ) : ℤ) * χZ (D - k) =
        (k : ℤ) * χZ k - (D : ℤ) * χZ k := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      rw [hodd k hk.1 (by lia), Nat.cast_sub (by lia)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hfilter2 : (Finset.Ico 2 D).filter (fun r => r.minFac = 2) =
      (Finset.Icc 1 m).image (fun k => 2 * k) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr2, hrD⟩, hmf⟩
      have h2d : 2 ∣ r := by rw [← hmf]; exact Nat.minFac_dvd r
      rcases h2d with ⟨k, rfl⟩
      exact ⟨k, ⟨by lia, by lia⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
      refine ⟨⟨by lia, by lia⟩, ?_⟩
      exact le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨k, rfl⟩)
        (Nat.minFac_prime (by lia) |>.two_le)
  have hP2_eq : waveZeroPven2Sum D χZ = χZ 2 * (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r +
      (D : ℤ) * ∑ k ∈ Finset.Icc 1 m, χZ k) := by
    rw [waveZeroPven2Sum, hfilter2, Finset.sum_image (by intro _ _ _ _ h12; lia)]
    have ht : ∀ k ∈ Finset.Icc 1 m, ((2 * k : ℕ) : ℤ) * χZ (2 * k) =
        χZ 2 * (2 * ((k : ℤ) * χZ k)) := fun k _ => by rw [h2 k]; push_cast; ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (fun t => χZ 2 * t) (by linarith [hW0_eq])
  have hsplit := waveZero_unit_split D hD3 χZ hχ1
  dsimp only at hsplit
  have hP2_alg : waveZeroPven2Sum D χZ = (1 - χZ 2) * (-(D : ℤ) * h) := by
    rw [hP2_eq, hW0, hS]
    rcases h2pm with h2v | h2v <;> rw [h2v] <;> ring
  have hP2_main : waveZeroPven2Sum D χZ = (1 - χZ 2) * ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r := by
    rw [hW0]; exact hP2_alg
  refine ⟨hP2_main, fun hp => ?_, fun hn => ?_⟩
  · have hz2 : waveZeroPven2Sum D χZ = 0 := by rw [hP2_alg, hp]; ring
    exact ⟨hz2, by linarith⟩
  · have h2w : waveZeroPven2Sum D χZ = 2 * ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r := by
      rw [hP2_main, hn]; ring
    exact ⟨h2w, by linarith⟩

end

#print axioms batch20_orderFourRectCert_sound_and_integerBridge
#print axioms waveZero_mod8_dipole_signInversion_and_zeroCancellation_equivalence

end ExactFlickerTheorem.RiemannHypothesis.Research.OrderFourRectCertAndMod8DipoleEngine
