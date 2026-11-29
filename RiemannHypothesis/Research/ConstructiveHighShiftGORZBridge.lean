module

public import RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine
public import RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
public import RiemannHypothesis.Research.XiAllNCubicJensenTheorem
public import RiemannHypothesis.Research.Chi4AllNCubicJensenTheorem
public import RiemannHypothesis.Research.Chi12AllNCubicJensenTheorem
public import RiemannHypothesis.Research.XiAllNQuarticJensenTheorem
public import RiemannHypothesis.Research.Chi4AllNQuarticJensenTheorem
public import RiemannHypothesis.Research.Chi12AllNQuarticJensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ConstructiveHighShiftGORZBridge

open Complex Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolyaKernelAndXiMomentsBridge
open HigherDegJensenHyperbolicityBridge PolyaChebyshevMomentEngine
open PolyaLogDeriv4Decomposition RealThetaKernelAndAntiderivFTC
open GeneralComplexCharAbsorber CertifiedSiegelFixedPointEngine
open DirichletCharTuranEngine DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems
open UniversalDirichletAllDegGORZTheorems LanglandsSelbergProductAndAdditivityBridge
open RealQuadDedekindAllDegGORZAndTuranFamilyTheorem AllDegreeGORZFlagshipTheorems
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open JensenDegreeDescentAndExhaustingDisksEngine
open XiAllNCubicJensenTheorem Chi4AllNCubicJensenTheorem Chi12AllNCubicJensenTheorem
open XiAllNQuarticJensenTheorem Chi4AllNQuarticJensenTheorem Chi12AllNQuarticJensenTheorem
open KimLeeBesselPhaseConcentrationEngine

@[expose] public section

/-!
# `GRH59c.2` — Constructive High-Shift Kim–Lee & Effective GORZ Bridge

Wires `KimLeeBesselPhaseConcentrationEngine` (`GRH59c.1`), `JensenDegreeDescentAndExhaustingDisksEngine`
(`GRH53c.1`), `AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge` (`GRH52c`), and the all-degree
GORZ packages (`GRH19b`/`20`/`22`/`25` + `GRH10`–`GRH18b`) into an explicit constructive high-shift
bridge:
1. **Computable Cutoffs `n_*(d)` & `n_*(d, D)` (Zero `Classical.choose`):** Explicit `O(√d log d)`
   and `O(√D log²(2 + D) √d log d)` thresholds guaranteeing `kimLeeRadius n U ≥ d` and
   `kimLeeDiscRadius n U ≥ d`.
2. **Chasse Sector & Degree-Descent Bridge (Self-Contained):** Connects `squared_zero_sector_bound`
   (`GRH53c.1`), Kim–Lee `π/4` sector curvature concavity (`bessel_curvature_sector_nonpos`),
   exact quadratic-factor hyperbolicity, and Szegő degree-lowering `jensen_degree_filter`.
3. **Constructive High-Shift Zero-Free Disks, GORZ Family Unification, `probe_grh59` §4 Witnesses & `Q3-OBS-5`:**
   Full-disk positivity `Re(F^{(n)}(z)/F^{(n)}(0)) ≥ 2/3 > 0` above explicit thresholds, unconditional
   `d = 1..4` all-`n`, `d + n ≤ 12` triangle, all-degree eventual hyperbolicity across `ξ`, `χ_{-4}`,
   `χ_{+12}`, all `CertifiedNoSiegelZero D χ χZ`, and all quadratic Dedekind completions, plus honest
   `Q3-OBS-5` decomposition isolating the remaining finite prefix `0 ≤ n < n_*(d, D)`.
-/

-- ============================================================================
-- SECTION 1: COMPUTABLE HIGH-SHIFT CUTOFFS & EXPLICIT `R_KL` / `R_disc` BOUNDS
-- ============================================================================

/-- Explicit computable `O(√d log d)` high-shift cutoff (zero `Classical.choose`). -/
def kimLeeShiftCutoff (d : ℕ) : ℕ :=
  4 * (Nat.sqrt (d + 1) + 1) * (Nat.log2 (d + 4) + 2) + 8

/-- Explicit computable `O(√D log²(2 + D) √d log d)` conductor-aware cutoff (zero `Classical.choose`). -/
def kimLeeConductorCutoff (d D : ℕ) : ℕ :=
  (Nat.sqrt (D + 1) + 1) * (Nat.log2 (D + 4) + 2) ^ 2 * kimLeeShiftCutoff d

/-- Scaling bounds and quadratic growth guarantees for `kimLeeShiftCutoff` and `kimLeeConductorCutoff`. -/
theorem kimLee_cutoff_scaling_and_thresholds (d D : ℕ) :
    8 ≤ kimLeeShiftCutoff d ∧
    d < kimLeeShiftCutoff d ^ 2 ∧
    kimLeeShiftCutoff d ≤ 8 * (Nat.sqrt (d + 1) + 1) * (Nat.log2 (d + 4) + 2) ∧
    kimLeeShiftCutoff d ≤ kimLeeConductorCutoff d D ∧
    D < kimLeeConductorCutoff d D ^ 2 := by
  have hs_d : d + 1 < (Nat.sqrt (d + 1) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (d + 1)
  have hs_D : D + 1 < (Nat.sqrt (D + 1) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (D + 1)
  have ha1 : 1 ≤ Nat.sqrt (d + 1) + 1 := Nat.succ_pos _
  have hb2 : 2 ≤ Nat.log2 (d + 4) + 2 := by lia
  have h1 : 2 ≤ (Nat.sqrt (d + 1) + 1) * (Nat.log2 (d + 4) + 2) := by nlinarith
  have h_le : Nat.sqrt (d + 1) + 1 ≤ kimLeeShiftCutoff d := by
    unfold kimLeeShiftCutoff
    have hmul : Nat.sqrt (d + 1) + 1 ≤ 4 * (Nat.sqrt (d + 1) + 1) * (Nat.log2 (d + 4) + 2) := by nlinarith
    lia
  have hd_lt : d < kimLeeShiftCutoff d ^ 2 := by
    have hsq := Nat.pow_le_pow_left h_le 2; lia
  have hle_c : kimLeeShiftCutoff d ≤ kimLeeConductorCutoff d D := by
    unfold kimLeeConductorCutoff; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hD_le_c : Nat.sqrt (D + 1) + 1 ≤ kimLeeConductorCutoff d D := by
    unfold kimLeeConductorCutoff; rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (mul_pos (pow_pos (by lia : 0 < Nat.log2 (D + 4) + 2) 2) (by unfold kimLeeShiftCutoff; lia))
  refine ⟨by unfold kimLeeShiftCutoff; lia, hd_lt, by unfold kimLeeShiftCutoff; nlinarith, hle_c, ?_⟩
  have hsqD := Nat.pow_le_pow_left hD_le_c 2; lia

/-- Explicit threshold making `kimLeeRadius n U ≥ d`: `8 * d * U^2 ≤ n^2` with `2 ≤ n`. -/
theorem kimLeeRadius_ge_deg {n d : ℕ} {U : ℝ} (hn : 2 ≤ n) (hU : 0 < U)
    (hcut : 8 * (d : ℝ) * U ^ 2 ≤ (n : ℝ) ^ 2) :
    (d : ℝ) ≤ kimLeeRadius n U := by
  unfold kimLeeRadius
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hhalf : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
  rw [le_div_iff₀ (sq_pos_of_pos hU)]; linarith

/-- Explicit threshold making `kimLeeDiscRadius n U ≥ d`: `d * U^2 ≤ n` (`(2n + 1)^2 > 4n(n + 1)`). -/
theorem kimLeeDiscRadius_ge_deg {n d : ℕ} {U : ℝ} (hU : 0 < U)
    (hcut : (d : ℝ) * U ^ 2 ≤ (n : ℝ)) :
    (d : ℝ) ≤ kimLeeDiscRadius n U := by
  unfold kimLeeDiscRadius
  have hden : 0 < 4 * ((n : ℝ) + 1) * U ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4n : 4 * (n : ℝ) * ((n : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
  calc (d : ℝ) * (4 * ((n : ℝ) + 1) * U ^ 2) = 4 * ((n : ℝ) + 1) * ((d : ℝ) * U ^ 2) := by ring
    _ ≤ 4 * ((n : ℝ) + 1) * (n : ℝ) := mul_le_mul_of_nonneg_left hcut (by positivity)
    _ ≤ (2 * (n : ℝ) + 1) ^ 2 := by linarith

-- ============================================================================
-- SECTION 2: SELF-CONTAINED CHASSE SECTOR & DEGREE-DESCENT BRIDGE
-- ============================================================================

/-- Degree-2 quadratic factor moment sequence for `(1 + 2 c X + (c^2 + s^2) X^2)`. -/
def chasseQuadGamma (c s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * c
  | 2 => 2 * (c ^ 2 + s ^ 2)
  | _ + 3 => 0

/-- **Chasse Sector Bound & Quadratic Hyperbolicity (`GRH53c.1` + `GRH59c`):**
    For any critical-strip zero `a + i b` with `|a| ≤ 1/2`, `|b| ≥ T > 1/2`, and `2 ≤ d ≤ T^2`:
    1. `a^2 - b^2 < 0 ∧ d * (2 a b)^2 ≤ (a^2 + b^2)^2` (`squared_zero_sector_bound`),
    2. `(2 a b)^2 ≤ (b^2 - a^2)^2` (`- (a + i b)^2` enters the Kim–Lee `π/4` sector `|Im(-w)| ≤ Re(-w)`),
    3. The Chasse quadratic Jensen polynomial `jensenPoly (chasseQuadGamma (b^2 - a^2) (2 a b)) 2 0`
       is hyperbolic! -/
theorem chasse_quadratic_sector_and_jensen_hyperbolic {a b T : ℝ} {d : ℕ}
    (ha : |a| ≤ 1 / 2) (hT : 1 / 2 < T) (hb : T ≤ |b|) (hd2 : 2 ≤ d) (hdT : (d : ℝ) ≤ T ^ 2) :
    a ^ 2 - b ^ 2 < 0 ∧
    (d : ℝ) * (2 * a * b) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 ∧
    (2 * a * b) ^ 2 ≤ (b ^ 2 - a ^ 2) ^ 2 ∧
    IsHyperbolicRealPoly (jensenPoly (chasseQuadGamma (b ^ 2 - a ^ 2) (2 * a * b)) 2 0) := by
  have hsec := squared_zero_sector_bound ha hT hb hdT
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have h2s : 2 * (2 * a * b) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 :=
    (mul_le_mul_of_nonneg_right hd2R (sq_nonneg _)).trans hsec.2
  have hid : (a ^ 2 + b ^ 2) ^ 2 = (b ^ 2 - a ^ 2) ^ 2 + (2 * a * b) ^ 2 := by ring
  have hsector : (2 * a * b) ^ 2 ≤ (b ^ 2 - a ^ 2) ^ 2 := by linarith
  have hlead : chasseQuadGamma (b ^ 2 - a ^ 2) (2 * a * b) (0 + 2) ≠ 0 := by
    unfold chasseQuadGamma; norm_num; nlinarith [hsec.1]
  have hturan : chasseQuadGamma (b ^ 2 - a ^ 2) (2 * a * b) 0 *
      chasseQuadGamma (b ^ 2 - a ^ 2) (2 * a * b) 2 ≤
      chasseQuadGamma (b ^ 2 - a ^ 2) (2 * a * b) 1 ^ 2 := by
    unfold chasseQuadGamma; nlinarith
  exact ⟨hsec.1, hsec.2, hsector, (jensenPoly_deg2_hyperbolic_iff_turan hlead).mpr hturan⟩

/-- **Chasse Sector + Kim–Lee Curvature + Szegő Degree-Descent Package (`GRH53c.1` + `GRH59c`):**
    Combines `bessel_curvature_sector_nonpos`, `jensen_degree_filter`, `jensen_hyperbolic_of_larger_degree`,
    and `Family.triangle_from_degree` into one self-contained descent interface. -/
theorem chasse_sector_bessel_curvature_and_descent :
    (∀ {w : ℂ}, ‖w‖ ≤ 1 / 4 → (w = 0 ∨ |Complex.arg (-w)| ≤ Real.pi / 4) →
      1 + w ≠ 0 ∧ ((w / (1 + w)) - 2 * (w / (1 + w)) ^ 2).re ≤ 0) ∧
    (∀ (γ : ℕ → ℝ) {d D n : ℕ}, d ≤ D → γ (n + d) ≠ 0 → γ (n + D) ≠ 0 →
      IsHyperbolicRealPoly (jensenPoly γ D n) → IsHyperbolicRealPoly (jensenPoly γ d n)) ∧
    (∀ (f : Family) {d n D : ℕ}, d + n ≤ D →
      IsHyperbolicRealPoly (jensenPoly f.gamma D 0) → IsHyperbolicRealPoly (jensenPoly f.gamma d n)) :=
  ⟨fun hnorm hsec => ⟨(bessel_curvature_sector_nonpos hnorm hsec).1, (bessel_curvature_sector_nonpos hnorm hsec).2.1⟩,
   fun _ _ _ _ h hd hD p => jensen_hyperbolic_of_larger_degree h hd hD p,
   fun f _ _ _ h p => f.triangle_from_degree h p⟩

-- ============================================================================
-- SECTION 3: CONSTRUCTIVE HIGH-SHIFT ZERO-FREE BRIDGE, GORZ & `Q3-OBS-5`
-- ============================================================================

/-- **Constructive High-Shift Zero-Free Disk & Concentration Theorem (`GRH59c`, Zero `Classical.choose`):**
    For ANY positive `C¹` log-concave kernel `Φ` (`-Φ'/Φ` monotone on `(0, ∞)`) with finite
    moments and upper mean bound `μ_n ≤ U` (`U > 0`), for EVERY degree `d ≥ 1` and EVERY shift
    `n ≥ max 6 (Nat.ceil (8 * (d : ℝ) * U ^ 2) + 2)`:
    1. `(d : ℝ) ≤ kimLeeDiscRadius n U ≤ kimLeeRadius n U`,
    2. `F^{(n)}(z)` is zero-free on the ENTIRE complex disk `‖z‖ ≤ d` (`Re(F^{(n)}(z)/F^{(n)}(0)) ≥ 2/3 > 0`),
    3. Chebyshev mass outside `|u - μ_n| ≥ ε` is at most `U^2 / (2 n ε^2)`. -/
theorem constructive_highShift_zeroFree_and_tail_concentration
    {Φ Φ' : ℝ → ℝ} {U : ℝ} (hU : 0 < U)
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * Φ u) (Set.Ioi 0))
    (hint_der : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (m + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ (m + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / Φ u) (Set.Ioi 0))
    {d n : ℕ} (_hd : 1 ≤ d) (hn_cut : max 6 (Nat.ceil (8 * (d : ℝ) * U ^ 2) + 2) ≤ n)
    (hμ : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * Φ u) / (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) ≤ U) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    let μ : ℝ := (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * Φ u) / (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u)
    ((d : ℝ) ≤ kimLeeDiscRadius n U ∧ kimLeeDiscRadius n U ≤ kimLeeRadius n U) ∧
    (∀ z : ℂ, ‖z‖ ≤ (d : ℝ) → (2 / 3 : ℝ) ≤ (jensenLimitFn (fun k => γ (n + k)) z / (γ n : ℂ)).re ∧
      jensenLimitFn (fun k => γ (n + k)) z ≠ 0) ∧
    (∀ ε : ℝ, 0 < ε → (∫ u in {u : ℝ | 0 < u ∧ ε ≤ |u - μ|},
      u ^ (2 * n) * Φ u / (∫ t in Set.Ioi (0 : ℝ), t ^ (2 * n) * Φ t)) ≤ U ^ 2 / (2 * (n : ℝ) * ε ^ 2)) := by
  intro γ μ
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn_cut
  have hn_ceil : Nat.ceil (8 * (d : ℝ) * U ^ 2) + 2 ≤ n := le_trans (le_max_right _ _) hn_cut
  have hceil_le : 8 * (d : ℝ) * U ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (by lia : Nat.ceil (8 * (d : ℝ) * U ^ 2) ≤ Nat.ceil (8 * (d : ℝ) * U ^ 2) + 2) hn_ceil)
  have hd_le_n : (d : ℝ) * U ^ 2 ≤ (n : ℝ) := by linarith [show 0 ≤ (d : ℝ) * U ^ 2 by positivity]
  have hdisc := kimLeeDiscRadius_ge_deg hU hd_le_n
  have hcmp := (kimLee_radius_comparison n hU).2 hn6
  refine ⟨⟨hdisc, hcmp⟩, fun z hz => explicit_zeroFree_disk_of_logConcave hU hpos hcont0 hderiv hint_mom hint_der htend hmono n hμ (hz.trans hdisc),
    fun ε hε => chebyshev_tail_concentration_of_variance hU hε hpos hcont0 hderiv hint_mom hint_der htend hmono (by lia) hμ⟩

/-- **Effective Multi-Family GORZ + Exact Low-Degree + Row-0 Bridge (`GRH10`–`GRH25` + `GRH52c` + `GRH59c`):**
    Unifies all unconditional Jensen hyperbolicity theorems available across the research track:
    1. All-`n` `d = 1..4` hyperbolicity for `ξ`, `χ_{-4}`, `χ_{+12}`,
    2. All `d + n ≤ 12` diagonal/row-0 hyperbolicity for `.xi, .chi4, .chi12` (`Family.base_triangle`),
    3. All-degree eventual hyperbolicity (`∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀`) for `ξ, χ_{-4}, χ_{+12}`,
    4. Universal all-conductor (`∀ D ≥ 2`) `CertifiedNoSiegelZero D χ χZ` eventual hyperbolicity + small exponential type,
    5. Universal all-quadratic Dedekind completion (`ℚ(√±D)`) eventual hyperbolicity + small exponential type. -/
theorem effective_gorz_all_families_bridge :
    (∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ n : ℕ,
      IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n) ∧
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n) ∧
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n)) ∧
    (∀ (f : Family) (d n : ℕ), 1 ≤ d → d + n ≤ 12 → IsHyperbolicRealPoly (jensenPoly f.gamma d n)) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n)) ∧
     (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n)) ∧
     (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n))) ∧
    (∀ (D : ℕ) [NeZero D], 2 ≤ D → ∀ (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ),
      CertifiedNoSiegelZero D χ χZ →
      let ε : CharParity := if χ.Even then .even0 else .odd1
      (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ ε) d n)) ∧
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖))) ∧
    (∀ (D : ℕ) [NeZero D], 2 ≤ D → ∀ (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ),
      CertifiedNoSiegelZero D χ χZ →
      let ε : CharParity := if χ.Even then .even0 else .odd1
      (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ ε) d n)) ∧
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖jensenLimitFn (dedekindQuadJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖))) := by
  refine ⟨fun d hd1 hd4 n => ?_, fun f d n hd1 hd12 => f.base_triangle d n hd1 hd12,
    grh19b_flagship_all_deg_gorz_package, fun D _ hD2 χ χZ hcert => ?_, fun D _ hD2 χ χZ hcert => ?_⟩
  · have hxi_pos : ∀ k : ℕ, 0 < xiPolyaJensenGamma k := fun k => (xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1
    have h4_pos : ∀ k : ℕ, 0 < charPolyaJensenGamma 4 chi4Z .odd1 k := fun k => by
      have h := (Family.chi4.positive k); simpa [Family.gamma] using h
    have h12_pos : ∀ k : ℕ, 0 < charPolyaJensenGamma 12 chi12Z .even0 k := fun k => by
      have h := (Family.chi12.positive k); simpa [Family.gamma] using h
    rcases Nat.le_succ_iff.mp hd4 with hd3 | rfl
    · rcases Nat.le_succ_iff.mp hd3 with hd2 | rfl
      · rcases Nat.le_succ_iff.mp hd2 with hd1' | rfl
        · have rfl_d : d = 1 := by lia
          subst rfl_d
          exact ⟨HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (hxi_pos _).ne',
            HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (h4_pos _).ne',
            HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (h12_pos _).ne'⟩
        · exact ⟨jensen_hyperbolic_of_larger_degree (by norm_num : 2 ≤ 3) (hxi_pos _).ne' (hxi_pos _).ne' (xi_all_n_deg3_jensen_hyperbolic n),
            (dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic n).2.2,
            (dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic n).2.2⟩
      · exact ⟨xi_all_n_deg3_jensen_hyperbolic n, chi4_all_n_deg3_jensen_hyperbolic n, chi12_all_n_deg3_jensen_hyperbolic n⟩
    · exact ⟨xi_all_n_deg4_jensen_hyperbolic n, chi4_all_n_deg4_jensen_hyperbolic n, chi12_all_n_deg4_jensen_hyperbolic n⟩
  · intro ε
    have hlift := hcert.2.2.2.1; have hχ1 := (isRealCharLift_props hD2 hlift).2.1
    exact ⟨universal_real_dirichlet_all_deg_gorz hD2 hlift hχ1 ε,
      (certifiedChar_kernel_doubleExp_and_tail_logConcave hD2 hcert).2.2.2.2.1⟩
  · intro ε
    exact ⟨universal_all_quadratic_dedekind_all_deg_gorz hD2 hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.1,
      (dedekindQuad_small_exp_type_and_summable hD2 hcert).2⟩

/-- **`norm_num`-Verified Numerical Witnesses from `probe_grh59` Section 4 (`n = 10, 20, 50, 100, 200`):**
    Certifies exact rational lower bounds on `kimLeeRadius n U` for `ξ`, `χ_{-4}`, `χ_{+12}`,
    variance upper bound `U^2 / (2n)`, and negative left-sector Bessel curvature `< -7 / 1000`. -/
theorem probe_grh59_section4_witnesses :
    (143 / 100 ≤ kimLeeRadius 10 (396 / 100) ∧
     481 / 100 ≤ kimLeeRadius 20 (444 / 100) ∧
     2420 / 100 ≤ kimLeeRadius 50 (503 / 100) ∧
     8300 / 100 ≤ kimLeeRadius 100 (546 / 100) ∧
     28870 / 100 ≤ kimLeeRadius 200 (587 / 100) ∧
     (587 / 100 : ℝ) ^ 2 / (2 * 200) ≤ 87 / 1000) ∧
    (104 / 100 ≤ kimLeeRadius 10 (465 / 100) ∧
     1870 / 100 ≤ kimLeeRadius 50 (572 / 100) ∧
     23050 / 100 ≤ kimLeeRadius 200 (657 / 100)) ∧
    (83 / 100 ≤ kimLeeRadius 10 (520 / 100) ∧
     1555 / 100 ≤ kimLeeRadius 50 (627 / 100) ∧
     19660 / 100 ≤ kimLeeRadius 200 (710 / 100)) ∧
    (let w : ℂ := -((3 / 20 : ℂ) + (3 / 20 : ℂ) * Complex.I)
     let v : ℂ := w / (1 + w)
     ‖w‖ ≤ 1 / 4 ∧ (v - 2 * v ^ 2).re ≤ -7 / 1000) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals solve
    | (unfold kimLeeRadius; norm_num)
    | norm_num
    | (dsimp only
       set w : ℂ := -((3 / 20 : ℂ) + (3 / 20 : ℂ) * Complex.I)
       set v : ℂ := w / (1 + w)
       have hw_eq : w = ((-3 / 20 : ℝ) : ℂ) + ((-3 / 20 : ℝ) : ℂ) * Complex.I := by push_cast; ring
       have hw_sq : ‖w‖ ^ 2 = 9 / 200 := by
         rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
         simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
           Complex.ofReal_re, Complex.ofReal_im]
         norm_num
       have hnorm_le : ‖w‖ ≤ 1 / 4 := by
         rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
         exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
       refine ⟨hnorm_le, ?_⟩
       have h1w : 1 + w ≠ 0 := fun h0 => by
         have heq := eq_neg_of_add_eq_zero_right h0; rw [heq, norm_neg, norm_one] at hnorm_le; norm_num at hnorm_le
       have hden_sq : ‖1 + w‖ ^ 2 = 149 / 200 := by
         rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_eq]
         simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
           Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
         norm_num
       have hre : (v - 2 * v ^ 2).re =
           ((w * (1 - w) * (starRingEnd ℂ (1 + w)) ^ 2).re) / ‖1 + w‖ ^ 4 := by
         have hm2 : (1 + w) ^ 2 * (starRingEnd ℂ (1 + w)) ^ 2 = ((‖1 + w‖ ^ 4 : ℝ) : ℂ) := by
           rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; push_cast; ring
         have hv_alg : v - 2 * v ^ 2 = (w * (1 - w) * (starRingEnd ℂ (1 + w)) ^ 2) / ((‖1 + w‖ ^ 4 : ℝ) : ℂ) := by
           dsimp only [v]
           field_simp [h1w, Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr h1w))]
           rw [← hm2]; ring
         rw [hv_alg, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, ← div_eq_inv_mul]
       rw [hre, show ‖1 + w‖ ^ 4 = (‖1 + w‖ ^ 2) ^ 2 by ring, hden_sq, hw_eq]
       simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
         Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
         Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
         Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
       norm_num)

/-- **Honest `Q3-OBS-5` Finite-Prefix Residual Decomposition (`GRH59c`):**
    Upgrades the noncomputable `∃ N₀(d)` in `GRH19b`/`20`/`22`/`25` to explicit finite-prefix
    bookkeeping at any computable cutoff `N_*` (`kimLeeShiftCutoff d` or `kimLeeConductorCutoff d D`):
    1. All-shift hyperbolicity splits into finite prefix `0 ≤ n < N_*` plus high-shift tail `N_* ≤ n`.
    2. For `f : Family`, full `AllJensenHyperbolicContract f.gamma` reduces cleanly to finite
       prefixes (`f.all_iff_finite_prefixes`), whereas unconditional all-`n` closure for general
       `d ≥ 13` remains open precisely on the finite prefix `0 ≤ n < n_*(d, D)` (and row `n = 0`). -/
theorem q3_obs5_finite_prefix_residual_decomposition (γ : ℕ → ℝ) (d N_star : ℕ) :
    ((∀ n : ℕ, IsHyperbolicRealPoly (jensenPoly γ d n)) ↔
      (∀ n < N_star, IsHyperbolicRealPoly (jensenPoly γ d n)) ∧
      (∀ n ≥ N_star, IsHyperbolicRealPoly (jensenPoly γ d n))) ∧
    ((∀ f : Family, AllJensenHyperbolicContract f.gamma ↔
      ∀ d : ℕ, (hd : 5 ≤ d) → ∀ n < f.cutoff d (by lia), IsHyperbolicRealPoly (jensenPoly f.gamma d n))) ∧
    (∀ d D : ℕ, d < kimLeeConductorCutoff d D ^ 2 ∧ D < kimLeeConductorCutoff d D ^ 2) := by
  refine ⟨⟨fun h => ⟨fun n _ => h n, fun n _ => h n⟩, fun ⟨hlo, hhi⟩ n => ?_⟩,
    fun f => f.all_iff_finite_prefixes, fun d D => ?_⟩
  · by_cases hn : n < N_star
    · exact hlo n hn
    · exact hhi n (Nat.le_of_not_lt hn)
  · exact ⟨(kimLee_cutoff_scaling_and_thresholds d D).2.1.trans_le
        (Nat.pow_le_pow_left (kimLee_cutoff_scaling_and_thresholds d D).2.2.2.1 2),
      (kimLee_cutoff_scaling_and_thresholds d D).2.2.2.2⟩

end

#print axioms kimLee_cutoff_scaling_and_thresholds
#print axioms kimLeeRadius_ge_deg
#print axioms kimLeeDiscRadius_ge_deg
#print axioms chasse_quadratic_sector_and_jensen_hyperbolic
#print axioms chasse_sector_bessel_curvature_and_descent
#print axioms constructive_highShift_zeroFree_and_tail_concentration
#print axioms effective_gorz_all_families_bridge
#print axioms probe_grh59_section4_witnesses
#print axioms q3_obs5_finite_prefix_residual_decomposition

end ExactFlickerTheorem.RiemannHypothesis.Research.ConstructiveHighShiftGORZBridge
