module

public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.BridgeCardsAttributionCompensationAndScopedGuardrails

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

@[expose] public section

/-!
# Bridge Cards `v2.0` (`AT / CP / GS / DM / IMP`) + Restored Page 16 Bias Lenses (`v3.83.0`)

Pure discrete `ℕ / ℤ` Lean 4.36 formalization (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean) grounded directly
in `#010` (`GridCoord`) and `#013` (`WaveShearQuotientWitness`):
1. **Four Architectural Domains (`DM-01..DM-04`) & Representative Number Fields (Page 16 Restoration):**
   Separates `MathContributor` (source vs. compensated equations, representative number fields,
   explicit `NumberFieldBiasLens`, and mathematical inversion overlaps) cleanly from `AgentContributor`.
2. **Attribution (`AT-01..AT-03`) & Compensation (`CP-01..CP-03`):**
   Immutable root `SourceAnchor` + forward-only `CompensationStep` delta registers (`0` root mutation).
3. **Extra-Dominal Signed Fiber Discrepancy (`CR-04 / B-18`):**
   Proves `D_S(1) = 0` can hide nonzero fiber lies (`10 → 00`) via an explicit Lean witness on `{5, 7}`,
   whereas `ℓ¹` fiber norm `∑ |d_j| = 0` characterizes exact pointwise fiber vanishing `∀ j ∈ S, d j = 0`.
4. **Dual-Direction Guardrail Scoping (`GS-01..GS-04`) & Mandatory Invariants (`IMP-01..IMP-04`):**
   - `gs01_never_defers_hard_soundness`: hard soundness failures (incomplete stubs, `0xFF-01`, `HM-GRIND-02`,
     `CC-GUARD-02`, `LAW-4`, `IMP-03`) are ALWAYS rejected regardless of `isTerminal` or `hop`.
   - `gs02_waveshear_lift_restores_ucof`: `#010` `GridCoord` + `#013` `WaveShearQuotientWitness`
     jointly restore the quotient cofactor `u_cof` dropped by `LENS-Z-TO-ZMOD`.
   - `gs03_contrapositive_whole_family_veto`: terminal carrier failure vetoes every member of `F(S_0)`.
   - `gs04_cross_family_isolation`: distinct `IMP-04` 6-tuple family keys never cross-contaminate.
   - `imp01_monotone_shrinkage_hops_bounded` & `imp01_ttl_or_stall_escalates_gs03`.
   - `imp03_one_way_projection_pure_discrete`: continuous `ℝ/ℂ` inward weights into `DOM-EFT-CORE`
     are strictly rejected while `GS-03` refutations and exact `RationalPincer` intervals pass.
-/

/-! ## Section 1: Four Architectural Domains, Representative Number Fields & Page 16 Bias Lenses -/

/-- The four architectural domains of Bridge Cards `v2.0` (`DM-01..DM-04`). -/
inductive ArchDomain where
  | domEftCore
  | domCcCompute
  | domAdapterPhys
  | domSwarmOracle
  deriving DecidableEq, Repr

/-- Representative number fields carried by mathematical equations (Page 16 restoration). -/
inductive RepNumberField where
  | nfNat
  | nfInt
  | nfGaussInt
  | nfEisensteinInt
  | nfRat
  | nfReal
  | nfComplex
  | nfZMod
  deriving DecidableEq, Repr

/-- Pure discrete `LAW-4` admissibility for `DOM-EFT-CORE` (`0 ℝ/ℂ`). -/
def isPureDiscreteField : RepNumberField → Bool
  | .nfNat => true
  | .nfInt => true
  | .nfGaussInt => true
  | .nfEisensteinInt => true
  | .nfRat => true
  | .nfZMod => true
  | .nfReal => false
  | .nfComplex => false

theorem real_and_complex_not_pure_discrete :
    isPureDiscreteField .nfReal = false ∧ isPureDiscreteField .nfComplex = false :=
  ⟨rfl, rfl⟩

theorem discrete_fields_admissible :
    isPureDiscreteField .nfNat = true ∧
    isPureDiscreteField .nfInt = true ∧
    isPureDiscreteField .nfGaussInt = true ∧
    isPureDiscreteField .nfEisensteinInt = true ∧
    isPureDiscreteField .nfRat = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Number-Field Bias Lens (`BiasLens(F₁ → F₂)`): explicit information loss on field crossing. -/
structure NumberFieldBiasLens where
  fromField : RepNumberField
  toField : RepNumberField
  dropsQuotientCofactor : Bool
  dropsIntegerStaircase : Bool
  dropsConjugatePhase : Bool
  dropsSignedRemainder : Bool
  crossesLaw4Boundary : Bool
  deriving DecidableEq, Repr

/-- Canonical `LENS-Z-TO-ZMOD`: `ℤ → ℤ/mℤ` drops `u_cof` unless restored by `#013` Wave-Shear. -/
def lensZToZMod : NumberFieldBiasLens :=
  { fromField := .nfInt, toField := .nfZMod
    dropsQuotientCofactor := true, dropsIntegerStaircase := false
    dropsConjugatePhase := false, dropsSignedRemainder := false, crossesLaw4Boundary := false }

/-- Canonical `LENS-Q-TO-C`: `ℚ → ℂ` crosses the `LAW-4` boundary (governed by `IMP-03`). -/
def lensQToC : NumberFieldBiasLens :=
  { fromField := .nfRat, toField := .nfComplex
    dropsQuotientCofactor := false, dropsIntegerStaircase := false
    dropsConjugatePhase := false, dropsSignedRemainder := false, crossesLaw4Boundary := true }

/-- Mathematical Equation Contributor (`SOURCE` vs `COMPENSATED`), distinct from `AgentContributor`. -/
inductive MathContribRole where
  | sourceAnchor
  | compensatedDownstream
  deriving DecidableEq, Repr

structure MathContributor where
  contribId : ℕ
  role : MathContribRole
  domain : ArchDomain
  field : RepNumberField
  anchor5uplId : ℕ
  inversionOverlapCount : ℕ
  deriving DecidableEq, Repr

/-- Agentic/Human Worker Contributor (`.5upl` vs `.5upp` promotion tier). -/
inductive PromotionTier where
  | tier5uplLean
  | tier5uppEmpirical
  deriving DecidableEq, Repr

structure AgentContributor where
  agentId : ℕ
  tier : PromotionTier
  domain : ArchDomain
  deriving DecidableEq, Repr

/-! ## Section 2: Attribution (`AT-01..03`), Compensation (`CP-01..03`) & `GS-02` Wave-Shear Restoration -/

/-- Immutable originating source anchor `S₀` (`AT-01..AT-03`). -/
structure SourceAnchor where
  anchorId : ℕ
  domain : ArchDomain
  field : RepNumberField
  anchorModulus : ℕ
  anchorModulus_pos : 0 < anchorModulus

/-- Forward-only compensation step (`CP-01..CP-03`): carries explicit `Δ` without mutating `S₀`. -/
structure CompensationStep where
  root : SourceAnchor
  stepIndex : ℕ
  residualDelta : ℤ
  overlapCredit : ℕ

/-- `AT-02` Immutable Root Invariance: applying any forward compensation leaves `root` identical. -/
def applyCompensation (s : CompensationStep) (deltaUpdate : ℤ) (extraCredit : ℕ) : CompensationStep :=
  { root := s.root
    stepIndex := s.stepIndex + 1
    residualDelta := s.residualDelta + deltaUpdate
    overlapCredit := s.overlapCredit + extraCredit }

theorem at02_compensation_preserves_immutable_root (s : CompensationStep) (d : ℤ) (c : ℕ) :
    (applyCompensation s d c).root = s.root ∧
    (applyCompensation s d c).stepIndex = s.stepIndex + 1 :=
  ⟨rfl, rfl⟩

/-- `GS-02` Referential Anchor Restoration: lifting an address `x` onto `#010` `GridCoord A` and
    `#013` `WaveShearQuotientWitness` restores BOTH `(t_wave, r_slot)` and `(u_cof, rem)` dropped
    by `lensZToZMod` (`A * t_wave + r_slot = d * u_cof + rem` and `x = d * u_cof + rem`). -/
theorem gs02_waveshear_lift_restores_ucof (A d x : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) :
    let g := toGridCoord A hA x
    ∃ W : WaveShearQuotientWitness,
      ofGridCoord g = x ∧
      W.cardinal = x ∧
      A * g.t_wave + g.r_slot = d * W.u_cof + W.rem ∧
      W.rem < d := by
  intro g
  obtain ⟨W, hWA, hWd, hWcard, _⟩ := mkWaveShearQuotientWitness A hA d hd x
  refine ⟨W, ofGridCoord_toGridCoord hA x, hWcard, ?_, ?_⟩
  · have h1 : A * g.t_wave + g.r_slot = x := ofGridCoord_toGridCoord hA x
    have h2 : d * W.u_cof + W.rem = x := by
      have hge := W.h_grid_eq
      rw [hWA, hWd] at hge
      have hwc : W.A * W.t_wave + W.r_slot = x := hWcard
      rw [hWA] at hwc
      exact hge.symm.trans hwc
    exact h1.trans h2.symm
  · simpa [hWd] using W.hrem_lt

/-! ## Section 3: Extra-Dominal Signed Fiber Discrepancy (`CR-04` / `B-18` / `10 → 00`) -/

/-- Exact signed fiber discrepancy `d_j = 1_X(j) - 1_G(j) - B_sum(j)` at physical address `j`. -/
def signedFiberDiscrepancy (fX fG fB : ℕ → ℤ) (j : ℕ) : ℤ :=
  fX j - fG j - fB j

/-- Aggregate generating-function evaluation `D_S(1) = ∑_{j ∈ S} d_j`. -/
def aggregateDiscrepancy (S : Finset ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ j ∈ S, d j

/-- Exact `ℓ¹` fiber residual norm `‖d‖₁ = ∑_{j ∈ S} |d_j|`. -/
def fiberL1Norm (S : Finset ℕ) (d : ℕ → ℤ) : ℕ :=
  ∑ j ∈ S, (d j).natAbs

theorem signedFiberDiscrepancy_exact_zero_imp_agg_zero (S : Finset ℕ) (d : ℕ → ℤ)
    (hz : ∀ j ∈ S, d j = 0) : aggregateDiscrepancy S d = 0 := by
  unfold aggregateDiscrepancy
  exact Finset.sum_eq_zero hz

/-- `ℓ¹` fiber norm vanishes if and only if EVERY physical fiber address has `d_j = 0`! -/
theorem signedFiberDiscrepancy_l1_eq_zero_iff (S : Finset ℕ) (d : ℕ → ℤ) :
    fiberL1Norm S d = 0 ↔ ∀ j ∈ S, d j = 0 := by
  unfold fiberL1Norm
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h j hj
    exact Int.natAbs_eq_zero.mp (h j hj)
  · intro h j hj
    rw [h j hj]
    rfl

/-- Explicit Lean witness of hidden cancellation (`10 → 00`):
    on physical addresses `{5, 7}`, `D_S(1) = 0`, yet `d(5) = +1`, `d(7) = -1`, and `‖d‖₁ = 2 > 0`! -/
def hiddenCancelFX (j : ℕ) : ℤ := if j = 5 then 1 else 0
def hiddenCancelFG (j : ℕ) : ℤ := if j = 7 then 1 else 0
def hiddenCancelFB (_j : ℕ) : ℤ := 0

theorem signedFiberDiscrepancy_hidden_cancellation_witness :
    let S : Finset ℕ := {5, 7}
    let d := signedFiberDiscrepancy hiddenCancelFX hiddenCancelFG hiddenCancelFB
    aggregateDiscrepancy S d = 0 ∧
    fiberL1Norm S d = 2 ∧
    (∃ j ∈ S, d j ≠ 0) := by
  intro S d
  have h57 : (5 : ℕ) ≠ 7 := by norm_num
  have hagg : aggregateDiscrepancy S d = 0 := by
    simp only [S, d, aggregateDiscrepancy, signedFiberDiscrepancy, hiddenCancelFX, hiddenCancelFG,
      hiddenCancelFB, Finset.sum_pair h57]
    norm_num
  have hl1 : fiberL1Norm S d = 2 := by
    simp only [S, d, fiberL1Norm, signedFiberDiscrepancy, hiddenCancelFX, hiddenCancelFG,
      hiddenCancelFB, Finset.sum_pair h57]
    norm_num
  refine ⟨hagg, hl1, 5, Finset.mem_insert_self 5 {7}, ?_⟩
  simp only [d, signedFiberDiscrepancy, hiddenCancelFX, hiddenCancelFG, hiddenCancelFB]
  norm_num

/-! ## Section 4: Dual-Direction Guardrail Scoping (`GS-01..GS-04`) & Sanity Invariants (`IMP-01..IMP-04`) -/

/-- `IMP-01` Hard Deferral TTL constant (`MAX_DEFERRED_HOPS = 3`). -/
def maxDeferredHops : ℕ := 3

/-- Inward feedback classification for `IMP-03` One-Way `LAW-4` Weight Projection. -/
inductive InwardFeedbackKind where
  | none
  | gs03Refutation
  | rationalPincerInterval
  | continuousRCWeight
  deriving DecidableEq, Repr

/-- `IMP-03` One-Way `LAW-4` Projection Predicate: in `DOM-EFT-CORE`, field must be pure discrete
    and continuous `ℝ/ℂ` weights are strictly forbidden inward. -/
def imp03Admissible (dom : ArchDomain) (field : RepNumberField) (fb : InwardFeedbackKind) : Bool :=
  match dom with
  | .domEftCore =>
      isPureDiscreteField field && (fb != .continuousRCWeight)
  | _ => true

theorem imp03_rejects_continuous_rc_weight_in_eft_core (f : RepNumberField) :
    imp03Admissible .domEftCore f .continuousRCWeight = false := by
  cases f <;> rfl

theorem imp03_rejects_real_and_complex_in_eft_core (fb : InwardFeedbackKind) :
    imp03Admissible .domEftCore .nfReal fb = false ∧
    imp03Admissible .domEftCore .nfComplex fb = false := by
  cases fb <;> exact ⟨rfl, rfl⟩

theorem imp03_allows_gs03_and_pincer_on_discrete_eft_core (f : RepNumberField)
    (hf : isPureDiscreteField f = true) :
    imp03Admissible .domEftCore f .gs03Refutation = true ∧
    imp03Admissible .domEftCore f .rationalPincerInterval = true := by
  simp [imp03Admissible, hf]

/-- `IMP-04` Complete 6-tuple deterministic cache key bound to `planEpochNonce`. -/
structure Imp04CacheKey where
  domain : ArchDomain
  field : RepNumberField
  sourceAnchorHash : ℕ
  terminalCarrierId : ℕ
  compensationMask : ℕ
  wDHash : ℕ
  planEpochNonce : ℕ
  deriving DecidableEq, Repr

/-- Guardrail arbitration verdict (`GS-01..GS-04` + `IMP-01..IMP-04`). -/
inductive GuardrailStatus where
  | acceptedFamilyStep
  | deferredPendingCompensation
  | familyVetoedGS03
  | hardSoundnessRejected
  deriving DecidableEq, Repr

/-- Input step state for `GS-01..GS-04` evaluation. -/
structure GuardrailStepInput where
  key : Imp04CacheKey
  inwardFeedback : InwardFeedbackKind
  hardSoundnessFail : Bool
  softBoundaryDefect : Bool
  terminalCarrierOk : Bool
  isTerminalStep : Bool
  nextHop : ℕ
  prevL1Norm : Option ℕ
  currL1Norm : ℕ
  deriving DecidableEq, Repr

/-- Strict monotone shrinkage check (`IMP-01`): `‖d_{j+1}‖₁ < ‖d_j‖₁` when a previous norm exists. -/
def natLtBool : ℕ → ℕ → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

def imp01StrictlyShrunk (prev : Option ℕ) (curr : ℕ) : Bool :=
  match prev with
  | none => true
  | some p => natLtBool curr p

private theorem natLtBool_eq_true_iff (a b : ℕ) :
    natLtBool a b = true ↔ a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [natLtBool]
    | succ b => simp [natLtBool]
  | succ a ih =>
    cases b with
    | zero => simp [natLtBool]
    | succ b =>
      simp only [natLtBool, ih]
      exact Nat.succ_lt_succ_iff.symm

/-- Pure-discrete `≤` helper (zero forbidden decision tactics). -/
def natLeBool : ℕ → ℕ → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBool_eq_true_iff (a b : ℕ) : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => simp [natLeBool]
  | succ a ih =>
    cases b with
    | zero => simp [natLeBool]
    | succ b =>
      simp only [natLeBool, ih]
      exact Nat.succ_le_succ_iff.symm

/-- Deterministic `GS-01..GS-04` + `IMP-01..IMP-04` Guardrail Evaluator. -/
def evalGuardrailStep (inp : GuardrailStepInput) : GuardrailStatus :=
  if inp.hardSoundnessFail || !(imp03Admissible inp.key.domain inp.key.field inp.inwardFeedback) then
    .hardSoundnessRejected
  else if !inp.terminalCarrierOk then
    .familyVetoedGS03
  else if !inp.softBoundaryDefect then
    .acceptedFamilyStep
  else if inp.isTerminalStep then
    .familyVetoedGS03
  else if !(natLeBool inp.nextHop maxDeferredHops) || !(imp01StrictlyShrunk inp.prevL1Norm inp.currL1Norm) then
    .familyVetoedGS03
  else
    .deferredPendingCompensation

/-- **Test Case C (`GS-01` Hard Soundness Invariance):**
    No non-terminal flag, hop count, or carrier flag can EVER defer a hard soundness failure! -/
theorem gs01_never_defers_hard_soundness (inp : GuardrailStepInput)
    (hh : inp.hardSoundnessFail = true) :
    evalGuardrailStep inp = .hardSoundnessRejected := by
  simp [evalGuardrailStep, hh]

/-- **`IMP-03` One-Way `LAW-4` Projection Theorem:**
    Any continuous `ℝ/ℂ` weight or continuous number field inside `DOM-EFT-CORE` is strictly rejected. -/
theorem imp03_one_way_projection_pure_discrete (inp : GuardrailStepInput)
    (hdom : inp.key.domain = .domEftCore)
    (hbad : isPureDiscreteField inp.key.field = false ∨ inp.inwardFeedback = .continuousRCWeight) :
    evalGuardrailStep inp = .hardSoundnessRejected := by
  have himp : imp03Admissible inp.key.domain inp.key.field inp.inwardFeedback = false := by
    rw [hdom]
    rcases hbad with hf | hfb
    · simp [imp03Admissible, hf]
    · rw [hfb]; exact imp03_rejects_continuous_rc_weight_in_eft_core _
  simp [evalGuardrailStep, himp]

/-- **`GS-03` Contrapositive Whole-Family Veto:**
    If the terminal carrier fails on a sound family, EVERY step in that family is vetoed immediately. -/
theorem gs03_contrapositive_whole_family_veto (inp : GuardrailStepInput)
    (hsound : inp.hardSoundnessFail = false)
    (himp : imp03Admissible inp.key.domain inp.key.field inp.inwardFeedback = true)
    (hterm : inp.terminalCarrierOk = false) :
    evalGuardrailStep inp = .familyVetoedGS03 := by
  simp [evalGuardrailStep, hsound, himp, hterm]

/-- **`IMP-01` TTL & Monotone-Shrinkage Escalation:**
    Exceeding `maxDeferredHops = 3` or stalling (`currL1Norm ≥ prev`) escalates directly to `GS-03` veto. -/
theorem imp01_ttl_exceeded_escalates_gs03 (inp : GuardrailStepInput)
    (hsound : inp.hardSoundnessFail = false)
    (himp : imp03Admissible inp.key.domain inp.key.field inp.inwardFeedback = true)
    (hterm : inp.terminalCarrierOk = true)
    (hsoft : inp.softBoundaryDefect = true)
    (hgt : maxDeferredHops < inp.nextHop) :
    evalGuardrailStep inp = .familyVetoedGS03 := by
  have hle : natLeBool inp.nextHop maxDeferredHops = false := by
    cases h : natLeBool inp.nextHop maxDeferredHops with
    | false => rfl
    | true =>
      have := (natLeBool_eq_true_iff _ _).mp h
      linarith
  cases ht : inp.isTerminalStep <;> simp [evalGuardrailStep, hsound, himp, hterm, hsoft, ht, hle]

theorem imp01_nonshrinking_residual_escalates_gs03 (inp : GuardrailStepInput) (p : ℕ)
    (hsound : inp.hardSoundnessFail = false)
    (himp : imp03Admissible inp.key.domain inp.key.field inp.inwardFeedback = true)
    (hterm : inp.terminalCarrierOk = true)
    (hsoft : inp.softBoundaryDefect = true)
    (hprev : inp.prevL1Norm = some p)
    (hstall : p ≤ inp.currL1Norm) :
    evalGuardrailStep inp = .familyVetoedGS03 := by
  have hsh : imp01StrictlyShrunk inp.prevL1Norm inp.currL1Norm = false := by
    rw [hprev, imp01StrictlyShrunk]
    cases h : natLtBool inp.currL1Norm p with
    | false => rfl
    | true =>
      have := (natLtBool_eq_true_iff _ _).mp h
      linarith
  cases ht : inp.isTerminalStep <;> simp [evalGuardrailStep, hsound, himp, hterm, hsoft, ht, hsh]

/-- **`IMP-01` Finite Termination Bound on Strictly Decreasing Residual Chains:**
    If `l1 (k + 1) < l1 k` for every `k < m`, then `m ≤ l1 0` (no infinite deferral loops!). -/
theorem imp01_strict_descent_finite_bound (l1 : ℕ → ℕ) (m : ℕ)
    (hdec : ∀ k, k < m → l1 (k + 1) < l1 k) : m ≤ l1 0 := by
  have hgen : ∀ k, k ≤ m → l1 k + k ≤ l1 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      have h1 : l1 (k + 1) + 1 ≤ l1 k := hdec k hkm
      have h2 : l1 k + k ≤ l1 0 := ih (Nat.le_of_lt hkm)
      linarith
  have hm := hgen m (Nat.le_refl m)
  linarith

/-- **`GS-04` Cross-Family Cache Isolation:**
    Writing a `GS-03` veto for family key `k₁` into a cache map `cache : Imp04CacheKey → Option GuardrailStatus`
    NEVER alters the cached status of any distinct sibling family `k₂ ≠ k₁`! -/
def updateFamilyCache (cache : Imp04CacheKey → Option GuardrailStatus)
    (k : Imp04CacheKey) (st : GuardrailStatus) : Imp04CacheKey → Option GuardrailStatus :=
  fun q => if q = k then some st else cache q

theorem gs04_cross_family_isolation (cache : Imp04CacheKey → Option GuardrailStatus)
    (k₁ k₂ : Imp04CacheKey) (hneq : k₂ ≠ k₁) :
    updateFamilyCache cache k₁ .familyVetoedGS03 k₂ = cache k₂ ∧
    updateFamilyCache cache k₁ .familyVetoedGS03 k₁ = some .familyVetoedGS03 := by
  exact ⟨ite_eq_right_iff.mpr fun h => absurd h hneq, ite_eq_left_iff.mpr fun h => absurd rfl h⟩

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.BridgeCardsAttributionCompensationAndScopedGuardrails
