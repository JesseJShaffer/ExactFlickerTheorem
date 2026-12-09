module

public import Topologies.CoordinateGridTopology
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
public import Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
public import Goldbach.Research.PairedContinuation.Pillar19Run26V32MasterBundleBridge
public import Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
public import Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! # `44-M1c` — Pillar 36 Hardened Kurama Tails `1–8` V2 & `MacroStripCertificateV2` Bridge
Pure-discrete (`ℕ`/`ℤ`/`ℚ`, `LAW-4` & `LAW-5` clean) additive closure over `42-M1a`, Pillar 19, `43-M1a`, and `#168`–`#170`:
1. Hardened `MacroStripCertificateV2` (`PF-12` + evaluator trace liveness + work budget), `toV1`, `prime_floor`,
   element-level `#010/#013` conservation, and monotone cap tightening (`harden_caps`);
2. Individually addressable Hardened Kurama Tails `1–8` (`KuramaTail1PronicReflected`..`KuramaTail8MonotoneSurplusLedger`)
   and aggregate `KuramaTails1To8HardenedV2` retaining frozen `KuramaTails1To8Sealed` verbatim. -/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (toGridCoord ofGridCoord ofGridCoord_toGridCoord)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (primorialUpTo)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthBand)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge (mirroredGram maskedDepthCount maskedDelta)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
  (bonfPoly bonfPoly_eq_signed_choose_pred bonfPoly_succ_mul factorial_mul_bonfPoly_eq_prod bonfPoly_eq_zero_ind_of_le bonfPoly_even_nonneg_and_ge_ind bonfPoly_odd_le_ind)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
  (headOnlyMinAnchor cofactor_square_horizon_first_owner_iff mirroredTailCoeff mirroredGram_eq_left_outer_of_gt mirroredGram_eq_right_outer_of_gt
    mirroredGram_eq_zero_of_both_gt mirroredGram_central_pivot mirroredGram_locked_diag mirroredGram_locked_offdiag mirroredGram_row_span_le_v_add_two)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
  (sqShift per_unit_squareInvariant_4W_iff unitSquarePhasesMod4W card_unitSquarePhasesMod4W unified_anchor_divisibility_chain
    mod24_square_quotient_transport_carried multiOffsetSurvMod card_multiOffsetSurvMod_squarefree card_multiOffsetSurv_lifted
    canonicalHitMult canonicalCoveredCarrier canonicalInducedEdges canonicalForestCap canonical_localSupport_forestCap_ge_covered
    markedTwoArmFirstOwner_auto_acyclic linearMirroredGramMatvec linearMirroredGramMatvec_exact shell_fixed_cofactor_power_unique)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge (WaveShearTuple MacroStripCertificate macroStripCertificate_prime_floor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar19Run26V32MasterBundleBridge (KuramaTails1To8Sealed kurama_tails_1_to_8_sealed)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
  (rationalSlope_mirrored_phase_shift_allDepth rationalSlope_guarded_reduced_clock lemniscateFactorPairs mem_lemniscateFactorPairs_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge (ConsecutivePrimes roughFrom prime_pronic_exact_cutoff legendre_shell_skip_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)

@[expose] public section

/-! ## Section 1: Hardened `MacroStripCertificateV2` (`PF-12` + Evaluator Liveness) -/

/-- Canonical constructive block-level `#010/#013` Wave–Shear tuple built from `Bi`. -/
def blockWaveWitness (anchor : ℕ) (Bi : Finset (ℕ × ℕ)) : WaveShearTuple :=
  let q := Bi.sup Prod.fst; let u := Bi.sup Prod.snd; ((q * u) / anchor, (q * u) % anchor, q, u, 0)
/-- Hardened Non-Singleton Macro-Strip Certificate V2 (`PF-12` + evaluator trace liveness + work budget). -/
structure MacroStripCertificateV2 (a U q0 cutoff : ℕ) {ι τ σ : Type} (I : Finset ι) (B : ι → Finset (ℕ × ℕ))
    (cap : ι → ℕ) (R : Finset ℕ) (preStrip : ι → Finset ℕ) (nativePreStripPred : ι → ℕ → Prop)
    (anchor : ℕ) (elemWitness : ℕ × ℕ → WaveShearTuple) (nativeInput : ι → σ) (blockTrace : ι → τ)
    (evalTrace : σ → τ → Finset (ℕ × ℕ)) (traceOps : τ → ℕ) (workBudget naiveOps : ℕ) : Prop where
  hBase : cutoff ≤ q0 ∧ (∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x) ∧
    (∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u → HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ I.biUnion B) ∧
    (∀ i ∈ I, (B i).card ≤ cap i)
  hPreStrip : (∀ i ∈ I, ∀ q : ℕ, q ∈ preStrip i ↔ nativePreStripPred i q) ∧
    (∀ i ∈ I, 2 ≤ (preStrip i).card) ∧ (∀ i ∈ I, ∀ p ∈ B i, p.1 ∈ preStrip i)
  hWave : 1 ≤ anchor ∧ ∀ i ∈ I, ∀ p ∈ B i, let w := elemWitness p
    anchor * w.1 + w.2.1 = p.1 * p.2 ∧ w.2.1 < anchor ∧ w.2.2.1 = p.1 ∧ w.2.2.2.1 = p.2 ∧ w.2.2.2.2 = 0
  hEvalBudget : (∀ i ∈ I, evalTrace (nativeInput i) (blockTrace i) = B i) ∧
    (∑ i ∈ I, traceOps (blockTrace i)) ≤ workBudget ∧ workBudget < naiveOps
/-- Forgetful projection from `MacroStripCertificateV2` to `42-M1a`'s `MacroStripCertificate`. -/
theorem MacroStripCertificateV2.toV1 {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps) :
    MacroStripCertificate a U q0 cutoff I B cap R (fun i => (preStrip i).card) anchor (fun i => blockWaveWitness anchor (B i)) (∑ i ∈ I, traceOps (blockTrace i)) :=
  { hcut := C.hBase.1, hR := C.hBase.2.1, hcov := C.hBase.2.2.1, hcap := C.hBase.2.2.2,
    hpre_nonsingleton := C.hPreStrip.2.1, hAnchorPos := C.hWave.1,
    hWaveWitness := fun i _ => by dsimp only [blockWaveWitness]; exact ⟨by rw [Nat.div_add_mod, Nat.add_zero], Nat.mod_lt _ C.hWave.1⟩,
    hTrackedWork := Nat.le_add_right I.card (∑ i ∈ I, traceOps (blockTrace i)) }
/-- Unconditional prime floor emitted from any `MacroStripCertificateV2` via `toV1`. -/
theorem MacroStripCertificateV2.prime_floor {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps) :
    R.card - (∑ i ∈ I, cap i) ≤ (R.filter Nat.Prime).card := macroStripCertificate_prime_floor C.toV1
/-- Element-level `#010/#013` GridCoord conservation for every certified `(q, u) ∈ B i`. -/
theorem MacroStripCertificateV2.elem_wave_shear_conserved {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps) :
    ∀ i ∈ I, ∀ p ∈ B i, let w := elemWitness p; let g := toGridCoord anchor C.hWave.1 (p.1 * p.2)
      ofGridCoord g = p.1 * p.2 ∧ g.t_wave = w.1 ∧ g.r_slot = w.2.1 ∧ w.2.2.1 = p.1 ∧ w.2.2.2.1 = p.2 ∧ w.2.2.2.2 = 0 := by
  intro i hi p hp; dsimp only; obtain ⟨hEq, hlt, hd, hu, hrem⟩ := C.hWave.2 i hi p hp
  have ht : (p.1 * p.2) / anchor = (elemWitness p).1 := by
    rw [← hEq, Nat.mul_comm anchor, Nat.add_comm, Nat.add_mul_div_right _ _ C.hWave.1, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hr : (p.1 * p.2) % anchor = (elemWitness p).2.1 := by rw [← hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨ofGridCoord_toGridCoord C.hWave.1 _, ht, hr, hd, hu, hrem⟩
/-- Evaluator-output union identity and strict sub-naive work budget. -/
theorem MacroStripCertificateV2.eval_live_and_budget {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps) :
    I.biUnion (fun i => evalTrace (nativeInput i) (blockTrace i)) = I.biUnion B ∧ (∑ i ∈ I, traceOps (blockTrace i)) < naiveOps := by
  refine ⟨?_, lt_of_le_of_lt C.hEvalBudget.2.1 C.hEvalBudget.2.2⟩; ext x; simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, by rw [← C.hEvalBudget.1 i hi]; exact hx⟩, fun ⟨i, hi, hx⟩ => ⟨i, hi, by rw [C.hEvalBudget.1 i hi]; exact hx⟩⟩

/-! ## Section 2: Hardened Tail 1 — Reflected Pronic Shell Partition & Phase vs. Collision (`PF-02`) -/

def pronicShellOpen (N : ℕ) : Finset ℕ := Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N)
def pronicReflLower (N : ℕ) : Finset ℕ := (Finset.Ico 1 N).image (fun r => N * (N + 1) - r)
def pronicReflUpper (N : ℕ) : Finset ℕ := (Finset.Ico 1 N).image (fun r => N * (N + 1) + r)
theorem nat_reflected_product_eq_sq_sub {T r : ℕ} (hr : r ≤ T) : (T - r) * (T + r) = T ^ 2 - r ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; rw [Nat.add_sub_cancel_left]
  exact (Nat.sub_eq_of_eq_add (by ring : (r + d) ^ 2 = d * (r + d + r) + r ^ 2)).symm
/-- Exact 4-way disjoint reflected pronic shell partition with composite top `U = N * (N + 2)` (`N ≥ 2`). -/
theorem pronic_reflected_shell_partition {N : ℕ} (hN : 1 ≤ N) :
    let T := N * (N + 1); let U := N * (N + 2)
    pronicShellOpen N = pronicReflLower N ∪ ({T} : Finset ℕ) ∪ pronicReflUpper N ∪ ({U} : Finset ℕ) ∧
    Disjoint (pronicReflLower N) ({T} : Finset ℕ) ∧ Disjoint (pronicReflLower N) (pronicReflUpper N) ∧
    Disjoint (pronicReflLower N) ({U} : Finset ℕ) ∧ Disjoint ({T} : Finset ℕ) (pronicReflUpper N) ∧
    Disjoint ({T} : Finset ℕ) ({U} : Finset ℕ) ∧ Disjoint (pronicReflUpper N) ({U} : Finset ℕ) ∧
    (2 ≤ N → ¬ U.Prime) ∧ (∀ r : ℕ, r ≤ T → (T - r) * (T + r) = T ^ 2 - r ^ 2) := by
  dsimp only; have hT_eq : N * (N + 1) = N ^ 2 + N := (by ring); have hU_eq : N * (N + 2) = N ^ 2 + 2 * N := (by ring)
  have hL_bnd : ∀ x ∈ pronicReflLower N, N ^ 2 < x ∧ x < N * (N + 1) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr
    have hsub := Nat.sub_add_cancel (by nlinarith : r ≤ N * (N + 1)); exact ⟨by linarith, by linarith⟩
  have hU_bnd : ∀ x ∈ pronicReflUpper N, N * (N + 1) < x ∧ x < N * (N + 2) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr; exact ⟨by linarith, by linarith⟩
  have hTU : N * (N + 1) < N * (N + 2) := by linarith
  refine ⟨?_, Finset.disjoint_left.mpr fun _ hx h2 => by rw [Finset.mem_singleton.mp h2] at hx; linarith [(hL_bnd _ hx).2],
    Finset.disjoint_left.mpr fun x h1 h2 => by linarith [(hL_bnd x h1).2, (hU_bnd x h2).1],
    Finset.disjoint_left.mpr fun _ hx h2 => by rw [Finset.mem_singleton.mp h2] at hx; linarith [(hL_bnd _ hx).2],
    Finset.disjoint_left.mpr fun _ h1 h2 => by rw [Finset.mem_singleton.mp h1] at h2; linarith [(hU_bnd _ h2).1],
    Finset.disjoint_left.mpr fun _ h1 h2 => by linarith [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2],
    Finset.disjoint_left.mpr fun _ hx h2 => by rw [Finset.mem_singleton.mp h2] at hx; linarith [(hU_bnd _ hx).2],
    fun hN2 => Nat.not_prime_mul (by linarith) (by linarith), fun _ hr => nat_reflected_product_eq_sq_sub hr⟩
  ext x; simp only [pronicShellOpen, Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; constructor
  · rintro ⟨hxlo, hxhi⟩; rcases lt_trichotomy x (N * (N + 1)) with hlt | rfl | hgt
    · have hsub := Nat.sub_add_cancel (le_of_lt hlt)
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨N * (N + 1) - x, Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩, Nat.sub_sub_self (le_of_lt hlt)⟩)))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · rcases lt_or_eq_of_le (by linarith : x ≤ N * (N + 2)) with hltU | rfl
      · have hsub := Nat.sub_add_cancel (le_of_lt hgt)
        exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x - N * (N + 1), Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩, Nat.add_sub_of_le (le_of_lt hgt)⟩))
      · exact Or.inr rfl
  · rintro (((hxL | rfl) | hxU) | rfl)
    · obtain ⟨h1, h2⟩ := hL_bnd x hxL; exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := hU_bnd x hxU; exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
theorem pronic_reflection_collision_iff_int (T r p : ℤ) (e : ℕ) :
    p ^ e ∣ (T - r) ∧ p ^ e ∣ (T + r) ↔ p ^ e ∣ 2 * T ∧ p ^ e ∣ (T - r) :=
  ⟨fun ⟨h1, h2⟩ => ⟨by rw [show 2 * T = (T - r) + (T + r) by ring]; exact dvd_add h1 h2, h1⟩,
   fun ⟨h2T, h1⟩ => ⟨h1, by rw [show T + r = 2 * T - (T - r) by ring]; exact dvd_sub h2T h1⟩⟩
theorem pronic_reflection_collision_iff_nat {T r p e : ℕ} (hr : r ≤ T) :
    p ^ e ∣ (T - r) ∧ p ^ e ∣ (T + r) ↔ p ^ e ∣ 2 * T ∧ p ^ e ∣ (T - r) := by
  have h2T : ((2 * T : ℕ) : ℤ) = 2 * (T : ℤ) := by push_cast; ring
  rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast, Nat.cast_sub hr, Nat.cast_add, h2T, Nat.cast_pow]
  exact pronic_reflection_collision_iff_int (T : ℤ) (r : ℤ) (p : ℤ) e
private theorem dvd_of_dvd_two_mul_of_coprime {p e : ℕ} (hcop : Nat.Coprime p 2) {X : ℤ} (h : (p : ℤ) ^ e ∣ 2 * X) : (p : ℤ) ^ e ∣ X := by
  have hbez : (1 : ℤ) = (p : ℤ) ^ e * Nat.gcdA (p ^ e) 2 + 2 * Nat.gcdB (p ^ e) 2 := by
    have hb := Nat.gcd_eq_gcd_ab (p ^ e) 2; rw [(hcop.pow_left e).gcd_eq_one, Nat.cast_one, Nat.cast_pow, show ((2 : ℕ) : ℤ) = 2 by norm_num] at hb; exact hb
  obtain ⟨k, hk⟩ := h; refine ⟨Nat.gcdA (p ^ e) 2 * X + k * Nat.gcdB (p ^ e) 2, ?_⟩
  calc X = 1 * X := (one_mul X).symm
    _ = ((p : ℤ) ^ e * Nat.gcdA (p ^ e) 2 + 2 * Nat.gcdB (p ^ e) 2) * X := by rw [← hbez]
    _ = (p : ℤ) ^ e * (Nat.gcdA (p ^ e) 2 * X) + (2 * X) * Nat.gcdB (p ^ e) 2 := by ring
    _ = (p : ℤ) ^ e * (Nat.gcdA (p ^ e) 2 * X + k * Nat.gcdB (p ^ e) 2) := by rw [hk]; ring
theorem pronic_reflection_collision_odd_iff_int (T r : ℤ) {p : ℕ} (e : ℕ) (hcop : Nat.Coprime p 2) :
    ((p : ℤ) ^ e ∣ (T - r) ∧ (p : ℤ) ^ e ∣ (T + r)) ↔ ((p : ℤ) ^ e ∣ T ∧ (p : ℤ) ^ e ∣ r) :=
  ⟨fun ⟨h1, h2⟩ => ⟨dvd_of_dvd_two_mul_of_coprime hcop (by rw [show 2 * T = (T - r) + (T + r) by ring]; exact dvd_add h1 h2),
     dvd_of_dvd_two_mul_of_coprime hcop (by rw [show 2 * r = (T + r) - (T - r) by ring]; exact dvd_sub h2 h1)⟩,
   fun ⟨hT, hr⟩ => ⟨dvd_sub hT hr, dvd_add hT hr⟩⟩
theorem pronic_phase_vs_collision_control_30 : (3 : ℤ) ∣ 2 * 30 ∧ ¬ ((3 : ℤ) ∣ 30 - 1) ∧ ¬ ((3 : ℤ) ∣ 30 + 1) :=
  ⟨⟨20, by norm_num⟩, fun h => by have hz := Int.emod_eq_zero_of_dvd h; norm_num at hz,
   fun h => by have hz := Int.emod_eq_zero_of_dvd h; norm_num at hz⟩
end
public section
def KuramaTail1PronicReflected : Prop :=
  (∀ {N : ℕ}, 1 ≤ N → let T := N * (N + 1); let U := N * (N + 2)
    pronicShellOpen N = pronicReflLower N ∪ ({T} : Finset ℕ) ∪ pronicReflUpper N ∪ ({U} : Finset ℕ) ∧
    Disjoint (pronicReflLower N) ({T} : Finset ℕ) ∧ Disjoint (pronicReflLower N) (pronicReflUpper N) ∧ Disjoint (pronicReflLower N) ({U} : Finset ℕ) ∧
    Disjoint ({T} : Finset ℕ) (pronicReflUpper N) ∧ Disjoint ({T} : Finset ℕ) ({U} : Finset ℕ) ∧ Disjoint (pronicReflUpper N) ({U} : Finset ℕ) ∧
    (2 ≤ N → ¬ U.Prime) ∧ (∀ r : ℕ, r ≤ T → (T - r) * (T + r) = T ^ 2 - r ^ 2)) ∧
  (∀ (T r p : ℤ) (e : ℕ), p ^ e ∣ (T - r) ∧ p ^ e ∣ (T + r) ↔ p ^ e ∣ 2 * T ∧ p ^ e ∣ (T - r)) ∧
  (∀ {T r p e : ℕ}, r ≤ T → (p ^ e ∣ (T - r) ∧ p ^ e ∣ (T + r) ↔ p ^ e ∣ 2 * T ∧ p ^ e ∣ (T - r))) ∧
  (∀ (T r : ℤ) {p : ℕ} (e : ℕ), Nat.Coprime p 2 → (((p : ℤ) ^ e ∣ (T - r) ∧ (p : ℤ) ^ e ∣ (T + r)) ↔ ((p : ℤ) ^ e ∣ T ∧ (p : ℤ) ^ e ∣ r))) ∧
  ((3 : ℤ) ∣ 2 * 30 ∧ ¬ ((3 : ℤ) ∣ 30 - 1) ∧ ¬ ((3 : ℤ) ∣ 30 + 1))
end
@[expose] public section
theorem kurama_tail1_pronic_reflected : KuramaTail1PronicReflected :=
  ⟨pronic_reflected_shell_partition, pronic_reflection_collision_iff_int,
    pronic_reflection_collision_iff_nat, pronic_reflection_collision_odd_iff_int, pronic_phase_vs_collision_control_30⟩

/-! ## Section 3: Hardened Tail 2 — Adaptive Geode Factor-Pair vs. Square-Active Rank & Bonferroni (`PF-05`) -/

def F_pairs (n : ℕ) : ℕ := (lemniscateFactorPairs n).card
def H_sqRank (n : ℕ) : ℕ := ((Finset.Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n ∧ p * p ≤ n)).card
theorem h_sqRank_le_f_pairs (n : ℕ) : H_sqRank n ≤ F_pairs n := by
  set S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n ∧ p * p ≤ n)
  have hsub : S.image (fun p => (p, n / p)) ⊆ lemniscateFactorPairs n := fun _ hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, hp_pr, hdvd, hsq⟩ := Finset.mem_filter.mp hp
    have hmul := Nat.mul_div_cancel' hdvd; exact mem_lemniscateFactorPairs_iff.mpr ⟨hp_pr.two_le, le_of_mul_le_mul_left (by rw [hmul]; exact hsq) hp_pr.pos, hmul⟩
  unfold H_sqRank F_pairs; rw [← Finset.card_image_of_injective S (f := fun p => (p, n / p)) (fun _ _ h => congrArg Prod.fst h)]; exact Finset.card_le_card hsub
private theorem card_eq_two_of_mem_iff {α : Type} [DecidableEq α] {S : Finset α} {a b : α}
    (hab : a ≠ b) (h : ∀ x, x ∈ S ↔ x = a ∨ x = b) : S.card = 2 := by
  rw [show S = {a, b} by ext x; rw [h, Finset.mem_insert, Finset.mem_singleton], Finset.card_pair hab]
private theorem card_eq_three_of_mem_iff {α : Type} [DecidableEq α] {S : Finset α} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c) : S.card = 3 := by
  rw [show S = {a, b, c} by ext x; rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton],
      Finset.card_insert_of_notMem (fun hm => (Finset.mem_insert.mp hm).elim hab fun h2 => hac (Finset.mem_singleton.mp h2)), Finset.card_pair hbc]
private theorem dvd_prime_sq_of_two_le {p d : ℕ} (hp : p.Prime) (hd2 : 2 ≤ d) (hd : d ∣ p ^ 2) : d = p ∨ d = p ^ 2 := by
  have hmf_pr := Nat.minFac_prime (by linarith : d ≠ 1)
  have hmf_eq : d.minFac = p := (Nat.prime_dvd_prime_iff_eq hmf_pr hp).mp (hmf_pr.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd d) hd))
  obtain ⟨k, hk⟩ : p ∣ d := by rw [← hmf_eq]; exact Nat.minFac_dvd d
  have hk_dvd : k ∣ p := by obtain ⟨m, hm⟩ := hd; exact ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [show p * p = p ^ 2 by ring, hm, hk]; ring)⟩
  exact (hp.eq_one_or_self_of_dvd k hk_dvd).elim (fun h1 => Or.inl (by rw [hk, h1, mul_one])) (fun h2 => Or.inr (by rw [hk, h2]; ring))
private theorem dvd_mul_prime_cases {a b x : ℕ} (hb : b.Prime) (hd : x ∣ a * b) : x ∣ a ∨ ∃ y : ℕ, x = y * b ∧ y ∣ a := by
  match (inferInstance : Decidable (b ∣ x)) with
  | Decidable.isTrue hbx =>
      obtain ⟨y, rfl⟩ := hbx; obtain ⟨m, hm⟩ := hd
      exact Or.inr ⟨y, mul_comm b y, ⟨m, Nat.eq_of_mul_eq_mul_left hb.pos (by rw [mul_comm b a, hm]; ring)⟩⟩
  | Decidable.isFalse hnbx =>
      obtain ⟨m, hm⟩ := hd; obtain ⟨k, rfl⟩ : b ∣ m := (hb.dvd_mul.mp (by rw [← hm]; exact dvd_mul_left b a)).resolve_left hnbx
      exact Or.inl ⟨k, Nat.eq_of_mul_eq_mul_left hb.pos (by rw [mul_comm b a, hm]; ring)⟩
private theorem dvd_three_primes {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hd : d ∣ p * q * r) :
    d = 1 ∨ d = p ∨ d = q ∨ d = r ∨ d = p * q ∨ d = p * r ∨ d = q * r ∨ d = p * q * r := by
  have hd2 : ∀ y : ℕ, y ∣ p * q → y = 1 ∨ y = p ∨ y = q ∨ y = p * q := fun y hy =>
    (dvd_mul_prime_cases hq hy).elim (fun hyp => (hp.eq_one_or_self_of_dvd y hyp).elim Or.inl (fun h => Or.inr (Or.inl h)))
      (fun ⟨z, hz, hzp⟩ => (hp.eq_one_or_self_of_dvd z hzp).elim (fun h1 => Or.inr (Or.inr (Or.inl (by rw [hz, h1, one_mul])))) (fun h2 => Or.inr (Or.inr (Or.inr (by rw [hz, h2])))))
  exact (dvd_mul_prime_cases hr hd).elim
    (fun hdpq => (hd2 d hdpq).elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inl e)) fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e))) (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
    (fun ⟨y, hy, hypq⟩ => (hd2 y hypq).elim (fun e => Or.inr (Or.inr (Or.inr (Or.inl (by rw [hy, e, one_mul]))))) fun h =>
      h.elim (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hy, e]))))))) fun h =>
        h.elim (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hy, e])))))))) (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hy, e])))))))))
/-- Parametric `p^2 * q` separation between `H_sqRank` (`2` vs `1`) and `F_pairs` (`2`). -/
theorem sq_mul_prime_rank_and_pairs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (q ≤ p ^ 2 → H_sqRank (p ^ 2 * q) = 2) ∧ (p ^ 2 < q → H_sqRank (p ^ 2 * q) = 1) ∧ F_pairs (p ^ 2 * q) = 2 := by
  set S := (Finset.Icc 2 (p ^ 2 * q)).filter (fun r => r.Prime ∧ r ∣ p ^ 2 * q ∧ r * r ≤ p ^ 2 * q)
  have hp_mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left p hp.pos) (Nat.le_mul_of_pos_right _ hq.pos)⟩,
    hp, ⟨p * q, by ring⟩, by rw [← pow_two]; exact Nat.le_mul_of_pos_right _ hq.pos⟩
  have hq_iff : q ∈ S ↔ q ≤ p ^ 2 := ⟨fun h => le_of_mul_le_mul_right (Finset.mem_filter.mp h).2.2.2 hq.pos,
    fun hle => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_mul_of_pos_left q (pow_pos hp.pos 2)⟩, hq, dvd_mul_left q (p ^ 2), Nat.mul_le_mul_right q hle⟩⟩
  have hmem_or : ∀ r ∈ S, r = p ∨ r = q := fun r hr => let ⟨_, hr_pr, hdvd, _⟩ := Finset.mem_filter.mp hr
    (hr_pr.dvd_mul.mp hdvd).elim (fun h1 => Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr hp).mp (hr_pr.dvd_of_dvd_pow h1))) (fun h2 => Or.inr ((Nat.prime_dvd_prime_iff_eq hr_pr hq).mp h2))
  have hdu_cases : ∀ du ∈ lemniscateFactorPairs (p ^ 2 * q), du = (p, p * q) ∨ (q ≤ p ^ 2 ∧ du = (q, p ^ 2)) ∨ (p ^ 2 < q ∧ du = (p ^ 2, q)) := by
    rintro ⟨d, u⟩ hmem; obtain ⟨hd2, hdu, hmul⟩ := mem_lemniscateFactorPairs_iff.mp hmem
    match (inferInstance : Decidable (q ∣ d)) with
    | Decidable.isTrue hqd =>
        obtain ⟨k, rfl⟩ := hqd
        have hku : k * u = p ^ 2 := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [show q * (k * u) = q * k * u by ring, hmul]; ring)
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero] at hd2; linarith
        rcases eq_or_lt_of_le hk1 with hk_eq | hk2
        · subst hk_eq; rw [mul_one] at hdu; rw [one_mul] at hku; exact Or.inr (Or.inl ⟨by rw [← hku]; exact hdu, Prod.ext (mul_one q) hku⟩)
        · rcases dvd_prime_sq_of_two_le hp (Nat.succ_le_of_lt hk2) ⟨u, hku.symm⟩ with hk_p | hk_p2
          · subst hk_p; have hu : u = k := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hku]; ring); rw [hu] at hdu; nlinarith [hp.pos, hq.two_le]
          · subst hk_p2; have hu : u = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hku, mul_one]); linarith
    | Decidable.isFalse hnqd =>
        obtain ⟨m, rfl⟩ : q ∣ u := (hq.dvd_mul.mp (by rw [hmul]; exact dvd_mul_left q (p ^ 2))).resolve_left hnqd
        have hdm : d * m = p ^ 2 := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [show q * (d * m) = d * (q * m) by ring, hmul]; ring)
        rcases dvd_prime_sq_of_two_le hp hd2 ⟨m, hdm.symm⟩ with hd_p | hd_p2
        · subst hd_p; have hm : m = d := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hdm]; ring); subst hm; exact Or.inl (Prod.ext rfl (mul_comm q m))
        · subst hd_p2; have hm : m = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hdm, mul_one]); subst hm; rw [mul_one] at hdu
          exact Or.inr (Or.inr ⟨lt_of_le_of_ne hdu (fun heq => Nat.not_prime_mul hp.ne_one hp.ne_one (by rw [← pow_two, heq]; exact hq)), Prod.ext rfl (mul_one q)⟩)
  have hp_pair : (p, p * q) ∈ lemniscateFactorPairs (p ^ 2 * q) := mem_lemniscateFactorPairs_iff.mpr ⟨hp.two_le, Nat.le_mul_of_pos_right p hq.pos, by ring⟩
  refine ⟨fun hle => by change S.card = 2; exact card_eq_two_of_mem_iff hne fun r => ⟨hmem_or r, fun h => h.elim (fun e => by rw [e]; exact hp_mem) (fun e => by rw [e]; exact hq_iff.mpr hle)⟩,
    fun hlt => by change S.card = 1; rw [(show S = {p} by ext r; rw [Finset.mem_singleton]; exact ⟨fun hr => (hmem_or r hr).elim id fun e => False.elim (Nat.not_le_of_gt hlt (hq_iff.mp (by rw [← e]; exact hr))), fun e => by rw [e]; exact hp_mem⟩), Finset.card_singleton], ?_⟩
  unfold F_pairs; rcases le_or_gt q (p ^ 2) with hle | hlt
  · exact card_eq_two_of_mem_iff (fun h => hne (congrArg Prod.fst h)) fun du =>
      ⟨fun h => (hdu_cases du h).elim Or.inl fun h2 => h2.elim (fun ⟨_, e⟩ => Or.inr e) (fun ⟨hgt, _⟩ => False.elim (Nat.not_le_of_gt hgt hle)),
       fun h => h.elim (fun e => by rw [e]; exact hp_pair) (fun e => by rw [e]; exact mem_lemniscateFactorPairs_iff.mpr ⟨hq.two_le, hle, by ring⟩)⟩
  · exact card_eq_two_of_mem_iff (fun h => Nat.ne_of_lt (by rw [pow_two]; nlinarith [hp.two_le] : p < p ^ 2) (congrArg Prod.fst h)) fun du =>
      ⟨fun h => (hdu_cases du h).elim Or.inl fun h2 => h2.elim (fun ⟨hle', _⟩ => False.elim (Nat.not_le_of_gt hlt hle')) (fun ⟨_, e⟩ => Or.inr e),
       fun h => h.elim (fun e => by rw [e]; exact hp_pair) (fun e => by rw [e]; exact mem_lemniscateFactorPairs_iff.mpr ⟨by rw [pow_two]; nlinarith [hp.two_le], le_of_lt hlt, rfl⟩)⟩
/-- Parametric `p * q * r` (`p < q < r` primes) separation between `H_sqRank` (`3` vs `2`) and `F_pairs` (`3`). -/
theorem three_primes_rank_and_pairs {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    (r ≤ p * q → H_sqRank (p * q * r) = 3) ∧ (p * q < r → H_sqRank (p * q * r) = 2) ∧ F_pairs (p * q * r) = 3 := by
  set S := (Finset.Icc 2 (p * q * r)).filter (fun x => x.Prime ∧ x ∣ p * q * r ∧ x * x ≤ p * q * r)
  have hp_mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, le_trans (Nat.le_mul_of_pos_right p hq.pos) (Nat.le_mul_of_pos_right _ hr.pos)⟩,
    hp, ⟨q * r, by ring⟩, le_trans (Nat.mul_le_mul_left p (le_of_lt hpq)) (Nat.le_mul_of_pos_right _ hr.pos)⟩
  have hq_mem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, le_trans (Nat.le_mul_of_pos_left q hp.pos) (Nat.le_mul_of_pos_right _ hr.pos)⟩,
    hq, ⟨p * r, by ring⟩, by rw [show p * q * r = p * (q * r) by ring]; exact le_trans (Nat.mul_le_mul_left q (le_of_lt hqr)) (Nat.le_mul_of_pos_left _ hp.pos)⟩
  have hr_iff : r ∈ S ↔ r ≤ p * q := ⟨fun h => le_of_mul_le_mul_right (Finset.mem_filter.mp h).2.2.2 hr.pos,
    fun hle => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.two_le, Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos)⟩, hr, dvd_mul_left r (p * q), Nat.mul_le_mul_right r hle⟩⟩
  have hmem_or : ∀ x ∈ S, x = p ∨ x = q ∨ x = r := fun x hx => let ⟨_, hx_pr, hdvd, _⟩ := Finset.mem_filter.mp hx
    (hx_pr.dvd_mul.mp hdvd).elim (fun h1 => (hx_pr.dvd_mul.mp h1).elim (fun h11 => Or.inl ((Nat.prime_dvd_prime_iff_eq hx_pr hp).mp h11)) (fun h12 => Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx_pr hq).mp h12)))) (fun h2 => Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hx_pr hr).mp h2)))
  have hdu_cases : ∀ du ∈ lemniscateFactorPairs (p * q * r), du = (p, q * r) ∨ du = (q, p * r) ∨ (r ≤ p * q ∧ du = (r, p * q)) ∨ (p * q < r ∧ du = (p * q, r)) := by
    rintro ⟨d, u⟩ hmem; obtain ⟨hd2, hdu, hmul⟩ := mem_lemniscateFactorPairs_iff.mp hmem
    have hpos_pq := Nat.mul_pos hp.pos hq.pos; have hpos_pr := Nat.mul_pos hp.pos hr.pos; have hpos_qr := Nat.mul_pos hq.pos hr.pos; have hpos_pqr := Nat.mul_pos hpos_pq hr.pos
    rcases dvd_three_primes hp hq hr ⟨u, hmul.symm⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hmul]; ring)))
    · exact Or.inr (Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hmul]; ring))))
    · have hu : u = p * q := Nat.eq_of_mul_eq_mul_left hr.pos (by rw [hmul]; ring); exact Or.inr (Or.inr (Or.inl ⟨by rw [← hu]; exact hdu, Prod.ext rfl hu⟩))
    · have hu : u = r := Nat.eq_of_mul_eq_mul_left hpos_pq hmul
      exact Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne (by rw [← hu]; exact hdu) (fun heq => Nat.not_prime_mul hp.ne_one hq.ne_one (by rw [heq]; exact hr)), Prod.ext rfl hu⟩))
    · have hu : u = q := Nat.eq_of_mul_eq_mul_left hpos_pr (by rw [hmul]; ring); rw [hu] at hdu; have : r < p * r := (by nlinarith [hp.two_le, hr.pos]); linarith
    · have hu : u = p := Nat.eq_of_mul_eq_mul_left hpos_qr (by rw [hmul]; ring); rw [hu] at hdu; have : r < q * r := (by nlinarith [hq.two_le, hr.pos]); linarith
    · have hu : u = 1 := Nat.eq_of_mul_eq_mul_left hpos_pqr (by rw [hmul, mul_one]); linarith
  have hp_pair : (p, q * r) ∈ lemniscateFactorPairs (p * q * r) := mem_lemniscateFactorPairs_iff.mpr ⟨hp.two_le, le_trans (le_of_lt hpq) (Nat.le_mul_of_pos_right q hr.pos), by ring⟩
  have hq_pair : (q, p * r) ∈ lemniscateFactorPairs (p * q * r) := mem_lemniscateFactorPairs_iff.mpr ⟨hq.two_le, le_trans (le_of_lt hqr) (Nat.le_mul_of_pos_left r hp.pos), by ring⟩
  have hpr : p < r := lt_trans hpq hqr
  refine ⟨fun hle => by change S.card = 3; exact card_eq_three_of_mem_iff (Nat.ne_of_lt hpq) (Nat.ne_of_lt hpr) (Nat.ne_of_lt hqr) fun x =>
      ⟨hmem_or x, fun h => h.elim (fun e => by rw [e]; exact hp_mem) (fun h2 => h2.elim (fun e => by rw [e]; exact hq_mem) (fun e => by rw [e]; exact hr_iff.mpr hle))⟩,
    fun hlt => by change S.card = 2; exact card_eq_two_of_mem_iff (Nat.ne_of_lt hpq) fun x =>
      ⟨fun hx => (hmem_or x hx).elim Or.inl fun h => h.elim Or.inr fun e => False.elim (Nat.not_le_of_gt hlt (hr_iff.mp (by rw [← e]; exact hx))),
       fun h => h.elim (fun e => by rw [e]; exact hp_mem) (fun e => by rw [e]; exact hq_mem)⟩, ?_⟩
  unfold F_pairs; rcases le_or_gt r (p * q) with hle | hlt
  · exact card_eq_three_of_mem_iff (fun h => Nat.ne_of_lt hpq (congrArg Prod.fst h)) (fun h => Nat.ne_of_lt hpr (congrArg Prod.fst h)) (fun h => Nat.ne_of_lt hqr (congrArg Prod.fst h)) fun du =>
      ⟨fun h => (hdu_cases du h).elim Or.inl fun h2 => h2.elim (fun e => Or.inr (Or.inl e)) fun h3 => h3.elim (fun ⟨_, e⟩ => Or.inr (Or.inr e)) (fun ⟨hgt, _⟩ => False.elim (Nat.not_le_of_gt hgt hle)),
       fun h => h.elim (fun e => by rw [e]; exact hp_pair) fun h2 => h2.elim (fun e => by rw [e]; exact hq_pair) (fun e => by rw [e]; exact mem_lemniscateFactorPairs_iff.mpr ⟨hr.two_le, hle, by ring⟩)⟩
  · exact card_eq_three_of_mem_iff (fun h => Nat.ne_of_lt hpq (congrArg Prod.fst h)) (fun h => Nat.ne_of_lt (by nlinarith [hp.pos, hq.two_le] : p < p * q) (congrArg Prod.fst h))
      (fun h => Nat.ne_of_lt (by nlinarith [hp.two_le, hq.pos] : q < p * q) (congrArg Prod.fst h)) fun du =>
      ⟨fun h => (hdu_cases du h).elim Or.inl fun h2 => h2.elim (fun e => Or.inr (Or.inl e)) fun h3 => h3.elim (fun ⟨hle', _⟩ => False.elim (Nat.not_le_of_gt hlt hle')) (fun ⟨_, e⟩ => Or.inr (Or.inr e)),
       fun h => h.elim (fun e => by rw [e]; exact hp_pair) fun h2 => h2.elim (fun e => by rw [e]; exact hq_pair) (fun e => by rw [e]; exact mem_lemniscateFactorPairs_iff.mpr ⟨by nlinarith [hp.two_le, hq.two_le], le_of_lt hlt, rfl⟩)⟩
theorem adaptive_geode_separation_and_minorant_controls :
    (H_sqRank 12 = 2 ∧ F_pairs 12 = 2) ∧ (H_sqRank 20 = 1 ∧ F_pairs 20 = 2) ∧
    (H_sqRank 105 = 3 ∧ F_pairs 105 = 3) ∧ (H_sqRank 255 = 2 ∧ F_pairs 255 = 3) ∧
    (bonfPoly 1 2 = -1 ∧ bonfPoly 1 2 * bonfPoly 1 2 = 1 ∧ (0 : ℤ) < bonfPoly 1 2 * bonfPoly 1 2) := by
  have h12 := sq_mul_prime_rank_and_pairs (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by norm_num)
  have h20 := sq_mul_prime_rank_and_pairs (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 5) (by norm_num)
  have h105 := three_primes_rank_and_pairs (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num)
  have h255 := three_primes_rank_and_pairs (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num)
  have hb : bonfPoly 1 2 = -1 := by rw [bonfPoly_eq_signed_choose_pred 1 2 (by norm_num)]; simp only [show 2 - 1 = 1 by norm_num, Nat.choose_self]; norm_num
  exact ⟨⟨by simpa only [show 2 ^ 2 * 3 = 12 by norm_num] using h12.1 (by norm_num), by simpa only [show 2 ^ 2 * 3 = 12 by norm_num] using h12.2.2⟩,
    ⟨by simpa only [show 2 ^ 2 * 5 = 20 by norm_num] using h20.2.1 (by norm_num), by simpa only [show 2 ^ 2 * 5 = 20 by norm_num] using h20.2.2⟩,
    ⟨by simpa only [show 3 * 5 * 7 = 105 by norm_num] using h105.1 (by norm_num), by simpa only [show 3 * 5 * 7 = 105 by norm_num] using h105.2.2⟩,
    ⟨by simpa only [show 3 * 5 * 17 = 255 by norm_num] using h255.2.1 (by norm_num), by simpa only [show 3 * 5 * 17 = 255 by norm_num] using h255.2.2⟩,
    ⟨hb, by rw [hb]; norm_num, by rw [hb]; norm_num⟩⟩
end
public section
def KuramaTail2AdaptiveGeode : Prop :=
  (∀ n : ℕ, H_sqRank n ≤ F_pairs n) ∧
  (∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → (q ≤ p ^ 2 → H_sqRank (p ^ 2 * q) = 2) ∧ (p ^ 2 < q → H_sqRank (p ^ 2 * q) = 1) ∧ F_pairs (p ^ 2 * q) = 2) ∧
  (∀ {p q r : ℕ}, p.Prime → q.Prime → r.Prime → p < q → q < r → (r ≤ p * q → H_sqRank (p * q * r) = 3) ∧ (p * q < r → H_sqRank (p * q * r) = 2) ∧ F_pairs (p * q * r) = 3) ∧
  ((H_sqRank 12 = 2 ∧ F_pairs 12 = 2) ∧ (H_sqRank 20 = 1 ∧ F_pairs 20 = 2) ∧ (H_sqRank 105 = 3 ∧ F_pairs 105 = 3) ∧ (H_sqRank 255 = 2 ∧ F_pairs 255 = 3) ∧ (bonfPoly 1 2 = -1 ∧ bonfPoly 1 2 * bonfPoly 1 2 = 1 ∧ (0 : ℤ) < bonfPoly 1 2 * bonfPoly 1 2)) ∧
  (∀ d r : ℕ, ((d + 1 : ℕ) : ℤ) * bonfPoly (d + 1) r = ((d + 1 : ℤ) - (r : ℤ)) * bonfPoly d r) ∧
  (∀ d r : ℕ, (Nat.factorial d : ℤ) * bonfPoly d r = ∏ j ∈ Finset.Icc 1 d, ((j : ℤ) - (r : ℤ))) ∧
  (∀ {d r : ℕ}, r ≤ d → bonfPoly d r = if r = 0 then 1 else 0) ∧
  (∀ m r : ℕ, 0 ≤ bonfPoly (2 * m) r ∧ (if r = 0 then (1 : ℤ) else 0) ≤ bonfPoly (2 * m) r) ∧
  (∀ m r : ℕ, bonfPoly (2 * m + 1) r ≤ if r = 0 then (1 : ℤ) else 0)
end
@[expose] public section
theorem kurama_tail2_adaptive_geode : KuramaTail2AdaptiveGeode :=
  ⟨h_sqRank_le_f_pairs, sq_mul_prime_rank_and_pairs, three_primes_rank_and_pairs,
    adaptive_geode_separation_and_minorant_controls, bonfPoly_succ_mul, factorial_mul_bonfPoly_eq_prod,
    bonfPoly_eq_zero_ind_of_le, bonfPoly_even_nonneg_and_ge_ind, bonfPoly_odd_le_ind⟩

/-! ## Section 4: Hardened Tail 3 — Species-Birth Boundary & `√`-Free Integer Shell-Skip -/

theorem rough_species_birth_boundary_guard {p q N x : ℕ} (hc : ConsecutivePrimes p q) (hr : roughFrom p x) (hx : x ≤ N ^ 2 + 2 * N) (hne : x ≠ p ^ 2) :
    (N ^ 2 + 2 * N < p * q → x.Prime) ∧ (¬ x.Prime → p * q ≤ N ^ 2 + 2 * N) :=
  ⟨fun hlt => prime_pronic_exact_cutoff hc hr (lt_of_le_of_lt hx hlt) hne,
   fun hcomp => (le_or_gt (p * q) (N ^ 2 + 2 * N)).elim id fun hlt => False.elim (hcomp (prime_pronic_exact_cutoff hc hr (lt_of_le_of_lt hx hlt) hne))⟩
theorem sqrt_free_shell_skip_iff {p q k : ℕ} (hpq : p ≤ q) :
    (2 * p * k + k ^ 2 ≤ p * (q - p) ∧ p * (q - p) < 2 * p * (k + 1) + (k + 1) ^ 2) ↔ ((p + k) ^ 2 ≤ p * q ∧ p * q < (p + k + 1) ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq; rw [Nat.add_sub_cancel_left]
  rw [show (p + k) ^ 2 = p ^ 2 + (2 * p * k + k ^ 2) by ring, show (p + k + 1) ^ 2 = p ^ 2 + (2 * p * (k + 1) + (k + 1) ^ 2) by ring, show p * (p + d) = p ^ 2 + p * d by ring]
  exact ⟨fun ⟨ha, hb⟩ => ⟨Nat.add_le_add_left ha _, Nat.add_lt_add_left hb _⟩, fun ⟨ha, hb⟩ => ⟨Nat.le_of_add_le_add_left ha, Nat.lt_of_add_lt_add_left hb⟩⟩
theorem sqrt_free_shell_skip_eq_sub {p q k : ℕ} (hpq : p ≤ q) (h : 2 * p * k + k ^ 2 ≤ p * (q - p) ∧ p * (q - p) < 2 * p * (k + 1) + (k + 1) ^ 2) :
    Nat.sqrt (p * q) = p + k ∧ Nat.sqrt (p * q) - p = k := by
  obtain ⟨hlo, hhi⟩ := (sqrt_free_shell_skip_iff hpq).mp h
  have heq : Nat.sqrt (p * q) = p + k := le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by simpa only [pow_two] using hhi))) (Nat.le_sqrt.mpr (by simpa only [pow_two] using hlo))
  exact ⟨heq, by rw [heq, Nat.add_sub_cancel_left]⟩
end
public section
def KuramaTail3SpeciesBirthAndShellSkip : Prop :=
  (∀ {p q N x : ℕ}, ConsecutivePrimes p q → roughFrom p x → x ≤ N ^ 2 + 2 * N → x ≠ p ^ 2 → (N ^ 2 + 2 * N < p * q → x.Prime) ∧ (¬ x.Prime → p * q ≤ N ^ 2 + 2 * N)) ∧
  (∀ {p q k : ℕ}, p ≤ q → ((2 * p * k + k ^ 2 ≤ p * (q - p) ∧ p * (q - p) < 2 * p * (k + 1) + (k + 1) ^ 2) ↔ ((p + k) ^ 2 ≤ p * q ∧ p * q < (p + k + 1) ^ 2))) ∧
  (∀ {p q k : ℕ}, p ≤ q → (2 * p * k + k ^ 2 ≤ p * (q - p) ∧ p * (q - p) < 2 * p * (k + 1) + (k + 1) ^ 2) → Nat.sqrt (p * q) = p + k ∧ Nat.sqrt (p * q) - p = k) ∧
  (∀ {p q : ℕ}, ConsecutivePrimes p q →
    (Even (q - p) → p * (p + (q - p)) = (p + (q - p) / 2) ^ 2 - ((q - p) / 2) ^ 2 ∧ p * q < (p + (q - p) / 2) ^ 2) ∧
    p ≤ Nat.sqrt (p * q) ∧ (Nat.sqrt (p * q)) ^ 2 < p * q ∧ p * q < (Nat.sqrt (p * q) + 1) ^ 2 ∧
    p * q ∈ shellIoc (Nat.sqrt (p * q)) ∧ (Finset.Ico p (Nat.sqrt (p * q))).card = Nat.sqrt (p * q) - p ∧ (∀ k ∈ Finset.Ico p (Nat.sqrt (p * q)), ∀ x ∈ shellIoc k, roughFrom p x → x.Prime))
end
@[expose] public section
theorem kurama_tail3_species_birth_and_shell_skip : KuramaTail3SpeciesBirthAndShellSkip :=
  ⟨rough_species_birth_boundary_guard, sqrt_free_shell_skip_iff, sqrt_free_shell_skip_eq_sub, legendre_shell_skip_exact⟩

/-! ## Section 5: Hardened Tail 4 — All-Depth Clipped Cofactor Contraction -/

def depthClippedCofactors (p e N : ℕ) : Finset ℕ := (Finset.Icc ((N * N) / p ^ e + 1) ((N * N + 2 * N) / p ^ e)).filter (fun c => ¬ (p ∣ c))
theorem mem_depthClippedCofactors_iff {p e N c : ℕ} (hp : 1 ≤ p) :
    c ∈ depthClippedCofactors p e N ↔ N * N < p ^ e * c ∧ p ^ e * c ≤ N * N + 2 * N ∧ ¬ (p ∣ c) := by
  have hpe : 0 < p ^ e := pow_pos hp e; simp only [depthClippedCofactors, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hpe, Nat.le_div_iff_mul_le hpe, Nat.mul_comm c (p ^ e)]
theorem not_dvd_iff_not_pow_succ_dvd {p e c : ℕ} (hp : 1 ≤ p) : ¬ (p ∣ c) ↔ ¬ (p ^ (e + 1) ∣ p ^ e * c) :=
  not_congr ⟨fun h => by rw [pow_succ]; exact mul_dvd_mul_left (p ^ e) h, fun ⟨k, hk⟩ => ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos hp e) (by rw [pow_succ, mul_assoc] at hk; exact hk)⟩⟩
end
public section
def KuramaTail4AllDepthCofactorContraction : Prop :=
  (∀ {N e t p q : ℕ}, 2 ≤ e → 1 ≤ t → 1 ≤ p → 1 ≤ q → N * N < p ^ e * t → p ^ e * t ≤ N * N + 2 * N → N * N < q ^ e * t → q ^ e * t ≤ N * N + 2 * N → p = q) ∧
  (∀ {q u U : ℕ}, q.Prime → q ≤ u → q * u ≤ U → ((∃ p : ℕ, p.Prime ∧ p < q ∧ p ∣ q * u) ↔ (∃ p : ℕ, p.Prime ∧ p ≤ min (q - 1) (Nat.sqrt (U / q)) ∧ p ∣ u))) ∧
  (∀ {p e N c : ℕ}, 1 ≤ p → (c ∈ depthClippedCofactors p e N ↔ N * N < p ^ e * c ∧ p ^ e * c ≤ N * N + 2 * N ∧ ¬ (p ∣ c))) ∧
  (∀ {p e c : ℕ}, 1 ≤ p → (¬ (p ∣ c) ↔ ¬ (p ^ (e + 1) ∣ p ^ e * c)))
end
@[expose] public section
theorem kurama_tail4_all_depth_cofactor_contraction : KuramaTail4AllDepthCofactorContraction :=
  ⟨shell_fixed_cofactor_power_unique, cofactor_square_horizon_first_owner_iff,
    mem_depthClippedCofactors_iff, not_dvd_iff_not_pow_succ_dvd⟩

/-! ## Section 6: Hardened Tail 5 — All-Depth Power-QR Lift & Multi-Offset CRT -/

theorem power_qr_residue_lift {d p e : ℕ} (hd : 0 < d) (hpe : 0 < p ^ e) (n : ℕ) :
    n % (p ^ e * d) = n % d + d * ((n / d) % p ^ e) ∧ n / (p ^ e * d) = (n / d) / p ^ e := by
  have hlt : n % d + d * ((n / d) % p ^ e) < p ^ e * d := by
    calc n % d + d * ((n / d) % p ^ e) < d + d * ((n / d) % p ^ e) := Nat.add_lt_add_right (Nat.mod_lt n hd) _
      _ = d * ((n / d) % p ^ e + 1) := by ring
      _ ≤ d * p ^ e := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Nat.mod_lt (n / d) hpe))
      _ = p ^ e * d := Nat.mul_comm d (p ^ e)
  have hdecomp : n = (p ^ e * d) * ((n / d) / p ^ e) + (n % d + d * ((n / d) % p ^ e)) := by
    have h1 := Nat.div_add_mod n d; have h2 := Nat.div_add_mod (n / d) (p ^ e)
    calc n = d * (n / d) + n % d := h1.symm
      _ = d * (p ^ e * ((n / d) / p ^ e) + (n / d) % p ^ e) + n % d := congrArg (fun t => d * t + n % d) h2.symm
      _ = (p ^ e * d) * ((n / d) / p ^ e) + (n % d + d * ((n / d) % p ^ e)) := by ring
  constructor
  · conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_div (Nat.mul_pos hpe hd), Nat.div_eq_of_lt hlt, Nat.add_zero]
end
public section
def KuramaTail5PowerQRMultiOffset : Prop :=
  (∀ {d p e : ℕ}, 0 < d → 0 < p ^ e → ∀ n : ℕ, n % (p ^ e * d) = n % d + d * ((n / d) % p ^ e) ∧ n / (p ^ e * d) = (n / d) / p ^ e) ∧
  (∀ (H S : Finset ℕ), (∀ p ∈ S, p.Prime) → (multiOffsetSurvMod H (∏ p ∈ S, p)).card = ∏ p ∈ S, (p - (H.image (fun h => h % p)).card)) ∧
  (∀ (H : Finset ℕ) (Γ W : ℕ), 0 < W → ((Finset.range (Γ * W)).filter (fun x => ∀ h ∈ H, Nat.Coprime (x + h) W)).card = Γ * (multiOffsetSurvMod H W).card)
end
@[expose] public section
theorem kurama_tail5_power_qr_multi_offset : KuramaTail5PowerQRMultiOffset :=
  ⟨power_qr_residue_lift, card_multiOffsetSurvMod_squarefree, card_multiOffsetSurv_lifted⟩

/-! ## Section 7: Hardened Tail 6 — Rational-Slope MUR, 6-Branch Linear Gram & `385` Triangle Control -/

theorem kur_guard_01_385_triangle_control :
    385 = 5 * 7 * 11 ∧ 19 * 19 < 385 ∧ 385 ≤ 19 * 19 + 2 * 19 ∧ 5 * 5 ≤ 385 ∧ 7 * 7 ≤ 385 ∧ 11 * 11 ≤ 385 ∧
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ H_sqRank 385 = 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := (three_primes_rank_and_pairs (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 11) (by norm_num) (by norm_num)).1 (by norm_num)
  simpa only [show 5 * 7 * 11 = 385 by norm_num] using h
end
public section
def KuramaTail6ClippedPhaseAndGram : Prop :=
  (∀ q0 u0 b c β_q β_u m : ℤ, let T : ℤ := c * q0 + b * u0
    (∀ j : ℤ, c * (q0 + b * j) + b * (u0 - c * j) = T) ∧ (b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → b * c * (β_u - β_q) ≡ T [ZMOD m]) ∧
    (b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → IsCoprime (b * c) m → (m ∣ T ↔ β_u ≡ β_q [ZMOD m]))) ∧
  (∀ (q0 b : ℤ) (m : ℕ), 0 < m → let g : ℕ := Nat.gcd b.natAbs m
    ((¬ ((g : ℤ) ∣ q0)) → ∀ j : ℤ, ¬ ((m : ℤ) ∣ q0 + b * j)) ∧ (∀ j1 j2 : ℤ, (m : ℤ) ∣ q0 + b * j1 → (m : ℤ) ∣ q0 + b * j2 → ((m / g : ℕ) : ℤ) ∣ j1 - j2) ∧
    (∀ j k : ℤ, (m : ℤ) ∣ q0 + b * j → (m : ℤ) ∣ q0 + b * (j + k * ((m / g : ℕ) : ℤ)))) ∧
  (∀ (S : Finset ℤ) (E : ℤ) (p v k l : ℕ), ((p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) →
    (v < k → mirroredGram S E p k l = maskedDelta S p k * mirroredTailCoeff p v l) ∧
    (v < l → mirroredGram S E p k l = mirroredTailCoeff p v k * (∑ x ∈ S, depthBand p l (E - x))) ∧ (v < k → v < l → mirroredGram S E p k l = 0) ∧
    (mirroredGram S E p v v = -maskedDepthCount S p v - maskedDelta S p v - ∑ x ∈ S, depthBand p v (E - x)) ∧
    (k < v → mirroredGram S E p k k = ((p : ℤ) - 1) * maskedDepthCount S p k + ((p : ℤ) - 2) * maskedDelta S p k) ∧
    (k < l → l ≤ v → mirroredGram S E p k l = ((p : ℤ) - 1) * ∑ x ∈ S, depthBand p l (E - x)) ∧ (l < k → k ≤ v → mirroredGram S E p k l = ((p : ℤ) - 1) * maskedDelta S p k)) ∧
  (∀ (S : Finset ℤ) (E : ℤ) (p v k : ℕ), ((p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) →
    ∃ (c : ℕ → ℤ) (ct : ℤ), ∀ l : ℕ, mirroredGram S E p k l = (∑ r ∈ Finset.range (v + 1), c r * mirroredGram S E p r l) + ct * mirroredTailCoeff p v l) ∧
  (∀ (S : Finset ℤ) (E : ℤ) (p v D : ℕ), ((p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) → ∀ x : ℕ → ℤ,
    let C := maskedDepthCount S p; let dL := maskedDelta S p; let dR := fun l => ∑ s ∈ S, depthBand p l (E - s)
    (linearMirroredGramMatvec C dL dR x p v D).size = D ∧ ∀ k : ℕ, k < D → (linearMirroredGramMatvec C dL dR x p v D).getD k 0 = ∑ l ∈ Finset.range D, mirroredGram S E p k l * x l) ∧
  (∀ (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ)), (∀ x ∈ V, 0 ≤ w x) → (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) →
    (∀ x ∈ canonicalCoveredCarrier V L A, ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) ≤ (canonicalHitMult L A x : ℤ) - 1) →
    (∑ x ∈ canonicalCoveredCarrier V L A, w x) ≤ canonicalForestCap V L w A E) ∧
  (∀ (V L_idx U_idx : Finset ℕ) (L_set U_set : ℕ → Finset ℕ) (E_cross : Finset (ℕ × ℕ)),
    (∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂)) → (∀ q₁ ∈ U_idx, ∀ q₂ ∈ U_idx, q₁ ≠ q₂ → Disjoint (U_set q₁) (U_set q₂)) →
    (∀ e ∈ E_cross, e.1 ∈ L_idx ∧ e.2 ∈ U_idx) →
    let L_tag : Finset ℕ := L_idx.image (fun p => 2 * p) ∪ U_idx.image (fun q => 2 * q + 1)
    let A_tag : ℕ → Finset ℕ := fun k => if k % 2 = 0 then L_set (k / 2) else U_set (k / 2)
    let E_tag : Finset (ℕ × ℕ) := E_cross.image (fun e => (2 * e.1, 2 * e.2 + 1))
    (∀ x : ℕ, canonicalHitMult L_tag A_tag x ≤ 2) ∧
    (∀ x ∈ canonicalCoveredCarrier V L_tag A_tag, ((canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card : ℤ) ≤ (canonicalHitMult L_tag A_tag x : ℤ) - 1) ∧
    ((canonicalCoveredCarrier V L_tag A_tag).card : ℤ) ≤ canonicalForestCap V L_tag (fun _ => 1) A_tag E_tag) ∧
  (385 = 5 * 7 * 11 ∧ 19 * 19 < 385 ∧ 385 ≤ 19 * 19 + 2 * 19 ∧ 5 * 5 ≤ 385 ∧ 7 * 7 ≤ 385 ∧ 11 * 11 ≤ 385 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ H_sqRank 385 = 3)
end
@[expose] public section
theorem kurama_tail6_clipped_phase_and_gram : KuramaTail6ClippedPhaseAndGram :=
  ⟨rationalSlope_mirrored_phase_shift_allDepth, rationalSlope_guarded_reduced_clock,
    fun S E p v k l hv => ⟨mirroredGram_eq_left_outer_of_gt S E p v k l hv, mirroredGram_eq_right_outer_of_gt S E p v k l hv,
      mirroredGram_eq_zero_of_both_gt S E p v k l hv, mirroredGram_central_pivot S E p v hv, mirroredGram_locked_diag S E p v k hv,
      (mirroredGram_locked_offdiag S E p v k l hv).1, (mirroredGram_locked_offdiag S E p v k l hv).2⟩,
    mirroredGram_row_span_le_v_add_two, linearMirroredGramMatvec_exact,
    canonical_localSupport_forestCap_ge_covered, markedTwoArmFirstOwner_auto_acyclic, kur_guard_01_385_triangle_control⟩

/-! ## Section 8: Hardened Tail 7 — Sharp `4 W_N` Maximal Square Anchor & Carried Mod-24 Transport -/

end
public section
def KuramaTail7MaximalSquareAnchor : Prop :=
  (∀ {w : ℕ}, 0 < w → w % 2 = 1 → ∀ (m a : ℤ), Int.gcd a (2 * (w : ℤ)) = 1 → ((∀ j : ℤ, m ∣ sqShift (2 * (w : ℤ)) a j) ↔ m ∣ 4 * (2 * (w : ℤ)))) ∧
  (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) → (unitSquarePhasesMod4W S).card = ∏ p ∈ S, (p - 1) / 2) ∧
  (∀ {N B : ℕ}, 4 ≤ B → 2 * B ≤ N → primorialUpTo N ∣ 4 * primorialUpTo N ∧ 4 * primorialUpTo N ∣ headOnlyMinAnchor N B ∧ headOnlyMinAnchor N B ∣ Nat.factorial N) ∧
  (∀ {p : ℕ}, Nat.Coprime p 6 → ∀ t r : ℕ, ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24 + r / 24)
end
@[expose] public section
theorem kurama_tail7_maximal_square_anchor : KuramaTail7MaximalSquareAnchor :=
  ⟨per_unit_squareInvariant_4W_iff, card_unitSquarePhasesMod4W,
    unified_anchor_divisibility_chain, mod24_square_quotient_transport_carried⟩

/-! ## Section 9: Hardened Tail 8 — Parametric Surplus Threshold & Monotone Capacity Hardening -/

theorem parametric_surplus_threshold_iff {lam e η : ℚ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hlam : 1 < lam) :
    0 < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ∧
    (e < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ↔ 0 < ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e)) ∧
    (e < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ↔ (1 - η) + (1 + η) * e < lam * ((1 - η) - (1 + η) * e)) := by
  have hnum : (0 : ℚ) < (1 - η) * (lam - 1) := mul_pos (by linarith) (by linarith)
  have hden : (0 : ℚ) < (1 + η) * (lam + 1) := mul_pos (by linarith) (by linarith)
  have hid1 : ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e) = (1 - η) * (lam - 1) - e * ((1 + η) * (lam + 1)) := by ring
  have hid2 : lam * ((1 - η) - (1 + η) * e) - ((1 - η) + (1 + η) * e) = (1 - η) * (lam - 1) - e * ((1 + η) * (lam + 1)) := by ring
  exact ⟨div_pos hnum hden, by rw [lt_div_iff₀ hden, ← sub_pos, ← hid1], by rw [lt_div_iff₀ hden, ← sub_pos, ← hid2, sub_pos]⟩
theorem parametric_surplus_threshold_zero_eta {lam e : ℚ} (hlam : 1 < lam) :
    0 < (lam - 1) / (lam + 1) ∧ (e < (lam - 1) / (lam + 1) ↔ 0 < (lam - 1) - (lam + 1) * e) ∧ (e < (lam - 1) / (lam + 1) ↔ 1 + e < lam * (1 - e)) := by
  have h := parametric_surplus_threshold_iff (e := e) (le_refl (0 : ℚ)) (by norm_num) hlam
  simpa only [sub_zero, add_zero, one_mul, zero_mul] using h
def hardenedBlockCap {ι : Type} (C_orig C_sp C_cof C_ph C_ov C_ch : ι → ℕ) (i : ι) : ℕ :=
  min (C_orig i) (min (C_sp i) (min (C_cof i) (min (C_ph i) (min (C_ov i) (C_ch i)))))
theorem monotone_capacity_hardening {ι : Type} (I : Finset ι) (B : ι → Finset (ℕ × ℕ)) (C_orig C_sp C_cof C_ph C_ov C_ch : ι → ℕ)
    (h_orig : ∀ i ∈ I, (B i).card ≤ C_orig i) (h_sp : ∀ i ∈ I, (B i).card ≤ C_sp i) (h_cof : ∀ i ∈ I, (B i).card ≤ C_cof i)
    (h_ph : ∀ i ∈ I, (B i).card ≤ C_ph i) (h_ov : ∀ i ∈ I, (B i).card ≤ C_ov i) (h_ch : ∀ i ∈ I, (B i).card ≤ C_ch i) :
    (∀ i ∈ I, (B i).card ≤ hardenedBlockCap C_orig C_sp C_cof C_ph C_ov C_ch i) ∧
    (∑ i ∈ I, hardenedBlockCap C_orig C_sp C_cof C_ph C_ov C_ch i) ≤ ∑ i ∈ I, C_orig i :=
  ⟨fun i hi => le_min (h_orig i hi) (le_min (h_sp i hi) (le_min (h_cof i hi) (le_min (h_ph i hi) (le_min (h_ov i hi) (h_ch i hi))))),
   Finset.sum_le_sum fun _ _ => min_le_left _ _⟩
theorem MacroStripCertificateV2.harden_caps {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap C_sp C_cof C_ph C_ov C_ch : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps)
    (h_sp : ∀ i ∈ I, (B i).card ≤ C_sp i) (h_cof : ∀ i ∈ I, (B i).card ≤ C_cof i) (h_ph : ∀ i ∈ I, (B i).card ≤ C_ph i)
    (h_ov : ∀ i ∈ I, (B i).card ≤ C_ov i) (h_ch : ∀ i ∈ I, (B i).card ≤ C_ch i) :
    let C_hard := hardenedBlockCap cap C_sp C_cof C_ph C_ov C_ch
    MacroStripCertificateV2 a U q0 cutoff I B C_hard R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps ∧
    R.card - (∑ i ∈ I, cap i) ≤ R.card - (∑ i ∈ I, C_hard i) ∧ R.card - (∑ i ∈ I, C_hard i) ≤ (R.filter Nat.Prime).card := by
  dsimp only
  obtain ⟨hcap_hard, hsum_le⟩ := monotone_capacity_hardening I B cap C_sp C_cof C_ph C_ov C_ch C.hBase.2.2.2 h_sp h_cof h_ph h_ov h_ch
  have Chard : MacroStripCertificateV2 a U q0 cutoff I B (hardenedBlockCap cap C_sp C_cof C_ph C_ov C_ch) R preStrip nativePreStripPred anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps :=
    { hBase := ⟨C.hBase.1, C.hBase.2.1, C.hBase.2.2.1, hcap_hard⟩, hPreStrip := C.hPreStrip, hWave := C.hWave, hEvalBudget := C.hEvalBudget }
  exact ⟨Chard, Nat.sub_le_sub_left hsum_le R.card, Chard.prime_floor⟩
end
public section
def KuramaTail8MonotoneSurplusLedger : Prop :=
  (∀ {lam e η : ℚ}, 0 ≤ η → η < 1 → 1 < lam → 0 < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ∧
    (e < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ↔ 0 < ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e)) ∧
    (e < (1 - η) * (lam - 1) / ((1 + η) * (lam + 1)) ↔ (1 - η) + (1 + η) * e < lam * ((1 - η) - (1 + η) * e))) ∧
  (∀ {lam e : ℚ}, 1 < lam → 0 < (lam - 1) / (lam + 1) ∧ (e < (lam - 1) / (lam + 1) ↔ 0 < (lam - 1) - (lam + 1) * e) ∧ (e < (lam - 1) / (lam + 1) ↔ 1 + e < lam * (1 - e))) ∧
  (∀ {ι : Type} (I : Finset ι) (B : ι → Finset (ℕ × ℕ)) (C_orig C_sp C_cof C_ph C_ov C_ch : ι → ℕ),
    (∀ i ∈ I, (B i).card ≤ C_orig i) → (∀ i ∈ I, (B i).card ≤ C_sp i) → (∀ i ∈ I, (B i).card ≤ C_cof i) →
    (∀ i ∈ I, (B i).card ≤ C_ph i) → (∀ i ∈ I, (B i).card ≤ C_ov i) → (∀ i ∈ I, (B i).card ≤ C_ch i) →
    (∀ i ∈ I, (B i).card ≤ hardenedBlockCap C_orig C_sp C_cof C_ph C_ov C_ch i) ∧ (∑ i ∈ I, hardenedBlockCap C_orig C_sp C_cof C_ph C_ov C_ch i) ≤ ∑ i ∈ I, C_orig i)
end
@[expose] public section
theorem kurama_tail8_monotone_surplus_ledger : KuramaTail8MonotoneSurplusLedger :=
  ⟨parametric_surplus_threshold_iff, parametric_surplus_threshold_zero_eta, monotone_capacity_hardening⟩

/-! ## Section 10: Aggregate `KuramaTails1To8HardenedV2` (Retaining Frozen `KuramaTails1To8Sealed`) -/

/-- Hardened Kurama Tails `1–8` V2 Aggregate retaining frozen `KuramaTails1To8Sealed` verbatim. -/
def KuramaTails1To8HardenedV2 : Prop :=
  KuramaTails1To8Sealed ∧ KuramaTail1PronicReflected ∧ KuramaTail2AdaptiveGeode ∧
  KuramaTail3SpeciesBirthAndShellSkip ∧ KuramaTail4AllDepthCofactorContraction ∧
  KuramaTail5PowerQRMultiOffset ∧ KuramaTail6ClippedPhaseAndGram ∧
  KuramaTail7MaximalSquareAnchor ∧ KuramaTail8MonotoneSurplusLedger
theorem kurama_tails_1_to_8_hardened_v2 : KuramaTails1To8HardenedV2 :=
  ⟨kurama_tails_1_to_8_sealed, kurama_tail1_pronic_reflected, kurama_tail2_adaptive_geode,
    kurama_tail3_species_birth_and_shell_skip, kurama_tail4_all_depth_cofactor_contraction,
    kurama_tail5_power_qr_multi_offset, kurama_tail6_clipped_phase_and_gram,
    kurama_tail7_maximal_square_anchor, kurama_tail8_monotone_surplus_ledger⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
