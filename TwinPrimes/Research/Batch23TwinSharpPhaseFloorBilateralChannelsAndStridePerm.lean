module

public import TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard
public import Mathlib.Data.ZMod.Basic
public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Operations.OMC.QuotientWaveShearCRT
public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Topologies.Domains
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
open ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4
open ExactFlickerTheorem.TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance
open ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge
open ExactFlickerTheorem.TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge
open ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard

@[expose] public section

/-! # `R23` — Batch 23 Sharp Phase Floor, 3-Stage Partition, `W_b` Channels, Sub-Square Quarantine & Wave-Grid Stride Perm (Pure Discrete `LAW-4`) -/

-- ============================================================================
-- SECTION 1: SHARP INTEGER CAUCHY–SCHWARZ PHASE FLOOR & STRICT-SURPLUS `↔`
-- ============================================================================

/-- Integer ceiling division `⌈a / b⌉` for `ℕ`. -/
def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma ceilDivNat_le_iff {a b c : ℕ} (hb : 1 ≤ b) :
    ceilDivNat a b ≤ c ↔ a ≤ b * c := by
  unfold ceilDivNat
  rw [Nat.add_sub_assoc hb a, Nat.div_le_iff_le_mul_add_pred hb]
  exact ⟨Nat.le_of_add_le_add_right, fun h => Nat.add_le_add_right h (b - 1)⟩

private lemma lt_ceilDivNat_iff {a b L : ℕ} (hb : 1 ≤ b) :
    L < ceilDivNat a b ↔ b * L < a :=
  ⟨fun h => lt_of_not_ge fun hle => not_le_of_gt h ((ceilDivNat_le_iff hb).mpr hle),
   fun h => lt_of_not_ge fun hle => not_le_of_gt h ((ceilDivNat_le_iff hb).mp hle)⟩

private lemma nat_sqrt_lt_iff_sq_gt {m k : ℕ} :
    Nat.sqrt m < k ↔ m < k ^ 2 := by
  rw [sq]
  exact ⟨fun h => lt_of_not_ge fun hle => not_le_of_gt h (Nat.le_sqrt.mpr hle),
         fun h => lt_of_not_ge fun hle =>
           not_le_of_gt h ((Nat.mul_le_mul hle hle).trans (Nat.sqrt_le m))⟩

/-- **Sharp Integer Cauchy–Schwarz Phase-Floor & Exact Strict-Surplus Bi-Implication (`R23.1`).** -/
theorem twin_sharp_integer_cauchySchwarz_phaseFloor_and_strictSurplus_iff :
    (∀ (p : ℕ) (x : Fin p → ℕ), 1 ≤ p →
      let s : ℕ := ∑ i : Fin p, x i
      let s₂ : ℕ := ∑ i : Fin p, x i ^ 2
      s ^ 2 ≤ p * s₂ ∧
      let V : ℕ := p * s₂ - s ^ 2
      (∀ i : Fin p,
        ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤ ((p - 1 : ℕ) : ℤ) * (V : ℤ) ∧
        (p : ℤ) * ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤
          (p : ℤ) * (((p - 1 : ℕ) : ℤ) * (V : ℤ))) ∧
      (∀ i : Fin p, ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ≤ x i)) ∧
    (∀ (p s V L : ℕ), 1 ≤ p →
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔
        (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2))) ∧
    (∀ (p L : ℕ) (x : Fin p → ℕ), 1 ≤ p →
      let s : ℕ := ∑ i : Fin p, x i
      let V : ℕ := p * (∑ i : Fin p, x i ^ 2) - s ^ 2
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔
        (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2)) ∧
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p → ∀ i : Fin p, L + 1 ≤ x i)) ∧
    (∀ (p : ℕ) (X : Fin p → ℤ) (L : ℤ), 1 ≤ p →
      let s : ℤ := ∑ i : Fin p, X i
      let V : ℤ := (p : ℤ) * (∑ i : Fin p, X i ^ 2) - s ^ 2
      (p : ℤ) * L < s → ((p : ℤ) - 1) * V < (s - (p : ℤ) * L) ^ 2 →
      ∀ i : Fin p, L + 1 ≤ X i) ∧
    (∃ (p s V L : ℕ), 1 ≤ p ∧ p * L < s ∧ s < (L + 1) * p ∧
      (p - 1) * V < (s - p * L) ^ 2 ∧
      L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p) := by
  have hsub_iff : ∀ a b c : ℕ, a < b - c ↔ (a < b ∧ c < b - a) := fun a b c => by
    constructor
    · intro h
      rcases le_or_gt b c with hbc | hcb
      · rw [Nat.sub_eq_zero_of_le hbc] at h; exact False.elim (Nat.not_lt_zero _ h)
      · have hadd := Nat.add_sub_of_le (Nat.le_of_lt hcb)
        have hab : a < b := by linarith
        exact ⟨hab, by linarith [Nat.add_sub_of_le (Nat.le_of_lt hab)]⟩
    · rintro ⟨hab, hca⟩
      have hcb : c < b := by linarith [Nat.add_sub_of_le (Nat.le_of_lt hab)]
      linarith [Nat.add_sub_of_le (Nat.le_of_lt hab), Nat.add_sub_of_le (Nat.le_of_lt hcb)]
  have hiff : ∀ (p s V L : ℕ), 1 ≤ p →
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔ (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2)) := fun p s V L hp => by
    rw [lt_ceilDivNat_iff hp, hsub_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, nat_sqrt_lt_iff_sq_gt.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, nat_sqrt_lt_iff_sq_gt.mpr h2⟩⟩
  have hpart1 : ∀ (p : ℕ) (x : Fin p → ℕ), 1 ≤ p →
      let s : ℕ := ∑ i : Fin p, x i
      let s₂ : ℕ := ∑ i : Fin p, x i ^ 2
      s ^ 2 ≤ p * s₂ ∧
      let V : ℕ := p * s₂ - s ^ 2
      (∀ i : Fin p,
        ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤ ((p - 1 : ℕ) : ℤ) * (V : ℤ) ∧
        (p : ℤ) * ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤
          (p : ℤ) * (((p - 1 : ℕ) : ℤ) * (V : ℤ))) ∧
      (∀ i : Fin p, ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ≤ x i) := by
    intro p x hp s s₂
    have hcs_all := (subperiod_cauchy_schwarz_min_floor_int (Finset.univ : Finset (Fin p)) (fun i => (x i : ℤ))).1
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℤ) = (p : ℤ) := by rw [Finset.card_univ, Fintype.card_fin]
    have hsumZ : (∑ i ∈ (Finset.univ : Finset (Fin p)), (x i : ℤ)) = (s : ℤ) := by dsimp only [s]; push_cast; rfl
    have hsqZ : (∑ i ∈ (Finset.univ : Finset (Fin p)), (x i : ℤ) ^ 2) = (s₂ : ℤ) := by dsimp only [s₂]; push_cast; rfl
    have hcs_elem : ∀ i : Fin p, ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤ ((p : ℤ) - 1) * ((p : ℤ) * (s₂ : ℤ) - (s : ℤ) ^ 2) := fun i => by
      have hi := hcs_all i (Finset.mem_univ i); rw [hcard, hsumZ, hsqZ] at hi
      have : ((s : ℤ) - (p : ℤ) * (x i : ℤ)) ^ 2 = ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 := by ring
      linarith
    have hs_le : s ^ 2 ≤ p * s₂ := by
      rcases eq_or_lt_of_le hp with rfl | hp2
      · have hu : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_one⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; linarith [i.isLt]
        have hs1 : s = x ⟨0, Nat.zero_lt_one⟩ := by dsimp only [s]; rw [hu, Finset.sum_singleton]
        have hs2 : s₂ = x ⟨0, Nat.zero_lt_one⟩ ^ 2 := by dsimp only [s₂]; rw [hu, Finset.sum_singleton]
        rw [hs1, hs2, one_mul]
      · have hi0 := hcs_elem ⟨0, by linarith⟩
        have hnonneg : (0 : ℤ) ≤ ((p : ℤ) * (x ⟨0, by linarith⟩ : ℤ) - (s : ℤ)) ^ 2 := sq_nonneg _
        have hp2z : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
        have hpm1 : (0 : ℤ) < (p : ℤ) - 1 := by linarith
        have hVZ : (0 : ℤ) ≤ (p : ℤ) * (s₂ : ℤ) - (s : ℤ) ^ 2 := by nlinarith
        exact_mod_cast (show (s : ℤ) ^ 2 ≤ (p : ℤ) * (s₂ : ℤ) by linarith)
    have hcs_V : ∀ i : Fin p, ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤
        ((p - 1 : ℕ) : ℤ) * ((p * s₂ - s ^ 2 : ℕ) : ℤ) := fun i => by
      have hVcast : ((p * s₂ - s ^ 2 : ℕ) : ℤ) = (p : ℤ) * (s₂ : ℤ) - (s : ℤ) ^ 2 := by rw [Nat.cast_sub hs_le]; push_cast; rfl
      rw [hVcast, Nat.cast_sub hp]; exact hcs_elem i
    refine ⟨hs_le, fun i => ⟨hcs_V i, mul_le_mul_of_nonneg_left (hcs_V i) (Nat.cast_nonneg p)⟩, fun i => ?_⟩
    let V := p * s₂ - s ^ 2; rw [ceilDivNat_le_iff hp]
    rcases le_or_gt s (p * x i) with hle | hgt
    · exact le_trans (Nat.sub_le s _) hle
    · have hdiffZ : ((s - p * x i : ℕ) : ℤ) = (s : ℤ) - (p : ℤ) * (x i : ℤ) := Nat.cast_sub (Nat.le_of_lt hgt)
      have hsq_nat : (s - p * x i) * (s - p * x i) ≤ (p - 1) * V := by
        have hleZ := hcs_V i
        have hz : (((s - p * x i) * (s - p * x i) : ℕ) : ℤ) ≤ (((p - 1) * V : ℕ) : ℤ) := by
          push_cast [hdiffZ]
          have : ((s : ℤ) - (p : ℤ) * (x i : ℤ)) * ((s : ℤ) - (p : ℤ) * (x i : ℤ)) = ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 := by ring
          dsimp only [V]; linarith
        exact_mod_cast hz
      exact Nat.sub_le_of_le_add (by linarith [Nat.sub_add_cancel (Nat.le_of_lt hgt), Nat.le_sqrt.mpr hsq_nat])
  refine ⟨hpart1, hiff, fun p L x hp => ?_, fun p X L hp => ?_, ?_⟩
  · intro s V
    exact ⟨hiff p s V L hp, fun hlt i => Nat.succ_le_of_lt (lt_of_lt_of_le hlt ((hpart1 p x hp).2.2 i))⟩
  · intro s V hmean hcs i
    have hcs_all := (subperiod_cauchy_schwarz_min_floor_int (Finset.univ : Finset (Fin p)) X).1
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℤ) = (p : ℤ) := by rw [Finset.card_univ, Fintype.card_fin]
    have hi := hcs_all i (Finset.mem_univ i); rw [hcard] at hi
    by_contra hlt
    have hle : X i ≤ L := by linarith
    have hdiff_ge : 0 ≤ s - (p : ℤ) * L := by linarith
    have hdiff_le : s - (p : ℤ) * L ≤ s - (p : ℤ) * X i := by nlinarith
    have hsq_le : (s - (p : ℤ) * L) ^ 2 ≤ (s - (p : ℤ) * X i) ^ 2 := by nlinarith
    have hV_eq : V = (p : ℤ) * (∑ j : Fin p, X j ^ 2) - s ^ 2 := rfl
    linarith
  · refine ⟨3, 5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hsqrt2 : Nat.sqrt ((3 - 1) * 1) = 1 := le_antisymm
      (by by_contra hgt; have h2 : 2 ≤ Nat.sqrt ((3 - 1) * 1) := Nat.succ_le_of_lt (lt_of_not_ge hgt)
          have hsq := Nat.mul_le_mul h2 h2; have hle := Nat.sqrt_le ((3 - 1) * 1); linarith)
      (Nat.le_sqrt.mpr (by norm_num))
    rw [hsqrt2]; unfold ceilDivNat; norm_num

-- ============================================================================
-- SECTION 2: CONSTRUCTIVE 3-STAGE PARTITION, `2^60` MASS BRACKETS & SECANT `B(x, z)`
-- ============================================================================

/-- Bilateral minimum least prime factor `min(LPF(a), LPF(a + 2))`. -/
def bilateralMinLPF (a : ℕ) : ℕ := min a.minFac (a + 2).minFac

/-- `q`-rough pairs on `[q^2, h * q^3)` satisfying carrier filter `P`. -/
def roughPairCarrier (P : ℕ → Prop) [DecidablePred P] (q h : ℕ) : Finset ℕ :=
  (Finset.Ico (q ^ 2) (h * q ^ 3)).filter (fun a => P a ∧ q ≤ bilateralMinLPF a)

/-- Left-clipped pairs `[q₁^2, q₂^2)` at old roughness threshold `q₁`. -/
def leftClipCarrier (P : ℕ → Prop) [DecidablePred P] (q₁ q₂ : ℕ) : Finset ℕ :=
  (Finset.Ico (q₁ ^ 2) (q₂ ^ 2)).filter (fun a => P a ∧ q₁ ≤ bilateralMinLPF a)

/-- Middle owner-loss pairs `[q₂^2, h * q₁^3)` with `min(LPF(a), LPF(a + 2)) ∈ [q₁, q₂)`. -/
def middleOwnerLossCarrier (P : ℕ → Prop) [DecidablePred P] (q₁ q₂ h : ℕ) : Finset ℕ :=
  (Finset.Ico (q₂ ^ 2) (h * q₁ ^ 3)).filter
    (fun a => P a ∧ q₁ ≤ bilateralMinLPF a ∧ bilateralMinLPF a < q₂)

/-- Middle surviving pairs `[q₂^2, h * q₁^3)` at new roughness threshold `q₂`. -/
def middleSurvivorCarrier (P : ℕ → Prop) [DecidablePred P] (q₁ q₂ h : ℕ) : Finset ℕ :=
  (Finset.Ico (q₂ ^ 2) (h * q₁ ^ 3)).filter (fun a => P a ∧ q₂ ≤ bilateralMinLPF a)

/-- Right-extension pairs `[h * q₁^3, h * q₂^3)` at new roughness threshold `q₂`. -/
def rightExtCarrier (P : ℕ → Prop) [DecidablePred P] (q₁ q₂ h : ℕ) : Finset ℕ :=
  (Finset.Ico (h * q₁ ^ 3) (h * q₂ ^ 3)).filter (fun a => P a ∧ q₂ ≤ bilateralMinLPF a)

/-- Sum of `⌊2^60 / a^2⌋` over a finite set `S` of positive lower addresses. -/
def recipSqMassFloor (S : Finset ℕ) : ℕ := ∑ a ∈ S, (2 ^ 60) / (a ^ 2)

/-- Upper reciprocal-square mass bracket `recipSqMassFloor S + S.card` at scale `2^60`. -/
def recipSqMassUpper (S : Finset ℕ) : ℕ := recipSqMassFloor S + S.card

/-- **Constructive Physical 3-Stage Partition (`[q₁², h q₁³) → [q₂², h q₂³)`) &
    `2^{60}` Reciprocal-Square Mass Bracket Law (`R23.2a`).** -/
theorem twin_constructive_threeStage_roughPartition_and_massBracket_law :
    (∀ (q₁ q₂ h : ℕ), 2 ≤ q₁ → 2 ≤ h → q₂ ≤ 2 * q₁ → q₂ ^ 2 ≤ h * q₁ ^ 3) ∧
    (∀ (P : ℕ → Prop) [DecidablePred P] (q₁ q₂ h : ℕ),
      2 ≤ q₁ → q₁ ≤ q₂ → 2 ≤ h → q₂ ^ 2 ≤ h * q₁ ^ 3 →
      let C₁ := roughPairCarrier P q₁ h
      let C₂ := roughPairCarrier P q₂ h
      let C_left := leftClipCarrier P q₁ q₂
      let C_owner := middleOwnerLossCarrier P q₁ q₂ h
      let C_mid := middleSurvivorCarrier P q₁ q₂ h
      let C_right := rightExtCarrier P q₁ q₂ h
      q₁ ^ 2 ≤ q₂ ^ 2 ∧ h * q₁ ^ 3 ≤ h * q₂ ^ 3 ∧
      Disjoint C_left C_mid ∧ Disjoint C_left C_owner ∧ Disjoint C_mid C_owner ∧
      Disjoint C_mid C_right ∧
      C₁ = C_left ∪ C_mid ∪ C_owner ∧ C₂ = C_mid ∪ C_right ∧
      (∀ (w : ℕ → ℤ),
        ∑ a ∈ C₂, w a =
          (∑ a ∈ C₁, w a) - (∑ a ∈ C_left, w a) - (∑ a ∈ C_owner, w a) + (∑ a ∈ C_right, w a)) ∧
      ((C₂.card : ℤ) =
        (C₁.card : ℤ) - (C_left.card : ℤ) - (C_owner.card : ℤ) + (C_right.card : ℤ)) ∧
      ((recipSqMassFloor C₂ : ℤ) =
        (recipSqMassFloor C₁ : ℤ) - (recipSqMassFloor C_left : ℤ) -
          (recipSqMassFloor C_owner : ℤ) + (recipSqMassFloor C_right : ℤ)) ∧
      ((recipSqMassUpper C₂ : ℤ) =
        (recipSqMassUpper C₁ : ℤ) - (recipSqMassUpper C_left : ℤ) -
          (recipSqMassUpper C_owner : ℤ) + (recipSqMassUpper C_right : ℤ))) ∧
    (∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) →
      ((recipSqMassFloor S : ℚ) ≤ ∑ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 ∧
       ∑ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 ≤ (recipSqMassUpper S : ℚ) ∧
       (S.Nonempty → ∑ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 < (recipSqMassUpper S : ℚ)))) := by
  refine ⟨fun q₁ q₂ h hq1 hh hq2 => by
      have h4 : 4 ≤ h * q₁ := by nlinarith
      calc q₂ ^ 2 ≤ 4 * q₁ ^ 2 := by nlinarith
        _ ≤ (h * q₁) * q₁ ^ 2 := Nat.mul_le_mul_right _ h4
        _ = h * q₁ ^ 3 := by ring,
    fun P _ q₁ q₂ h _hq1 hq12 _hh hmid => ?_, fun S hS => ?_⟩
  · intro C₁ C₂ C_left C_owner C_mid C_right
    have hsq : q₁ ^ 2 ≤ q₂ ^ 2 := by nlinarith
    have hcube : h * q₁ ^ 3 ≤ h * q₂ ^ 3 := Nat.mul_le_mul_left h (by
      calc q₁ ^ 3 = q₁ * q₁ ^ 2 := by ring
        _ ≤ q₂ * q₂ ^ 2 := Nat.mul_le_mul hq12 hsq
        _ = q₂ ^ 3 := by ring)
    have hd_lm : Disjoint C_left C_mid := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_left, C_mid, leftClipCarrier, middleSurvivorCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; linarith
    have hd_lo : Disjoint C_left C_owner := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_left, C_owner, leftClipCarrier, middleOwnerLossCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; linarith
    have hd_mo : Disjoint C_mid C_owner := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_mid, C_owner, middleSurvivorCarrier, middleOwnerLossCarrier, Finset.mem_filter] at h1 h2; linarith
    have hd_mr : Disjoint C_mid C_right := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_mid, C_right, middleSurvivorCarrier, rightExtCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; linarith
    have hC1 : C₁ = C_left ∪ C_mid ∪ C_owner := by
      ext a; simp only [C₁, C_left, C_mid, C_owner, roughPairCarrier, leftClipCarrier,
        middleSurvivorCarrier, middleOwnerLossCarrier, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨ha_lo, ha_hi⟩, hPa, hrough⟩
        rcases lt_or_ge a (q₂ ^ 2) with hlt | hge
        · exact Or.inl (Or.inl ⟨⟨ha_lo, hlt⟩, hPa, hrough⟩)
        · rcases lt_or_ge (bilateralMinLPF a) q₂ with hlt_b | hge_b
          · exact Or.inr ⟨⟨hge, ha_hi⟩, hPa, hrough, hlt_b⟩
          · exact Or.inl (Or.inr ⟨⟨hge, ha_hi⟩, hPa, hge_b⟩)
      · rintro ((⟨⟨ha_lo, _⟩, hPa, hrough⟩ | ⟨⟨_, ha_hi⟩, hPa, hrough⟩) | ⟨⟨_, ha_hi⟩, hPa, hrough, _⟩)
        · exact ⟨⟨ha_lo, by linarith⟩, hPa, hrough⟩
        · exact ⟨⟨by linarith, ha_hi⟩, hPa, by linarith⟩
        · exact ⟨⟨by linarith, ha_hi⟩, hPa, hrough⟩
    have hC2 : C₂ = C_mid ∪ C_right := by
      ext a; simp only [C₂, C_mid, C_right, roughPairCarrier, middleSurvivorCarrier, rightExtCarrier,
        Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨⟨ha_lo, ha_hi⟩, hPa, hrough⟩ => (lt_or_ge a (h * q₁ ^ 3)).elim
        (fun hlt => Or.inl ⟨⟨ha_lo, hlt⟩, hPa, hrough⟩) (fun hge => Or.inr ⟨⟨hge, ha_hi⟩, hPa, hrough⟩),
        fun h => h.elim (fun ⟨⟨ha_lo, _⟩, hPa, hrough⟩ => ⟨⟨ha_lo, by linarith⟩, hPa, hrough⟩)
          (fun ⟨⟨_, ha_hi⟩, hPa, hrough⟩ => ⟨⟨by linarith, ha_hi⟩, hPa, hrough⟩)⟩
    have hsum_w : ∀ w : ℕ → ℤ, ∑ a ∈ C₂, w a =
        (∑ a ∈ C₁, w a) - (∑ a ∈ C_left, w a) - (∑ a ∈ C_owner, w a) + (∑ a ∈ C_right, w a) := fun w => by
      have h1 : ∑ a ∈ C₁, w a = (∑ a ∈ C_left, w a) + (∑ a ∈ C_mid, w a) + (∑ a ∈ C_owner, w a) := by
        rw [hC1, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_lo, hd_mo⟩), Finset.sum_union hd_lm]
      have h2 : ∑ a ∈ C₂, w a = (∑ a ∈ C_mid, w a) + (∑ a ∈ C_right, w a) := by rw [hC2, Finset.sum_union hd_mr]
      linarith
    have hcard_eq : (C₂.card : ℤ) = (C₁.card : ℤ) - (C_left.card : ℤ) - (C_owner.card : ℤ) + (C_right.card : ℤ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum_w (fun _ => 1)
    have hfloor_eq : (recipSqMassFloor C₂ : ℤ) = (recipSqMassFloor C₁ : ℤ) -
        (recipSqMassFloor C_left : ℤ) - (recipSqMassFloor C_owner : ℤ) + (recipSqMassFloor C_right : ℤ) := by
      have hc : ∀ T : Finset ℕ, (recipSqMassFloor T : ℤ) = ∑ a ∈ T, ((2 ^ 60 / a ^ 2 : ℕ) : ℤ) := fun T => by
        unfold recipSqMassFloor; push_cast; rfl
      rw [hc C₂, hc C₁, hc C_left, hc C_owner, hc C_right]; exact hsum_w (fun a => ((2 ^ 60 / a ^ 2 : ℕ) : ℤ))
    have hupper_eq : (recipSqMassUpper C₂ : ℤ) = (recipSqMassUpper C₁ : ℤ) -
        (recipSqMassUpper C_left : ℤ) - (recipSqMassUpper C_owner : ℤ) + (recipSqMassUpper C_right : ℤ) := by
      have hu : ∀ T : Finset ℕ, (recipSqMassUpper T : ℤ) = (recipSqMassFloor T : ℤ) + (T.card : ℤ) := fun T => by
        unfold recipSqMassUpper; push_cast; rfl
      rw [hu C₂, hu C₁, hu C_left, hu C_owner, hu C_right]; linarith
    exact ⟨hsq, hcube, hd_lm, hd_lo, hd_mo, hd_mr, hC1, hC2, hsum_w, hcard_eq, hfloor_eq, hupper_eq⟩
  · have hterm_lo : ∀ a ∈ S, ((2 ^ 60 / a ^ 2 : ℕ) : ℚ) ≤ (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 := fun a ha => by
      rw [le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hS a ha))]; exact_mod_cast Nat.div_mul_le_self (2 ^ 60) (a ^ 2)
    have hterm_hi : ∀ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 < ((2 ^ 60 / a ^ 2 + 1 : ℕ) : ℚ) := fun a ha => by
      have ha1 := hS a ha; have ha2_pos : 0 < a ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by exact_mod_cast ha2_pos : (0 : ℚ) < (a : ℚ) ^ 2)]
      have hdiv := Nat.div_add_mod (2 ^ 60) (a ^ 2); have hmod := Nat.mod_lt (2 ^ 60) ha2_pos
      exact_mod_cast (show 2 ^ 60 < (2 ^ 60 / a ^ 2 + 1) * a ^ 2 by nlinarith)
    have hsum_lo : (recipSqMassFloor S : ℚ) ≤ ∑ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 := by
      have hc : (recipSqMassFloor S : ℚ) = ∑ a ∈ S, ((2 ^ 60 / a ^ 2 : ℕ) : ℚ) := by unfold recipSqMassFloor; push_cast; rfl
      rw [hc]; exact Finset.sum_le_sum hterm_lo
    have hsum_up : (recipSqMassUpper S : ℚ) = ∑ a ∈ S, ((2 ^ 60 / a ^ 2 + 1 : ℕ) : ℚ) := by
      unfold recipSqMassUpper recipSqMassFloor; push_cast; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ⟨hsum_lo, by rw [hsum_up]; exact Finset.sum_le_sum fun a ha => le_of_lt (hterm_hi a ha),
      fun ⟨a₀, ha₀⟩ => by rw [hsum_up]; exact Finset.sum_lt_sum (fun a ha => le_of_lt (hterm_hi a ha)) ⟨a₀, ha₀, hterm_hi a₀ ha₀⟩⟩

/-- **Exact Algebraic Secant-Reversal Criterion via `B(x, z)` and `V(z)` (`R23.2b`).** -/
theorem twin_bilinear_secantReversal_criterion_int_and_rat :
    (∀ (p : ℕ) (x z : Fin p → ℤ),
      let N_x : ℤ := ∑ i : Fin p, x i
      let N_z : ℤ := ∑ i : Fin p, z i
      let V_x : ℤ := phaseScaledVar p x
      let V_z : ℤ := phaseScaledVar p z
      let B : ℤ := phaseVarBilinear p x z
      N_x ^ 2 * phaseScaledVar p (fun i => x i + z i) - (N_x + N_z) ^ 2 * V_x =
        N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x) ∧
    (∀ (p : ℕ) (x z : Fin p → ℤ),
      let N_x : ℤ := ∑ i : Fin p, x i
      let N_z : ℤ := ∑ i : Fin p, z i
      let V_x : ℤ := phaseScaledVar p x
      let V_z : ℤ := phaseScaledVar p z
      let B : ℤ := phaseVarBilinear p x z
      0 < N_x → 0 < N_x + N_z →
      ((0 : ℚ) < (phaseScaledVar p (fun i => x i + z i) : ℚ) / ((N_x + N_z : ℚ) ^ 2) -
          (V_x : ℚ) / (N_x : ℚ) ^ 2 ↔
        N_z * (2 * N_x + N_z) * V_x < N_x ^ 2 * (V_z + 2 * B)) ∧
      ((phaseScaledVar p (fun i => x i + z i) : ℚ) / ((N_x + N_z : ℚ) ^ 2) -
          (V_x : ℚ) / (N_x : ℚ) ^ 2 ≤ 0 ↔
        N_x ^ 2 * (V_z + 2 * B) ≤ N_z * (2 * N_x + N_z) * V_x)) ∧
    (∀ (p : ℕ) (x y : Fin p → ℤ),
      phaseScaledVar p (fun i => -y i) = phaseScaledVar p y ∧
      phaseVarBilinear p x (fun i => -y i) = -phaseVarBilinear p x y ∧
      let N_x : ℤ := ∑ i : Fin p, x i
      let N_y : ℤ := ∑ i : Fin p, y i
      let V_x : ℤ := phaseScaledVar p x
      let V_y : ℤ := phaseScaledVar p y
      let B : ℤ := phaseVarBilinear p x y
      N_x ^ 2 * phaseScaledVar p (fun i => x i - y i) - (N_x - N_y) ^ 2 * V_x =
        N_x ^ 2 * (V_y - 2 * B) + N_y * (2 * N_x - N_y) * V_x) := by
  have hadd_id : ∀ (p : ℕ) (x z : Fin p → ℤ),
      let N_x : ℤ := ∑ i : Fin p, x i
      let N_z : ℤ := ∑ i : Fin p, z i
      let V_x : ℤ := phaseScaledVar p x
      let V_z : ℤ := phaseScaledVar p z
      let B : ℤ := phaseVarBilinear p x z
      N_x ^ 2 * phaseScaledVar p (fun i => x i + z i) - (N_x + N_z) ^ 2 * V_x =
        N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x := by
    intro p x z N_x N_z V_x V_z B
    rw [twin_threeStage_phaseUpdate_bilinearVariance_and_secantAttribution.1 p x z]
    change N_x ^ 2 * (V_x + V_z + 2 * B) - (N_x + N_z) ^ 2 * V_x =
      N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x
    ring
  refine ⟨hadd_id, fun p x z => ?_, fun p x y => ?_⟩
  · intro N_x N_z V_x V_z B hNx hNxz
    have hNxq : (0 : ℚ) < (N_x : ℚ) := by exact_mod_cast hNx
    have hNxzq : (0 : ℚ) < (N_x : ℚ) + (N_z : ℚ) := by exact_mod_cast hNxz
    have hden : (0 : ℚ) < ((N_x + N_z : ℚ) ^ 2) * (N_x : ℚ) ^ 2 := mul_pos (sq_pos_of_pos hNxzq) (sq_pos_of_pos hNxq)
    have hnum_eq : ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
        (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) =
        ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) := by
      have hidq : ((N_x ^ 2 * phaseScaledVar p (fun i => x i + z i) - (N_x + N_z) ^ 2 * V_x : ℤ) : ℚ) =
          ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) := by exact_mod_cast hadd_id p x z
      rw [← hidq]; push_cast; field_simp [ne_of_gt hNxzq, ne_of_gt hNxq]
    constructor
    · constructor
      · intro h; have hZ : (0 : ℤ) < N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x := by exact_mod_cast (hnum_eq ▸ mul_pos h hden)
        linarith
      · intro h
        have hmul : (0 : ℚ) < ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 - (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) := by
          rw [hnum_eq]; exact_mod_cast (show (0 : ℤ) < N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x by linarith)
        exact lt_of_not_ge fun hle => not_le_of_gt hmul (mul_nonpos_of_nonpos_of_nonneg hle hden.le)
    · constructor
      · intro h; have hZ : N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x ≤ 0 := by exact_mod_cast (hnum_eq ▸ mul_nonpos_of_nonpos_of_nonneg h hden.le)
        linarith
      · intro h
        have hmul : ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 - (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) ≤ 0 := by
          rw [hnum_eq]; exact_mod_cast (show N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x ≤ 0 by linarith)
        exact le_of_not_gt fun hgt => not_lt_of_ge hmul (mul_pos hgt hden)
  · have hVneg : phaseScaledVar p (fun i => -y i) = phaseScaledVar p y := by
      simp only [phaseScaledVar, neg_sq, Finset.sum_neg_distrib]
    have hBneg : phaseVarBilinear p x (fun i => -y i) = -phaseVarBilinear p x y := by
      simp only [phaseVarBilinear, mul_neg, Finset.sum_neg_distrib]; ring
    refine ⟨hVneg, hBneg, ?_⟩
    have hsub := hadd_id p x (fun i => -y i); dsimp only at hsub
    have hsum_neg : ∑ i : Fin p, (-y i) = -∑ i : Fin p, y i := by simp only [Finset.sum_neg_distrib]
    have heq : (fun i : Fin p => x i + -y i) = (fun i : Fin p => x i - y i) := funext fun _ => by ring
    rw [heq, hsum_neg, hVneg, hBneg] at hsub; linarith

-- ============================================================================
-- SECTION 3: DISJOINT BILATERAL CHANNELS `W_b` & ZERO TWIN-PRIME MASS LAW
-- ============================================================================

/-- Paired-endpoint LPF ownership channel `W_b = {a ∈ S | min(LPF(a), LPF(a + 2)) = b}`. -/
def bilateralChannel (S : Finset ℕ) (b : ℕ) : Finset ℕ := S.filter (fun a => bilateralMinLPF a = b)

/-- Residual `Through13` channel `{a ∈ S | 13 < min(LPF(a), LPF(a + 2))}`. -/
def through13Channel (S : Finset ℕ) : Finset ℕ := S.filter (fun a => 13 < bilateralMinLPF a)

private lemma odd_bilateralMinLPF_classification {a : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) :
    Nat.Prime (bilateralMinLPF a) ∧ 3 ≤ bilateralMinLPF a ∧
      (bilateralMinLPF a ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 13 < bilateralMinLPF a) := by
  have hp1 := Nat.minFac_prime (by linarith : a ≠ 1)
  have hp2 := Nat.minFac_prime (by linarith : a + 2 ≠ 1)
  have hodd1 : a.minFac ≠ 2 := fun h => by have := Nat.dvd_iff_mod_eq_zero.mp (h ▸ Nat.minFac_dvd a); linarith
  have hodd2 : (a + 2).minFac ≠ 2 := fun h => by
    have hmod := Nat.dvd_iff_mod_eq_zero.mp (h ▸ Nat.minFac_dvd (a + 2))
    rw [Nat.add_mod_right] at hmod; linarith
  have hprime_b : Nat.Prime (bilateralMinLPF a) := by
    unfold bilateralMinLPF; rcases le_total a.minFac (a + 2).minFac with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]
  have hb_ne2 : bilateralMinLPF a ≠ 2 := by
    unfold bilateralMinLPF; rcases le_total a.minFac (a + 2).minFac with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> assumption
  have hge3 : 3 ≤ bilateralMinLPF a := le_min
    (Nat.succ_le_of_lt (lt_of_le_of_ne hp1.two_le hodd1.symm))
    (Nat.succ_le_of_lt (lt_of_le_of_ne hp2.two_le hodd2.symm))
  refine ⟨hprime_b, hge3, ?_⟩
  rcases le_or_gt (bilateralMinLPF a) 13 with hle | hgt
  · left; set b := bilateralMinLPF a
    have hnot2 : ¬ 2 ∣ b := fun hd => by rcases hprime_b.eq_one_or_self_of_dvd 2 hd with h | h <;> [norm_num at h; exact hb_ne2 h.symm]
    have hb_odd : b % 2 = 1 := by
      have hlt2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
      by_cases h0 : b % 2 = 0
      · exact False.elim (hnot2 ⟨b / 2, by linarith [Nat.div_add_mod b 2]⟩)
      · have hpos : 1 ≤ b % 2 := Nat.pos_of_ne_zero h0; linarith
    have hdm : 2 * (b / 2) + 1 = b := by linarith [Nat.div_add_mod b 2, hb_odd]
    have hne9 : b ≠ 9 := fun h9 => by
      have hpr9 : Nat.Prime 9 := h9 ▸ hprime_b
      rcases hpr9.eq_one_or_self_of_dvd 3 ⟨3, by norm_num⟩ with h1 | h1 <;> norm_num at h1
    have hk1 : 1 ≤ b / 2 := by linarith
    have hk6 : b / 2 ≤ 6 := by linarith
    rcases eq_or_lt_of_le hk1 with k1 | hk2; · simp [show b = 3 by linarith]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with k2 | hk3; · simp [show b = 5 by linarith]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with k3 | hk4; · simp [show b = 7 by linarith]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with k4 | hk5; · exact False.elim (hne9 (by linarith))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk5) with k5 | hk6'; · simp [show b = 11 by linarith]
    simp [show b = 13 by linarith]
  · exact Or.inr hgt

/-- **Disjoint Bilateral Channels `W_b`, Exact Additivity & Zero Twin-Prime Mass Law (`R23.3`).** -/
theorem twin_bilateral_lpf_channelPartition_and_zeroTwinMass_law :
    (∀ (S : Finset ℕ) (b₁ b₂ : ℕ), b₁ ≠ b₂ →
      Disjoint (bilateralChannel S b₁) (bilateralChannel S b₂)) ∧
    (∀ (S : Finset ℕ) (b : ℕ), b ≤ 13 →
      Disjoint (bilateralChannel S b) (through13Channel S)) ∧
    (∀ (S : Finset ℕ), (∀ a ∈ S, a % 2 = 1 ∧ 3 ≤ a) →
      S = bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪
        bilateralChannel S 11 ∪ bilateralChannel S 13 ∪ through13Channel S ∧
      (∀ w : ℕ → ℤ,
        ∑ a ∈ S, w a =
          (∑ a ∈ bilateralChannel S 3, w a) + (∑ a ∈ bilateralChannel S 5, w a) +
          (∑ a ∈ bilateralChannel S 7, w a) + (∑ a ∈ bilateralChannel S 11, w a) +
          (∑ a ∈ bilateralChannel S 13, w a) + (∑ a ∈ through13Channel S, w a)) ∧
      (S.card =
        (bilateralChannel S 3).card + (bilateralChannel S 5).card +
        (bilateralChannel S 7).card + (bilateralChannel S 11).card +
        (bilateralChannel S 13).card + (through13Channel S).card)) ∧
    (∀ (S : Finset ℕ) (b : ℕ), (∀ a ∈ S, b < a) →
      (bilateralChannel S b).filter (fun a => Nat.Prime a ∧ Nat.Prime (a + 2)) = ∅ ∧
      ((bilateralChannel S b).filter (fun a => Nat.Prime a ∧ Nat.Prime (a + 2))).card = 0 ∧
      recipSqMassFloor ((bilateralChannel S b).filter (fun a => Nat.Prime a ∧ Nat.Prime (a + 2))) = 0) ∧
    (∀ (p : ℕ) (x : Fin p → ℕ) (hp : 1 ≤ p),
      let s : ℕ := ∑ i : Fin p, x i
      let V : ℕ := p * (∑ i : Fin p, x i ^ 2) - s ^ 2
      let L : ℕ := x ⟨0, hp⟩
      (ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p : ℤ) - (L : ℤ) ≤ 0) := by
  have hdisj_b : ∀ (S : Finset ℕ) (b₁ b₂ : ℕ), b₁ ≠ b₂ →
      Disjoint (bilateralChannel S b₁) (bilateralChannel S b₂) := fun S b₁ b₂ hne =>
    Finset.disjoint_left.mpr fun a h1 h2 => by simp only [bilateralChannel, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hdisj_t : ∀ (S : Finset ℕ) (b : ℕ), b ≤ 13 →
      Disjoint (bilateralChannel S b) (through13Channel S) := fun S b hb =>
    Finset.disjoint_left.mpr fun a h1 h2 => by simp only [bilateralChannel, through13Channel, Finset.mem_filter] at h1 h2; linarith
  refine ⟨hdisj_b, hdisj_t, fun S hS => ?_, fun S b hb => ?_, fun p x hp => ?_⟩
  · have hcov : S = bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪
        bilateralChannel S 11 ∪ bilateralChannel S 13 ∪ through13Channel S := by
      ext a; simp only [bilateralChannel, through13Channel, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        rcases (odd_bilateralMinLPF_classification (hS a ha).1 (hS a ha).2).2.2 with hmem | hgt
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨ha, h⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, h⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, h⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨ha, h⟩))
          · exact Or.inl (Or.inr ⟨ha, h⟩)
        · exact Or.inr ⟨ha, hgt⟩
      · rintro (((((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    have hsum : ∀ w : ℕ → ℤ, ∑ a ∈ S, w a = (∑ a ∈ bilateralChannel S 3, w a) + (∑ a ∈ bilateralChannel S 5, w a) +
        (∑ a ∈ bilateralChannel S 7, w a) + (∑ a ∈ bilateralChannel S 11, w a) +
        (∑ a ∈ bilateralChannel S 13, w a) + (∑ a ∈ through13Channel S, w a) := fun w => by
      have hd35 := hdisj_b S 3 5 (by norm_num)
      have hd7 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5) (bilateralChannel S 7) := by simp only [Finset.disjoint_union_left]; exact ⟨hdisj_b S 3 7 (by norm_num), hdisj_b S 5 7 (by norm_num)⟩
      have hd11 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7) (bilateralChannel S 11) := by simp only [Finset.disjoint_union_left]; exact ⟨⟨hdisj_b S 3 11 (by norm_num), hdisj_b S 5 11 (by norm_num)⟩, hdisj_b S 7 11 (by norm_num)⟩
      have hd13 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪ bilateralChannel S 11) (bilateralChannel S 13) := by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hdisj_b S 3 13 (by norm_num), hdisj_b S 5 13 (by norm_num)⟩, hdisj_b S 7 13 (by norm_num)⟩, hdisj_b S 11 13 (by norm_num)⟩
      have hdt : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪ bilateralChannel S 11 ∪ bilateralChannel S 13) (through13Channel S) := by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨hdisj_t S 3 (by norm_num), hdisj_t S 5 (by norm_num)⟩, hdisj_t S 7 (by norm_num)⟩, hdisj_t S 11 (by norm_num)⟩, hdisj_t S 13 (by norm_num)⟩
      conv_lhs => rw [hcov]
      rw [Finset.sum_union hdt, Finset.sum_union hd13, Finset.sum_union hd11, Finset.sum_union hd7, Finset.sum_union hd35]
    have hcard : S.card = (bilateralChannel S 3).card + (bilateralChannel S 5).card + (bilateralChannel S 7).card + (bilateralChannel S 11).card + (bilateralChannel S 13).card + (through13Channel S).card := by
      have hz := hsum (fun _ => 1); simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hz; exact_mod_cast hz
    exact ⟨hcov, hsum, hcard⟩
  · have hemp : (bilateralChannel S b).filter (fun a => Nat.Prime a ∧ Nat.Prime (a + 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a ha; simp only [bilateralChannel, Finset.mem_filter] at ha
      have hba : b < a := hb a ha.1; rintro ⟨hpa, hpa2⟩; unfold bilateralMinLPF at ha
      rcases le_total a.minFac (a + 2).minFac with hle | hle
      · rw [min_eq_left hle] at ha; have hmf := (hpa.eq_one_or_self_of_dvd a.minFac (Nat.minFac_dvd a)).resolve_left (Nat.minFac_prime hpa.ne_one).ne_one; linarith
      · rw [min_eq_right hle] at ha; have hmf := (hpa2.eq_one_or_self_of_dvd (a + 2).minFac (Nat.minFac_dvd (a + 2))).resolve_left (Nat.minFac_prime hpa2.ne_one).ne_one; linarith
    refine ⟨hemp, by rw [hemp, Finset.card_empty], by unfold recipSqMassFloor; rw [hemp, Finset.sum_empty]⟩
  · intro s V L
    have hfl : (ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p : ℤ) ≤ (L : ℤ) := by
      exact_mod_cast (twin_sharp_integer_cauchySchwarz_phaseFloor_and_strictSurplus_iff.1 p x hp).2.2 ⟨0, hp⟩
    linarith

-- ============================================================================
-- SECTION 4: THIRD-CONDUCTOR STRIDE PERMUTATION `i ↦ i * u` & BATCH 23 WITNESSES
-- ============================================================================

/-- Canonical bijection `ZMod p ≃ Fin p` for `p ≠ 0`. -/
def zmodFinEquiv (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun i := ⟨i.val, i.val_lt⟩
  invFun j := (j.val : ZMod p)
  left_inv i := ZMod.natCast_zmod_val i
  right_inv j := Fin.ext (by change (j.val : ZMod p).val = j.val; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt])

/-- Phase-scaled variance over `ZMod p`. -/
def phaseScaledVarZMod (p : ℕ) [NeZero p] (x : ZMod p → ℤ) : ℤ :=
  (p : ℤ) * (∑ i : ZMod p, x i ^ 2) - (∑ i : ZMod p, x i) ^ 2

/-- Bilinear variance cross-form over `ZMod p`. -/
def phaseVarBilinearZMod (p : ℕ) [NeZero p] (x z : ZMod p → ℤ) : ℤ :=
  (p : ℤ) * (∑ i : ZMod p, x i * z i) - (∑ i : ZMod p, x i) * (∑ i : ZMod p, z i)

/-- Invertible stride-alignment permutation `i ↦ i * (b : ZMod p)` on `ZMod p`, fixing `0`. -/
def stridePermOfUnit {p : ℕ} (b : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun i := i * (b : ZMod p)
  invFun i := i * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)
  left_inv i := by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one]
  right_inv i := by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one]

/-- **Batch 23 Third-Conductor Stride-Alignment Permutation, Increment Law & Witnesses (`R23.4`).** -/
theorem twin_thirdConductor_stridePermutation_varianceUpdate_and_batch23Witnesses :
    (∀ (p : ℕ) [NeZero p] (x z : Fin p → ℤ),
      phaseScaledVarZMod p (fun i => x (zmodFinEquiv p i)) = phaseScaledVar p x ∧
      phaseVarBilinearZMod p (fun i => x (zmodFinEquiv p i)) (fun i => z (zmodFinEquiv p i)) =
        phaseVarBilinear p x z) ∧
    (∀ (p : ℕ) [NeZero p] (s₁ s₀ : ZMod p), IsUnit s₁ → IsUnit s₀ →
      ∃ v₀ : ZMod p, s₀ * v₀ = 1 ∧ IsUnit (s₁ * v₀)) ∧
    (∀ (p : ℕ) [NeZero p] (u : ZMod p), IsUnit u →
      ∃ σ : Equiv.Perm (ZMod p), (∀ i, σ i = i * u) ∧ σ 0 = 0 ∧
        ∀ (x : ZMod p → ℤ),
          (∑ i : ZMod p, x (σ i)) = ∑ i : ZMod p, x i ∧
          phaseScaledVarZMod p (fun i => x (σ i)) = phaseScaledVarZMod p x) ∧
    (∀ (p : ℕ) [NeZero p] (σ : Equiv.Perm (ZMod p)) (x_old x_new z : ZMod p → ℤ)
      (floor_old floor_new L_old L_new : ℤ),
      σ 0 = 0 → (∀ i : ZMod p, z i = x_new i - x_old (σ i)) → (∀ i : ZMod p, 0 ≤ z i) →
      x_new 0 = x_old 0 + z 0 ∧
      ((floor_new - L_new) - (floor_old - L_old) = (floor_new - floor_old) - (L_new - L_old)) ∧
      phaseScaledVarZMod p x_new = phaseScaledVarZMod p x_old + phaseScaledVarZMod p z +
        2 * phaseVarBilinearZMod p (fun i => x_old (σ i)) z) ∧
    ((115096 : ℕ) = 57787 + 57309 ∧ (237789 : ℤ) - 246858 = -9069 ∧
     (3210946544 : ℤ) + 162878470 + 1439375158 = 4813200172 ∧ (61845 : ℤ) - 62362 = -517 ∧
     ((61845 + 20063 : ℤ) - (62362 + 19770)) - ((61845 : ℤ) - 62362) = 20063 - 19770 ∧
     ((61845 + 20010 : ℤ) - (62362 + 20166)) - ((61845 : ℤ) - 62362) = 20010 - 20166) := by
  refine ⟨fun p _ x z => ⟨by unfold phaseScaledVarZMod phaseScaledVar; rw [Equiv.sum_comp (zmodFinEquiv p) (fun j => x j ^ 2), Equiv.sum_comp (zmodFinEquiv p) x],
      by unfold phaseVarBilinearZMod phaseVarBilinear; rw [Equiv.sum_comp (zmodFinEquiv p) (fun j => x j * z j), Equiv.sum_comp (zmodFinEquiv p) x, Equiv.sum_comp (zmodFinEquiv p) z]⟩,
    fun p _ s₁ s₀ hs₁ hs₀ => ?_, fun p _ u hu => ?_,
    fun p _ σ x_old x_new z floor_old floor_new L_old L_new hσ0 hz_def _ => ?_, by norm_num⟩
  · rcases hs₁ with ⟨b₁, hb₁⟩; rcases hs₀ with ⟨b₀, hb₀⟩
    refine ⟨b₀.inv, by rw [← hb₀]; exact b₀.val_inv, ⟨⟨s₁ * b₀.inv, b₀.val * b₁.inv, ?_, ?_⟩, rfl⟩⟩
    · rw [← hb₁]; change (b₁.val * b₀.inv) * (b₀.val * b₁.inv) = 1
      calc (b₁.val * b₀.inv) * (b₀.val * b₁.inv) = (b₁.val * b₁.inv) * (b₀.inv * b₀.val) := by ring
        _ = 1 := by rw [b₁.val_inv, b₀.inv_val, mul_one]
    · rw [← hb₁]; change (b₀.val * b₁.inv) * (b₁.val * b₀.inv) = 1
      calc (b₀.val * b₁.inv) * (b₁.val * b₀.inv) = (b₀.val * b₀.inv) * (b₁.inv * b₁.val) := by ring
        _ = 1 := by rw [b₀.val_inv, b₁.inv_val, mul_one]
  · rcases hu with ⟨b, hb⟩
    refine ⟨stridePermOfUnit b, fun i => by dsimp only [stridePermOfUnit]; rw [← hb]; rfl,
      by dsimp only [stridePermOfUnit]; exact zero_mul _, fun x => ⟨Equiv.sum_comp (stridePermOfUnit b) x,
        by unfold phaseScaledVarZMod; rw [Equiv.sum_comp (stridePermOfUnit b) (fun i => x i ^ 2), Equiv.sum_comp (stridePermOfUnit b) x]⟩⟩
  · have hx_new : x_new = fun i => x_old (σ i) + z i := funext fun i => by linarith [hz_def i]
    have hV_perm : phaseScaledVarZMod p (fun i => x_old (σ i)) = phaseScaledVarZMod p x_old := by
      unfold phaseScaledVarZMod; rw [Equiv.sum_comp σ (fun i => x_old i ^ 2), Equiv.sum_comp σ x_old]
    have hV_add : phaseScaledVarZMod p x_new = phaseScaledVarZMod p (fun i => x_old (σ i)) +
        phaseScaledVarZMod p z + 2 * phaseVarBilinearZMod p (fun i => x_old (σ i)) z := by
      rw [hx_new]; simp only [phaseScaledVarZMod, phaseVarBilinearZMod]
      have hsq : ∑ i : ZMod p, (x_old (σ i) + z i) ^ 2 = (∑ i : ZMod p, x_old (σ i) ^ 2) +
          (∑ i : ZMod p, z i ^ 2) + 2 * (∑ i : ZMod p, x_old (σ i) * z i) := by
        simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hsq, Finset.sum_add_distrib]; ring
    rw [hV_perm] at hV_add; exact ⟨by have := hz_def 0; rw [hσ0] at this; linarith, by ring, hV_add⟩

-- ============================================================================
-- SECTION 5: SUB-SQUARE QUARANTINE (`#064`) & WAVE-GRID STRIDE LIFT (`#010`/`#013`/`#070`)
-- ============================================================================

/-- True twin-prime candidates inside `roughPairCarrier P q h`: `⌊√(a+2)⌋ < bilateralMinLPF a`. -/
def twinPrimeCandidateCarrier (P : ℕ → Prop) [DecidablePred P] (q h : ℕ) : Finset ℕ :=
  (roughPairCarrier P q h).filter (fun a => Nat.sqrt (a + 2) < bilateralMinLPF a)

/-- Active-square-cutoff composites inside `roughPairCarrier P q h`: `q ≤ bilateralMinLPF a ≤ ⌊√(a+2)⌋`. -/
def activeSquareCompositeCarrier (P : ℕ → Prop) [DecidablePred P] (q h : ℕ) : Finset ℕ :=
  (roughPairCarrier P q h).filter (fun a => q ≤ bilateralMinLPF a ∧ bilateralMinLPF a ≤ Nat.sqrt (a + 2))

/-- Chiral `W⁺` lane (`χ_4(a) = 1`) via `#064` `decodeFTDMSample A a`. -/
def chiralPlusLane (A : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun a => (decodeFTDMSample A a).chi4 = 1)

/-- Chiral `W⁻` lane (`χ_4(a) = -1`) via `#064` `decodeFTDMSample A a`. -/
def chiralMinusLane (A : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun a => (decodeFTDMSample A a).chi4 = -1)

private lemma minFac_mem_activeChannels {A x hi : ℕ} (hx : 2 ≤ x) (hx_le : x ≤ hi) (hnp : ¬ Nat.Prime x) :
    x.minFac ∈ (buildFTDMLocalWindowSet A 2 hi (by norm_num)).activeChannels := by
  have hmk := mkFTDMLocalWindowSet A (lo := 2) (hi := hi) (by norm_num)
  have hpr := Nat.minFac_prime (by linarith : x ≠ 1)
  have hsq : x.minFac * x.minFac ≤ x := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < x) hnp
  rw [hmk.2.1, Finset.mem_filter, Finset.mem_Icc, NaturalNumbers.isqrtExec_eq_sqrt]
  exact ⟨⟨hpr.two_le, Nat.le_sqrt.mpr (hsq.trans hx_le)⟩, hpr⟩

/-- **Explicit Sub-Square (`[q^2, h * q^3)`) Quarantine Beneath `#064` Square Cutoff (`R23.5a`).** -/
theorem twin_subSquare_roughPairCarrier_squareCutoff_quarantine_and_partition
    (P : ℕ → Prop) [DecidablePred P] (A q h : ℕ) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    let L_main := buildFTDMLocalWindowSet A 2 (h * q ^ 3) (by norm_num)
    let L_ext := buildFTDMLocalWindowSet A 2 (h * q ^ 3 + 1) (by norm_num)
    q ≤ NaturalNumbers.isqrtExec (h * q ^ 3) ∧
    (Nat.Prime q → q ∈ L_main.activeChannels) ∧
    roughPairCarrier P q h ⊆ L_main.carrier ∧
    Disjoint (twinPrimeCandidateCarrier P q h) (activeSquareCompositeCarrier P q h) ∧
    roughPairCarrier P q h = twinPrimeCandidateCarrier P q h ∪ activeSquareCompositeCarrier P q h ∧
    (roughPairCarrier P q h).card =
      (twinPrimeCandidateCarrier P q h).card + (activeSquareCompositeCarrier P q h).card ∧
    (∀ a ∈ roughPairCarrier P q h,
      (a ∈ twinPrimeCandidateCarrier P q h ↔ Nat.Prime a ∧ Nat.Prime (a + 2)) ∧
      (a ∈ activeSquareCompositeCarrier P q h ↔ ¬ (Nat.Prime a ∧ Nat.Prime (a + 2)))) ∧
    (∀ a ∈ activeSquareCompositeCarrier P q h,
      q ≤ bilateralMinLPF a ∧ bilateralMinLPF a ≤ Nat.sqrt (a + 2) ∧
      Nat.Prime (bilateralMinLPF a) ∧
      bilateralMinLPF a ∈ L_ext.activeChannels ∧
      ((a + 2 ≤ h * q ^ 3 ∨ ¬ Nat.Prime a) → bilateralMinLPF a ∈ L_main.activeChannels) ∧
      (¬ Nat.Prime a → (decodeFTDMSample A a).lpfDivisor ∈ L_main.activeChannels) ∧
      (a + 2 ≤ h * q ^ 3 → ¬ Nat.Prime (a + 2) →
        (decodeFTDMSample A (a + 2)).lpfDivisor ∈ L_main.activeChannels)) := by
  dsimp only
  set L_main := buildFTDMLocalWindowSet A 2 (h * q ^ 3) (by norm_num)
  set L_ext := buildFTDMLocalWindowSet A 2 (h * q ^ 3 + 1) (by norm_num)
  have hmk_main := mkFTDMLocalWindowSet A (lo := 2) (hi := h * q ^ 3) (by norm_num)
  have hmk_ext := mkFTDMLocalWindowSet A (lo := 2) (hi := h * q ^ 3 + 1) (by norm_num)
  have hq2_4 : 4 ≤ q ^ 2 := by
    calc 4 = 2 * 2 := by norm_num
      _ ≤ q * q := Nat.mul_le_mul hq hq
      _ = q ^ 2 := (sq q).symm
  have hq3_ge : q * q ≤ h * q ^ 3 := by
    have hq3 : q * q ≤ q ^ 3 := by
      calc q * q ≤ q * (q * q) := Nat.mul_le_mul_left q (by nlinarith)
        _ = q ^ 3 := by ring
    exact hq3.trans (Nat.le_mul_of_pos_left (q ^ 3) hh)
  have hq_sqrt : q ≤ NaturalNumbers.isqrtExec (h * q ^ 3) := by rw [NaturalNumbers.isqrtExec_eq_sqrt]; exact Nat.le_sqrt.mpr hq3_ge
  have hdisj : Disjoint (twinPrimeCandidateCarrier P q h) (activeSquareCompositeCarrier P q h) :=
    Finset.disjoint_filter.mpr fun _ _ h1 ⟨_, h2⟩ => not_le_of_gt h1 h2
  have hunion : roughPairCarrier P q h = twinPrimeCandidateCarrier P q h ∪ activeSquareCompositeCarrier P q h := by
    ext a; simp only [twinPrimeCandidateCarrier, activeSquareCompositeCarrier, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ha => (lt_or_ge (Nat.sqrt (a + 2)) (bilateralMinLPF a)).elim
      (fun hlt => Or.inl ⟨ha, hlt⟩) (fun hle => Or.inr ⟨ha, (Finset.mem_filter.mp ha).2.2, hle⟩), fun h => h.elim And.left And.left⟩
  have hchar : ∀ a : ℕ, 3 ≤ a → (Nat.sqrt (a + 2) < bilateralMinLPF a ↔ Nat.Prime a ∧ Nat.Prime (a + 2)) := fun a ha3 => by
    constructor
    · intro hlt
      have hnp1 : Nat.Prime a := by
        by_contra hnp
        have hsq : a.minFac * a.minFac ≤ a := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < a) hnp
        exact not_le_of_gt (lt_of_lt_of_le hlt (min_le_left _ _)) (Nat.le_sqrt.mpr (by linarith))
      have hnp2 : Nat.Prime (a + 2) := by
        by_contra hnp2
        have hsq : (a + 2).minFac * (a + 2).minFac ≤ a + 2 := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < a + 2) hnp2
        exact not_le_of_gt (lt_of_lt_of_le hlt (min_le_right _ _)) (Nat.le_sqrt.mpr hsq)
      exact ⟨hnp1, hnp2⟩
    · rintro ⟨hpa, hpa2⟩
      have hm1 : a.minFac = a := (hpa.eq_one_or_self_of_dvd _ (Nat.minFac_dvd a)).resolve_left (Nat.minFac_prime hpa.ne_one).ne_one
      have hm2 : (a + 2).minFac = a + 2 := (hpa2.eq_one_or_self_of_dvd _ (Nat.minFac_dvd (a + 2))).resolve_left (Nat.minFac_prime hpa2.ne_one).ne_one
      have hmin : bilateralMinLPF a = a := by unfold bilateralMinLPF; rw [hm1, hm2]; exact min_eq_left (by linarith)
      rw [hmin]; exact nat_sqrt_lt_iff_sq_gt.mpr (by rw [sq]; nlinarith)
  refine ⟨hq_sqrt, fun hqp => by rw [hmk_main.2.1, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hq, hq_sqrt⟩, hqp⟩,
    fun a ha => by obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1; rw [hmk_main.1, Finset.mem_Icc]; exact ⟨by linarith, Nat.le_of_lt hhi⟩,
    hdisj, hunion, by conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hdisj, fun a ha => ?_, fun a ha => ?_⟩
  · have ha3 : 3 ≤ a := by linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1]
    simp only [twinPrimeCandidateCarrier, activeSquareCompositeCarrier, Finset.mem_filter, ha, (Finset.mem_filter.mp ha).2.2, true_and]
    exact ⟨hchar a ha3, by rw [← hchar a ha3]; exact not_lt.symm⟩
  · obtain ⟨ha_r, hq_le, hle_sqrt⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha_r).1
    have ha2 : 2 ≤ a := by linarith
    have hpr_b : Nat.Prime (bilateralMinLPF a) := by
      have hp1 := Nat.minFac_prime (by linarith : a ≠ 1); have hp2 := Nat.minFac_prime (by linarith : a + 2 ≠ 1)
      unfold bilateralMinLPF; rcases le_total a.minFac (a + 2).minFac with hle | hle <;> [rwa [min_eq_left hle]; rwa [min_eq_right hle]]
    refine ⟨hq_le, hle_sqrt, hpr_b, ?_, fun hcond => ?_, fun hnp => ?_, fun ha2_le hnp2 => ?_⟩
    · rw [hmk_ext.2.1, Finset.mem_filter, Finset.mem_Icc, NaturalNumbers.isqrtExec_eq_sqrt]
      exact ⟨⟨hpr_b.two_le, hle_sqrt.trans (Nat.sqrt_le_sqrt (by linarith))⟩, hpr_b⟩
    · rw [hmk_main.2.1, Finset.mem_filter, Finset.mem_Icc, NaturalNumbers.isqrtExec_eq_sqrt]
      refine ⟨⟨hpr_b.two_le, ?_⟩, hpr_b⟩
      rcases hcond with ha2_le | hnp
      · exact hle_sqrt.trans (Nat.sqrt_le_sqrt ha2_le)
      · have hsq : a.minFac * a.minFac ≤ a := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < a) hnp
        exact le_trans (min_le_left _ _) (Nat.le_sqrt.mpr (hsq.trans (Nat.le_of_lt ha_hi)))
    · have hy1 : (decodeFTDMSample A a).lpfDivisor = a.minFac := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div ha2).1
      rw [hy1]; exact minFac_mem_activeChannels ha2 (Nat.le_of_lt ha_hi) hnp
    · have hy2 : (decodeFTDMSample A (a + 2)).lpfDivisor = (a + 2).minFac := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div (by linarith : 2 ≤ a + 2)).1
      rw [hy2]; exact minFac_mem_activeChannels (by linarith) ha2_le hnp2

private lemma sum_wave_range_eq_zmod (p : ℕ) [NeZero p] (g : ZMod p → ℤ) :
    (∑ r ∈ Finset.range p, g ((r : ℕ) : ZMod p)) = ∑ i : ZMod p, g i := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ heq; have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁), Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at hv
  · intro i _; exact ⟨i.val, Finset.mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩

/-- **Wave-Grid Lift (`#010`/`#013`/`#070`/`#064`) of Stride Permutations, `phaseScaledVarZMod`,
    `bilateralMinLPF`, and Chiral `W^±` Lanes (`R23.5b`).** -/
theorem twin_stridePerm_waveShearCarry_pairedAddress_and_chiralSample_bridge :
    (∀ (p : ℕ) [NeZero p] (A : ℕ) (hA : 1 ≤ A) (n : ℕ), 1 ≤ p →
      let c := toGridCoord A hA n
      ∃ W : WaveShearQuotientWitness,
        W.A = A ∧ W.d = p ∧ W.cardinal = n ∧ W.t_wave = c.t_wave ∧ W.r_slot = c.r_slot ∧
        A * W.t_wave + W.r_slot = p * W.u_cof + W.rem ∧ ((W.rem : ℕ) : ZMod p) = (n : ZMod p)) ∧
    (∀ (p : ℕ) [NeZero p] (b : (ZMod p)ˣ) (t_d u_d t_u : ℕ), 1 ≤ p →
      let u_Q : ℕ := (b : ZMod p).val
      let d : ℕ := p * t_d + u_d
      let u : ℕ := p * t_u + u_Q
      let q_carry : ℕ := p * t_d * t_u + t_d * u_Q + u_d * t_u + (u_d * u_Q) / p
      let rem : ℕ := (u_d * u_Q) % p
      Topologies.ModularTopologies.qrEncode (d * u) p = (q_carry, rem) ∧
      p * q_carry + rem = d * u ∧ ((rem : ℕ) : ZMod p) = stridePermOfUnit b (d : ZMod p)) ∧
    (∀ (p : ℕ) [NeZero p] (hp : 1 ≤ p) (t_wave : ℕ) (b : (ZMod p)ˣ) (x z : ZMod p → ℤ),
      let σ := stridePermOfUnit b
      (∑ r ∈ Finset.range p, x (((toGridCoord p hp (p * t_wave + r)).r_slot : ℕ) : ZMod p)) = ∑ i : ZMod p, x i ∧
      ((p : ℤ) * ∑ r ∈ Finset.range p, x (σ ((p * t_wave + r : ℕ) : ZMod p)) ^ 2 -
        (∑ r ∈ Finset.range p, x (σ ((p * t_wave + r : ℕ) : ZMod p))) ^ 2) = phaseScaledVarZMod p x ∧
      ((p : ℤ) * ∑ r ∈ Finset.range p, x (((p * t_wave + r : ℕ) : ZMod p)) * z (((p * t_wave + r : ℕ) : ZMod p)) -
        (∑ r ∈ Finset.range p, x (((p * t_wave + r : ℕ) : ZMod p))) *
        (∑ r ∈ Finset.range p, z (((p * t_wave + r : ℕ) : ZMod p)))) = phaseVarBilinearZMod p x z) ∧
    (∀ (A W a : ℕ), 1 ≤ A → 1 ≤ W → 2 ≤ a →
      let addr := mkPairedWaveShearAddress A W (a + 1) 1
      let s_lo := decodeFTDMSample A a
      let s_hi := decodeFTDMSample A (a + 2)
      Topologies.ModularTopologies.qrDecode W addr.lowerQR = a ∧
      Topologies.ModularTopologies.qrDecode W addr.upperQR = a + 2 ∧
      A * s_lo.waveQuot + s_lo.waveSlot = a ∧ A * s_hi.waveQuot + s_hi.waveSlot = a + 2 ∧
      bilateralMinLPF a = min s_lo.lpfDivisor s_hi.lpfDivisor ∧
      (a % 2 = 1 → s_lo.chi4 + s_hi.chi4 = 0 ∧ s_lo.chi4 * s_hi.chi4 = -1)) ∧
    (∀ (A : ℕ) (S : Finset ℕ), (∀ a ∈ S, a % 2 = 1) →
      Disjoint (chiralPlusLane A S) (chiralMinusLane A S) ∧
      S = chiralPlusLane A S ∪ chiralMinusLane A S ∧
      S.card = (chiralPlusLane A S).card + (chiralMinusLane A S).card ∧
      ∑ a ∈ S, (decodeFTDMSample A a).chi4 = ((chiralPlusLane A S).card : ℤ) - ((chiralMinusLane A S).card : ℤ)) := by
  have hp0 : ∀ (p : ℕ) [NeZero p], (p : ZMod p) = 0 := fun p _ => (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
  refine ⟨fun p _ A hA n hp => ?_, fun p _ b t_d u_d t_u hp => ?_,
    fun p _ hp t_wave b x z => ?_, fun A W a hA hW ha2 => ?_, fun A S hS_odd => ?_⟩
  · obtain ⟨W, hWA, hWd, hWc, _⟩ := mkWaveShearQuotientWitness A hA p hp n
    have hrem : ((W.rem : ℕ) : ZMod p) = (n : ZMod p) := by
      have hdm : p * W.u_cof + W.rem = n := by rw [← hWd]; exact W.h_grid_eq.symm.trans hWc
      have hcast := congrArg (fun m : ℕ => (m : ZMod p)) hdm
      push_cast at hcast; rw [hp0 p, zero_mul, zero_add] at hcast; exact hcast
    have hcard_eq : A * W.t_wave + W.r_slot = n := hWA ▸ hWc
    have ht_eq : W.t_wave = (toGridCoord A hA n).t_wave := by
      have hdm : A * W.t_wave + W.r_slot = A * (n / A) + n % A := hcard_eq.trans (Nat.div_add_mod n A).symm
      have hr1 : W.r_slot < A := hWA ▸ W.hr_lt; have hr2 : n % A < A := Nat.mod_lt n hA
      rcases lt_trichotomy W.t_wave (n / A) with hlt | heq | hgt
      · have hstep : A * W.t_wave + A ≤ A * (n / A) := by
          calc A * W.t_wave + A = A * (W.t_wave + 1) := by ring
            _ ≤ A * (n / A) := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hlt)
        linarith [Nat.zero_le (n % A)]
      · exact heq
      · have hstep : A * (n / A) + A ≤ A * W.t_wave := by
          calc A * (n / A) + A = A * (n / A + 1) := by ring
            _ ≤ A * W.t_wave := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hgt)
        linarith [Nat.zero_le W.r_slot]
    have hr_eq : W.r_slot = (toGridCoord A hA n).r_slot := by
      have hmod : A * (n / A) + n % A = n := Nat.div_add_mod n A
      have hdm := hcard_eq; rw [ht_eq] at hdm; dsimp only [toGridCoord] at hdm ⊢; linarith
    have hgrid : A * W.t_wave + W.r_slot = p * W.u_cof + W.rem := by rw [← hWA, ← hWd]; exact W.h_grid_eq
    exact ⟨W, hWA, hWd, hWc, ht_eq, hr_eq, hgrid, hrem⟩
  · dsimp only
    have hqr := waveShear_quotient_carry_identity (A := p) (t_d := t_d) (u_d := u_d) (t_u := t_u) (u_Q := (b : ZMod p).val) hp
    dsimp only at hqr
    have hdm : p * (p * t_d * t_u + t_d * (b : ZMod p).val + u_d * t_u + u_d * (b : ZMod p).val / p) +
        (u_d * (b : ZMod p).val) % p = (p * t_d + u_d) * (p * t_u + (b : ZMod p).val) := by
      have h1 : p * (p * t_d * t_u + t_d * (b : ZMod p).val + u_d * t_u + u_d * (b : ZMod p).val / p) + (u_d * (b : ZMod p).val) % p =
          p * (p * t_d * t_u + t_d * (b : ZMod p).val + u_d * t_u) + (p * (u_d * (b : ZMod p).val / p) + (u_d * (b : ZMod p).val) % p) := by ring
      rw [h1, Nat.div_add_mod]; ring
    have hrem_eq : (((u_d * (b : ZMod p).val) % p : ℕ) : ZMod p) = stridePermOfUnit b ((p * t_d + u_d : ℕ) : ZMod p) := by
      have hcast := congrArg (fun m : ℕ => (m : ZMod p)) hdm; push_cast at hcast; rw [hp0 p] at hcast
      simp only [zero_mul, zero_add, ZMod.natCast_zmod_val] at hcast
      dsimp only [stridePermOfUnit]; push_cast; rw [hp0 p, zero_mul, zero_add]; exact hcast
    exact ⟨hqr, hdm, hrem_eq⟩
  · dsimp only
    have hslot_eq : ∀ r ∈ Finset.range p, ((toGridCoord p hp (p * t_wave + r)).r_slot : ℕ) = r := fun r hr => by
      change (p * t_wave + r) % p = r; rw [mul_comm p t_wave, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    have hcast_eq : ∀ r : ℕ, ((p * t_wave + r : ℕ) : ZMod p) = (r : ZMod p) := fun r => by push_cast; rw [hp0 p, zero_mul, zero_add]
    refine ⟨by rw [Finset.sum_congr rfl fun r hr => congrArg (fun k : ℕ => x (k : ZMod p)) (hslot_eq r hr)]; exact sum_wave_range_eq_zmod p x, ?_, ?_⟩
    · simp_rw [hcast_eq, sum_wave_range_eq_zmod p (fun i => x (stridePermOfUnit b i) ^ 2), sum_wave_range_eq_zmod p (fun i => x (stridePermOfUnit b i))]
      change phaseScaledVarZMod p (fun i => x (stridePermOfUnit b i)) = phaseScaledVarZMod p x; unfold phaseScaledVarZMod
      rw [Equiv.sum_comp (stridePermOfUnit b) (fun i => x i ^ 2), Equiv.sum_comp (stridePermOfUnit b) x]
    · simp_rw [hcast_eq, sum_wave_range_eq_zmod p (fun i => x i * z i), sum_wave_range_eq_zmod p x, sum_wave_range_eq_zmod p z]; rfl
  · dsimp only
    have hsnd_lo := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA ha2
    have hsnd_hi := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA (by linarith : 2 ≤ a + 2)
    have hmin_eq : bilateralMinLPF a = min (decodeFTDMSample A a).lpfDivisor (decodeFTDMSample A (a + 2)).lpfDivisor := by
      have hy1 : (decodeFTDMSample A a).lpfDivisor = a.minFac := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div ha2).1
      have hy2 : (decodeFTDMSample A (a + 2)).lpfDivisor = (a + 2).minFac := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div (by linarith : 2 ≤ a + 2)).1
      rw [hy1, hy2]; rfl
    refine ⟨by unfold mkPairedWaveShearAddress; rw [Nat.add_sub_cancel, Topologies.ModularTopologies.qrDecode_qrEncode],
      by unfold mkPairedWaveShearAddress; rw [show a + 1 + 1 = a + 2 by ring, Topologies.ModularTopologies.qrDecode_qrEncode],
      hsnd_lo.1, hsnd_hi.1, hmin_eq, fun ha_odd => ?_⟩
    have hch := twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law.2.2.1 a ha_odd
    have hmod2_lo : (a % 2 == 0) = false := beq_false_of_ne (by linarith)
    have hmod2_hi : ((a + 2) % 2 == 0) = false := by rw [Nat.add_mod_right]; exact beq_false_of_ne (by linarith)
    change Topologies.ModularSignatures.chi4Nat a + Topologies.ModularSignatures.chi4Nat (a + 2) = 0 ∧
      Topologies.ModularSignatures.chi4Nat a * Topologies.ModularSignatures.chi4Nat (a + 2) = -1
    unfold Topologies.ModularSignatures.chi4Nat; rw [hmod2_lo, hmod2_hi]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h4lt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have h24 : (a % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd a ⟨2, by norm_num⟩, ha_odd]
    have hpos0 : 1 ≤ a % 4 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h24; norm_num at h24
    have h4_eq : a % 4 = 1 ∨ a % 4 = 3 := by
      rcases eq_or_lt_of_le hpos0 with h1 | hge2; · exact Or.inl h1.symm
      exact Or.inr (by have : 3 ≤ a % 4 := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hge2) (fun h2 => by rw [← h2] at h24; norm_num at h24)); linarith)
    rcases h4_eq with h41 | h43 <;> [simp [h41, hch.1.mp h41]; simp [h43, hch.2.mp h43]]
  · have hchi_vals : ∀ a ∈ S, (decodeFTDMSample A a).chi4 = 1 ∨ (decodeFTDMSample A a).chi4 = -1 := fun a ha => by
      have hmod2 : (a % 2 == 0) = false := beq_false_of_ne (by linarith [hS_odd a ha])
      change Topologies.ModularSignatures.chi4Nat a = 1 ∨ Topologies.ModularSignatures.chi4Nat a = -1
      unfold Topologies.ModularSignatures.chi4Nat; rw [hmod2]; by_cases h41 : (a % 4 == 1) = true <;> simp [h41]
    have hdisj : Disjoint (chiralPlusLane A S) (chiralMinusLane A S) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : S = chiralPlusLane A S ∪ chiralMinusLane A S := by
      ext a; simp only [chiralPlusLane, chiralMinusLane, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ha => (hchi_vals a ha).elim (fun h1 => Or.inl ⟨ha, h1⟩) (fun h2 => Or.inr ⟨ha, h2⟩), fun h => h.elim And.left And.left⟩
    have hsp : ∑ a ∈ chiralPlusLane A S, (decodeFTDMSample A a).chi4 = ((chiralPlusLane A S).card : ℤ) := by
      have hc : ∀ a ∈ chiralPlusLane A S, (decodeFTDMSample A a).chi4 = 1 := fun a ha => by
        unfold chiralPlusLane at ha; exact (Finset.mem_filter.mp ha).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsm : ∑ a ∈ chiralMinusLane A S, (decodeFTDMSample A a).chi4 = -((chiralMinusLane A S).card : ℤ) := by
      have hc : ∀ a ∈ chiralMinusLane A S, (decodeFTDMSample A a).chi4 = -1 := fun a ha => by
        unfold chiralMinusLane at ha; exact (Finset.mem_filter.mp ha).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    refine ⟨hdisj, hunion, by conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hdisj,
      by conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj, hsp, hsm, ← sub_eq_add_neg]⟩

end

end ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm
