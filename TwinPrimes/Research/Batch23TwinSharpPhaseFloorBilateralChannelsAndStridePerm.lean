module

public import TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm

open scoped BigOperators
open ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4
open ExactFlickerTheorem.TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance
open ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge
open ExactFlickerTheorem.TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge
open ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard

@[expose] public section

/-! # `R23` — Batch 23 Sharp Phase Floor, 3-Stage Partition, `W_b` Channels & Stride Perm (Pure Discrete `LAW-4`) -/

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
  ⟨fun h => by by_contra hle; have : ceilDivNat a b ≤ L := (ceilDivNat_le_iff hb).mpr (by lia); lia,
   fun h => by by_contra hle; have : a ≤ b * L := (ceilDivNat_le_iff hb).mp (by lia); lia⟩

private lemma nat_sqrt_lt_iff_sq_gt {m k : ℕ} :
    Nat.sqrt m < k ↔ m < k ^ 2 := by
  rw [sq]
  exact ⟨fun h => by by_contra hle; have := Nat.le_sqrt.mpr (not_lt.mp hle); lia,
         fun h => by by_contra hle
                     have h1 : k ≤ Nat.sqrt m := by lia
                     have h2 := Nat.mul_le_mul h1 h1
                     have h3 := Nat.sqrt_le m; lia⟩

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
  have hiff : ∀ (p s V L : ℕ), 1 ≤ p →
      (L < ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p ↔
        (p * L < s ∧ (p - 1) * V < (s - p * L) ^ 2)) := fun p s V L hp => by
    rw [lt_ceilDivNat_iff hp, (by lia : p * L < s - Nat.sqrt ((p - 1) * V) ↔
      (p * L < s ∧ Nat.sqrt ((p - 1) * V) < s - p * L))]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, nat_sqrt_lt_iff_sq_gt.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, nat_sqrt_lt_iff_sq_gt.mpr h2⟩⟩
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
      · have hu : (Finset.univ : Finset (Fin 1)) = {⟨0, by lia⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; lia
        have hs1 : s = x ⟨0, by lia⟩ := by dsimp only [s]; rw [hu, Finset.sum_singleton]
        have hs2 : s₂ = x ⟨0, by lia⟩ ^ 2 := by dsimp only [s₂]; rw [hu, Finset.sum_singleton]
        rw [hs1, hs2, one_mul]
      · have hi0 := hcs_elem ⟨0, by lia⟩
        have hnonneg : (0 : ℤ) ≤ ((p : ℤ) * (x ⟨0, by lia⟩ : ℤ) - (s : ℤ)) ^ 2 := sq_nonneg _
        have hpm1 : (0 : ℤ) < (p : ℤ) - 1 := by lia
        have hVZ : (0 : ℤ) ≤ (p : ℤ) * (s₂ : ℤ) - (s : ℤ) ^ 2 := by nlinarith
        exact_mod_cast (show (s : ℤ) ^ 2 ≤ (p : ℤ) * (s₂ : ℤ) by linarith)
    have hcs_V : ∀ i : Fin p, ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 ≤
        ((p - 1 : ℕ) : ℤ) * ((p * s₂ - s ^ 2 : ℕ) : ℤ) := fun i => by
      have hVcast : ((p * s₂ - s ^ 2 : ℕ) : ℤ) = (p : ℤ) * (s₂ : ℤ) - (s : ℤ) ^ 2 := by
        rw [Nat.cast_sub hs_le]; push_cast; rfl
      rw [hVcast, Nat.cast_sub hp]; exact hcs_elem i
    refine ⟨hs_le, ?_, ?_⟩
    · intro i
      exact ⟨hcs_V i, mul_le_mul_of_nonneg_left (hcs_V i) (by lia)⟩
    · intro i; let V := p * s₂ - s ^ 2
      rw [ceilDivNat_le_iff hp]
      rcases le_or_gt s (p * x i) with hle | hgt
      · lia
      · have hdiffZ : ((s - p * x i : ℕ) : ℤ) = (s : ℤ) - (p : ℤ) * (x i : ℤ) :=
          Nat.cast_sub (Nat.le_of_lt hgt)
        have hsq_nat : (s - p * x i) * (s - p * x i) ≤ (p - 1) * V := by
          have hleZ := hcs_V i
          have hz : (((s - p * x i) * (s - p * x i) : ℕ) : ℤ) ≤ (((p - 1) * V : ℕ) : ℤ) := by
            push_cast [hdiffZ]
            have : ((s : ℤ) - (p : ℤ) * (x i : ℤ)) * ((s : ℤ) - (p : ℤ) * (x i : ℤ)) =
                ((p : ℤ) * (x i : ℤ) - (s : ℤ)) ^ 2 := by ring
            dsimp only [V]; linarith
          exact_mod_cast hz
        have hle_sqrt : s - p * x i ≤ Nat.sqrt ((p - 1) * V) := Nat.le_sqrt.mpr hsq_nat
        lia
  refine ⟨hpart1, hiff, fun p L x hp => ?_, fun p X L hp => ?_, ?_⟩
  · intro s V
    refine ⟨hiff p s V L hp, fun hlt i => ?_⟩
    have hfl := (hpart1 p x hp).2.2 i; lia
  · intro s V hmean hcs i
    have hcs_all := (subperiod_cauchy_schwarz_min_floor_int (Finset.univ : Finset (Fin p)) X).1
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℤ) = (p : ℤ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hi := hcs_all i (Finset.mem_univ i); rw [hcard] at hi
    by_contra hlt
    have hle : X i ≤ L := by lia
    have hdiff_ge : 0 ≤ s - (p : ℤ) * L := by linarith
    have hdiff_le : s - (p : ℤ) * L ≤ s - (p : ℤ) * X i := by nlinarith
    have hsq_le : (s - (p : ℤ) * L) ^ 2 ≤ (s - (p : ℤ) * X i) ^ 2 := by nlinarith
    have hV_eq : V = (p : ℤ) * (∑ j : Fin p, X j ^ 2) - s ^ 2 := rfl
    linarith
  · refine ⟨3, 5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hsqrt2 : Nat.sqrt ((3 - 1) * 1) = 1 := le_antisymm
      (by by_contra hgt; have h2 : 2 ≤ Nat.sqrt ((3 - 1) * 1) := by lia
          have hsq := Nat.mul_le_mul h2 h2; have hle := Nat.sqrt_le ((3 - 1) * 1); lia)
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
    fun P _ q₁ q₂ h _hq1 hq12 _hh hmid => ?_,
    fun S hS => ?_⟩
  · intro C₁ C₂ C_left C_owner C_mid C_right
    have hsq : q₁ ^ 2 ≤ q₂ ^ 2 := by nlinarith
    have hq3 : q₁ ^ 3 ≤ q₂ ^ 3 := by
      calc q₁ ^ 3 = q₁ * q₁ ^ 2 := by ring
        _ ≤ q₂ * q₂ ^ 2 := Nat.mul_le_mul hq12 hsq
        _ = q₂ ^ 3 := by ring
    have hcube : h * q₁ ^ 3 ≤ h * q₂ ^ 3 := Nat.mul_le_mul_left h hq3
    have hd_lm : Disjoint C_left C_mid := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_left, C_mid, leftClipCarrier, middleSurvivorCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; lia
    have hd_lo : Disjoint C_left C_owner := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_left, C_owner, leftClipCarrier, middleOwnerLossCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; lia
    have hd_mo : Disjoint C_mid C_owner := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_mid, C_owner, middleSurvivorCarrier, middleOwnerLossCarrier, Finset.mem_filter] at h1 h2; lia
    have hd_mr : Disjoint C_mid C_right := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [C_mid, C_right, middleSurvivorCarrier, rightExtCarrier, Finset.mem_filter, Finset.mem_Ico] at h1 h2; lia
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
        · exact ⟨⟨ha_lo, by lia⟩, hPa, hrough⟩
        · exact ⟨⟨by lia, ha_hi⟩, hPa, by lia⟩
        · exact ⟨⟨by lia, ha_hi⟩, hPa, hrough⟩
    have hC2 : C₂ = C_mid ∪ C_right := by
      ext a; simp only [C₂, C_mid, C_right, roughPairCarrier, middleSurvivorCarrier, rightExtCarrier,
        Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨ha_lo, ha_hi⟩, hPa, hrough⟩
        rcases lt_or_ge a (h * q₁ ^ 3) with hlt | hge
        · exact Or.inl ⟨⟨ha_lo, hlt⟩, hPa, hrough⟩
        · exact Or.inr ⟨⟨hge, ha_hi⟩, hPa, hrough⟩
      · rintro (⟨⟨ha_lo, _⟩, hPa, hrough⟩ | ⟨⟨_, ha_hi⟩, hPa, hrough⟩)
        · exact ⟨⟨ha_lo, by lia⟩, hPa, hrough⟩
        · exact ⟨⟨by lia, ha_hi⟩, hPa, hrough⟩
    have hsum_w : ∀ w : ℕ → ℤ, ∑ a ∈ C₂, w a =
        (∑ a ∈ C₁, w a) - (∑ a ∈ C_left, w a) - (∑ a ∈ C_owner, w a) + (∑ a ∈ C_right, w a) := fun w => by
      have h1 : ∑ a ∈ C₁, w a = (∑ a ∈ C_left, w a) + (∑ a ∈ C_mid, w a) + (∑ a ∈ C_owner, w a) := by
        rw [hC1, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_lo, hd_mo⟩), Finset.sum_union hd_lm]
      have h2 : ∑ a ∈ C₂, w a = (∑ a ∈ C_mid, w a) + (∑ a ∈ C_right, w a) := by
        rw [hC2, Finset.sum_union hd_mr]
      linarith
    have hcard_eq : (C₂.card : ℤ) =
        (C₁.card : ℤ) - (C_left.card : ℤ) - (C_owner.card : ℤ) + (C_right.card : ℤ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum_w (fun _ => 1)
    have hfloor_eq : (recipSqMassFloor C₂ : ℤ) = (recipSqMassFloor C₁ : ℤ) -
        (recipSqMassFloor C_left : ℤ) - (recipSqMassFloor C_owner : ℤ) + (recipSqMassFloor C_right : ℤ) := by
      have hc : ∀ T : Finset ℕ, (recipSqMassFloor T : ℤ) = ∑ a ∈ T, ((2 ^ 60 / a ^ 2 : ℕ) : ℤ) := by
        intro T; unfold recipSqMassFloor; push_cast; rfl
      rw [hc C₂, hc C₁, hc C_left, hc C_owner, hc C_right]
      exact hsum_w (fun a => ((2 ^ 60 / a ^ 2 : ℕ) : ℤ))
    have hupper_eq : (recipSqMassUpper C₂ : ℤ) = (recipSqMassUpper C₁ : ℤ) -
        (recipSqMassUpper C_left : ℤ) - (recipSqMassUpper C_owner : ℤ) + (recipSqMassUpper C_right : ℤ) := by
      have hu : ∀ T : Finset ℕ, (recipSqMassUpper T : ℤ) = (recipSqMassFloor T : ℤ) + (T.card : ℤ) := by
        intro T; unfold recipSqMassUpper; push_cast; rfl
      rw [hu C₂, hu C₁, hu C_left, hu C_owner, hu C_right]; linarith
    exact ⟨hsq, hcube, hd_lm, hd_lo, hd_mo, hd_mr, hC1, hC2, hsum_w, hcard_eq, hfloor_eq, hupper_eq⟩
  · have hterm_lo : ∀ a ∈ S, ((2 ^ 60 / a ^ 2 : ℕ) : ℚ) ≤ (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 := fun a ha => by
      rw [le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hS a ha))]
      exact_mod_cast Nat.div_mul_le_self (2 ^ 60) (a ^ 2)
    have hterm_hi : ∀ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 < ((2 ^ 60 / a ^ 2 + 1 : ℕ) : ℚ) := fun a ha => by
      have ha1 := hS a ha; have ha2_pos : 0 < a ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by exact_mod_cast ha2_pos : (0 : ℚ) < (a : ℚ) ^ 2)]
      have hdiv := Nat.div_add_mod (2 ^ 60) (a ^ 2); have hmod := Nat.mod_lt (2 ^ 60) ha2_pos
      exact_mod_cast (show 2 ^ 60 < (2 ^ 60 / a ^ 2 + 1) * a ^ 2 by nlinarith)
    have hsum_lo : (recipSqMassFloor S : ℚ) ≤ ∑ a ∈ S, (2 ^ 60 : ℚ) / (a : ℚ) ^ 2 := by
      have hc : (recipSqMassFloor S : ℚ) = ∑ a ∈ S, ((2 ^ 60 / a ^ 2 : ℕ) : ℚ) := by
        unfold recipSqMassFloor; push_cast; rfl
      rw [hc]; exact Finset.sum_le_sum hterm_lo
    have hsum_up : (recipSqMassUpper S : ℚ) = ∑ a ∈ S, ((2 ^ 60 / a ^ 2 + 1 : ℕ) : ℚ) := by
      unfold recipSqMassUpper recipSqMassFloor; push_cast
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨hsum_lo, ?_, fun ⟨a₀, ha₀⟩ => ?_⟩
    · rw [hsum_up]; exact Finset.sum_le_sum (fun a ha => le_of_lt (hterm_hi a ha))
    · rw [hsum_up]; exact Finset.sum_lt_sum (fun a ha => le_of_lt (hterm_hi a ha)) ⟨a₀, ha₀, hterm_hi a₀ ha₀⟩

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
    have hden : (0 : ℚ) < ((N_x + N_z : ℚ) ^ 2) * (N_x : ℚ) ^ 2 :=
      mul_pos (sq_pos_of_pos (by exact_mod_cast hNxz)) (sq_pos_of_pos hNxq)
    have hne1 : (N_x : ℚ) + (N_z : ℚ) ≠ 0 := ne_of_gt hNxzq
    have hne2 : (N_x : ℚ) ≠ 0 := ne_of_gt hNxq
    have hnum_eq : ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
        (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) =
        ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) := by
      have hidq : ((N_x ^ 2 * phaseScaledVar p (fun i => x i + z i) - (N_x + N_z) ^ 2 * V_x : ℤ) : ℚ) =
          ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) := by
        exact_mod_cast hadd_id p x z
      rw [← hidq]; push_cast; field_simp [hne1, hne2]
    constructor
    · constructor
      · intro h
        have hmul : (0 : ℚ) < ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) := by
          rw [← hnum_eq]; exact mul_pos h hden
        have hZ : (0 : ℤ) < N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x := by exact_mod_cast hmul
        linarith
      · intro h
        have hmul : (0 : ℚ) < ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
            (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) := by
          rw [hnum_eq]
          exact_mod_cast (show (0 : ℤ) < N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x by linarith)
        by_contra hle
        have : ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
            (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) ≤ 0 := by nlinarith
        linarith
    · constructor
      · intro h
        have hmul : ((N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x : ℤ) : ℚ) ≤ 0 := by
          rw [← hnum_eq]; nlinarith
        have hZ : N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x ≤ 0 := by exact_mod_cast hmul
        linarith
      · intro h
        have hmul : ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
            (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) ≤ 0 := by
          rw [hnum_eq]
          exact_mod_cast (show N_x ^ 2 * (V_z + 2 * B) - N_z * (2 * N_x + N_z) * V_x ≤ 0 by linarith)
        by_contra hgt
        have : (0 : ℚ) < ((phaseScaledVar p (fun i => x i + z i) : ℚ) / (N_x + N_z : ℚ) ^ 2 -
            (V_x : ℚ) / (N_x : ℚ) ^ 2) * ((N_x + N_z : ℚ) ^ 2 * (N_x : ℚ) ^ 2) :=
          mul_pos (by linarith) hden
        linarith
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
  have hp1 := Nat.minFac_prime (by lia : a ≠ 1); have hp2 := Nat.minFac_prime (by lia : a + 2 ≠ 1)
  have hodd1 : a.minFac ≠ 2 := fun h => by have := h ▸ Nat.minFac_dvd a; lia
  have hodd2 : (a + 2).minFac ≠ 2 := fun h => by have := h ▸ Nat.minFac_dvd (a + 2); lia
  have hprime_b : Nat.Prime (bilateralMinLPF a) := by
    unfold bilateralMinLPF
    rcases le_total a.minFac (a + 2).minFac with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]
  have hb_ne2 : bilateralMinLPF a ≠ 2 := by
    unfold bilateralMinLPF
    rcases le_total a.minFac (a + 2).minFac with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> assumption
  have hge3 : 3 ≤ bilateralMinLPF a := le_min (by have := hp1.two_le; lia) (by have := hp2.two_le; lia)
  refine ⟨hprime_b, hge3, ?_⟩
  rcases le_or_gt (bilateralMinLPF a) 13 with hle | hgt
  · left; set b := bilateralMinLPF a
    have hpr' : Nat.Prime b := hprime_b
    have hge3' : 3 ≤ b := hge3
    have hb_ne2' : b ≠ 2 := hb_ne2
    have hnot2 : ¬ 2 ∣ b := fun hd => by rcases hpr'.eq_one_or_self_of_dvd 2 hd with h | h <;> lia
    have hb_odd : b % 2 = 1 := by by_contra hev; exact hnot2 ⟨b / 2, by lia⟩
    have hcases : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 := by lia
    rcases hcases with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; rw [h] at hpr'; rcases hpr'.eq_one_or_self_of_dvd 3 ⟨3, by norm_num⟩ with h1 | h1 <;> lia
    · simp [h]
    · simp [h]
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
    Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [bilateralChannel, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hdisj_t : ∀ (S : Finset ℕ) (b : ℕ), b ≤ 13 →
      Disjoint (bilateralChannel S b) (through13Channel S) := fun S b hb =>
    Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [bilateralChannel, through13Channel, Finset.mem_filter] at h1 h2; lia
  refine ⟨hdisj_b, hdisj_t, fun S hS => ?_, fun S b hb => ?_, fun p x hp => ?_⟩
  · have hcov : S = bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪
        bilateralChannel S 11 ∪ bilateralChannel S 13 ∪ through13Channel S := by
      ext a; simp only [bilateralChannel, through13Channel, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        obtain ⟨_, _, hcl⟩ := odd_bilateralMinLPF_classification (hS a ha).1 (hS a ha).2
        rcases hcl with hmem | hgt
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨ha, h⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, h⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, h⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨ha, h⟩))
          · exact Or.inl (Or.inr ⟨ha, h⟩)
        · exact Or.inr ⟨ha, hgt⟩
      · rintro (((((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    have hd35 := hdisj_b S 3 5 (by lia)
    have hd35_7 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5) (bilateralChannel S 7) := by
      simp only [Finset.disjoint_union_left]; exact ⟨hdisj_b S 3 7 (by lia), hdisj_b S 5 7 (by lia)⟩
    have hd357_11 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7) (bilateralChannel S 11) := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨hdisj_b S 3 11 (by lia), hdisj_b S 5 11 (by lia)⟩, hdisj_b S 7 11 (by lia)⟩
    have hd35711_13 : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪ bilateralChannel S 11) (bilateralChannel S 13) := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hdisj_b S 3 13 (by lia), hdisj_b S 5 13 (by lia)⟩, hdisj_b S 7 13 (by lia)⟩, hdisj_b S 11 13 (by lia)⟩
    have hd_all_t : Disjoint (bilateralChannel S 3 ∪ bilateralChannel S 5 ∪ bilateralChannel S 7 ∪ bilateralChannel S 11 ∪ bilateralChannel S 13) (through13Channel S) := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨hdisj_t S 3 (by lia), hdisj_t S 5 (by lia)⟩, hdisj_t S 7 (by lia)⟩, hdisj_t S 11 (by lia)⟩, hdisj_t S 13 (by lia)⟩
    have hsum : ∀ w : ℕ → ℤ, ∑ a ∈ S, w a = (∑ a ∈ bilateralChannel S 3, w a) + (∑ a ∈ bilateralChannel S 5, w a) +
        (∑ a ∈ bilateralChannel S 7, w a) + (∑ a ∈ bilateralChannel S 11, w a) +
        (∑ a ∈ bilateralChannel S 13, w a) + (∑ a ∈ through13Channel S, w a) := fun w => by
      conv_lhs => rw [hcov]
      rw [Finset.sum_union hd_all_t, Finset.sum_union hd35711_13, Finset.sum_union hd357_11, Finset.sum_union hd35_7, Finset.sum_union hd35]
    have hcard : S.card = (bilateralChannel S 3).card + (bilateralChannel S 5).card +
        (bilateralChannel S 7).card + (bilateralChannel S 11).card +
        (bilateralChannel S 13).card + (through13Channel S).card := by
      have hz := hsum (fun _ => 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hz; exact_mod_cast hz
    exact ⟨hcov, hsum, hcard⟩
  · have hemp : (bilateralChannel S b).filter (fun a => Nat.Prime a ∧ Nat.Prime (a + 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a ha
      simp only [bilateralChannel, Finset.mem_filter] at ha
      have hba : b < a := hb a ha.1
      rintro ⟨hpa, hpa2⟩; unfold bilateralMinLPF at ha
      rcases le_total a.minFac (a + 2).minFac with hle | hle
      · rw [min_eq_left hle] at ha
        have hmf : a.minFac = a := (hpa.eq_one_or_self_of_dvd a.minFac (Nat.minFac_dvd a)).resolve_left
          (Nat.minFac_prime hpa.ne_one).ne_one
        lia
      · rw [min_eq_right hle] at ha
        have hmf : (a + 2).minFac = a + 2 :=
          (hpa2.eq_one_or_self_of_dvd (a + 2).minFac (Nat.minFac_dvd (a + 2))).resolve_left
            (Nat.minFac_prime hpa2.ne_one).ne_one
        lia
    refine ⟨hemp, by rw [hemp, Finset.card_empty], by unfold recipSqMassFloor; rw [hemp, Finset.sum_empty]⟩
  · intro s V L
    have hfl := (twin_sharp_integer_cauchySchwarz_phaseFloor_and_strictSurplus_iff.1 p x hp).2.2 ⟨0, hp⟩
    have hflZ : (ceilDivNat (s - Nat.sqrt ((p - 1) * V)) p : ℤ) ≤ (L : ℤ) := by exact_mod_cast hfl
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
  refine ⟨fun p _ x z => ?_, fun p _ s₁ s₀ hs₁ hs₀ => ?_, fun p _ u hu => ?_,
    fun p _ σ x_old x_new z floor_old floor_new L_old L_new hσ0 hz_def _ => ?_, by norm_num⟩
  · refine ⟨?_, ?_⟩
    · unfold phaseScaledVarZMod phaseScaledVar
      rw [Equiv.sum_comp (zmodFinEquiv p) (fun j => x j ^ 2), Equiv.sum_comp (zmodFinEquiv p) x]
    · unfold phaseVarBilinearZMod phaseVarBilinear
      rw [Equiv.sum_comp (zmodFinEquiv p) (fun j => x j * z j),
        Equiv.sum_comp (zmodFinEquiv p) x, Equiv.sum_comp (zmodFinEquiv p) z]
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
      by dsimp only [stridePermOfUnit]; exact zero_mul _,
      fun x => ⟨Equiv.sum_comp (stridePermOfUnit b) x, ?_⟩⟩
    unfold phaseScaledVarZMod
    rw [Equiv.sum_comp (stridePermOfUnit b) (fun i => x i ^ 2), Equiv.sum_comp (stridePermOfUnit b) x]
  · have hx_new : x_new = fun i => x_old (σ i) + z i := funext fun i => by linarith [hz_def i]
    have h0 : x_new 0 = x_old 0 + z 0 := by have := hz_def 0; rw [hσ0] at this; linarith
    have hV_perm : phaseScaledVarZMod p (fun i => x_old (σ i)) = phaseScaledVarZMod p x_old := by
      unfold phaseScaledVarZMod; rw [Equiv.sum_comp σ (fun i => x_old i ^ 2), Equiv.sum_comp σ x_old]
    have hV_add : phaseScaledVarZMod p x_new = phaseScaledVarZMod p (fun i => x_old (σ i)) +
        phaseScaledVarZMod p z + 2 * phaseVarBilinearZMod p (fun i => x_old (σ i)) z := by
      rw [hx_new]; simp only [phaseScaledVarZMod, phaseVarBilinearZMod]
      have hsq : ∑ i : ZMod p, (x_old (σ i) + z i) ^ 2 = (∑ i : ZMod p, x_old (σ i) ^ 2) +
          (∑ i : ZMod p, z i ^ 2) + 2 * (∑ i : ZMod p, x_old (σ i) * z i) := by
        simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hsq, Finset.sum_add_distrib]; ring
    rw [hV_perm] at hV_add; exact ⟨h0, by ring, hV_add⟩

end

#print axioms twin_sharp_integer_cauchySchwarz_phaseFloor_and_strictSurplus_iff
#print axioms twin_constructive_threeStage_roughPartition_and_massBracket_law
#print axioms twin_bilinear_secantReversal_criterion_int_and_rat
#print axioms twin_bilateral_lpf_channelPartition_and_zeroTwinMass_law
#print axioms twin_thirdConductor_stridePermutation_varianceUpdate_and_batch23Witnesses

end ExactFlickerTheorem.TwinPrimes.Research.Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm
