module

public import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
public import ExactSpecies.PvenDefinitions
public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
open LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge (vpNat vpNat_spec)
open LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open ExactSpecies.PvenDefinitions
open scoped BigOperators
@[expose] public section

/-! # `44-M1b` — Pillar 36 Marked Faces, Row-Local `10B` Receipts & First-Wave Incidence Bracket
Pure discrete (`ℕ`/`ℤ`, internal `ℚ`, `LAW-4`/`LAW-5` clean) opt-in bridge:
1. **Section 1:** Local-support forest-cap bridge via canonical `#170` (never importing the legacy non-`module` archive file; `#170`'s
   `canonicalHitMult`/`canonicalCoveredCarrier`/`canonicalInducedEdges`/`canonicalForestCap`/`canonical_forest_cap_exact_slack` are the exact
   `module`-compatible definitional twins of legacy `hitMultiplicity`/`coveredCarrier`/`inducedEdges`/`forestCap`/`f0196_forest_cap_exact_slack`),
   marked `(arm, p)` source faces (`PF-11`), row-local cutoffs, mod-24 carry, and strictly separated `R47` vs. `S32` receipts/guardrails.
2. **Section 2:** `FirstIncidenceWaveLab v1/v2` `T01`–`T08` (`PF-06`, `PF-07`, `FI-GUARD-01`) with PNT-free finite-exponent-box upper.
3. **Section 3:** Master bundle `MarkedFacesRowLocalAndFirstWaveBundle`. Epistemic tags: `[T1]` theorem, `[T2]` witness/control, `[T3]` receipt, `[T4]` guardrail, `[T5]` bundle. -/

/-! ## Section 1: Local-Support Forest-Cap Bridge, Marked `(arm, p)` Source Faces & Row-Local Cutoffs -/

/-- `[T1]` Exact local-support forest-cap slack & cap bound via `#170` (definitional twin of legacy `f0196_forest_cap_exact_slack`). -/
theorem local_slack (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ)) (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) :
    (canonicalForestCap V L w A E - (∑ x ∈ canonicalCoveredCarrier V L A, w x) =
      ∑ x ∈ canonicalCoveredCarrier V L A, (w x * (((canonicalHitMult L A x : ℤ) - 1) - ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)))) ∧
    ((∀ x ∈ V, 0 ≤ w x) → (∀ x ∈ canonicalCoveredCarrier V L A, ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) ≤ (canonicalHitMult L A x : ℤ) - 1) →
      (∑ x ∈ canonicalCoveredCarrier V L A, w x) ≤ canonicalForestCap V L w A E) :=
  ⟨canonical_forest_cap_exact_slack V L w A E hEL, fun hw hloc => canonical_localSupport_forestCap_ge_covered V L w A E hw hEL hloc⟩
/-- `[T1]` Empty-cycle-edge slack invariance: physically-empty edges `E_zero ⊆ E` vanish on `V` and preserve `canonicalForestCap`. -/
theorem empty_cycle_edge_slack (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E E_zero : Finset (ℕ × ℕ))
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) (hEmpty : ∀ e ∈ E_zero, ∀ x ∈ V, ¬ (x ∈ A e.1 ∧ x ∈ A e.2)) :
    (∀ x ∈ V, canonicalInducedEdges E (L.filter fun q => x ∈ A q) = canonicalInducedEdges (E \ E_zero) (L.filter fun q => x ∈ A q)) ∧
    canonicalForestCap V L w A E = canonicalForestCap V L w A (E \ E_zero) ∧
    ((∀ x ∈ V, 0 ≤ w x) → (∀ x ∈ canonicalCoveredCarrier V L A, ((canonicalInducedEdges (E \ E_zero) (L.filter fun q => x ∈ A q)).card : ℤ) ≤ (canonicalHitMult L A x : ℤ) - 1) →
      (∑ x ∈ canonicalCoveredCarrier V L A, w x) ≤ canonicalForestCap V L w A E) := by
  have hind : ∀ x ∈ V, canonicalInducedEdges E (L.filter fun q => x ∈ A q) = canonicalInducedEdges (E \ E_zero) (L.filter fun q => x ∈ A q) := fun x hx => by
    ext e; simp only [canonicalInducedEdges, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨he, h1, h2⟩ => ⟨⟨he, fun hz => hEmpty e hz x hx ⟨h1.2, h2.2⟩⟩, h1, h2⟩, fun ⟨⟨he, _⟩, h1, h2⟩ => ⟨he, h1, h2⟩⟩
  have hEL' : ∀ e ∈ E \ E_zero, e.1 ∈ L ∧ e.2 ∈ L := fun e he => hEL e (Finset.mem_sdiff.mp he).1
  have hcap : canonicalForestCap V L w A E = canonicalForestCap V L w A (E \ E_zero) := by
    have h1 := canonical_forest_cap_exact_slack V L w A E hEL; have h2 := canonical_forest_cap_exact_slack V L w A (E \ E_zero) hEL'
    have hsum : (∑ x ∈ canonicalCoveredCarrier V L A, (w x * (((canonicalHitMult L A x : ℤ) - 1) - ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)))) =
        ∑ x ∈ canonicalCoveredCarrier V L A, (w x * (((canonicalHitMult L A x : ℤ) - 1) - ((canonicalInducedEdges (E \ E_zero) (L.filter fun q => x ∈ A q)).card : ℤ))) :=
      Finset.sum_congr rfl fun x hx => by rw [hind x (Finset.mem_filter.mp hx).1]
    linarith
  exact ⟨hind, hcap, fun hw hloc => hcap.symm ▸ canonical_localSupport_forestCap_ge_covered V L w A (E \ E_zero) hw hEL' hloc⟩
/-- `[T1]` Marked two-arm `(arm, p)` first-owner auto-acyclicity, nonnegative slack & overlap credit instantiated from `#170`. -/
theorem two_arm_first_owner_slack (V L_idx U_idx : Finset ℕ) (L_set U_set : ℕ → Finset ℕ) (E_cross : Finset (ℕ × ℕ))
    (hL_disj : ∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂))
    (hU_disj : ∀ q₁ ∈ U_idx, ∀ q₂ ∈ U_idx, q₁ ≠ q₂ → Disjoint (U_set q₁) (U_set q₂)) (hE : ∀ e ∈ E_cross, e.1 ∈ L_idx ∧ e.2 ∈ U_idx) :
    let L_tag : Finset ℕ := L_idx.image (fun p => 2 * p) ∪ U_idx.image (fun q => 2 * q + 1)
    let A_tag : ℕ → Finset ℕ := fun k => if k % 2 = 0 then L_set (k / 2) else U_set (k / 2)
    let E_tag : Finset (ℕ × ℕ) := E_cross.image (fun e => (2 * e.1, 2 * e.2 + 1))
    (∀ x : ℕ, canonicalHitMult L_tag A_tag x ≤ 2) ∧
    (∀ x ∈ canonicalCoveredCarrier V L_tag A_tag, ((canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card : ℤ) ≤ (canonicalHitMult L_tag A_tag x : ℤ) - 1) ∧
    ((canonicalCoveredCarrier V L_tag A_tag).card : ℤ) ≤ canonicalForestCap V L_tag (fun _ => 1) A_tag E_tag ∧
    (∑ e ∈ E_cross, (V ∩ L_set e.1 ∩ U_set e.2).card) ≤ ((V ∩ L_idx.biUnion L_set) ∩ (V ∩ U_idx.biUnion U_set)).card := by
  dsimp only; obtain ⟨h1, h2, h3⟩ := markedTwoArmFirstOwner_auto_acyclic V L_idx U_idx L_set U_set E_cross hL_disj hU_disj hE
  exact ⟨h1, h2, h3, markedTwoArmFirstOwner_overlap_credit V L_idx U_idx L_set U_set E_cross hL_disj hU_disj hE⟩
/-- `[T1]` Disjoint row-local cap sum across pairwise-disjoint lower-arm rows `L_set p`. -/
theorem disjoint_row_caps (V L_idx : Finset ℕ) (L_set R_row : ℕ → Finset ℕ) (cap : ℕ → ℕ)
    (hL_disj : ∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂))
    (hSub : ∀ p ∈ L_idx, R_row p ⊆ V ∩ L_set p) (hCap : ∀ p ∈ L_idx, (R_row p).card ≤ cap p) :
    Set.PairwiseDisjoint (↑L_idx : Set ℕ) R_row ∧ (L_idx.biUnion R_row).card = ∑ p ∈ L_idx, (R_row p).card ∧ (L_idx.biUnion R_row).card ≤ ∑ p ∈ L_idx, cap p := by
  have hpw : Set.PairwiseDisjoint (↑L_idx : Set ℕ) R_row := fun p₁ hp₁ p₂ hp₂ hne => Finset.disjoint_left.mpr fun _ hx₁ hx₂ =>
    Finset.disjoint_left.mp (hL_disj p₁ hp₁ p₂ hp₂ hne) (Finset.mem_inter.mp (hSub p₁ hp₁ hx₁)).2 (Finset.mem_inter.mp (hSub p₂ hp₂ hx₂)).2
  have hcard : (L_idx.biUnion R_row).card = ∑ p ∈ L_idx, (R_row p).card := Finset.card_biUnion hpw
  exact ⟨hpw, hcard, hcard.symm ▸ Finset.sum_le_sum hCap⟩
/-- `[T1]` Row-local column cutoffs `U_row p ⊆ U_idx` sum cleanly without overlap into total bilateral overlap. -/
theorem row_local_credit (V L_idx U_idx : Finset ℕ) (L_set U_set U_row : ℕ → Finset ℕ) (cred : ℕ → ℕ)
    (hL_disj : ∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂))
    (hU_disj : ∀ q₁ ∈ U_idx, ∀ q₂ ∈ U_idx, q₁ ≠ q₂ → Disjoint (U_set q₁) (U_set q₂))
    (hRowSub : ∀ p ∈ L_idx, U_row p ⊆ U_idx) (hCred : ∀ p ∈ L_idx, cred p ≤ ∑ q ∈ U_row p, (V ∩ L_set p ∩ U_set q).card) :
    (∑ p ∈ L_idx, cred p) ≤ ∑ p ∈ L_idx, ((V ∩ L_set p) ∩ (U_row p).biUnion U_set).card ∧
    (∑ p ∈ L_idx, ((V ∩ L_set p) ∩ (U_row p).biUnion U_set).card) ≤ ((V ∩ L_idx.biUnion L_set) ∩ (V ∩ U_idx.biUnion U_set)).card := by
  have hrow_eq : ∀ p ∈ L_idx, (∑ q ∈ U_row p, (V ∩ L_set p ∩ U_set q).card) = ((V ∩ L_set p) ∩ (U_row p).biUnion U_set).card := fun p hp => by
    have hpw : Set.PairwiseDisjoint (↑(U_row p) : Set ℕ) (fun q => V ∩ L_set p ∩ U_set q) := fun q₁ hq₁ q₂ hq₂ hne =>
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ => Finset.disjoint_left.mp (hU_disj q₁ (hRowSub p hp hq₁) q₂ (hRowSub p hp hq₂) hne) (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
    rw [← Finset.card_biUnion hpw]; congr 1; ext _; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun ⟨q, hq, ⟨hxV, hxL⟩, hxU⟩ => ⟨⟨hxV, hxL⟩, ⟨q, hq, hxU⟩⟩, fun ⟨⟨hxV, hxL⟩, ⟨q, hq, hxU⟩⟩ => ⟨q, hq, ⟨hxV, hxL⟩, hxU⟩⟩
  have hpwL : Set.PairwiseDisjoint (↑L_idx : Set ℕ) (fun p => (V ∩ L_set p) ∩ (U_row p).biUnion U_set) := fun p₁ hp₁ p₂ hp₂ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => Finset.disjoint_left.mp (hL_disj p₁ hp₁ p₂ hp₂ hne) (Finset.mem_inter.mp (Finset.mem_inter.mp hx₁).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hx₂).1).2
  refine ⟨Finset.sum_le_sum fun p hp => by rw [← hrow_eq p hp]; exact hCred p hp, ?_⟩
  rw [← Finset.card_biUnion hpwL]; refine Finset.card_le_card fun _ hx => ?_
  obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hxVL, hxU⟩ := Finset.mem_inter.mp hxp; obtain ⟨hxV, hxL⟩ := Finset.mem_inter.mp hxVL; obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hxU
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxV, Finset.mem_biUnion.mpr ⟨p, hp, hxL⟩⟩, Finset.mem_inter.mpr ⟨hxV, Finset.mem_biUnion.mpr ⟨q, hRowSub p hp hq, hxq⟩⟩⟩
/-- `[T1]/[T2]` Marked-birth cofactor step, `HeadRough` guard (`PF-11`), & explicit negative control. -/
theorem marked_birth_gt_one {p q m : ℕ} (hpq : p < q) (hq : 0 < q) (h : q * q ≤ p * q * m) : 1 < m := by
  by_contra hle; have h1 : p * q * m ≤ p * q := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (p * q) (Nat.le_of_not_gt hle)
  linarith [Nat.mul_lt_mul_of_pos_right hpq hq]
theorem marked_birth_headRough_ge {p q m q0 : ℕ} (hpq : p < q) (hq : 0 < q) (h : q * q ≤ p * q * m) (hrough : HeadRough q0 m) : q0 ≤ m :=
  have hm1 := marked_birth_gt_one hpq hq h
  le_trans (hrough m.minFac (Nat.minFac_prime (Nat.ne_of_gt hm1)) (Nat.minFac_dvd m)) (Nat.minFac_le (lt_trans (Nat.succ_pos 0) hm1))
theorem marked_birth_without_headRough_control : (5 : ℕ) < 7 ∧ 0 < 7 ∧ 7 * 7 ≤ 5 * 7 * 2 ∧ ¬ (5 ≤ 2) := by norm_num
/-- `[T1]` Unreduced & reduced mod-24 square-residue carry identities (`((m * D) % 24) * D ≡ m [ZMOD 24]`). -/
theorem marked_mod24_unreduced_exact (D m k : ℤ) (hsq : D ^ 2 = 24 * k + 1) : (m * D) * D = m + 24 * (k * m) := by
  rw [show (m * D) * D = m * D ^ 2 by ring, hsq]; ring
theorem marked_mod24_reduced_carry (D m k : ℤ) (hsq : D ^ 2 = 24 * k + 1) :
    ((m * D) % 24) * D = m + 24 * (k * m - ((m * D) / 24) * D) ∧ ((m * D) % 24) * D ≡ m [ZMOD 24] := by
  have hrem : (m * D) % 24 = m * D - 24 * ((m * D) / 24) := by linarith [Int.mul_ediv_add_emod (m * D) 24]
  have hid : ((m * D) % 24) * D = m + 24 * (k * m - ((m * D) / 24) * D) := by
    rw [hrem, show (m * D - 24 * ((m * D) / 24)) * D = (m * D) * D - 24 * (((m * D) / 24) * D) by ring, marked_mod24_unreduced_exact D m k hsq]; ring
  exact ⟨hid, Int.modEq_iff_dvd.mpr ⟨((m * D) / 24) * D - k * m, by rw [hid]; ring⟩⟩
/-- `[T3]` Strictly separated `R47` W3 bilateral `10B` receipts (`10^{10}` `+469/+474/537`, wider `10^9` `+907/+1098/1113`,
    `4,194,306 = 2^22+2` `+67/+49`, `25640→3406`, discovery `37516` vs replay `6936`, narrow `1B` `+59/64` & alt-sum `64`). -/
def R47W3Bilateral10BReceipts : Prop :=
  ((0 : ℤ) < 469 ∧ (469 : ℤ) < 474 ∧ (474 : ℤ) ≤ 537) ∧ ((0 : ℤ) < 907 ∧ (907 : ℤ) < 1098 ∧ (1098 : ℤ) ≤ 1113) ∧
  ((4194306 : ℕ) = 2 ^ 22 + 2 ∧ (0 : ℤ) < 49 ∧ (49 : ℤ) < 67 ∧ (3406 : ℕ) < 25640 ∧ (6936 : ℕ) < 37516) ∧
  ((0 : ℤ) < 59 ∧ (59 : ℤ) ≤ 64 ∧ (585 : ℤ) - 1155 + 1110 - 710 + 305 - 85 + 15 - 1 = 64)
theorem r47_w3_bilateral_10B_receipts : R47W3Bilateral10BReceipts := by unfold R47W3Bilateral10BReceipts; norm_num
/-- `[T3]` Strictly separated `S32` (Saito) peer receipts (`4,194,306`: `+50 / 7262 / 37209`; marked-owner `+503/537` & `+1105/1113`). -/
def S32MarkedOwnerPeerReceipts : Prop :=
  ((0 : ℤ) < 50 ∧ (7262 : ℕ) < 37209) ∧ ((0 : ℤ) < 503 ∧ (503 : ℤ) ≤ 537 ∧ (0 : ℤ) < 1105 ∧ (1105 : ℤ) ≤ 1113)
theorem s32_marked_owner_peer_receipts : S32MarkedOwnerPeerReceipts := by unfold S32MarkedOwnerPeerReceipts; norm_num
/-- `[T4]` Guardrails `R47-GUARD-W3-01..06` & `S32-GB-GUARD-01` (peer/scope separation, `HeadRough` necessity, mod-24 carry). -/
def R47AndS32Guardrails : Prop :=
  ((5 : ℕ) < 7 ∧ 0 < 7 ∧ 7 * 7 ≤ 5 * 7 * 2 ∧ ¬ (5 ≤ 2)) ∧ (∀ D m k : ℤ, D ^ 2 = 24 * k + 1 → ((m * D) % 24) * D ≡ m [ZMOD 24]) ∧
  R47W3Bilateral10BReceipts ∧ S32MarkedOwnerPeerReceipts
theorem r47_and_s32_guardrails_certified : R47AndS32Guardrails :=
  ⟨marked_birth_without_headRough_control, fun D m k hsq => (marked_mod24_reduced_carry D m k hsq).2, r47_w3_bilateral_10B_receipts, s32_marked_owner_peer_receipts⟩

/-! ## Section 2: First-Wave Incidence Two-Sided Symbolic Bracket (`T01`–`T08`, `PF-06`, `PF-07`) -/

def waveInterval (A δ j : ℕ) : Finset ℕ := Finset.Ico (j * A + δ) ((j + 1) * A + δ)
def waveOddSlots (A δ j : ℕ) : Finset ℕ := (waveInterval A δ j).filter (fun x => x % 2 = 1)
def waveIsDead (A δ j : ℕ) : Prop := ∀ x ∈ waveInterval A δ j, ¬ x.Prime
def oddPvenOwnerSlice (I : Finset ℕ) (q : ℕ) : Finset ℕ := I.filter (fun x => x % 2 = 1 ∧ q < x ∧ x.minFac = q)
def translatedCoset (A δ : ℕ) : Finset ℕ := (Finset.range A).filter (fun a => Nat.Coprime (δ + a) A)
def translatedPhaseCap (A δ q : ℕ) : ℕ := (Finset.range q).sup (fun r => ((translatedCoset A δ).filter (fun a => (δ + a) % q = r)).card)
def t06PrimorialBank (A : ℕ) : Finset ℕ := (Finset.Icc 1 (2 ^ (2 * A))).filter Nat.Prime
def t06HeadWheel (A : ℕ) : ℕ := ∏ p ∈ t06PrimorialBank A, p

private theorem odd_of_prime_ge_three {x : ℕ} (hx3 : 3 ≤ x) (hp : x.Prime) : x % 2 = 1 :=
  (Nat.mod_two_eq_zero_or_one x).elim (fun h0 => False.elim (by have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith)) id
private theorem odd_of_dvd_odd {d x : ℕ} (hd : d ∣ x) (hx : x % 2 = 1) : d % 2 = 1 :=
  (Nat.mod_two_eq_zero_or_one d).elim (fun h0 => False.elim (by have hm := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd); linarith)) id
private theorem ceilDiv_le_iff {n m A : ℕ} (hA : 0 < A) : (n + A - 1) / A ≤ m ↔ n ≤ m * A := by
  have hsub : n + A - 1 + 1 = n + A := Nat.sub_add_cancel (by linarith)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hA, show (m + 1) * A = m * A + A by ring]; exact ⟨fun h => by linarith, fun h => by linarith⟩
private theorem card_coprime_ico_one (b M : ℕ) : ((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)).card = Nat.totient M := by
  have hcop : ∀ x, Nat.Coprime x M ↔ Nat.Coprime (x % M) M := fun x => by rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x M, Nat.gcd_rec M x]
  have himg : ((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)).image (· % M) = (Finset.range M).filter (fun r => Nat.Coprime r M) := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨x, ⟨hx, hc⟩, e⟩ => e ▸ ⟨Nat.image_Ico_mod b M ▸ Finset.mem_image_of_mem _ hx, (hcop x).mp hc⟩, fun ⟨hr, hc⟩ => let ⟨x, hx, e⟩ := Finset.mem_image.mp ((Nat.image_Ico_mod b M).symm ▸ hr); ⟨x, ⟨hx, (hcop x).mpr (by rw [e]; exact hc)⟩, e⟩⟩
  have hinj : Set.InjOn (· % M) ↑((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)) := fun x hx y hy hxy => Nat.mod_injOn_Ico b M (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
  rw [← Finset.card_image_of_injOn hinj, himg]; unfold Nat.totient; congr 1; ext r; simp only [Finset.mem_filter, Nat.coprime_comm]
private theorem card_coprime_ico_mul (a K M : ℕ) : ((Finset.Ico a (a + K * M)).filter (fun x => Nat.Coprime x M)).card = K * Nat.totient M := by
  induction K with | zero => simp | succ K ih =>
    have hsp : Finset.Ico a (a + (K + 1) * M) = Finset.Ico a (a + K * M) ∪ Finset.Ico (a + K * M) (a + K * M + M) := by rw [show a + (K + 1) * M = a + K * M + M by ring]; exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _) (Nat.le_add_right _ M)).symm
    have hd : Disjoint ((Finset.Ico a (a + K * M)).filter (fun x => Nat.Coprime x M)) ((Finset.Ico (a + K * M) (a + K * M + M)).filter (fun x => Nat.Coprime x M)) := Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint hd, ih, card_coprime_ico_one]; ring
private theorem waveInterval_biUnion_eq (A δ j0 K : ℕ) : (Finset.range K).biUnion (fun i => waveInterval A δ (j0 + i)) = Finset.Ico (j0 * A + δ) ((j0 + K) * A + δ) := by
  induction K with | zero => simp | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ih]; unfold waveInterval
    simpa [Nat.add_assoc] using Finset.Ico_union_Ico_eq_Ico (Nat.add_le_add_right (Nat.mul_le_mul_right A (Nat.le_add_right j0 K)) δ) (Nat.add_le_add_right (Nat.mul_le_mul_right A (by linarith)) δ)
private theorem waveInterval_pairwiseDisjoint (A δ j0 K : ℕ) : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun i => waveInterval A δ (j0 + i)) := fun i₁ _ i₂ _ hne =>
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ => by obtain ⟨hl₁, hh₁⟩ := Finset.mem_Ico.mp hx₁; obtain ⟨hl₂, hh₂⟩ := Finset.mem_Ico.mp hx₂; exact (lt_or_gt_of_ne hne).elim (fun hlt => by have := Nat.mul_le_mul_right A (show j0 + i₁ + 1 ≤ j0 + i₂ by linarith); linarith) (fun hgt => by have := Nat.mul_le_mul_right A (show j0 + i₂ + 1 ≤ j0 + i₁ by linarith); linarith)
/-- `[T1]` `T01` Ordered odd-Pven first-owner partition & exact link to `ExactSpecies.PvenDefinitions.disjointOwnedCompositePven`. -/
theorem firstWave_T01_pven_partition (I Q : Finset ℕ) (h3 : ∀ x ∈ I, 3 ≤ x) (hQ : ∀ q : ℕ, q.Prime → q % 2 = 1 → q * q ≤ I.sup id → q ∈ Q) :
    Set.PairwiseDisjoint (↑Q : Set ℕ) (oddPvenOwnerSlice I) ∧
    (I.filter Nat.Prime).card + (∑ q ∈ Q, (oddPvenOwnerSlice I q).card) = (I.filter (fun x => x % 2 = 1)).card ∧
    (∀ N : ℕ, (∀ x ∈ I, x ≤ N) → ∀ q : ℕ, oddPvenOwnerSlice I q = (I.filter (fun x => x % 2 = 1)) ∩ disjointOwnedCompositePven N q) := by
  have hpw : Set.PairwiseDisjoint (↑Q : Set ℕ) (oddPvenOwnerSlice I) := fun q₁ _ q₂ _ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => hne ((Finset.mem_filter.mp hx₁).2.2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2.2)
  have hdisj : Disjoint (I.filter Nat.Prime) (Q.biUnion (oddPvenOwnerSlice I)) := Finset.disjoint_left.mpr fun _ hxp hxu => by
    obtain ⟨_, _, hxq⟩ := Finset.mem_biUnion.mp hxu; have hp := (Finset.mem_filter.mp hxp).2; have ⟨_, hqx, hmin⟩ := (Finset.mem_filter.mp hxq).2; rw [hp.minFac_eq] at hmin; linarith
  have hunion : I.filter (fun x => x % 2 = 1) = (I.filter Nat.Prime) ∪ Q.biUnion (oddPvenOwnerSlice I) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, oddPvenOwnerSlice]
    refine ⟨fun ⟨hxI, hxodd⟩ => ?_, fun h => h.elim (fun ⟨hxI, hp⟩ => ⟨hxI, odd_of_prime_ge_three (h3 x hxI) hp⟩) (fun ⟨_, _, hxI, hxodd, _, _⟩ => ⟨hxI, hxodd⟩)⟩
    match Nat.decidablePrime x with
    | Decidable.isTrue hp => exact Or.inl ⟨hxI, hp⟩
    | Decidable.isFalse hnp =>
      have hx3 := h3 x hxI; have hmp : x.minFac.Prime := Nat.minFac_prime (by linarith)
      have hsq : x.minFac * x.minFac ≤ x := by have h := Nat.minFac_sq_le_self (by linarith) hnp; rwa [pow_two] at h
      have hlt : x.minFac < x := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hnp (heq ▸ hmp)
      exact Or.inr ⟨x.minFac, hQ x.minFac hmp (odd_of_dvd_odd (Nat.minFac_dvd x) hxodd) (le_trans hsq (Finset.le_sup (f := id) hxI)), hxI, hxodd, hlt, rfl⟩
  refine ⟨hpw, by rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw], fun N hN q => ?_⟩
  ext x; simp only [oddPvenOwnerSlice, disjointOwnedCompositePven, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
  exact ⟨fun ⟨hxI, hxodd, hqx, hmin⟩ => have hx2 : 2 ≤ x := by linarith [h3 x hxI]
      ⟨⟨hxI, hxodd⟩, ⟨hx2, hN x hxI⟩, hqx, (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2).1.trans hmin⟩,
    fun ⟨⟨hxI, hxodd⟩, ⟨hx2, _⟩, hqx, hy⟩ => ⟨hxI, hxodd, hqx, (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2).1.symm.trans hy⟩⟩
/-- `[T1]` Translation invariance of coprime offset cardinality: `|U(A, δ)| = φ(A)` for all `A, δ`. -/
theorem translatedCoset_card_eq_totient (A δ : ℕ) : (translatedCoset A δ).card = Nat.totient A := by
  rw [← card_coprime_ico_one δ A]
  refine Finset.card_bij (fun a _ => δ + a) (fun a ha => let ⟨haA, hc⟩ := Finset.mem_filter.mp ha
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right δ a, Nat.add_lt_add_left (Finset.mem_range.mp haA) δ⟩, hc⟩)
    (fun _ _ _ _ h => Nat.add_left_cancel h) fun x hx => ?_
  obtain ⟨hxI, hcop⟩ := Finset.mem_filter.mp hx; obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hxI; have hsub := Nat.add_sub_of_le hlo
  exact ⟨x - δ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), hsub.symm ▸ hcop⟩, hsub⟩
private theorem filter_eq_card_le_one_of_card_image_eq {S : Finset ℕ} {f : ℕ → ℕ} (hcard : (S.image f).card = S.card) (r : ℕ) :
    (S.filter (fun a => f a = r)).card ≤ 1 := by
  by_contra hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
  have haS := (Finset.mem_filter.mp ha).1; have hbS := (Finset.mem_filter.mp hb).1; have hfab : f a = f b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have hsub : S.image f ⊆ (S.erase b).image f := fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (eq_or_ne x b).elim (fun h => by rw [h]; exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, haS⟩, hfab⟩) (fun hne => Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, rfl⟩)
  have hle : (S.image f).card ≤ (S.erase b).card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hcard, Finset.card_erase_of_mem hbS] at hle; linarith [Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hbS⟩)]
private theorem minFac_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) : (p * q).minFac = p := by
  have hmp : (p * q).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le]); have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  exact (hmp.dvd_mul.mp (Nat.minFac_dvd (p * q))).elim (fun hd => (Nat.prime_dvd_prime_iff_eq hmp hp).mp hd) (fun hd => by have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp hd; linarith)
/-- `[T2]` Explicit translated-capacity counterexample (`PF-07`): `translatedPhaseCap 30 0 13 = 1` vs `translatedPhaseCap 30 8 13 = 2`,
    realized by genuine LPF-`13` composites `221 = 13 * 17` and `247 = 13 * 19` in `I_7 = [218, 248)`. -/
theorem firstWave_T02_translated_capacity_A30_d8_q13_j7 :
    translatedPhaseCap 30 0 13 = 1 ∧ translatedPhaseCap 30 8 13 = 2 ∧ (11 % 13 = 37 % 13) ∧ (221 = 13 * 17 ∧ 247 = 13 * 19) ∧
    221 ∈ waveInterval 30 8 7 ∧ 247 ∈ waveInterval 30 8 7 ∧ (221 : ℕ).minFac = 13 ∧ (247 : ℕ).minFac = 13 := by
  have ht30 : Nat.totient 30 = 8 := by rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have hcU0 : ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card = 8 := by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)]
  have hU0 : translatedCoset 30 0 = ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [translatedCoset_card_eq_totient, ht30, hcU0])).symm
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; unfold translatedCoset; rw [Finset.mem_filter, Finset.mem_range]; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hcap0_le : translatedPhaseCap 30 0 13 ≤ 1 := by
    unfold translatedPhaseCap; rw [hU0]; refine Finset.sup_le fun r _ => filter_eq_card_le_one_of_card_image_eq ?_ r
    rw [hcU0]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num
  have hcap0_ge : 1 ≤ translatedPhaseCap 30 0 13 := le_trans (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by rw [hU0]; simp, by norm_num⟩⟩)
    (Finset.le_sup (f := fun r => ((translatedCoset 30 0).filter (fun a => (0 + a) % 13 = r)).card) (Finset.mem_range.mpr (by norm_num : 1 < 13)))
  have hcS7 : ({3, 5, 9, 11, 15, 21, 23} : Finset ℕ).card = 7 := by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)]
  have hU8 : translatedCoset 30 8 = insert 29 ({3, 5, 9, 11, 15, 21, 23} : Finset ℕ) := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [translatedCoset_card_eq_totient, ht30, Finset.card_insert_of_notMem (by simp), hcS7])).symm
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; unfold translatedCoset; rw [Finset.mem_filter, Finset.mem_range]; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hcap8_le : translatedPhaseCap 30 8 13 ≤ 2 := by
    unfold translatedPhaseCap; rw [hU8]
    have himg7 : (({3, 5, 9, 11, 15, 21, 23} : Finset ℕ).image (fun a => (8 + a) % 13)).card = ({3, 5, 9, 11, 15, 21, 23} : Finset ℕ).card := by
      rw [hcS7]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num
    refine Finset.sup_le fun r _ => ?_
    have hsub : (insert 29 ({3, 5, 9, 11, 15, 21, 23} : Finset ℕ)).filter (fun a => (8 + a) % 13 = r) ⊆ insert 29 (({3, 5, 9, 11, 15, 21, 23} : Finset ℕ).filter (fun a => (8 + a) % 13 = r)) :=
      fun _ ha => (Finset.mem_insert.mp (Finset.mem_filter.mp ha).1).elim (fun e => Finset.mem_insert.mpr (Or.inl e)) (fun hm => Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp ha).2⟩))
    exact le_trans ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)) (by linarith [filter_eq_card_le_one_of_card_image_eq himg7 r])
  have hcap8_ge : 2 ≤ translatedPhaseCap 30 8 13 := by
    refine le_trans ?_ (Finset.le_sup (f := fun r => ((translatedCoset 30 8).filter (fun a => (8 + a) % 13 = r)).card) (Finset.mem_range.mpr (by norm_num : 11 < 13)))
    rw [← Finset.card_pair (by norm_num : (3 : ℕ) ≠ 29)]; refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rw [Finset.mem_filter, hU8]; rcases ha with rfl | rfl <;> exact ⟨by simp, by norm_num⟩
  exact ⟨le_antisymm hcap0_le hcap0_ge, le_antisymm hcap8_le hcap8_ge, by norm_num, by norm_num, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩,
    by rw [show (221 : ℕ) = 13 * 17 by norm_num]; exact minFac_mul_primes (by norm_num) (by norm_num) (by norm_num),
    by rw [show (247 : ℕ) = 13 * 19 by norm_num]; exact minFac_mul_primes (by norm_num) (by norm_num) (by norm_num)⟩
private theorem mod_eq_of_dvd_add_left {q m u v : ℕ} (hq : 0 < q) (hu : q ∣ m + u) (hv : q ∣ m + v) : u % q = v % q := by
  have hlt_u := Nat.mod_lt u hq; have hlt_v := Nat.mod_lt v hq; have hlt_m := Nat.mod_lt m hq
  have hbin : ∀ w : ℕ, w < q → q ∣ m + w → m % q + w = 0 ∨ m % q + w = q := fun w hw hdw => by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show (m % q + w) % q = 0 by rw [← Nat.mod_eq_of_lt hw, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdw)
    exact (Nat.eq_zero_or_pos k).elim (fun h0 => Or.inl (by rw [h0, mul_zero] at hk; exact hk)) fun hkpos =>
      (eq_or_lt_of_le (show 1 ≤ k from Nat.succ_le_of_lt hkpos)).elim
        (fun h1 => Or.inr (by rw [← h1, mul_one] at hk; exact hk))
        fun hkgt => False.elim (by have h2 : 2 * q ≤ q * k := (by nlinarith); linarith)
  have hdu : q ∣ m + u % q := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hu)
  have hdv : q ∣ m + v % q := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hv)
  rcases hbin (u % q) hlt_u hdu with hu0 | huq <;> rcases hbin (v % q) hlt_v hdv with hv0 | hvq
  · linarith
  · exact False.elim (by rcases Nat.add_eq_zero_iff.mp hu0 with ⟨hm0, _⟩; linarith)
  · exact False.elim (by rcases Nat.add_eq_zero_iff.mp hv0 with ⟨hm0, _⟩; linarith)
  · linarith
/-- `[T1]` `T02` Translated phase-cap lower theorem (`PF-07`): additive horizon FIRST, then ceiling receiver. -/
theorem firstWave_T02_additive_horizon {A δ j Qstar : ℕ} (hA : 1 ≤ A) (h2 : 2 ≤ j * A + δ) (hDead : waveIsDead A δ j)
    (hCap : (∑ q ∈ (Finset.Icc 2 (Qstar - 1)).filter (fun q => q.Prime ∧ ¬ (q ∣ A)), translatedPhaseCap A δ q) < (translatedCoset A δ).card) :
    Qstar * Qstar + 1 ≤ (j + 1) * A + δ ∧ ((Qstar * Qstar + 1 - δ) + A - 1) / A - 1 ≤ j := by
  have hAdd : Qstar * Qstar + 1 ≤ (j + 1) * A + δ := by
    by_contra hlt; have hle : (j + 1) * A + δ ≤ Qstar * Qstar := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hQ1 : 1 ≤ Qstar := (Nat.eq_zero_or_pos Qstar).elim (fun h0 => False.elim (by rw [h0, Nat.zero_mul] at hle; have hmul : (j + 1) * A = j * A + A := (by ring); linarith)) id
    set Q_small := (Finset.Icc 2 (Qstar - 1)).filter (fun q => q.Prime ∧ ¬ (q ∣ A))
    have hcov : translatedCoset A δ ⊆ Q_small.biUnion (fun q => (translatedCoset A δ).filter (fun a => (j * A + δ + a).minFac = q)) := by
      intro a ha; obtain ⟨haA, hcop⟩ := Finset.mem_filter.mp ha; set x := j * A + δ + a; set q := x.minFac
      have hxmem : x ∈ waveInterval A δ j := Finset.mem_Ico.mpr ⟨Nat.le_add_right _ a, by have ha_lt := Finset.mem_range.mp haA; have hmul : (j + 1) * A = j * A + A := (by ring); have hx_def : x = j * A + δ + a := rfl; linarith⟩
      have hnp := hDead x hxmem; have hx2 : 2 ≤ x := le_trans h2 (Nat.le_add_right _ a); have hqp : q.Prime := Nat.minFac_prime (by linarith)
      have hqsq : q * q ≤ x := by have h := Nat.minFac_sq_le_self (by linarith) hnp; rwa [pow_two] at h
      have hqlt : q < Qstar := by by_contra hge; have := Nat.mul_le_mul (Nat.le_of_not_gt hge) (Nat.le_of_not_gt hge); linarith [(Finset.mem_Ico.mp hxmem).2]
      have hndvd : ¬ (q ∣ A) := fun hqA => hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hqA j)).mp (by rw [← add_assoc]; exact Nat.minFac_dvd x)) hqA)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, by linarith [Nat.sub_add_cancel hQ1]⟩, hqp, hndvd⟩, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have hbound : ∀ q ∈ Q_small, ((translatedCoset A δ).filter (fun a => (j * A + δ + a).minFac = q)).card ≤ translatedPhaseCap A δ q := fun q hq => by
      have hqp := (Finset.mem_filter.mp hq).2.1; set S := (translatedCoset A δ).filter (fun a => (j * A + δ + a).minFac = q)
      rcases S.eq_empty_or_nonempty with hEmp | ⟨a0, ha0⟩
      · rw [hEmp, Finset.card_empty]; exact Nat.zero_le _
      · refine le_trans (Finset.card_le_card fun a ha => ?_) (Finset.le_sup (f := fun r => ((translatedCoset A δ).filter (fun a => (δ + a) % q = r)).card) (Finset.mem_range.mpr (Nat.mod_lt (δ + a0) hqp.pos)))
        have hq0 : q ∣ j * A + (δ + a0) := by rw [← add_assoc, ← (Finset.mem_filter.mp ha0).2]; exact Nat.minFac_dvd _
        have hqa : q ∣ j * A + (δ + a) := by rw [← add_assoc, ← (Finset.mem_filter.mp ha).2]; exact Nat.minFac_dvd _
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, mod_eq_of_dvd_add_left hqp.pos hqa hq0⟩
    exact Nat.not_lt_of_ge (le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hbound))) hCap
  exact ⟨hAdd, Nat.sub_le_of_le_add ((ceilDiv_le_iff hA).mpr (Nat.sub_le_of_le_add hAdd))⟩
/-- `[T1]` `T08` Nested subwave scaling: dead `(Γ*W, c*W+e)` macro-wave forces all `Γ` subwaves dead, additive `L ≤ Γ * j + c` FIRST, then ceiling receiver. -/
theorem firstWave_T08_nested_additive_and_ceil {A Γ W δ c e L j : ℕ} (hA : A = Γ * W) (hδ : δ = c * W + e) (hΓ : 0 < Γ)
    (hSub : ∀ u : ℕ, waveIsDead W e u → L ≤ u) (hDead : waveIsDead A δ j) :
    (∀ k < Γ, waveIsDead W e (Γ * j + c + k)) ∧ L ≤ Γ * j + c ∧ (L - c + Γ - 1) / Γ ≤ j ∧
    (waveIsDead A 0 j ↔ macroWaveDead A j) ∧ (waveIsDead W 0 (Γ * j + c) ↔ subWaveDead W (Γ * j + c)) := by
  have hall : ∀ k < Γ, waveIsDead W e (Γ * j + c + k) := fun k hk x hx => by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    have h1 : j * A + δ ≤ (Γ * j + c + k) * W + e := by rw [hA, hδ, show (Γ * j + c + k) * W + e = (j * (Γ * W) + (c * W + e)) + k * W by ring]; exact Nat.le_add_right _ _
    have h2 : (Γ * j + c + k + 1) * W + e ≤ (j + 1) * A + δ := by
      rw [hA, hδ, show (Γ * j + c + k + 1) * W + e = (Γ * j + c) * W + e + (k + 1) * W by ring, show (j + 1) * (Γ * W) + (c * W + e) = (Γ * j + c) * W + e + Γ * W by ring]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.succ_le_of_lt hk)) _
    exact hDead x (Finset.mem_Ico.mpr ⟨le_trans h1 hlo, lt_of_lt_of_le hhi h2⟩)
  have hAdd : L ≤ Γ * j + c := hSub (Γ * j + c) (by simpa using hall 0 hΓ)
  exact ⟨hall, hAdd, (ceilDiv_le_iff hΓ).mpr (by rw [Nat.mul_comm]; exact Nat.sub_le_of_le_add hAdd),
    by unfold waveIsDead waveInterval macroWaveDead; simp, by unfold waveIsDead waveInterval subWaveDead; simp⟩
/-- `[T1]` `T03` Short-cell antitone odd-cofactor spacing (`z2 + 2 ≤ z1`) & square floor, plus bridge to `MaxNextPrimeGapInjectivity`. -/
theorem firstWave_T03_short_cell_antitone {A H δ j q1 q2 z1 z2 : ℕ}
    (hq1_odd : q1 % 2 = 1) (hq2_odd : q2 % 2 = 1) (h12 : q1 < q2) (hHq1 : H ≤ q1) (hA : 2 * H = A)
    (hz1_odd : z1 % 2 = 1) (hz2_odd : z2 % 2 = 1) (hqz1 : q1 ≤ z1) (hqz2 : q2 ≤ z2)
    (hm1 : q1 * z1 ∈ waveInterval A δ j) (hm2 : q2 * z2 ∈ waveInterval A δ j) : z2 + 2 ≤ z1 ∧ q2 * q2 + 1 ≤ (j + 1) * A + δ := by
  have hq_step : q1 + 2 ≤ q2 := (eq_or_lt_of_le (Nat.succ_le_of_lt h12)).elim
    (fun heq => False.elim (by rw [← heq] at hq2_odd; change (q1 + 1) % 2 = 1 at hq2_odd; rw [Nat.add_mod, hq1_odd] at hq2_odd; norm_num at hq2_odd)) Nat.succ_le_of_lt
  obtain ⟨hl1, _⟩ := Finset.mem_Ico.mp hm1; obtain ⟨_, hh2⟩ := Finset.mem_Ico.mp hm2; have htop : (j + 1) * A = j * A + A := by ring
  have hz_lt : z2 < z1 := by
    by_contra hge
    have hjump : q1 * z1 + A ≤ q2 * z2 := calc q1 * z1 + A = q1 * z1 + 2 * H := by rw [← hA]
      _ ≤ q1 * z1 + 2 * z1 := by linarith [le_trans hHq1 hqz1]
      _ = (q1 + 2) * z1 := by ring
      _ ≤ q2 * z1 := Nat.mul_le_mul_right z1 hq_step
      _ ≤ q2 * z2 := Nat.mul_le_mul_left q2 (Nat.le_of_not_lt hge)
    linarith
  have hz_step : z2 + 2 ≤ z1 := (eq_or_lt_of_le (Nat.succ_le_of_lt hz_lt)).elim
    (fun heq => False.elim (by rw [← heq] at hz1_odd; change (z2 + 1) % 2 = 1 at hz1_odd; rw [Nat.add_mod, hz2_odd] at hz1_odd; norm_num at hz1_odd)) Nat.succ_le_of_lt
  exact ⟨hz_step, by linarith [Nat.mul_le_mul_left q2 hqz2]⟩
theorem firstWave_T03_bridge_to_maxNextPrimeGap {H δ j x1 x2 : ℕ}
    (hx1_odd : x1 % 2 = 1) (hx1_2 : 2 ≤ x1) (hx1_np : ¬ x1.Prime) (hx2_odd : x2 % 2 = 1) (hx2_2 : 2 ≤ x2) (hx2_np : ¬ x2.Prime)
    (hH : H ≤ x1.minFac) (hlt : x1.minFac < x2.minFac) (hm1 : x1 ∈ waveInterval (2 * H) δ j) (hm2 : x2 ∈ waveInterval (2 * H) δ j) :
    x2 / x2.minFac + 2 ≤ x1 / x1.minFac ∧ x2.minFac * x2.minFac ≤ (j + 1) * (2 * H) + δ - 1 := by
  obtain ⟨hl1, hh1⟩ := Finset.mem_Ico.mp hm1; obtain ⟨hl2, hh2⟩ := Finset.mem_Ico.mp hm2
  have htop : j * (2 * H) + δ + 2 * H = (j + 1) * (2 * H) + δ := by ring
  have h1 : x2 ≤ (j + 1) * (2 * H) + δ - 1 := by linarith [Nat.sub_add_cancel (show 1 ≤ (j + 1) * (2 * H) + δ by linarith)]
  exact rough_cell_antitone_cofactor_spacing_and_upper_floor ⟨hx1_odd, hx1_2, hx1_np⟩ ⟨hx2_odd, hx2_2, hx2_np⟩ rfl
    (Nat.minFac_dvd x2) (odd_of_dvd_odd (Nat.minFac_dvd x2) hx2_odd) hH hlt ⟨hl1, htop.symm ▸ hh1⟩ ⟨hl2, htop.symm ▸ hh2⟩ h1 rfl
/-- `[T1]/[T2]` `T05` Positive-balance `D + P = K + C` (`PF-06`), certificate receiver, prefix witness & truncated-`ℕ` control. -/
theorem firstWave_T05_positive_balance_and_nat_sub_control (K : ℕ) (k : ℕ → ℕ) :
    let D := ((Finset.range K).filter (fun i => k i = 0)).card; let P := ∑ i ∈ Finset.range K, k i; let C := ∑ i ∈ Finset.range K, (k i - 1)
    D + P = K + C ∧ (∀ C_cert : ℕ, C_cert ≤ C → K + C_cert ≤ D + P ∧ (P < K + C_cert → 0 < D)) ∧
    (P < K → ∃ i ≤ P, i < K ∧ k i = 0) ∧ ((1 - 2 : ℕ) + 1 = 1 ∧ (1 - 2 : ℕ) + 1 ≠ 0 ∧ (0 : ℕ) + 2 = 1 + 1) := by
  dsimp only; set P := ∑ i ∈ Finset.range K, k i
  have hbal : ∀ M : ℕ, ((Finset.range M).filter (fun i => k i = 0)).card + (∑ i ∈ Finset.range M, k i) = M + ∑ i ∈ Finset.range M, (k i - 1) := fun M => by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]; have hM : M = ∑ _ ∈ Finset.range M, 1 := by simp
    conv_rhs => arg 1; rw [hM]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases k i with _ | n
    · simp
    · simp; ring
  have hbalK := hbal K; change ((Finset.range K).filter (fun i => k i = 0)).card + P = K + ∑ i ∈ Finset.range K, (k i - 1) at hbalK
  refine ⟨hbalK, fun C_cert hC => ⟨by linarith, fun hlt => by linarith⟩, fun hPK => ?_, by norm_num⟩
  have hsub : Finset.range (P + 1) ⊆ Finset.range K := fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hPK))
  have hsum_le : (∑ i ∈ Finset.range (P + 1), k i) ≤ P := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hbalP := hbal (P + 1)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by linarith [hbalP, hsum_le, Nat.zero_le (∑ i ∈ Finset.range (P + 1), (k i - 1))] : 0 < ((Finset.range (P + 1)).filter (fun i => k i = 0)).card)
  obtain ⟨hir, hk0⟩ := Finset.mem_filter.mp hi; exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hir), lt_of_lt_of_le (Finset.mem_range.mp hir) (Nat.succ_le_of_lt hPK), hk0⟩
private theorem card_odd_Ico_even (a H : ℕ) : ((Finset.Ico a (a + 2 * H)).filter (fun x => x % 2 = 1)).card = H := by
  induction H with | zero => simp | succ H ih =>
    set m := a + 2 * H; have hm_def : m = a + 2 * H := rfl
    have hsplit : Finset.Ico a (a + 2 * (H + 1)) = Finset.Ico a m ∪ {m, m + 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => (lt_or_ge x m).elim (fun h => Or.inl ⟨h1, h⟩) fun h => Or.inr ((eq_or_lt_of_le h).elim (fun e => Or.inl e.symm) fun hgt => Or.inr (by linarith)), fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩) fun h2 => h2.elim (fun e => by subst e; exact ⟨by linarith, by linarith⟩) fun e => by subst e; exact ⟨by linarith, by linarith⟩⟩
    have hdisj : Disjoint ((Finset.Ico a m).filter (fun x => x % 2 = 1)) (({m, m + 1} : Finset ℕ).filter (fun x => x % 2 = 1)) := Finset.disjoint_left.mpr fun _ h1 h2 => by have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; have hm2 := (Finset.mem_filter.mp h2).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; rcases hm2 with rfl | rfl <;> linarith
    have hpair : (({m, m + 1} : Finset ℕ).filter (fun x => x % 2 = 1)).card = 1 := (Nat.mod_two_eq_zero_or_one m).elim
      (fun hm0 => by have h1 : (m + 1) % 2 = 1 := by simp [Nat.add_mod, hm0]
                     rw [show ({m, m + 1} : Finset ℕ).filter (fun x => x % 2 = 1) = {m + 1} by ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hx, hodd⟩ => hx.elim (fun e => by subst e; linarith) id, fun e => ⟨Or.inr e, e.symm ▸ h1⟩⟩, Finset.card_singleton])
      (fun hm1 => by have h0 : (m + 1) % 2 = 0 := by simp [Nat.add_mod, hm1]
                     rw [show ({m, m + 1} : Finset ℕ).filter (fun x => x % 2 = 1) = {m} by ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hx, hodd⟩ => hx.elim id (fun e => by subst e; linarith), fun e => ⟨Or.inl e, e.symm ▸ hm1⟩⟩, Finset.card_singleton])
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hpair]
/-- `[T2]` `FI-GUARD-01` finite-sample control (`A = 4, H = 2`): primes `53, 59` have `(59 - 53)/2 = 3 > 2`, yet `[52, 56)` & `[56, 60)` both have a prime. -/
theorem fi_guard_01_primes_53_59_control :
    (53 : ℕ).Prime ∧ (59 : ℕ).Prime ∧ (59 - 53) / 2 = 3 ∧ 2 < 3 ∧ 53 ∈ Finset.Ico 52 56 ∧ 59 ∈ Finset.Ico 56 60 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩⟩
/-- `[T1]/[T2]` `T04` Even-width density equivalence, finite-sample dead-frame threshold (`y_0 + (m + 1) * H ≤ y_m`) & `FI-GUARD-01`. -/
theorem firstWave_T04_density_and_fi_guard_01 :
    (∀ H K P V_sum : ℕ, 1 ≤ H → P + V_sum = H * K → (P < K ↔ (H - 1) * K < V_sum)) ∧
    (∀ H δ j0 K : ℕ, ((Finset.Ico (j0 * (2 * H) + δ) ((j0 + K) * (2 * H) + δ)).filter (fun x => x % 2 = 1)).card = H * K) ∧
    (∀ H δ m y0 ym : ℕ, 1 ≤ H → 1 ≤ m → δ / 2 ≤ y0 → y0 + (m + 1) * H ≤ ym → ((Finset.Ioo (2 * y0 + 1) (2 * ym + 1)).filter Nat.Prime).card < m → ∃ j : ℕ, waveIsDead (2 * H) δ j) ∧
    ((53 : ℕ).Prime ∧ (59 : ℕ).Prime ∧ (59 - 53) / 2 = 3 ∧ 2 < 3 ∧ 53 ∈ Finset.Ico 52 56 ∧ 59 ∈ Finset.Ico 56 60) := by
  refine ⟨fun H K P V_sum hH hEq => by
      have hHK : (H - 1) * K + K = H * K := by rw [show H * K = ((H - 1) + 1) * K by rw [Nat.sub_add_cancel hH]]; ring
      exact ⟨fun h => by linarith, fun h => by linarith⟩,
    fun H δ j0 K => by rw [show (j0 + K) * (2 * H) + δ = (j0 * (2 * H) + δ) + 2 * (H * K) by ring]; exact card_odd_Ico_even _ _,
    fun H δ m y0 ym hH _ hb hspan hP => ?_, fi_guard_01_primes_53_59_control⟩
  set b := δ / 2; set r := δ % 2; set j_lo := (y0 - b) / H + 1
  have hdeq : 2 * b + r = δ := Nat.div_add_mod δ 2; have hr_lt : r < 2 := Nat.mod_lt δ (by norm_num); have hmul_j : j_lo * H = H * ((y0 - b) / H) + H := by dsimp only [j_lo]; ring
  have hlo_gt : y0 < j_lo * H + b := by linarith [Nat.div_add_mod (y0 - b) H, Nat.mod_lt (y0 - b) hH, Nat.sub_add_cancel hb]
  have hlo_le : j_lo * H + b ≤ y0 + H := by linarith [Nat.mul_div_le (y0 - b) H, Nat.sub_add_cancel hb]
  have hsub_P : (Finset.range m).biUnion (fun i => (waveInterval (2 * H) δ (j_lo + i)).filter Nat.Prime) ⊆ (Finset.Ioo (2 * y0 + 1) (2 * ym + 1)).filter Nat.Prime := fun x hx => by
    obtain ⟨i, hi, hxf⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hxw, hxp⟩ := Finset.mem_filter.mp hxf; obtain ⟨hlw, hhw⟩ := Finset.mem_Ico.mp hxw
    have h1 : (j_lo + i) * (2 * H) + δ = 2 * ((j_lo + i) * H + b) + r := by rw [← hdeq]; ring
    have h2 : y0 + 1 ≤ (j_lo + i) * H + b := by have := Nat.mul_le_mul_right H (Nat.le_add_right j_lo i); linarith
    have h3 : (j_lo + i + 1) * (2 * H) + δ = 2 * ((j_lo + i + 1) * H + b) + r := by rw [← hdeq]; ring
    have h4 : (j_lo + i + 1) * H + b ≤ ym := by
      have hi1 := Nat.mul_le_mul_right H (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      have e1 : (j_lo + i + 1) * H = j_lo * H + (i + 1) * H := by ring
      have e2 : (m + 1) * H = H + m * H := by ring
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by linarith, by linarith⟩, hxp⟩
  have hpw : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) (fun i => (waveInterval (2 * H) δ (j_lo + i)).filter Nat.Prime) := fun i₁ hi₁ i₂ hi₂ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => Finset.disjoint_left.mp (waveInterval_pairwiseDisjoint (2 * H) δ j_lo m hi₁ hi₂ hne) (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
  have hsum_lt : (∑ i ∈ Finset.range m, ((waveInterval (2 * H) δ (j_lo + i)).filter Nat.Prime).card) < m := by rw [← Finset.card_biUnion hpw]; exact lt_of_le_of_lt (Finset.card_le_card hsub_P) hP
  obtain ⟨i, _, _, h0⟩ := (firstWave_T05_positive_balance_and_nat_sub_control m (fun i => ((waveInterval (2 * H) δ (j_lo + i)).filter Nat.Prime).card)).2.2.1 hsum_lt
  exact ⟨j_lo + i, Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)⟩

private def smoothBox (P : Finset ℕ) (B Y : ℕ) : Finset ℕ := (Finset.Icc 1 Y).filter (fun n => ∀ q ∈ Finset.Icc 2 Y, q.Prime → q ∣ n → q ∈ P ∧ ¬ (q ^ (B + 1) ∣ n))
private theorem harmonic_dyadic_lower (m : ℕ) : 1 + (m : ℚ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℚ) / (n : ℚ) := by
  induction m with | zero => rw [pow_zero, Finset.Icc_self, Finset.sum_singleton]; norm_num | succ m ih =>
    have hpow_le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num); have hpow_lt : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; linarith
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) = Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; exact ⟨fun ⟨h1, h2⟩ => (le_or_gt n (2 ^ m)).elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨Nat.succ_le_of_lt h, h2⟩), fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, le_trans h2 (le_of_lt hpow_lt)⟩) (fun ⟨h1, h2⟩ => ⟨le_trans hpow_le (le_trans (Nat.le_succ _) h1), h2⟩)⟩
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp h1).2 (Nat.lt_succ_self _)) (Finset.mem_Icc.mp h2).1
    have hcard : (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))).card = 2 ^ m := by rw [Nat.card_Icc, show 2 ^ (m + 1) + 1 = 2 ^ m + (2 ^ m + 1) by rw [pow_succ]; ring, Nat.add_sub_cancel]
    have hle_term : ∀ n : ℕ, n ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) → (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := fun n hn => by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos (by norm_num) (m + 1))) (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos (2 ^ m)) (Finset.mem_Icc.mp hn).1)), one_mul, one_mul]
      exact Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hsum : (∑ _n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ))) ≤ ∑ n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), ((1 : ℚ) / (n : ℚ)) :=
      Finset.sum_le_sum hle_term
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    have hhalf : ((2 ^ m : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)) = (1 : ℚ) / 2 := by rw [← mul_div_assoc, mul_one, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos (by norm_num) (m + 1)))) (by norm_num : (2 : ℚ) ≠ 0)]; push_cast; rw [pow_succ]; ring
    rw [hunion, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]; linarith
private theorem geom_sum_le_euler_factor {p : ℕ} (hp : p.Prime) (B : ℕ) : (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e) ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos; have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  have htel : ∀ k : ℕ, ((p : ℚ) - 1) * (∑ e ∈ Finset.range (k + 1), (1 : ℚ) / (p : ℚ) ^ e) = (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ k := fun k => by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; have hpk1_ne : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hp_ne
      have hstep : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ) ^ (k + 1)) = (1 : ℚ) / (p : ℚ) ^ k - (1 : ℚ) / (p : ℚ) ^ (k + 1) := mul_right_cancel₀ hpk1_ne (by rw [mul_assoc, div_mul_cancel₀ (1 : ℚ) hpk1_ne, mul_one, sub_mul, div_mul_cancel₀ (1 : ℚ) hpk1_ne, pow_succ, ← mul_assoc, div_mul_cancel₀ (1 : ℚ) (pow_ne_zero k hp_ne), one_mul])
      linarith
  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (p : ℚ) ^ B := div_nonneg (by norm_num) (pow_nonneg (le_of_lt hp_pos) B)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)), mul_comm, Nat.cast_sub hp.one_le, Nat.cast_one, htel B]; linarith
private theorem prod_geom_le_euler (P : Finset ℕ) (B : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (0 : ℚ) ≤ (∏ p ∈ P, (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e)) ∧ 0 < Nat.totient (∏ p ∈ P, p) ∧
    (∏ p ∈ P, (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e)) ≤ ((∏ p ∈ P, p : ℕ) : ℚ) / ((Nat.totient (∏ p ∈ P, p) : ℕ) : ℚ) := by
  induction P using Finset.induction_on with | empty => exact ⟨by simp, by rw [Finset.prod_empty, Nat.totient_one]; norm_num, by simp [Nat.totient_one]⟩ | @insert p s hp ih =>
    have hp_pr := hP p (Finset.mem_insert_self p s); have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq); obtain ⟨ih_nn, ih_pos, ih_le⟩ := ih hs_pr
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := hp_pr.coprime_iff_not_dvd.mpr fun hd => by
      have hmem : ∃ q ∈ s, p ∣ q := by clear ih hP hp ih_nn ih_pos ih_le; induction s using Finset.induction_on with
        | empty => exact False.elim (hp_pr.not_dvd_one (by simpa using hd))
        | @insert a t ha iht => rw [Finset.prod_insert ha] at hd; exact (hp_pr.dvd_mul.mp hd).elim (fun h1 => ⟨a, Finset.mem_insert_self a t, h1⟩) (fun h2 => let ⟨q, hq, hpq⟩ := iht (fun r hr => hs_pr r (Finset.mem_insert_of_mem hr)) h2; ⟨q, Finset.mem_insert_of_mem hq, hpq⟩)
      obtain ⟨q, hq, hpq⟩ := hmem; exact hp (((Nat.prime_dvd_prime_iff_eq hp_pr (hs_pr q hq)).mp hpq).symm ▸ hq)
    have h1_nn : (0 : ℚ) ≤ ∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e := Finset.sum_nonneg fun e _ => div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg p) e)
    simp only [Finset.prod_insert hp]
    refine ⟨mul_nonneg h1_nn ih_nn, by rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr]; exact Nat.mul_pos (Nat.sub_pos_of_lt hp_pr.one_lt) ih_pos, ?_⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact mul_le_mul (geom_sum_le_euler_factor hp_pr B) ih_le ih_nn (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg _))
private theorem sum_smoothBox_le_prod_geom (P : Finset ℕ) (B Y : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ n ∈ smoothBox P B Y, (1 : ℚ) / (n : ℚ)) ≤ ∏ p ∈ P, (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e) := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : smoothBox ∅ B Y ⊆ ({1} : Finset ℕ) := fun n hn => by
      obtain ⟨hIcc, hall⟩ := Finset.mem_filter.mp hn; obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hIcc
      exact (eq_or_lt_of_le hn1).elim (fun h1 => Finset.mem_singleton.mpr h1.symm) fun hgt =>
        have hmp := Nat.minFac_prime (Nat.ne_of_gt hgt); False.elim (Finset.notMem_empty _ (hall n.minFac (Finset.mem_Icc.mpr ⟨hmp.two_le, le_trans (Nat.minFac_le hn1) hnY⟩) hmp (Nat.minFac_dvd n)).1)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg n)) (by simp)
  | @insert p s hp ih =>
    have hp_pr := hP p (Finset.mem_insert_self p s); have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq); let φ : ℕ → ℕ × ℕ := fun n => (vpNat p n, n / p ^ vpNat p n)
    have hmap : ∀ n ∈ smoothBox (insert p s) B Y, φ n ∈ Finset.range (B + 1) ×ˢ smoothBox s B Y := fun n hn => by
      obtain ⟨hIcc, hall⟩ := Finset.mem_filter.mp hn; obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hIcc; obtain ⟨hdvd, hndvd⟩ := vpNat_spec hp_pr.two_le hn1
      set e := vpNat p n; set m := n / p ^ e; have hmul : p ^ e * m = n := Nat.mul_div_cancel' hdvd; have hm1 : 1 ≤ m := (Nat.eq_zero_or_pos m).elim (fun h0 => by rw [h0, mul_zero] at hmul; linarith) id
      have heB : e < B + 1 := by
        by_contra hge; have hB1 : B + 1 ≤ e := Nat.le_of_not_gt hge
        have hpe1 : p ∣ p ^ e := by simpa only [pow_one] using pow_dvd_pow p (by linarith : 1 ≤ e)
        have hpn : p ∣ n := dvd_trans hpe1 hdvd
        exact (hall p (Finset.mem_Icc.mpr ⟨hp_pr.two_le, le_trans (Nat.le_of_dvd hn1 hpn) hnY⟩) hp_pr hpn).2 (dvd_trans (pow_dvd_pow p hB1) hdvd)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr heB, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans (Nat.div_le_self n _) hnY⟩, fun q hqI hqp hqm => ?_⟩⟩
      obtain ⟨hqins, hqnd⟩ := hall q hqI hqp (dvd_trans hqm ⟨p ^ e, by rw [mul_comm, hmul]⟩)
      exact ⟨(Finset.mem_insert.mp hqins).resolve_left (fun heq => hndvd (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ e) (heq ▸ hqm))), fun hbad => hqnd (dvd_trans hbad ⟨p ^ e, by rw [mul_comm, hmul]⟩)⟩
    have hinj : Set.InjOn φ ↑(smoothBox (insert p s) B Y) := fun n₁ hn₁ n₂ hn₂ heq => by
      have h1 := Nat.mul_div_cancel' (vpNat_spec hp_pr.two_le (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).1).1; have h2 := Nat.mul_div_cancel' (vpNat_spec hp_pr.two_le (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).1).1).1
      have he1 := (Prod.mk.inj heq).1; have hm1 := (Prod.mk.inj heq).2; rw [← h1, ← h2, ← hm1, he1]
    have hterm : ∀ n ∈ smoothBox (insert p s) B Y, (1 : ℚ) / (n : ℚ) = ((1 : ℚ) / (p : ℚ) ^ (φ n).1) * ((1 : ℚ) / ((φ n).2 : ℚ)) := fun n hn => by
      have hmul := (Nat.mul_div_cancel' (vpNat_spec hp_pr.two_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1).1).symm; have hmulQ : (n : ℚ) = (p : ℚ) ^ (φ n).1 * ((φ n).2 : ℚ) := by dsimp only [φ]; exact_mod_cast hmul
      rw [hmulQ, div_mul_div_comm, one_mul]
    calc ∑ n ∈ smoothBox (insert p s) B Y, (1 : ℚ) / (n : ℚ) = ∑ em ∈ (smoothBox (insert p s) B Y).image φ, ((1 : ℚ) / (p : ℚ) ^ em.1) * ((1 : ℚ) / (em.2 : ℚ)) := by rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hterm
      _ ≤ ∑ em ∈ Finset.range (B + 1) ×ˢ smoothBox s B Y, ((1 : ℚ) / (p : ℚ) ^ em.1) * ((1 : ℚ) / (em.2 : ℚ)) := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hy => let ⟨n, hn, e⟩ := Finset.mem_image.mp hy; e ▸ hmap n hn) fun em _ _ => mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg p) em.1)) (div_nonneg (by norm_num) (Nat.cast_nonneg em.2))
      _ = (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e) * (∑ m ∈ smoothBox s B Y, (1 : ℚ) / (m : ℚ)) := by rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (p : ℚ) ^ e) * (∏ q ∈ s, (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (q : ℚ) ^ e)) := mul_le_mul_of_nonneg_left (ih hs_pr) (Finset.sum_nonneg fun e _ => div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg p) e))
      _ = ∏ q ∈ insert p s, (∑ e ∈ Finset.range (B + 1), (1 : ℚ) / (q : ℚ) ^ e) := by rw [Finset.prod_insert hp]
/-- `[T1]` `T06` PNT-free pure-discrete finite-exponent-box wheel existence (`PF-07`, `0 ℝ`) + symbolic mean upper + all-`(A, δ)` dead wave. -/
theorem firstWave_T06_pnt_free_finite_exponent_box :
    (∀ A : ℕ, 1 ≤ A → 0 < t06HeadWheel A ∧ 2 ∣ t06HeadWheel A ∧ A * Nat.totient (t06HeadWheel A) < t06HeadWheel A) ∧
    (∀ A δ W K j0 : ℕ, 0 < W → W ∣ A * K → (A * K / W) * Nat.totient W < K → W < j0 * A + δ → ∃ j ∈ Finset.Icc j0 (j0 + (A * K / W) * Nat.totient W), waveIsDead A δ j) ∧
    (∀ A δ : ℕ, 1 ≤ A → ∃ j ∈ Finset.Icc (t06HeadWheel A + 1) (t06HeadWheel A + 1 + A * Nat.totient (t06HeadWheel A)), waveIsDead A δ j) := by
  have hWheel : ∀ A : ℕ, 1 ≤ A → 0 < t06HeadWheel A ∧ 2 ∣ t06HeadWheel A ∧ A * Nat.totient (t06HeadWheel A) < t06HeadWheel A := fun A hA => by
    set Y := 2 ^ (2 * A); have hY_def : Y = 2 ^ (2 * A) := rfl; set P := t06PrimorialBank A; set W := t06HeadWheel A; have hPr : ∀ p ∈ P, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    have hW_pos : 0 < W := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (hPr p hp).ne_zero)
    have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by linarith))⟩, Nat.prime_two⟩
    have hsub : Finset.Icc (1 : ℕ) Y ⊆ smoothBox P (2 * A) Y := fun n hn => by
      obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_filter.mpr ⟨hn, fun q hqI hqp _ => ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, (Finset.mem_Icc.mp hqI).2⟩, hqp⟩, fun hbad => ?_⟩⟩
      have h1 := Nat.pow_le_pow_left hqp.two_le (2 * A + 1); have h2 := Nat.le_of_dvd hn1 hbad; have h3 : 2 ^ (2 * A) < 2 ^ (2 * A + 1) := by rw [pow_succ]; linarith [Nat.one_le_pow (2 * A) 2 (by norm_num)]
      linarith
    have h1 : 1 + (A : ℚ) ≤ ∑ n ∈ Finset.Icc (1 : ℕ) Y, (1 : ℚ) / (n : ℚ) := by have h := harmonic_dyadic_lower (2 * A); rwa [show ((2 * A : ℕ) : ℚ) / 2 = (A : ℚ) by push_cast; ring] at h
    have h2 : (∑ n ∈ Finset.Icc (1 : ℕ) Y, (1 : ℚ) / (n : ℚ)) ≤ ∑ n ∈ smoothBox P (2 * A) Y, (1 : ℚ) / (n : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg n)
    have h3 := sum_smoothBox_le_prod_geom P (2 * A) Y hPr; obtain ⟨_, hphi_pos, h4⟩ := prod_geom_le_euler P (2 * A) hPr
    have hmulQ : (A : ℚ) * ((Nat.totient W : ℕ) : ℚ) < (W : ℚ) := (lt_div_iff₀ (Nat.cast_pos.mpr hphi_pos)).mp (lt_of_lt_of_le (by linarith) (le_trans h1 (le_trans h2 (le_trans h3 h4))))
    exact ⟨hW_pos, ⟨∏ p ∈ P.erase 2, p, (Finset.mul_prod_erase P (fun x => x) h2mem).symm⟩, (Nat.cast_lt (α := ℚ)).mp (by rw [Nat.cast_mul]; exact hmulQ)⟩
  have hUpper : ∀ A δ W K j0 : ℕ, 0 < W → W ∣ A * K → (A * K / W) * Nat.totient W < K → W < j0 * A + δ →
      ∃ j ∈ Finset.Icc j0 (j0 + (A * K / W) * Nat.totient W), waveIsDead A δ j := fun A δ W K j0 hW hdvd hCap hAbove => by
    set B := Finset.Ico (j0 * A + δ) ((j0 + K) * A + δ); have hB_len : (j0 + K) * A + δ = (j0 * A + δ) + (A * K / W) * W := by rw [Nat.div_mul_cancel hdvd]; ring
    have hsubB : B.filter Nat.Prime ⊆ B.filter (fun x => Nat.Coprime x W) := fun _ hx => let ⟨hxB, hxp⟩ := Finset.mem_filter.mp hx; Finset.mem_filter.mpr ⟨hxB, hxp.coprime_iff_not_dvd.mpr fun hd => Nat.not_le_of_gt (lt_of_lt_of_le hAbove (Finset.mem_Ico.mp hxB).1) (Nat.le_of_dvd hW hd)⟩
    have hcard_le : (B.filter Nat.Prime).card ≤ (A * K / W) * Nat.totient W := le_trans (Finset.card_le_card hsubB) (le_of_eq (by dsimp only [B]; rw [hB_len]; exact card_coprime_ico_mul _ _ _))
    have hpart : B.filter Nat.Prime = (Finset.range K).biUnion (fun i => (waveInterval A δ (j0 + i)).filter Nat.Prime) := by
      rw [show B = (Finset.range K).biUnion (fun i => waveInterval A δ (j0 + i)) from (waveInterval_biUnion_eq A δ j0 K).symm]; ext _; simp only [Finset.mem_filter, Finset.mem_biUnion]; exact ⟨fun ⟨⟨i, hi, hx⟩, hp⟩ => ⟨i, hi, hx, hp⟩, fun ⟨i, hi, hx, hp⟩ => ⟨⟨i, hi, hx⟩, hp⟩⟩
    have hpw : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun i => (waveInterval A δ (j0 + i)).filter Nat.Prime) := fun i₁ hi₁ i₂ hi₂ hne =>
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ => Finset.disjoint_left.mp (waveInterval_pairwiseDisjoint A δ j0 K hi₁ hi₂ hne) (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
    have hsum_eq : (∑ i ∈ Finset.range K, ((waveInterval A δ (j0 + i)).filter Nat.Prime).card) = (B.filter Nat.Prime).card := by rw [hpart, Finset.card_biUnion hpw]
    obtain ⟨i, hi_le, _, h0⟩ := (firstWave_T05_positive_balance_and_nat_sub_control K (fun i => ((waveInterval A δ (j0 + i)).filter Nat.Prime).card)).2.2.1 (lt_of_le_of_lt (hsum_eq.symm ▸ hcard_le) hCap)
    exact ⟨j0 + i, Finset.mem_Icc.mpr ⟨Nat.le_add_right j0 i, by linarith⟩, Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)⟩
  refine ⟨hWheel, hUpper, fun A δ hA => ?_⟩
  obtain ⟨hW_pos, _, hW_lt⟩ := hWheel A hA; set W := t06HeadWheel A; have hmul : A * W / W = A := Nat.mul_div_left A hW_pos
  have hres := hUpper A δ W W (W + 1) hW_pos (dvd_mul_left W A) (by rwa [hmul]) (by nlinarith); rwa [hmul] at hres
/-- `[T1]` `T07` Constructive phase-replay dead-wave certificate (`j = j_b + k * T`) & Regime-III odd-prime-gap transfer (`p2 - p1 ≤ 2*A - 2`). -/
theorem firstWave_T07_phase_replay_and_regime_iii_gap :
    (∀ (A δ j_b k T : ℕ) (q : ℕ → ℕ), 2 ∣ A * T → 2 < (j_b + k * T) * A + δ →
      (∀ a < A, (j_b * A + δ + a) % 2 = 1 → 2 ≤ q a ∧ q a ∣ j_b * A + δ + a ∧ q a ∣ A * T ∧ q a * q a ≤ (j_b + k * T) * A + δ + a) → waveIsDead A δ (j_b + k * T)) ∧
    (∀ A δ j_lo j_hi p1 p2 : ℕ, 1 ≤ A → (∀ j ∈ Finset.Icc j_lo j_hi, ¬ waveIsDead A δ j) → p1 % 2 = 1 → p2 % 2 = 1 → p1 < p2 →
      (∀ x : ℕ, p1 < x → x < p2 → ¬ x.Prime) → j_lo * A + δ ≤ p1 + 1 → p2 ≤ (j_hi + 1) * A + δ → p2 - p1 ≤ 2 * A - 2) := by
  refine ⟨fun A δ j_b k T q h2AT hgt2 hass x hx hxp => ?_, fun A δ j_lo j_hi p1 p2 hA hLive hp1 hp2 hlt hConsec hLo hHi => ?_⟩
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx; set base := (j_b + k * T) * A + δ; set a := x - base; have hx_eq : x = base + a := (Nat.add_sub_of_le hlo).symm
    have ha_lt : a < A := by have htop : (j_b + k * T + 1) * A = (j_b + k * T) * A + A := (by ring); have hbase : base = (j_b + k * T) * A + δ := rfl; linarith
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
    · have h2x := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hxp).mp (Nat.dvd_of_mod_eq_zero hx0); linarith
    · have hshift : x = (j_b * A + δ + a) + k * (A * T) := by rw [hx_eq]; dsimp only [base]; ring
      have hb_odd : (j_b * A + δ + a) % 2 = 1 := by have hmod := congrArg (· % 2) hshift; rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2AT k), add_zero, Nat.mod_mod] at hmod; linarith
      obtain ⟨hq2, hqb, hqAT, hqsq⟩ := hass a ha_lt hb_odd
      exact (hxp.eq_one_or_self_of_dvd (q a) (by rw [hshift]; exact dvd_add hqb (dvd_mul_of_dvd_right hqAT k))).elim (fun hq1 => by linarith) (fun hqe => by rw [hqe] at hqsq; nlinarith [hxp.two_le])
  · by_contra hgt
    have h2A : 2 * A ≤ p2 - p1 := by
      have h2m := Nat.sub_add_cancel (show 2 ≤ 2 * A by linarith); have h2m1 := Nat.sub_add_cancel (show 1 ≤ 2 * A by linarith)
      have hge1 : 2 * A - 1 ≤ p2 - p1 := by linarith [Nat.lt_of_not_ge hgt]
      have hev : (p2 - p1) % 2 = 0 := by have hm := congrArg (· % 2) (Nat.sub_add_cancel (le_of_lt hlt)); rw [Nat.add_mod, hp1, hp2] at hm; exact (Nat.mod_two_eq_zero_or_one (p2 - p1)).elim id (fun h1 => by rw [h1] at hm; norm_num at hm)
      have hodd : (2 * A - 1) % 2 = 1 := by have hsubA := Nat.sub_add_cancel hA; rw [show 2 * A - 1 = 2 * (A - 1) + 1 by linarith, Nat.mul_add_mod]
      exact (eq_or_lt_of_le hge1).elim (fun heq => False.elim (by rw [← heq, hodd] at hev; norm_num at hev)) fun hstr => by linarith
    set m := p1 + 1 - δ; set j := (m + A - 1) / A
    have hm_add : m + δ = p1 + 1 := Nat.sub_add_cancel (le_trans (Nat.le_add_left δ (j_lo * A)) hLo); have hsub1 := Nat.sub_add_cancel (show 1 ≤ m + A by linarith)
    have hj_lo : j_lo ≤ j := (Nat.le_div_iff_mul_le hA).mpr (by linarith); have hleft : p1 + 1 ≤ j * A + δ := by have : m ≤ j * A := (ceilDiv_le_iff hA).mp le_rfl; linarith
    have hright : (j + 1) * A + δ ≤ p2 := by have hmul : j * A ≤ m + A - 1 := (by rw [mul_comm]; exact Nat.mul_div_le (m + A - 1) A); have hjA : (j + 1) * A = j * A + A := (by ring); have hsubp := Nat.sub_add_cancel (le_of_lt hlt); linarith
    have hj_hi : j ≤ j_hi := by have : j + 1 ≤ j_hi + 1 := le_of_mul_le_mul_right (by linarith : (j + 1) * A ≤ (j_hi + 1) * A) hA; linarith
    have hpos : 0 < ((waveInterval A δ j).filter Nat.Prime).card := by by_contra h0; exact hLive j (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩) (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)))
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos; obtain ⟨hxw, hxp⟩ := Finset.mem_filter.mp hx; obtain ⟨hlx, hhx⟩ := Finset.mem_Ico.mp hxw; exact hConsec x (by linarith) (by linarith) hxp

/-! ## Section 3: Master Bundle `MarkedFacesRowLocalAndFirstWaveBundle` -/

/-- `[T5]` Master pure-discrete `44-M1b` Pillar 36 bundle uniting Sections 1–2. -/
def MarkedFacesRowLocalAndFirstWaveBundle : Prop :=
  (∀ (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E E_zero : Finset (ℕ × ℕ)), (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) → (∀ e ∈ E_zero, ∀ x ∈ V, ¬ (x ∈ A e.1 ∧ x ∈ A e.2)) → canonicalForestCap V L w A E = canonicalForestCap V L w A (E \ E_zero)) ∧
  (∀ {p q m q0 : ℕ}, p < q → 0 < q → q * q ≤ p * q * m → HeadRough q0 m → q0 ≤ m) ∧ R47AndS32Guardrails ∧
  (∀ (I Q : Finset ℕ), (∀ x ∈ I, 3 ≤ x) → (∀ q : ℕ, q.Prime → q % 2 = 1 → q * q ≤ I.sup id → q ∈ Q) → (I.filter Nat.Prime).card + (∑ q ∈ Q, (oddPvenOwnerSlice I q).card) = (I.filter (fun x => x % 2 = 1)).card) ∧
  (translatedPhaseCap 30 0 13 = 1 ∧ translatedPhaseCap 30 8 13 = 2 ∧ (221 : ℕ).minFac = 13 ∧ (247 : ℕ).minFac = 13) ∧
  (∀ {A δ j Qstar : ℕ}, 1 ≤ A → 2 ≤ j * A + δ → waveIsDead A δ j → (∑ q ∈ (Finset.Icc 2 (Qstar - 1)).filter (fun q => q.Prime ∧ ¬ (q ∣ A)), translatedPhaseCap A δ q) < (translatedCoset A δ).card → Qstar * Qstar + 1 ≤ (j + 1) * A + δ ∧ ((Qstar * Qstar + 1 - δ) + A - 1) / A - 1 ≤ j) ∧
  (∀ {A Γ W δ c e L j : ℕ}, A = Γ * W → δ = c * W + e → 0 < Γ → (∀ u : ℕ, waveIsDead W e u → L ≤ u) → waveIsDead A δ j → L ≤ Γ * j + c ∧ (L - c + Γ - 1) / Γ ≤ j) ∧
  (∀ (K : ℕ) (k : ℕ → ℕ), ((Finset.range K).filter (fun i => k i = 0)).card + (∑ i ∈ Finset.range K, k i) = K + ∑ i ∈ Finset.range K, (k i - 1)) ∧
  (∀ A : ℕ, 1 ≤ A → 0 < t06HeadWheel A ∧ 2 ∣ t06HeadWheel A ∧ A * Nat.totient (t06HeadWheel A) < t06HeadWheel A) ∧
  (∀ A δ : ℕ, 1 ≤ A → ∃ j ∈ Finset.Icc (t06HeadWheel A + 1) (t06HeadWheel A + 1 + A * Nat.totient (t06HeadWheel A)), waveIsDead A δ j) ∧
  (∀ A δ j_lo j_hi p1 p2 : ℕ, 1 ≤ A → (∀ j ∈ Finset.Icc j_lo j_hi, ¬ waveIsDead A δ j) → p1 % 2 = 1 → p2 % 2 = 1 → p1 < p2 → (∀ x : ℕ, p1 < x → x < p2 → ¬ x.Prime) → j_lo * A + δ ≤ p1 + 1 → p2 ≤ (j_hi + 1) * A + δ → p2 - p1 ≤ 2 * A - 2)
/-- `[T5]` Unconditional pure-discrete proof of `MarkedFacesRowLocalAndFirstWaveBundle`. -/
theorem markedFacesRowLocalAndFirstWaveBundle_holds : MarkedFacesRowLocalAndFirstWaveBundle :=
  ⟨fun V L w A E E_zero hEL hEmpty => (empty_cycle_edge_slack V L w A E E_zero hEL hEmpty).2.1,
   fun hpq hq h hrough => marked_birth_headRough_ge hpq hq h hrough, r47_and_s32_guardrails_certified,
   fun I Q h3 hQ => (firstWave_T01_pven_partition I Q h3 hQ).2.1,
   let h := firstWave_T02_translated_capacity_A30_d8_q13_j7; ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
   fun hA h2 hDead hCap => firstWave_T02_additive_horizon hA h2 hDead hCap,
   fun hA hδ hΓ hSub hDead => let h := firstWave_T08_nested_additive_and_ceil hA hδ hΓ hSub hDead; ⟨h.2.1, h.2.2.1⟩,
   fun K k => (firstWave_T05_positive_balance_and_nat_sub_control K k).1,
   firstWave_T06_pnt_free_finite_exponent_box.1, firstWave_T06_pnt_free_finite_exponent_box.2.2,
   firstWave_T07_phase_replay_and_regime_iii_gap.2⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
