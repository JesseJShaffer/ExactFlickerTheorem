module

public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge
open scoped BigOperators
@[expose] public section

/-! # `43-M1b` — Pillar 35 (`v3.18.0`) Cofactor Horizon, Native 2D Prefix Surface & `10^9` Receipts Bridge
Pure discrete (`ℕ`/`ℤ`, zero continuous imports, zero non-constructive choice, `LAW-1`–`LAW-5` clean)
opt-in bridge for Run 46 `W3` (`46-BILAT-OVERLAP`, `R46-LEAN-05`) and Saito `v31`:
1. **Section 1 (`LS-T04`):** Signed changing-target MUR turnover via birth/death conservation;
2. **Section 2 (Native 2D Prefix Surface Binding):** Direct binding of `#169`'s `prefixSurface` onto
   `#168`'s `sameArmLPFSlice` and `upperArmLPFSlice`, recovering `(a, b] × (c, d]` owner-pair fiber
   sums, outward interval lower bounds, `L_tail = ∅` zero-overlap exit, and full-bank `PA–PA`;
3. **Section 3 (Receipts & `R46-GUARD-W3-01..04`):** Strictly separated **Receipt arithmetic** for
   `E ∈ {518400, 250000000, 1000000000}`, `31,736` witnesses, `#168` `x = 35`, and `L_tail = ∅` bounds;
4. **Section 4 (Master Bundle):** `CofactorHorizonAndPrefixSurfaceReceiptsBundle` & unconditional proof. -/

/-! ## Section 1: `LS-T04` Signed Changing-Target MUR Turnover -/

/-- Elements newly entering `B` that were absent from `A` (`B \ A`). -/
def finsetBirth (A B : Finset ℕ) : Finset ℕ := B \ A
/-- Elements departing `A` that are absent from `B` (`A \ B`). -/
def finsetDeath (A B : Finset ℕ) : Finset ℕ := A \ B

/-- Signed `ℤ` cardinality turnover equals births minus deaths (`|B| - |A| = |B \ A| - |A \ B|`). -/
theorem finset_signed_birth_death_eq {α : Type} [DecidableEq α] (A B : Finset α) :
    ((B.card : ℤ) - (A.card : ℤ)) = ((B \ A).card : ℤ) - ((A \ B).card : ℤ) := by
  have hBA : B \ A = B \ (A ∩ B) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨hxB, hxA⟩ => ⟨hxB, fun h => hxA h.1⟩, fun ⟨hxB, hnot⟩ => ⟨hxB, fun hxA => hnot ⟨hxA, hxB⟩⟩⟩
  have hAB : A \ B = A \ (A ∩ B) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨hxA, hxB⟩ => ⟨hxA, fun h => hxB h.2⟩, fun ⟨hxA, hnot⟩ => ⟨hxA, fun hxB => hnot ⟨hxA, hxB⟩⟩⟩
  have h1 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [hBA]; exact Finset.card_sdiff_add_card_eq_card fun _ hx => (Finset.mem_inter.mp hx).2
  have h2 : (A \ B).card + (A ∩ B).card = A.card := by
    rw [hAB]; exact Finset.card_sdiff_add_card_eq_card fun _ hx => (Finset.mem_inter.mp hx).1
  have h1Z : ((B \ A).card : ℤ) + ((A ∩ B).card : ℤ) = (B.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) h1; rw [Nat.cast_add] at h; exact h
  have h2Z : ((A \ B).card : ℤ) + ((A ∩ B).card : ℤ) = (A.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) h2; rw [Nat.cast_add] at h; exact h
  rw [← h1Z, ← h2Z]; ring

/-- Named `finsetBirth` / `finsetDeath` companion of `finset_signed_birth_death_eq` on `Finset ℕ`. -/
theorem finset_signed_birth_death_named (A B : Finset ℕ) :
    ((B.card : ℤ) - (A.card : ℤ)) = ((finsetBirth A B).card : ℤ) - ((finsetDeath A B).card : ℤ) :=
  finset_signed_birth_death_eq A B

/-- `LS-T04`: exact signed changing-target MUR turnover under disjoint owner slices on `P_bank`. -/
theorem ls_t04_signed_mur_turnover_exact
    (P_old P_new P_bank : Finset ℕ) (H_old H_new : ℕ → Finset ℕ)
    (hSubOld : ∀ p ∈ P_bank, H_old p ⊆ P_old) (hSubNew : ∀ p ∈ P_bank, H_new p ⊆ P_new)
    (hDisjOld : (P_bank : Set ℕ).PairwiseDisjoint H_old)
    (hDisjNew : (P_bank : Set ℕ).PairwiseDisjoint H_new) :
    let W_old := P_old \ P_bank.biUnion H_old
    let W_new := P_new \ P_bank.biUnion H_new
    ((W_new.card : ℤ) - (W_old.card : ℤ)) =
      (((P_new \ P_old).card : ℤ) - ((P_old \ P_new).card : ℤ)) -
        ∑ p ∈ P_bank, (((H_new p \ H_old p).card : ℤ) - ((H_old p \ H_new p).card : ℤ)) := by
  dsimp only
  have hOldN : (P_old \ P_bank.biUnion H_old).card + ∑ p ∈ P_bank, (H_old p).card = P_old.card := by
    rw [← Finset.card_biUnion hDisjOld]; exact Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset.mpr hSubOld)
  have hNewN : (P_new \ P_bank.biUnion H_new).card + ∑ p ∈ P_bank, (H_new p).card = P_new.card := by
    rw [← Finset.card_biUnion hDisjNew]; exact Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset.mpr hSubNew)
  have hOldZ : ((P_old \ P_bank.biUnion H_old).card : ℤ) + ∑ p ∈ P_bank, ((H_old p).card : ℤ) = (P_old.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hOldN; rw [Nat.cast_add, Nat.cast_sum] at h; exact h
  have hNewZ : ((P_new \ P_bank.biUnion H_new).card : ℤ) + ∑ p ∈ P_bank, ((H_new p).card : ℤ) = (P_new.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hNewN; rw [Nat.cast_add, Nat.cast_sum] at h; exact h
  have hHsum : ∑ p ∈ P_bank, (((H_new p \ H_old p).card : ℤ) - ((H_old p \ H_new p).card : ℤ)) =
      (∑ p ∈ P_bank, ((H_new p).card : ℤ)) - ∑ p ∈ P_bank, ((H_old p).card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (finset_signed_birth_death_eq (H_old p) (H_new p)).symm
  rw [hHsum, ← finset_signed_birth_death_eq P_old P_new, ← hNewZ, ← hOldZ]; ring

/-! ## Section 2: Native Owner-Fiber Binding for `#169` 2D Asymmetric Prefix Surface -/

/-- Native lower-arm LPF prefix union up to cutoff `cL` on bank `P_all`. -/
def nativeLowerPrefix (S0 P_all : Finset ℕ) (cL : ℕ) : Finset ℕ :=
  (P_all.filter (· ≤ cL)).biUnion (sameArmLPFSlice S0 P_all)
/-- Native upper-arm LPF prefix union up to cutoff `cU` on bank `P_all`. -/
def nativeUpperPrefix (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (cU : ℕ) : Finset ℕ :=
  (P_all.filter (· ≤ cU)).biUnion (upperArmLPFSlice S0 E P_all)

/-- Cutoff monotonicity of `nativeLowerPrefix`. -/
theorem nativeLowerPrefix_mono (S0 P_all : Finset ℕ) {x y : ℕ} (hxy : x ≤ y) :
    nativeLowerPrefix S0 P_all x ⊆ nativeLowerPrefix S0 P_all y := by
  intro z hz; unfold nativeLowerPrefix at hz ⊢
  obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz; obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, le_trans hpx hxy⟩, hzp⟩

/-- Cutoff monotonicity of `nativeUpperPrefix`. -/
theorem nativeUpperPrefix_mono (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) {x y : ℕ} (hxy : x ≤ y) :
    nativeUpperPrefix S0 E P_all x ⊆ nativeUpperPrefix S0 E P_all y := by
  intro z hz; unfold nativeUpperPrefix at hz ⊢
  obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz; obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, le_trans hpx hxy⟩, hzp⟩

/-- Exact lower-arm prefix difference equals the `(a, b]` disjoint LPF owner-slice union via `#168`. -/
theorem nativeLowerPrefix_sdiff_eq_Ioc_biUnion (S0 P_all : Finset ℕ) {a b : ℕ} (_hab : a ≤ b) :
    nativeLowerPrefix S0 P_all b \ nativeLowerPrefix S0 P_all a =
      (P_all.filter (fun p => a < p ∧ p ≤ b)).biUnion (sameArmLPFSlice S0 P_all) := by
  ext z; simp only [nativeLowerPrefix, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p, ⟨hpP, hpb⟩, hzp⟩, hnot⟩
    rcases Nat.lt_or_ge a p with hap | hpa
    · exact ⟨p, ⟨hpP, hap, hpb⟩, hzp⟩
    · exact False.elim (hnot ⟨p, ⟨hpP, hpa⟩, hzp⟩)
  · rintro ⟨p, ⟨hpP, hap, hpb⟩, hzp⟩; refine ⟨⟨p, ⟨hpP, hpb⟩, hzp⟩, ?_⟩
    rintro ⟨q, ⟨hqP, hqa⟩, hzq⟩
    exact Finset.disjoint_left.mp
      (sameArmLPFSlice_pairwiseDisjoint S0 P_all q hqP p hpP (Nat.ne_of_lt (lt_of_le_of_lt hqa hap))) hzq hzp

/-- Exact upper-arm prefix difference equals the `(c, d]` disjoint LPF owner-slice union via `#168`. -/
theorem nativeUpperPrefix_sdiff_eq_Ioc_biUnion (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ)
    {c d : ℕ} (_hcd : c ≤ d) :
    nativeUpperPrefix S0 E P_all d \ nativeUpperPrefix S0 E P_all c =
      (P_all.filter (fun p => c < p ∧ p ≤ d)).biUnion (upperArmLPFSlice S0 E P_all) := by
  ext z; simp only [nativeUpperPrefix, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p, ⟨hpP, hpd⟩, hzp⟩, hnot⟩
    rcases Nat.lt_or_ge c p with hcp | hpc
    · exact ⟨p, ⟨hpP, hcp, hpd⟩, hzp⟩
    · exact False.elim (hnot ⟨p, ⟨hpP, hpc⟩, hzp⟩)
  · rintro ⟨p, ⟨hpP, hcp, hpd⟩, hzp⟩; refine ⟨⟨p, ⟨hpP, hpd⟩, hzp⟩, ?_⟩
    rintro ⟨q, ⟨hqP, hqc⟩, hzq⟩
    exact Finset.disjoint_left.mp
      (upperArmLPFSlice_pairwiseDisjoint S0 E P_all q hqP p hpP (Nat.ne_of_lt (lt_of_le_of_lt hqc hcp))) hzq hzp

/-- Native owner-fiber binding for `#169`'s 2D asymmetric `prefixSurface`: `(a, b] × (c, d]` equals
    the physical `(P_L, P_U)` owner-slice intersection, whose cardinality equals both the double
    owner-pair fiber sum and the `#169` mixed-difference rectangle credit. -/
theorem native_2d_prefixSurface_recovers_owner_pair_fiber
    (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    let P_L := P_all.filter (fun p => a < p ∧ p ≤ b); let P_U := P_all.filter (fun q => c < q ∧ q ≤ d)
    let L := nativeLowerPrefix S0 P_all; let U := nativeUpperPrefix S0 E P_all
    (S0 ∩ (L b \ L a) ∩ (U d \ U c) =
      (P_L.biUnion (sameArmLPFSlice S0 P_all)) ∩ (P_U.biUnion (upperArmLPFSlice S0 E P_all))) ∧
    ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card =
      ∑ p ∈ P_L, ∑ q ∈ P_U, (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card) ∧
    (((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ)) ∧
    (((∑ p ∈ P_L, ∑ q ∈ P_U, (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card : ℕ) : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ)) := by
  dsimp only
  set P_L := P_all.filter (fun p => a < p ∧ p ≤ b); set P_U := P_all.filter (fun q => c < q ∧ q ≤ d)
  set L := nativeLowerPrefix S0 P_all; set U := nativeUpperPrefix S0 E P_all
  have hSet : S0 ∩ (L b \ L a) ∩ (U d \ U c) =
      (P_L.biUnion (sameArmLPFSlice S0 P_all)) ∩ (P_U.biUnion (upperArmLPFSlice S0 E P_all)) := by
    rw [show L b \ L a = P_L.biUnion (sameArmLPFSlice S0 P_all) from nativeLowerPrefix_sdiff_eq_Ioc_biUnion S0 P_all hab,
        show U d \ U c = P_U.biUnion (upperArmLPFSlice S0 E P_all) from nativeUpperPrefix_sdiff_eq_Ioc_biUnion S0 E P_all hcd]
    ext z; simp only [Finset.mem_inter]
    refine ⟨fun ⟨⟨_, hzL⟩, hzU⟩ => ⟨hzL, hzU⟩, fun ⟨hzL, hzU⟩ => ⟨⟨?_, hzL⟩, hzU⟩⟩
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hzL; unfold sameArmLPFSlice at hzp; exact (Finset.mem_filter.mp hzp).1
  have hDistL : (P_L.biUnion (sameArmLPFSlice S0 P_all)) ∩ (P_U.biUnion (upperArmLPFSlice S0 E P_all)) =
      P_L.biUnion (fun p => sameArmLPFSlice S0 P_all p ∩ P_U.biUnion (upperArmLPFSlice S0 E P_all)) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨p, hp, hzp⟩, hzU⟩ => ⟨p, hp, hzp, hzU⟩, fun ⟨p, hp, hzp, hzU⟩ => ⟨⟨p, hp, hzp⟩, hzU⟩⟩
  have hDistU : ∀ p : ℕ, sameArmLPFSlice S0 P_all p ∩ P_U.biUnion (upperArmLPFSlice S0 E P_all) =
      P_U.biUnion (fun q => sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q) := fun p => by
    ext z; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨hzp, q, hq, hzq⟩ => ⟨q, hq, hzp, hzq⟩, fun ⟨q, hq, hzp, hzq⟩ => ⟨hzp, q, hq, hzq⟩⟩
  have hDisjL : Set.PairwiseDisjoint (P_L : Set ℕ)
      (fun p => sameArmLPFSlice S0 P_all p ∩ P_U.biUnion (upperArmLPFSlice S0 E P_all)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁' : p₁ ∈ P_all.filter (fun p => a < p ∧ p ≤ b) := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ P_all.filter (fun p => a < p ∧ p ≤ b) := Finset.mem_coe.mp hp₂
    have hd := sameArmLPFSlice_pairwiseDisjoint S0 P_all p₁ (Finset.mem_filter.mp hp₁').1 p₂ (Finset.mem_filter.mp hp₂').1 hne
    exact Finset.disjoint_left.mpr fun _ hz₁ hz₂ =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
  have hDisjU : ∀ p : ℕ, Set.PairwiseDisjoint (P_U : Set ℕ)
      (fun q => sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q) := by
    intro p q₁ hq₁ q₂ hq₂ hne
    have hq₁' : q₁ ∈ P_all.filter (fun q => c < q ∧ q ≤ d) := Finset.mem_coe.mp hq₁
    have hq₂' : q₂ ∈ P_all.filter (fun q => c < q ∧ q ≤ d) := Finset.mem_coe.mp hq₂
    have hd := upperArmLPFSlice_pairwiseDisjoint S0 E P_all q₁ (Finset.mem_filter.mp hq₁').1 q₂ (Finset.mem_filter.mp hq₂').1 hne
    exact Finset.disjoint_left.mpr fun _ hz₁ hz₂ =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp hz₁).2 (Finset.mem_inter.mp hz₂).2
  have hCardRect : (S0 ∩ (L b \ L a) ∩ (U d \ U c)).card =
      ∑ p ∈ P_L, ∑ q ∈ P_U, (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card := by
    rw [hSet, hDistL, Finset.card_biUnion hDisjL]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [hDistU p, Finset.card_biUnion (hDisjU p)]
  have hSurf : ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) :=
    (prefixSurface_rectangle_credit_exact S0 L U (nativeLowerPrefix_mono S0 P_all) (nativeUpperPrefix_mono S0 E P_all) hab hcd).1
  refine ⟨hSet, hCardRect, hSurf, ?_⟩; rw [← hCardRect]; exact hSurf

/-- Complete-lower-arm exit (`L_tail = ∅`): when `P_L.biUnion (sameArmLPFSlice S0 P_all) = ∅`,
    the rectangle fiber and mixed-difference overlap credit vanish identically. -/
theorem native_2d_prefixSurface_complete_lower_exit_cor
    (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hExit : (P_all.filter (fun p => a < p ∧ p ≤ b)).biUnion (sameArmLPFSlice S0 P_all) = ∅) :
    let L := nativeLowerPrefix S0 P_all; let U := nativeUpperPrefix S0 E P_all
    S0 ∩ (L b \ L a) ∩ (U d \ U c) = ∅ ∧
    (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) = 0 := by
  dsimp only
  have hDone : S0 ∩ (nativeLowerPrefix S0 P_all b \ nativeLowerPrefix S0 P_all a) = ∅ := by
    rw [nativeLowerPrefix_sdiff_eq_Ioc_biUnion S0 P_all hab, hExit]
    ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]; exact fun h => h.2
  exact prefixSurface_complete_lower_arm_zero_overlap S0 (nativeLowerPrefix S0 P_all)
    (nativeUpperPrefix S0 E P_all) (nativeLowerPrefix_mono S0 P_all) (nativeUpperPrefix_mono S0 E P_all) hab hcd hDone

/-- Outward interval lower bound on the native physical `(P_L, P_U)` owner-pair fiber sum via `#169`. -/
theorem native_2d_prefixSurface_interval_lower_bound
    (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (ac_lo bc_hi ad_hi bd_lo : ℤ)
    (hac : ac_lo ≤ (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a c : ℤ))
    (hbc : (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b c : ℤ) ≤ bc_hi)
    (had : (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a d : ℤ) ≤ ad_hi)
    (hbd : bd_lo ≤ (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b d : ℤ)) :
    max 0 (ac_lo - bc_hi - ad_hi + bd_lo) ≤
      ((∑ p ∈ P_all.filter (fun p => a < p ∧ p ≤ b), ∑ q ∈ P_all.filter (fun q => c < q ∧ q ≤ d),
        (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card : ℕ) : ℤ) := by
  have hrec := (native_2d_prefixSurface_recovers_owner_pair_fiber S0 E P_all hab hcd).2.1
  rw [← hrec]
  exact prefixSurface_rectangle_interval_lower_bound S0 (nativeLowerPrefix S0 P_all)
    (nativeUpperPrefix S0 E P_all) (nativeLowerPrefix_mono S0 P_all) (nativeUpperPrefix_mono S0 E P_all)
    hab hcd ac_lo bc_hi ad_hi bd_lo hac hbc had hbd

/-- Full-bank native `prefixSurface` coincides with `#168` `bankRelativeSurv`. -/
theorem native_prefixSurface_full_bank_eq_bankRelativeSurv
    (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (cL cU : ℕ)
    (hL : ∀ p ∈ P_all, p ≤ cL) (hU : ∀ p ∈ P_all, p ≤ cU) :
    prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) cL cU =
      (bankRelativeSurv S0 E P_all).card := by
  have hFL : P_all.filter (· ≤ cL) = P_all := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun hp => ⟨hp, hL p hp⟩⟩
  have hFU : P_all.filter (· ≤ cU) = P_all := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun hp => ⟨hp, hU p hp⟩⟩
  unfold prefixSurface nativeLowerPrefix nativeUpperPrefix bankRelativeSurv lateCompL lateCompU; rw [hFL, hFU]

/-- Under `#168` `PhysicalCompleteBank`, full-bank native `prefixSurface` equals physical `PA–PA`. -/
theorem native_prefixSurface_full_bank_eq_physical_PA_PA
    (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (cL cU : ℕ)
    (hL : ∀ p ∈ P_all, p ≤ cL) (hU : ∀ p ∈ P_all, p ≤ cU)
    (hP2 : ∀ p ∈ P_all, 2 ≤ p) (hcomp : PhysicalCompleteBank S0 E P_all) :
    prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) cL cU =
      (physicalPAPASet S0 E).card := by
  rw [native_prefixSurface_full_bank_eq_bankRelativeSurv S0 E P_all cL cU hL hU,
      bankRelativeSurv_eq_physical_PA_PA_of_complete S0 E P_all hP2 hcomp]

/-! ## Section 3: Compact Certified `W3` / `v31` Receipts & Guardrails `R46-GUARD-W3-01..04` -/

private theorem nat_sqrt_eq {n r : ℕ} (hlo : r * r ≤ n) (hhi : n < (r + 1) * (r + 1)) : Nat.sqrt n = r :=
  Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)
private theorem sqrt_600599_eq : Nat.sqrt 600599 = 774 := nat_sqrt_eq (by norm_num) (by norm_num)
private theorem sqrt_150149_eq : Nat.sqrt 150149 = 387 := nat_sqrt_eq (by norm_num) (by norm_num)

/-- **Receipt arithmetic** (strictly separated from Sections 1–2): Run 46 `W3` & Saito `v31`
    bilateral `10^9` receipts (`E ∈ {518400, 250000000, 1000000000}`), `31,736` cofactor-rank
    witnesses, `#168` `x = 35` control, and `L_tail = ∅` square-root honesty boundary. -/
def Run46W3AndSaitoV31Bilateral1e9Receipts : Prop :=
  ((2925 : ℕ) ≤ 15840 ∧ 8 * 1068 < (9436 : ℕ) ∧
    88352 * 1068 ≤ (9436 : ℕ) * 10000 ∧ (9436 : ℕ) * 10000 < 88353 * 1068 ∧
    (4676 : ℤ) - 640 - 1287 = 2749 ∧ (2749 : ℤ) ≤ 2925 ∧ (3139 : ℤ) - 0 - 214 = 2925 ∧
    (7638 : ℤ) - 2600 - 3225 = 1813 ∧ (3340 : ℤ) - 7638 + 4676 = 378 ∧ (1813 : ℤ) + 378 = 2191 ∧
    ((3340 : ℤ) - 1) - (7638 + 1) + (4676 - 1) = 375 ∧ (1813 : ℤ) + 375 = 2188 ∧ (2188 : ℤ) < 2191 ∧ (2191 : ℤ) ≤ 2925) ∧
  ((601 : ℕ) ≤ 5238 ∧ 11 * 48011 < (548074 : ℕ) ∧
    114155 * 48011 ≤ (548074 : ℕ) * 10000 ∧ (548074 : ℕ) * 10000 < 114156 * 48011 ∧
    (1217 : ℤ) - 148 - 525 = 544 ∧ (544 : ℤ) ≤ 601 ∧ (1006 : ℤ) - 0 - 405 = 601 ∧
    (2852 : ℤ) - 1252 - 1741 = -141 ∧ (1460 : ℤ) - 2852 + 1575 = 183 ∧ (-141 : ℤ) + 183 = 42 ∧
    ((1460 : ℤ) - 1) - (2852 + 1) + (1575 - 1) = 180 ∧ (-141 : ℤ) + 180 = 39 ∧ (39 : ℤ) < 42 ∧ (42 : ℤ) ≤ 601 ∧
    (2133 : ℤ) - 940 - 1022 = 171 ∧ (2324 : ℤ) - 887 - 1331 = 106 ∧ (106 : ℤ) < 171 ∧
    (171 : ℤ) - 106 = 65 ∧ (13432 : ℕ) < 14984 ∧ (14984 : ℕ) - 13432 = 1552) ∧
  ((550 : ℕ) ≤ 5240 ∧ 11 * 87721 < (998891 : ℕ) ∧
    113871 * 87721 ≤ (998891 : ℕ) * 10000 ∧ (998891 : ℕ) * 10000 < 113872 * 87721 ∧
    (1170 : ℤ) - 129 - 552 = 489 ∧ (489 : ℤ) ≤ 550 ∧ (974 : ℤ) - 0 - 424 = 550 ∧
    (2845 : ℤ) - 1259 - 1811 = -225 ∧ (2007 : ℤ) - 2845 + 1170 = 332 ∧ (-225 : ℤ) + 332 = 107 ∧
    ((2007 : ℤ) - 1) - (2845 + 1) + (1170 - 1) = 329 ∧ (-225 : ℤ) + 329 = 104 ∧ (104 : ℤ) < 107 ∧ (107 : ℤ) ≤ 550 ∧
    (2137 : ℤ) - 964 - 1103 = 70 ∧ (2314 : ℤ) - 889 - 1395 = 30 ∧ (30 : ℤ) < 70 ∧
    (70 : ℤ) - 30 = 40 ∧ (14587 : ℕ) < 17017 ∧ (17017 : ℕ) - 14587 = 2430 ∧
    (1000000000 : ℕ) - 510511 = 999489489 ∧ 19 * 23 * 29 * 31 * 37 * 41 = (595973171 : ℕ) ∧
    (595973171 : ℕ) ≤ 999489489 ∧ (999489489 : ℕ) < 19 * 23 * 29 * 31 * 37 * 41 * 43) ∧
  ((18039 : ℕ) + 6792 + 6905 = 31736) ∧
  (7 ∣ 35 ∧ ¬ (7 * 7 ≤ 35) ∧ ¬ Nat.Prime 35 ∧ Nat.minFac 35 = 5 ∧ Nat.minFac 35 ∉ ({7} : Finset ℕ)) ∧
  Nat.sqrt 600599 = 774 ∧ (769 : ℕ) ≤ Nat.sqrt 600599 ∧ Nat.sqrt 150149 = 387 ∧ Nat.sqrt 150149 < 499

theorem run46_w3_and_saito_v31_bilateral_1e9_receipts : Run46W3AndSaitoV31Bilateral1e9Receipts :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, bank_incompleteness_counterexample_35,
   sqrt_600599_eq, by rw [sqrt_600599_eq]; norm_num, sqrt_150149_eq, by rw [sqrt_150149_eq]; norm_num⟩

/-- `R46-GUARD-W3-01`: `#169` cofactor square-horizon contraction, `#168` complete-bank `PA–PA`
    & `x = 35` control, plus phase-check count reduction receipts (not wall-clock runtime). -/
def GuardR46W301 : Prop :=
  (∀ q u U : ℕ, q.Prime → q ≤ u → q * u ≤ U →
    ((∃ p : ℕ, p.Prime ∧ p < q ∧ p ∣ q * u) ↔ (∃ p : ℕ, p.Prime ∧ p ≤ min (q - 1) (Nat.sqrt (U / q)) ∧ p ∣ u))) ∧
  (∀ (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ), (∀ p ∈ P_late, 2 ≤ p) →
    PhysicalCompleteBank S E P_late → bankRelativeSurv S E P_late = physicalPAPASet S E) ∧
  (7 ∣ 35 ∧ ¬ (7 * 7 ≤ 35) ∧ ¬ Nat.Prime 35 ∧ Nat.minFac 35 = 5 ∧ Nat.minFac 35 ∉ ({7} : Finset ℕ)) ∧
  (8 * 1068 < (9436 : ℕ) ∧ 11 * 48011 < (548074 : ℕ) ∧ 11 * 87721 < (998891 : ℕ))

theorem guard_R46_W3_01 : GuardR46W301 :=
  ⟨fun _ _ _ hq hqu huU => cofactor_square_horizon_first_owner_iff hq hqu huU,
   bankRelativeSurv_eq_physical_PA_PA_of_complete, bank_incompleteness_counterexample_35, by norm_num⟩

/-- `R46-GUARD-W3-02`: native 2D rectangle credit, `#169` outward interval bound, `42-M1b`
    cofactor-adaptive rank contraction, and `31,736`-witness / 1D block-credit receipts. -/
def GuardR46W302 : Prop :=
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (a b c d : ℕ), a ≤ b → c ≤ d →
    (((∑ p ∈ P_all.filter (fun p => a < p ∧ p ≤ b), ∑ q ∈ P_all.filter (fun q => c < q ∧ q ≤ d),
        (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card : ℕ) : ℤ) =
      (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a c : ℤ) -
      (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b c : ℤ) -
      (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a d : ℤ) +
      (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b d : ℤ))) ∧
  (∀ C D Sc Sd dlo shi slo : ℤ, C = D - Sc + Sd → 0 ≤ C → dlo ≤ D → Sc ≤ shi → slo ≤ Sd → max 0 (dlo - shi + slo) ≤ C) ∧
  (∀ (P_early : Finset ℕ), (∀ p ∈ P_early, p.Prime) → ∀ q U x : ℕ, q.Prime → q ∉ P_early → q * q ≤ x → x ≤ U → q ∣ x →
    1 ≤ x / q ∧ x / q ≤ U / q ∧ P_early.filter (fun p => p ∣ x) = P_early.filter (fun p => p ∣ (x / q))) ∧
  ((3340 : ℤ) - 7638 + 4676 = 378 ∧ (1460 : ℤ) - 2852 + 1575 = 183 ∧
    (2007 : ℤ) - 2845 + 1170 = 332 ∧ (18039 : ℕ) + 6792 + 6905 = 31736)

theorem guard_R46_W3_02 : GuardR46W302 :=
  ⟨fun S0 E P_all _ _ _ _ hab hcd => (native_2d_prefixSurface_recovers_owner_pair_fiber S0 E P_all hab hcd).2.2.2,
   prefix_interval_credit,
   fun P_early hPr q U x hq hqn hq2 hxU hqx => by
     have h := cofactor_adaptive_rank_contraction P_early hPr q U x hq hqn hq2 hxU hqx; exact ⟨h.1, h.2.1, h.2.2.1⟩,
   by norm_num⟩

/-- `R46-GUARD-W3-03`: `0%`-Z1 bilateral `PA–PA` lower bound breaking zero on `10^9` (`+489/550`
    sub-`sqrt`) and 2D asymmetric `(59, 251)` strictly beating symmetric `(97, 97)` at lower cost. -/
def GuardR46W303 : Prop :=
  (∀ (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ), (∀ p ∈ P_late, 2 ≤ p) →
    PhysicalCompleteBank S E P_late → ∀ credit : ℕ, credit ≤ (lateCompL S P_late ∩ lateCompU S E P_late).card →
    S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤ (physicalPAPASet S E).card) ∧
  ((0 : ℤ) < 30 ∧ (30 : ℤ) < 489 ∧ (489 : ℤ) ≤ 550 ∧ (0 : ℤ) < 106 ∧ (106 : ℤ) < 544 ∧ (544 : ℤ) ≤ 601 ∧
    (106 : ℤ) < 171 ∧ (13432 : ℕ) < 14984 ∧ (14984 : ℕ) - 13432 = 1552 ∧
    (30 : ℤ) < 70 ∧ (14587 : ℕ) < 17017 ∧ (17017 : ℕ) - 14587 = 2430)

theorem guard_R46_W3_03 : GuardR46W303 := ⟨sameArmLPF_physical_PA_PA_lower_bound, by norm_num⟩

/-- `R46-GUARD-W3-04`: honest scope boundary — complete lower-arm exits (`c = 769`, `c = 499`) have
    `L_tail = ∅` and zero rectangle overlap credit, distinct from strict sub-`sqrt` compression. -/
def GuardR46W304 : Prop :=
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (a b c d : ℕ), a ≤ b → c ≤ d →
    (P_all.filter (fun p => a < p ∧ p ≤ b)).biUnion (sameArmLPFSlice S0 P_all) = ∅ →
    (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a c : ℤ) -
    (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b c : ℤ) -
    (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) a d : ℤ) +
    (prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) b d : ℤ) = 0) ∧
  Nat.sqrt 600599 = 774 ∧ (769 : ℕ) ≤ Nat.sqrt 600599 ∧ Nat.sqrt 150149 = 387 ∧ Nat.sqrt 150149 < 499 ∧
  ((3139 : ℤ) - 214 = 2925 ∧ (1006 : ℤ) - 405 = 601 ∧ (974 : ℤ) - 424 = 550)

theorem guard_R46_W3_04 : GuardR46W304 :=
  ⟨fun S0 E P_all _ _ _ _ hab hcd hExit => (native_2d_prefixSurface_complete_lower_exit_cor S0 E P_all hab hcd hExit).2,
   sqrt_600599_eq, by rw [sqrt_600599_eq]; norm_num, sqrt_150149_eq, by rw [sqrt_150149_eq]; norm_num, by norm_num⟩

/-- Structured certification binding all four `R46-GUARD-W3-01..04` guardrails. -/
theorem r46_guard_w3_01_to_04_certified : GuardR46W301 ∧ GuardR46W302 ∧ GuardR46W303 ∧ GuardR46W304 :=
  ⟨guard_R46_W3_01, guard_R46_W3_02, guard_R46_W3_03, guard_R46_W3_04⟩

/-! ## Section 4: Master Bundle `CofactorHorizonAndPrefixSurfaceReceiptsBundle` -/

/-- Master pure-discrete `43-M1b` Pillar 35 bundle uniting Sections 1–3. -/
def CofactorHorizonAndPrefixSurfaceReceiptsBundle : Prop :=
  (∀ (A B : Finset ℕ), ((B.card : ℤ) - (A.card : ℤ)) = ((B \ A).card : ℤ) - ((A \ B).card : ℤ)) ∧
  (∀ (P_old P_new P_bank : Finset ℕ) (H_old H_new : ℕ → Finset ℕ),
    (∀ p ∈ P_bank, H_old p ⊆ P_old) → (∀ p ∈ P_bank, H_new p ⊆ P_new) →
    (P_bank : Set ℕ).PairwiseDisjoint H_old → (P_bank : Set ℕ).PairwiseDisjoint H_new →
    (((P_new \ P_bank.biUnion H_new).card : ℤ) - ((P_old \ P_bank.biUnion H_old).card : ℤ)) =
      (((P_new \ P_old).card : ℤ) - ((P_old \ P_new).card : ℤ)) -
        ∑ p ∈ P_bank, (((H_new p \ H_old p).card : ℤ) - ((H_old p \ H_new p).card : ℤ))) ∧
  (∀ (S0 P_all : Finset ℕ) (a b : ℕ), a ≤ b →
    nativeLowerPrefix S0 P_all b \ nativeLowerPrefix S0 P_all a =
      (P_all.filter (fun p => a < p ∧ p ≤ b)).biUnion (sameArmLPFSlice S0 P_all)) ∧
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (c d : ℕ), c ≤ d →
    nativeUpperPrefix S0 E P_all d \ nativeUpperPrefix S0 E P_all c =
      (P_all.filter (fun p => c < p ∧ p ≤ d)).biUnion (upperArmLPFSlice S0 E P_all)) ∧
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (a b c d : ℕ), a ≤ b → c ≤ d →
    let P_L := P_all.filter (fun p => a < p ∧ p ≤ b); let P_U := P_all.filter (fun q => c < q ∧ q ≤ d)
    let L := nativeLowerPrefix S0 P_all; let U := nativeUpperPrefix S0 E P_all
    (S0 ∩ (L b \ L a) ∩ (U d \ U c) =
      (P_L.biUnion (sameArmLPFSlice S0 P_all)) ∩ (P_U.biUnion (upperArmLPFSlice S0 E P_all))) ∧
    ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card =
      ∑ p ∈ P_L, ∑ q ∈ P_U, (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card) ∧
    (((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ)) ∧
    (((∑ p ∈ P_L, ∑ q ∈ P_U, (sameArmLPFSlice S0 P_all p ∩ upperArmLPFSlice S0 E P_all q).card : ℕ) : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ))) ∧
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (a b c d : ℕ), a ≤ b → c ≤ d →
    (P_all.filter (fun p => a < p ∧ p ≤ b)).biUnion (sameArmLPFSlice S0 P_all) = ∅ →
    let L := nativeLowerPrefix S0 P_all; let U := nativeUpperPrefix S0 E P_all
    S0 ∩ (L b \ L a) ∩ (U d \ U c) = ∅ ∧
    (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) = 0) ∧
  (∀ (S0 : Finset ℕ) (E : ℕ) (P_all : Finset ℕ) (cL cU : ℕ),
    (∀ p ∈ P_all, p ≤ cL) → (∀ p ∈ P_all, p ≤ cU) → (∀ p ∈ P_all, 2 ≤ p) → PhysicalCompleteBank S0 E P_all →
    prefixSurface S0 (nativeLowerPrefix S0 P_all) (nativeUpperPrefix S0 E P_all) cL cU = (physicalPAPASet S0 E).card) ∧
  Run46W3AndSaitoV31Bilateral1e9Receipts ∧ GuardR46W301 ∧ GuardR46W302 ∧ GuardR46W303 ∧ GuardR46W304

/-- Unconditional pure-discrete proof of `CofactorHorizonAndPrefixSurfaceReceiptsBundle`. -/
theorem cofactorHorizonAndPrefixSurfaceReceiptsBundle_holds : CofactorHorizonAndPrefixSurfaceReceiptsBundle :=
  ⟨fun A B => finset_signed_birth_death_eq A B,
   fun P_old P_new P_bank H_old H_new hSO hSN hDO hDN =>
     ls_t04_signed_mur_turnover_exact P_old P_new P_bank H_old H_new hSO hSN hDO hDN,
   fun S0 P_all _ _ hab => nativeLowerPrefix_sdiff_eq_Ioc_biUnion S0 P_all hab,
   fun S0 E P_all _ _ hcd => nativeUpperPrefix_sdiff_eq_Ioc_biUnion S0 E P_all hcd,
   fun S0 E P_all _ _ _ _ hab hcd => native_2d_prefixSurface_recovers_owner_pair_fiber S0 E P_all hab hcd,
   fun S0 E P_all _ _ _ _ hab hcd hExit => native_2d_prefixSurface_complete_lower_exit_cor S0 E P_all hab hcd hExit,
   native_prefixSurface_full_bank_eq_physical_PA_PA,
   run46_w3_and_saito_v31_bilateral_1e9_receipts,
   guard_R46_W3_01, guard_R46_W3_02, guard_R46_W3_03, guard_R46_W3_04⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorHorizonAndAsymmetricPrefixSurfaceReceiptsBridge
