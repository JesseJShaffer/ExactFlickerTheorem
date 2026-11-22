import Goldbach.Research.PairedContinuation.SemiprimeWitnessReturn

/-! Physical prime addresses shared by several smaller FTDM frames.
Cleaned of linear-arithmetic automation (`LAW-5`). -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- The earlier evens that have the given prime address on either arm. -/
def supportingCenters (A x : ℕ) (C : Finset ℕ) : Finset ℕ :=
  C.filter fun F => x ∈ donors A F

/-- All addresses in a chosen physical tile shared by every frame in J. -/
def commonPivots (A : ℕ) (B J : Finset ℕ) : Finset ℕ :=
  B.filter fun x => ∀ F ∈ J, x ∈ donors A F

/-- The count also applies after deleting specified obstruction addresses on
each old frame separately, before selecting the k shared frames. -/
theorem clipped_pivot_incidence (rows : ℕ → Finset ℕ) (k : ℕ) (B C : Finset ℕ) :
    ∑ J ∈ C.powersetCard k, (B.filter fun x => ∀ F ∈ J, x ∈ rows F).card =
      ∑ x ∈ B, (C.filter fun F => x ∈ rows F).card.choose k := by
  classical
  have fibers (x : ℕ) :
      ((C.powersetCard k).filter fun J => ∀ F ∈ J, x ∈ rows F) =
        (C.filter fun F => x ∈ rows F).powersetCard k := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨sub, size⟩, hx⟩
      exact ⟨fun F hF => Finset.mem_filter.mpr ⟨sub hF, hx F hF⟩, size⟩
    · rintro ⟨sub, size⟩
      exact ⟨⟨fun F hF => (Finset.mem_filter.mp (sub hF)).1, size⟩,
        fun F hF => (Finset.mem_filter.mp (sub hF)).2⟩
  calc
    _ = ∑ J ∈ C.powersetCard k, ∑ x ∈ B, if ∀ F ∈ J, x ∈ rows F then 1 else 0 := by
      simp [Finset.sum_boole]
    _ = ∑ x ∈ B, ∑ J ∈ C.powersetCard k, if ∀ F ∈ J, x ∈ rows F then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_boole, fibers]

/-- Count all choices of k earlier FTDM frames and a shared physical address. -/
theorem common_pivot_incidence (A k : ℕ) (B C : Finset ℕ) :
    ∑ J ∈ C.powersetCard k, (commonPivots A B J).card =
      ∑ x ∈ B, (supportingCenters A x C).card.choose k :=
  clipped_pivot_incidence (donors A) k B C

/-- A lower bound from old frames alone selects distinct centers sharing more than m pivots. -/
theorem exists_common_pivots_of_mass {A k m : ℕ} {B C : Finset ℕ}
    (mass : C.card.choose k * m < ∑ x ∈ B, (supportingCenters A x C).card.choose k) :
    ∃ J ∈ C.powersetCard k, m < (commonPivots A B J).card := by
  by_contra! h
  rw [← common_pivot_incidence] at mass
  have bound := Finset.sum_le_sum h
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard] at bound
  exact Nat.not_lt_of_ge bound mass

/-- Every matched earlier frame exposes a source dividing the returned partner
as its own old opposite prime. Two distinct matched frames exclude that source. -/
theorem matched_centers_subsingleton {A E x q : ℕ} {C : Finset ℕ}
    (hA : 0 < A) (hq : q.Prime) (hit : q ∣ E - x) (fit : ∀ F ∈ C, F ≤ E) :
    ((supportingCenters A x C).filter fun F => q ∣ E - F) ⊆ {x + q} := by
  intro F hF
  obtain ⟨hs, shift⟩ := Finset.mem_filter.mp hF
  obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hs
  obtain ⟨hxf, _, hpartner⟩ := (mem_donors hA).mp hd
  have heq := (Nat.prime_dvd_prime_iff_eq hq hpartner).mp
    ((phase_of_shift hxf (fit F hc) shift).mp hit)
  have hadd := Nat.sub_add_cancel hxf
  exact Finset.mem_singleton.mpr (by linarith)

/-- A product at a single pivot must have a partner in every arm's own catalog. -/
def compatiblePivots (E : ℕ) (J Q : Finset ℕ) (arm : ℕ → Finset ℕ) : Finset ℕ :=
  Q.filter fun n => ∀ F ∈ J, 2 * E - F - n ∈ arm F

theorem compatiblePivots_anti {E : ℕ} {J K Q : Finset ℕ} {arm : ℕ → Finset ℕ} (sub : J ⊆ K) :
    compatiblePivots E K Q arm ⊆ compatiblePivots E J Q arm := by
  intro n hn
  obtain ⟨hq, hs⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hq, fun F hF => hs F (sub hF)⟩

/-- Each losing pivot maps injectively to one jointly compatible physical
upper entry. The catalogs may include earlier P-ven strikes on a clipped arm. -/
theorem common_return_budget {A E : ℕ} {X J Q : Finset ℕ} {arm : ℕ → Finset ℕ}
    (hA : 0 < A) (hJ : J.Nonempty) (fit : ∀ F ∈ J, F ≤ E / 2)
    (old : ∀ x ∈ X, ∀ F ∈ J, x ∈ donors A F)
    (pivotCover : ∀ x ∈ X, ¬ (E - x).Prime → E - x ∈ Q)
    (armCover : ∀ x ∈ X, ∀ F ∈ J, ¬ (E - (F - x)).Prime → E - (F - x) ∈ arm F) :
    X.card ≤ (X.filter fun x => x ∈ frameWinners A E ∨
        ∃ F ∈ J, F - x ∈ frameWinners A E).card + (compatiblePivots E J Q arm).card := by
  classical
  let good := fun x => x ∈ frameWinners A E ∨ ∃ F ∈ J, F - x ∈ frameWinners A E
  let bad := X.filter fun x => ¬ good x
  obtain ⟨F₀, h₀⟩ := hJ
  have hxfit {x} (hx : x ∈ X) := ((mem_donors hA).mp (old x hx F₀ h₀)).1.trans (fit F₀ h₀)
  have bound : bad.card ≤ (compatiblePivots E J Q arm).card := by
    apply Finset.card_le_card_of_injOn (fun x => E - x)
    · intro x hx
      obtain ⟨hX, miss⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hp, _⟩ := (mem_donors hA).mp (old x hX F₀ h₀)
      apply Finset.mem_filter.mpr
      refine ⟨pivotCover x hX (fun h => miss (Or.inl ((mem_frameWinners hA).mpr
        ⟨⟨hp.two_le, hxfit hX⟩, hp, h⟩))), ?_⟩
      intro F hF
      obtain ⟨hxf, _, ht⟩ := (mem_donors hA).mp (old x hX F hF)
      have hf := fit F hF
      have hFE : F ≤ E := hf.trans (Nat.div_le_self E 2)
      have hxE : x ≤ E := hxf.trans hFE
      have hsub_eq : 2 * E - F - (E - x) = E - (F - x) := by
        have h1 := Nat.sub_add_cancel hxf
        have h2 := Nat.sub_add_cancel hFE
        have h3 := Nat.sub_add_cancel hxE
        have h4 : F - x ≤ E := (Nat.sub_le F x).trans hFE
        have h5 := Nat.sub_add_cancel h4
        have h8 : F ≤ 2 * E := hFE.trans (Nat.le_mul_of_pos_left E (Nat.succ_pos 1))
        have h9 := Nat.sub_add_cancel h8
        have h6 : E - x ≤ 2 * E - F := by linarith
        have h7 := Nat.sub_add_cancel h6
        linarith
      rw [hsub_eq]
      exact armCover x hX F hF (fun h => miss (Or.inr ⟨F, hF, (mem_frameWinners hA).mpr
        ⟨⟨ht.two_le, (Nat.sub_le F x).trans hf⟩, ht, h⟩⟩))
    · intro x hx y hy eqn
      have h₁ := (hxfit (Finset.mem_filter.mp hx).1).trans (Nat.div_le_self E 2)
      have h₂ := (hxfit (Finset.mem_filter.mp hy).1).trans (Nat.div_le_self E 2)
      change E - x = E - y at eqn
      have s₁ := Nat.sub_add_cancel h₁
      have s₂ := Nat.sub_add_cancel h₂
      linarith
  have split := Finset.card_filter_add_card_filter_not (s := X) good
  change _ + bad.card = X.card at split
  exact split ▸ Nat.add_le_add_left bound _

/-- A target winner can serve as the pivot itself and once on each reflected
arm. This bounds the actual number of distinct unordered target pairs. -/
theorem common_floor_on_target {A E : ℕ} {X J Q : Finset ℕ} {arm : ℕ → Finset ℕ}
    (hA : 0 < A) (hJ : J.Nonempty) (fit : ∀ F ∈ J, F ≤ E / 2)
    (old : ∀ x ∈ X, ∀ F ∈ J, x ∈ donors A F)
    (pivotCover : ∀ x ∈ X, ¬ (E - x).Prime → E - x ∈ Q)
    (armCover : ∀ x ∈ X, ∀ F ∈ J, ¬ (E - (F - x)).Prime → E - (F - x) ∈ arm F) :
    X.card ≤ (1 + J.card) * (frameWinners A E).card + (compatiblePivots E J Q arm).card := by
  let W := frameWinners A E
  let hit := X.filter fun x => x ∈ W ∨ ∃ F ∈ J, F - x ∈ W
  let back := fun F : ℕ => W.image (F - ·)
  have sub : hit ⊆ W ∪ J.biUnion back := by
    intro x hx
    obtain ⟨hx, h | ⟨F, hF, h⟩⟩ := Finset.mem_filter.mp hx
    · exact Finset.mem_union_left _ h
    · have ha := ((mem_donors hA).mp (old x hx F hF)).1
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF,
        Finset.mem_image.mpr ⟨F - x, h, Nat.sub_sub_self ha⟩⟩)
  have hsum : (J.biUnion back).card ≤ J.card * W.card := by
    have each (F : ℕ) (_ : F ∈ J) : (back F).card ≤ W.card := Finset.card_image_le
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.card_biUnion_le (s := J) (t := back)).trans (Finset.sum_le_sum each)
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hsum _))
  rw [← one_add_mul] at h
  exact (common_return_budget hA hJ fit old pivotCover armCover).trans (Nat.add_le_add_right h _)

theorem goldbach_of_common_pivot_surplus {A E : ℕ} {X J Q : Finset ℕ} {arm : ℕ → Finset ℕ}
    (hA : 0 < A) (hJ : J.Nonempty) (fit : ∀ F ∈ J, F ≤ E / 2)
    (old : ∀ x ∈ X, ∀ F ∈ J, x ∈ donors A F)
    (pivotCover : ∀ x ∈ X, ¬ (E - x).Prime → E - x ∈ Q)
    (armCover : ∀ x ∈ X, ∀ F ∈ J, ¬ (E - (F - x)).Prime → E - (F - x) ∈ arm F)
    (surplus : (compatiblePivots E J Q arm).card < X.card) : Nonempty (GoldbachPrimePair E) := by
  apply (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach hA E).mp
  apply Finset.card_pos.mp
  have h := common_floor_on_target hA hJ fit old pivotCover armCover
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero, Nat.zero_add] at h
  exact Nat.not_lt_of_ge h surplus

/-- A quotient-bounded role may be filled directly from the placed LPF/GPF
products after every earlier proper owner has cleared it. -/
theorem role_catalog_iff {A z L H n : ℕ} (hz : 0 < z) (hl : L ≤ n) (hh : n ≤ H)
    (h₂ : 2 ≤ n) (floor : H / z < z ^ 2) (head : earlierOwnersClear A z n) :
    n ∈ upperProducts z L H ↔ ¬ n.Prime :=
  ⟨catalog_composite, composite_mem_upperProducts hz hl hh h₂ floor head⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
