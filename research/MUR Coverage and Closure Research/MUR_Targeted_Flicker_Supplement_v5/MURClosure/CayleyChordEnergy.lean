import MURClosure.CayleyPhasePosition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort

/-!
# Exact Cayley chords and ordered insertion energy

The Euclidean point uses the two coordinates of the verified native chart.
All banks retain their natural midpoint and radii. The rational energy and
its insertion identity are proved here without importing unreplayed sources.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- The native two-coordinate chart in the Euclidean, rather than product, metric. -/
noncomputable def nativeCayleyEuclideanPoint (M r : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(nativeCayleyPosition M r).1, (nativeCayleyPosition M r).2]

/-- The explicit squared Euclidean chord between two original radii. -/
noncomputable def nativeCayleyChordSq (M r s : ℕ) : ℝ :=
  ((nativeCayleyPosition M s).1 - (nativeCayleyPosition M r).1) ^ 2 +
    ((nativeCayleyPosition M s).2 - (nativeCayleyPosition M r).2) ^ 2

/-- Exact rational chord energy on a fixed midpoint chart. -/
def cayleyChordEnergyQ (M r s : ℚ) : ℚ :=
  4 * M ^ 2 * (s - r) ^ 2 / ((M ^ 2 + r ^ 2) * (M ^ 2 + s ^ 2))

theorem nativeCayleyEuclideanPoint_dist_sq (M r s : ℕ) :
    dist (nativeCayleyEuclideanPoint M s) (nativeCayleyEuclideanPoint M r) ^ 2 =
      nativeCayleyChordSq M r s := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [nativeCayleyEuclideanPoint, nativeCayleyChordSq, Fin.sum_univ_two,
    Real.dist_eq]

/-- The squared Euclidean chord is the exact rational expression in the addresses. -/
theorem nativeCayleyChordSq_eq {M : ℕ} (hM : 0 < M) (r s : ℕ) :
    nativeCayleyChordSq M r s =
      4 * (M : ℝ) ^ 2 * ((s : ℝ) - (r : ℝ)) ^ 2 /
        (((M : ℝ) ^ 2 + (r : ℝ) ^ 2) * ((M : ℝ) ^ 2 + (s : ℝ) ^ 2)) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : (M : ℝ) ^ 2 + (r : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hs : (M : ℝ) ^ 2 + (s : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [nativeCayleyChordSq, nativeCayleyPosition]
  field_simp [hr, hs]
  ring

/-- The real geometric energy is the cast of an exact rational calculation. -/
theorem nativeCayleyChordSq_eq_rat {M : ℕ} (hM : 0 < M) (r s : ℕ) :
    nativeCayleyChordSq M r s = (cayleyChordEnergyQ M r s : ℝ) := by
  rw [nativeCayleyChordSq_eq hM]
  push_cast [cayleyChordEnergyQ]
  rfl

theorem nativeCayleyChordSq_nonneg (M r s : ℕ) :
    0 ≤ nativeCayleyChordSq M r s := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The rational insertion identity needs no ordering assumption. -/
theorem cayleyChordEnergyQ_insertion_drop {M : ℚ} (hM : 0 < M) (x y z : ℚ) :
    cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y - cayleyChordEnergyQ M y z =
      8 * M ^ 2 * (y - x) * (z - y) * (M ^ 2 + x * z) /
        ((M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2)) := by
  have hx : M ^ 2 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hy : M ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hz : M ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [cayleyChordEnergyQ]
  field_simp [hx, hy, hz]
  ring

/-- Ordered points on the signed semicircle have a nonnegative insertion drop. -/
theorem cayleyChordEnergyQ_insertion_nonneg {M x y z : ℚ} (hM : 0 < M)
    (hx : -M ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ M) :
    0 ≤ cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y -
      cayleyChordEnergyQ M y z := by
  rw [cayleyChordEnergyQ_insertion_drop hM]
  have hx2 : x ^ 2 ≤ M ^ 2 := by nlinarith
  have hz2 : z ^ 2 ≤ M ^ 2 := by nlinarith
  have hcross : 0 ≤ M ^ 2 + x * z := by nlinarith [sq_nonneg (x + z)]
  have hleft : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hright : 0 ≤ z - y := sub_nonneg.mpr hyz
  positivity

/-- The insertion identity on the original natural-radius carrier. -/
theorem nativeCayleyChordSq_insertion_drop {M : ℕ} (hM : 0 < M) (x y z : ℕ) :
    nativeCayleyChordSq M x z - nativeCayleyChordSq M x y - nativeCayleyChordSq M y z =
      8 * (M : ℝ) ^ 2 * ((y : ℝ) - (x : ℝ)) * ((z : ℝ) - (y : ℝ)) *
        ((M : ℝ) ^ 2 + (x : ℝ) * (z : ℝ)) /
          (((M : ℝ) ^ 2 + (x : ℝ) ^ 2) * ((M : ℝ) ^ 2 + (y : ℝ) ^ 2) *
            ((M : ℝ) ^ 2 + (z : ℝ) ^ 2)) := by
  simp_rw [nativeCayleyChordSq_eq_rat hM]
  have hm : (0 : ℚ) < M := by exact_mod_cast hM
  exact_mod_cast cayleyChordEnergyQ_insertion_drop hm (x : ℚ) (y : ℚ) (z : ℚ)

/-- Natural ordered radii have a nonnegative drop, including coincident endpoints. -/
theorem nativeCayleyChordSq_insertion_nonneg {M x y z : ℕ} (hM : 0 < M)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ nativeCayleyChordSq M x z - nativeCayleyChordSq M x y -
      nativeCayleyChordSq M y z := by
  rw [nativeCayleyChordSq_insertion_drop hM]
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hleft : (0 : ℝ) ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr (by exact_mod_cast hxy)
  have hright : (0 : ℝ) ≤ (z : ℝ) - (y : ℝ) := sub_nonneg.mpr (by exact_mod_cast hyz)
  positivity

/-- A genuine interior insertion has strictly positive drop at positive midpoint. -/
theorem nativeCayleyChordSq_insertion_pos {M x y z : ℕ} (hM : 0 < M)
    (hxy : x < y) (hyz : y < z) :
    0 < nativeCayleyChordSq M x z - nativeCayleyChordSq M x y -
      nativeCayleyChordSq M y z := by
  rw [nativeCayleyChordSq_insertion_drop hM]
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hleft : (0 : ℝ) < (y : ℝ) - (x : ℝ) := sub_pos.mpr (by exact_mod_cast hxy)
  have hright : (0 : ℝ) < (z : ℝ) - (y : ℝ) := sub_pos.mpr (by exact_mod_cast hyz)
  positivity

/-- The Euclidean representation retains distinct physical radii at fixed midpoint. -/
theorem nativeCayleyEuclideanPoint_injective {M : ℕ} (hM : 0 < M) :
    Function.Injective (nativeCayleyEuclideanPoint M) := by
  intro r s hrs
  apply nativeCayleyPosition_injective hM
  apply Prod.ext
  · simpa [nativeCayleyEuclideanPoint] using congrArg (fun p => p (0 : Fin 2)) hrs
  · simpa [nativeCayleyEuclideanPoint] using congrArg (fun p => p (1 : Fin 2)) hrs

/-- Finite address cardinality is unchanged by the Euclidean circle representation. -/
theorem card_image_nativeCayleyEuclideanPoint {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    (T.image (nativeCayleyEuclideanPoint M)).card = T.card := by
  classical
  exact Finset.card_image_of_injective T (nativeCayleyEuclideanPoint_injective hM)

/-- Adjacent squared-chord energy with two explicit, uncounted boundary sentinels. -/
noncomputable def nativeCayleyPathEnergy (M : ℕ) : ℕ → ℕ → List ℕ → ℝ
  | lo, hi, [] => nativeCayleyChordSq M lo hi
  | lo, hi, r :: rs => nativeCayleyChordSq M lo r + nativeCayleyPathEnergy M r hi rs

/-- Sorted physical-bank energy; the boundary sentinels do not enter the bank. -/
noncomputable def nativeCayleyBankEnergy (M lo hi : ℕ) (T : Finset ℕ) : ℝ :=
  nativeCayleyPathEnergy M lo hi (T.sort (· ≤ ·))

private theorem nativeCayleyPathEnergy_cons_le {M lo hi r : ℕ} (hM : 0 < M)
    (hlo : lo ≤ r) (hhi : r ≤ hi) (rs : List ℕ) (hrs : ∀ s ∈ rs, r ≤ s) :
    nativeCayleyPathEnergy M lo hi (r :: rs) ≤ nativeCayleyPathEnergy M lo hi rs := by
  cases rs with
  | nil =>
      dsimp [nativeCayleyPathEnergy]
      have hdrop := nativeCayleyChordSq_insertion_nonneg hM hlo hhi
      linarith
  | cons s ss =>
      dsimp [nativeCayleyPathEnergy]
      have hdrop := nativeCayleyChordSq_insertion_nonneg hM hlo (hrs s (by simp))
      linarith

/-- Ordered refinement cannot increase the total squared-chord energy. -/
theorem nativeCayleyPathEnergy_antitone_sublist {M lo hi : ℕ} (hM : 0 < M)
    {coarse fine : List ℕ} (hsub : coarse.Sublist fine)
    (hord : fine.Pairwise (· ≤ ·)) (hbound : ∀ r ∈ fine, lo ≤ r ∧ r ≤ hi) :
    nativeCayleyPathEnergy M lo hi fine ≤ nativeCayleyPathEnergy M lo hi coarse := by
  induction hsub generalizing lo with
  | slnil => exact le_rfl
  | @cons coarse fine r hsub ih =>
      have hp := List.pairwise_cons.mp hord
      have hr := hbound r (by simp)
      have hb : ∀ s ∈ fine, lo ≤ s ∧ s ≤ hi := fun s hs => hbound s (by simp [hs])
      exact (nativeCayleyPathEnergy_cons_le hM hr.1 hr.2 fine hp.1).trans (ih hp.2 hb)
  | @cons_cons coarse fine r hsub ih =>
      have hp := List.pairwise_cons.mp hord
      have hb : ∀ s ∈ fine, r ≤ s ∧ s ≤ hi :=
        fun s hs => ⟨hp.1 s hs, (hbound s (by simp [hs])).2⟩
      simpa only [nativeCayleyPathEnergy] using
        add_le_add (le_refl (nativeCayleyChordSq M lo r)) (ih hp.2 hb)

/-- Finite physical-bank inclusion gives the correctly oriented energy inequality. -/
theorem nativeCayleyBankEnergy_antitone {M lo hi : ℕ} (hM : 0 < M)
    {A B : Finset ℕ} (hAB : A ⊆ B) (hB : ∀ r ∈ B, lo ≤ r ∧ r ≤ hi) :
    nativeCayleyBankEnergy M lo hi B ≤ nativeCayleyBankEnergy M lo hi A := by
  have hs : A.sort (· ≤ ·) ⊆ B.sort (· ≤ ·) := by
    intro r hr
    exact (Finset.mem_sort _).mpr (hAB ((Finset.mem_sort _).mp hr))
  have hsub := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (A.sort_nodup (· ≤ ·)) hs)
    (A.pairwise_sort (· ≤ ·)) (B.pairwise_sort (· ≤ ·))
  exact nativeCayleyPathEnergy_antitone_sublist hM hsub (B.pairwise_sort (· ≤ ·))
    (fun r hr => hB r ((Finset.mem_sort _).mp hr))

/-- A supplied energy deficit on the same clipped frame forces an actual uncatalogued address. -/
theorem nativeCayleyBankEnergy_deficit_witness {M lo hi : ℕ} (hM : 0 < M)
    (hhi : hi ≤ M) (A C : Finset ℕ)
    (hA : ∀ r ∈ A, lo < r ∧ r < hi) (hC : ∀ r ∈ C, lo ≤ r ∧ r ≤ hi)
    (hgap : nativeCayleyBankEnergy M lo hi A < nativeCayleyBankEnergy M lo hi C) :
    ∃ r ∈ A \ C, lo < r ∧ r < hi ∧ r ≤ M ∧
      nativeCayleyEuclideanPoint M r ∉ C.image (nativeCayleyEuclideanPoint M) := by
  classical
  have hnot : ¬ A ⊆ C := by
    intro hsub
    exact (not_lt_of_ge (nativeCayleyBankEnergy_antitone hM hsub hC)) hgap
  obtain ⟨r, hrA, hrC⟩ := Finset.not_subset.mp hnot
  have hr := hA r hrA
  refine ⟨r, Finset.mem_sdiff.mpr ⟨hrA, hrC⟩, hr.1, hr.2, hr.2.le.trans hhi, ?_⟩
  intro himage
  obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp himage
  exact hrC ((nativeCayleyEuclideanPoint_injective hM hsr) ▸ hsC)

/-- The forced address contributes one physical count and one distinct geometric count. -/
theorem nativeCayleyBankEnergy_deficit_card {M lo hi : ℕ} (hM : 0 < M)
    (hhi : hi ≤ M) (A C : Finset ℕ)
    (hA : ∀ r ∈ A, lo < r ∧ r < hi) (hC : ∀ r ∈ C, lo ≤ r ∧ r ≤ hi)
    (hgap : nativeCayleyBankEnergy M lo hi A < nativeCayleyBankEnergy M lo hi C) :
    1 ≤ (A \ C).card ∧
      ((A \ C).image (nativeCayleyEuclideanPoint M)).card = (A \ C).card := by
  classical
  obtain ⟨r, hr, _⟩ := nativeCayleyBankEnergy_deficit_witness hM hhi A C hA hC hgap
  exact ⟨Finset.one_le_card.mpr ⟨r, hr⟩, card_image_nativeCayleyEuclideanPoint hM (A \ C)⟩

end FiveUP.MUR.ReciprocalCofactor
