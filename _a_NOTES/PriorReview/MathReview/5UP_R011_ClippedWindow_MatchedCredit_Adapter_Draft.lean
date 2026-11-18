import Mathlib

/-!
  R011 standalone mathematical adapter, not compiled in this environment.
  All operations work on physical finite sites, not on a primorial torus.
  No `axiom`, no `sorry`, and no assertion of the unproved universal margin.
  A developer should first replay this in the pinned FiberSpace host environment,
  then connect with the actual H2/H3 native APIs and audit imported axioms.
-/

namespace FiveUP.R011WindowDraft

/-- Window start coordinates on the native lower-endpoint interval. -/
def windowStarts (M L : ℕ) : Finset ℕ := Finset.Icc 2 (M + 1 - L)

/-- The half-open physical window `[a,a+L)`. -/
def withinWindow (a L x : ℕ) : Prop := a ≤ x ∧ x < a + L

/-- Clip an arbitrary physical residual carrier to one real window. -/
def windowSites (R : Finset ℕ) (a L : ℕ) : Finset ℕ :=
  R.filter (withinWindow a L)

/-- Exact, phase-preserving number of admissible starts containing x. -/
def clippedWeight (M L x : ℕ) : ℕ :=
  ((windowStarts M L).filter (fun a => withinWindow a L x)).card

/-- Every physical-window site belongs to the original carrier. -/
theorem windowSites_subset (R : Finset ℕ) (a L : ℕ) : windowSites R a L ⊆ R := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

/-- A tail-owner strike set is a physical set with its proper-factor guards
    already discharged in the caller's construction. -/
variable {ι : Type*} [DecidableEq ι]

def clippedOwnerHits (strikes : ι → Finset ℕ) (R : Finset ℕ) (i : ι) : Finset ℕ :=
  (strikes i) ∩ R

/-- Count *labelled* tail hits, not distinct obstructed sites. -/
def rawIncidence (labels : Finset ι) (strikes : ι → Finset ℕ) (R : Finset ℕ) : ℕ :=
  ∑ i ∈ labels, (clippedOwnerHits strikes R i).card

/-- Collision credit for a list of pairwise label-disjoint edges. -/
def pairCredit (edges : Finset (ι × ι)) (strikes : ι → Finset ℕ) (R : Finset ℕ) : ℕ :=
  ∑ e ∈ edges, (((strikes e.1) ∩ (strikes e.2)) ∩ R).card

/-- Exact matching validity is an explicit hypothesis, not assumed by name. -/
def ValidMatching (edges : Finset (ι × ι)) : Prop :=
  (∀ e ∈ edges, e.1 ≠ e.2) ∧
  (∀ e ∈ edges, ∀ f ∈ edges, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

/-- Signed physical-local certificate. -/
def matchedBound (labels : Finset ι) (strikes : ι → Finset ℕ)
    (edges : Finset (ι × ι)) (R : Finset ℕ) : ℤ :=
  (R.card : ℤ) - (rawIncidence labels strikes R : ℤ) +
    (pairCredit edges strikes R : ℤ)

def windowMatchedBound (labels : Finset ι) (strikes : ι → Finset ℕ)
    (edges : Finset (ι × ι)) (R : Finset ℕ) (a L : ℕ) : ℤ :=
  matchedBound labels strikes edges (windowSites R a L)

/-- Complete physical sliding sum. H3 gives its exact clipped carrier weight. -/
def totalWindowBound (labels : Finset ι) (strikes : ι → Finset ℕ)
    (edges : Finset (ι × ι)) (R : Finset ℕ) (M L : ℕ) : ℤ :=
  ∑ a ∈ windowStarts M L, windowMatchedBound labels strikes edges R a L

/-!
Prove on the host, in this order:
  (1) clippedWeight = exact Nat clipped inclusive interval cardinality (H3).
  (2) finite window/site Fubini; preserve all H3 boundary weights.
  (3) 2*c(x) ≤ k(x) from explicit ValidMatching and edges ⊆ labels×labels.
  (4) matchedBound ≤ cardinal of sites with zero proper tail-owner strikes.
  (5) connect those zero-hit sites to native Goldbach incidence, with
      self-prime source exceptions and all prime horizons retained.
  (6) native H2 first-owner/weighted pair/nested credit comparison only with
      a typed physical carrier map. No direct Raw/Q*/K/J equality assumed.
  (7) independently prove a positive local/averaged bound for every target
      beyond a certified threshold. This is NOT a theorem in R011.
-/

end FiveUP.R011WindowDraft
