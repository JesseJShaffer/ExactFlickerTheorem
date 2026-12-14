import Goldbach.Research.ProofPathChecks.CoherentTransferStages

/-! Project prime-input rows onto distinct received greatest factors. Count the
least owners of their reflected complements at the original target and clock. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorOwnerConcentration

open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching (squareStrikes mem_squareStrikes)
open Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers (failed_transfer_owner six_rail_transfers clearsThree)
open Goldbach.Research.ProofPathChecks.RailCellMoments (upperOwner upperOwner_eq)
open Goldbach.Research.SquareTailCoverage (sources mem_sources)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- Distinct GPFs pay at most one row per allowed smaller prime cofactor.
Each factor can carry a different primorial clip or lower-address restriction. -/
theorem greatest_factor_supply {E Z : ℕ} (S : Finset ℕ) (q r : ℕ → ℕ)
    (C : ℕ → Finset ℕ) (rows : ∀ a∈S, Row E Z a (q a) (r a))
    (clip : ∀ a∈S, q a∈C (r a)) :
    S.card ≤ ∑ x∈S.image r, (C x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=r) (fun a (ha : a∈S) => Finset.mem_image_of_mem r ha)]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.card_le_card_of_injOn q
  · intro a ha
    obtain ⟨hs,eq⟩ := Finset.mem_filter.mp ha
    exact eq ▸ clip a hs
  · intro a ha b hb eq
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp ha
    obtain ⟨ht,hf⟩ := Finset.mem_filter.mp hb
    have h1 := (rows a hs).target
    have h2 := (rows b ht).target
    rw [he,eq] at h1
    rw [hf] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)

theorem greatest_factor_prime_cap {E Z H : ℕ} (S : Finset ℕ) (q r : ℕ → ℕ)
    (rows : ∀ a∈S, Row E Z a (q a) (r a)) (bound : ∀ a∈S, q a≤H) :
    S.card ≤ (S.image r).card*(sources H).toFinset.card := by
  simpa using greatest_factor_supply S q r (fun _ => (sources H).toFinset) rows
    (fun a ha => List.mem_toFinset.mpr (mem_sources.mpr ⟨bound a ha,(rows a ha).least⟩))

/-- Source 3 partitions an arbitrary bank of physical rows. On E4 and E10
the two factor pools partition the bank. On E2 and E8 the pools coincide. -/
theorem source_three_pools {E Z : ℕ} (S : Finset ℕ) (q r : ℕ → ℕ)
    (rows : ∀ a∈S, Row E Z a (q a) (r a)) (large : ∀ a∈S, 3<a ∧ 3<q a) :
    let Q := S.filter fun a => ¬3∣E-q a
    let R := S.filter fun a => ¬3∣E-r a
    let U := S.filter fun a => q a%3=1
    ((E%12=0 ∨ E%12=6) → Q=S ∧ R=S) ∧
    ((E%12=4 ∨ E%12=10) → Disjoint Q R ∧ Q∪R=S) ∧
    ((E%12=2 ∨ E%12=8) → Q=U ∧ R=U) := by
  intro Q R U
  have states (a : ℕ) (ha : a∈S) :
      ((E%12=0 ∨ E%12=6) → ¬3∣E-q a ∧ ¬3∣E-r a) ∧
      ((E%12=4 ∨ E%12=10) → ((¬3∣E-q a) ↔ 3∣E-r a)) ∧
      ((E%12=2 ∨ E%12=8) → ((¬3∣E-q a) ↔ q a%3=1) ∧ ((¬3∣E-r a) ↔ q a%3=1)) := by
    have h := six_rail_transfers (rows a ha) (large a ha).1 (large a ha).2
    by_cases u : 3∣E-q a <;> by_cases v : 3∣E-r a <;> by_cases z : q a%3=1 <;>
      simp_all [clearsThree]
  refine ⟨?_,?_,?_⟩
  · intro he
    exact ⟨Finset.filter_eq_self.mpr (fun a ha => ((states a ha).1 he).1),
      Finset.filter_eq_self.mpr (fun a ha => ((states a ha).1 he).2)⟩
  · intro he
    constructor
    · apply Finset.disjoint_left.mpr
      intro a hq hr
      obtain ⟨hs,hq'⟩ := Finset.mem_filter.mp hq
      exact (Finset.mem_filter.mp hr).2 (((states a hs).2.1 he).mp hq')
    · ext a
      simp only [Q,R,Finset.mem_union,Finset.mem_filter]
      by_cases ha : a∈S
      · have h := (states a ha).2.1 he
        tauto
      · tauto
  · intro he
    exact ⟨Finset.filter_congr (fun a ha => ((states a ha).2.2 he).1),
      Finset.filter_congr (fun a ha => ((states a ha).2.2 he).2)⟩

def reciprocalMass (F : Finset ℕ) : ℚ := ∑ p∈F, (1:ℚ)/p

def allowedSources (E H : ℕ) : Finset ℕ := (sources H).toFinset.filter fun p => ¬p∣E

def heavy (A E : ℕ) (X P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  P.filter fun p => k ≤ (X.filter fun x => upperOwner A E x=p).card

def avoiding (E : ℕ) (X F : Finset ℕ) : Finset ℕ :=
  X.filter fun x => Disjoint F (squareStrikes (E-x))

private theorem outside_heavy {A E k : ℕ} (X P : Finset ℕ)
    (owner : ∀ x∈X, upperOwner A E x∈P ∧ upperOwner A E x∈squareStrikes (E-x)) :
    (avoiding E X (heavy A E X P k)).card ≤ P.card*(k-1) := by
  let Y := avoiding E X (heavy A E X P k)
  have sub : Y⊆X := Finset.filter_subset _ _
  have hm := Finset.card_eq_sum_card_fiberwise (f:=upperOwner A E)
    (fun x (hx : x∈Y) => (owner x (sub hx)).1)
  change Y.card≤_
  calc
    Y.card = _ := hm
    _ ≤ ∑ _p∈P, (k-1) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hh : p∈heavy A E X P k
      · have empty : Y.filter (fun x => upperOwner A E x=p)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hy,hkey⟩ := Finset.mem_filter.mp hx
          have strike := (owner x (sub hy)).2
          rw [hkey] at strike
          exact Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 hh strike
        simp [empty]
      · have less : ¬k≤(X.filter fun x => upperOwner A E x=p).card :=
          fun h => hh (Finset.mem_filter.mpr ⟨hp,h⟩)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
          (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge less))
    _ = _ := by simp

/-- If avoiding any small reciprocal list still supplies more distinct GPFs
than all low-multiplicity owners can hold, a failure forces heavy owner mass. -/
theorem pair_or_heavy_mass {A E Z H k : ℕ} (hA : 0<A) (X : Finset ℕ) (τ : ℚ)
    (rows : ∀ x∈X, ∃ a q, Row E Z a q x)
    (early : ∀ x∈X, ∀ p∈squareStrikes (E-x), p≤H)
    (supply : ∀ F⊆allowedSources E H, reciprocalMass F≤τ →
      (allowedSources E H).card*(k-1)<(avoiding E X F).card) :
    Nonempty (GoldbachPrimePair E) ∨
      τ < reciprocalMass (heavy A E X (allowedSources E H) k) := by
  by_cases hit : (frameWinners A E).Nonempty
  · exact Or.inl ((frameWinners_nonempty_iff_goldbach hA E).mp hit)
  · right
    by_contra! small
    have owner (x : ℕ) (hx : x∈X) :
        upperOwner A E x ∈ allowedSources E H ∧ upperOwner A E x∈squareStrikes (E-x) := by
      obtain ⟨a,q,h⟩ := rows x hx
      have ht := h.target
      have hxq : x≤q*x := by simpa using Nat.mul_le_mul_right x h.least.pos
      have ha := h.input.two_le
      rw [upperOwner_eq hA (Nat.add_comm x 2 ▸ (Nat.add_le_add ha hxq).trans ht.le)]
      obtain ⟨hs,hu,_⟩ := failed_transfer_owner hA h (Or.inr rfl) (fun hw => hit ⟨x,hw⟩)
      exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_sources.mpr
        ⟨early x hx _ hs,(mem_squareStrikes.mp hs).1⟩),hu⟩,hs⟩
    exact (supply _ (Finset.filter_subset _ _) small).not_ge (outside_heavy X _ owner)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorOwnerConcentration
