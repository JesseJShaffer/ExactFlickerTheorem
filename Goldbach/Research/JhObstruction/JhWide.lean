module

public import Goldbach.Research.JhObstruction.JhReciprocal
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

def gridHits (S : Finset ℕ) (W p : ℕ) :=
  S.filter fun x => p ∣ x % W + W * ((x / W) % p) ∧ p*p ≤ x

theorem grid_hits_exact (S : Finset ℕ) {W p : ℕ} (hw : 0 < W) (hp : p.Prime) :
    gridHits S W p = properHits S p := by
  ext x
  have he := (lifted_quotient_remainder_identity x W p hw hp.pos).1
  have hd := Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right p W) ((x / W) / p))
    (c := x % W + W * ((x / W) % p))
  rw [he] at hd
  simp only [gridHits,properHits,Finset.mem_filter,hd]

/-- Keep raw early grid strikes. Charge only the transposed upper cap
for the late first-owner fibers. -/
def wideBill (S : Finset ℕ) (W q U z : ℕ) (B : ℕ → ℕ) :=
  ∑ p ∈ sourceBank q U, if p ≤ z then (gridHits S W p).card else B p

def earlyExtra (S : Finset ℕ) (q U z : ℕ) :=
  ∑ p ∈ sourceBank q U, if p ≤ z then (properHits S p \ screened S p U).card else 0

def liftedCost (S : Finset ℕ) (W U z : ℕ) (B : ℕ → ℕ) (p : ℕ) :=
  if p ≤ z then (gridHits S W p).card else B p + (properHits S p \ screened S p U).card

/-- The exact credit used up in transposition is restored on both sides,
preventing a second subtraction of late collisions. -/
theorem lift_collision_sum (S : Finset ℕ) (W q U z : ℕ) (B : ℕ → ℕ) :
    (∑ p ∈ sourceBank q U, liftedCost S W U z B p) + earlyExtra S q U z =
      wideBill S W q U z B + extraHits S q U := by
  unfold earlyExtra wideBill extraHits
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold liftedCost
  split <;> simp

theorem wide_dead_demand {W t h q U z : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) (hb : Blocked W t h)
    (B : ℕ → ℕ) (hc : ∀ p ∈ sourceBank q U, z < p → (screened S p U).card ≤ B p) :
    S.card + earlyExtra S q U z ≤ wideBill S W q U z B := by
  have hd := simultaneous_dead_demand hw ht hf hh hs hu hb (liftedCost S W U z B) (by
    intro p hp
    unfold liftedCost
    split
    · rw [grid_hits_exact _ (by linarith) (Finset.mem_filter.mp hp).2]
    · have he := Finset.card_sdiff_add_card_eq_card (screened_subset_hits S p U)
      have hl := hc p hp (lt_of_not_ge (by assumption))
      linarith)
  have he := hd.trans (Finset.sum_le_sum (fun _ _ => min_le_left _ _))
  have hid := lift_collision_sum S W q U z B
  linarith

/-- Any selection of columns at any marked start. The late cap uses
only the frozen head on the transposed cofactor bands. -/
theorem wheel_deficit_live {W t h q U z : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (he : 2 ∣ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) (hc : U < (z+1)*(z+1)*(z+1))
    (hg : wideBill (nonsquares S) W q U z (fun p => (wheelBank W t h p).card) <
      (nonsquares S).card + earlyExtra (nonsquares S) q U z) :
    ¬ Blocked W t h := by
  intro hb
  apply hg.not_ge
  apply wide_dead_demand hw ht hf hh (fun _ hx => hs (Finset.mem_filter.mp hx).1)
    (fun _ hx => hu _ (Finset.mem_filter.mp hx).1) hb
  intro p hp hz
  have hpr := (Finset.mem_filter.mp hp).2
  exact (Finset.card_le_card (late_subset_caps (by linarith) he ht hs hu hc hpr hz).2).trans
    Finset.card_image_le

/-- Exact P-1 count using only the early grid, its collision credit and
the reciprocal prime list. No height restriction is needed for equality. -/
theorem wide_prime_balance {W t h U z n : ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hu : ∀ x ∈ board W t h, x ≤ U) (hc : U < (z+1)*(z+1)*(z+1)) :
    let q := genPrimeAt (n+1)
    let S := nonsquares (board W t h)
    S.card + earlyExtra S q U z =
      (primeLanes (board W t h)).card + wideBill S W q U z (fun p => (pairBank W t h p).card) := by
  let q := genPrimeAt (n+1)
  let S := nonsquares (board W t h)
  let B := fun p => (pairBank W t h p).card
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  have hf : PrefixFloor W q := hw.symm ▸ (stage_floor n).2.2
  have he := exact_collision_credit (S := S) hw' ht hf (h := h)
    (Finset.filter_subset _ _) (fun x hx => hu x (Finset.mem_filter.mp hx).1)
  have hcost : ∑ p ∈ sourceBank q U, liftedCost S W U z B p =
      ∑ p ∈ sourceBank q U, (properHits S p).card := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hb,hpr⟩ := Finset.mem_filter.mp hp
    unfold liftedCost
    split
    · rw [grid_hits_exact _ (by linarith) hpr]
    · have heq : (screened S p U).card = B p :=
        terminal_bank_exact hw ht hu hc hpr (lt_of_not_ge (by assumption)) (Finset.mem_Icc.mp hb).1
      rw [← heq,add_comm,Finset.card_sdiff_add_card_eq_card (screened_subset_hits S p U)]
  have hsum := lift_collision_sum S W q U z B
  rw [hcost] at hsum
  have hpro : primeLanes S = primeLanes (board W t h) :=
    prime_projection_nonsquares (fun _ hx => (board_lower hw' ht hx).2)
  rw [hpro] at he
  change S.card + earlyExtra S q U z = _ + wideBill S W q U z B
  linarith

end

end ExactFlickerTheorem.Research.FirstWave
