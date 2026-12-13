module

public import Goldbach.Research.JhObstruction.JhOwners
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

open Operations.OvercomingSelbergParity
open ExactSpecies.RSC_canonicalDefinitions

/-- Exact Flicker identifies the surviving rows by their indexed register. -/
theorem pure_one_iff_prime {x : ℕ} (hx : 2 ≤ x) : IsPurePk 1 x ↔ x.Prime := by
  rw [← (cc7_primeEX_to_indexedRSC_and_species_crosswalk hx).1]
  unfold ExactSpecies.PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9
  simp only [Nat.not_lt.mpr hx, ↓reduceIte]
  constructor
  · intro hc
    by_cases he : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega x = 1
    · exact LimitsAndBounds.GPFownershipRules.bigOmega_eq_one_imp_prime hx he
    · simp only [beq_iff_eq, he, ↓reduceIte] at hc
      split_ifs at hc
  · intro hp
    simp [LimitsAndBounds.GPFownershipRules.bigOmega_prime_eq_one hp]

def primeLanes (S : Finset ℕ) : Finset ℕ :=
  letI : DecidablePred (IsPurePk 1) := fun _ => by unfold IsPurePk; infer_instance
  S.filter (IsPurePk 1)

theorem prime_lane_mem {x : ℕ} {S : Finset ℕ} (hx : 2 ≤ x) :
    x ∈ primeLanes S ↔ x ∈ S ∧ x.Prime := by
  simp only [primeLanes, Finset.mem_filter, pure_one_iff_prime hx]

theorem lane_balance {W t h : ℕ} {S : Finset ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t)
    (hs : S ⊆ board W t h) : (primeLanes S).card + (shadow S).card = S.card := by
  have h1 : primeLanes S = S.filter Nat.Prime := by
    ext x
    by_cases hx : x ∈ S
    · rw [prime_lane_mem (board_lower hw ht (hs hx)).2, Finset.mem_filter]
    · simp [primeLanes,hx]
  have h2 : shadow S = S.filter (fun x => ¬ Nat.Prime x) := by
    ext x
    simp only [shadow, Finset.mem_filter]
    exact ⟨fun ha => ⟨ha.1,ha.2.2⟩, fun ha => ⟨ha.1,(board_lower hw ht (hs ha.1)).2,ha.2⟩⟩
  rw [h1,h2]
  exact Finset.card_filter_add_card_filter_not Nat.Prime

theorem block_balance {W q t h : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) :
    let S := board W t h
    let U := (t + h) * W - 1
    (primeLanes S).card + (∑ p ∈ sourceBank q U, (screened S p U).card) = h * W.totient := by
  have hw' : 0 < W := by linarith
  dsimp only
  rw [← owner_partition hw' hf (Finset.Subset.refl _)
    (fun _ hx => Nat.le_sub_one_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2),
    lane_balance hw ht (Finset.Subset.refl _), board_card hw']

/-- A single cap per prime, shared across every chosen row and column. The
candidate cover can be any over-set of that prime's screened placements. -/
theorem simultaneous_capacity {W q t h U : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U)
    (C : ℕ → ℕ) (hc : ∀ p ∈ sourceBank q U, (screened S p U).card ≤ C p) :
    S.card ≤ (primeLanes S).card +
      ∑ p ∈ sourceBank q U, min (C p) (S.image (fun x => x % W)).card := by
  have hw' : 0 < W := by linarith
  have he := lane_balance hw ht hs
  rw [owner_partition hw' hf hs hu] at he
  refine he.ge.trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
  intro p hp
  refine le_min (hc p hp) (le_trans (Finset.card_le_card ?_)
    (source_column_capacity hw' hf hh hs (Finset.mem_filter.mp hp).2))
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩

theorem deficit_survives {W q t h U : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U)
    (C : ℕ → ℕ) (hc : ∀ p ∈ sourceBank q U, (screened S p U).card ≤ C p)
    (hgap : (∑ p ∈ sourceBank q U, min (C p) (S.image (fun x => x % W)).card) < S.card) :
    ¬ Blocked W t h := by
  have hcard := simultaneous_capacity hw ht hf hh hs hu C hc
  have hpos : 0 < (primeLanes S).card := by linarith
  intro hb
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  have hm : x ∈ S := (Finset.mem_filter.mp hx).1
  exact hb x (Finset.mem_filter.mp (hs hm)).1
    ((prime_lane_mem (board_lower hw ht (hs hm)).2).mp hx).2

/-- #097, applied across wave boundaries without splitting the selected set. -/
theorem narrow_owner_capacity {S : Finset ℕ} {p U : ℕ}
    (hp : p % 2 = 1) (ho : ∀ x ∈ S, x % 2 = 1)
    (hd : ∀ x ∈ S, ∀ y ∈ S, y - x < 2 * p) :
    (screened S p U).card ≤ 1 := by
  have aux : ∀ x ∈ screened S p U, ∀ y ∈ screened S p U, x ≤ y → x = y := by
    intro x hx y hy hle
    obtain ⟨hxs,hxd,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys,hyd,_⟩ := Finset.mem_filter.mp hy
    exact osp02_preclipped_cell_transpose_cap hp (ho x hxs) (ho y hys)
      hxd hyd hle (hd x hxs y hys)
  exact Finset.card_le_one.mpr (fun x hx y hy =>
    (le_total x y).elim (aux x hx y hy) (fun h => (aux y hy x hx h).symm))

theorem first_lower_bound {W h L : ℕ} (hw : 2 ≤ W) (hh : 0 < h)
    (ha : ∀ t, 1 ≤ t → t < L → ¬ Blocked W t h) : L ≤ Jh W h := by
  obtain ⟨ht,hb,_⟩ := first_obstruction hw hh
  exact le_of_not_gt (fun he => ha _ ht he hb)


/-- Repeated exponents do not create extra first owners. Later distinct
proper sources on an already owned address form the collision credit. -/
def properHits (S : Finset ℕ) (p : ℕ) :=
  S.filter (fun x => p ∣ x ∧ p * p ≤ x)

def extraHits (S : Finset ℕ) (q U : ℕ) :=
  ∑ p ∈ sourceBank q U, (properHits S p \ screened S p U).card

theorem screened_subset_hits (S : Finset ℕ) (p U : ℕ) :
    screened S p U ⊆ properHits S p := by
  intro x hx
  obtain ⟨ha,hd,hu,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨ha,hd,(Nat.mul_le_mul_left p hu).trans
    (Nat.mul_div_cancel' hd).le⟩

theorem exact_collision_credit {W q t h U : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) :
    S.card + extraHits S q U =
      (primeLanes S).card + ∑ p ∈ sourceBank q U, (properHits S p).card := by
  have he := lane_balance hw ht hs
  rw [owner_partition (by linarith : 0 < W) hf hs hu] at he
  rw [← he, add_assoc, extraHits, ← Finset.sum_add_distrib]
  apply congrArg ((primeLanes S).card + ·)
  exact Finset.sum_congr rfl fun p _ => by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (screened_subset_hits S p U)]

/-- A dead block must pay the full slot count plus the proved collision
credit on every selection, with just one source budget over the h waves. -/
theorem simultaneous_dead_demand {W q t h U : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) (hb : Blocked W t h)
    (C : ℕ → ℕ) (hc : ∀ p ∈ sourceBank q U, (properHits S p).card ≤ C p) :
    S.card + extraHits S q U ≤
      ∑ p ∈ sourceBank q U, min (C p) (S.image (fun x => x % W)).card := by
  have he : primeLanes S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hx' := hs (show x ∈ S from (Finset.mem_filter.mp hx).1)
    exact hb x (Finset.mem_filter.mp hx').1
      ((prime_lane_mem (board_lower hw ht hx').2).mp hx).2
  rw [exact_collision_credit hw ht hf hs hu,he,Finset.card_empty,zero_add]
  apply Finset.sum_le_sum
  intro p hp
  refine le_min (hc p hp) (le_trans (Finset.card_le_card ?_)
    (source_column_capacity (by linarith : 0 < W) hf hh hs (Finset.mem_filter.mp hp).2))
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩

end

end ExactFlickerTheorem.Research.FirstWave
