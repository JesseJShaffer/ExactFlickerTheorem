module

public import Goldbach.Research.MURPlacements
public import Goldbach.OtherLocalLawsAndLimits

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MURTargetSums

@[expose] public section

/-- Ordered endpoint placements with this exact sum. The two endpoint
    windows may differ, as on the lower and upper tracks of a wheel. -/
def sumRows (A B : Finset ℕ) (E : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun t => t.1 + t.2 = E

/-- Subtract each physical composite incidence. All four inputs are
    separate one-sided tables. A bilateral hit is charged twice. -/
def margin (A B U V : Finset ℕ) (E : ℕ) : ℤ :=
  ((sumRows A B E).card : ℤ) - (sumRows U B E).card - (sumRows A V E).card

private theorem sum_rows_card {A B D : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ D) :
    (∑ E ∈ D, ((sumRows A B E).card : ℤ)) = (A.card : ℤ)*B.card := by
  have hf := Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ => t.1+t.2)
    (s := A ×ˢ B) (t := D) (fun t ht =>
      h _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2)
  have hn : (∑ E ∈ D, (sumRows A B E).card) = A.card*B.card := by
    simpa only [sumRows, Finset.card_product] using hf.symm
  exact_mod_cast hn

/-- An exact block sum from four cardinalities, including all target sums
    once. No matched prime-pair count occurs on the right-hand side. -/
theorem sum_margin_eq_endpoint_counts {A B U V D : Finset ℕ}
    (hU : U ⊆ A) (hV : V ⊆ B) (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ D) :
    (∑ E ∈ D, margin A B U V E) =
      (A.card : ℤ)*B.card - (U.card : ℤ)*B.card - (A.card : ℤ)*V.card := by
  simp only [margin, Finset.sum_sub_distrib]
  rw [sum_rows_card h, sum_rows_card (fun a ha => h a (hU ha)),
    sum_rows_card (fun a ha b hb => h a ha b (hV hb))]

/-- Keep the budget for every other target explicit when spending a block
    total at one prescribed target. Upper bounds may be signed. -/
theorem prescribed_target_floor {A B U V D : Finset ℕ} {E : ℕ}
    (hU : U ⊆ A) (hV : V ⊆ B) (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ D)
    (hE : E ∈ D) (cap : ℕ → ℤ)
    (hc : ∀ e ∈ D.erase E, margin A B U V e ≤ cap e) :
    (A.card : ℤ)*B.card - (U.card : ℤ)*B.card - (A.card : ℤ)*V.card -
      (∑ e ∈ D.erase E, cap e) ≤ margin A B U V E := by
  rw [← sum_margin_eq_endpoint_counts hU hV h, ← Finset.sum_erase_add _ _ hE]
  linarith [Finset.sum_le_sum hc]

/-- Supply after charging both composite tables is a lower bound for the
    number of ordered surviving rows at this particular target. -/
theorem margin_le_surviving_rows (A B U V : Finset ℕ) (E : ℕ) :
    margin A B U V E ≤ (sumRows (A \ U) (B \ V) E).card := by
  let P := sumRows (A \ U) (B \ V) E
  let L := sumRows U B E
  let H := sumRows A V E
  have hcover : sumRows A B E ⊆ P ∪ L ∪ H := by
    intro t ht
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    by_cases hu : t.1 ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu,hb⟩,he⟩))
    by_cases hv : t.2 ∈ V
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hv⟩,he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hu⟩,Finset.mem_sdiff.mpr ⟨hb,hv⟩⟩,he⟩))
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_union_le (P ∪ L) H
  have h₃ := Finset.card_union_le P L
  change ((sumRows A B E).card : ℤ) - L.card - H.card ≤ P.card
  omega

/-- An independent block surplus guarantees a positive placement margin at
    some target in the block, and gives actual prime sides at that target. -/
theorem prime_pair_of_block_surplus {A B U V D : Finset ℕ}
    (hU : U ⊆ A) (hV : V ⊆ B) (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ D)
    (hA : ∀ a ∈ A \ U, Nat.Prime a) (hB : ∀ b ∈ B \ V, Nat.Prime b)
    (hpos : (U.card : ℤ)*B.card + (A.card : ℤ)*V.card < (A.card : ℤ)*B.card) :
    ∃ E ∈ D, 0 < margin A B U V E ∧ ∃ p ∈ A, ∃ q ∈ B, Nat.Prime p ∧ Nat.Prime q ∧ p+q=E := by
  have hex : ∃ E ∈ D, 0 < margin A B U V E := by
    by_contra! hfail
    have hsum := Finset.sum_nonpos hfail
    rw [sum_margin_eq_endpoint_counts hU hV h] at hsum
    omega
  obtain ⟨E,hE,hposE⟩ := hex
  have hwin := margin_le_surviving_rows A B U V E
  obtain ⟨⟨p,q⟩,ht⟩ := Finset.card_pos.mp (show 0 < (sumRows (A \ U) (B \ V) E).card by omega)
  obtain ⟨hab,he⟩ := Finset.mem_filter.mp ht
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hab
  exact ⟨E,hE,hposE,p,(Finset.mem_sdiff.mp hp).1,q,(Finset.mem_sdiff.mp hq).1,hA p hp,hB q hq,he⟩

/-- Exact change of the margin of two frames. This permits a loss up to
    the old certified surplus minus one, including when the carrier changes. -/
theorem frame_turnover_balance (L L' Z Z' : Finset ℕ) :
    ((L'.card : ℤ)-Z'.card) + ((Z' \ Z).card + ((L \ L').card : ℤ)) =
      ((L.card : ℤ)-Z.card) + ((L' \ L).card + ((Z \ Z').card : ℤ)) := by
  have net (S T : Finset ℕ) : (S \ T).card + T.card = (T \ S).card + S.card := by
    rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
  have hL := net L L'
  have hZ := net Z Z'
  omega

/-- Integer lower bound from the counts and first two moments of the two
    endpoint masks on a single track, using reflected upper slot indices. -/
def trackMomentFloor (A B : Finset ℕ) : ℤ :=
  (A.card : ℤ)*B.card - (∑ i ∈ A, (i : ℤ)^2)*B.card -
    (A.card : ℤ)*(∑ j ∈ B, (j : ℤ)^2) +
    2*(∑ i ∈ A, (i : ℤ))*(∑ j ∈ B, (j : ℤ))

private theorem separate_moments (A B : Finset ℕ) (f g : ℕ → ℤ) :
    ∑ t ∈ A ×ˢ B, f t.1*g t.2 = (∑ i ∈ A, f i)*(∑ j ∈ B, g j) := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

/-- Different slots at distance one contribute zero. More distant slots
    have negative weight, so the six one-sided moments certify a lower bound
    without testing either mask at a jointly selected index. -/
theorem trackMomentFloor_le_matches (A B : Finset ℕ) :
    trackMomentFloor A B ≤ ((A ∩ B).card : ℤ) := by
  let w (t : ℕ × ℕ) : ℤ := 1 - ((t.1 : ℤ) - t.2)^2
  have expand (t : ℕ × ℕ) : w t =
      (1:ℤ)*1 - (t.1 : ℤ)^2*1 - 1*(t.2 : ℤ)^2 + (2*(t.1 : ℤ))*(t.2 : ℤ) := by
    dsimp [w]; ring
  have hw : (∑ t ∈ A ×ˢ B, w t) = trackMomentFloor A B := by
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      separate_moments A B (fun _ => 1) (fun _ => 1),
      separate_moments A B (fun i => (i : ℤ)^2) (fun _ => 1),
      separate_moments A B (fun _ => 1) (fun j => (j : ℤ)^2),
      separate_moments A B (fun i => 2*(i : ℤ)) (fun j => (j : ℤ))]
    simp [trackMomentFloor, Finset.mul_sum]
  rw [← hw]
  calc
    _ ≤ ∑ t ∈ A ×ˢ B, (if t.1 = t.2 then (1:ℤ) else 0) := by
      apply Finset.sum_le_sum
      rintro ⟨i,j⟩ _
      by_cases h : i = j
      · simp [w,h]
      · simp [w,h]
        have hn : (i : ℤ)-j ≤ -1 ∨ 1 ≤ (i : ℤ)-j := by omega
        rcases hn with hneg | hpos
        · rw [abs_of_nonpos (by omega : (i : ℤ)-j ≤ 0)]
          omega
        · rwa [abs_of_nonneg (by omega : 0 ≤ (i : ℤ)-j)]
    _ = _ := by
      rw [Finset.sum_product]
      simp

/-- A strictly positive track floor locates a prime pair at the supplied E.
    The lower and reflected upper tables are built independently. -/
theorem prime_pair_of_track_moments {A B : Finset ℕ} {L W E : ℕ}
    (hA : ∀ i ∈ A, Nat.Prime (L+W*i) ∧ L+W*i ≤ E-(L+W*i))
    (hB : ∀ j ∈ B, Nat.Prime (E-(L+W*j))) (hf : 0 < trackMomentFloor A B) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  have h := trackMomentFloor_le_matches A B
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ha,hle⟩ := hA i (Finset.mem_inter.mp hi).1
  have hb := hB i (Finset.mem_inter.mp hi).2
  exact ⟨⟨L+W*i,E-(L+W*i),ha,hb,hle,by omega⟩⟩

/-- The first three integer moments of a slot mask. -/
def slotTotals (S : Finset ℕ) : ℕ × ℕ × ℕ :=
  (S.card, ∑ i ∈ S, i, ∑ i ∈ S, i^2)

/-- Every possible placement of given one-sided totals in K translated slots. -/
def placements (K : ℕ) (totals : ℕ × ℕ × ℕ) : Finset (Finset ℕ) :=
  (Finset.range K).powerset.filter fun S => slotTotals S = totals

def possibleCounts (K : ℕ) (a b : ℕ × ℕ × ℕ) : Finset ℕ :=
  ((placements K a) ×ˢ (placements K b)).image fun t => (t.1 ∩ t.2).card

/-- Strongest lower bound implied by the two moment triples on K slots.
    Infeasible input gets value zero. -/
def profileFloor (K : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ :=
  let C := possibleCounts K a b
  if h : C.Nonempty then C.min' h else 0

theorem profileFloor_le_matches {A B : Finset ℕ} {K : ℕ}
    (ha : A ⊆ Finset.range K) (hb : B ⊆ Finset.range K) :
    profileFloor K (slotTotals A) (slotTotals B) ≤ (A ∩ B).card := by
  have row (S : Finset ℕ) (hS : S ⊆ Finset.range K) : S ∈ placements K (slotTotals S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,rfl⟩
  have hmem : (A ∩ B).card ∈ possibleCounts K (slotTotals A) (slotTotals B) :=
    Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨row A ha,row B hb⟩,rfl⟩
  have hn : (possibleCounts K (slotTotals A) (slotTotals B)).Nonempty := ⟨_,hmem⟩
  simpa [profileFloor,hn] using Finset.min'_le _ _ hmem

/-- Some placements with precisely the input totals attain the bound, so
    an improvement needs further information about the actual strike masks. -/
theorem profileFloor_attained {K : ℕ} {a b : ℕ × ℕ × ℕ}
    (ha : (placements K a).Nonempty) (hb : (placements K b).Nonempty) :
    ∃ A ∈ placements K a, ∃ B ∈ placements K b, (A ∩ B).card = profileFloor K a b := by
  have h := (ha.product hb).image (fun t : Finset ℕ × Finset ℕ => (t.1 ∩ t.2).card)
  change (possibleCounts K a b).Nonempty at h
  have hm := Finset.min'_mem (possibleCounts K a b) h
  obtain ⟨⟨A,B⟩,ht,he⟩ := Finset.mem_image.mp hm
  exact ⟨A,(Finset.mem_product.mp ht).1,B,(Finset.mem_product.mp ht).2,by
    simpa [profileFloor,h] using he⟩

/-- Two occupied slots are the roots of a quadratic determined by the
    sum and squared sum. Consequently a loss in the optimal certificate
    requires at least three occupied slots in one of the endpoint tables. -/
theorem slotTotals_rigid_of_card_le_two {A B : Finset ℕ}
    (hsize : A.card ≤ 2) (heq : slotTotals A = slotTotals B) : A = B := by
  have hc : A.card = B.card := congrArg Prod.fst heq
  have hs : (∑ x ∈ A, x) = ∑ x ∈ B, x := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) heq
  have hq : (∑ x ∈ A, x^2) = ∑ x ∈ B, x^2 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) heq
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h | h | h
  · exact (Finset.card_eq_zero.mp h).trans (Finset.card_eq_zero.mp (hc.symm.trans h)).symm
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (hc.symm.trans h)
    simpa [hi,hj] using hs
  · obtain ⟨i,j,hij,ha⟩ := Finset.card_eq_two.mp h
    obtain ⟨k,l,hkl,hb⟩ := Finset.card_eq_two.mp (hc.symm.trans h)
    simp [ha,hb,hij,hkl] at hs hq
    have hs' : (i : ℤ)+j = k+l := by exact_mod_cast hs
    have hq' : (i : ℤ)^2+(j : ℤ)^2 = (k : ℤ)^2+(l : ℤ)^2 := by exact_mod_cast hq
    have hp : ((i : ℤ)-k)*((i : ℤ)-l) = 0 := by
      nlinarith [congrArg (fun x : ℤ => x^2) hs', congrArg (fun x : ℤ => x*i) hs']
    rcases mul_eq_zero.mp hp with he | he
    · have h1 : i = k := by omega
      have h2 : j = l := by omega
      rw [ha,hb,h1,h2]
    · have h1 : i = l := by omega
      have h2 : j = k := by omega
      rw [ha,hb,h1,h2,Finset.pair_comm]

theorem profileFloor_exact_of_small {A B : Finset ℕ} {K : ℕ}
    (ha : A ⊆ Finset.range K) (hb : B ⊆ Finset.range K)
    (hA : A.card ≤ 2) (hB : B.card ≤ 2) :
    profileFloor K (slotTotals A) (slotTotals B) = (A ∩ B).card := by
  have row (S : Finset ℕ) (hS : S ⊆ Finset.range K) : S ∈ placements K (slotTotals S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,rfl⟩
  obtain ⟨P,hP,Q,hQ,he⟩ := profileFloor_attained ⟨A,row A ha⟩ ⟨B,row B hb⟩
  have hp := slotTotals_rigid_of_card_le_two hA (Finset.mem_filter.mp hP).2.symm
  have hq := slotTotals_rigid_of_card_le_two hB (Finset.mem_filter.mp hQ).2.symm
  simpa only [← hp, ← hq] using he.symm

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- A one-sided table made entirely from the primorial prefix and the
    bounded product table, indexed by the translated slot number. -/
def cubeSlots (f : ℕ → ℕ) (K N b H : ℕ) : Finset ℕ :=
  (Finset.range K).filter fun i =>
    (f i).Coprime (primorialUpTo N) ∧ f i ∉ PrimorialContinuation.cubeProducts b H

/-- Inputs for one prescribed target. All arithmetic in the strict floor
    uses the two independent endpoint tables. The step and window can vary. -/
def PositiveTrackFloor (E L W K N b H : ℕ) : Prop :=
  let low := fun i : ℕ => L+W*i
  let high := fun i : ℕ => E-low i
  0 < W ∧ IsNextPrimeAboveCutoff N b ∧ H < b^3 ∧
    (∀ i < K, 2 ≤ low i ∧ low i ≤ high i ∧ high i ≤ H) ∧
    0 < profileFloor K (slotTotals (cubeSlots low K N b H)) (slotTotals (cubeSlots high K N b H))

theorem prime_pair_of_positive_track {E L W K N b H : ℕ} (h : PositiveTrackFloor E L W K N b H) :
    Nonempty (GoldbachPrimePair E) := by
  obtain ⟨_,hb,hcube,hbounds,hpos⟩ := h
  let low := fun i : ℕ => L+W*i
  let high := fun i : ℕ => E-low i
  let A := cubeSlots low K N b H
  let B := cubeSlots high K N b H
  have hfloor := profileFloor_le_matches
    (show A ⊆ Finset.range K from Finset.filter_subset _ _)
    (show B ⊆ Finset.range K from Finset.filter_subset _ _)
  change 0 < profileFloor K (slotTotals A) (slotTotals B) at hpos
  obtain ⟨i,ht⟩ := Finset.card_pos.mp (hpos.trans_le hfloor)
  obtain ⟨ha,hu⟩ := Finset.mem_inter.mp ht
  obtain ⟨hi,hcopA,hclearA⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hcopB,hclearB⟩ := Finset.mem_filter.mp hu
  obtain ⟨h2,hord,hH⟩ := hbounds i (Finset.mem_range.mp hi)
  have hlo := (PrimorialContinuation.prime_iff_notMem_cubeProducts hb h2 (hord.trans hH) hcube hcopA).mpr hclearA
  have hhi := (PrimorialContinuation.prime_iff_notMem_cubeProducts hb (h2.trans hord) hH hcube hcopB).mpr hclearB
  exact ⟨⟨low i,high i,hlo,hhi,hord,Nat.add_sub_of_le (hord.trans (Nat.sub_le _ _))⟩⟩

theorem binary_goldbach_of_residual_track_floors
    (h : ∀ M : ℕ, 30030 < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∃ L W K N b H : ℕ, PositiveTrackFloor (2*M) L W K N b H) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) :=
  ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation
    (fun M hM hres => by
      obtain ⟨L,W,K,N,b,H,ht⟩ := h M hM hres
      exact (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair
        (by linarith [hres.1])).mpr (prime_pair_of_positive_track ht))

/-- With seven available slots two disjoint three-strike placements already
    have identical counts, sums and squared sums. -/
theorem disjoint_same_totals :
    slotTotals {0,4,5} = (3,9,41) ∧ slotTotals {1,2,6} = (3,9,41) ∧
      Disjoint ({0,4,5} : Finset ℕ) {1,2,6} := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Eight translated coordinates where each endpoint admits two distinct
    placements with its three totals. All four combinations force two
    pairs, even though the counts alone allow complete blocking. -/
theorem two_forced_at_740648 :
    let low := fun i : ℕ => 224299 + 2310*i
    let A := (Finset.range 8).filter fun i => Nat.Prime (low i)
    let B := (Finset.range 8).filter fun i => Nat.Prime (740648-low i)
    slotTotals A = (4,12,62) ∧ slotTotals B = (4,16,90) ∧
      (placements 8 (4,12,62)).card = 2 ∧ (placements 8 (4,16,90)).card = 2 ∧
      2 ≤ (A ∩ B).card := by
  let low := fun i : ℕ => 224299 + 2310*i
  let scan (f : ℕ → ℕ) := (Finset.range 8).filter fun i =>
    OtherLocalLawsAndLimits.isPrimeSqrtExec (f i) = true
  have equal (f : ℕ → ℕ) : ((Finset.range 8).filter fun i => Nat.Prime (f i)) = scan f := by
    apply Finset.filter_congr
    intro i _
    exact (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).symm
  dsimp only
  change slotTotals ((Finset.range 8).filter fun i => Nat.Prime (low i)) = _ ∧ _
  rw [equal low, equal (fun i => 740648-low i)]
  have hA : slotTotals (scan low) = (4,12,62) := by dsimp only [scan,low]; decide
  have hB : slotTotals (scan (fun i => 740648-low i)) = (4,16,90) := by dsimp only [scan,low]; decide
  refine ⟨hA,hB,by decide,by decide,?_⟩
  have h := profileFloor_le_matches
    (show scan low ⊆ Finset.range 8 from Finset.filter_subset _ _)
    (show scan (fun i => 740648-low i) ⊆ Finset.range 8 from Finset.filter_subset _ _)
  rw [hA,hB] at h
  exact (show 2 ≤ profileFloor 8 (4,12,62) (4,16,90) by decide).trans h

end
end ExactFlickerTheorem.Goldbach.Research.MURTargetSums
