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
  zify at h₁ h₂ h₃
  linarith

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
    linarith
  obtain ⟨E,hE,hposE⟩ := hex
  have hwin := margin_le_surviving_rows A B U V E
  have hpos_card : 0 < (sumRows (A \ U) (B \ V) E).card := by
    have hz : (0 : ℤ) < ((sumRows (A \ U) (B \ V) E).card : ℤ) := lt_of_lt_of_le hposE hwin
    exact_mod_cast hz
  obtain ⟨⟨p,q⟩,ht⟩ := Finset.card_pos.mp hpos_card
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
  zify at hL hZ
  linarith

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
      · simp only [w, h, ↓reduceIte]
        have hne : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (fun he => h (Int.ofNat.inj he))
        have hsq : (1 : ℤ) ≤ ((i : ℤ) - j) ^ 2 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((i : ℤ) - j) ≤ -1 := Int.le_sub_one_of_lt hlt
            nlinarith
          · have : 1 ≤ ((i : ℤ) - j) := hgt
            nlinarith
        linarith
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
  have hpos_card : 0 < (A ∩ B).card := by
    have hz : (0 : ℤ) < ((A ∩ B).card : ℤ) := lt_of_lt_of_le hf h
    exact_mod_cast hz
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos_card
  obtain ⟨ha,hle⟩ := hA i (Finset.mem_inter.mp hi).1
  have hb := hB i (Finset.mem_inter.mp hi).2
  have hsub : L + W * i ≤ E := le_trans hle (Nat.sub_le E (L + W * i))
  exact ⟨⟨L+W*i,E-(L+W*i),ha,hb,hle,Nat.add_sub_cancel' hsub⟩⟩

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
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by
    rcases eq_or_lt_of_le hsize with h2 | hlt2
    · exact Or.inr (Or.inr h2)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt2) with h1 | hlt1
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hlt1))
  rcases hcases with h | h | h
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
    · have h1 : i = k := Int.ofNat.inj (sub_eq_zero.mp he)
      have h2 : j = l := by linarith [show (i : ℤ) = k from Int.ofNat_inj.mpr h1]
      rw [ha,hb,h1,h2]
    · have h1 : i = l := Int.ofNat.inj (sub_eq_zero.mp he)
      have h2 : j = k := by linarith [show (i : ℤ) = l from Int.ofNat_inj.mpr h1]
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
      Disjoint ({0,4,5} : Finset ℕ) {1,2,6} := by
  refine ⟨?_, ?_, ?_⟩
  · simp [slotTotals]
  · simp [slotTotals]
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;> norm_num at hy

private def maskBits (m : ℕ) : Finset ℕ :=
  (Finset.range 8).filter fun i => m.testBit i = true

private def maskOf (S : Finset ℕ) : ℕ :=
  (List.range 8).foldr (fun i acc => if i ∈ S then (1 <<< i) ||| acc else acc) 0

private theorem foldr_maskOf_bit (S : Finset ℕ) :
    ∀ L : List ℕ, ∀ k : ℕ,
      (L.foldr (fun i acc => if i ∈ S then (1 <<< i) ||| acc else acc) 0).testBit k = true ↔
        k ∈ L ∧ k ∈ S := by
  intro L k
  induction L with
  | nil => simp
  | cons i L ih =>
    dsimp only [List.foldr]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (hik | ⟨hk, hks⟩)
        · exact ⟨Or.inl hik.symm, hik ▸ hi⟩
        · exact ⟨Or.inr hk, hks⟩
      · rintro ⟨rfl | hk, hks⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hk, hks⟩
    · simp only [hi, ↓reduceIte]
      rw [ih, List.mem_cons]
      constructor
      · rintro ⟨hk, hks⟩
        exact ⟨Or.inr hk, hks⟩
      · rintro ⟨rfl | hk, hks⟩
        · exact absurd hks hi
        · exact ⟨hk, hks⟩

private theorem foldr_maskOf_lt (S : Finset ℕ) :
    ∀ L : List ℕ, (∀ i ∈ L, i < 8) →
      L.foldr (fun i acc => if i ∈ S then (1 <<< i) ||| acc else acc) 0 < 256 := by
  intro L hL
  induction L with
  | nil => norm_num
  | cons i L ih =>
    dsimp only [List.foldr]
    have hi8 : i < 8 := hL i (List.mem_cons_self ..)
    have hL' : L.foldr (fun i acc => if i ∈ S then (1 <<< i) ||| acc else acc) 0 < 256 :=
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have h2i : 1 <<< i < 2 ^ 8 := by
        rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by norm_num) hi8
      have hpow : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [hpow] at hL' ⊢
      exact Nat.or_lt_two_pow h2i hL'
    · simp only [hi, ↓reduceIte]; exact hL'

private theorem maskOf_lt {S : Finset ℕ} : maskOf S < 256 :=
  foldr_maskOf_lt S (List.range 8) (fun _ hx => List.mem_range.mp hx)

private theorem maskBits_maskOf {S : Finset ℕ} (hS : S ⊆ Finset.range 8) :
    maskBits (maskOf S) = S := by
  ext k
  rw [maskBits, Finset.mem_filter, Finset.mem_range, maskOf,
    foldr_maskOf_bit S (List.range 8) k, List.mem_range]
  exact ⟨fun ⟨_, _, hkS⟩ => hkS, fun hkS =>
    have hk8 := Finset.mem_range.mp (hS hkS)
    ⟨hk8, hk8, hkS⟩⟩

private def foldSum (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range 8).foldr (fun i s => if m.testBit i then f i + s else s) 0

private theorem foldSum_aux (f : ℕ → ℕ) (m : ℕ) :
    ∀ L : List ℕ, L.Nodup →
      L.foldr (fun i s => if m.testBit i then f i + s else s) 0 =
        ∑ i ∈ L.toFinset.filter (fun i => m.testBit i = true), f i := by
  intro L hnodup
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hiL, hnodup'⟩ := List.nodup_cons.mp hnodup
    have ih' := ih hnodup'
    dsimp only [List.foldr]
    rw [ih']
    by_cases hm : m.testBit i = true
    · simp only [hm, ↓reduceIte]
      have hnot : i ∉ L.toFinset.filter (fun x => m.testBit x = true) := by
        simp [hiL]
      have hset : (i :: L).toFinset.filter (fun x => m.testBit x = true) =
          insert i (L.toFinset.filter (fun x => m.testBit x = true)) := by
        ext x
        simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxm⟩
        · rintro (rfl | ⟨hx, hxm⟩)
          · exact ⟨Or.inl rfl, hm⟩
          · exact ⟨Or.inr hx, hxm⟩
      rw [hset, Finset.sum_insert hnot]
    · have hmf : m.testBit i = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      have hset : (i :: L).toFinset.filter (fun x => m.testBit x = true) =
          L.toFinset.filter (fun x => m.testBit x = true) := by
        ext x
        simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxm⟩
          · exact absurd hxm hm
          · exact ⟨hx, hxm⟩
        · rintro ⟨hx, hxm⟩
          exact ⟨Or.inr hx, hxm⟩
      rw [hset]

private theorem slotTotals_maskBits (m : ℕ) :
    slotTotals (maskBits m) = (foldSum (fun _ => 1) m, foldSum id m, foldSum (fun i => i ^ 2) m) := by
  have hEq : (List.range 8).toFinset.filter (fun i => m.testBit i = true) = maskBits m := by
    ext i
    simp [maskBits, List.mem_range]
  have hc : (maskBits m).card = foldSum (fun _ => 1) m := by
    rw [Finset.card_eq_sum_ones, ← hEq, ← foldSum_aux (fun _ => 1) m (List.range 8) List.nodup_range,
      foldSum]
  have hs : ∑ i ∈ maskBits m, i = foldSum id m := by
    rw [← hEq, ← foldSum_aux (fun x => x) m (List.range 8) List.nodup_range]
    rfl
  have hq : ∑ i ∈ maskBits m, i ^ 2 = foldSum (fun i => i ^ 2) m := by
    rw [← hEq, ← foldSum_aux (fun i => i ^ 2) m (List.range 8) List.nodup_range, foldSum]
  rw [slotTotals, hc, hs, hq]

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private def chkMask (c s q m1 m2 m : ℕ) : Bool :=
  (foldSum (fun _ => 1) m == c && foldSum id m == s && foldSum (fun i => i ^ 2) m == q) ==
    (m == m1 || m == m2)

private theorem cA0 : allTree (chkMask 4 12 62 99 141) 6 0 = true := rfl
private theorem cA1 : allTree (chkMask 4 12 62 99 141) 6 64 = true := rfl
private theorem cA2 : allTree (chkMask 4 12 62 99 141) 6 128 = true := rfl
private theorem cA3 : allTree (chkMask 4 12 62 99 141) 6 192 = true := rfl

private theorem cB0 : allTree (chkMask 4 16 90 177 198) 6 0 = true := rfl
private theorem cB1 : allTree (chkMask 4 16 90 177 198) 6 64 = true := rfl
private theorem cB2 : allTree (chkMask 4 16 90 177 198) 6 128 = true := rfl
private theorem cB3 : allTree (chkMask 4 16 90 177 198) 6 192 = true := rfl

private theorem all256_of_4 {f : ℕ → Bool}
    (h0 : allTree f 6 0 = true) (h1 : allTree f 6 64 = true)
    (h2 : allTree f 6 128 = true) (h3 : allTree f 6 192 = true)
    {m : ℕ} (hm : m < 256) : f m = true := by
  rcases lt_or_ge m 128 with hlt2 | hge2
  · rcases lt_or_ge m 64 with hlt1 | hge1
    · exact allTree_sound f 6 0 m h0 (Nat.zero_le m) hlt1
    · exact allTree_sound f 6 64 m h1 hge1 hlt2
  · rcases lt_or_ge m 192 with hlt3 | hge3
    · exact allTree_sound f 6 128 m h2 hge2 hlt3
    · exact allTree_sound f 6 192 m h3 hge3 (lt_of_lt_of_le hm (by norm_num))

private theorem placements_eq_pair {c s q m1 m2 : ℕ} (hm1 : m1 < 256) (hm2 : m2 < 256)
    (h0 : allTree (chkMask c s q m1 m2) 6 0 = true)
    (h1 : allTree (chkMask c s q m1 m2) 6 64 = true)
    (h2 : allTree (chkMask c s q m1 m2) 6 128 = true)
    (h3 : allTree (chkMask c s q m1 m2) 6 192 = true) :
    placements 8 (c, s, q) = {maskBits m1, maskBits m2} := by
  ext S
  simp only [placements, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hS, htot⟩
    have hm_lt : maskOf S < 256 := maskOf_lt
    have hchk := all256_of_4 h0 h1 h2 h3 hm_lt
    simp only [chkMask, beq_iff_eq] at hchk
    rw [← maskBits_maskOf hS, slotTotals_maskBits] at htot
    injection htot with hc' hrest
    injection hrest with hs' hq'
    have hlhs : (foldSum (fun _ => 1) (maskOf S) == c &&
        foldSum id (maskOf S) == s && foldSum (fun i => i ^ 2) (maskOf S) == q) = true := by
      simp [hc', hs', hq']
    rw [hlhs] at hchk
    have hrhs := Bool.or_eq_true _ _ |>.mp hchk.symm
    rcases hrhs with hm1' | hm2'
    · left; rw [← maskBits_maskOf hS, beq_iff_eq.mp hm1']
    · right; rw [← maskBits_maskOf hS, beq_iff_eq.mp hm2']
  · rintro (rfl | rfl)
    · have hc := all256_of_4 h0 h1 h2 h3 hm1
      simp only [chkMask, beq_iff_eq] at hc
      have hr : (m1 == m1 || m1 == m2) = true := by simp
      have htot := hc.trans hr
      simp only [Bool.and_eq_true, beq_iff_eq] at htot
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [slotTotals_maskBits, htot.1.1, htot.1.2, htot.2]
    · have hc := all256_of_4 h0 h1 h2 h3 hm2
      simp only [chkMask, beq_iff_eq] at hc
      have hr : (m2 == m1 || m2 == m2) = true := by simp
      have htot := hc.trans hr
      simp only [Bool.and_eq_true, beq_iff_eq] at htot
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [slotTotals_maskBits, htot.1.1, htot.1.2, htot.2]

private theorem low8_chk :
    (List.range 8).all (fun i =>
      OtherLocalLawsAndLimits.isPrimeSqrtExec (224299 + 2310 * i) == (99 : ℕ).testBit i) = true := rfl

private theorem high8_chk :
    (List.range 8).all (fun i =>
      OtherLocalLawsAndLimits.isPrimeSqrtExec (740648 - (224299 + 2310 * i)) ==
        (177 : ℕ).testBit i) = true := rfl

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
  dsimp only
  have hA_eq : ((Finset.range 8).filter fun i => Nat.Prime (224299 + 2310 * i)) = maskBits 99 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, maskBits]
    apply and_congr_right
    intro hi
    have hchk := List.all_eq_true.mp low8_chk i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hchk
    exact (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).symm.trans (by rw [hchk])
  have hB_eq : ((Finset.range 8).filter fun i => Nat.Prime (740648 - (224299 + 2310 * i))) = maskBits 177 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, maskBits]
    apply and_congr_right
    intro hi
    have hchk := List.all_eq_true.mp high8_chk i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hchk
    exact (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).symm.trans (by rw [hchk])
  have hpA := placements_eq_pair (by norm_num) (by norm_num) cA0 cA1 cA2 cA3
  have hpB := placements_eq_pair (by norm_num) (by norm_num) cB0 cB1 cB2 cB3
  have htotA : foldSum (fun _ => 1) 99 = 4 ∧ foldSum id 99 = 12 ∧ foldSum (fun i => i ^ 2) 99 = 62 := by
    refine ⟨rfl, rfl, rfl⟩
  have htotB : foldSum (fun _ => 1) 177 = 4 ∧ foldSum id 177 = 16 ∧ foldSum (fun i => i ^ 2) 177 = 90 := by
    refine ⟨rfl, rfl, rfl⟩
  have hneA : maskBits 99 ≠ maskBits 141 := by
    intro h
    have h1 : (99 : ℕ).testBit 1 = true := rfl
    have h2 : (141 : ℕ).testBit 1 = false := rfl
    have hmem : 1 ∈ maskBits 99 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), h1⟩
    rw [h, maskBits, Finset.mem_filter] at hmem
    rw [h2] at hmem
    exact Bool.noConfusion hmem.2
  have hneB : maskBits 177 ≠ maskBits 198 := by
    intro h
    have h1 : (177 : ℕ).testBit 0 = true := rfl
    have h2 : (198 : ℕ).testBit 0 = false := rfl
    have hmem : 0 ∈ maskBits 177 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), h1⟩
    rw [h, maskBits, Finset.mem_filter] at hmem
    rw [h2] at hmem
    exact Bool.noConfusion hmem.2
  have hsub : ({0, 5} : Finset ℕ) ⊆ maskBits 99 ∩ maskBits 177 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), rfl⟩⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA_eq, slotTotals_maskBits, htotA.1, htotA.2.1, htotA.2.2]
  · rw [hB_eq, slotTotals_maskBits, htotB.1, htotB.2.1, htotB.2.2]
  · rw [hpA, Finset.card_pair hneA]
  · rw [hpB, Finset.card_pair hneB]
  · rw [hA_eq, hB_eq]
    have hc2 : ({0, 5} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair (by norm_num)]
    exact hc2 ▸ Finset.card_le_card hsub

end
end ExactFlickerTheorem.Goldbach.Research.MURTargetSums
