import Goldbach.Research.TwinGoldbachTransfer
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

/-!
Physical owner-3 coordinates for the two neighbors of a residual Goldbach target.
The two signs partition the destination winner set. A separate incidence inequality
works on cofactor selections specified before evaluating the destination prime fields.
-/

set_option autoImplicit false
open ExactFlickerTheorem
open Goldbach.Research
open Goldbach.Research.FlickerFTDMTransmission (frameWinners pairedRead_at)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.CatalanCorrelatedOwners (readPair)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)
open Goldbach.Research.TwinGoldbachTransfer
  (oldUpper released mem_released cleared sourceHits tail_survivors_eq clippedFloor clippedFloor_le_pairs)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.OwnerThreeDirections

private theorem ownerAt {A F a : ℕ} (hA : 0 < A) (ha : 2 ≤ F - a) :
    (oldUpper A F a).lpfDivisor = (F - a).minFac ∧
    (oldUpper A F a).lpfCofactor = (F - a) / (F - a).minFac := by
  obtain ⟨h, k, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div ha
  simp only [oldUpper, readPair, pairedRead_at hA (by omega : a ≤ F)]
  exact ⟨h, k⟩

private theorem centerOwner (t : ℕ) : (6 * t + 3).minFac = 3 := by
  have hd : 3 ∣ 6 * t + 3 := ⟨2 * t + 1, by omega⟩
  have hUpper := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
  have hLower := (Nat.minFac_prime (by omega : 6 * t + 3 ≠ 1)).two_le
  have hne : (6 * t + 3).minFac ≠ 2 := by
    intro he
    have hh := Nat.minFac_dvd (6 * t + 3)
    rw [he] at hh
    omega
  omega

private theorem prime_mod_three_ne_zero {n : ℕ} (hp : n.Prime) (hn : n ≠ 3) : n % 3 ≠ 0 := by
  intro h
  exact hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

/-- The sign and both source fields belong to the same physical lower coordinate. -/
theorem signed_owner3_rows {A M a : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (ha : a ∈ frameWinners A (2 * M)) :
    let u := 2 * M - a
    let t := u / 6
    ((u = 6 * t + 5 ∧ a ∈ released A (2 * M - 2) ∧
       (oldUpper A (2 * M - 2) a).lpfDivisor = 3 ∧
       (oldUpper A (2 * M - 2) a).lpfCofactor = 2 * t + 1) ∨
      (u = 6 * t + 1 ∧ a ∉ frameWinners A (2 * M + 2) ∧
       (oldUpper A (2 * M + 2) a).lpfDivisor = 3 ∧
       (oldUpper A (2 * M + 2) a).lpfCofactor = 2 * t + 1)) ∧
    ((2 * M) % 3 = 1 → u = 6 * t + 5) ∧ ((2 * M) % 3 = 2 → u = 6 * t + 1) := by
  dsimp only
  obtain ⟨_, hdiag, hthree⟩ := hres
  obtain ⟨⟨hlo, hhi⟩, hp, hq⟩ := (mem_frameWinners hA).mp ha
  have haM : a ≠ M := fun h => hdiag (h ▸ hp)
  have ha3 : a ≠ 3 := fun h => hthree (h ▸ hq)
  have hu := prime_mod_three_ne_zero hq (by omega)
  have hl := prime_mod_three_ne_zero hp ha3
  have hodd := hq.eq_two_or_odd.resolve_left (by omega : 2 * M - a ≠ 2)
  let t := (2 * M - a) / 6
  have hcase : 2 * M - a = 6 * t + 5 ∨ 2 * M - a = 6 * t + 1 := by dsimp [t]; omega
  have hc : ¬ (6 * t + 3).Prime := by
    intro hh
    have hd : 3 ∣ 6 * t + 3 := ⟨2 * t + 1, by omega⟩
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hh).mp hd
    omega
  have hsum : (a % 3 + (2 * M - a) % 3) % 3 = (2 * M) % 3 := by
    rw [← Nat.add_mod, show a + (2 * M - a) = 2 * M by omega]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcase with h | h
    · have hs : 2 * M - 2 - a = 6 * t + 3 := by omega
      have hr := (mem_released (E := 2 * M - 2) hA).mpr
        ⟨⟨hlo, by omega⟩, hp, hs ▸ hc, (show 2 * M - 2 - a + 2 = 2 * M - a by omega).symm ▸ hq⟩
      obtain ⟨hd, hk⟩ := ownerAt (A := A) (F := 2 * M - 2) (a := a) hA (by omega)
      rw [hs, centerOwner] at hd hk
      exact Or.inl ⟨h, hr, hd, by simpa only [show (6 * t + 3) / 3 = 2 * t + 1 by omega] using hk⟩
    · have hs : 2 * M + 2 - a = 6 * t + 3 := by omega
      have hn : a ∉ frameWinners A (2 * M + 2) := fun hx => hc (hs ▸ ((mem_frameWinners hA).mp hx).2.2)
      obtain ⟨hd, hk⟩ := ownerAt (A := A) (F := 2 * M + 2) (a := a) hA (by omega)
      rw [hs, centerOwner] at hd hk
      exact Or.inr ⟨h, hn, hd, by simpa only [show (6 * t + 3) / 3 = 2 * t + 1 by omega] using hk⟩
  · intro he
    change 2 * M - a = 6 * t + 5
    omega
  · intro he
    change 2 * M - a = 6 * t + 1
    omega

/-- Lower addresses released into the target by the preceding owner-3 upper. -/
def fromBelow (A M : ℕ) : Finset ℕ :=
  (released A (2 * M - 2)).filter fun a => (oldUpper A (2 * M - 2) a).lpfDivisor = 3

/-- Lower addresses that leave the target's winner set at the following owner-3 upper. -/
def fromAbove (A M : ℕ) : Finset ℕ :=
  (frameWinners A (2 * M) \ frameWinners A (2 * M + 2)).filter fun a =>
    (oldUpper A (2 * M + 2) a).lpfDivisor = 3

/-- All six residual rails. The two single - sign conclusions include an empty winner set. -/
theorem residual_signed_owner3_partition {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) :
    frameWinners A (2 * M) = fromBelow A M ∪ fromAbove A M ∧
    Disjoint (fromBelow A M) (fromAbove A M) ∧
    ((2 * M) % 3 = 1 → frameWinners A (2 * M) = fromBelow A M) ∧
    ((2 * M) % 3 = 2 → frameWinners A (2 * M) = fromAbove A M) := by
  have hprev : fromBelow A M ⊆ frameWinners A (2 * M) := by
    intro a ha
    have hr := (Finset.mem_filter.mp ha).1
    have hw : a ∈ frameWinners A (2 * M - 2 + 2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    simpa only [show 2 * M - 2 + 2 = 2 * M by omega] using hw
  have hnext : fromAbove A M ⊆ frameWinners A (2 * M) := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
  have route {a : ℕ} (ha : a ∈ frameWinners A (2 * M)) :
      (a ∈ fromBelow A M ∧ (2 * M) % 3 ≠ 2) ∨ (a ∈ fromAbove A M ∧ (2 * M) % 3 ≠ 1) := by
    obtain ⟨hcases, h1, h2⟩ := signed_owner3_rows hA hM hres ha
    rcases hcases with ⟨hu, hr, ho, _⟩ | ⟨hu, hn, ho, _⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hr, ho⟩, fun he => by have := h2 he; omega⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hn⟩, ho⟩,
        fun he => by have := h1 he; omega⟩
  refine ⟨Finset.Subset.antisymm (fun a ha => ?_) (Finset.union_subset hprev hnext), ?_, ?_, ?_⟩
  · exact Finset.mem_union.mpr ((route ha).imp And.left And.left)
  · apply Finset.disjoint_left.mpr
    intro a hb hf
    have ha := ((mem_frameWinners hA).mp (hprev hb)).1.2
    have hbo := (ownerAt (A := A) (F := 2 * M - 2) (a := a) hA (by omega)).1
    have hfo := (ownerAt (A := A) (F := 2 * M + 2) (a := a) hA (by omega)).1
    have hb3 := Nat.minFac_dvd (2 * M - 2 - a)
    have hf3 := Nat.minFac_dvd (2 * M + 2 - a)
    rw [← hbo, (Finset.mem_filter.mp hb).2] at hb3
    rw [← hfo, (Finset.mem_filter.mp hf).2] at hf3
    omega
  · intro h1
    exact Finset.Subset.antisymm (fun _ ha => ((route ha).resolve_right (fun h => h.2 h1)).1) hprev
  · intro h2
    exact Finset.Subset.antisymm (fun _ ha => ((route ha).resolve_left (fun h => h.2 h2)).1) hnext

inductive Neighbor where
  | below
  | above

/-- Choose the composite in the preceding or following frame and recover the target upper. -/
def Neighbor.upper : Neighbor → ℕ → ℕ
  | .below, k => 3 * k + 2
  | .above, k => 3 * k - 2

def Neighbor.rows : Neighbor → ℕ → ℕ → Finset ℕ
  | .below => fromBelow
  | .above => fromAbove

private theorem signed_prime_rows_le {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (side : Neighbor) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M) :
    (K.filter fun k => (2 * M - side.upper k).Prime ∧ (side.upper k).Prime).card ≤ (side.rows A M).card := by
  let lower := fun k => 2 * M - side.upper k
  apply Finset.card_le_card_of_injOn lower
  · intro k hk
    obtain ⟨hmem, hp, hq⟩ := Finset.mem_filter.mp hk
    obtain ⟨h3, hmid, hlo⟩ := hK k hmem
    have hu : 2 * M - lower k = side.upper k := by dsimp [lower]; omega
    have hw : lower k ∈ frameWinners A (2 * M) := (mem_frameWinners hA).mpr
      ⟨by dsimp [lower]; omega, hp, hu.symm ▸ hq⟩
    obtain ⟨hr, _, _⟩ := signed_owner3_rows hA hM hres hw
    rw [hu] at hr
    cases side with
    | below =>
      rcases hr with ⟨_, hrel, ho, _⟩ | ⟨he, _, _, _⟩
      · exact Finset.mem_filter.mpr ⟨hrel, ho⟩
      · simp only [Neighbor.upper] at he
        omega
    | above =>
      rcases hr with ⟨he, _, _, _⟩ | ⟨_, hn, ho, _⟩
      · simp only [Neighbor.upper] at he
        omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, hn⟩, ho⟩
  · intro k hk l hl heq
    have h₁ := hK k (Finset.mem_filter.mp hk).1
    have h₂ := hK l (Finset.mem_filter.mp hl).1
    cases side <;> simp only [lower, Neighbor.upper] at h₁ h₂ heq <;> omega

private theorem addresses_in_horizon {M H : ℕ} {side : Neighbor} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M ∧ side.upper k ≤ H) :
    ∀ k ∈ K, (2 ≤ 2 * M - side.upper k ∧ 2 * M - side.upper k ≤ H) ∧
      (2 ≤ side.upper k ∧ side.upper k ≤ H) := by
  intro k hk
  obtain ⟨_, hmid, hlo, hi⟩ := hK k hk
  omega

/-- A square-onset pulse budget for either direction on a selection made before reading the prime flags. -/
theorem signed_cofactor_floor_le_owner_rows {A M H z : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (side : Neighbor) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M ∧ side.upper k ≤ H) :
    clippedFloor A H z K (fun k => 2 * M - side.upper k) side.upper ≤ (side.rows A M).card := by
  apply (clippedFloor_le_pairs K _ _ (addresses_in_horizon hK)).trans
  apply signed_prime_rows_le hA hM hres
  intro k hk
  obtain ⟨h₁, h₂, h₃, _⟩ := hK k hk
  exact ⟨h₁, h₂, h₃⟩

/-- A cofactor with m distinct tail sources can supply up to m - 1 incidence credits. -/
theorem signed_cofactor_weighted_credit {A M H z : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (side : Neighbor) (K : Finset ℕ) (weight : ℕ → ℕ)
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M ∧ side.upper k ≤ H) :
    let lower := fun k => 2 * M - side.upper k
    let V := cleared A z K lower side.upper
    let D := derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z
    let hit := sourceHits A V lower side.upper
    let mult := fun k => (D.filter fun q => k ∈ hit q).card
    (∀ k ∈ V, weight k ≤ mult k - 1) →
      V.card + ∑ k ∈ V, weight k ≤ (side.rows A M).card + ∑ k ∈ V, mult k := by
  intro lower V D hit mult hWeight
  have zero : V.filter (fun k => mult k = 0) = V \ D.biUnion hit := by
    ext k
    simp [mult, Finset.filter_eq_empty_iff, not_and]
  have physical : V \ D.biUnion hit = K.filter (fun k => (lower k).Prime ∧ (side.upper k).Prime) :=
    tail_survivors_eq K lower side.upper (addresses_in_horizon hK)
  have bounded := signed_prime_rows_le hA hM hres side K (by
    intro k hk
    obtain ⟨h₁, h₂, h₃, _⟩ := hK k hk
    exact ⟨h₁, h₂, h₃⟩)
  have site (k : ℕ) (hk : k ∈ V) :
      1 + weight k ≤ (if mult k = 0 then 1 else 0) + mult k := by
    have h := hWeight k hk
    by_cases hz : mult k = 0
    · simp only [hz, ite_true, add_zero] at h ⊢
      omega
    · rw [ite_eq_right hz, zero_add]
      omega
  have total := Finset.sum_le_sum site
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
    Nat.cast_id, zero, physical] at total
  exact total.trans (Nat.add_le_add_right bounded _)

/-- Each distinct cofactor with two or more distinct tail sources earns one credit.
A source striking both endpoints at this cofactor contributes one to its multiplicity. -/
theorem signed_cofactor_overlap_credit {A M H z : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (side : Neighbor) (K C : Finset ℕ)
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M ∧ side.upper k ≤ H) :
    let lower := fun k => 2 * M - side.upper k
    let V := cleared A z K lower side.upper
    let D := derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z
    let hit := sourceHits A V lower side.upper
    let mult := fun k => (D.filter fun q => k ∈ hit q).card
    C ⊆ V → (∀ k ∈ C, 2 ≤ mult k) →
      V.card + C.card ≤ (side.rows A M).card + ∑ k ∈ V, mult k := by
  intro lower V D hit mult hCV hTwo
  let weight := fun k => if k ∈ C then 1 else 0
  have bound (k : ℕ) (_ : k ∈ V) : weight k ≤ mult k - 1 := by
    by_cases hc : k ∈ C
    · have := hTwo k hc
      simp only [weight, ite_eq_left hc]
      omega
    · simp [weight, hc]
  have total := signed_cofactor_weighted_credit (z := z) hA hM hres side K weight hK bound
  change V.card + ∑ k ∈ V, weight k ≤ (side.rows A M).card + ∑ k ∈ V, mult k at total
  have filterC : V.filter (· ∈ C) = C := by ext k; simp [and_iff_right_of_imp (fun h => hCV h)]
  simpa only [weight, Finset.sum_boole, Nat.cast_id, filterC] using total

#print axioms signed_owner3_rows
#print axioms residual_signed_owner3_partition
#print axioms signed_cofactor_floor_le_owner_rows
#print axioms signed_cofactor_weighted_credit
#print axioms signed_cofactor_overlap_credit
end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.OwnerThreeDirections
