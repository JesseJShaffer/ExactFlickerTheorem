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
  have haF : a ≤ F := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.zero_lt_two ha))
  simp only [oldUpper, readPair, pairedRead_at hA haF]
  exact ⟨h, k⟩

private theorem centerOwner (t : ℕ) : (6 * t + 3).minFac = 3 := by
  have hd : 3 ∣ 6 * t + 3 := ⟨2 * t + 1, by ring⟩
  have hUpper := Nat.minFac_le_of_dvd (Nat.le_succ 2) hd
  have hLower := (Nat.minFac_prime (show 6 * t + 3 ≠ 1 by linarith)).two_le
  have hne : (6 * t + 3).minFac ≠ 2 := by
    intro he
    have hh := Nat.minFac_dvd (6 * t + 3)
    rw [he] at hh
    obtain ⟨k, hk⟩ := hh
    have hmod := congrArg (· % 2) hk
    simp only [Nat.mul_mod_right] at hmod
    have hodd : (6 * t + 3) % 2 = 1 := by
      rw [show 6 * t + 3 = 2 * (3 * t + 1) + 1 by ring, Nat.mul_add_mod]
    rw [hodd] at hmod
    exact Nat.one_ne_zero hmod
  exact le_antisymm hUpper (Nat.lt_of_le_of_ne hLower hne.symm)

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
  have hhiM : a ≤ M := by
    have : (2 * M) / 2 = M := Nat.mul_div_right M Nat.zero_lt_two
    rwa [this] at hhi
  have haM : a ≠ M := fun h => hdiag (h ▸ hp)
  have ha_lt_M : a < M := Nat.lt_of_le_of_ne hhiM haM
  have ha1 : a + 1 ≤ M := Nat.succ_le_of_lt ha_lt_M
  have ha3 : a ≠ 3 := fun h => hthree (h ▸ hq)
  have hu_ge : 7 ≤ 2 * M - a := Nat.le_sub_of_add_le (by linarith)
  have hu_ne3 : 2 * M - a ≠ 3 := by linarith
  have hu_ne2 : 2 * M - a ≠ 2 := by linarith
  have hu := prime_mod_three_ne_zero hq hu_ne3
  have hl := prime_mod_three_ne_zero hp ha3
  have hodd := hq.eq_two_or_odd.resolve_left hu_ne2
  let t := (2 * M - a) / 6
  have hdiv6 : 6 * t + (2 * M - a) % 6 = 2 * M - a := Nat.div_add_mod (2 * M - a) 6
  have hlt6 : (2 * M - a) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hu_mod2 : (2 * M - a) % 2 = 1 := hodd
  have hu_m6_m2 : ((2 * M - a) % 6) % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd (2 * M - a) (⟨3, rfl⟩ : 2 ∣ 6)] at hu_mod2
    exact hu_mod2
  have hu_m6_m3 : ((2 * M - a) % 6) % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd (2 * M - a) (⟨2, rfl⟩ : 3 ∣ 6)] at hu
    exact hu
  have hm6_15 : (2 * M - a) % 6 = 5 ∨ (2 * M - a) % 6 = 1 := by
    generalize hr : (2 * M - a) % 6 = r at hlt6 hu_m6_m2 hu_m6_m3
    interval_cases r <;> simp_all
  have hcase : 2 * M - a = 6 * t + 5 ∨ 2 * M - a = 6 * t + 1 := by
    rcases hm6_15 with h5 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have ht_pos : 1 ≤ t := by
    rcases hcase with h5 | h1 <;> linarith
  have hc : ¬ (6 * t + 3).Prime := by
    intro hh
    have hd : 3 ∣ 6 * t + 3 := ⟨2 * t + 1, by ring⟩
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hh).mp hd
    linarith
  have hsum : (a % 3 + (2 * M - a) % 3) % 3 = (2 * M) % 3 := by
    rw [← Nat.add_mod, Nat.add_sub_of_le (by linarith : a ≤ 2 * M)]
  have ha_mod3 : a % 3 = 1 ∨ a % 3 = 2 := by
    have hlt3 : a % 3 < 3 := Nat.mod_lt a (by norm_num)
    generalize hr : a % 3 = r at hlt3 hl
    interval_cases r <;> simp_all
  have hu_mod3_of_5 : 2 * M - a = 6 * t + 5 → (2 * M - a) % 3 = 2 := fun h => by
    rw [h, show 6 * t + 5 = 3 * (2 * t + 1) + 2 by ring, Nat.mul_add_mod]
  have hu_mod3_of_1 : 2 * M - a = 6 * t + 1 → (2 * M - a) % 3 = 1 := fun h => by
    rw [h, show 6 * t + 1 = 3 * (2 * t) + 1 by ring, Nat.mul_add_mod]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcase with h | h
    · have hs : 2 * M - 2 - a = 6 * t + 3 := by
        calc 2 * M - 2 - a = 2 * M - a - 2 := Nat.sub_right_comm (2 * M) 2 a
          _ = 6 * t + 5 - 2 := congrArg (· - 2) h
          _ = 6 * t + 3 := Nat.sub_eq_of_eq_add (by ring)
      have hr := (mem_released (E := 2 * M - 2) hA).mpr
        ⟨⟨hlo, (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (Nat.le_sub_of_add_le (by linarith))⟩,
          hp, hs ▸ hc, (show 2 * M - 2 - a + 2 = 2 * M - a by linarith [hs, h]).symm ▸ hq⟩
      obtain ⟨hd, hk⟩ := ownerAt (A := A) (F := 2 * M - 2) (a := a) hA (by linarith [hs])
      rw [hs, centerOwner] at hd hk
      have hdiv3 : (6 * t + 3) / 3 = 2 * t + 1 := by
        rw [show 6 * t + 3 = 3 * (2 * t + 1) by ring, Nat.mul_div_right _ (by norm_num)]
      exact Or.inl ⟨h, hr, hd, by simpa only [hdiv3] using hk⟩
    · have hsub : 2 * M + 2 - a = 2 * M - a + 2 := Nat.sub_add_comm (by linarith)
      have hs : 2 * M + 2 - a = 6 * t + 3 := by linarith [hsub, h]
      have hn : a ∉ frameWinners A (2 * M + 2) := fun hx => hc (hs ▸ ((mem_frameWinners hA).mp hx).2.2)
      obtain ⟨hd, hk⟩ := ownerAt (A := A) (F := 2 * M + 2) (a := a) hA (by linarith [hs])
      rw [hs, centerOwner] at hd hk
      have hdiv3 : (6 * t + 3) / 3 = 2 * t + 1 := by
        rw [show 6 * t + 3 = 3 * (2 * t + 1) by ring, Nat.mul_div_right _ (by norm_num)]
      exact Or.inr ⟨h, hn, hd, by simpa only [hdiv3] using hk⟩
  · intro he
    rcases hcase with h5 | h1
    · exact h5
    · have hu1 := hu_mod3_of_1 h1
      rw [hu1, he] at hsum
      rcases ha_mod3 with ha | ha <;> rw [ha] at hsum <;> norm_num at hsum
  · intro he
    rcases hcase with h5 | h1
    · have hu2 := hu_mod3_of_5 h5
      rw [hu2, he] at hsum
      rcases ha_mod3 with ha | ha <;> rw [ha] at hsum <;> norm_num at hsum
    · exact h1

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
    simpa only [Nat.sub_add_cancel (by linarith : 2 ≤ 2 * M)] using hw
  have hnext : fromAbove A M ⊆ frameWinners A (2 * M) := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
  have route {a : ℕ} (ha : a ∈ frameWinners A (2 * M)) :
      (a ∈ fromBelow A M ∧ (2 * M) % 3 ≠ 2) ∨ (a ∈ fromAbove A M ∧ (2 * M) % 3 ≠ 1) := by
    obtain ⟨hcases, h1, h2⟩ := signed_owner3_rows hA hM hres ha
    rcases hcases with ⟨hu, hr, ho, _⟩ | ⟨hu, hn, ho, _⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hr, ho⟩, fun he => by linarith [h2 he]⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hn⟩, ho⟩,
        fun he => by linarith [h1 he]⟩
  refine ⟨Finset.Subset.antisymm (fun a ha => ?_) (Finset.union_subset hprev hnext), ?_, ?_, ?_⟩
  · exact Finset.mem_union.mpr ((route ha).imp And.left And.left)
  · apply Finset.disjoint_left.mpr
    intro a hb hf
    have ha : a ≤ M := by
      have h' := ((mem_frameWinners hA).mp (hprev hb)).1.2
      rwa [Nat.mul_div_right M Nat.zero_lt_two] at h'
    have hbo := (ownerAt (A := A) (F := 2 * M - 2) (a := a) hA
      (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith)))).1
    have hfo := (ownerAt (A := A) (F := 2 * M + 2) (a := a) hA
      (Nat.le_sub_of_add_le (by linarith))).1
    have hb3 := Nat.minFac_dvd (2 * M - 2 - a)
    have hf3 := Nat.minFac_dvd (2 * M + 2 - a)
    rw [← hbo, (Finset.mem_filter.mp hb).2] at hb3
    rw [← hfo, (Finset.mem_filter.mp hf).2] at hf3
    have h4 : 3 ∣ 4 := by
      have hdiff : (2 * M + 2 - a) - (2 * M - 2 - a) = 4 := by
        have h1 : 2 * M - 2 - a + a = 2 * M - 2 :=
          Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith))
        have h2 : 2 * M - 2 + 2 = 2 * M := Nat.sub_add_cancel (by linarith)
        have h3 : 2 * M + 2 - a + a = 2 * M + 2 := Nat.sub_add_cancel (by linarith)
        exact Nat.sub_eq_of_eq_add (by linarith [h1, h2, h3])
      rw [← hdiff]
      exact Nat.dvd_sub hf3 hb3
    norm_num at h4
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
    have hu : 2 * M - lower k = side.upper k := by
      dsimp [lower]
      exact Nat.sub_sub_self (by linarith)
    have hw : lower k ∈ frameWinners A (2 * M) := (mem_frameWinners hA).mpr
      ⟨by
        dsimp [lower]
        rw [Nat.mul_div_right M Nat.zero_lt_two]
        exact ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_of_le_add (by linarith)⟩,
        hp, hu.symm ▸ hq⟩
    obtain ⟨hr, _, _⟩ := signed_owner3_rows hA hM hres hw
    rw [hu] at hr
    cases side with
    | below =>
      rcases hr with ⟨_, hrel, ho, _⟩ | ⟨he, _, _, _⟩
      · exact Finset.mem_filter.mpr ⟨hrel, ho⟩
      · simp only [Neighbor.upper] at he
        have hmod := congrArg (· % 3) he
        rw [Nat.mul_add_mod, show 6 * ((3 * k + 2) / 6) + 1 = 3 * (2 * ((3 * k + 2) / 6)) + 1 by ring,
          Nat.mul_add_mod] at hmod
        norm_num at hmod
    | above =>
      rcases hr with ⟨he, _, _, _⟩ | ⟨_, hn, ho, _⟩
      · simp only [Neighbor.upper] at he
        have he' : 3 * k = 6 * ((3 * k - 2) / 6) + 7 := by
          linarith [Nat.sub_add_cancel (by linarith : 2 ≤ 3 * k)]
        have hmod := congrArg (· % 3) he'
        rw [Nat.mul_mod_right, show 6 * ((3 * k - 2) / 6) + 7 = 3 * (2 * ((3 * k - 2) / 6) + 2) + 1 by ring,
          Nat.mul_add_mod] at hmod
        norm_num at hmod
      · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, hn⟩, ho⟩
  · intro k hk l hl heq
    obtain ⟨hk3, _, hkhi⟩ := hK k (Finset.mem_filter.mp hk).1
    obtain ⟨hl3, _, hlhi⟩ := hK l (Finset.mem_filter.mp hl).1
    cases side with
    | below =>
      simp only [lower, Neighbor.upper] at hkhi hlhi heq
      linarith [Nat.sub_add_cancel (by linarith : 3 * k + 2 ≤ 2 * M),
        Nat.sub_add_cancel (by linarith : 3 * l + 2 ≤ 2 * M)]
    | above =>
      simp only [lower, Neighbor.upper] at hkhi hlhi heq
      linarith [Nat.sub_add_cancel (by linarith : 2 ≤ 3 * k),
        Nat.sub_add_cancel (by linarith : 2 ≤ 3 * l),
        Nat.sub_add_cancel (by linarith : 3 * k - 2 ≤ 2 * M),
        Nat.sub_add_cancel (by linarith : 3 * l - 2 ≤ 2 * M)]

private theorem addresses_in_horizon {M H : ℕ} {side : Neighbor} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 3 ≤ k ∧ M < side.upper k ∧ side.upper k + 5 ≤ 2 * M ∧ side.upper k ≤ H) :
    ∀ k ∈ K, (2 ≤ 2 * M - side.upper k ∧ 2 * M - side.upper k ≤ H) ∧
      (2 ≤ side.upper k ∧ side.upper k ≤ H) := by
  intro k hk
  obtain ⟨_, hmid, hlo, hi⟩ := hK k hk
  exact ⟨⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_of_le_add (by linarith)⟩, by linarith, hi⟩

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
    · simp only [hz, ite_true, add_zero]
      rw [hz, Nat.zero_sub] at h
      linarith
    · rw [ite_eq_right hz, zero_add]
      linarith [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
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
      exact Nat.le_sub_of_add_le (by linarith)
    · simp [weight, hc]
  have total := signed_cofactor_weighted_credit (z := z) hA hM hres side K weight hK bound
  change V.card + ∑ k ∈ V, weight k ≤ (side.rows A M).card + ∑ k ∈ V, mult k at total
  have filterC : V.filter (· ∈ C) = C := by ext k; simp [and_iff_right_of_imp (fun h => hCV h)]
  simpa only [weight, Finset.sum_boole, Nat.cast_id, filterC] using total

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.OwnerThreeDirections
