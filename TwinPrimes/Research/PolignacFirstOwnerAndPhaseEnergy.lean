module

public import TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: GENERALIZED 2h-SHIFT L4 FIRST-OWNER PARTITION & PRIME-SELF RESCUE
-- ============================================================================

/-- Generalized `2h`-shift `W`-structural candidate starts `x ∈ [lo, hi]` with
    `gcd(x, W) = 1` and `gcd(x + 2*h, W) = 1` (specializes at `h = 1` to `twinCandidates`). -/
def polignacCandidates (h W lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter (fun x => Nat.Coprime x W ∧ Nat.Coprime (x + 2 * h) W)

/-- Generalized `2h`-shift surviving prime-pair starts inside `polignacCandidates`. -/
noncomputable def polignacSurvivors (h W lo hi : ℕ) : Finset ℕ :=
  (polignacCandidates h W lo hi).filter (IsPrimePairWithGap h)

/-- Generalized `2h`-shift failed starts inside `polignacCandidates`. -/
noncomputable def polignacFailed (h W lo hi : ℕ) : Finset ℕ :=
  (polignacCandidates h W lo hi).filter (fun x => ¬ IsPrimePairWithGap h x)

/-- Proper prime divisor of the `2h`-shift pair `(x, x + 2*h)` (prime-self hits `q = x` and
    `q = x + 2*h` are explicitly excluded!). -/
def ProperCompositeDivisorOfPair (h x q : ℕ) : Prop :=
  Nat.Prime q ∧ ((q ∣ x ∧ q < x) ∨ (q ∣ (x + 2 * h) ∧ q < x + 2 * h))

/-- Canonical least proper composite prime owner of the pair `(x, x + 2*h)`, or `0` if prime pair. -/
noncomputable def pairLeastProperOwner (h x : ℕ) : ℕ :=
  if hex : ∃ q : ℕ, ProperCompositeDivisorOfPair h x q then Nat.find hex else 0

/-- Disjoint `L4` First-Owner fiber of failed `2h`-shift candidates owned by prime `q`. -/
noncomputable def pairFirstOwnerFiber (h W lo hi q : ℕ) : Finset ℕ :=
  (polignacFailed h W lo hi).filter (fun x => pairLeastProperOwner h x = q)

/-- Active proper-owner primes `2 ≤ q ≤ √(hi + 2*h)` not dividing the support `W`. -/
noncomputable def pairActiveOwnerPrimes (h W hi : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt (hi + 2 * h))).filter (fun q => Nat.Prime q ∧ ¬ (q ∣ W))

/-- **`R2.1`:** Generalized `2h`-Shift Least Proper Owner Specification & Prime-Self Rescue:
    for any `x ≥ 2`, failure of `IsPrimePairWithGap h x` is equivalent to the existence of a
    proper prime divisor `q` (`q < x` or `q < x + 2*h`), and `q = pairLeastProperOwner h x`
    satisfies `q^2 ≤ x + 2*h`, `q ≤ √(x + 2*h)`, minimality, and `¬ (q ∣ W)` on `W`-coprime pairs. -/
theorem pairLeastProperOwner_spec_and_prime_self_rescue {h x W : ℕ} (hx2 : 2 ≤ x) :
    (¬ IsPrimePairWithGap h x ↔ ∃ q : ℕ, ProperCompositeDivisorOfPair h x q) ∧
    (¬ IsPrimePairWithGap h x →
      let q := pairLeastProperOwner h x
      Nat.Prime q ∧
      ((q ∣ x ∧ q < x) ∨ (q ∣ (x + 2 * h) ∧ q < x + 2 * h)) ∧
      q * q ≤ x + 2 * h ∧
      q ≤ Nat.sqrt (x + 2 * h) ∧
      (∀ ℓ : ℕ, ℓ < q → ¬ ProperCompositeDivisorOfPair h x ℓ) ∧
      (Nat.Coprime x W ∧ Nat.Coprime (x + 2 * h) W → ¬ (q ∣ W))) := by
  have hiff : ¬ IsPrimePairWithGap h x ↔ ∃ q : ℕ, ProperCompositeDivisorOfPair h x q := by
    constructor
    · intro hfail
      have hor : ¬ Nat.Prime x ∨ ¬ Nat.Prime (x + 2 * h) := by
        by_contra hboth
        push Not at hboth
        exact hfail hboth
      rcases hor with hnx | hny
      · refine ⟨x.minFac, Nat.minFac_prime (by linarith), Or.inl ⟨Nat.minFac_dvd x, ?_⟩⟩
        have hsq : x.minFac * x.minFac ≤ x := by
          simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnx
        have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (show x ≠ 1 by linarith)).two_le
        nlinarith
      · refine ⟨(x + 2 * h).minFac, Nat.minFac_prime (by linarith),
          Or.inr ⟨Nat.minFac_dvd (x + 2 * h), ?_⟩⟩
        have hsq : (x + 2 * h).minFac * (x + 2 * h).minFac ≤ x + 2 * h := by
          simpa [sq] using Nat.minFac_sq_le_self (by linarith) hny
        have hm2 : 2 ≤ (x + 2 * h).minFac := (Nat.minFac_prime (show x + 2 * h ≠ 1 by linarith)).two_le
        nlinarith
    · rintro ⟨q, hq_pr, hprop⟩ hpair
      rcases hprop with ⟨hqx, hq_lt⟩ | ⟨hqy, hq_lt⟩
      · rcases hpair.1.eq_one_or_self_of_dvd q hqx with h1 | hself <;> linarith [hq_pr.two_le]
      · rcases hpair.2.eq_one_or_self_of_dvd q hqy with h1 | hself <;> linarith [hq_pr.two_le]
  refine ⟨hiff, fun hfail => ?_⟩
  dsimp only
  have hex : ∃ q : ℕ, ProperCompositeDivisorOfPair h x q := hiff.mp hfail
  have hq_def : pairLeastProperOwner h x = Nat.find hex := by
    unfold pairLeastProperOwner; simp only [hex, ↓reduceDIte]
  set q := pairLeastProperOwner h x
  have hq_spec : ProperCompositeDivisorOfPair h x q := hq_def ▸ Nat.find_spec hex
  have hq_min : ∀ ℓ : ℕ, ℓ < q → ¬ ProperCompositeDivisorOfPair h x ℓ := fun ℓ hℓ =>
    Nat.find_min hex (hq_def ▸ hℓ)
  have hq_pr : Nat.Prime q := hq_spec.1
  have hq_sq : q * q ≤ x + 2 * h := by
    rcases hq_spec.2 with ⟨hqx, hq_lt⟩ | ⟨hqy, hq_lt⟩
    · have hnx : ¬ Nat.Prime x := fun hp => by
        rcases hp.eq_one_or_self_of_dvd q hqx with h1 | hself <;> linarith [hq_pr.two_le]
      have hmin_prop : ProperCompositeDivisorOfPair h x x.minFac := by
        refine ⟨Nat.minFac_prime (by linarith), Or.inl ⟨Nat.minFac_dvd x, ?_⟩⟩
        have hsq : x.minFac * x.minFac ≤ x := by
          simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnx
        have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (show x ≠ 1 by linarith)).two_le
        nlinarith
      have hq_le_min : q ≤ x.minFac := by
        by_contra hgt
        exact hq_min x.minFac (Nat.lt_of_not_ge hgt) hmin_prop
      have hmin_sq : x.minFac * x.minFac ≤ x := by
        simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnx
      calc q * q ≤ x.minFac * x.minFac := Nat.mul_le_mul hq_le_min hq_le_min
        _ ≤ x := hmin_sq
        _ ≤ x + 2 * h := Nat.le_add_right x (2 * h)
    · have hny : ¬ Nat.Prime (x + 2 * h) := fun hp => by
        rcases hp.eq_one_or_self_of_dvd q hqy with h1 | hself <;> linarith [hq_pr.two_le]
      have hmin_prop : ProperCompositeDivisorOfPair h x (x + 2 * h).minFac := by
        refine ⟨Nat.minFac_prime (by linarith), Or.inr ⟨Nat.minFac_dvd _, ?_⟩⟩
        have hsq : (x + 2 * h).minFac * (x + 2 * h).minFac ≤ x + 2 * h := by
          simpa [sq] using Nat.minFac_sq_le_self (by linarith) hny
        have hm2 : 2 ≤ (x + 2 * h).minFac := (Nat.minFac_prime (show x + 2 * h ≠ 1 by linarith)).two_le
        nlinarith
      have hq_le_min : q ≤ (x + 2 * h).minFac := by
        by_contra hgt
        exact hq_min (x + 2 * h).minFac (Nat.lt_of_not_ge hgt) hmin_prop
      have hmin_sq : (x + 2 * h).minFac * (x + 2 * h).minFac ≤ x + 2 * h := by
        simpa [sq] using Nat.minFac_sq_le_self (by linarith) hny
      exact le_trans (Nat.mul_le_mul hq_le_min hq_le_min) hmin_sq
  have hq_sqrt : q ≤ Nat.sqrt (x + 2 * h) := Nat.le_sqrt.mpr hq_sq
  refine ⟨hq_pr, hq_spec.2, hq_sq, hq_sqrt, hq_min, ?_⟩
  rintro ⟨hcx, hcy⟩ hqW
  rcases hq_spec.2 with ⟨hqx, _⟩ | ⟨hqy, _⟩
  · exact hq_pr.not_dvd_one (hcx.gcd_eq_one ▸ Nat.dvd_gcd hqx hqW)
  · exact hq_pr.not_dvd_one (hcy.gcd_eq_one ▸ Nat.dvd_gcd hqy hqW)

/-- **`R2.2`:** Generalized `2h`-Shift `L4` First-Owner Disjoint Partition & Exact Twin Specialization:
    partitions `polignacFailed h W lo hi` into disjoint fibers `pairFirstOwnerFiber h W lo hi q`
    over `q ∈ pairActiveOwnerPrimes h W hi`, and specializes cleanly at `h = 1` to `twinFailed`. -/
theorem polignac_failed_firstOwner_disjoint_partition {h W lo hi : ℕ} (hlo2 : 2 ≤ lo) :
    let Q := pairActiveOwnerPrimes h W hi
    Set.PairwiseDisjoint (Q : Set ℕ) (pairFirstOwnerFiber h W lo hi) ∧
    Q.biUnion (pairFirstOwnerFiber h W lo hi) = polignacFailed h W lo hi ∧
    (polignacFailed h W lo hi).card = ∑ q ∈ Q, (pairFirstOwnerFiber h W lo hi q).card ∧
    (polignacCandidates h W lo hi).card =
      (polignacSurvivors h W lo hi).card + (polignacFailed h W lo hi).card ∧
    ((∑ q ∈ Q, (pairFirstOwnerFiber h W lo hi q).card) < (polignacCandidates h W lo hi).card →
      (polignacSurvivors h W lo hi).Nonempty) := by
  dsimp only
  set Q := pairActiveOwnerPrimes h W hi
  have hdisj_fam : Set.PairwiseDisjoint (Q : Set ℕ) (pairFirstOwnerFiber h W lo hi) := by
    intro q1 _ q2 _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  have hbi : Q.biUnion (pairFirstOwnerFiber h W lo hi) = polignacFailed h W lo hi := by
    ext x
    simp only [Finset.mem_biUnion, pairFirstOwnerFiber, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hxf, _⟩; exact hxf
    · intro hxf
      obtain ⟨hxc, hnotpair⟩ := Finset.mem_filter.mp hxf
      obtain ⟨hxicc, hcop⟩ := Finset.mem_filter.mp hxc
      obtain ⟨hlox, hxhi⟩ := Finset.mem_Icc.mp hxicc
      have hx2 : 2 ≤ x := le_trans hlo2 hlox
      have hspec := (pairLeastProperOwner_spec_and_prime_self_rescue (h := h) (W := W) hx2).2 hnotpair
      refine ⟨pairLeastProperOwner h x, ?_, hxf, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hspec.1.two_le, ?_⟩, hspec.1, hspec.2.2.2.2.2 hcop⟩
      exact le_trans hspec.2.2.2.1 (Nat.sqrt_le_sqrt (by linarith))
  have hcard : (polignacFailed h W lo hi).card = ∑ q ∈ Q, (pairFirstOwnerFiber h W lo hi q).card := by
    rw [← hbi, Finset.card_biUnion hdisj_fam]
  have hcand_part : (polignacCandidates h W lo hi).card =
      (polignacSurvivors h W lo hi).card + (polignacFailed h W lo hi).card := by
    have hdisj : Disjoint (polignacSurvivors h W lo hi) (polignacFailed h W lo hi) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : polignacSurvivors h W lo hi ∪ polignacFailed h W lo hi =
        polignacCandidates h W lo hi :=
      Finset.filter_union_filter_not_eq (IsPrimePairWithGap h) (polignacCandidates h W lo hi)
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hdisj_fam, hbi, hcard, hcand_part, fun hlt => ?_⟩
  rw [← hcard] at hlt
  exact Finset.card_pos.mp (by linarith)

/-- Exact equality `polignacCandidates 1 = twinCandidates`, `polignacFailed 1 = twinFailed`,
    `polignacSurvivors 1 = twinSurvivors`, yielding the canonical `L4` twin partition! -/
theorem twin_failed_firstOwner_disjoint_partition {W lo hi : ℕ} (hlo2 : 2 ≤ lo) :
    polignacCandidates 1 W lo hi = twinCandidates W lo hi ∧
    polignacSurvivors 1 W lo hi = twinSurvivors W lo hi ∧
    polignacFailed 1 W lo hi = twinFailed W lo hi ∧
    (twinFailed W lo hi).card =
      ∑ q ∈ pairActiveOwnerPrimes 1 W hi, (pairFirstOwnerFiber 1 W lo hi q).card ∧
    ((∑ q ∈ pairActiveOwnerPrimes 1 W hi, (pairFirstOwnerFiber 1 W lo hi q).card) <
        (twinCandidates W lo hi).card →
      (twinSurvivors W lo hi).Nonempty) := by
  have hcand : polignacCandidates 1 W lo hi = twinCandidates W lo hi := rfl
  have hsurv : polignacSurvivors 1 W lo hi = twinSurvivors W lo hi := by
    unfold polignacSurvivors twinSurvivors
    rw [hcand]
    refine Finset.filter_congr fun x _ => ?_
    simp only [IsPrimePairWithGap, TwinAt, PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier,
      Set.mem_ofPred_eq, mul_one]
  have hfail : polignacFailed 1 W lo hi = twinFailed W lo hi := by
    unfold polignacFailed twinFailed
    rw [hcand]
    refine Finset.filter_congr fun x _ => not_congr ?_
    simp only [IsPrimePairWithGap, TwinAt, PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier,
      Set.mem_ofPred_eq, mul_one]
  have hbase := polignac_failed_firstOwner_disjoint_partition (h := 1) (W := W) (hi := hi) hlo2
  refine ⟨hcand, hsurv, hfail, ?_, ?_⟩
  · rw [← hfail]; exact hbase.2.2.1
  · intro hlt
    rw [← hsurv]
    exact hbase.2.2.2.2 (hcand.symm ▸ hlt)

-- ============================================================================
-- SECTION 2: L5 EXACT FINSET.CARD_BIJ CUBE-ROOT SEMIPRIME-RAIL BIJECTION
-- ============================================================================

/-- Clipped prime-cofactor rail `C_q(W, lo, hi)` for stage `q` in the cube-root regime `hi + 2 < q^3`. -/
noncomputable def clippedTwinSemiprimeCofactors (W lo hi q : ℕ) : Finset ℕ :=
  (Finset.Icc q ((hi + 2) / q)).filter
    (fun p => Nat.Prime p ∧ semiprimeRailLower q p ∈ twinCandidates W lo hi)

/-- **`R2.3`:** Exact `L5` `Finset.card_bij` Bijection between the First-Owner Failed Fiber
    `pairFirstOwnerFiber 1 W lo hi q` and `clippedTwinSemiprimeCofactors W lo hi q` whenever
    `5 ≤ q`, `Nat.Prime q`, `2 ≤ lo`, `hi + 2 < q^3`, and every prime `ℓ < q` divides `W`. -/
theorem cube_root_firstOwnerFiber_card_bij_semiprime_rail
    {W lo hi q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hlo2 : 2 ≤ lo)
    (hcube : hi + 2 < q ^ 3)
    (hW_covers : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) :
    (clippedTwinSemiprimeCofactors W lo hi q).card = (pairFirstOwnerFiber 1 W lo hi q).card := by
  have hq3 : 3 < q := by linarith
  have h3W : 3 ∣ W := hW_covers 3 hq3 Nat.prime_three
  have hcop3_ndvd : ∀ m : ℕ, Nat.Coprime m W → ¬ (3 ∣ m) := fun m hcm h3m =>
    Nat.prime_three.not_dvd_one (hcm.gcd_eq_one ▸ Nat.dvd_gcd h3m h3W)
  refine Finset.card_bij (fun p _ => semiprimeRailLower q p) ?_ ?_ ?_
  · -- Maps clipped prime cofactors into `pairFirstOwnerFiber 1 W lo hi q`
    intro p hp
    obtain ⟨hp_icc, hp_pr, hx_cand⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqp, _⟩ := Finset.mem_Icc.mp hp_icc
    set x := semiprimeRailLower q p
    have hx_cand' : x ∈ polignacCandidates 1 W lo hi := hx_cand
    obtain ⟨hx_icc, hx_cop⟩ := Finset.mem_filter.mp hx_cand'
    have hx2 : 2 ≤ x := le_trans hlo2 (Finset.mem_Icc.mp hx_icc).1
    have hqp25 : 25 ≤ q * p := by nlinarith
    have hq_lt_qp : q < q * p := by nlinarith
    have hprop_q : ProperCompositeDivisorOfPair 1 x q := by
      refine ⟨hq, ?_⟩
      unfold x semiprimeRailLower
      cases semiprimeRailSideOf q p with
      | MinusTwo =>
        refine Or.inr ⟨?_, ?_⟩
        · have heq : q * p - 2 + 2 * 1 = q * p := by
            rw [mul_one]; exact Nat.sub_add_cancel (by linarith)
          rw [heq]; exact dvd_mul_right q p
        · have heq : q * p - 2 + 2 * 1 = q * p := by
            rw [mul_one]; exact Nat.sub_add_cancel (by linarith)
          rw [heq]; exact hq_lt_qp
      | PlusTwo =>
        exact Or.inl ⟨dvd_mul_right q p, hq_lt_qp⟩
    have hfail : ¬ IsPrimePairWithGap 1 x :=
      ((pairLeastProperOwner_spec_and_prime_self_rescue (h := 1) (W := W) hx2).1).mpr ⟨q, hprop_q⟩
    have hspec := (pairLeastProperOwner_spec_and_prime_self_rescue (h := 1) (W := W) hx2).2 hfail
    have hown_le : pairLeastProperOwner 1 x ≤ q := by
      by_contra hgt
      exact hspec.2.2.2.2.1 q (Nat.lt_of_not_ge hgt) hprop_q
    have hown_ge : q ≤ pairLeastProperOwner 1 x := by
      by_contra hlt
      exact hspec.2.2.2.2.2 hx_cop (hW_covers _ (Nat.lt_of_not_ge hlt) hspec.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx_cand', hfail⟩, le_antisymm hown_le hown_ge⟩
  · -- Injectivity on `clippedTwinSemiprimeCofactors W lo hi q`
    intro p1 hp1 p2 hp2 heq
    have hqp1 : q ≤ p1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
    have hqp2 : q ≤ p2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    have h25_1 : 25 ≤ q * p1 := by nlinarith
    have h25_2 : 25 ≤ q * p2 := by nlinarith
    have hcases1 : semiprimeRailLower q p1 = q * p1 - 2 ∨ semiprimeRailLower q p1 = q * p1 := by
      unfold semiprimeRailLower; cases semiprimeRailSideOf q p1 <;> simp
    have hcases2 : semiprimeRailLower q p2 = q * p2 - 2 ∨ semiprimeRailLower q p2 = q * p2 := by
      unfold semiprimeRailLower; cases semiprimeRailSideOf q p2 <;> simp
    have hmul_eq : q * p1 = q * p2 := by
      rcases hcases1 with h1 | h1 <;> rcases hcases2 with h2 | h2
      · rw [h1, h2] at heq
        linarith [Nat.sub_add_cancel (show 2 ≤ q * p1 by linarith),
          Nat.sub_add_cancel (show 2 ≤ q * p2 by linarith)]
      · rw [h1, h2] at heq
        have hdiff : q * p2 + 2 = q * p1 := by
          linarith [Nat.sub_add_cancel (show 2 ≤ q * p1 by linarith)]
        have hq2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_right q p2)).mp (hdiff.symm ▸ dvd_mul_right q p1)
        exfalso; linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hq2]
      · rw [h1, h2] at heq
        have hdiff : q * p1 + 2 = q * p2 := by
          linarith [Nat.sub_add_cancel (show 2 ≤ q * p2 by linarith)]
        have hq2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_right q p1)).mp (hdiff.symm ▸ dvd_mul_right q p2)
        exfalso; linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hq2]
      · rw [h1, h2] at heq; exact heq
    exact Nat.mul_left_cancel hq.pos hmul_eq
  · -- Surjectivity onto `pairFirstOwnerFiber 1 W lo hi q`
    intro x hx
    obtain ⟨hxfail, hown_eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxcand, hnotpair⟩ := Finset.mem_filter.mp hxfail
    obtain ⟨hxicc, hcop_x, hcop_x2⟩ := Finset.mem_filter.mp hxcand
    obtain ⟨hlox, hxhi⟩ := Finset.mem_Icc.mp hxicc
    have hx2 : 2 ≤ x := le_trans hlo2 hlox
    have hspec := (pairLeastProperOwner_spec_and_prime_self_rescue (h := 1) (W := W) hx2).2 hnotpair
    have hprop_q : (q ∣ x ∧ q < x) ∨ (q ∣ (x + 2 * 1) ∧ q < x + 2 * 1) := hown_eq ▸ hspec.2.1
    have hnd3_x : ¬ (3 ∣ x) := hcop3_ndvd x hcop_x
    have hnd3_x2 : ¬ (3 ∣ (x + 2)) := hcop3_ndvd (x + 2) (by simpa [mul_one] using hcop_x2)
    have hrough_of_cop : ∀ y : ℕ, Nat.Coprime y W → ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ y) := by
      intro y hcy ℓ hℓq hℓpr hℓy
      exact hℓpr.not_dvd_one (hcy.gcd_eq_one ▸ Nat.dvd_gcd hℓy (hW_covers ℓ hℓq hℓpr))
    rcases hprop_q with ⟨hqx, hq_lt_x⟩ | ⟨hqx2, hq_lt_x2⟩
    · -- Case 1: `q ∣ x` and `q < x`
      obtain ⟨p, ⟨hp_pr, hqp, hxp⟩, _⟩ :=
        (cube_root_semiprime_rail_and_unique_mod3_orientation (y := x) (z := 2) (X := hi + 2)
          hq hq hq3 le_rfl).1
          ⟨by linarith, hcube, hqx, hq_lt_x, hrough_of_cop x hcop_x⟩
      have hrail := cube_root_semiprime_rail_and_unique_mod3_orientation (y := x) (z := 2)
        (X := hi + 2) hq hp_pr hq3 hqp
      have hside : semiprimeRailSideOf q p = .PlusTwo := by
        cases hs : semiprimeRailSideOf q p with
        | PlusTwo => rfl
        | MinusTwo =>
          have h3p2 : 3 ∣ (q * p + 2) := hrail.2.2.2.1.1 hs
          rw [← hxp] at h3p2
          exact False.elim (hnd3_x2 h3p2)
      have hlow : semiprimeRailLower q p = x := by
        unfold semiprimeRailLower; rw [hside]; exact hxp.symm
      have hp_le : p ≤ (hi + 2) / q :=
        (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [mul_comm, ← hxp]; linarith)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp, hp_le⟩, hp_pr, ?_⟩, hlow⟩
      rw [hlow]; exact hxcand
    · -- Case 2: `q ∣ (x + 2)` and `q < x + 2`
      rw [mul_one] at hqx2 hq_lt_x2
      have hcop_x2' : Nat.Coprime (x + 2) W := by simpa [mul_one] using hcop_x2
      obtain ⟨p, ⟨hp_pr, hqp, hx2p⟩, _⟩ :=
        (cube_root_semiprime_rail_and_unique_mod3_orientation (y := x + 2) (z := 2) (X := hi + 2)
          hq hq hq3 le_rfl).1
          ⟨by linarith, hcube, hqx2, hq_lt_x2, hrough_of_cop (x + 2) hcop_x2'⟩
      have hrail := cube_root_semiprime_rail_and_unique_mod3_orientation (y := x + 2) (z := 2)
        (X := hi + 2) hq hp_pr hq3 hqp
      have hside : semiprimeRailSideOf q p = .MinusTwo := by
        cases hs : semiprimeRailSideOf q p with
        | MinusTwo => rfl
        | PlusTwo =>
          have h3m2 : 3 ∣ (q * p - 2) := hrail.2.2.2.1.2 hs
          have hsub : q * p - 2 = x := by rw [← hx2p]; exact Nat.add_sub_cancel x 2
          rw [hsub] at h3m2
          exact False.elim (hnd3_x h3m2)
      have hlow : semiprimeRailLower q p = x := by
        unfold semiprimeRailLower; rw [hside]; rw [← hx2p]; exact Nat.add_sub_cancel x 2
      have hp_le : p ≤ (hi + 2) / q :=
        (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [mul_comm, ← hx2p]; linarith)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp, hp_le⟩, hp_pr, ?_⟩, hlow⟩
      rw [hlow]; exact hxcand

-- ============================================================================
-- SECTION 3: KORIAL-3 CUBE-ROOT OMEGA-SHELL PARTITION (Ω ∈ {2, 3, 4}) ON [q^2, q^3)
-- ============================================================================

/-- `q`-rough semiprime `m = p₁ * p₂` with `q ≤ p₁ ≤ p₂` prime (`Ω = 2`). -/
def IsRoughSemiprime (q m : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ q ≤ p₁ ∧ p₁ ≤ p₂ ∧ m = p₁ * p₂

/-- Generalized `2h`-shift cube-root rough center `n` in `[q^2, q^3)` (`n - h ≥ 2`, `n + h < q^3`,
    and both `n - h`, `n + h` clear every prime `< q`). -/
def IsCubeRootRoughCenter (h q n : ℕ) : Prop :=
  h + 2 ≤ n ∧ n + h < q ^ 3 ∧
  ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ (n - h)) ∧ ¬ (ℓ ∣ (n + h))

/-- Every `q`-rough integer `2 ≤ z < q^3` is strictly EITHER prime (`Ω = 1`) OR a `q`-rough
    semiprime (`Ω = 2`), and never both! -/
theorem cubeRoot_rough_prime_xor_semiprime {q z : ℕ}
    (hz2 : 2 ≤ z) (hz3 : z < q ^ 3)
    (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ z)) :
    (Nat.Prime z ∨ IsRoughSemiprime q z) ∧ ¬ (Nat.Prime z ∧ IsRoughSemiprime q z) := by
  refine ⟨?_, ?_⟩
  · by_cases hzp : Nat.Prime z
    · exact Or.inl hzp
    · right
      set q₁ := z.minFac
      have hq1_pr : Nat.Prime q₁ := Nat.minFac_prime (by linarith)
      have hq1_dvd : q₁ ∣ z := Nat.minFac_dvd z
      have hq1_ge : q ≤ q₁ := by
        by_contra hlt
        exact hrough q₁ (Nat.lt_of_not_ge hlt) hq1_pr hq1_dvd
      set q₂ := z / q₁
      have hz_eq : z = q₁ * q₂ := (Nat.mul_div_cancel' hq1_dvd).symm
      have hq1_sq : q₁ * q₁ ≤ z := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hzp
      have hq1_le_q2 : q₁ ≤ q₂ := by nlinarith
      have hq2_pr : Nat.Prime q₂ := by
        by_contra hnq2
        have hq2_min_ge : q ≤ q₂.minFac := by
          by_contra hlt
          exact hrough q₂.minFac (Nat.lt_of_not_ge hlt) (Nat.minFac_prime (by nlinarith [hq1_pr.two_le]))
            (dvd_trans (Nat.minFac_dvd q₂) ⟨q₁, by rw [mul_comm]; exact hz_eq⟩)
        have hsq2 : q₂.minFac ^ 2 ≤ q₂ := Nat.minFac_sq_le_self (by nlinarith [hq1_pr.two_le]) hnq2
        have hq3_le : q ^ 3 ≤ z := by
          calc q ^ 3 = q * q ^ 2 := by ring
            _ ≤ q₁ * q₂.minFac ^ 2 := Nat.mul_le_mul hq1_ge (Nat.pow_le_pow_left hq2_min_ge 2)
            _ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hsq2
            _ = z := hz_eq.symm
        linarith
      exact ⟨q₁, q₂, hq1_pr, hq2_pr, hq1_ge, hq1_le_q2, hz_eq⟩
  · rintro ⟨hzp, p₁, p₂, hp1, hp2, _, _, hmul⟩
    rw [hmul] at hzp
    rcases (Nat.dvd_prime hzp).mp ⟨p₂, rfl⟩ with h1 | hself
    · linarith [hp1.two_le]
    · have : p₁ * 1 = p₁ * p₂ := by rw [mul_one]; exact hself
      have hp2_1 : 1 = p₂ := Nat.mul_left_cancel hp1.pos this
      linarith [hp2.two_le]

/-- **`R2.4`:** Generalized `2h`-Shift Korial-3 Cube-Root `Ω`-Shell Exact Tripartition (`Ω ∈ {2, 3, 4}`):
    on ANY finite set `S` of cube-root rough centers (`n + h < q^3`, clearing primes `< q`):
    1. `Tw(Ω=2) + Chen(Ω=3) + Jb(Ω=4) = S.card` (zero `Ω ≥ 5` leaks!);
    2. `Chen + 2 * Jb = Tm + Tp` and `Tw + Tm + Tp = S.card + Jb`;
    3. Exact bilateral quadratic covariance identity `|S| * Tw = (|S| - Tm)(|S| - Tp) + (|S| * Jb - Tm * Tp)`;
    4. Pure linear Buchstab margin `Tm + Tp < |S| → Tw.Nonempty` (works even without `Jb`!). -/
theorem korial3_cubeRoot_rough_tripartition_and_margins
    {h q : ℕ} (S : Finset ℕ) (hS : ∀ n ∈ S, IsCubeRootRoughCenter h q n) :
    let Tw := S.filter (fun n => Nat.Prime (n - h) ∧ Nat.Prime (n + h))
    let Chen := S.filter (fun n =>
      (Nat.Prime (n - h) ∧ IsRoughSemiprime q (n + h)) ∨
      (IsRoughSemiprime q (n - h) ∧ Nat.Prime (n + h)))
    let Jb := S.filter (fun n => IsRoughSemiprime q (n - h) ∧ IsRoughSemiprime q (n + h))
    let Tm := S.filter (fun n => IsRoughSemiprime q (n - h))
    let Tp := S.filter (fun n => IsRoughSemiprime q (n + h))
    Tw.card + Chen.card + Jb.card = S.card ∧
    Chen.card + 2 * Jb.card = Tm.card + Tp.card ∧
    Tw.card + Tm.card + Tp.card = S.card + Jb.card ∧
    (S.card : ℤ) * (Tw.card : ℤ) =
      ((S.card - Tm.card : ℕ) : ℤ) * ((S.card - Tp.card : ℕ) : ℤ) +
        bilateralCovarianceInt S.card Tm.card Tp.card Jb.card ∧
    (Tm.card + Tp.card < S.card → 1 ≤ Tw.card ∧ Tw.Nonempty) ∧
    (0 < S.card →
      -(((S.card - Tm.card : ℕ) : ℤ) * ((S.card - Tp.card : ℕ) : ℤ)) <
        bilateralCovarianceInt S.card Tm.card Tp.card Jb.card →
      1 ≤ Tw.card ∧ Tw.Nonempty) := by
  dsimp only
  set hitM : ℕ → Prop := fun n => IsRoughSemiprime q (n - h)
  set hitP : ℕ → Prop := fun n => IsRoughSemiprime q (n + h)
  have hxor_m : ∀ n ∈ S, (Nat.Prime (n - h) ↔ ¬ hitM n) := by
    intro n hn
    obtain ⟨hn2, hn3, hrough⟩ := hS n hn
    have hsub2 : 2 ≤ n - h := by linarith [Nat.sub_add_cancel (show h ≤ n by linarith)]
    have hsub3 : n - h < q ^ 3 := by linarith [Nat.sub_le n h]
    have hx := cubeRoot_rough_prime_xor_semiprime hsub2 hsub3 (fun ℓ hℓ hp => (hrough ℓ hℓ hp).1)
    exact ⟨fun hp hm => hx.2 ⟨hp, hm⟩, fun hnm => hx.1.resolve_right hnm⟩
  have hxor_p : ∀ n ∈ S, (Nat.Prime (n + h) ↔ ¬ hitP n) := by
    intro n hn
    obtain ⟨hn2, hn3, hrough⟩ := hS n hn
    have hx := cubeRoot_rough_prime_xor_semiprime (by linarith) hn3 (fun ℓ hℓ hp => (hrough ℓ hℓ hp).2)
    exact ⟨fun hp hm => hx.2 ⟨hp, hm⟩, fun hnm => hx.1.resolve_right hnm⟩
  have hTw_eq : S.filter (fun n => Nat.Prime (n - h) ∧ Nat.Prime (n + h)) =
      S.filter (fun n => ¬ hitM n ∧ ¬ hitP n) :=
    Finset.filter_congr fun n hn => and_congr (hxor_m n hn) (hxor_p n hn)
  have hChen_eq : S.filter (fun n =>
        (Nat.Prime (n - h) ∧ IsRoughSemiprime q (n + h)) ∨
        (IsRoughSemiprime q (n - h) ∧ Nat.Prime (n + h))) =
      S.filter (fun n => (¬ hitM n ∧ hitP n) ∨ (hitM n ∧ ¬ hitP n)) :=
    Finset.filter_congr fun n hn =>
      or_congr (and_congr_left fun _ => hxor_m n hn) (and_congr_right fun _ => hxor_p n hn)
  have hbase := bilateral_m64_conservation_and_quadratic_covariance S hitM hitP
  have hdisj_TC : Disjoint (S.filter (fun n => ¬ hitM n ∧ ¬ hitP n))
      (S.filter (fun n => (¬ hitM n ∧ hitP n) ∨ (hitM n ∧ ¬ hitP n))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by tauto
  have hdisj_TJ : Disjoint (S.filter (fun n => ¬ hitM n ∧ ¬ hitP n))
      (S.filter (fun n => hitM n ∧ hitP n)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by tauto
  have hdisj_CJ : Disjoint (S.filter (fun n => (¬ hitM n ∧ hitP n) ∨ (hitM n ∧ ¬ hitP n)))
      (S.filter (fun n => hitM n ∧ hitP n)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by tauto
  have hunion_TCJ :
      (S.filter (fun n => ¬ hitM n ∧ ¬ hitP n)) ∪
      (S.filter (fun n => (¬ hitM n ∧ hitP n) ∨ (hitM n ∧ ¬ hitP n))) ∪
      (S.filter (fun n => hitM n ∧ hitP n)) = S := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have htri : (S.filter (fun n => ¬ hitM n ∧ ¬ hitP n)).card +
      (S.filter (fun n => (¬ hitM n ∧ hitP n) ∨ (hitM n ∧ ¬ hitP n))).card +
      (S.filter (fun n => hitM n ∧ hitP n)).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_TC,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_TJ, hdisj_CJ⟩),
      hunion_TCJ]
  have hm64 := hbase.2.2.1
  rw [hTw_eq, hChen_eq]
  refine ⟨htri, by linarith, hm64, hbase.2.2.2.1, ?_, hbase.2.2.2.2.1⟩
  intro hlin
  have hpos : 1 ≤ (S.filter (fun n => ¬ hitM n ∧ ¬ hitP n)).card := by linarith
  exact ⟨hpos, Finset.card_pos.mp hpos⟩

-- ============================================================================
-- SECTION 4: FOLDED T5 RECURRENCE, 0-OMEGA STEP93 PHASE ENERGY & DYADIC SUMS
-- ============================================================================

/-- Iterated multi-prime cofactor survivor set along a list `L` of earlier prime moduli. -/
def foldT5Survivors (q : ℕ) : List ℕ → Finset ℕ → Finset ℕ
  | [], C0 => C0
  | ℓ :: rest, C0 => foldT5Survivors q rest (cofactorMaskSurvivorSet q ℓ C0)

/-- Product of denominators `B_L = ∏_{ℓ ∈ L} (ℓ - 1)`. -/
def foldT5Denom : List ℕ → ℕ
  | [] => 1
  | ℓ :: rest => (ℓ - 1) * foldT5Denom rest

/-- Product of numerators `A_L = ∏_{ℓ ∈ L} (ℓ - 2)`. -/
def foldT5Numer : List ℕ → ℕ
  | [] => 1
  | ℓ :: rest => (ℓ - 2) * foldT5Numer rest

/-- Exact telescoping weighted sum of local `T5` discrepancies along `L`:
    `E(L; C0) = B_L * |C_L| - A_L * |C0|`. -/
def foldT5WeightedLocalSum (q : ℕ) : List ℕ → Finset ℕ → ℤ
  | [], _ => 0
  | ℓ :: rest, C0 =>
      ((foldT5Numer rest : ℕ) : ℤ) *
        t5LocalDiscrepancyInt ℓ C0.card (cofactorMaskForbiddenSet q ℓ C0).card +
      ((ℓ - 1 : ℕ) : ℤ) * foldT5WeightedLocalSum q rest (cofactorMaskSurvivorSet q ℓ C0)

/-- **`R2.5`:** Exact Folded Multi-Prime `T5` Cumulative Discrepancy Expansion along ANY list `L`
    of moduli `ℓ ≥ 2`: `B_L * |C_L| - A_L * |C0| = foldT5WeightedLocalSum q L C0`! -/
theorem folded_multiPrime_t5_cumulative_expansion (q : ℕ) :
    ∀ (L : List ℕ) (C0 : Finset ℕ), (∀ ℓ ∈ L, 2 ≤ ℓ) →
      t5CumulativeDiscrepancyInt (foldT5Denom L) (foldT5Survivors q L C0).card
        (foldT5Numer L) C0.card = foldT5WeightedLocalSum q L C0
  | [], C0, _ => by
      unfold t5CumulativeDiscrepancyInt foldT5Denom foldT5Numer foldT5Survivors foldT5WeightedLocalSum
      simp
  | ℓ :: rest, C0, hL => by
      have hℓ2 : 2 ≤ ℓ := hL ℓ List.mem_cons_self
      have hrest : ∀ r ∈ rest, 2 ≤ r := fun r hr => hL r (List.mem_cons_of_mem ℓ hr)
      set C1 := cofactorMaskSurvivorSet q ℓ C0
      have hstep := cofactorMask_finset_partition_and_local_J q ℓ C0 hℓ2
      have ih := folded_multiPrime_t5_cumulative_expansion q rest C1 hrest
      unfold t5CumulativeDiscrepancyInt foldT5Denom foldT5Numer foldT5Survivors foldT5WeightedLocalSum
      unfold t5CumulativeDiscrepancyInt at ih
      dsimp only at hstep ih ⊢
      push_cast
      have hloc : ((ℓ - 1 : ℕ) : ℤ) * (C1.card : ℤ) - ((ℓ - 2 : ℕ) : ℤ) * (C0.card : ℤ) =
          t5LocalDiscrepancyInt ℓ C0.card (cofactorMaskForbiddenSet q ℓ C0).card := hstep.2
      linear_combination ((ℓ - 1 : ℕ) : ℤ) * ih + ((foldT5Numer rest : ℕ) : ℤ) * hloc

/-- Pure-`ℤ` residue phase discrepancy `J_r = C_m - m * M_r` (`Step93`, generalizes `t5LocalDiscrepancyInt`). -/
def phaseResidueDiscrepancyInt (m C_m M_r : ℕ) : ℤ :=
  (C_m : ℤ) - (m : ℤ) * (M_r : ℤ)

/-- Pure-`ℤ` `Step93` Phase Energy `E = ∑_{r ∈ S} J_r^2`. -/
def phaseEnergyInt {α : Type*} (S : Finset α) (m C_m : ℕ) (M : α → ℕ) : ℤ :=
  ∑ r ∈ S, (phaseResidueDiscrepancyInt m C_m (M r)) ^ 2

/-- **`R2.6`:** Pure `0`-`omega` Port of `Step93` Zero-Mean Phase Balance (`∑ J_r = 0`),
    Exact Phase-Energy Identity (`E = m^2 ∑ M_r^2 - m C_m^2`), Non-Negativity, Cauchy-Schwarz
    Occupancy Floor, and Exact Zero-Energy Uniformity Characterization! -/
theorem step93_zero_mean_phase_balance_and_phase_energy_identity
    {α : Type*} (S : Finset α) (M : α → ℕ) :
    let m := S.card
    let C_m := ∑ r ∈ S, M r
    (∑ r ∈ S, phaseResidueDiscrepancyInt m C_m (M r)) = 0 ∧
    phaseEnergyInt S m C_m M =
      ((m : ℤ) ^ 2) * (∑ r ∈ S, (M r : ℤ) ^ 2) - (m : ℤ) * ((C_m : ℤ) ^ 2) ∧
    0 ≤ phaseEnergyInt S m C_m M ∧
    (0 < m → (C_m : ℤ) ^ 2 ≤ (m : ℤ) * (∑ r ∈ S, (M r : ℤ) ^ 2)) ∧
    (phaseEnergyInt S m C_m M = 0 ↔ ∀ r ∈ S, m * M r = C_m) := by
  dsimp only
  set m := S.card
  set C_m := ∑ r ∈ S, M r
  have hsumM_Z : (∑ r ∈ S, (M r : ℤ)) = (C_m : ℤ) := by
    dsimp [C_m]; push_cast; rfl
  have hzero_mean : (∑ r ∈ S, phaseResidueDiscrepancyInt m C_m (M r)) = 0 := by
    unfold phaseResidueDiscrepancyInt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsumM_Z]
    ring
  have henergy : phaseEnergyInt S m C_m M =
      ((m : ℤ) ^ 2) * (∑ r ∈ S, (M r : ℤ) ^ 2) - (m : ℤ) * ((C_m : ℤ) ^ 2) := by
    unfold phaseEnergyInt phaseResidueDiscrepancyInt
    have hexp : ∀ r ∈ S, ((C_m : ℤ) - (m : ℤ) * (M r : ℤ)) ^ 2 =
        (C_m : ℤ) ^ 2 - (2 * (m : ℤ) * (C_m : ℤ)) * (M r : ℤ) +
          ((m : ℤ) ^ 2) * ((M r : ℤ) ^ 2) := fun r _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsumM_Z]
    ring
  have hnn : 0 ≤ phaseEnergyInt S m C_m M :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcs : 0 < m → (C_m : ℤ) ^ 2 ≤ (m : ℤ) * (∑ r ∈ S, (M r : ℤ) ^ 2) := by
    intro hmpos
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
    have hdiff : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) * (∑ r ∈ S, (M r : ℤ) ^ 2) - (C_m : ℤ) ^ 2) := by
      have : (m : ℤ) * ((m : ℤ) * (∑ r ∈ S, (M r : ℤ) ^ 2) - (C_m : ℤ) ^ 2) =
          phaseEnergyInt S m C_m M := by rw [henergy]; ring
      linarith
    have hnonneg : (0 : ℤ) ≤ (m : ℤ) * (∑ r ∈ S, (M r : ℤ) ^ 2) - (C_m : ℤ) ^ 2 :=
      nonneg_of_mul_nonneg_right hdiff hmZ
    linarith
  have hzero_iff : phaseEnergyInt S m C_m M = 0 ↔ ∀ r ∈ S, m * M r = C_m := by
    unfold phaseEnergyInt phaseResidueDiscrepancyInt
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg _)]
    constructor
    · intro h r hr
      have hsq0 : ((C_m : ℤ) - (m : ℤ) * (M r : ℤ)) = 0 := sq_eq_zero_iff.mp (h r hr)
      have hz : ((m * M r : ℕ) : ℤ) = (C_m : ℤ) := by push_cast; linarith
      exact Nat.cast_injective hz
    · intro h r hr
      have hz : ((m * M r : ℕ) : ℤ) = (C_m : ℤ) := by exact_mod_cast h r hr
      push_cast at hz
      have : (C_m : ℤ) - (m : ℤ) * (M r : ℤ) = 0 := by linarith
      rw [this]; ring
  exact ⟨hzero_mean, henergy, hnn, hcs, hzero_iff⟩

/-- **`R2.7`:** Dyadic-Block Aggregate `T5` Cancellation Conservation & Pure-`ℤ` Cauchy-Schwarz
    Energy Bound: summing `t5LocalDiscrepancyInt ℓ` across a dyadic stage block `Q : Finset α`
    replaces falsified pointwise `R3` uniform ceilings by exact block-summed cancellation
    `(∑ J)^2 ≤ |Q| * ∑ J^2`! -/
theorem dyadic_block_t5_cancellation_and_energy_cauchy_schwarz
    {α : Type*} (Q : Finset α) (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ)
    (C_before C_after M_ℓ : α → ℕ)
    (hmask : ∀ q ∈ Q, C_after q + M_ℓ q = C_before q)
    (J : α → ℤ) :
    (∑ q ∈ Q, ((ℓ - 1 : ℕ) : ℤ) * (C_after q : ℤ)) -
      (∑ q ∈ Q, ((ℓ - 2 : ℕ) : ℤ) * (C_before q : ℤ)) =
      ∑ q ∈ Q, t5LocalDiscrepancyInt ℓ (C_before q) (M_ℓ q) ∧
    (∑ q ∈ Q, J q) ^ 2 ≤ (Q.card : ℤ) * (∑ q ∈ Q, (J q) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact (t5_signed_local_cumulative_and_flicker_decomposition
      (B_old := 0) (A_old := 0) (C_0 := 0) (S_q := 0) (q := 0) (R_q := 0) (C_q := 0)
      (hmask q hq) hℓ2).1
  · -- Pure-ℤ Cauchy-Schwarz via `0 ≤ ∑_{a ∈ Q} ∑_{b ∈ Q} (J a - J b)^2`
    have hdbl_nn : (0 : ℤ) ≤ ∑ a ∈ Q, ∑ b ∈ Q, (J a - J b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hdbl_eq : (∑ a ∈ Q, ∑ b ∈ Q, (J a - J b) ^ 2) =
        2 * ((Q.card : ℤ) * (∑ a ∈ Q, (J a) ^ 2) - (∑ a ∈ Q, J a) ^ 2) := by
      have hinner : ∀ a ∈ Q, (∑ b ∈ Q, (J a - J b) ^ 2) =
          (Q.card : ℤ) * (J a) ^ 2 - 2 * J a * (∑ b ∈ Q, J b) + (∑ b ∈ Q, (J b) ^ 2) := by
        intro a _
        have hterm : ∀ b ∈ Q, (J a - J b) ^ 2 = (J a) ^ 2 - (2 * J a) * J b + (J b) ^ 2 :=
          fun b _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : (∑ a ∈ Q, 2 * J a * (∑ b ∈ Q, J b)) = 2 * (∑ a ∈ Q, J a) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]; ring
    linarith

end

#print axioms pairLeastProperOwner_spec_and_prime_self_rescue
#print axioms polignac_failed_firstOwner_disjoint_partition
#print axioms twin_failed_firstOwner_disjoint_partition
#print axioms cube_root_firstOwnerFiber_card_bij_semiprime_rail
#print axioms cubeRoot_rough_prime_xor_semiprime
#print axioms korial3_cubeRoot_rough_tripartition_and_margins
#print axioms folded_multiPrime_t5_cumulative_expansion
#print axioms step93_zero_mean_phase_balance_and_phase_energy_identity
#print axioms dyadic_block_t5_cancellation_and_energy_cauchy_schwarz

end ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
