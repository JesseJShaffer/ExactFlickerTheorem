module

public import NativeFlickerWaveTurnover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge

/-- Across a next-prime-length run on one old unit lane, every proper
shadow source is released before it can strike another copy. -/
theorem native_q_run_proper_shadow_disjoint (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset) :
    Set.Pairwise (↑(Finset.range (genPrimeAt (n + 1))) : Set ℕ)
      (fun i j => Disjoint
        (nativeProperShadowSources ((generatedStage n).primorial * (t + i) + r))
        (nativeProperShadowSources ((generatedStage n).primorial * (t + j) + r))) := by
  intro i hi j hj hij
  have hiq : i < genPrimeAt (n + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hjq : j < genPrimeAt (n + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact (native_full_source_sets_disjoint_before_reset n t r i j ht hr hij' hjq).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · exact ((native_full_source_sets_disjoint_before_reset n t r j i ht hr hji' hiq).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)).symm

/-- The complete raw Shadow Band multiplicity is a distinct-source count
across one physical q-subwave, not a sum of repeatedly held shadow bits. -/
theorem native_q_run_shadow_multiplicity_conservation (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset) :
    ((Finset.range (genPrimeAt (n + 1))).biUnion (fun i =>
      nativeProperShadowSources ((generatedStage n).primorial * (t + i) + r))).card =
      ∑ i ∈ Finset.range (genPrimeAt (n + 1)),
        shadowMMinus ((generatedStage n).primorial * (t + i) + r)
          ((generatedStage n).primorial * (t + i) + r) := by
  rw [Finset.card_biUnion (fun i hi j hj hij =>
    native_q_run_proper_shadow_disjoint n t r ht hr
      (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij)]
  apply Finset.sum_congr rfl
  intro i hi
  have hW2 : 2 ≤ (generatedStage n).primorial := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hx : 1 ≤ (generatedStage n).primorial * (t + i) + r := by
    have hti : 1 ≤ t + i := by nlinarith
    have hmul := Nat.le_mul_of_pos_right (generatedStage n).primorial hti
    exact (by norm_num : 1 ≤ 2).trans (hW2.trans (hmul.trans (Nat.le_add_right _ _)))
  exact (native_shadow_multiplicity_eq_full_profile _ hx).symm

/-- Before old wave W, every proper source of a unit-lane copy lies in
the same physical square-frontier Wave-0 bank. -/
theorem native_early_all_shadow_sources_in_square_bank (n t r i p : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hi : i < genPrimeAt (n + 1))
    (hp : p ∈ nativeProperShadowSources
      ((generatedStage n).primorial * (t + i) + r)) :
    p ∈ nativeEarlySquareOwnerBank n t r := by
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let x := W * (t + i) + r
  have hW2 : 2 ≤ W := by
    change 2 ≤ (generatedStage n).primorial
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hrW : r < W := by
    have hraw := (generatedStage_invariant n).2.2.2.1
    rw [hraw] at hr
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    simpa only [W, (generatedStage_invariant n).2.2.1] using h
  have hx2 : 2 ≤ x := by
    have hti : 1 ≤ t + i := by nlinarith
    exact hW2.trans ((Nat.le_mul_of_pos_right W hti).trans (Nat.le_add_right _ _))
  obtain ⟨hsource, hsq⟩ := Finset.mem_filter.mp hp
  have hprimeDvd :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
      ((by norm_num : 1 ≤ 2).trans hx2)).mp hsource
  have hqle : q ≤ p :=
    (native_stage_unit_composite_owner_ge_next n (t + i) r hr hx2).trans
      (Nat.minFac_le_of_dvd hprimeDvd.1.two_le hprimeDvd.2)
  have htiW : t + i < W := by nlinarith [hpre]
  have hm : W * (t + i + 1) ≤ W * W :=
    Nat.mul_le_mul_left W (by nlinarith)
  have hxW : x < W * W := by dsimp [x]; nlinarith [hm]
  have hpW : p < W := by nlinarith [hsq]
  have hlast : t + i ≤ t + q - 1 := by
    have htq : 1 ≤ t + q := by nlinarith
    have hsub := Nat.sub_add_cancel htq
    nlinarith
  have hxH : x ≤ W * (t + q - 1) + r := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left W hlast) r
  exact Finset.mem_filter.mpr ⟨
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqle, hpW⟩, hprimeDvd.1⟩,
    hsq.trans hxH⟩

/-- Every raw shadow collision consumes one extra distinct bank source.
This sharpens the one-owner-per-dead-copy bound on the same physical q-run. -/
theorem native_early_shadow_collision_capacity (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdead : ∀ i : ℕ, i < genPrimeAt (n + 1) →
      ¬ Nat.Prime ((generatedStage n).primorial * (t + i) + r)) :
    genPrimeAt (n + 1) +
      ∑ i ∈ Finset.range (genPrimeAt (n + 1)),
        shadowExcess (shadowMMinus
          ((generatedStage n).primorial * (t + i) + r)
          ((generatedStage n).primorial * (t + i) + r)) ≤
      (nativeEarlySquareOwnerBank n t r).card := by
  let q := genPrimeAt (n + 1)
  let W := (generatedStage n).primorial
  let U := (Finset.range q).biUnion (fun i =>
    nativeProperShadowSources (W * (t + i) + r))
  have hsub : U ⊆ nativeEarlySquareOwnerBank n t r := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    exact native_early_all_shadow_sources_in_square_bank n t r i p ht hr hpre
      (Finset.mem_range.mp hi) hpi
  have hMpos : ∀ i ∈ Finset.range q,
      1 ≤ shadowMMinus (W * (t + i) + r) (W * (t + i) + r) := by
    intro i hi
    have hW2 : 2 ≤ W := by
      change 2 ≤ (generatedStage n).primorial
      rw [(generatedStage_invariant n).2.2.1]
      exact genPrimorial_two_le n
    have hx2 : 2 ≤ W * (t + i) + r := by
      have hti : 1 ≤ t + i := by nlinarith
      exact hW2.trans ((Nat.le_mul_of_pos_right W hti).trans (Nat.le_add_right _ _))
    have hne : shadowMMinus (W * (t + i) + r) (W * (t + i) + r) ≠ 0 := by
      intro hz
      exact hdead i (Finset.mem_range.mp hi)
        ((shadowMMinus_eq_zero_iff_prime hx2 le_rfl).mp hz)
    exact Nat.pos_of_ne_zero hne
  have hsum : q +
      ∑ i ∈ Finset.range q,
        shadowExcess (shadowMMinus (W * (t + i) + r) (W * (t + i) + r)) =
      ∑ i ∈ Finset.range q,
        shadowMMinus (W * (t + i) + r) (W * (t + i) + r) := by
    calc
      q + ∑ i ∈ Finset.range q,
          shadowExcess (shadowMMinus (W * (t + i) + r) (W * (t + i) + r)) =
        (∑ _i ∈ Finset.range q, (1 : ℕ)) +
          ∑ i ∈ Finset.range q,
            shadowExcess (shadowMMinus (W * (t + i) + r) (W * (t + i) + r)) := by simp
      _ = ∑ i ∈ Finset.range q,
          (1 + shadowExcess (shadowMMinus (W * (t + i) + r) (W * (t + i) + r))) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range q,
          shadowMMinus (W * (t + i) + r) (W * (t + i) + r) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := hMpos i hi
        unfold shadowExcess
        exact Nat.add_sub_of_le h
  calc
    q + ∑ i ∈ Finset.range q,
        shadowExcess (shadowMMinus (W * (t + i) + r) (W * (t + i) + r)) =
      ∑ i ∈ Finset.range q,
        shadowMMinus (W * (t + i) + r) (W * (t + i) + r) := hsum
    _ = U.card := (native_q_run_shadow_multiplicity_conservation n t r ht hr).symm
    _ ≤ (nativeEarlySquareOwnerBank n t r).card := Finset.card_le_card hsub

/-- A collision-aware strict bank deficit certifies a prime on the physical
q-copy lane. The collision term is read from the full Shadow Band profile. -/
theorem native_early_q_run_survives_of_shadow_collision (n t r : ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hpre : t + genPrimeAt (n + 1) ≤ (generatedStage n).primorial)
    (hdef : (nativeEarlySquareOwnerBank n t r).card <
      genPrimeAt (n + 1) +
        ∑ i ∈ Finset.range (genPrimeAt (n + 1)),
          shadowExcess (shadowMMinus
            ((generatedStage n).primorial * (t + i) + r)
            ((generatedStage n).primorial * (t + i) + r))) :
    ∃ i : ℕ, i < genPrimeAt (n + 1) ∧
      Nat.Prime ((generatedStage n).primorial * (t + i) + r) := by
  by_contra hno
  push Not at hno
  have hcap := native_early_shadow_collision_capacity n t r ht hr hpre hno
  exact Nat.not_lt_of_ge hcap hdef

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
