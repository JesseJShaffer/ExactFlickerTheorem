module

public import Goldbach.Research.LocalPrimeGap
public import Goldbach.Research.WaveActivation

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CubicSpecies

@[expose] public section

open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open FlickerWaveform.ExactSpeciesBridge (exactSpeciesOf_eq_PA_iff_prime)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (buildFTDMLocalWindowSet)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

/-- Lower coordinates of the unordered paired carrier. The diagonal is included once. -/
def cubicRoughLowerEndpoints (M z : ℕ) : Finset ℕ :=
  (Finset.Icc (z + 1) M).filter (fun p => z < p.minFac ∧ z < (2 * M - p).minFac)

/-- A cell of the paired Exact Species matrix indexed by the lower coordinate. -/
def cubicSpeciesCell (M z : ℕ) (lo hi : ExactSpecies14) : Finset ℕ :=
  (cubicRoughLowerEndpoints M z).filter
    (fun p => exactSpeciesOf p = lo ∧ exactSpeciesOf (2 * M - p) = hi)

def cubicCompositeSpecies (n : ℕ) : Prop :=
  exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .P_B

instance (n : ℕ) : Decidable (cubicCompositeSpecies n) := by
  unfold cubicCompositeSpecies
  infer_instance

def cubicLowerComposites (M z : ℕ) : Finset ℕ :=
  (cubicRoughLowerEndpoints M z).filter cubicCompositeSpecies

def cubicUpperComposites (M z : ℕ) : Finset ℕ :=
  (cubicRoughLowerEndpoints M z).filter (fun p => cubicCompositeSpecies (2 * M - p))

theorem cubicRoughLowerEndpoints_exactSpecies_cases {M z p : ℕ}
    (hz : 2 ≤ z) (hcube : 2 * M < (z + 1) ^ 3) (hp : p ∈ cubicRoughLowerEndpoints M z) :
    let lowSpecies := fun n => exactSpeciesOf n = .P_A ∨ cubicCompositeSpecies n
    lowSpecies p ∧ lowSpecies (2 * M - p) := by
  dsimp only
  obtain ⟨hpRange, hpRough, huRough⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpRange
  have hsum : (2 * M - p) + p = 2 * M := Nat.sub_add_cancel (by linarith)
  let base := (buildFTDMLocalWindowSet 1 2 (2 * M) le_rfl).toScopedCarrier le_rfl
  let rough := base.filterBy (fun s => Nat.ble (z + 1) s.n.minFac)
  have mem_rough (n : ℕ) :
      n ∈ rough.carrier ↔ (2 ≤ n ∧ n ≤ 2 * M) ∧ z < n.minFac := by
    change n ∈ (Finset.Icc 2 (2 * M)).filter (fun n => Nat.ble (z + 1) n.minFac) ↔ _
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.ble_eq]
    rfl
  have hsub : ∀ n ∈ rough.carrier, z + 1 ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧
      n < (z + 1) ^ 3 := by
    intro n hn
    obtain ⟨⟨_, hhi⟩, hrough⟩ := (mem_rough n).mp hn
    exact ⟨Nat.succ_le_of_lt hrough, hhi.trans_lt hcube⟩
  have lowSpecies (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 2 * M) (hr : z < n.minFac) :
      exactSpeciesOf n = .P_A ∨ cubicCompositeSpecies n := by
    rcases LocalPrimeGap.scopedCarrier_subCubic_exactSpecies_cases rough (by linarith) hsub
        ((mem_rough n).mpr ⟨⟨hlo, hhi⟩, hr⟩) with hpa | hpb | hsq
    · exact Or.inl hpa
    · exact Or.inr (Or.inr hpb)
    · exact Or.inr (Or.inl hsq)
  exact ⟨lowSpecies p (by linarith) (by linarith) hpRough,
    lowSpecies (2 * M - p) (by linarith) (Nat.sub_le _ _) huRough⟩

/-- Distinct paired slots where a square pulse with source dividing the target
    forces a composite on both sides. The prime-self endpoints are excluded. -/
def resonantSquareCredits (M z : ℕ) : Finset ℕ :=
  (cubicRoughLowerEndpoints M z).filter fun p =>
    ∃ q ∈ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset (2 * M).sqrt,
      q ∣ 2 * M ∧ q < p ∧ (q ^ 2 ∣ p ∨ q ^ 2 ∣ (2 * M - p))

theorem resonantSquareCredits_subset_overlap {M z : ℕ}
    (hz : 2 ≤ z) (hcube : 2 * M < (z + 1) ^ 3) :
    resonantSquareCredits M z ⊆ cubicLowerComposites M z ∩ cubicUpperComposites M z := by
  intro p hp
  obtain ⟨hT, q, hq, hE, hqp, hstrike⟩ := Finset.mem_filter.mp hp
  have hprime := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hq).2
  have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1).2
  have hpe : p ≤ 2 * M := by linarith
  have hsum := Nat.sub_add_cancel hpe
  have hqpow : q ∣ q ^ 2 := by rw [sq]; exact dvd_mul_right _ _
  have hboth : q ∣ p ∧ q ∣ 2 * M - p := by
    rcases hstrike with h | h
    · have hd := hqpow.trans h
      exact ⟨hd, Nat.dvd_sub hE hd⟩
    · have hd := hqpow.trans h
      exact ⟨(Nat.sub_sub_self hpe) ▸ Nat.dvd_sub hE hd, hd⟩
  have blocked (n : ℕ) (hlt : q < n) (hd : q ∣ n) : exactSpeciesOf n ≠ .P_A := by
    intro hpa
    have hpr := (exactSpeciesOf_eq_PA_iff_prime (by linarith [hprime.two_le])).mp hpa
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hprime hpr).mp hd)
  have split := cubicRoughLowerEndpoints_exactSpecies_cases hz hcube hT
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hT, split.1.resolve_left (blocked p hqp hboth.1)⟩,
    Finset.mem_filter.mpr ⟨hT, split.2.resolve_left (blocked _ (by linarith) hboth.2)⟩⟩

/-- Subtraction-free form of `PP = T - (C_L + C_U) + CC` in signed arithmetic. -/
theorem cubicSpecies_conservation {M z : ℕ} (hz : 2 ≤ z) (hcube : 2 * M < (z + 1) ^ 3) :
    let T := cubicRoughLowerEndpoints M z
    let C_L := cubicLowerComposites M z
    let C_U := cubicUpperComposites M z
    (cubicSpeciesCell M z .P_A .P_A).card + C_L.card + C_U.card =
      T.card + (C_L ∩ C_U).card := by
  dsimp only
  let T := cubicRoughLowerEndpoints M z
  let C_L := cubicLowerComposites M z
  let C_U := cubicUpperComposites M z
  have hL : C_L ⊆ T := Finset.filter_subset _ _
  have hU : C_U ⊆ T := Finset.filter_subset _ _
  have union_sub : C_L ∪ C_U ⊆ T := Finset.union_subset hL hU
  have pair_eq : cubicSpeciesCell M z .P_A .P_A = T \ (C_L ∪ C_U) := by
    ext p
    change p ∈ T.filter (fun x => exactSpeciesOf x = .P_A ∧ exactSpeciesOf (2 * M - x) = .P_A) ↔
      p ∈ T \ (C_L ∪ C_U)
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun hp => ?_
    have split := cubicRoughLowerEndpoints_exactSpecies_cases hz hcube hp
    dsimp only at split
    change (exactSpeciesOf p = .P_A ∧ exactSpeciesOf (2 * M - p) = .P_A) ↔
      p ∉ T.filter cubicCompositeSpecies ∪ T.filter (fun x => cubicCompositeSpecies (2 * M - x))
    simp only [Finset.mem_union, Finset.mem_filter, hp, true_and, not_or]
    constructor
    · rintro ⟨hlo, hhi⟩
      simp [cubicCompositeSpecies, hlo, hhi]
    · rintro ⟨hlo, hhi⟩
      exact ⟨split.1.resolve_right hlo, split.2.resolve_right hhi⟩
  have hcard := Finset.card_sdiff_add_card_eq_card union_sub
  rw [← pair_eq] at hcard
  have htotal := Finset.card_union_add_card_inter C_L C_U
  change (cubicSpeciesCell M z .P_A .P_A).card + C_L.card + C_U.card =
    T.card + (C_L ∩ C_U).card
  linarith

/-- A lower bound on bilateral overlap can be spent once on the strict composite cap. -/
theorem goldbachPrimePair_of_cubicSpecies_margin {M z credit : ℕ}
    (hz : 2 ≤ z) (hcube : 2 * M < (z + 1) ^ 3)
    (hcredit : credit ≤ (cubicLowerComposites M z ∩ cubicUpperComposites M z).card)
    (hmargin : (cubicLowerComposites M z).card + (cubicUpperComposites M z).card <
      (cubicRoughLowerEndpoints M z).card + credit) :
    Nonempty (GoldbachPrimePair (2 * M)) := by
  have hcard := cubicSpecies_conservation hz hcube
  dsimp only at hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (cubicSpeciesCell M z .P_A .P_A).card by linarith)
  obtain ⟨hpSet, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpRange, _, _⟩ := Finset.mem_filter.mp hpSet
  obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpRange
  have hsum : (2 * M - p) + p = 2 * M := Nat.sub_add_cancel (by linarith)
  exact ⟨⟨p, 2 * M - p, (exactSpeciesOf_eq_PA_iff_prime (by linarith)).mp hpPrime,
    (exactSpeciesOf_eq_PA_iff_prime (by linarith)).mp hqPrime, by linarith, by linarith⟩⟩

/-- The paired cubic route requires a strict margin at every residual midpoint
    beyond the constructive prefix. -/
def CubicSpeciesMarginAbove (M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M → ResidualMidpoint M →
    ∃ z credit : ℕ, 2 ≤ z ∧ 2 * M < (z + 1) ^ 3 ∧
      credit ≤ (cubicLowerComposites M z ∩ cubicUpperComposites M z).card ∧
      (cubicLowerComposites M z).card + (cubicUpperComposites M z).card <
        (cubicRoughLowerEndpoints M z).card + credit

theorem binary_goldbach_of_cubicSpecies_margin_above_30030
    (h : CubicSpeciesMarginAbove 30030) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) :=
  ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation
    (fun M hM hres => by
      obtain ⟨z, credit, hz, hc, hb, hs⟩ := h M hM hres
      exact (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair
        (by linarith [hres.1])).mpr (goldbachPrimePair_of_cubicSpecies_margin hz hc hb hs))

end
end ExactFlickerTheorem.Goldbach.Research.CubicSpecies
