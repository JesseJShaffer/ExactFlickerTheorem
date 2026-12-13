module

public import MacroStripCertificateV3
public import AdaptiveBankWaveShearBridge
public import ShortCofactorReflection
public import CubicBankFourFactorExclusion
public import NearSquarePhaseCarry
public import Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
public import Goldbach.Research.PairedContinuation.LegendreGoldenRatio2cOddAndFussCatalanShellBridge
public import Goldbach.Research.PairedContinuation.LegendreB4BurauUnionCapAndFiveStageRelayBridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreGoldenRatio2cOddAndFussCatalanShellBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreB4BurauUnionCapAndFiveStageRelayBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge (void)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge

def cofactorDepthMask (C : Finset Address) (u : Address → ℕ) (S : Finset ℕ) (e : ℕ) : Finset Address :=
  C.filter (fun k => ∃ s ∈ S, s ^ e ∣ u k)

theorem cofactor_depth_union (C : Finset Address) (u : Address → ℕ) (S T : Finset ℕ) (e : ℕ) :
    cofactorDepthMask C u (S ∪ T) e = cofactorDepthMask C u S e ∪ cofactorDepthMask C u T e := by
  ext k
  simp only [cofactorDepthMask, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hk, s, hs | hs, hd⟩
    · exact Or.inl ⟨hk, s, hs, hd⟩
    · exact Or.inr ⟨hk, s, hs, hd⟩
  · rintro (⟨hk, s, hs, hd⟩ | ⟨hk, s, hs, hd⟩)
    · exact ⟨hk, s, Or.inl hs, hd⟩
    · exact ⟨hk, s, Or.inr hs, hd⟩

theorem cofactor_depth_nested (C : Finset Address) (u : Address → ℕ) (S : Finset ℕ)
    {e f : ℕ} (hef : e ≤ f) : cofactorDepthMask C u S f ⊆ cofactorDepthMask C u S e := by
  intro k hk
  obtain ⟨hc, s, hs, hd⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hc, s, hs, (pow_dvd_pow s hef).trans hd⟩

theorem cofactor_group_prime_power_coprime {S T : Finset ℕ} (hsep : Disjoint S T)
    {p q e f : ℕ} (hpS : p ∈ S) (hqT : q ∈ T) (hp : p.Prime) (hq : q.Prime) :
    (p ^ e).Coprime (q ^ f) := by
  have hn : p ≠ q := fun he => Finset.disjoint_left.mp hsep hpS (he.symm ▸ hqT)
  exact ((Nat.coprime_primes hp hq).mpr hn).pow e f

def cofactorSourceGroup (S : Finset ℕ) (group : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  S.filter (fun s => group s = i)

theorem cofactor_source_groups_partition (S : Finset ℕ) (group : ℕ → ℕ) :
    (S.image group).biUnion (cofactorSourceGroup S group) = S ∧
      Set.PairwiseDisjoint (S.image group : Set ℕ) (cofactorSourceGroup S group) := by
  constructor
  · ext s
    simp only [Finset.mem_biUnion, cofactorSourceGroup, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hs, _⟩ => hs, fun hs => ⟨group s, Finset.mem_image_of_mem _ hs, hs, rfl⟩⟩
  · intro i _ j _ hne
    exact Finset.disjoint_left.mpr (fun _ hi hj => hne
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- Group conductors may be stored separately. Their masks reassemble
the original strikes at every depth on the same coordinate grid. -/
theorem cofactor_depth_mask_groups (C : Finset Address) (u : Address → ℕ)
    (S : Finset ℕ) (group : ℕ → ℕ) (e : ℕ) :
    cofactorDepthMask C u S e =
      (S.image group).biUnion (fun i => cofactorDepthMask C u (cofactorSourceGroup S group i) e) := by
  ext k
  constructor
  · intro h
    obtain ⟨hk, s, hs, hd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨group s, Finset.mem_image_of_mem _ hs,
      Finset.mem_filter.mpr ⟨hk, s, Finset.mem_filter.mpr ⟨hs, rfl⟩, hd⟩⟩
  · intro h
    obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hk, s, hs, hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hk, s, (Finset.mem_filter.mp hs).1, hd⟩

theorem wave_fourth_root_linear_void {K U x : ℕ} (hx : 2 ≤ x)
    (hU : x ≤ U) (hK : K < x.minFac) (hwall : U < (K + 1) ^ 4) :
    linearVoid (shadowMMinus x x) = if x.Prime then (1 : ℤ) else 0 := by
  have hr := (macro_quartic_screened_excess hx hU hK hwall).1
  rw [linearVoid_eq_void _ hr, void]
  simp only [shadowMMinus_eq_zero_iff_prime hx le_rfl]

/-- The depth bands are supported on the same physical addresses as the
predecessor mask. A depth-three strike is already included at depth two. -/
theorem cofactor_depth_three_readout (C : Finset Address) (u : Address → ℕ)
    (S : Finset ℕ) (k : Address) :
    let H₁ := cofactorDepthMask C u S 1
    let H₂ := cofactorDepthMask C u S 2
    let H₃ := cofactorDepthMask C u S 3
    maskCoeff H₁ k = maskCoeff (H₁ \ H₂) k + maskCoeff (H₂ \ H₃) k + maskCoeff H₃ k := by
  dsimp only
  let A := cofactorDepthMask C u S 1
  let B := cofactorDepthMask C u S 2
  let D := cofactorDepthMask C u S 3
  have hb : B ⊆ A := cofactor_depth_nested C u S (by norm_num)
  have hd : D ⊆ B := cofactor_depth_nested C u S (by norm_num)
  have h₁ := mask_sdiff_add_inter A B k
  have h₂ := mask_sdiff_add_inter B D k
  rw [Finset.inter_eq_right.mpr hb] at h₁
  rw [Finset.inter_eq_right.mpr hd] at h₂
  change maskCoeff A k = _
  linarith

def cofactorMaskSignature (I : Finset ℕ) (H : ℕ → Finset Address) (k : Address) : Finset ℕ :=
  I.filter (fun i => k ∈ H i)

/-- Every group truth pattern is counted on the same placed carrier.
There are no assumptions of independence between the groups. -/
theorem cofactor_mask_truth_table (C : Finset Address) (I : Finset ℕ) (H : ℕ → Finset Address) :
    C.card = ∑ R ∈ I.powerset, (C.filter (fun k => cofactorMaskSignature I H k = R)).card := by
  let cell := fun R : Finset ℕ => C.filter (fun k => cofactorMaskSignature I H k = R)
  have hun : I.powerset.biUnion cell = C := by
    ext k
    constructor
    · intro h
      obtain ⟨R, _, hk⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hk).1
    · intro hk
      exact Finset.mem_biUnion.mpr ⟨cofactorMaskSignature I H k,
        Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (I.powerset : Set (Finset ℕ)) cell := by
    intro R _ S _ hne
    exact Finset.disjoint_left.mpr (fun _ hR hS => hne
      ((Finset.mem_filter.mp hR).2.symm.trans (Finset.mem_filter.mp hS).2))
  calc
    C.card = (I.powerset.biUnion cell).card := congrArg Finset.card hun.symm
    _ = _ := Finset.card_biUnion hdisj

/-- Boolean Hadamard readout of the predecessor switch. The `S` and `T`
conductors may be stored independently by the evaluator. -/
theorem cofactor_two_group_clear (C : Finset Address) (u : Address → ℕ) (S T : Finset ℕ)
    (k : Address) :
    maskCoeff (C \ cofactorDepthMask C u (S ∪ T) 1) k =
      maskCoeff C k * (1 - maskCoeff (cofactorDepthMask C u S 1) k) *
        (1 - maskCoeff (cofactorDepthMask C u T 1) k) := by
  rw [cofactor_depth_union, mask_difference, mask_union]
  ring

def waveCofactorPosition (W x : ℕ) : Address := (x / W, x % W)

def rawCofactorPositionCell (W L U p : ℕ) : Finset Address :=
  ((Finset.Icc p (U / p)).filter (fun u => L ≤ p * u ∧ Nat.Coprime u W)).image
    (fun u => waveCofactorPosition W (p * u))

/-- Tail 4's cofactor screen is exactly the complement of the depth-one
FAPA mask when read back through the physical divisor and quotient. -/
theorem placed_cofactor_mask_eq (W K L U p : ℕ) (hp : 0 < p) :
    (waveCofactorCell W K L U p).image (fun u => waveCofactorPosition W (p * u)) =
    let C := rawCofactorPositionCell W L U p
    C \ cofactorDepthMask C (fun k => (W * k.1 + k.2) / p)
      (waveCofactorPredecessors K p U) 1 := by
  have hdecode : ∀ u : ℕ, (W * (p * u / W) + p * u % W) / p = u := by
    intro u
    rw [Nat.div_add_mod, Nat.mul_div_cancel_left _ hp]
  ext k
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    obtain ⟨hrange, hlo, hcop, hclear⟩ := Finset.mem_filter.mp hu
    subst k
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hrange, hlo, hcop⟩, rfl⟩, ?_⟩
    intro hx
    obtain ⟨_, s, hs, hd⟩ := Finset.mem_filter.mp hx
    change s ^ 1 ∣ (W * (p * u / W) + p * u % W) / p at hd
    rw [pow_one, hdecode] at hd
    exact hclear s hs hd
  · intro h
    obtain ⟨hc, hzero⟩ := Finset.mem_sdiff.mp h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hc
    obtain ⟨hrange, hlo, hcop⟩ := Finset.mem_filter.mp hu
    subst k
    refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hrange, hlo, hcop, ?_⟩, rfl⟩
    intro s hs hd
    apply hzero
    refine Finset.mem_filter.mpr ⟨hc, s, hs, ?_⟩
    change s ^ 1 ∣ (W * (p * u / W) + p * u % W) / p
    rwa [pow_one, hdecode]

theorem placed_cofactor_grouped_mask_eq (W K L U p : ℕ) (hp : 0 < p) (group : ℕ → ℕ) :
    (waveCofactorCell W K L U p).image (fun u => waveCofactorPosition W (p * u)) =
    let C := rawCofactorPositionCell W L U p
    let bank := waveCofactorPredecessors K p U
    C \ (bank.image group).biUnion (fun i => cofactorDepthMask C (fun k => (W * k.1 + k.2) / p)
      (cofactorSourceGroup bank group i) 1) := by
  rw [placed_cofactor_mask_eq W K L U p hp]
  dsimp only
  rw [cofactor_depth_mask_groups _ _ _ group 1]

/-- At a fixed midpoint, the admissible radius spacing can only place
one product in the clip when the first possible square step is too wide. -/
theorem phase_clipped_midpoint_unique {m h₁ h₂ g hmin L U : ℕ}
    (hh : hmin ≤ h₁) (hstep : h₁ + g ≤ h₂) (hm : h₂ ≤ m)
    (hL : L ≤ m * m - h₂ * h₂) (hU : m * m - h₁ * h₁ ≤ U)
    (hsep : U < L + 2 * g * hmin + g * g) : False := by
  have hm1 : h₁ ≤ m := (Nat.le_add_right h₁ g).trans (hstep.trans hm)
  have hsub1 := Nat.sub_add_cancel (Nat.mul_le_mul hm1 hm1)
  have hsub2 := Nat.sub_add_cancel (Nat.mul_le_mul hm hm)
  have hs := Nat.mul_le_mul hstep hstep
  have hhg := Nat.mul_le_mul_left g hh
  nlinarith

/-- The shortened cofactor band couples all near-top sources on a
single cofactor row of the clipped shell. -/
theorem wave_short_cofactor_column_cap (N u : ℕ) (P : Finset ℕ) (hN : 4 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * p > N ∧ p ≤ N) :
    ((P.filter (fun p => N * N < p * u ∧ p * u ≤ N * N + 2 * N))).card ≤ 1 := by
  exact short_prime_fiber_card_le_one N u P hN hP

/-- The Tail 7 square lock transports a phase at any divisor of `4W`. -/
theorem wave_square_seed_lock {w : ℕ} (hw : 0 < w) (ho : w % 2 = 1) {m a : ℤ}
    (hc : Int.gcd a (2 * (w : ℤ)) = 1) (hd : m ∣ 4 * (2 * (w : ℤ))) (j : ℤ) :
    m ∣ sqShift (2 * (w : ℤ)) a j :=
  (per_unit_squareInvariant_4W_iff hw ho m a hc).mpr hd j

/-- A `B_4` block cap reads the joint union on the same physical cells. -/
theorem wave_four_source_union_bound (M₁ M₂ M₃ M₄ : Finset (Finset ℕ))
    {S₁ S₂ S₃ S₄ : Finset ℕ} (h₁ : S₁ ∈ M₁) (h₂ : S₂ ∈ M₂)
    (h₃ : S₃ ∈ M₃) (h₄ : S₄ ∈ M₄) :
    (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ blockUnionCap [M₁, M₂, M₃, M₄] :=
  (card_union_b2_b3_b4_le_blockUnionCap h₁ h₂ h₃ h₄).2.2

/-- An unused strand contributes the empty physical mask. -/
def waveCofactorStrand (W K L U : ℕ) (source : Option ℕ) : Finset ℕ :=
  source.elim ∅ (waveCofactorProjectedRows W K L U)

def waveCofactorBlockRows (W K L U : ℕ) (sources : Fin 4 → Option ℕ) : Finset ℕ :=
  waveCofactorStrand W K L U (sources 0) ∪ waveCofactorStrand W K L U (sources 1) ∪
    waveCofactorStrand W K L U (sources 2) ∪ waveCofactorStrand W K L U (sources 3)

theorem wave_cofactor_strand_subset_block (W K L U : ℕ) (sources : Fin 4 → Option ℕ) (a : Fin 4) :
    waveCofactorStrand W K L U (sources a) ⊆ waveCofactorBlockRows W K L U sources := by
  intro x hx
  simp only [waveCofactorBlockRows, Finset.mem_union]
  fin_cases a <;> tauto

/-- Pack the screened source rows into multiple Burau blocks. The ledger
credits repeated addresses of the block unions after the within-block
savings have already entered their caps. -/
theorem wave_cofactor_burau_block_certificate {W q K L U : ℕ}
    (hW : 1 ≤ W) (hL : 2 ≤ L) (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W)
    (I : Finset ℕ) (sources : ℕ → Fin 4 → Option ℕ) (M : ℕ → Fin 4 → Finset (Finset ℕ))
    (hpacked : ∀ p ∈ waveCofactorSources W q U, ∃ i ∈ I, ∃ a, sources i a = some p)
    (hmask : ∀ i ∈ I, ∀ a, waveCofactorStrand W K L U (sources i a) ∈ M i a)
    (credit : ℕ → Finset ℕ)
    (hcredit : ∀ i ∈ I, credit i ⊆ macroRepeatProjection I
      (fun j => waveCofactorBlockRows W K L U (sources j)) i) :
    MacroStripCertificateV3 (waveCofactorCarrier W L U) I
      (fun i => waveCofactorBlockRows W K L U (sources i))
      (fun i => blockUnionCap [M i 0, M i 1, M i 2, M i 3]) credit := by
  refine ⟨?_, ?_, hcredit⟩
  · intro x hx
    obtain ⟨hp, hrow⟩ := wave_first_owner_in_projection (K := K) hW hL hhead hx
    obtain ⟨i, hi, a, hs⟩ := hpacked x.minFac hp
    refine Finset.mem_biUnion.mpr ⟨i, hi, wave_cofactor_strand_subset_block W K L U _ a ?_⟩
    simpa only [hs, waveCofactorStrand, Option.elim_some] using hrow
  · intro i hi
    unfold waveCofactorBlockRows
    exact wave_four_source_union_bound _ _ _ _ (hmask i hi 0) (hmask i hi 1)
      (hmask i hi 2) (hmask i hi 3)

/-- On a disjoint partition of the source bank, the full repeat count
splits into the repeats within blocks and the repeats of their unions. -/
theorem macro_block_repeat_conservation (I J : Finset ℕ)
    (block : ℕ → Finset ℕ) (hit : ℕ → Finset ℕ)
    (hpart : J.biUnion block = I) (hdisj : Set.PairwiseDisjoint (J : Set ℕ) block) :
    (∑ i ∈ I, (macroRepeatProjection I hit i).card) =
      (∑ j ∈ J, ∑ i ∈ block j, (macroRepeatProjection (block j) hit i).card) +
        ∑ j ∈ J, (macroRepeatProjection J (fun j => (block j).biUnion hit) j).card := by
  have hunion : J.biUnion (fun j => (block j).biUnion hit) = I.biUnion hit := by
    rw [← hpart]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxj
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_biUnion.mpr ⟨j, hj, hi⟩, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨i, hij, hxi⟩⟩
  have hwithin : (∑ j ∈ J, ((block j).biUnion hit).card) +
      (∑ j ∈ J, ∑ i ∈ block j, (macroRepeatProjection (block j) hit i).card) =
        ∑ i ∈ I, (hit i).card := by
    rw [← Finset.sum_add_distrib, ← hpart, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl (fun j _ => macro_repeat_ledger (block j) hit)
  have hacross := macro_repeat_ledger J (fun j => (block j).biUnion hit)
  rw [hunion] at hacross
  have hall := macro_repeat_ledger I hit
  linarith

/-- Use the fixed midpoint rule where its shell threshold holds. -/
theorem wave_shell_middle_source_unique {N p₁ u₁ p₂ u₂ : ℕ}
    (hp1 : 1 ≤ p₁) (hmiddle : p₁ ≤ N / 2)
    (ha : p₁ % 2 = 1) (hb : u₁ % 2 = 1) (hc : p₂ % 2 = 1) (hd : u₂ % 2 = 1)
    (ho1 : p₁ ≤ u₁) (ho2 : p₂ ≤ u₂) (hsum : p₁ + u₁ = p₂ + u₂)
    (hl1 : N ^ 2 < p₁ * u₁) (hu1 : p₁ * u₁ ≤ N ^ 2 + 2 * N)
    (hl2 : N ^ 2 < p₂ * u₂) (hu2 : p₂ * u₂ ≤ N ^ 2 + 2 * N) :
    p₁ = p₂ ∧ u₁ = u₂ := by
  obtain ⟨hm, hgold, _⟩ := goldenRatio_2c_odd_covers_all_pure_P2_mid hp1 hmiddle ha hb hl1
  exact goldenRatio_2c_odd_factor_pair_injective hgold ha hb ho1 hm.symm hl1 hu1
    hc hd ho2 (hsum.symm.trans hm.symm) hl2 hu2

/-- Apply OMC conservation at the pronic reflection used by Tail 1. -/
theorem wave_pronic_omc_conservation (N : ℕ) :
    (omcWitnessPA (2 * (N * (N + 1))) (pronicReflLower N)).card + (pronicReflLower N).card =
    (omcLowerPrimes (pronicReflLower N)).card +
    (omcUpperPrimes (2 * (N * (N + 1))) (pronicReflLower N)).card +
    (omcCCSet (2 * (N * (N + 1))) (pronicReflLower N)).card :=
  (omc_six_cardinality_conservation (2 * (N * (N + 1))) (pronicReflLower N)).2

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
