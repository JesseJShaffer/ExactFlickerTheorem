module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge

@[expose] public section

/-- A physical product retains both its factorial-wave address and its
source/cofactor zero fiber on the same coordinate grid. -/
theorem source_cofactor_grid_zero_fiber (A p u : ℕ)
    (hA : 0 < A) (hp : 0 < p) :
    ∃ G : GridCoord A, ∃ S : WaveShearQuotientWitness,
      ofGridCoord G = p * u ∧ S.A = A ∧ S.d = p ∧
      S.cardinal = p * u ∧ S.u_cof = u ∧ S.isZeroFiberHit := by
  let G := toGridCoord A hA (p * u)
  let S : WaveShearQuotientWitness := {
    A := A
    t_wave := G.t_wave
    r_slot := G.r_slot
    d := p
    u_cof := u
    rem := 0
    hA := hA
    hd := hp
    hr_lt := G.h_slot_lt
    hrem_lt := hp
    h_grid_eq := by
      change ofGridCoord G = p * u + 0
      simpa using ofGridCoord_toGridCoord hA (p * u)
  }
  have hScard : S.cardinal = p * u :=
    ofGridCoord_toGridCoord hA (p * u)
  refine ⟨G, S, ofGridCoord_toGridCoord hA (p * u), rfl, rfl, ?_, rfl, ?_⟩
  · exact hScard
  · apply (zeroFiberHit_iff_dvd S).2
    rw [show S.d = p by rfl, hScard]
    exact dvd_mul_right p u

/-- The two grid coordinates multiply with the exact wave-shear carry.
Both the source and cofactor addresses remain visible. -/
theorem source_cofactor_wave_shear (A p u : ℕ) (hA : 0 < A) :
    let P := toGridCoord A hA p
    let Q := toGridCoord A hA u
    ExactFlickerTheorem.Topologies.ModularTopologies.qrEncode (p * u) A =
      (A * P.t_wave * Q.t_wave + P.t_wave * Q.r_slot +
        P.r_slot * Q.t_wave + (P.r_slot * Q.r_slot) / A,
        (P.r_slot * Q.r_slot) % A) := by
  dsimp only
  have h := waveShear_quotient_carry_identity
    (A := A) (t_d := p / A) (u_d := p % A)
    (t_u := u / A) (u_Q := u % A) hA
  dsimp only at h
  rw [Nat.div_add_mod p A, Nat.div_add_mod u A] at h
  exact h

/-- A strike on a clipped cofactor cell is exactly the lifted physical
`p*d` quotient strike. This is the #013/#163 source/cofactor coupling. -/
theorem source_cofactor_strike_count (L U p d : ℕ)
    (hLU : L ≤ U) (hp : 0 < p) (hd : 0 < d) :
    ((Finset.Ioc (L / p) (U / p)).filter (fun u => d ∣ u)).card =
      U / (p * d) - L / (p * d) := by
  have hq : L / p ≤ U / p := Nat.div_le_div_right hLU
  rw [divisible_Ioc_card_eq _ _ _ hq hd]
  have hU := lifted_quotient_eq U p d hp hd
  have hL := lifted_quotient_eq L p d hp hd
  simpa only [Nat.mul_comm] using congrArg₂ (· - ·) hU.symm hL.symm

/-- The complete `K`-bank is a predicate on the cofactor's *wave slot*.
Every source in the bank divides the chosen wave length. -/
def cofactorBankClear (S : Finset ℕ) (u : ℕ) : Prop :=
  ∀ d ∈ S, ¬ d ∣ u

theorem cofactorBankClear_wave_period (S : Finset ℕ) (W u : ℕ)
    (hW : ∀ d ∈ S, d ∣ W) :
    cofactorBankClear S (u + W) ↔ cofactorBankClear S u := by
  unfold cofactorBankClear
  have hmod : ∀ d ∈ S, (u + W) % d = u % d := by
    intro d hd
    obtain ⟨v, hv⟩ := hW d hd
    rw [hv]
    simpa only [mul_comm] using Nat.add_mul_mod_self_right u v d
  constructor
  · intro h d hd hdiv
    have hdmod : u % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    apply h d hd
    exact Nat.dvd_of_mod_eq_zero ((hmod d hd).trans hdmod)
  · intro h d hd hdiv
    have hdmod : (u + W) % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    apply h d hd
    exact Nat.dvd_of_mod_eq_zero ((hmod d hd).symm.trans hdmod)

/-- A one-wave cofactor shift moves the physical product by `p*W`,
while the bank-clear wave slot stays fixed. -/
theorem source_cofactor_wave_transport (S : Finset ℕ) (W p u : ℕ)
    (hW : ∀ d ∈ S, d ∣ W) :
    p * (u + W) = p * u + p * W ∧
    (cofactorBankClear S (u + W) ↔ cofactorBankClear S u) :=
  ⟨by ring, cofactorBankClear_wave_period S W u hW⟩

def cofactorBankPulse (S : Finset ℕ) (u : ℕ) : ℚ :=
  letI : Decidable (cofactorBankClear S u) := by
    unfold cofactorBankClear
    infer_instance
  if cofactorBankClear S u then 1 else 0

/-- The complete bank splits exactly into a small subwave and its
residual source bank at every physical cofactor address. -/
theorem cofactorBankClear_union (S T : Finset ℕ) (u : ℕ) :
    cofactorBankClear (S ∪ T) u ↔
      cofactorBankClear S u ∧ cofactorBankClear T u := by
  unfold cofactorBankClear
  constructor
  · intro h
    constructor
    · intro d hd
      exact h d (Finset.mem_union_left T hd)
    · intro d hd
      exact h d (Finset.mem_union_right S hd)
  · intro h d hd
    rcases Finset.mem_union.mp hd with hs | ht
    · exact h.1 d hs
    · exact h.2 d ht

theorem cofactorBankPulse_union (S T : Finset ℕ) (u : ℕ) :
    cofactorBankPulse (S ∪ T) u =
      cofactorBankPulse S u * cofactorBankPulse T u := by
  by_cases hs : cofactorBankClear S u
  · by_cases ht : cofactorBankClear T u
    · have hu := (cofactorBankClear_union S T u).mpr ⟨hs, ht⟩
      simp [cofactorBankPulse, hu, hs, ht]
    · have hn : ¬ cofactorBankClear (S ∪ T) u := by
        intro h
        exact ht ((cofactorBankClear_union S T u).mp h).2
      simp [cofactorBankPulse, hn, hs, ht]
  · have hn : ¬ cofactorBankClear (S ∪ T) u := by
      intro h
      exact hs ((cofactorBankClear_union S T u).mp h).1
    simp [cofactorBankPulse, hn, hs]

/-- The small complete-wave DC part and the residual-bank covariance
remain separate. A sparse physical source mask still needs control. -/
theorem cofactorBank_subwave_covariance (S T : Finset ℕ)
    (u : ℕ) (density : ℚ) :
    cofactorBankPulse (S ∪ T) u =
      density * cofactorBankPulse T u +
      (cofactorBankPulse S u - density) * cofactorBankPulse T u := by
  rw [cofactorBankPulse_union]
  ring

def cofactorClipPulse (L U p u : ℕ) : ℚ :=
  if L / p < u ∧ u ≤ U / p then 1 else 0

def cofactorBankCenteredPrefix (S : Finset ℕ) (density : ℚ) (t : ℕ) : ℚ :=
  ∑ u ∈ Finset.range (t + 1), (cofactorBankPulse S u - density)

/-- The bank's short clipped occupancy error is one difference of two
positions on its *same* exact wave-prefix crest. -/
theorem source_cofactor_centered_prefix_identity
    (S : Finset ℕ) (L U p : ℕ) (density : ℚ) (hLU : L ≤ U) :
    (∑ u ∈ Finset.Ioc (L / p) (U / p),
      (cofactorBankPulse S u - density)) =
      cofactorBankCenteredPrefix S density (U / p) -
        cofactorBankCenteredPrefix S density (L / p) := by
  have hq : L / p ≤ U / p := Nat.div_le_div_right hLU
  have hI : Finset.Ioc (L / p) (U / p) =
      Finset.Ico (L / p + 1) (U / p + 1) := by
    ext u
    simp only [Finset.mem_Ioc, Finset.mem_Ico, Nat.succ_le_iff,
      Nat.lt_succ_iff]
  rw [hI, Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hq 1)]
  rfl

/-- The signed discrepancy of every selected source is represented on
one shared `K`-bank prefix waveform, retaining its own quotient endpoints. -/
theorem source_cofactor_bank_aggregate_prefix_identity
    (S P : Finset ℕ) (L U : ℕ) (density : ℚ) (hLU : L ≤ U) :
    (∑ p ∈ P, ∑ u ∈ Finset.Ioc (L / p) (U / p),
      (cofactorBankPulse S u - density)) =
      ∑ p ∈ P,
        (cofactorBankCenteredPrefix S density (U / p) -
          cofactorBankCenteredPrefix S density (L / p)) := by
  apply Finset.sum_congr rfl
  intro p _
  exact source_cofactor_centered_prefix_identity S L U p density hLU

/-- Exact density plus *physical prefix* decomposition of one source cell.
No independent endpoint-error allowance appears. -/
theorem source_cofactor_cell_density_prefix
    (S : Finset ℕ) (L U p : ℕ) (density : ℚ) (hLU : L ≤ U) :
    (∑ u ∈ Finset.Ioc (L / p) (U / p), cofactorBankPulse S u) =
      (((U / p - L / p : ℕ) : ℚ) * density) +
        cofactorBankCenteredPrefix S density (U / p) -
          cofactorBankCenteredPrefix S density (L / p) := by
  have hpre := source_cofactor_centered_prefix_identity S L U p density hLU
  rw [Finset.sum_sub_distrib] at hpre
  have hconst : (∑ _u ∈ Finset.Ioc (L / p) (U / p), density) =
      ((U / p - L / p : ℕ) : ℚ) * density := by
    simp [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [hconst] at hpre
  nlinarith

/-- Coupled full-shell supply minus late-cofactor cap on a shared
coordinate bank. The exact first-owner and late-source phase remains in
the prefix differences at their physical quotient endpoints. -/
theorem coupled_shell_bank_margin_prefix_identity
    (headBank smallBank lateSources : Finset ℕ)
    (L U : ℕ) (headDensity smallDensity : ℚ) (hLU : L ≤ U) :
    (∑ x ∈ Finset.Ioc L U, cofactorBankPulse headBank x) -
      (∑ p ∈ lateSources, ∑ u ∈ Finset.Ioc (L / p) (U / p),
        cofactorBankPulse smallBank u) =
    (((U - L : ℕ) : ℚ) * headDensity +
      cofactorBankCenteredPrefix headBank headDensity U -
        cofactorBankCenteredPrefix headBank headDensity L) -
      (∑ p ∈ lateSources,
        (((U / p - L / p : ℕ) : ℚ) * smallDensity +
          cofactorBankCenteredPrefix smallBank smallDensity (U / p) -
            cofactorBankCenteredPrefix smallBank smallDensity (L / p))) := by
  have hhead := source_cofactor_cell_density_prefix headBank L U 1 headDensity hLU
  simp only [Nat.div_one] at hhead
  rw [hhead]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact source_cofactor_cell_density_prefix smallBank L U p smallDensity hLU

/-- Exact Abel residual on one *physical* source/cofactor cell. Its two
clip-boundary jumps act on the same bank-prefix waveform, so they cannot
be assigned independent arbitrary remainders. -/
theorem source_cofactor_bank_abel_residual
    (S : Finset ℕ) (L U p : ℕ) (density : ℚ) :
    (∑ u ∈ Finset.range (U / p + 1),
        cofactorBankPulse S u * cofactorClipPulse L U p u) -
      (∑ u ∈ Finset.range (U / p + 1),
        density * cofactorClipPulse L U p u) =
    -(∑ k ∈ Finset.range (U / p + 1),
        (∑ i ∈ Finset.range (k + 1),
          (cofactorBankPulse S i - density)) *
          shellForwardDiff (cofactorClipPulse L U p) k) := by
  have hlast : cofactorClipPulse L U p (U / p + 1) = 0 := by
    simp [cofactorClipPulse]
  simpa only [hlast, mul_zero, sub_zero, zero_sub] using
    shell_abel_discrete_residual (cofactorBankPulse S) (fun _ => density)
      (cofactorClipPulse L U p) (U / p + 1)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
