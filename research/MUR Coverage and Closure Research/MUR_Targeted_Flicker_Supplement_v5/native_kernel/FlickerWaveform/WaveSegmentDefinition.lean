module

public import FlickerWaveform.PrefixCoset_Definition
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition

@[expose] public section

/-- Wave segment `t ≥ 1` lifted onto survivor lanes `r ∈ unitResidueFinset A`: `{A * t + r | r ∈ U_A}`. -/
def waveSurvivorSegment (A t : ℕ) : Finset ℕ :=
  (Topologies.ModularTopologies.unitResidueFinset A).image (fun r => A * t + r)

/-- 3-level Factorial/Primorial coordinate `x = j * A + c * W + a` (`Γ = A / W`, `0 ≤ c < Γ`, `0 ≤ a < W`). -/
structure ThreeLevelWaveCosetCoord (A W : ℕ) where
  waveJ : ℕ
  cosetC : ℕ
  slotA : ℕ
  deriving DecidableEq, Repr

def toThreeLevelWaveCoset (A W x : ℕ) : ThreeLevelWaveCosetCoord A W :=
  { waveJ := x / A
    cosetC := (x % A) / W
    slotA := (x % A) % W }

/-- Consecutive prime pair anchor `(p_curr, p_next)` defining the unobstructed square-root wave segment `[p_curr^2, p_next^2)`. -/
structure ConsecutivePrimeSegmentAnchor where
  p_curr : ℕ
  p_next : ℕ
  h_curr_prime : Nat.Prime p_curr
  h_next_prime : Nat.Prime p_next
  h_lt : p_curr < p_next
  h_adjacent : ∀ m : ℕ, p_curr < m → m < p_next → ¬ Nat.Prime m

def squareHorizonSegment (S : ConsecutivePrimeSegmentAnchor) : Finset ℕ :=
  Finset.Ico (S.p_curr * S.p_curr) (S.p_next * S.p_next)

theorem waveSurvivorSegment_card (A t : ℕ) :
    (waveSurvivorSegment A t).card = (Topologies.ModularTopologies.unitResidueFinset A).card := by
  unfold waveSurvivorSegment
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem mem_waveSurvivorSegment_iff {A t n : ℕ} (_hA : 2 ≤ A) (_ht : 1 ≤ t) :
    n ∈ waveSurvivorSegment A t ↔
      n ∈ Topologies.CoordinateGridTopology.waveGridFinset A t ∧ Nat.Coprime n A := by
  unfold waveSurvivorSegment Topologies.CoordinateGridTopology.waveGridFinset
    Topologies.ModularTopologies.unitResidueFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr_lt, hr_cop⟩, rfl⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hgcd : (A * t + r).gcd A = r.gcd A := by
      rw [Nat.mul_comm A t, Nat.add_comm (t * A) r, PrefixCoset_Definition.gcd_add_mul_self]
    rw [Nat.Coprime, hgcd]
    exact hr_cop
  · rintro ⟨⟨hlo, hhi⟩, hcop⟩
    refine ⟨n - A * t, ⟨?_, ?_⟩, ?_⟩
    · have hAt : t * A = A * t := mul_comm t A
      have h1 : (t + 1) * A = A * t + A := by ring
      exact Nat.sub_lt_left_of_lt_add (hAt ▸ hlo) (h1 ▸ hhi)
    · have hAt : A * t ≤ n := by linarith
      have hn_eq : A * t + (n - A * t) = n := Nat.add_sub_of_le hAt
      rw [← hn_eq] at hcop
      have hgcd : (A * t + (n - A * t)).gcd A = (n - A * t).gcd A := by
        rw [Nat.mul_comm A t, Nat.add_comm (t * A) _, PrefixCoset_Definition.gcd_add_mul_self]
      rw [Nat.Coprime, ← hgcd]
      exact hcop
    · exact Nat.add_sub_of_le (by linarith)

private theorem threeLevel_reconstruct {A W : ℕ} (hdvd : W ∣ A) (x : ℕ) :
    let C := toThreeLevelWaveCoset A W x
    C.waveJ * (A / W) * W + C.cosetC * W + C.slotA = x := by
  dsimp only [toThreeLevelWaveCoset]
  rcases eq_or_lt_of_le (Nat.zero_le A) with rfl | hA_pos
  · simp only [Nat.div_zero, Nat.mod_zero, zero_mul, zero_add]
    rw [mul_comm, Nat.div_add_mod]
  · have hA_eq : (A / W) * W = A := Nat.div_mul_cancel hdvd
    calc
      x / A * (A / W) * W + x % A / W * W + x % A % W
          = (x / A) * ((A / W) * W) + (W * ((x % A) / W) + (x % A) % W) := by ring
      _ = A * (x / A) + x % A := by rw [hA_eq, mul_comm (x / A) A, Nat.div_add_mod (x % A) W]
      _ = x := Nat.div_add_mod x A

/-- Exact 3-level signed wave/coset open-gap displacement (`2026-10-27` §6 `wave_coordinate_gap_displacement`):
    `G = (x₂ - x₁ - 1) = (j₂ - j₁) * Γ * W + (c₂ - c₁) * W + (a₂ - a₁) - 1` over `ℤ`. -/
theorem threeLevel_wave_coset_open_gap_displacement {A W x₁ x₂ : ℕ}
    (_hW : 1 ≤ W) (hdvd : W ∣ A) (hlt : x₁ < x₂) :
    let γ : ℤ := (A / W : ℕ)
    let C₁ := toThreeLevelWaveCoset A W x₁
    let C₂ := toThreeLevelWaveCoset A W x₂
    ((x₂ - x₁ - 1 : ℕ) : ℤ) =
      ((C₂.waveJ : ℤ) - C₁.waveJ) * γ * W +
      ((C₂.cosetC : ℤ) - C₁.cosetC) * W +
      ((C₂.slotA : ℤ) - C₁.slotA) - 1 := by
  dsimp only
  have h1 : (x₁ : ℤ) =
      ((toThreeLevelWaveCoset A W x₁).waveJ : ℤ) * (A / W : ℕ) * W +
      ((toThreeLevelWaveCoset A W x₁).cosetC : ℤ) * W +
      ((toThreeLevelWaveCoset A W x₁).slotA : ℤ) := by
    exact_mod_cast (threeLevel_reconstruct hdvd x₁).symm
  have h2 : (x₂ : ℤ) =
      ((toThreeLevelWaveCoset A W x₂).waveJ : ℤ) * (A / W : ℕ) * W +
      ((toThreeLevelWaveCoset A W x₂).cosetC : ℤ) * W +
      ((toThreeLevelWaveCoset A W x₂).slotA : ℤ) := by
    exact_mod_cast (threeLevel_reconstruct hdvd x₂).symm
  have hcast : ((x₂ - x₁ - 1 : ℕ) : ℤ) = (x₂ : ℤ) - (x₁ : ℤ) - 1 := by
    have hsub1 : x₁ + 1 ≤ x₂ := Nat.succ_le_of_lt hlt
    have hrew : x₂ - x₁ - 1 = x₂ - (x₁ + 1) := Nat.sub_sub x₂ x₁ 1
    rw [hrew, Nat.cast_sub hsub1]
    push_cast
    ring
  rw [hcast, h1, h2]
  ring

theorem composite_in_squareHorizonSegment_minFac_le_p_curr
    (S : ConsecutivePrimeSegmentAnchor) {n : ℕ}
    (hn : n ∈ squareHorizonSegment S) (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    n.minFac ≤ S.p_curr := by
  unfold squareHorizonSegment at hn
  obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp hn
  have hm_prime : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hnp
  have hm_lt : n.minFac < S.p_next := by
    by_contra hge
    have hle : S.p_next ≤ n.minFac := Nat.le_of_not_gt hge
    have hsq_le : S.p_next * S.p_next ≤ n.minFac * n.minFac := Nat.mul_le_mul hle hle
    linarith
  by_contra hgt
  exact S.h_adjacent n.minFac (Nat.lt_of_not_ge hgt) hm_lt hm_prime

end

end ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition
