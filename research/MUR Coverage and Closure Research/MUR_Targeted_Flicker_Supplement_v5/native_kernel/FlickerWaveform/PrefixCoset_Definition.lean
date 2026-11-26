module

public import Topologies.ModularTopologies
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition

@[expose] public section

/-- Lower-prime Prefix filter indicator `b_W(r) = [gcd(r, W) = 1] ∈ {0, 1}` (`F1` §1). -/
def bFilterW (W r : ℕ) : ℕ :=
  if r.gcd W == 1 then 1 else 0

/-- Conditional wave survivor capacity `Q_A(A, W) = (A / W) * φ(W)` when `W ∣ A` (e.g. `A = N!, W = N#`). -/
def conditionalAnchorCapacity (A W : ℕ) : ℕ :=
  (A / W) * Nat.totient W

/-- Canonical Prefix Coset at anchor `A ≥ 2`: pairs unit residue slots `U_A = unitResidueFinset A`
    with bilateral reflection pairs `{r ∈ U_A | Coprime (E + A - r % A) A}` for target `E`. -/
structure PrefixCoset (A : ℕ) where
  hA : 2 ≤ A
  survivors : Finset ℕ := Topologies.ModularTopologies.unitResidueFinset A

def bilateralPrefixCoset (A E : ℕ) : Finset ℕ :=
  (Topologies.ModularTopologies.unitResidueFinset A).filter
    (fun r => Nat.Coprime (Topologies.ModularTopologies.modularReflect A E r) A)

/-- **`Step178` Circular 1-Bit Slot Rotation & Track-Promoted Coset (`W_n → p * W_n`):** -/
def rotWaveSlot (W r : ℕ) : ℕ := if r + 1 < W then r + 1 else 0
def liftSlotTrack (W r : ℕ) (S_r : Finset ℕ) : Finset ℕ := S_r.image (fun j => j * W + r)
def promotedCosetFromTracks (C : Finset ℕ) (W : ℕ) (S : ℕ → Finset ℕ) : Finset ℕ :=
  C.biUnion (fun r => liftSlotTrack W r (S r))

theorem gcd_add_mul_self (x k W : ℕ) : (x + k * W).gcd W = x.gcd W := by
  rw [Nat.gcd_comm, Nat.gcd_rec W (x + k * W), Nat.add_mul_mod_self_right,
    ← Nat.gcd_rec W x, Nat.gcd_comm]

theorem coprime_add_mul_self (x k W : ℕ) : Nat.Coprime (x + k * W) W ↔ Nat.Coprime x W := by
  rw [Nat.Coprime, Nat.Coprime, gcd_add_mul_self]

theorem unitResidueFinset_card_eq_totient (W : ℕ) :
    (Topologies.ModularTopologies.unitResidueFinset W).card = Nat.totient W := by
  unfold Topologies.ModularTopologies.unitResidueFinset
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext r
  simp [Nat.coprime_comm]

theorem one_mem_prefixCoset {A : ℕ} (hA : 2 ≤ A) :
    1 ∈ Topologies.ModularTopologies.unitResidueFinset A := by
  unfold Topologies.ModularTopologies.unitResidueFinset
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), Nat.coprime_one_left A⟩

theorem symm_prefixCoset_reflect {A r : ℕ} (hA : 2 ≤ A)
    (hr : r ∈ Topologies.ModularTopologies.unitResidueFinset A) :
    A - r ∈ Topologies.ModularTopologies.unitResidueFinset A := by
  unfold Topologies.ModularTopologies.unitResidueFinset at hr ⊢
  obtain ⟨hr_mem, hr_cop⟩ := Finset.mem_filter.mp hr
  have hr_lt : r < A := Finset.mem_range.mp hr_mem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hpos
    · have hA1 : A = 1 := Nat.coprime_zero_left A |>.mp hr_cop
      linarith
    · exact hpos
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt (by linarith) hr_pos), ?_⟩
  apply Nat.coprime_of_dvd'
  intro q _ hq_sub hqA
  have hqr : q ∣ r := by
    have hsum : (A - r) + r = A := Nat.sub_add_cancel (le_of_lt hr_lt)
    rw [← hsum] at hqA
    exact (Nat.dvd_add_right hq_sub).mp hqA
  exact hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hqr hqA

private theorem sum_range_bFilterW_eq_totient (W : ℕ) :
    (∑ r ∈ Finset.range W, bFilterW W r) = Nat.totient W := by
  rw [← unitResidueFinset_card_eq_totient]
  unfold Topologies.ModularTopologies.unitResidueFinset bFilterW
  have h_congr :
      (∑ r ∈ Finset.range W, if r.gcd W == 1 then (1 : ℕ) else 0) =
        ∑ r ∈ Finset.range W, if Nat.Coprime r W then 1 else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : Nat.Coprime r W
    · have hb : (r.gcd W == 1) = true := beq_iff_eq.mpr hc
      rw [hb]
      simp [hc]
    · have hb : (r.gcd W == 1) = false := beq_false_of_ne hc
      rw [hb]
      simp [hc]
  rw [h_congr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

theorem sum_bFilterW_eq_conditionalAnchorCapacity {A W : ℕ}
    (hW : 1 ≤ W) (hdvd : W ∣ A) :
    (∑ r ∈ Finset.range A, bFilterW W r) = conditionalAnchorCapacity A W := by
  rcases hdvd with ⟨k, rfl⟩
  unfold conditionalAnchorCapacity
  rw [Nat.mul_div_cancel_left k hW]
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : W * (k + 1) = W * k + W := by ring
    rw [hmul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    calc
      (∑ x ∈ Finset.range W, bFilterW W (W * k + x))
          = ∑ x ∈ Finset.range W, bFilterW W x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold bFilterW
            have hgcd : (W * k + x).gcd W = x.gcd W := by
              rw [Nat.mul_comm W k, Nat.add_comm (k * W) x, gcd_add_mul_self]
            rw [hgcd]
      _ = Nat.totient W := sum_range_bFilterW_eq_totient W

theorem card_prefixSurvivors_mul_prime {W q : ℕ}
    (_hW : 1 ≤ W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    (Topologies.ModularTopologies.unitResidueFinset (q * W)).card =
      (q - 1) * (Topologies.ModularTopologies.unitResidueFinset W).card := by
  rw [unitResidueFinset_card_eq_totient, unitResidueFinset_card_eq_totient]
  have hcop : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hqW
  rw [Nat.totient_mul hcop, Nat.totient_prime hq]

/-- `Step178`: Circular 1-bit rotation invariance, non-repeating flicker across `< p` segments, and zero consecutive-segment flicker. -/
theorem circular_bit_rotation_and_non_repeating_flicker
    (C : Finset ℕ) {W p j k r : ℕ}
    (hC : C ⊆ Finset.range W) (h_cop : Nat.Coprime W p)
    (hp2 : 2 ≤ p) (hk_pos : 1 ≤ k) (hk_lt : k < p) (h_hit : p ∣ j * W + r) :
    (C.image (rotWaveSlot W)).card = C.card ∧
    ¬ (p ∣ (j + k) * W + r) ∧
    ¬ (p ∣ (j + 1) * W + r) := by
  have h_no_rep : ∀ m : ℕ, 1 ≤ m → m < p → ¬ (p ∣ (j + m) * W + r) := by
    intro m hm1 hmp hdvd
    have hexp : (j + m) * W + r = (j * W + r) + m * W := by ring
    rw [hexp] at hdvd
    have hdvd_mW : p ∣ m * W := (Nat.dvd_add_right h_hit).mp hdvd
    have hdvd_m : p ∣ m := h_cop.symm.dvd_of_dvd_mul_right hdvd_mW
    exact absurd (Nat.le_of_dvd hm1 hdvd_m) (not_le_of_gt hmp)
  refine ⟨?_, h_no_rep k hk_pos hk_lt, h_no_rep 1 le_rfl (by linarith)⟩
  apply Finset.card_image_of_injOn
  intro x hx y hy hrot
  have hxW : x < W := Finset.mem_range.mp (hC hx)
  have hyW : y < W := Finset.mem_range.mp (hC hy)
  unfold rotWaveSlot at hrot
  by_cases hx1 : x + 1 < W <;> by_cases hy1 : y + 1 < W
  · simp only [hx1, hy1, ↓reduceIte] at hrot
    linarith
  · simp only [hx1, hy1, ↓reduceIte] at hrot
    linarith
  · simp only [hx1, hy1, ↓reduceIte] at hrot
    linarith
  · linarith

end

end ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition
