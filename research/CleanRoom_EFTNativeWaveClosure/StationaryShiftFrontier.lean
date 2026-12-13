module

public import OrderedPrefixMask
public import TriangularCarryBound
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_remainder_eq)

/-- Read the same integer waveform at every tuple of contained shifts. -/
def waveShiftRead (F : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], x => F x
  | m :: ms, x => ∑ j ∈ Finset.range m, waveShiftRead F ms (x + j)

/-- Difference of the source waveform at the actual shift lengths. -/
def mixedWaveDifference (F : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], x => F x
  | m :: ms, x => mixedWaveDifference F ms (x + m) - mixedWaveDifference F ms x

def unitWaveDifference : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, F => F
  | k + 1, F => unitWaveDifference k (fun x => F (x + 1) - F x)

private theorem mixed_wave_difference_slides (axes : List ℕ) (F : ℕ → ℤ) (h x : ℕ) :
    mixedWaveDifference (fun u => F (u + h) - F u) axes x =
      mixedWaveDifference F axes (x + h) - mixedWaveDifference F axes x := by
  induction axes generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [mixedWaveDifference, ih]
    rw [show x + m + h = x + h + m by ac_rfl]
    abel

private theorem forward_reads_telescope (F : ℕ → ℤ) (x m : ℕ) :
    (∑ j ∈ Finset.range m, (F (x + j + 1) - F (x + j))) = F (x + m) - F x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ, Nat.succ_eq_add_one]
    abel

/-- A finite difference for each discrete shift reproduces the
mixed endpoint read for any list of lengths. -/
theorem repeated_wave_shift_telescopes (axes : List ℕ) (F : ℕ → ℤ) (x : ℕ) :
    waveShiftRead (unitWaveDifference axes.length F) axes x = mixedWaveDifference F axes x := by
  induction axes generalizing F x with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.length_cons, unitWaveDifference, waveShiftRead, ih, mixed_wave_difference_slides]
    exact forward_reads_telescope (mixedWaveDifference F ms) x m

theorem wave_shift_constant_read (axes : List ℕ) (c : ℤ) (x : ℕ) :
    waveShiftRead (fun _ => c) axes x = (axes.prod : ℤ) * c := by
  induction axes generalizing x with
  | nil => simp [waveShiftRead]
  | cons m ms ih => simp [waveShiftRead, ih, mul_assoc]

/-- The same shifts read both endpoint remainders on the lifted cofactor. -/
theorem wave_shift_lifted_carry (axes : List ℕ) (L H d b : ℕ) (hd : 0 < d) (hb : 0 < b) :
    waveShiftRead (fun x => integerDivisorCarry x H (b * d)) axes L =
      waveShiftRead (fun x => ((x % d + d * ((x / d) % b) : ℕ) : ℤ)) axes L -
      waveShiftRead (fun x => ((x % d + d * ((x / d) % b) : ℕ) : ℤ)) axes (L + H) := by
  induction axes generalizing L with
  | nil => simp only [waveShiftRead, integerDivisorCarry, lifted_remainder_eq _ _ _ hd hb]
  | cons m ms ih =>
    simp only [waveShiftRead, ih, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [show L + j + H = L + H + j by ac_rfl]

/-- A positive shift read selects a start from the same physical
placement range determined by the shift lengths. -/
theorem wave_shift_positive_start (axes : List ℕ) (F : ℕ → ℤ) (x : ℕ)
    (h : 0 < waveShiftRead F axes x) :
    ∃ L : ℕ, x ≤ L ∧ L ≤ x + (axes.map (fun m => m - 1)).sum ∧ 0 < F L := by
  induction axes generalizing x with
  | nil => exact ⟨x, by simp, by simp, h⟩
  | cons m ms ih =>
    have hex : ∃ i ∈ Finset.range m, 0 < waveShiftRead F ms (x + i) := by
      by_contra! hnone
      exact (not_le_of_gt h) (Finset.sum_nonpos hnone)
    obtain ⟨i, hi, hread⟩ := hex
    obtain ⟨L, hlo, hhi, hp⟩ := ih (x + i) hread
    have hli : i ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
    refine ⟨L, (Nat.le_add_right x i).trans hlo, ?_, hp⟩
    simp only [List.map_cons, List.sum_cons]
    exact hhi.trans ((Nat.add_le_add_right (Nat.add_le_add_left hli x) _).trans_eq (add_assoc ..))

set_option exponentiation.threshold 4096 in
/-- The lower arm endpoint and exact panel level imply the stationary
carry exponent bound for the combined pivot and mask modulus. -/
theorem stationary_panel_modulus_room {N d q a J i : ℕ} (hN : 0 < N) (hJ : 0 < J)
    (hpanel : N ^ J ≤ d ^ J * q ^ i)
    (hlevel : (a ^ 3000) ^ J * (q ^ i) ^ 1500 ≤ (N ^ 997) ^ J) :
    a ^ 3000 * N ^ 503 ≤ d ^ 1500 := by
  have hclip := Nat.pow_le_pow_left hpanel 1500
  have hclip' : (N ^ 1500) ^ J ≤ (d ^ 1500) ^ J * (q ^ i) ^ 1500 := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm J 1500] using hclip
  have hbound : (a ^ 3000 * N ^ 503) ^ J * (N ^ 997) ^ J ≤
      (d ^ 1500) ^ J * (N ^ 997) ^ J := calc
    _ = (a ^ 3000) ^ J * (N ^ 1500) ^ J := by
      rw [mul_pow, mul_assoc, ← mul_pow, ← pow_add]
    _ ≤ (a ^ 3000) ^ J * ((d ^ 1500) ^ J * (q ^ i) ^ 1500) :=
      Nat.mul_le_mul_left _ hclip'
    _ = (d ^ 1500) ^ J * ((a ^ 3000) ^ J * (q ^ i) ^ 1500) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hlevel
  have hpow : (a ^ 3000 * N ^ 503) ^ J ≤ (d ^ 1500) ^ J :=
    Nat.le_of_mul_le_mul_right hbound (by positivity)
  by_contra! h
  exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left h (Nat.ne_of_gt hJ))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
