module

public import Goldbach.Research.PairedContinuation.MultiFaceGeodeConverseAndMomentTruncationBridge
public import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveFTDMDecoderAndBandReversibilityBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiFaceGeodeConverseAndMomentTruncationBridge
  (geodeMoment)

@[expose] public section

/-!
# `29-M1b` — Phase 5 FTDM Decoder, Three-Piece Physical Cut & Band Reversibility Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean; `0` analytic imports), promoting Astra's
sealed Phase 5 module `PhaseFiveFTDMDecoderAndBandReversibility.lean` (`17` theorems) plus
`LMT-GUARD-17` and `PhaseFiveFTDMDecoderBundle`: `#010` quotient/remainder equivalence (`A > 0`),
`#013` wave shear `A * t_wave + r_slot = d * u_cof + rem`, mod-4 phase lock (`4 ∣ A`), coarse
noninjectivity (`A ≥ 2`), three-piece physical cut, periodic zero-mean complete-tile vanishing,
`LMT-GUARD-17` (`[0, 4), A = 2` nonperiodic owner-mask counterexample), and Geode/chiral moments.
-/

-- SECTION 1: `#010` GRID BIJECTION, `#013` WAVE SHEAR, MOD-4 LOCK & COARSE NONINJECTIVITY

/-- FTDM coordinate encoder `(x / A, x % A)` and decoder `A * t_wave + r_slot`. -/
def ftdmEncode (A x : ℕ) : ℕ × ℕ := (x / A, x % A)
def ftdmDecode (A : ℕ) (tr : ℕ × ℕ) : ℕ := A * tr.1 + tr.2

/-- Left and right inverses of FTDM grid coordinates (`A > 0`, `r < A`). -/
theorem ftdm_decode_encode (A x : ℕ) : ftdmDecode A (ftdmEncode A x) = x := Nat.div_add_mod x A

theorem ftdm_encode_decode (A t r : ℕ) (hA : 0 < A) (hr : r < A) :
    ftdmEncode A (ftdmDecode A (t, r)) = (t, r) := by
  simp only [ftdmEncode, ftdmDecode, Nat.mul_add_div hA, Nat.div_eq_of_lt hr,
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Exact `#010` quotient/remainder equivalence `ℕ ≃ {tr : ℕ × ℕ // tr.2 < A}` for `A > 0`. -/
def ftdmGridEquiv (A : ℕ) (hA : 0 < A) : ℕ ≃ {tr : ℕ × ℕ // tr.2 < A} where
  toFun x := ⟨ftdmEncode A x, Nat.mod_lt x hA⟩
  invFun tr := ftdmDecode A tr.1
  left_inv x := ftdm_decode_encode A x
  right_inv tr := Subtype.ext (ftdm_encode_decode A tr.1.1 tr.1.2 hA tr.2)

/-- Exact `#013` quotient-shear identity `A * t + r = d * ((A * t + r) / d) + (A * t + r) % d`. -/
theorem ftdm_wave_shear (A t r d : ℕ) :
    A * t + r = d * ((A * t + r) / d) + (A * t + r) % d := (Nat.div_add_mod (A * t + r) d).symm

/-- Anchor divisibility `4 ∣ A` locks the mod-4 chiral phase across all waves `t`. -/
theorem ftdm_chiral_mod_four (A t r : ℕ) (h4 : 4 ∣ A) : ftdmDecode A (t, r) % 4 = r % 4 := by
  simp [ftdmDecode, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h4]

/-- For every anchor `A ≥ 2`, the coarse quotient projection `x ↦ x / A` is noninjective. -/
theorem ftdm_coarse_band_noninjective (A : ℕ) (hA : 2 ≤ A) :
    ¬ Function.Injective (fun x : ℕ => x / A) := by
  intro hInj
  have h0 : 0 / A = 1 / A := by simp [Nat.div_eq_of_lt (by linarith : 1 < A)]
  have heq := hInj h0; norm_num at heq

-- SECTION 2: THREE-PIECE PHYSICAL CUT & ALIGNMENT BOUNDS

/-- Aligned left-endpoint lift and three-piece physical cut endpoints (`leftCut`, `rightCut`). -/
def ftdmNextAligned (A L : ℕ) : ℕ := if L % A = 0 then L else A * (L / A + 1)
def ftdmLeftCut (A L U : ℕ) : ℕ := min U (ftdmNextAligned A L)
def ftdmRightCut (A L U : ℕ) : ℕ := max (ftdmLeftCut A L U) (A * (U / A))

/-- Exact bracket `L ≤ ftdmNextAligned A L < L + A` for every `A > 0`. -/
theorem ftdm_next_aligned_bounds (A L : ℕ) (hA : 0 < A) :
    L ≤ ftdmNextAligned A L ∧ ftdmNextAligned A L < L + A := by
  have hdiv := Nat.div_add_mod L A; have hmod := Nat.mod_lt L hA
  by_cases hz : L % A = 0
  · simp [ftdmNextAligned, hz, hA]
  · have hpos : 0 < L % A := Nat.pos_of_ne_zero hz
    simp only [ftdmNextAligned, hz, ↓reduceIte]; constructor <;> nlinarith

/-- Ordering and strict `< A` sliver-width bounds for the three-piece physical cut. -/
theorem ftdm_cut_bounds (A L U : ℕ) (hA : 0 < A) (hLU : L ≤ U) :
    L ≤ ftdmLeftCut A L U ∧ ftdmLeftCut A L U ≤ ftdmRightCut A L U ∧
    ftdmRightCut A L U ≤ U ∧ ftdmLeftCut A L U - L < A ∧ U - ftdmRightCut A L U < A := by
  have hnext := ftdm_next_aligned_bounds A L hA
  have hdecomp : A * (U / A) + U % A = U := Nat.div_add_mod U A
  have hfloor : A * (U / A) ≤ U := by linarith [Nat.zero_le (U % A)]
  have hmod := Nat.mod_lt U hA
  have hleft : L ≤ ftdmLeftCut A L U := le_min hLU hnext.1
  have hleftU : ftdmLeftCut A L U ≤ U := min_le_left _ _
  have hleftNext : ftdmLeftCut A L U ≤ ftdmNextAligned A L := min_le_right _ _
  have hrightU : ftdmRightCut A L U ≤ U := max_le hleftU hfloor
  refine ⟨hleft, le_max_left _ _, hrightU, ?_, ?_⟩
  · apply (Nat.sub_lt_iff_lt_add hleft).mpr; linarith [hleftNext, hnext.2]
  · have hmax : A * (U / A) ≤ ftdmRightCut A L U := le_max_right _ _
    apply (Nat.sub_lt_iff_lt_add hrightU).mpr; linarith

/-- Exact three-piece physical union covering `Finset.Ico L U` and pairwise disjointness. -/
theorem ftdm_physical_three_piece (A L U : ℕ) (hA : 0 < A) (hLU : L ≤ U) :
    Finset.Ico L U =
      (Finset.Ico L (ftdmLeftCut A L U) ∪ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∪
        Finset.Ico (ftdmRightCut A L U) U := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  rw [Finset.Ico_union_Ico_eq_Ico hL hC, Finset.Ico_union_Ico_eq_Ico (le_trans hL hC) hU]

theorem ftdm_three_piece_disjoint (A L U : ℕ) :
    Disjoint (Finset.Ico L (ftdmLeftCut A L U)) (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∧
    Disjoint (Finset.Ico L (ftdmRightCut A L U)) (Finset.Ico (ftdmRightCut A L U) U) :=
  ⟨Finset.Ico_disjoint_Ico_consecutive _ _ _, Finset.Ico_disjoint_Ico_consecutive _ _ _⟩

/-- `ftdmNextAligned A L` is divisible by `A`, and any nonempty middle band has `A`-aligned cuts. -/
theorem ftdm_next_aligned_dvd (A L : ℕ) : A ∣ ftdmNextAligned A L := by
  by_cases hz : L % A = 0
  · simpa [ftdmNextAligned, hz] using Nat.dvd_of_mod_eq_zero hz
  · simp [ftdmNextAligned, hz]

theorem ftdm_nonempty_middle_aligned (A L U : ℕ) (hA : 0 < A) (hLU : L ≤ U)
    (hmid : ftdmLeftCut A L U < ftdmRightCut A L U) :
    A ∣ ftdmLeftCut A L U ∧ A ∣ ftdmRightCut A L U := by
  have hcuts := ftdm_cut_bounds A L U hA hLU
  have hnext : ftdmNextAligned A L < U := by
    by_contra! h
    have hleft : ftdmLeftCut A L U = U := by simp [ftdmLeftCut, min_eq_left h]
    have hright : ftdmRightCut A L U ≤ U := hcuts.2.2.1; linarith
  have hleft : ftdmLeftCut A L U = ftdmNextAligned A L := by
    simp [ftdmLeftCut, min_eq_right (le_of_lt hnext)]
  have hfloor : ftdmLeftCut A L U < A * (U / A) := by
    by_contra! h
    have hright : ftdmRightCut A L U = ftdmLeftCut A L U := by simp [ftdmRightCut, max_eq_left h]
    linarith
  have hright : ftdmRightCut A L U = A * (U / A) := by
    simp [ftdmRightCut, max_eq_right (le_of_lt hfloor)]
  exact ⟨by rw [hleft]; exact ftdm_next_aligned_dvd A L,
    by rw [hright]; exact dvd_mul_right A (U / A)⟩

-- SECTION 3: PERIODIC ZERO-MEAN COMPLETE-TILE VANISHING & `LMT-GUARD-17`

/-- Every complete physical tile `[A * T, A * (T + 1))` cancels a zero-mean `A`-periodic weight. -/
theorem ftdm_raw_tile_zero (A T : ℕ) (f : ℕ → ℤ) (_hA : 0 < A)
    (hperiod : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico (A * T) (A * (T + 1)), f x = 0 := by
  have shift : ∀ r, f (A * T + r) = f r := fun r => by
    induction T with
    | zero => simp
    | succ T ih => rw [show A * (T + 1) + r = A * T + r + A by ring, hperiod, ih]
  calc
    _ = ∑ r ∈ Finset.range A, f (A * T + r) := by
      simpa only [Nat.Ico_zero_eq_range, zero_add, show A * (T + 1) = A + A * T by ring]
        using (Finset.sum_Ico_add f 0 A (A * T)).symm
    _ = ∑ r ∈ Finset.range A, f r := Finset.sum_congr rfl (fun r _ => shift r)
    _ = 0 := hzero

/-- Contiguous complete-tile blocks `[A * T, A * (T + K))` and `A`-aligned intervals `[B, C)` vanish. -/
theorem ftdm_raw_aligned_block_zero (A T K : ℕ) (f : ℕ → ℤ) (hA : 0 < A)
    (hperiod : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico (A * T) (A * (T + K)), f x = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit := Finset.sum_Ico_consecutive f
      (show A * T ≤ A * (T + K) by nlinarith) (show A * (T + K) ≤ A * (T + (K + 1)) by nlinarith)
    rw [← hsplit, ih]
    have hlast : ∑ x ∈ Finset.Ico (A * (T + K)) (A * (T + (K + 1))), f x = 0 := by
      rw [show T + (K + 1) = T + K + 1 by ring]
      exact ftdm_raw_tile_zero A (T + K) f hA hperiod hzero
    rw [hlast, zero_add]

theorem ftdm_raw_aligned_interval_zero (A B C : ℕ) (f : ℕ → ℤ)
    (hA : 0 < A) (hB : A ∣ B) (hC : A ∣ C) (hBC : B ≤ C)
    (hperiod : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico B C, f x = 0 := by
  obtain ⟨t, rfl⟩ := hB; obtain ⟨u, rfl⟩ := hC
  have htu : t ≤ u := Nat.le_of_mul_le_mul_left hBC hA
  have hu : u = t + (u - t) := by linarith [Nat.sub_add_cancel htu]
  rw [hu]; exact ftdm_raw_aligned_block_zero A t (u - t) f hA hperiod hzero

/-- Removing complete periodic tiles confines any raw zero-mean periodic discrepancy to the two slivers. -/
theorem ftdm_raw_discrepancy_on_slivers (A L U : ℕ) (f : ℕ → ℤ) (hA : 0 < A) (hLU : L ≤ U)
    (hperiod : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    (∑ x ∈ Finset.Ico L U, f x) =
      (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), f x) +
      (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x) := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  have hmiddle : ∑ x ∈ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U), f x = 0 := by
    by_cases hmid : ftdmLeftCut A L U < ftdmRightCut A L U
    · obtain ⟨ha, hb⟩ := ftdm_nonempty_middle_aligned A L U hA hLU hmid
      exact ftdm_raw_aligned_interval_zero A _ _ f hA ha hb hC hperiod hzero
    · have heq : ftdmLeftCut A L U = ftdmRightCut A L U := by linarith
      simp [heq]
  calc
    _ = (∑ x ∈ Finset.Ico L (ftdmRightCut A L U), f x) +
        ∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x :=
      (Finset.sum_Ico_consecutive f (le_trans hL hC) hU).symm
    _ = _ := by rw [← Finset.sum_Ico_consecutive f hL hC, hmiddle]; ring

/-- Nonperiodic owner-mask witness on `[0, 4)` with `A = 2`: `f(0) = 1`, `f(1) = f(2) = f(3) = 0`. -/
def lmtGuard17Mask (x : ℕ) : ℤ := if x = 0 then 1 else 0

/-- **Formal Guardrail `LMT-GUARD-17` (Nonperiodic Owner-Mask Complete-Tile Counterexample):**
    periodicity in `ftdm_raw_aligned_interval_zero` / `ftdm_raw_discrepancy_on_slivers` is essential:
    on `[0, 4)` with `A = 2`, `lmtGuard17Mask` has empty slivers yet nonzero complete-tile sum `1`. -/
def LMTGuard17NonperiodicMaskCounterexample : Prop :=
  (ftdmLeftCut 2 0 4 = 0 ∧ ftdmRightCut 2 0 4 = 4) ∧
  (lmtGuard17Mask 0 = 1 ∧ lmtGuard17Mask 1 = 0 ∧ lmtGuard17Mask 2 = 0 ∧ lmtGuard17Mask 3 = 0) ∧
  (¬ ∀ x, lmtGuard17Mask (x + 2) = lmtGuard17Mask x) ∧
  (∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x = 1) ∧ (∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x ≠ 0) ∧
  ((∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x) ≠
    (∑ x ∈ Finset.Ico 0 (ftdmLeftCut 2 0 4), lmtGuard17Mask x) +
    (∑ x ∈ Finset.Ico (ftdmRightCut 2 0 4) 4, lmtGuard17Mask x)) ∧
  (∃ (A L U : ℕ) (f : ℕ → ℤ), 0 < A ∧ A ∣ L ∧ A ∣ U ∧ L ≤ U ∧
    (∑ x ∈ Finset.Ico L U, f x ≠ 0) ∧
    (∑ x ∈ Finset.Ico L U, f x ≠
      (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), f x) +
      (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x)))

/-- Constructive proof of `LMT-GUARD-17` on `[0, 4)` with anchor `A = 2`. -/
theorem lmt_guard_17_nonperiodic_mask_counterexample : LMTGuard17NonperiodicMaskCounterexample := by
  have hnext : ftdmNextAligned 2 0 = 0 := by unfold ftdmNextAligned; simp
  have hleft : ftdmLeftCut 2 0 4 = 0 := by rw [ftdmLeftCut, hnext, min_eq_right (Nat.zero_le 4)]
  have hright : ftdmRightCut 2 0 4 = 4 := by
    rw [ftdmRightCut, hleft, show 2 * (4 / 2) = 4 by norm_num, max_eq_right (Nat.zero_le 4)]
  have h0 : lmtGuard17Mask 0 = 1 := by unfold lmtGuard17Mask; simp
  have h1 : lmtGuard17Mask 1 = 0 := by unfold lmtGuard17Mask; simp
  have h2 : lmtGuard17Mask 2 = 0 := by unfold lmtGuard17Mask; simp
  have h3 : lmtGuard17Mask 3 = 0 := by unfold lmtGuard17Mask; simp
  have hnonper : ¬ ∀ x, lmtGuard17Mask (x + 2) = lmtGuard17Mask x := by
    intro hp; have h02 := hp 0; rw [zero_add, h2, h0] at h02; norm_num at h02
  have hsum : (∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x) = 1 := by
    rw [Nat.Ico_zero_eq_range,
      show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_range_succ, h3,
      show (3 : ℕ) = 2 + 1 by norm_num, Finset.sum_range_succ, h2,
      show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ, h1,
      show (1 : ℕ) = 0 + 1 by norm_num, Finset.sum_range_succ, h0, Finset.sum_range_zero]; norm_num
  have hne0 : (∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x) ≠ 0 := by rw [hsum]; norm_num
  have hslivers : (∑ x ∈ Finset.Ico 0 (ftdmLeftCut 2 0 4), lmtGuard17Mask x) +
      (∑ x ∈ Finset.Ico (ftdmRightCut 2 0 4) 4, lmtGuard17Mask x) = 0 := by rw [hleft, hright]; simp
  have hneSlivers : (∑ x ∈ Finset.Ico 0 4, lmtGuard17Mask x) ≠
      (∑ x ∈ Finset.Ico 0 (ftdmLeftCut 2 0 4), lmtGuard17Mask x) +
      (∑ x ∈ Finset.Ico (ftdmRightCut 2 0 4) 4, lmtGuard17Mask x) := by rw [hsum, hslivers]; norm_num
  exact ⟨⟨hleft, hright⟩, ⟨h0, h1, h2, h3⟩, hnonper, hsum, hne0, hneSlivers,
    ⟨2, 0, 4, lmtGuard17Mask, by norm_num, dvd_zero 2, ⟨2, rfl⟩, Nat.zero_le 4, hne0, hneSlivers⟩⟩

-- SECTION 4: THREE-PIECE GEODE & CHIRAL MOMENT CONSERVATION + SUMMARY BUNDLE

/-- Exact Geode moment and mod-4 chiral rail moment conservation over the three physical pieces. -/
theorem ftdm_three_piece_moment (A L U k : ℕ) (hA : 0 < A) (hLU : L ≤ U) (rank : ℕ → ℕ) :
    geodeMoment (Finset.Ico L U) rank k =
      geodeMoment (Finset.Ico L (ftdmLeftCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmRightCut A L U) U) rank k := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU; unfold geodeMoment
  calc
    _ = (∑ x ∈ Finset.Ico L (ftdmRightCut A L U), ((rank x).choose k : ℤ)) +
        ∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, ((rank x).choose k : ℤ) :=
      (Finset.sum_Ico_consecutive (f := fun x => ((rank x).choose k : ℤ))
        (le_trans hL hC) hU).symm
    _ = _ := by rw [← Finset.sum_Ico_consecutive (f := fun x => ((rank x).choose k : ℤ)) hL hC]

theorem ftdm_chiral_moment_conservation (A L U k rail : ℕ)
    (hA : 0 < A) (hLU : L ≤ U) (rank : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico L U, if x % 4 = rail then ((rank x).choose k : ℤ) else 0) =
    (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
    (∑ x ∈ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U),
      if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
    (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U,
      if x % 4 = rail then ((rank x).choose k : ℤ) else 0) := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  calc
    _ = (∑ x ∈ Finset.Ico L (ftdmRightCut A L U),
          if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
        ∑ x ∈ Finset.Ico (ftdmRightCut A L U) U,
          if x % 4 = rail then ((rank x).choose k : ℤ) else 0 :=
      (Finset.sum_Ico_consecutive (f := fun x =>
        if x % 4 = rail then ((rank x).choose k : ℤ) else 0) (le_trans hL hC) hU).symm
    _ = _ := by
      rw [← Finset.sum_Ico_consecutive
        (f := fun x => if x % 4 = rail then ((rank x).choose k : ℤ) else 0) hL hC]

/-- Compact `29-M1b` summary bundle uniting `#010`/`#013` decoding, three-piece physical cut,
    periodic zero-mean tile vanishing, additive Geode/chiral moments, and `LMT-GUARD-17`. -/
def PhaseFiveFTDMDecoderBundle : Prop :=
  (∀ A x : ℕ, ftdmDecode A (ftdmEncode A x) = x) ∧
  (∀ A t r : ℕ, 0 < A → r < A → ftdmEncode A (ftdmDecode A (t, r)) = (t, r)) ∧
  (∀ A t r d : ℕ, A * t + r = d * ((A * t + r) / d) + (A * t + r) % d) ∧
  (∀ A t r : ℕ, 4 ∣ A → ftdmDecode A (t, r) % 4 = r % 4) ∧
  (∀ A : ℕ, 2 ≤ A → ¬ Function.Injective (fun x : ℕ => x / A)) ∧
  (∀ A L U : ℕ, 0 < A → L ≤ U →
    L ≤ ftdmLeftCut A L U ∧ ftdmLeftCut A L U ≤ ftdmRightCut A L U ∧
    ftdmRightCut A L U ≤ U ∧ ftdmLeftCut A L U - L < A ∧ U - ftdmRightCut A L U < A) ∧
  (∀ A L U : ℕ, 0 < A → L ≤ U → Finset.Ico L U =
    (Finset.Ico L (ftdmLeftCut A L U) ∪ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∪
      Finset.Ico (ftdmRightCut A L U) U) ∧
  (∀ A L U : ℕ,
    Disjoint (Finset.Ico L (ftdmLeftCut A L U)) (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∧
    Disjoint (Finset.Ico L (ftdmRightCut A L U)) (Finset.Ico (ftdmRightCut A L U) U)) ∧
  (∀ A L U : ℕ, 0 < A → L ≤ U → ftdmLeftCut A L U < ftdmRightCut A L U →
    A ∣ ftdmLeftCut A L U ∧ A ∣ ftdmRightCut A L U) ∧
  (∀ (A B C : ℕ) (f : ℕ → ℤ), 0 < A → A ∣ B → A ∣ C → B ≤ C →
    (∀ x, f (x + A) = f x) → (∑ r ∈ Finset.range A, f r = 0) → ∑ x ∈ Finset.Ico B C, f x = 0) ∧
  (∀ (A L U : ℕ) (f : ℕ → ℤ), 0 < A → L ≤ U →
    (∀ x, f (x + A) = f x) → (∑ r ∈ Finset.range A, f r = 0) → (∑ x ∈ Finset.Ico L U, f x) =
      (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), f x) + (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x)) ∧
  (∀ (A L U k : ℕ), 0 < A → L ≤ U → ∀ rank : ℕ → ℕ,
    geodeMoment (Finset.Ico L U) rank k = geodeMoment (Finset.Ico L (ftdmLeftCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmRightCut A L U) U) rank k) ∧
  (∀ (A L U k rail : ℕ), 0 < A → L ≤ U → ∀ rank : ℕ → ℕ,
    (∑ x ∈ Finset.Ico L U, if x % 4 = rail then ((rank x).choose k : ℤ) else 0) =
    (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
    (∑ x ∈ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U),
      if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
    (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, if x % 4 = rail then ((rank x).choose k : ℤ) else 0)) ∧
  LMTGuard17NonperiodicMaskCounterexample

/-- Unconditional proof of `PhaseFiveFTDMDecoderBundle` (`29-M1b`). -/
theorem phase_five_ftdm_decoder_bundle : PhaseFiveFTDMDecoderBundle :=
  ⟨ftdm_decode_encode, ftdm_encode_decode, ftdm_wave_shear, ftdm_chiral_mod_four,
   ftdm_coarse_band_noninjective, ftdm_cut_bounds, ftdm_physical_three_piece,
   ftdm_three_piece_disjoint, ftdm_nonempty_middle_aligned, ftdm_raw_aligned_interval_zero,
   ftdm_raw_discrepancy_on_slivers, ftdm_three_piece_moment, ftdm_chiral_moment_conservation,
   lmt_guard_17_nonperiodic_mask_counterexample⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveFTDMDecoderAndBandReversibilityBridge
