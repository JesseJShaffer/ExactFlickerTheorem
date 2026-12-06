module

public import PhaseThreeRankTwoSpecies

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

def ftdmEncode (A x : ℕ) : ℕ × ℕ := (x / A, x % A)
def ftdmDecode (A : ℕ) (tr : ℕ × ℕ) : ℕ := A * tr.1 + tr.2

theorem ftdm_decode_encode (A x : ℕ) :
    ftdmDecode A (ftdmEncode A x) = x := by
  exact Nat.div_add_mod x A

theorem ftdm_encode_decode (A t r : ℕ) (hA : 0 < A) (hr : r < A) :
    ftdmEncode A (ftdmDecode A (t, r)) = (t, r) := by
  simp only [ftdmEncode, ftdmDecode, Nat.mul_add_div hA,
    Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

def ftdmGridEquiv (A : ℕ) (hA : 0 < A) :
    ℕ ≃ {tr : ℕ × ℕ // tr.2 < A} where
  toFun x := ⟨ftdmEncode A x, Nat.mod_lt x hA⟩
  invFun tr := ftdmDecode A tr.1
  left_inv x := ftdm_decode_encode A x
  right_inv tr := by
    apply Subtype.ext
    exact ftdm_encode_decode A tr.1.1 tr.1.2 hA tr.2

/-- The quotient/remainder read keeps the physical #013 address. -/
theorem ftdm_wave_shear (A t r d : ℕ) :
    A*t+r = d*((A*t+r)/d) + (A*t+r)%d := by
  exact (Nat.div_add_mod (A*t+r) d).symm

theorem ftdm_chiral_mod_four (A t r : ℕ) (h4 : 4 ∣ A) :
    ftdmDecode A (t,r) % 4 = r % 4 := by
  simp [ftdmDecode, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h4]

theorem ftdm_coarse_band_noninjective (A : ℕ) (hA : 2 ≤ A) :
    ¬ Function.Injective (fun x : ℕ => x / A) := by
  intro injective
  have h0 : 0/A = 1/A := by
    simp [Nat.div_eq_of_lt (by linarith : 1 < A)]
  have eq := injective h0
  norm_num at eq

/-- The first aligned grid address at or above the left endpoint. -/
def ftdmNextAligned (A L : ℕ) : ℕ :=
  if L % A = 0 then L else A * (L / A + 1)

def ftdmLeftCut (A L U : ℕ) : ℕ :=
  min U (ftdmNextAligned A L)

def ftdmRightCut (A L U : ℕ) : ℕ :=
  max (ftdmLeftCut A L U) (A * (U / A))

theorem ftdm_next_aligned_bounds (A L : ℕ) (hA : 0 < A) :
    L ≤ ftdmNextAligned A L ∧ ftdmNextAligned A L < L + A := by
  have hdiv := Nat.div_add_mod L A
  have hmod := Nat.mod_lt L hA
  by_cases hz : L % A = 0
  · simp [ftdmNextAligned, hz, hA]
  · have hpos : 0 < L % A := Nat.pos_of_ne_zero hz
    simp only [ftdmNextAligned, hz, ↓reduceIte]
    constructor <;> nlinarith

theorem ftdm_cut_bounds (A L U : ℕ) (hA : 0 < A) (hLU : L ≤ U) :
    L ≤ ftdmLeftCut A L U ∧
    ftdmLeftCut A L U ≤ ftdmRightCut A L U ∧
    ftdmRightCut A L U ≤ U ∧
    ftdmLeftCut A L U - L < A ∧
    U - ftdmRightCut A L U < A := by
  have hnext := ftdm_next_aligned_bounds A L hA
  have hdecomp : A * (U / A) + U % A = U := Nat.div_add_mod U A
  have hfloor : A * (U / A) ≤ U := by
    linarith [Nat.zero_le (U % A)]
  have hmod := Nat.mod_lt U hA
  have hleft : L ≤ ftdmLeftCut A L U := by
    exact le_min hLU hnext.1
  have hleftU : ftdmLeftCut A L U ≤ U := min_le_left _ _
  have hleftNext : ftdmLeftCut A L U ≤ ftdmNextAligned A L := min_le_right _ _
  have hrightU : ftdmRightCut A L U ≤ U := by
    exact max_le hleftU hfloor
  refine ⟨hleft, le_max_left _ _, hrightU, ?_, ?_⟩
  · apply (Nat.sub_lt_iff_lt_add hleft).mpr
    linarith [hleftNext, hnext.2]
  · have hmax : A*(U/A) ≤ ftdmRightCut A L U := le_max_right _ _
    apply (Nat.sub_lt_iff_lt_add hrightU).mpr
    linarith

theorem ftdm_physical_three_piece (A L U : ℕ) (hA : 0 < A) (hLU : L ≤ U) :
    Finset.Ico L U =
      (Finset.Ico L (ftdmLeftCut A L U) ∪
        Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∪
        Finset.Ico (ftdmRightCut A L U) U := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  rw [Finset.Ico_union_Ico_eq_Ico hL hC,
    Finset.Ico_union_Ico_eq_Ico (le_trans hL hC) hU]

theorem ftdm_three_piece_disjoint (A L U : ℕ) :
    Disjoint (Finset.Ico L (ftdmLeftCut A L U))
      (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) ∧
    Disjoint (Finset.Ico L (ftdmRightCut A L U))
      (Finset.Ico (ftdmRightCut A L U) U) := by
  exact ⟨Finset.Ico_disjoint_Ico_consecutive _ _ _,
    Finset.Ico_disjoint_Ico_consecutive _ _ _⟩

theorem ftdm_next_aligned_dvd (A L : ℕ) :
    A ∣ ftdmNextAligned A L := by
  by_cases hz : L % A = 0
  · simpa [ftdmNextAligned, hz] using Nat.dvd_of_mod_eq_zero hz
  · simp [ftdmNextAligned, hz]

theorem ftdm_nonempty_middle_aligned (A L U : ℕ)
    (hA : 0 < A) (hLU : L ≤ U)
    (hmid : ftdmLeftCut A L U < ftdmRightCut A L U) :
    A ∣ ftdmLeftCut A L U ∧ A ∣ ftdmRightCut A L U := by
  have hcuts := ftdm_cut_bounds A L U hA hLU
  have hnext : ftdmNextAligned A L < U := by
    by_contra! h
    have hleft : ftdmLeftCut A L U = U := by
      simp [ftdmLeftCut, min_eq_left h]
    have hright : ftdmRightCut A L U ≤ U := hcuts.2.2.1
    linarith
  have hleft : ftdmLeftCut A L U = ftdmNextAligned A L := by
    simp [ftdmLeftCut, min_eq_right (le_of_lt hnext)]
  have hfloor : ftdmLeftCut A L U < A*(U/A) := by
    by_contra! h
    have hright : ftdmRightCut A L U = ftdmLeftCut A L U := by
      simp [ftdmRightCut, max_eq_left h]
    linarith
  have hright : ftdmRightCut A L U = A*(U/A) := by
    simp [ftdmRightCut, max_eq_right (le_of_lt hfloor)]
  constructor
  · rw [hleft]
    exact ftdm_next_aligned_dvd A L
  · rw [hright]
    exact dvd_mul_right A (U/A)

/-- Every complete physical tile has exactly one zero-mean periodic wave. -/
theorem ftdm_raw_tile_zero (A T : ℕ) (f : ℕ → ℤ)
    (_hA : 0 < A) (hperiod : ∀ x, f (x+A) = f x)
    (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico (A*T) (A*(T+1)), f x = 0 := by
  have shift : ∀ r < A, f (A*T+r) = f r := by
    intro r hr
    induction T with
    | zero => simp
    | succ T ih =>
        have hp := hperiod (A*T+r)
        convert hp.trans ih using 1; ring
  calc
    _ = ∑ r ∈ Finset.range A, f (A*T+r) := by
      simpa only [Nat.Ico_zero_eq_range, zero_add,
        show A*(T+1)=A+A*T by ring]
        using (Finset.sum_Ico_add f 0 A (A*T)).symm
    _ = ∑ r ∈ Finset.range A, f r :=
      Finset.sum_congr rfl (fun r hr => shift r (Finset.mem_range.mp hr))
    _ = 0 := hzero

theorem ftdm_raw_aligned_block_zero (A T K : ℕ) (f : ℕ → ℤ)
    (hA : 0 < A) (hperiod : ∀ x, f (x+A) = f x)
    (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico (A*T) (A*(T+K)), f x = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hsplit := Finset.sum_Ico_consecutive f
        (show A*T ≤ A*(T+K) by nlinarith)
        (show A*(T+K) ≤ A*(T+(K+1)) by nlinarith)
      rw [← hsplit, ih]
      have hlast : ∑ x ∈ Finset.Ico (A*(T+K)) (A*(T+(K+1))), f x = 0 := by
        convert ftdm_raw_tile_zero A (T+K) f hA hperiod hzero using 1
      simp [hlast]

theorem ftdm_raw_aligned_interval_zero (A B C : ℕ) (f : ℕ → ℤ)
    (hA : 0 < A) (hB : A ∣ B) (hC : A ∣ C) (hBC : B ≤ C)
    (hperiod : ∀ x, f (x+A) = f x)
    (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    ∑ x ∈ Finset.Ico B C, f x = 0 := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨u, rfl⟩ := hC
  have htu : t ≤ u := Nat.le_of_mul_le_mul_left hBC hA
  have hu : u = t + (u-t) := by
    nlinarith [Nat.sub_add_cancel htu]
  rw [hu]
  exact ftdm_raw_aligned_block_zero A t (u-t) f hA hperiod hzero

/-- Removing complete periodic tiles leaves only the two physical slivers. -/
theorem ftdm_raw_discrepancy_on_slivers (A L U : ℕ) (f : ℕ → ℤ)
    (hA : 0 < A) (hLU : L ≤ U)
    (hperiod : ∀ x, f (x+A) = f x)
    (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    (∑ x ∈ Finset.Ico L U, f x) =
      (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U), f x) +
      (∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x) := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  have hmiddle :
      ∑ x ∈ Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U), f x = 0 := by
    by_cases hmid : ftdmLeftCut A L U < ftdmRightCut A L U
    · obtain ⟨ha,hb⟩ := ftdm_nonempty_middle_aligned A L U hA hLU hmid
      exact ftdm_raw_aligned_interval_zero A _ _ f hA ha hb hC hperiod hzero
    · have eq : ftdmLeftCut A L U = ftdmRightCut A L U := by
        linarith
      simp [eq]
  calc
    _ = (∑ x ∈ Finset.Ico L (ftdmRightCut A L U), f x) +
        ∑ x ∈ Finset.Ico (ftdmRightCut A L U) U, f x :=
      (Finset.sum_Ico_consecutive f (le_trans hL hC) hU).symm
    _ = _ := by
      rw [← Finset.sum_Ico_consecutive f hL hC, hmiddle]
      ring

/-- Moment conservation is a literal physical-address partition. -/
theorem ftdm_three_piece_moment (A L U k : ℕ)
    (hA : 0 < A) (hLU : L ≤ U) (rank : ℕ → ℕ) :
    geodeMoment (Finset.Ico L U) rank k =
      geodeMoment (Finset.Ico L (ftdmLeftCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmLeftCut A L U) (ftdmRightCut A L U)) rank k +
      geodeMoment (Finset.Ico (ftdmRightCut A L U) U) rank k := by
  obtain ⟨hL, hC, hU, _, _⟩ := ftdm_cut_bounds A L U hA hLU
  unfold geodeMoment
  calc
    _ = (∑ x ∈ Finset.Ico L (ftdmRightCut A L U),
          ((rank x).choose k : ℤ)) +
        ∑ x ∈ Finset.Ico (ftdmRightCut A L U) U,
          ((rank x).choose k : ℤ) :=
      (Finset.sum_Ico_consecutive (f := fun x => ((rank x).choose k : ℤ))
        (le_trans hL hC) hU).symm
    _ = _ := by
      rw [← Finset.sum_Ico_consecutive
        (f := fun x => ((rank x).choose k : ℤ)) hL hC]

theorem ftdm_chiral_moment_conservation (A L U k rail : ℕ)
    (hA : 0 < A) (hLU : L ≤ U) (rank : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico L U,
      if x % 4 = rail then ((rank x).choose k : ℤ) else 0) =
    (∑ x ∈ Finset.Ico L (ftdmLeftCut A L U),
      if x % 4 = rail then ((rank x).choose k : ℤ) else 0) +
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
        if x % 4 = rail then ((rank x).choose k : ℤ) else 0)
        (le_trans hL hC) hU).symm
    _ = _ := by
      rw [← Finset.sum_Ico_consecutive
        (f := fun x => if x % 4 = rail then ((rank x).choose k : ℤ) else 0)
        hL hC]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
