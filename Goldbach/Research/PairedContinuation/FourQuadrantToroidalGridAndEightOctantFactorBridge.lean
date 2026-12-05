module

public import Topologies.SignedCoordinateGridTopology
public import Topologies.SignedModularSignatures
public import Operations.OMC.SignedOMC5iBER_Arithmetic
public import Topologies.Domains.SignedIntegerDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge

open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
open ExactFlickerTheorem.Topologies.SignedModularSignatures
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains

@[expose] public section

/-!
# `24-M5` — 4-Quadrant `!0` Toroidal Grid, 8-Octant Factor Space & 3-Factor Cubic Closure Bridge
Pure discrete `ℕ / ℤ` opt-in `LAW-4` bridge (`0` edits to frozen `#130` / `#135` / `#136`):
1. Open negative-`Y` `FourQuadrantSignedGrid A` (`-(A : ℤ) < r_slot < A`), carry-free `!0` involution `(t, r) ↦ (-t, -r)`
   (`Q1 ++ ↔ Q3 --`), toroidal seam duality `(t, r) ↦ (t ± 1, r ∓ A)` (`Q1 ↔ Q4`, `Q3 ↔ Q2`), & `#135` 1-coboundary gauge;
2. 3D 8-octant factor space (`X = N, Y = LPF, Z = N/Y`, un-inverted `Z > 0`), `C_2^3` split into `4` even-parity `V_4`
   real-factor octants (`X = Y * Z`, primes on `Y = ±1 / Z = ±1`) vs `4` odd-parity paired-imaginary octants (`X = -Y * Z`,
   `(X, Y, Z) ↦ (-X, Y, Z)` matching `(iY)(iZ) = -YZ = -X` in `#136`), & 3-factor cubic closure (`gaussI^3`, Eisenstein `ω^3`,
   Hamilton `qI*qJ*qK = -1 ∧ qK*qJ*qI = 1`);
3. Compact Pillar-16 export bundle (`def`, not `abbrev`).
-/

-- SECTION 1: OPEN NEGATIVE-Y SPACE & 4-QUADRANT `!0` TOROIDAL GRID

/-- Open negative-`Y` 4-quadrant signed grid coordinate `(t_wave, r_slot) : ℤ × ℤ`. -/
structure FourQuadrantSignedGrid (A : ℕ) where
  t_wave : ℤ
  r_slot : ℤ
  h_valid : (A = 0 ∧ t_wave = 0 ∧ r_slot = 0) ∨ (0 < A ∧ -(A : ℤ) < r_slot ∧ r_slot < (A : ℤ))

/-- Exact linear coordinate reconstruction `A * t_wave + r_slot` on `ℤ`. -/
def fourQuadRecon {A : ℕ} (c : FourQuadrantSignedGrid A) : ℤ := (A : ℤ) * c.t_wave + c.r_slot
/-- Carry-free diagonal `!0` reflection `(t, r) ↦ (-t, -r)` preserving `FourQuadrantSignedGrid A`. -/
def fourQuadFlip {A : ℕ} (c : FourQuadrantSignedGrid A) : FourQuadrantSignedGrid A :=
  ⟨-c.t_wave, -c.r_slot, c.h_valid.elim
    (fun ⟨h0, ht, hr⟩ => Or.inl ⟨h0, ht.symm ▸ rfl, hr.symm ▸ rfl⟩)
    (fun ⟨hA, hlo, hhi⟩ => Or.inr ⟨hA, Int.neg_lt_neg hhi, Int.neg_neg (A : ℤ) ▸ Int.neg_lt_neg hlo⟩)⟩
/-- Canonical embedding of `#135.SignedGridCoord A` (`0 ≤ r_slot < A`) into `FourQuadrantSignedGrid A`. -/
def ofSignedGridCoordToFourQuad {A : ℕ} (c : SignedGridCoord A) : FourQuadrantSignedGrid A :=
  ⟨c.t_wave, (c.r_slot : ℤ), c.h_valid.elim
    (fun ⟨h0, ht, hr⟩ => Or.inl ⟨h0, ht, hr.symm ▸ rfl⟩)
    (fun ⟨hA, hlt⟩ => Or.inr ⟨hA,
      Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.natCast_pos.mpr hA)) (Int.natCast_nonneg c.r_slot),
      Int.ofNat_lt.mpr hlt⟩)⟩
/-- Downward toroidal seam shift `(t, r) ↦ (t + 1, r - A)` for `0 < A`, `0 < r` (`Q1 ↔ Q4`). -/
def fourQuadSeamDown {A : ℕ} (c : FourQuadrantSignedGrid A) (hA : 0 < A) (hr : 0 < c.r_slot) : FourQuadrantSignedGrid A :=
  ⟨c.t_wave + 1, c.r_slot - (A : ℤ), c.h_valid.elim
    (fun ⟨h0, _⟩ => False.elim (Nat.ne_of_gt hA h0))
    (fun ⟨_, _, hhi⟩ => Or.inr ⟨hA,
      by have h := Int.sub_lt_sub_right hr (A : ℤ); rw [Int.zero_sub] at h; exact h,
      by have h := Int.sub_lt_sub_left (Int.natCast_pos.mpr hA) c.r_slot; rw [Int.sub_zero] at h; exact Int.lt_trans h hhi⟩)⟩
/-- Upward toroidal seam shift `(t, r) ↦ (t - 1, r + A)` for `0 < A`, `r < 0` (`Q3 ↔ Q2`). -/
def fourQuadSeamUp {A : ℕ} (c : FourQuadrantSignedGrid A) (hA : 0 < A) (hr : c.r_slot < 0) : FourQuadrantSignedGrid A :=
  ⟨c.t_wave - 1, c.r_slot + (A : ℤ), c.h_valid.elim
    (fun ⟨h0, _⟩ => False.elim (Nat.ne_of_gt hA h0))
    (fun ⟨_, hlo, _⟩ => Or.inr ⟨hA,
      by have h := Int.add_lt_add_left (Int.natCast_pos.mpr hA) c.r_slot; rw [Int.add_zero] at h; exact Int.lt_trans hlo h,
      by have h := Int.add_lt_add_right hr (A : ℤ); rw [Int.zero_add] at h; exact h⟩)⟩
/-- Canonical 1-coboundary gauge projection onto `#135.SignedGridCoord A` (`(t - 1, r + A)` when `r < 0`). -/
def toSignedGridCoordOfFourQuad {A : ℕ} (c : FourQuadrantSignedGrid A) : SignedGridCoord A :=
  if hA : A = 0 then bangZeroGridCoord A
  else if hr : c.r_slot < 0 then
    have hlo : -(A : ℤ) < c.r_slot := (c.h_valid.resolve_left (fun h => hA h.1)).2.1
    have hnn : 0 ≤ c.r_slot + (A : ℤ) :=
      Int.le_of_lt (by have h := Int.add_lt_add_right hlo (A : ℤ); rw [Int.add_left_neg] at h; exact h)
    have hlt : c.r_slot + (A : ℤ) < (A : ℤ) := by have h := Int.add_lt_add_right hr (A : ℤ); rw [Int.zero_add] at h; exact h
    ⟨c.t_wave - 1, (c.r_slot + (A : ℤ)).toNat, Or.inr ⟨Nat.pos_of_ne_zero hA,
      Int.ofNat_lt.mp ((Int.toNat_of_nonneg hnn).symm ▸ hlt)⟩⟩
  else
    have hhi : c.r_slot < (A : ℤ) := (c.h_valid.resolve_left (fun h => hA h.1)).2.2
    ⟨c.t_wave, c.r_slot.toNat, Or.inr ⟨Nat.pos_of_ne_zero hA,
      Int.ofNat_lt.mp ((Int.toNat_of_nonneg (Int.not_lt.mp hr)).symm ▸ hhi)⟩⟩

private theorem fq_ext {A : ℕ} {a b : FourQuadrantSignedGrid A} (ht : a.t_wave = b.t_wave) (hr : a.r_slot = b.r_slot) : a = b := by
  cases a; cases b; cases ht; cases hr; rfl

private theorem signedGridCoord_eq_of_ofSignedGridCoord_eq {A : ℕ} (hA : 1 ≤ A)
    {c₁ c₂ : SignedGridCoord A} (heq : ofSignedGridCoord c₁ = ofSignedGridCoord c₂) : c₁ = c₂ := by
  have hA_ne : A ≠ 0 := Nat.ne_of_gt hA
  have hlt1 : c₁.r_slot < A := (c₁.h_valid.resolve_left (fun h => hA_ne h.1)).2
  have hlt2 : c₂.r_slot < A := (c₂.h_valid.resolve_left (fun h => hA_ne h.1)).2
  unfold ofSignedGridCoord at heq
  have hA_z : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hA
  have hr1_lt : (c₁.r_slot : ℤ) < (A : ℤ) := Int.ofNat_lt.mpr hlt1
  have hr2_lt : (c₂.r_slot : ℤ) < (A : ℤ) := Int.ofNat_lt.mpr hlt2
  have ht_eq : c₁.t_wave = c₂.t_wave := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : c₁.t_wave + 1 ≤ c₂.t_wave := hlt; nlinarith [Int.natCast_nonneg c₁.r_slot, Int.natCast_nonneg c₂.r_slot]
    · have : c₂.t_wave + 1 ≤ c₁.t_wave := hgt; nlinarith [Int.natCast_nonneg c₁.r_slot, Int.natCast_nonneg c₂.r_slot]
  have hr_eq : c₁.r_slot = c₂.r_slot :=
    Nat.cast_injective (show (c₁.r_slot : ℤ) = (c₂.r_slot : ℤ) by rw [ht_eq] at heq; linarith)
  cases c₁; cases c₂; simp only [SignedGridCoord.mk.injEq] at ht_eq hr_eq ⊢; exact ⟨ht_eq, hr_eq⟩

private theorem ofSignedGridCoord_toSignedGridCoordOfFourQuad {A : ℕ} (hA : 1 ≤ A)
    (c : FourQuadrantSignedGrid A) : ofSignedGridCoord (toSignedGridCoordOfFourQuad c) = fourQuadRecon c := by
  have hA_ne : A ≠ 0 := Nat.ne_of_gt hA
  unfold toSignedGridCoordOfFourQuad ofSignedGridCoord fourQuadRecon
  rw [dite_eq_right (fun h => False.elim (hA_ne h))]; split_ifs with hr
  · have hlo : -(A : ℤ) < c.r_slot := (c.h_valid.resolve_left (fun h => hA_ne h.1)).2.1
    dsimp only; rw [Int.toNat_of_nonneg (by linarith)]; ring
  · dsimp only; rw [Int.toNat_of_nonneg (not_lt.mp hr)]

/-- **Carry-Free Diagonal `!0` Reflection on `FourQuadrantSignedGrid A`:**
    `(t, r) ↦ (-t, -r)` is strictly involutive, negates `fourQuadRecon` (matching `#136.bangZeroOMCComplement`),
    and reflects `Q1 (++) ↔ Q3 (--)` with ZERO `-1` carry distortion (contrasting `#135.bangZero_grid_reflection_split`). -/
theorem fourQuad_diagonal_bangZero_flip_involutive {A : ℕ} (c : FourQuadrantSignedGrid A) :
    fourQuadFlip (fourQuadFlip c) = c ∧ (fourQuadFlip c).t_wave = -c.t_wave ∧ (fourQuadFlip c).r_slot = -c.r_slot ∧
    fourQuadRecon (fourQuadFlip c) = -fourQuadRecon c ∧
    fourQuadRecon (fourQuadFlip c) = bangZeroOMCComplement (fourQuadRecon c) ∧
    ((0 < c.t_wave ∧ 0 < c.r_slot) ↔ ((fourQuadFlip c).t_wave < 0 ∧ (fourQuadFlip c).r_slot < 0)) ∧
    ((c.t_wave < 0 ∧ c.r_slot < 0) ↔ (0 < (fourQuadFlip c).t_wave ∧ 0 < (fourQuadFlip c).r_slot)) :=
  ⟨by apply fq_ext <;> (unfold fourQuadFlip; simp), rfl, rfl,
    by unfold fourQuadRecon fourQuadFlip; dsimp only; ring,
    by rw [bangZeroOMCComplement_eq_neg]; unfold fourQuadRecon fourQuadFlip; dsimp only; ring,
    by unfold fourQuadFlip; dsimp only; exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩,
    by unfold fourQuadFlip; dsimp only; exact ⟨fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩⟩

/-- **4-Quadrant Toroidal Seam Duality & `#135` 1-Coboundary Gauge Equivalence:**
    `fourQuadSeamDown` (`Q1 → Q4`) & `fourQuadSeamUp` (`Q3 → Q2`) preserve `fourQuadRecon` as mutual inverses,
    induce an exact 1-coboundary gauge equivalence with `#135.toSignedGridCoord`, and map carry-free `fourQuadFlip`
    onto `#135`'s clamped `-1`-carry reflection `toSignedGridCoord A (-x)` on nonzero slots. -/
theorem fourQuad_toroidal_seam_duality {A : ℕ} (hA : 1 ≤ A) :
    let hA_pos : 0 < A := hA
    (∀ (c : FourQuadrantSignedGrid A) (hr : 0 < c.r_slot), fourQuadRecon (fourQuadSeamDown c hA_pos hr) = fourQuadRecon c ∧
      (fourQuadSeamDown c hA_pos hr).r_slot < 0 ∧
      (0 < c.t_wave → 0 < (fourQuadSeamDown c hA_pos hr).t_wave ∧ (fourQuadSeamDown c hA_pos hr).r_slot < 0) ∧
      ∀ hr' : (fourQuadSeamDown c hA_pos hr).r_slot < 0, fourQuadSeamUp (fourQuadSeamDown c hA_pos hr) hA_pos hr' = c) ∧
    (∀ (c : FourQuadrantSignedGrid A) (hr : c.r_slot < 0), fourQuadRecon (fourQuadSeamUp c hA_pos hr) = fourQuadRecon c ∧
      0 < (fourQuadSeamUp c hA_pos hr).r_slot ∧
      (c.t_wave < 0 → (fourQuadSeamUp c hA_pos hr).t_wave < 0 ∧ 0 < (fourQuadSeamUp c hA_pos hr).r_slot) ∧
      ∀ hr' : 0 < (fourQuadSeamUp c hA_pos hr).r_slot, fourQuadSeamDown (fourQuadSeamUp c hA_pos hr) hA_pos hr' = c) ∧
    (∀ n : ℤ, fourQuadRecon (ofSignedGridCoordToFourQuad (toSignedGridCoord A n)) = n ∧
      ofSignedGridCoord (toSignedGridCoord A n) = n) ∧
    (∀ c : FourQuadrantSignedGrid A, ofSignedGridCoord (toSignedGridCoordOfFourQuad c) = fourQuadRecon c ∧
      toSignedGridCoordOfFourQuad c = toSignedGridCoord A (fourQuadRecon c)) ∧
    (∀ x : ℤ, 0 < (toSignedGridCoord A x).r_slot →
      let f := fourQuadFlip (ofSignedGridCoordToFourQuad (toSignedGridCoord A x))
      f.r_slot < 0 ∧ ∀ hf : f.r_slot < 0, fourQuadSeamUp f hA_pos hf = ofSignedGridCoordToFourQuad (toSignedGridCoord A (-x))) := by
  dsimp only; have hA_ne : A ≠ 0 := Nat.ne_of_gt hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hr; have hhi : c.r_slot < (A : ℤ) := (c.h_valid.resolve_left (fun h => hA_ne h.1)).2.2
    exact ⟨by unfold fourQuadRecon fourQuadSeamDown; dsimp only; ring, by unfold fourQuadSeamDown; dsimp only; linarith,
      fun ht => by unfold fourQuadSeamDown; dsimp only; exact ⟨by linarith, by linarith⟩,
      fun _ => by apply fq_ext <;> (unfold fourQuadSeamUp fourQuadSeamDown; dsimp only; ring)⟩
  · intro c hr; have hlo : -(A : ℤ) < c.r_slot := (c.h_valid.resolve_left (fun h => hA_ne h.1)).2.1
    exact ⟨by unfold fourQuadRecon fourQuadSeamUp; dsimp only; ring, by unfold fourQuadSeamUp; dsimp only; linarith,
      fun ht => by unfold fourQuadSeamUp; dsimp only; exact ⟨by linarith, by linarith⟩,
      fun _ => by apply fq_ext <;> (unfold fourQuadSeamDown fourQuadSeamUp; dsimp only; ring)⟩
  · intro n; have hrec := ofSignedGridCoord_toSignedGridCoord hA n
    exact ⟨by unfold fourQuadRecon ofSignedGridCoordToFourQuad; exact hrec, hrec⟩
  · intro c; have hrec := ofSignedGridCoord_toSignedGridCoordOfFourQuad hA c
    exact ⟨hrec, signedGridCoord_eq_of_ofSignedGridCoord_eq hA (by rw [hrec, ofSignedGridCoord_toSignedGridCoord hA])⟩
  · intro x hpos
    have hr_neg : (fourQuadFlip (ofSignedGridCoordToFourQuad (toSignedGridCoord A x))).r_slot < 0 := by
      unfold fourQuadFlip ofSignedGridCoordToFourQuad; dsimp only; linarith [Int.natCast_pos.mpr hpos]
    refine ⟨hr_neg, fun hf => ?_⟩
    have hsplit := (bangZero_grid_reflection_split hA x).2 hpos
    have hlt : (toSignedGridCoord A x).r_slot < A := ((toSignedGridCoord A x).h_valid.resolve_left (fun h => hA_ne h.1)).2
    exact fq_ext (by unfold fourQuadSeamUp fourQuadFlip ofSignedGridCoordToFourQuad; dsimp only; linarith [hsplit.1])
      (by unfold fourQuadSeamUp fourQuadFlip ofSignedGridCoordToFourQuad; dsimp only; rw [hsplit.2, Int.ofNat_sub hlt.le]; ring)

/-- **Exact Toroidal Fiber Equivalence:** two `FourQuadrantSignedGrid A` points (`1 ≤ A`) reconstruct to
    the same integer iff they are equal or linked by a single toroidal seam shift (`fourQuadSeamDown`/`Up`). -/
theorem fourQuad_recon_eq_iff_seam_equiv {A : ℕ} (hA : 1 ≤ A) (c₁ c₂ : FourQuadrantSignedGrid A) :
    fourQuadRecon c₁ = fourQuadRecon c₂ ↔
      c₁ = c₂ ∨ (∃ hr : 0 < c₁.r_slot, c₂ = fourQuadSeamDown c₁ hA hr) ∨
        (∃ hr : c₁.r_slot < 0, c₂ = fourQuadSeamUp c₁ hA hr) := by
  have hA_ne : A ≠ 0 := Nat.ne_of_gt hA
  constructor
  · intro heq; unfold fourQuadRecon at heq
    have h1 := (c₁.h_valid.resolve_left (fun h => hA_ne h.1)).2
    have h2 := (c₂.h_valid.resolve_left (fun h => hA_ne h.1)).2
    have hA_z : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hA
    set d : ℤ := c₂.t_wave - c₁.t_wave
    have hd_mul : (A : ℤ) * d = c₁.r_slot - c₂.r_slot := by dsimp only [d]; linarith
    have hd_lo : -1 ≤ d := by nlinarith
    have hd_hi : d ≤ 1 := by nlinarith
    set k : ℕ := (d + 1).toNat
    have hk_eq : (k : ℤ) = d + 1 := Int.toNat_of_nonneg (by linarith)
    have hk_lt : k < 3 := by exact_mod_cast (show (k : ℤ) < 3 by linarith)
    rcases k with _ | _ | _ | k'
    · push_cast at hk_eq; have hd1 : d = -1 := (by linarith); rw [hd1] at hd_mul
      exact Or.inr (Or.inr ⟨by linarith, by apply fq_ext <;> (unfold fourQuadSeamUp; dsimp only [d] at hd1 ⊢; linarith)⟩)
    · push_cast at hk_eq; have hd0 : d = 0 := (by linarith); rw [hd0] at hd_mul
      exact Or.inl (by apply fq_ext <;> (dsimp only [d] at hd0 ⊢; linarith))
    · push_cast at hk_eq; have hd1 : d = 1 := (by linarith); rw [hd1] at hd_mul
      exact Or.inr (Or.inl ⟨by linarith, by apply fq_ext <;> (unfold fourQuadSeamDown; dsimp only [d] at hd1 ⊢; linarith)⟩)
    · exfalso; linarith
  · rintro (rfl | ⟨hr, rfl⟩ | ⟨hr, rfl⟩) <;> [rfl; (unfold fourQuadRecon fourQuadSeamDown; dsimp only; ring);
      (unfold fourQuadRecon fourQuadSeamUp; dsimp only; ring)]

-- SECTION 2: 3D 8-OCTANT FACTOR SPACE & 3-FACTOR CUBIC CLOSURE SPLIT

/-- Octant sign triple, parity, `C_2^3` product, un-inverted-`Z` `X`-flip, paired Gaussian lift, and `4 + 4` `V_4` cosets. -/
def octantSignTriple (X Y Z : ℤ) : ℤ × ℤ × ℤ :=
  ((signedNatPointOfInt X).sign, (signedNatPointOfInt Y).sign, (signedNatPointOfInt Z).sign)
def octantParity (s : ℤ × ℤ × ℤ) : ℤ := s.1 * s.2.1 * s.2.2
def octantMul (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)
def octantXFlip (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-p.1, p.2.1, p.2.2)
def pairedImagLift (Y Z : ℤ) : GaussInt × GaussInt := (gaussI * ⟨Y, 0⟩, gaussI * ⟨Z, 0⟩)
def evenParityOctants : List (ℤ × ℤ × ℤ) := [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
def oddParityOctants : List (ℤ × ℤ × ℤ) := [(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
def allEightOctants : List (ℤ × ℤ × ℤ) := evenParityOctants ++ oddParityOctants

private theorem sign_of_pos {x : ℤ} (h : 0 < x) : (signedNatPointOfInt x).sign = 1 := by
  unfold signedNatPointOfInt; dsimp only; rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_gt h)]
private theorem sign_of_neg {x : ℤ} (h : x < 0) : (signedNatPointOfInt x).sign = -1 := by
  unfold signedNatPointOfInt; dsimp only; rw [ite_eq_left h]
private theorem sign_neg_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    (signedNatPointOfInt (-x)).sign = -(signedNatPointOfInt x).sign := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_of_neg h, sign_of_pos (by linarith)]; ring
  · rw [sign_of_pos h, sign_of_neg (by linarith)]
private theorem int_eq_one_or_neg_one_of_natAbs_eq_one {z : ℤ} (h : z.natAbs = 1) : z = 1 ∨ z = -1 := by
  rcases Int.natAbs_eq z with hpos | hneg
  · exact Or.inl (by rw [hpos, h]; rfl)
  · exact Or.inr (by rw [hneg, h]; rfl)

/-- **`C_2^3` 8-Octant `V_4` Coset Partition:** `evenParityOctants` (`length = 4`, `V_4` subgroup) and
    `oddParityOctants` (`length = 4`, odd coset) partition all `8` distinct octants and are swapped by `octantXFlip`. -/
theorem octant_eight_v4_coset_partition :
    evenParityOctants.length = 4 ∧ oddParityOctants.length = 4 ∧
    List.Disjoint evenParityOctants oddParityOctants ∧ allEightOctants.length = 8 ∧ allEightOctants.Nodup ∧
    (∀ a ∈ allEightOctants, octantMul a a = (1, 1, 1)) ∧
    (∀ a ∈ evenParityOctants, ∀ b ∈ evenParityOctants, octantMul a b ∈ evenParityOctants) ∧
    (∀ a ∈ evenParityOctants, octantParity a = 1 ∧ octantXFlip a ∈ oddParityOctants) ∧
    (∀ a ∈ oddParityOctants, octantParity a = -1 ∧ octantXFlip a ∈ evenParityOctants) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha hb; unfold evenParityOctants at ha; unfold oddParityOctants at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with h | h | h | h <;> simp at h
  · unfold allEightOctants evenParityOctants oddParityOctants; simp
  · intro a ha; unfold allEightOctants evenParityOctants oddParityOctants at ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp [octantMul]
  · intro a ha b hb; unfold evenParityOctants at ha hb ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp [octantMul]
  · intro a ha; unfold evenParityOctants at ha; unfold oddParityOctants
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> simp [octantParity, octantXFlip]
  · intro a ha; unfold oddParityOctants at ha; unfold evenParityOctants
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> simp [octantParity, octantXFlip]

/-- **3D 8-Octant Unit-Procession Factor Space (`X = N, Y = LPF, Z = N/Y`, Un-Inverted-`Z` Convention):**
    upper half-space (`Z > 0`) splits `X = Y * Z` (`Q1 +++ / Q3 --+`) vs `X = -Y * Z` (`Q2 -++ / Q4 +-+`);
    globally splits the `4` even-parity octants (primes on `Y = ±1 / Z = ±1`) vs `4` odd-parity octants,
    linked bijectively by `(X, Y, Z) ↦ (-X, Y, Z)` matching `(iY)(iZ) = -YZ = -X` in `#136` `GaussInt`. -/
theorem eightOctant_real_vs_paired_imaginary_lift {X Y Z : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    (0 < Z → X = Y * Z → (0 < X ∧ 0 < Y ∧ 0 < Z) ∨ (X < 0 ∧ Y < 0 ∧ 0 < Z)) ∧
    (0 < Z → X = -(Y * Z) → (X < 0 ∧ 0 < Y ∧ 0 < Z) ∨ (0 < X ∧ Y < 0 ∧ 0 < Z)) ∧
    (X = Y * Z → octantParity (octantSignTriple X Y Z) = 1 ∧ octantSignTriple X Y Z ∈ evenParityOctants) ∧
    (X = -(Y * Z) → octantParity (octantSignTriple X Y Z) = -1 ∧ octantSignTriple X Y Z ∈ oddParityOctants) ∧
    (X = Y * Z → Nat.Prime X.natAbs → Y = 1 ∨ Y = -1 ∨ Z = 1 ∨ Z = -1) ∧
    octantXFlip (octantXFlip (X, Y, Z)) = (X, Y, Z) ∧
    octantParity (octantSignTriple (-X) Y Z) = -octantParity (octantSignTriple X Y Z) ∧
    (X = Y * Z ↔ (octantXFlip (X, Y, Z)).1 = -((octantXFlip (X, Y, Z)).2.1 * (octantXFlip (X, Y, Z)).2.2)) ∧
    (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨-(Y * Z), 0⟩ ∧
    (X = Y * Z → (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨(octantXFlip (X, Y, Z)).1, 0⟩ ∧
      (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨bangZeroOMCComplement X, 0⟩) := by
  have hlhs : (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨-(Y * Z), 0⟩ := by
    unfold pairedImagLift; ext <;> (simp only [gaussI, gauss_mul_re, gauss_mul_im]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, by unfold octantXFlip; simp, ?_, ?_, hlhs, ?_⟩
  · intro hZp hmul; rcases lt_or_gt_of_ne hY with hYn | hYp <;> [exact Or.inr ⟨by nlinarith, hYn, hZp⟩; exact Or.inl ⟨by nlinarith, hYp, hZp⟩]
  · intro hZp hmul; rcases lt_or_gt_of_ne hY with hYn | hYp <;> [exact Or.inr ⟨by nlinarith, hYn, hZp⟩; exact Or.inl ⟨by nlinarith, hYp, hZp⟩]
  · intro hmul; unfold octantSignTriple octantParity evenParityOctants
    rcases lt_or_gt_of_ne hY with hYn | hYp <;> rcases lt_or_gt_of_ne hZ with hZn | hZp
    · rw [sign_of_pos (show 0 < X by nlinarith), sign_of_neg hYn, sign_of_neg hZn]; simp
    · rw [sign_of_neg (show X < 0 by nlinarith), sign_of_neg hYn, sign_of_pos hZp]; simp
    · rw [sign_of_neg (show X < 0 by nlinarith), sign_of_pos hYp, sign_of_neg hZn]; simp
    · rw [sign_of_pos (show 0 < X by nlinarith), sign_of_pos hYp, sign_of_pos hZp]; simp
  · intro hmul; unfold octantSignTriple octantParity oddParityOctants
    rcases lt_or_gt_of_ne hY with hYn | hYp <;> rcases lt_or_gt_of_ne hZ with hZn | hZp
    · rw [sign_of_neg (show X < 0 by nlinarith), sign_of_neg hYn, sign_of_neg hZn]; simp
    · rw [sign_of_pos (show 0 < X by nlinarith), sign_of_neg hYn, sign_of_pos hZp]; simp
    · rw [sign_of_pos (show 0 < X by nlinarith), sign_of_pos hYp, sign_of_neg hZn]; simp
    · rw [sign_of_neg (show X < 0 by nlinarith), sign_of_pos hYp, sign_of_pos hZp]; simp
  · intro hmul hprime; have habs : X.natAbs = Y.natAbs * Z.natAbs := by rw [hmul, Int.natAbs_mul]
    rcases hprime.eq_one_or_self_of_dvd Y.natAbs ⟨Z.natAbs, habs⟩ with hY1 | hYX
    · rcases int_eq_one_or_neg_one_of_natAbs_eq_one hY1 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · have h1 : X.natAbs * 1 = X.natAbs * Z.natAbs := by rw [mul_one]; exact hYX ▸ habs
      rcases int_eq_one_or_neg_one_of_natAbs_eq_one (Nat.mul_left_cancel hprime.pos h1).symm with rfl | rfl <;>
        [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
  · unfold octantParity octantSignTriple; dsimp only; rw [sign_neg_of_ne_zero hX]; ring
  · unfold octantXFlip; dsimp only; exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro hmul; rw [hlhs, ← hmul, bangZeroOMCComplement_eq_neg]; exact ⟨rfl, rfl⟩

/-- Pure-discrete `ℤ × ℤ` Eisenstein addition, multiplication, and primitive cube root `ω := (0, 1)`. -/
def eisenAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eisenUnit : ℤ × ℤ := (0, 1)

/-- Pure-discrete integer Hamilton quaternions `a + bi + cj + dk` (`a, b, c, d : ℤ`). -/
structure IntQuat where
  re : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
def qI : IntQuat := ⟨0, 1, 0, 0⟩
def qJ : IntQuat := ⟨0, 0, 1, 0⟩
def qK : IntQuat := ⟨0, 0, 0, 1⟩
def quatMul (a b : IntQuat) : IntQuat :=
  ⟨a.re * b.re - a.i * b.i - a.j * b.j - a.k * b.k, a.re * b.i + a.i * b.re + a.j * b.k - a.k * b.j,
   a.re * b.j - a.i * b.k + a.j * b.re + a.k * b.i, a.re * b.k + a.i * b.j - a.j * b.i + a.k * b.re⟩
def quatNormSq (a : IntQuat) : ℤ := a.re * a.re + a.i * a.i + a.j * a.j + a.k * a.k
instance : One IntQuat := ⟨⟨1, 0, 0, 0⟩⟩
instance : Neg IntQuat := ⟨fun a => ⟨-a.re, -a.i, -a.j, -a.k⟩⟩
instance : Mul IntQuat := ⟨quatMul⟩
private theorem quat_ext {a b : IntQuat} (hr : a.re = b.re) (hi : a.i = b.i) (hj : a.j = b.j) (hk : a.k = b.k) : a = b := by
  cases a; cases b; cases hr; cases hi; cases hj; cases hk; rfl
private theorem quat_mul_re (a b : IntQuat) : (a * b).re = a.re * b.re - a.i * b.i - a.j * b.j - a.k * b.k := rfl
private theorem quat_mul_i  (a b : IntQuat) : (a * b).i  = a.re * b.i + a.i * b.re + a.j * b.k - a.k * b.j := rfl
private theorem quat_mul_j  (a b : IntQuat) : (a * b).j  = a.re * b.j - a.i * b.k + a.j * b.re + a.k * b.i := rfl
private theorem quat_mul_k  (a b : IntQuat) : (a * b).k  = a.re * b.k + a.i * b.j - a.j * b.i + a.k * b.re := rfl

/-- Associativity and Euler four-square norm multiplicativity of discrete integer Hamilton quaternions. -/
theorem intQuat_mul_assoc_and_normSq (a b c : IntQuat) :
    (a * b) * c = a * (b * c) ∧ quatNormSq (a * b) = quatNormSq a * quatNormSq b :=
  ⟨by apply quat_ext <;> (simp only [quat_mul_re, quat_mul_i, quat_mul_j, quat_mul_k]; ring),
   by unfold quatNormSq; simp only [quat_mul_re, quat_mul_i, quat_mul_j, quat_mul_k]; ring⟩

/-- **Pure-Discrete 3-Factor Cubic Closure Split (`GaussInt` vs Eisenstein `ℤ × ℤ` vs Hamilton `IntQuat`):**
    (1) `gaussI ^ 3 = -gaussI` keeps 3-factor products purely imaginary;
    (2) Eisenstein `ω^2 + ω + 1 = 0 ∧ ω^3 = (1, 0)` closes 3-factor products commutatively to `(abc, 0)`;
    (3) Hamilton `IntQuat` obeys `qI * qJ = qK`, `qJ * qK = qI`, `qK * qI = qJ`, `qI^2 = qJ^2 = qK^2 = -1`,
        AND **`qI * qJ * qK = -1 ∧ qK * qJ * qI = 1`** (non-commutative chiral 3-factor sign split!). -/
theorem threeFactor_cubic_closure_split_discrete :
    (gaussI ^ 3 = -gaussI ∧ gaussI * (gaussI * gaussI) = -gaussI ∧
      ∀ a b c : ℤ, (gaussI * ⟨a, 0⟩) * (gaussI * ⟨b, 0⟩) * (gaussI * ⟨c, 0⟩) = ⟨0, -(a * b * c)⟩) ∧
    (eisenAdd (eisenAdd (eisenMul eisenUnit eisenUnit) eisenUnit) (1, 0) = (0, 0) ∧
      eisenMul (eisenMul eisenUnit eisenUnit) eisenUnit = (1, 0) ∧
      ∀ a b c : ℤ, eisenMul (eisenMul (0, a) (0, b)) (0, c) = (a * b * c, 0)) ∧
    (qI * qJ = qK ∧ qJ * qK = qI ∧ qK * qI = qJ ∧
      qI * qI = -1 ∧ qJ * qJ = -1 ∧ qK * qK = -1 ∧ qI * qJ * qK = -1 ∧ qK * qJ * qI = 1 ∧
      ∀ a b c : ℤ, (⟨0, a, 0, 0⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, 0, 0, c⟩ = ⟨-(a * b * c), 0, 0, 0⟩ ∧
        (⟨0, 0, 0, c⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, a, 0, 0⟩ = ⟨a * b * c, 0, 0, 0⟩) :=
  ⟨⟨by rw [pow_succ, pow_two, gaussI_sq]; ring, by rw [← mul_assoc, gaussI_sq]; ring,
      fun a b c => by ext <;> (simp only [gaussI, gauss_mul_re, gauss_mul_im]; ring)⟩,
    ⟨rfl, rfl, fun a b c => by unfold eisenMul; ext <;> dsimp only <;> ring⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a b c =>
      ⟨by apply quat_ext <;> (simp only [quat_mul_re, quat_mul_i, quat_mul_j, quat_mul_k]; ring),
       by apply quat_ext <;> (simp only [quat_mul_re, quat_mul_i, quat_mul_j, quat_mul_k]; ring)⟩⟩⟩

-- SECTION 3: COMPACT PILLAR-16 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-16 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar16FourQuadrantEightOctantBundle : Prop :=
  (∀ {A : ℕ} (c : FourQuadrantSignedGrid A), fourQuadFlip (fourQuadFlip c) = c ∧ (fourQuadFlip c).t_wave = -c.t_wave ∧
    (fourQuadFlip c).r_slot = -c.r_slot ∧ fourQuadRecon (fourQuadFlip c) = -fourQuadRecon c ∧
    fourQuadRecon (fourQuadFlip c) = bangZeroOMCComplement (fourQuadRecon c) ∧
    ((0 < c.t_wave ∧ 0 < c.r_slot) ↔ ((fourQuadFlip c).t_wave < 0 ∧ (fourQuadFlip c).r_slot < 0)) ∧
    ((c.t_wave < 0 ∧ c.r_slot < 0) ↔ (0 < (fourQuadFlip c).t_wave ∧ 0 < (fourQuadFlip c).r_slot))) ∧
  (∀ {A : ℕ} (hA : 1 ≤ A),
    (∀ (c : FourQuadrantSignedGrid A) (hr : 0 < c.r_slot), fourQuadRecon (fourQuadSeamDown c hA hr) = fourQuadRecon c ∧
      (fourQuadSeamDown c hA hr).r_slot < 0 ∧ (0 < c.t_wave → 0 < (fourQuadSeamDown c hA hr).t_wave ∧ (fourQuadSeamDown c hA hr).r_slot < 0) ∧
      ∀ hr' : (fourQuadSeamDown c hA hr).r_slot < 0, fourQuadSeamUp (fourQuadSeamDown c hA hr) hA hr' = c) ∧
    (∀ (c : FourQuadrantSignedGrid A) (hr : c.r_slot < 0), fourQuadRecon (fourQuadSeamUp c hA hr) = fourQuadRecon c ∧
      0 < (fourQuadSeamUp c hA hr).r_slot ∧ (c.t_wave < 0 → (fourQuadSeamUp c hA hr).t_wave < 0 ∧ 0 < (fourQuadSeamUp c hA hr).r_slot) ∧
      ∀ hr' : 0 < (fourQuadSeamUp c hA hr).r_slot, fourQuadSeamDown (fourQuadSeamUp c hA hr) hA hr' = c) ∧
    (∀ n : ℤ, fourQuadRecon (ofSignedGridCoordToFourQuad (toSignedGridCoord A n)) = n ∧ ofSignedGridCoord (toSignedGridCoord A n) = n) ∧
    (∀ c : FourQuadrantSignedGrid A, ofSignedGridCoord (toSignedGridCoordOfFourQuad c) = fourQuadRecon c ∧
      toSignedGridCoordOfFourQuad c = toSignedGridCoord A (fourQuadRecon c)) ∧
    (∀ x : ℤ, 0 < (toSignedGridCoord A x).r_slot → let f := fourQuadFlip (ofSignedGridCoordToFourQuad (toSignedGridCoord A x))
      f.r_slot < 0 ∧ ∀ hf : f.r_slot < 0, fourQuadSeamUp f hA hf = ofSignedGridCoordToFourQuad (toSignedGridCoord A (-x)))) ∧
  (∀ {A : ℕ} (hA : 1 ≤ A) (c₁ c₂ : FourQuadrantSignedGrid A), fourQuadRecon c₁ = fourQuadRecon c₂ ↔
    c₁ = c₂ ∨ (∃ hr : 0 < c₁.r_slot, c₂ = fourQuadSeamDown c₁ hA hr) ∨ (∃ hr : c₁.r_slot < 0, c₂ = fourQuadSeamUp c₁ hA hr)) ∧
  (evenParityOctants.length = 4 ∧ oddParityOctants.length = 4 ∧ List.Disjoint evenParityOctants oddParityOctants ∧
    allEightOctants.length = 8 ∧ allEightOctants.Nodup ∧ (∀ a ∈ allEightOctants, octantMul a a = (1, 1, 1)) ∧
    (∀ a ∈ evenParityOctants, ∀ b ∈ evenParityOctants, octantMul a b ∈ evenParityOctants) ∧
    (∀ a ∈ evenParityOctants, octantParity a = 1 ∧ octantXFlip a ∈ oddParityOctants) ∧
    (∀ a ∈ oddParityOctants, octantParity a = -1 ∧ octantXFlip a ∈ evenParityOctants)) ∧
  (∀ {X Y Z : ℤ}, X ≠ 0 → Y ≠ 0 → Z ≠ 0 → (0 < Z → X = Y * Z → (0 < X ∧ 0 < Y ∧ 0 < Z) ∨ (X < 0 ∧ Y < 0 ∧ 0 < Z)) ∧
    (0 < Z → X = -(Y * Z) → (X < 0 ∧ 0 < Y ∧ 0 < Z) ∨ (0 < X ∧ Y < 0 ∧ 0 < Z)) ∧
    (X = Y * Z → octantParity (octantSignTriple X Y Z) = 1 ∧ octantSignTriple X Y Z ∈ evenParityOctants) ∧
    (X = -(Y * Z) → octantParity (octantSignTriple X Y Z) = -1 ∧ octantSignTriple X Y Z ∈ oddParityOctants) ∧
    (X = Y * Z → Nat.Prime X.natAbs → Y = 1 ∨ Y = -1 ∨ Z = 1 ∨ Z = -1) ∧ octantXFlip (octantXFlip (X, Y, Z)) = (X, Y, Z) ∧
    octantParity (octantSignTriple (-X) Y Z) = -octantParity (octantSignTriple X Y Z) ∧
    (X = Y * Z ↔ (octantXFlip (X, Y, Z)).1 = -((octantXFlip (X, Y, Z)).2.1 * (octantXFlip (X, Y, Z)).2.2)) ∧
    (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨-(Y * Z), 0⟩ ∧
    (X = Y * Z → (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨(octantXFlip (X, Y, Z)).1, 0⟩ ∧
      (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨bangZeroOMCComplement X, 0⟩)) ∧
  (∀ a b c : IntQuat, (a * b) * c = a * (b * c) ∧ quatNormSq (a * b) = quatNormSq a * quatNormSq b) ∧
  ((gaussI ^ 3 = -gaussI ∧ gaussI * (gaussI * gaussI) = -gaussI ∧
      ∀ a b c : ℤ, (gaussI * ⟨a, 0⟩) * (gaussI * ⟨b, 0⟩) * (gaussI * ⟨c, 0⟩) = ⟨0, -(a * b * c)⟩) ∧
    (eisenAdd (eisenAdd (eisenMul eisenUnit eisenUnit) eisenUnit) (1, 0) = (0, 0) ∧
      eisenMul (eisenMul eisenUnit eisenUnit) eisenUnit = (1, 0) ∧
      ∀ a b c : ℤ, eisenMul (eisenMul (0, a) (0, b)) (0, c) = (a * b * c, 0)) ∧
    (qI * qJ = qK ∧ qJ * qK = qI ∧ qK * qI = qJ ∧ qI * qI = -1 ∧ qJ * qJ = -1 ∧ qK * qK = -1 ∧ qI * qJ * qK = -1 ∧ qK * qJ * qI = 1 ∧
      ∀ a b c : ℤ, (⟨0, a, 0, 0⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, 0, 0, c⟩ = ⟨-(a * b * c), 0, 0, 0⟩ ∧
        (⟨0, 0, 0, c⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, a, 0, 0⟩ = ⟨a * b * c, 0, 0, 0⟩))

/-- Unconditional proof of `Pillar16FourQuadrantEightOctantBundle`. -/
theorem pillar16FourQuadrantEightOctantBundle_holds : Pillar16FourQuadrantEightOctantBundle :=
  ⟨fun c => fourQuad_diagonal_bangZero_flip_involutive c, fun hA => fourQuad_toroidal_seam_duality hA,
   fun hA c₁ c₂ => fourQuad_recon_eq_iff_seam_equiv hA c₁ c₂, octant_eight_v4_coset_partition,
   fun hX hY hZ => eightOctant_real_vs_paired_imaginary_lift hX hY hZ,
   intQuat_mul_assoc_and_normSq, threeFactor_cubic_closure_split_discrete⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
