module

public import Topologies.CoordinateGridTopology
public import Topologies.SignedModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology

@[expose] public section

open Topologies.CoordinateGridTopology
open Topologies.SignedModularSignatures

-- ============================================================================
-- SECTION 1: `!0`-ANCHORED SIGNED 2D COORDINATE GRID (`SignedGridCoord A`)
-- ============================================================================

/-- `!0`-Anchored Signed 2D Grid Coordinate `(t_wave : ℤ, r_slot : ℕ)`:
    - If `A = 0` (`!0` divide-by-zero modulus absorber), locks to `(0, 0)`.
    - If `A ≥ 1`, satisfies `x = A * t_wave + r_slot` with `0 ≤ r_slot < A`.
    - Positive Prefix `[1, A)` sits at `t_wave = 0`; `!0` origin `0` sits at `(0, 0)`;
      Negative Prefix `[-A + 1, -1]` sits at `t_wave = -1` with `r_slot = A - |x|`. -/
structure SignedGridCoord (A : ℕ) where
  t_wave : ℤ
  r_slot : ℕ
  h_valid : (A = 0 ∧ t_wave = 0 ∧ r_slot = 0) ∨ (0 < A ∧ r_slot < A)
  deriving DecidableEq, Repr

/-- Universal `!0` Zero-Anchor coordinate `(0, 0)`. -/
def bangZeroGridCoord (A : ℕ) : SignedGridCoord A :=
  if hA : A = 0 then
    ⟨0, 0, Or.inl ⟨hA, rfl, rfl⟩⟩
  else
    ⟨0, 0, Or.inr ⟨Nat.pos_of_ne_zero hA, Nat.pos_of_ne_zero hA⟩⟩

/-- Totalized encoder from `x : ℤ` into `SignedGridCoord A` with `!0` zero-modulus absorption. -/
def toSignedGridCoord (A : ℕ) (x : ℤ) : SignedGridCoord A :=
  if hA : A = 0 then
    ⟨0, 0, Or.inl ⟨hA, rfl, rfl⟩⟩
  else
    let hA_pos : 0 < A := Nat.pos_of_ne_zero hA
    have hA_int : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hA_pos
    have h_lt : (x % (A : ℤ)).toNat < A := by
      have h_nn : 0 ≤ x % (A : ℤ) := Int.emod_nonneg x (ne_of_gt hA_int)
      have h_ub : x % (A : ℤ) < (A : ℤ) := Int.emod_lt_of_pos x hA_int
      have h_eq : ((x % (A : ℤ)).toNat : ℤ) = x % (A : ℤ) := Int.toNat_of_nonneg h_nn
      exact_mod_cast (h_eq.symm ▸ h_ub)
    ⟨x / (A : ℤ), (x % (A : ℤ)).toNat, Or.inr ⟨hA_pos, h_lt⟩⟩

/-- Exact coordinate reconstruction `A * t_wave + r_slot` on `ℤ`. -/
def ofSignedGridCoord {A : ℕ} (c : SignedGridCoord A) : ℤ :=
  (A : ℤ) * c.t_wave + (c.r_slot : ℤ)

/-- Signed segment coordinate transport `(j, t) ↦ (j + h, t - h * γ)` across all of `ℤ`
    (lifting `#010`'s `transportWaveCosetPair` with zero `ℕ` truncation). -/
def transportSignedWaveCosetPair (γ j t h : ℤ) : ℤ × ℤ :=
  (j + h, t - h * γ)

theorem toSignedGridCoord_zero_modulus (x : ℤ) :
    toSignedGridCoord 0 x = bangZeroGridCoord 0 := rfl

theorem toSignedGridCoord_nonneg_compat {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (toSignedGridCoord A (n : ℤ)).t_wave = ((toGridCoord A hA n).t_wave : ℤ) ∧
    (toSignedGridCoord A (n : ℤ)).r_slot = (toGridCoord A hA n).r_slot := by
  have hA_ne : A ≠ 0 := by linarith
  unfold toSignedGridCoord toGridCoord
  simp only [hA_ne, ↓reduceDIte]
  have hdiv : (n : ℤ) / (A : ℤ) = ((n / A : ℕ) : ℤ) := by exact_mod_cast rfl
  have hmod : (n : ℤ) % (A : ℤ) = ((n % A : ℕ) : ℤ) := by exact_mod_cast rfl
  exact ⟨hdiv, by rw [hmod, Int.toNat_natCast]⟩

theorem ofSignedGridCoord_toSignedGridCoord {A : ℕ} (hA : 1 ≤ A) (x : ℤ) :
    ofSignedGridCoord (toSignedGridCoord A x) = x := by
  have hA_ne : A ≠ 0 := by linarith
  have hA_pos : 0 < A := by linarith
  unfold toSignedGridCoord ofSignedGridCoord
  simp only [hA_ne, ↓reduceDIte]
  have hrec := reconstruct_signedQRSignatureOf x A hA_pos
  unfold reconstructSignedCoord signedQRSignatureOf at hrec
  rw [ite_eq_right hA_ne] at hrec
  dsimp only at hrec
  linarith

theorem transportSignedWaveCosetPair_invariant (γ j t h : ℤ) :
    let p := transportSignedWaveCosetPair γ j t h
    γ * p.1 + p.2 = γ * j + t := by
  unfold transportSignedWaveCosetPair
  dsimp only
  ring

-- ============================================================================
-- SECTION 2: `!0` PARTIAL REFLECTION SPLIT & WAVE `-1` NEGATIVE PREFIX
-- ============================================================================

/-- **`!0` Partial Reflection Theorem on the Coordinate Grid:**
    - Zero-slot points (`r_slot = 0`) reflect symmetrically: `(t, 0) ↦ (-t, 0)`.
    - Non-zero-slot points (`0 < r_slot < A`) shift wave to `-t - 1` and flip slot to `A - r_slot`
      (mapping positive Prefix `[1, A)` at `t = 0` to Negative Prefix `[-A + 1, -1]` at `t = -1`). -/
theorem bangZero_grid_reflection_split {A : ℕ} (hA : 1 ≤ A) (x : ℤ) :
    let c := toSignedGridCoord A x
    let c_neg := toSignedGridCoord A (-x)
    (c.r_slot = 0 → c_neg.t_wave = -c.t_wave ∧ c_neg.r_slot = 0) ∧
    (0 < c.r_slot → c_neg.t_wave = -c.t_wave - 1 ∧ c_neg.r_slot = A - c.r_slot) := by
  dsimp only
  set c := toSignedGridCoord A x
  set c_neg := toSignedGridCoord A (-x)
  have hA_ne : A ≠ 0 := by linarith
  have hA_pos : 0 < A := by linarith
  have hrec := ofSignedGridCoord_toSignedGridCoord hA x
  unfold ofSignedGridCoord at hrec
  have hc_lt : c.r_slot < A := by
    rcases c.h_valid with ⟨h0, _⟩ | ⟨_, hlt⟩
    · exact False.elim (hA_ne h0)
    · exact hlt
  have hqr_neg : ∀ y : ℤ,
      (toSignedGridCoord A y).t_wave = (signedQRSignatureOf y A).quotient ∧
      (toSignedGridCoord A y).r_slot = (signedQRSignatureOf y A).remainder := fun y => by
    unfold toSignedGridCoord signedQRSignatureOf
    simp only [hA_ne, ↓reduceDIte, ↓reduceIte, and_self]
  constructor
  · intro hr0
    have hx : -x = -(c.t_wave * (A : ℤ)) := by
      have h1 : (A : ℤ) * c.t_wave = x := by rw [hr0, Nat.cast_zero, add_zero] at hrec; exact hrec
      linarith
    have hcar := signed_neg_zero_phase_carry c.t_wave A hA_pos
    obtain ⟨ht, hr⟩ := hqr_neg (-x)
    rw [ht, hr, hx, hcar]
    exact ⟨rfl, rfl⟩
  · intro hr_pos
    have hx : -x = -(c.t_wave * (A : ℤ) + (c.r_slot : ℤ)) := by linarith
    have hcar := signed_neg_nonzero_phase_carry c.t_wave A c.r_slot hr_pos hc_lt
    obtain ⟨ht, hr⟩ := hqr_neg (-x)
    rw [ht, hr, hx, hcar]
    exact ⟨rfl, rfl⟩

-- ============================================================================
-- SECTION 3: POLARIZED NEGATIVE-SQUARE MODULO CONFINEMENT LAWS (`0` `omega`)
-- ============================================================================

private theorem coprime_six_mod_six {m : ℕ} (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) :
    m % 6 = 1 ∨ m % 6 = 5 := by
  have hdm := Nat.div_add_mod m 6
  have hlt : m % 6 < 6 := Nat.mod_lt m (by norm_num)
  set r := m % 6
  rcases r with _ | _ | _ | _ | _ | _ | r'
  · exfalso; exact h2 (by rw [show m = 2 * (3 * (m / 6)) by linarith, Nat.mul_mod_right])
  · exact Or.inl rfl
  · exfalso; exact h2 (by rw [show m = 2 * (3 * (m / 6) + 1) by linarith, Nat.mul_mod_right])
  · exfalso; exact h3 (by rw [show m = 3 * (2 * (m / 6) + 1) by linarith, Nat.mul_mod_right])
  · exfalso; exact h2 (by rw [show m = 2 * (3 * (m / 6) + 2) by linarith, Nat.mul_mod_right])
  · exact Or.inr rfl
  · linarith

private theorem coprime_five_sq_mod_five {m : ℕ} (h5 : m % 5 ≠ 0) :
    (m * m) % 5 = 1 ∨ (m * m) % 5 = 4 := by
  have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
  rw [Nat.mul_mod]
  set r := m % 5
  rcases r with _ | _ | _ | _ | _ | r'
  · exact absurd rfl h5
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)
  · linarith

private theorem coprime_six_sq_mod_24 {m : ℕ} (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) :
    (m * m) % 24 = 1 := by
  have hdm := Nat.div_add_mod m 6
  rcases coprime_six_mod_six h2 h3 with h1 | h5
  · set q := m / 6
    have hm : m = 6 * q + 1 := by linarith
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · have hqm := Nat.div_add_mod q 2
      set t := q / 2
      have hq : q = 2 * t := by linarith
      rw [hm, hq, show (6 * (2 * t) + 1) * (6 * (2 * t) + 1) =
        24 * (6 * t * t + t) + 1 by ring, Nat.mul_add_mod]
    · have hqm := Nat.div_add_mod q 2
      set t := q / 2
      have hq : q = 2 * t + 1 := by linarith
      rw [hm, hq, show (6 * (2 * t + 1) + 1) * (6 * (2 * t + 1) + 1) =
        24 * (6 * t * t + 7 * t + 2) + 1 by ring, Nat.mul_add_mod]
  · set q := m / 6
    have hm : m = 6 * q + 5 := by linarith
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · have hqm := Nat.div_add_mod q 2
      set t := q / 2
      have hq : q = 2 * t := by linarith
      rw [hm, hq, show (6 * (2 * t) + 5) * (6 * (2 * t) + 5) =
        24 * (6 * t * t + 5 * t + 1) + 1 by ring, Nat.mul_add_mod]
    · have hqm := Nat.div_add_mod q 2
      set t := q / 2
      have hq : q = 2 * t + 1 := by linarith
      rw [hm, hq, show (6 * (2 * t + 1) + 5) * (6 * (2 * t + 1) + 5) =
        24 * (6 * t * t + 11 * t + 5) + 1 by ring, Nat.mul_add_mod]

/-- **Restricted Modulo Law 1 (Mod 4):**
    Every negative odd square `-((2k + 1)^2)` takes ONLY modulo value `3` mod `4`. -/
theorem neg_odd_sq_mod_four_eq_three (k : ℕ) :
    (-(((2 * k + 1) * (2 * k + 1) : ℕ) : ℤ)) % 4 = 3 := by
  have h_expand : -(((2 * k + 1) * (2 * k + 1) : ℕ) : ℤ) =
      3 + (-((k * (k + 1) : ℕ) : ℤ) - 1) * 4 := by
    push_cast; ring
  rw [h_expand, Int.add_mul_emod_self_right]
  norm_num

/-- **Restricted Modulo Law 2 (Mod 6, Mod 12, Mod 24):**
    Every negative square `-m^2` coprime to `6` takes ONLY `5 mod 6`, `11 mod 12`, and `23 mod 24`. -/
theorem neg_coprime_six_sq_mod_6_12_24 {m : ℕ} (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) :
    (-((m * m : ℕ) : ℤ)) % 6 = 5 ∧
    (-((m * m : ℕ) : ℤ)) % 12 = 11 ∧
    (-((m * m : ℕ) : ℤ)) % 24 = 23 := by
  have h24 : (m * m) % 24 = 1 := coprime_six_sq_mod_24 h2 h3
  have hdm := Nat.div_add_mod (m * m) 24
  rw [h24] at hdm
  set q := (m * m) / 24
  have hsq : ((m * m : ℕ) : ℤ) = 24 * (q : ℤ) + 1 := by exact_mod_cast hdm.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, show -(24 * (q : ℤ) + 1) = 5 + (-4 * (q : ℤ) - 1) * 6 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · rw [hsq, show -(24 * (q : ℤ) + 1) = 11 + (-2 * (q : ℤ) - 1) * 12 by ring,
      Int.add_mul_emod_self_right]; norm_num
  · rw [hsq, show -(24 * (q : ℤ) + 1) = 23 + (-(q : ℤ) - 1) * 24 by ring,
      Int.add_mul_emod_self_right]; norm_num

/-- **Restricted Modulo Law 3 (Mod 30 OMC Wheel & Mod 120 `5!` Lighthouse):**
    For `m` coprime to `30`, positive squares sit in `{1, 19} mod 30` and `{1, 49} mod 120`,
    while `!0`-reflected negative squares `-m^2` sit exclusively in `{11, 29} mod 30` and `{71, 119} mod 120`. -/
theorem neg_coprime_thirty_sq_mod_30_and_120 {m : ℕ}
    (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) (h5 : m % 5 ≠ 0) :
    ((-((m * m : ℕ) : ℤ)) % 30 = 11 ∨ (-((m * m : ℕ) : ℤ)) % 30 = 29) ∧
    ((-((m * m : ℕ) : ℤ)) % 120 = 71 ∨ (-((m * m : ℕ) : ℤ)) % 120 = 119) := by
  have h24 : (m * m) % 24 = 1 := coprime_six_sq_mod_24 h2 h3
  have h5sq : (m * m) % 5 = 1 ∨ (m * m) % 5 = 4 := coprime_five_sq_mod_five h5
  set y := (m * m) % 120
  have hy_lt : y < 120 := Nat.mod_lt (m * m) (by norm_num)
  have hy_dm := Nat.div_add_mod (m * m) 120
  have hy_mod24 : y % 24 = 1 := by
    have h1 : (m * m) % 24 = ((120 * ((m * m) / 120) + y) % 24) := by rw [hy_dm]
    rw [show 120 * ((m * m) / 120) + y = y + 24 * (5 * ((m * m) / 120)) by ring,
      Nat.add_mul_mod_self_left] at h1
    linarith
  have hy_mod5 : y % 5 = 1 ∨ y % 5 = 4 := by
    have h1 : (m * m) % 5 = ((120 * ((m * m) / 120) + y) % 5) := by rw [hy_dm]
    rw [show 120 * ((m * m) / 120) + y = y + 5 * (24 * ((m * m) / 120)) by ring,
      Nat.add_mul_mod_self_left] at h1
    rcases h5sq with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hy_div24_lt : y / 24 < 5 := by
    have hdm24 := Nat.div_add_mod y 24
    linarith
  have hy_eq_1_or_49 : y = 1 ∨ y = 49 := by
    have hdm24 := Nat.div_add_mod y 24
    rw [hy_mod24] at hdm24
    set q := y / 24
    rcases q with _ | _ | _ | _ | _ | q'
    · exact Or.inl (by linarith)
    · exfalso; have hy25 : y = 25 := by linarith
      rw [hy25] at hy_mod5; norm_num at hy_mod5
    · exact Or.inr (by linarith)
    · exfalso; have hy73 : y = 73 := by linarith
      rw [hy73] at hy_mod5; norm_num at hy_mod5
    · exfalso; have hy97 : y = 97 := by linarith
      rw [hy97] at hy_mod5; norm_num at hy_mod5
    · linarith
  have hsq120 : ((m * m : ℕ) : ℤ) = 120 * (((m * m) / 120 : ℕ) : ℤ) + (y : ℤ) := by
    exact_mod_cast hy_dm.symm
  rcases hy_eq_1_or_49 with hy1 | hy49
  · rw [hy1] at hsq120
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [hsq120, show -(120 * (((m * m) / 120 : ℕ) : ℤ) + (1 : ℕ)) =
        29 + (-4 * (((m * m) / 120 : ℕ) : ℤ) - 1) * 30 by push_cast; ring,
        Int.add_mul_emod_self_right]; norm_num
    · rw [hsq120, show -(120 * (((m * m) / 120 : ℕ) : ℤ) + (1 : ℕ)) =
        119 + (-(((m * m) / 120 : ℕ) : ℤ) - 1) * 120 by push_cast; ring,
        Int.add_mul_emod_self_right]; norm_num
  · rw [hy49] at hsq120
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [hsq120, show -(120 * (((m * m) / 120 : ℕ) : ℤ) + (49 : ℕ)) =
        11 + (-4 * (((m * m) / 120 : ℕ) : ℤ) - 2) * 30 by push_cast; ring,
        Int.add_mul_emod_self_right]; norm_num
    · rw [hsq120, show -(120 * (((m * m) / 120 : ℕ) : ℤ) + (49 : ℕ)) =
        71 + (-(((m * m) / 120 : ℕ) : ℤ) - 1) * 120 by push_cast; ring,
        Int.add_mul_emod_self_right]; norm_num

end

#print axioms toSignedGridCoord_zero_modulus
#print axioms toSignedGridCoord_nonneg_compat
#print axioms ofSignedGridCoord_toSignedGridCoord
#print axioms transportSignedWaveCosetPair_invariant
#print axioms bangZero_grid_reflection_split
#print axioms neg_odd_sq_mod_four_eq_three
#print axioms neg_coprime_six_sq_mod_6_12_24
#print axioms neg_coprime_thirty_sq_mod_30_and_120

end ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
