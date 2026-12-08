module

public import Topologies.ArithmeticTopologies
public import Mathlib.Data.Nat.Totient

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.ModularTopologies

@[expose] public section

/-- Complete quotient/residual coordinate `(q, r)` representing `q * d + r` (`ModularSignatureDirectArithmetic_v3`). -/
abbrev QRCoordinate : Type := ℕ × ℕ

def qrEncode (N d : ℕ) : QRCoordinate := (N / d, N % d)
def qrDecode (d : ℕ) (c : QRCoordinate) : ℕ := c.1 * d + c.2
def QRCanonical (d : ℕ) (c : QRCoordinate) : Prop := c.2 < d

/-- **`ModularProcession` (`#4` in 5UP Registry):** `(N, ⌊N / F⌋, N mod F)` and 5D Unit+Modular chart `(N, Y_U, Z_U, ⌊N/F⌋, N mod F)`. -/
def modularProcessionChart (N F : ℕ) : ℕ × ℕ × ℕ := (N, N / F, N % F)

def mod5DProcessionChart (N F : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (N, Domains.PvenDomains.unitYV4 N, Domains.PvenDomains.unitZV4 N, N / F, N % F)

/-- Direct carry-aware addition, normalized multiplication, rebase, borrow-subtraction, and cross-modulus operations. -/
def qrAdd (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
  (a.1 + b.1 + (a.2 + b.2) / d, (a.2 + b.2) % d)

def qrMul (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
  (a.1 * b.1 * d + a.1 * b.2 + b.1 * a.2 + (a.2 * b.2) / d, (a.2 * b.2) % d)

def qrRebase (d₁ d₂ : ℕ) (c : QRCoordinate) : QRCoordinate :=
  qrEncode (qrDecode d₁ c) d₂

def qrSubBorrow (d : ℕ) (a b : QRCoordinate) : QRCoordinate :=
  if b.2 ≤ a.2 then (a.1 - b.1, a.2 - b.2)
  else (a.1 - b.1 - 1, a.2 + d - b.2)

def qrCrossAdd (d₁ d₂ m : ℕ) (a b : QRCoordinate) : QRCoordinate :=
  qrEncode (qrDecode d₁ a + qrDecode d₂ b) m

def qrCrossMul (d₁ d₂ m : ℕ) (a b : QRCoordinate) : QRCoordinate :=
  qrEncode (qrDecode d₁ a * qrDecode d₂ b) m

/-- Wheel unit residue coset `U_W = {r < W | Coprime r W}`, survivor set, and modular reflection. -/
def unitResidueFinset (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun r => Nat.Coprime r W)

def wheelSurvivorSet (W : ℕ) : Set ℕ := {n : ℕ | Nat.Coprime n W}

def modularReflect (W E r : ℕ) : ℕ := (E % W + W - (r % W)) % W

/-- **`TotientProcession` (`#5` in 5UP Registry):**
    Pairs `φ(N) = (unitResidueFinset N).card` with exact reduced rational reciprocal density `N / φ(N) ∈ ℚ`. -/
def totientY (N : ℕ) : ℕ := (unitResidueFinset N).card
def totientReciprocalDensityQ (N : ℕ) : ℚ := (N : ℚ) / (totientY N : ℚ)
def totientProcessionChart (N : ℕ) : ℕ × ℕ × ℚ :=
  (N, totientY N, totientReciprocalDensityQ N)

theorem qrDecode_qrEncode (N d : ℕ) : qrDecode d (qrEncode N d) = N := by
  unfold qrDecode qrEncode
  rw [Nat.mul_comm _ d, Nat.div_add_mod]

theorem qrEncode_injective (d : ℕ) : Function.Injective (fun N : ℕ => qrEncode N d) := by
  intro a b h
  have h' := congrArg (qrDecode d) h
  rwa [qrDecode_qrEncode, qrDecode_qrEncode] at h'

theorem qrDecode_qrAdd (d : ℕ) (a b : QRCoordinate) :
    qrDecode d (qrAdd d a b) = qrDecode d a + qrDecode d b := by
  rcases a with ⟨q₁, r₁⟩
  rcases b with ⟨q₂, r₂⟩
  simp only [qrAdd, qrDecode]
  calc
    (q₁ + q₂ + (r₁ + r₂) / d) * d + (r₁ + r₂) % d
        = q₁ * d + q₂ * d + (d * ((r₁ + r₂) / d) + (r₁ + r₂) % d) := by ring
    _ = q₁ * d + q₂ * d + (r₁ + r₂) := by rw [Nat.div_add_mod]
    _ = (q₁ * d + r₁) + (q₂ * d + r₂) := by ring

theorem qrDecode_qrMul (d : ℕ) (a b : QRCoordinate) :
    qrDecode d (qrMul d a b) = qrDecode d a * qrDecode d b := by
  rcases a with ⟨q₁, r₁⟩
  rcases b with ⟨q₂, r₂⟩
  simp only [qrMul, qrDecode]
  calc
    (q₁ * q₂ * d + q₁ * r₂ + q₂ * r₁ + (r₁ * r₂) / d) * d + (r₁ * r₂) % d
        = q₁ * q₂ * d * d + q₁ * r₂ * d + q₂ * r₁ * d +
            (d * ((r₁ * r₂) / d) + (r₁ * r₂) % d) := by ring
    _ = q₁ * q₂ * d * d + q₁ * r₂ * d + q₂ * r₁ * d + r₁ * r₂ := by rw [Nat.div_add_mod]
    _ = (q₁ * d + r₁) * (q₂ * d + r₂) := by ring

private theorem qrEncode_decode_canonical {d : ℕ} (hd : 0 < d) {c : QRCoordinate}
    (hc : QRCanonical d c) : qrEncode (qrDecode d c) d = c := by
  rcases c with ⟨q, r⟩
  unfold QRCanonical at hc
  unfold qrEncode qrDecode
  simp only
  have hdiv : (q * d + r) / d = q := by
    rw [Nat.add_comm (q * d) r, Nat.add_mul_div_right r q hd,
      Nat.div_eq_zero_iff.mpr (Or.inr hc), zero_add]
  have hmod : (q * d + r) % d = r := by
    rw [Nat.add_comm (q * d) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  exact Prod.ext hdiv hmod

private theorem qrMul_encoded (x y m : ℕ) :
    qrMul m (qrEncode x m) (qrEncode y m) = qrEncode (x * y) m := by
  by_cases hm : m = 0
  · subst hm
    simp [qrMul, qrEncode]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hcan : QRCanonical m (qrMul m (qrEncode x m) (qrEncode y m)) :=
      Nat.mod_lt _ hpos
    have h := qrEncode_decode_canonical hpos hcan
    rw [qrDecode_qrMul, qrDecode_qrEncode, qrDecode_qrEncode] at h
    exact h.symm

theorem qrCrossMul_eq_translate_then_mul (x y d₁ d₂ m : ℕ) :
    qrCrossMul d₁ d₂ m (qrEncode x d₁) (qrEncode y d₂) =
      qrMul m (qrRebase d₁ m (qrEncode x d₁)) (qrRebase d₂ m (qrEncode y d₂)) := by
  unfold qrCrossMul qrRebase
  rw [qrDecode_qrEncode, qrDecode_qrEncode, qrMul_encoded]

theorem modularReflect_add_mod_and_involutive {W E r : ℕ} (hW : 1 ≤ W) (hr : r < W) :
    (r + modularReflect W E r) % W = E % W ∧
    modularReflect W E (modularReflect W E r) = r := by
  have hr_mod : r % W = r := Nat.mod_eq_of_lt hr
  have hr_le : r ≤ W := Nat.le_of_lt hr
  have hrew_sub : E % W + W - r = E % W + (W - r) := Nat.add_sub_assoc hr_le (E % W)
  have hadd : (r + modularReflect W E r) % W = E % W := by
    unfold modularReflect
    rw [hr_mod, hrew_sub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : r + (E % W + (W - r)) = E % W + 1 * W := by
      have hsub : r + (W - r) = W := Nat.add_sub_of_le hr_le
      linarith
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_mod]
  refine ⟨hadd, ?_⟩
  set s := modularReflect W E r
  have hs_lt : s < W := Nat.mod_lt _ hW
  have hs_mod : s % W = s := Nat.mod_eq_of_lt hs_lt
  change (E % W + W - (s % W)) % W = r
  rw [hs_mod, ← hadd]
  rcases lt_or_ge (r + s) W with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : r + s + W - s = r + 1 * W :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h1, Nat.add_mul_mod_self_right, hr_mod]
  · have hr1 : r + 1 ≤ W := Nat.succ_le_of_lt hr
    have hs1 : s + 1 ≤ W := Nat.succ_le_of_lt hs_lt
    have hdm := Nat.div_add_mod (r + s) W
    have hdiv1 : (r + s) / W = 1 := by
      have hge1 : 1 ≤ (r + s) / W := Nat.div_pos hge hW
      apply le_antisymm _ hge1
      by_contra hgt1
      have hge2 : 2 ≤ (r + s) / W := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)
      have hmul : W * 2 ≤ W * ((r + s) / W) := Nat.mul_le_mul_left W hge2
      have hle_rs : W * ((r + s) / W) ≤ r + s := Nat.mul_div_le (r + s) W
      linarith
    rw [hdiv1, mul_one] at hdm
    have h2 : (r + s) % W + W - s = r :=
      Nat.sub_eq_of_eq_add (by linarith)
    rw [h2, hr_mod]

end

end ExactFlickerTheorem.Topologies.ModularTopologies
