module

public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Goldbach.Research.SemiprimeDifference
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (intervalSum endpointSumFromTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)

/-!
# `17-M1` — Empty-Band Safe `endpointSumFromTo`, `halfSumB` Ladder, `y`-Peeled Partial Roots & Cardano Band-Collapse
Pure discrete `ℕ / ℤ / ℚ` + `[CommRing R]` constructive bridge (`LAW-4` & `LAW-5` clean):
`safeBandSum`, `halfSumB` + Run 18 additive cubic root extractor, symmetric `y`-peeled partial-root
laws (`∀ d ≥ 2`), master Cardano cubic band-collapse (`ℤ`/`ℚ` + *Ars Magna*), and MUR semiprime bands.
-/

-- Private Constructive Helpers
private theorem two_mul_intervalSum_eq (a g : ℕ) :
    2 * intervalSum a g = (g + 1) * (a + (a + g)) := by
  induction g with
  | zero => simp [intervalSum]; ring
  | succ g ih => unfold intervalSum; rw [Nat.mul_add, ih]; ring

private theorem two_mul_endpointSumFromTo_nat {a b : ℕ} (h : a ≤ b) :
    2 * endpointSumFromTo a b = (b + 1 - a) * (a + b) := by
  unfold endpointSumFromTo; rw [two_mul_intervalSum_eq a (b - a), Nat.add_sub_cancel' h, Nat.sub_add_comm h]

private theorem add_le_two_mul_endpointSumFromTo_nat {a b : ℕ} (h : a ≤ b) :
    a + b ≤ 2 * endpointSumFromTo a b := by
  rw [two_mul_endpointSumFromTo_nat h]
  have h1 : 1 ≤ b + 1 - a := by rw [Nat.sub_add_comm h]; exact Nat.le_add_left 1 (b - a)
  exact le_trans (Nat.one_mul (a + b)).symm.le (Nat.mul_le_mul_right (a + b) h1)

private theorem two_mul_left_cancel_nat {a b : ℕ} (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) h

private theorem le_of_two_mul_le_succ {X y : ℕ} (hX : 1 ≤ X) (hy : 2 * y ≤ X + 1) : y ≤ X :=
  Nat.le_of_mul_le_mul_left (le_trans hy (by rw [Nat.two_mul]; exact Nat.add_le_add_left hX X)) (Nat.succ_pos 1)

private theorem pow_eq_mul_pow_pred {M : Type*} [Monoid M] (X : M) {d : ℕ} (hd : 1 ≤ d) :
    X ^ d = X * X ^ (d - 1) := by conv_lhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']

private theorem sq_sub_sq_eq_mul_nat {M r : ℕ} (hr : r ≤ M) : M ^ 2 - r ^ 2 = (M - r) * (M + r) := by
  have hMr := Nat.sub_add_cancel hr
  exact Nat.sub_eq_of_eq_add (by calc M ^ 2 = (M - r + r) ^ 2 := by rw [hMr]
    _ = (M - r) * ((M - r + r) + r) + r ^ 2 := by ring
    _ = (M - r) * (M + r) + r ^ 2 := by rw [hMr])

-- Section 1: Empty-Band `safeBandSum` Safety
/-- Empty-band-safe integer interval sum: `endpointSumFromTo a b` when `a ≤ b`, else `0`. -/
def safeBandSum (a b : ℕ) : ℕ := if a ≤ b then endpointSumFromTo a b else 0
theorem safeBandSum_of_le {a b : ℕ} (h : a ≤ b) : safeBandSum a b = endpointSumFromTo a b := by simp [safeBandSum, h]
theorem safeBandSum_of_gt {a b : ℕ} (h : b < a) : safeBandSum a b = 0 := by simp [safeBandSum, Nat.not_le_of_gt h]

/-- Closed product formula for `safeBandSum`, extending `endpointSumFromTo` to `a = b + 1`. -/
theorem two_mul_safeBandSum_eq_mul {a b : ℕ} (h : a ≤ b + 1) :
    2 * safeBandSum a b = (b + 1 - a) * (a + b) := by
  match Nat.decLe a b with
  | isTrue hab => rw [safeBandSum_of_le hab, two_mul_endpointSumFromTo_nat hab]
  | isFalse hna =>
      have hgt : b < a := Nat.gt_of_not_le hna
      rw [safeBandSum_of_gt hgt, Nat.le_antisymm h hgt, Nat.sub_self, Nat.mul_zero, Nat.zero_mul]

/-- Exact `ℤ` bridge `2 * safeBandSum a b = sHat a b`, valid up to `a ≤ b + 1`. -/
theorem two_mul_safeBandSum_cast_eq_sHat_of_le_succ {a b : ℕ} (h : a ≤ b + 1) :
    2 * (safeBandSum a b : ℤ) = sHat (a : ℤ) (b : ℤ) := by
  have hcast : ((2 * safeBandSum a b : ℕ) : ℤ) = (((b + 1 - a) * (a + b) : ℕ) : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) (two_mul_safeBandSum_eq_mul h)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  rw [hcast, Nat.cast_mul, Int.ofNat_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_one]; unfold sHat; ring

-- Section 2: Recursive `halfSumB` Ladder & Run 18 Additive Root Extractor

/-- Recursive half-power sum ladder: `halfSumB 0 X = halfSumB 1 X = 0`, `halfSumB (d+2) X = S(H, H+X-1)`. -/
def halfSumB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | d + 2, X => endpointSumFromTo (halfSumB (d + 1) X) (halfSumB (d + 1) X + X - 1)

abbrev X2HalfSum (X : ℕ) : ℕ := halfSumB 2 X

theorem halfSumB_two_eq (X : ℕ) : X2HalfSum X = endpointSumFromTo 0 (X - 1) := by
  simp [X2HalfSum, halfSumB]

/-- Master recursive half-sum conservation: `2 * halfSumB d X + X = X ^ d` (`1 ≤ d`, `1 ≤ X`). -/
theorem two_mul_halfSumB_add_self {d X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) :
    2 * halfSumB d X + X = X ^ d := by
  rcases d with _ | d'
  · exact False.elim (Nat.not_succ_le_zero 0 hd)
  · clear hd; induction d' with
    | zero => simp [halfSumB]
    | succ k ih =>
        set H := halfSumB (k + 1) X; have hHX1 : 1 ≤ H + X := Nat.le_add_left_of_le hX
        have hle : H ≤ H + X - 1 := by rw [Nat.add_sub_assoc hX]; exact Nat.le_add_right H (X - 1)
        have hlen : H + X - 1 + 1 - H = X := by rw [Nat.sub_add_cancel hHX1, Nat.add_sub_cancel_left]
        have hsum : H + (H + X - 1) + 1 = 2 * H + X := by rw [Nat.add_assoc, Nat.sub_add_cancel hHX1]; ring
        calc 2 * halfSumB (k + 2) X + X = (H + X - 1 + 1 - H) * (H + (H + X - 1)) + X := by
                change 2 * endpointSumFromTo H (H + X - 1) + X = _; rw [two_mul_endpointSumFromTo_nat hle]
          _ = X * (2 * H + X) := by rw [hlen, ← hsum]; ring
          _ = X ^ (k + 2) := by rw [ih]; ring

theorem pow_sub_two_mul_halfSumB {d X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) :
    X ^ d - 2 * halfSumB d X = X :=
  Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (two_mul_halfSumB_add_self hd hX).symm)

def triStep (n : ℕ) : ℕ := halfSumB 2 (n + 1)
def sqAddQ (d : ℕ) : ℕ := 2 * halfSumB 2 d + d
def upperCubeBandU (d : ℕ) : ℕ := endpointSumFromTo (sqAddQ d - d + 1) (sqAddQ d)
abbrev cubeHalfSumF (d : ℕ) : ℕ := halfSumB 3 d

theorem sqAddQ_eq_sq {d : ℕ} (hd : 1 ≤ d) : sqAddQ d = d ^ 2 :=
  two_mul_halfSumB_add_self (show 1 ≤ 2 from Nat.le_succ 1) hd

/-- Run 18 pure-addition cube synthesis: `U(d) + halfSumB 2 d = d ^ 3`. -/
theorem upperCubeBandU_add_halfSum_eq_cube {d : ℕ} (hd : 1 ≤ d) :
    upperCubeBandU d + halfSumB 2 d = d ^ 3 := by
  have hQ : sqAddQ d = d ^ 2 := sqAddQ_eq_sq hd
  have hd_le_sq : d ≤ d ^ 2 :=
    le_trans (Nat.mul_one d).symm.le (le_trans (Nat.mul_le_mul_left d hd) (show d * d = d ^ 2 by ring).le)
  set A := d ^ 2 - d; have hAd : A + d = d ^ 2 := Nat.sub_add_cancel hd_le_sq
  have h2H : 2 * halfSumB 2 d = A :=
    Nat.add_right_cancel (by rw [two_mul_halfSumB_add_self (show 1 ≤ 2 from Nat.le_succ 1) hd, hAd])
  have hlen : d ^ 2 + 1 - (A + 1) = d := by
    rw [Nat.add_sub_add_right]; exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact hAd.symm)
  have h2U : 2 * upperCubeBandU d = d * (A + d ^ 2 + 1) := by
    unfold upperCubeBandU
    rw [hQ, two_mul_endpointSumFromTo_nat (le_trans (Nat.add_le_add_left hd A) hAd.le), hlen]; ring
  apply two_mul_left_cancel_nat; apply Nat.add_right_cancel (m := d * d)
  calc 2 * (upperCubeBandU d + halfSumB 2 d) + d * d
      = d * ((A + d) + d ^ 2 + 1) + A := by rw [Nat.mul_add, h2U, h2H]; ring
    _ = 2 * d ^ 3 + (A + d) := by (conv_lhs => rw [hAd]); ring
    _ = 2 * d ^ 3 + d * d := by rw [hAd]; ring

/-- Run 18 pure-addition cubic root extractor: `(U(d) + halfSumB 2 d) - F(d) - F(d) = d`. -/
theorem run18_additive_cube_root_extract {d : ℕ} (hd : 1 ≤ d) :
    (upperCubeBandU d + halfSumB 2 d) - cubeHalfSumF d - cubeHalfSumF d = d := by
  rw [upperCubeBandU_add_halfSum_eq_cube hd, Nat.sub_sub, ← Nat.two_mul]
  exact pow_sub_two_mul_halfSumB (show 1 ≤ 3 from Nat.le_succ_of_le (Nat.le_succ 1)) hd

/-- Run 18 exact additive recurrence for `U(d)`: `U(d) = U(d - 1) + 2 * Q(d - 1) + Q(d)`. -/
theorem upperCubeBandU_step_rec {d : ℕ} (hd : 2 ≤ d) :
    upperCubeBandU d = upperCubeBandU (d - 1) + 2 * sqAddQ (d - 1) + sqAddQ d := by
  set m := d - 1; have hm1 : 1 ≤ m := Nat.le_sub_of_add_le hd; have hm_s : 1 ≤ m + 1 := Nat.succ_pos m
  rw [(Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hd)).symm]
  have h12 : 1 ≤ 2 := Nat.le_succ 1
  have hQm := sqAddQ_eq_sq hm1; have hQm1 := sqAddQ_eq_sq hm_s
  have hUm := upperCubeBandU_add_halfSum_eq_cube hm1; have hUm1 := upperCubeBandU_add_halfSum_eq_cube hm_s
  have hHm := two_mul_halfSumB_add_self h12 hm1; have hHm1 := two_mul_halfSumB_add_self h12 hm_s
  refine two_mul_left_cancel_nat
    (Nat.add_right_cancel (m := 2 * halfSumB 2 (m + 1) + 2 * halfSumB 2 m + (m + 1)) ?_)
  calc 2 * upperCubeBandU (m + 1) + (2 * halfSumB 2 (m + 1) + 2 * halfSumB 2 m + (m + 1))
      = 2 * (upperCubeBandU (m + 1) + halfSumB 2 (m + 1)) + (2 * halfSumB 2 m + m) + 1 := by ring
    _ = 2 * (upperCubeBandU m + halfSumB 2 m) + 4 * sqAddQ m + 2 * sqAddQ (m + 1) +
          (2 * halfSumB 2 (m + 1) + (m + 1)) := by rw [hUm1, hHm, hUm, hQm, hQm1, hHm1]; ring
    _ = 2 * (upperCubeBandU m + 2 * sqAddQ m + sqAddQ (m + 1)) +
          (2 * halfSumB 2 (m + 1) + 2 * halfSumB 2 m + (m + 1)) := by ring

/-- Run 18 exact additive recurrence for `F(d)`: `F(d) = F(d - 1) + Q(d - 1) + triStep d - 1`. -/
theorem cubeHalfSumF_step_rec {d : ℕ} (hd : 2 ≤ d) :
    cubeHalfSumF d = cubeHalfSumF (d - 1) + sqAddQ (d - 1) + triStep d - 1 := by
  set m := d - 1; have hm1 : 1 ≤ m := Nat.le_sub_of_add_le hd
  rw [(Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hd)).symm]
  have h12 : 1 ≤ 2 := Nat.le_succ 1; have h13 : 1 ≤ 3 := Nat.le_succ_of_le h12
  have hQm : sqAddQ m = m ^ 2 := sqAddQ_eq_sq hm1
  have hFm : 2 * cubeHalfSumF m + m = m ^ 3 := two_mul_halfSumB_add_self h13 hm1
  have hFm1 : 2 * cubeHalfSumF (m + 1) + (m + 1) = (m + 1) ^ 3 :=
    two_mul_halfSumB_add_self h13 (show 1 ≤ m + 1 from Nat.succ_pos m)
  have hT : 2 * triStep (m + 1) + (m + 2) = (m + 2) ^ 2 :=
    two_mul_halfSumB_add_self h12 (show 1 ≤ m + 2 from Nat.succ_pos (m + 1))
  refine (Nat.sub_eq_of_eq_add (two_mul_left_cancel_nat (Nat.add_right_cancel (m := (m + 1) + m + (m + 2)) ?_))).symm
  calc 2 * (cubeHalfSumF m + sqAddQ m + triStep (m + 1)) + ((m + 1) + m + (m + 2))
      = (2 * cubeHalfSumF m + m) + 2 * sqAddQ m + (2 * triStep (m + 1) + (m + 2)) + (m + 1) := by ring
    _ = (2 * cubeHalfSumF (m + 1) + (m + 1)) + 2 + m + (m + 2) := by rw [hFm, hQm, hT, hFm1]; ring
    _ = 2 * (cubeHalfSumF (m + 1) + 1) + ((m + 1) + m + (m + 2)) := by ring

-- Section 3: Jesse's Symmetric `y`-Peeled Partial-Root Laws (`∀ d ≥ 2`)

/-- All-degree (`d ≥ 2`) symmetric `y`-peeled power laws on `safeBandSum`, including empty-band boundaries. -/
theorem yPeeled_pow_safeBand {d X y : ℕ} (hd : 2 ≤ d) (hX : 1 ≤ X) :
    (2 * y ≤ X + 1 → 2 * safeBandSum (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y) +
      2 * y * X ^ (d - 1) = X ^ d + X ^ (d - 1)) ∧
    (1 ≤ y → 2 * y ≤ X + 1 → 2 * safeBandSum (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y) +
      (2 * y - 1) * X ^ (d - 1) = X ^ d) ∧
    (2 * y + 1 ≤ X → 2 * safeBandSum (halfSumB (d - 1) X + y + 1) (halfSumB (d - 1) X + X - 1 - y) +
      (2 * y + 1) * X ^ (d - 1) = X ^ d) := by
  have hH : 2 * halfSumB (d - 1) X + X = X ^ (d - 1) := two_mul_halfSumB_add_self (Nat.le_sub_of_add_le hd) hX
  have hpow : X * X ^ (d - 1) = X ^ d := (pow_eq_mul_pow_pred X (Nat.le_trans (Nat.le_succ 1) hd)).symm
  set H := halfSumB (d - 1) X
  have hpart1 : ∀ k : ℕ, 2 * k ≤ X + 1 →
      2 * safeBandSum (H + k) (H + X - k) + 2 * k * X ^ (d - 1) = X ^ d + X ^ (d - 1) := by
    intro k hk; have hkX : k ≤ X := le_of_two_mul_le_succ hX hk
    have hsplit : H + X - k = H + (X - k) := Nat.add_sub_assoc hkX H
    have hsumk : k + (X - k) = X := Nat.add_sub_cancel' hkX
    have hk_le : H + k ≤ (H + X - k) + 1 := by
      rw [hsplit, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_of_add_le_add_left
        (le_trans (Nat.two_mul k).symm.le (le_trans hk (by rw [← Nat.add_assoc, hsumk])))) H
    have hlen : (H + X - k) + 1 - (H + k) = X + 1 - 2 * k := by
      rw [hsplit, Nat.add_assoc, Nat.add_sub_add_left, ← Nat.sub_add_comm hkX, Nat.sub_sub, Nat.two_mul]
    have hsum_end : (H + k) + (H + X - k) = X ^ (d - 1) := by
      rw [hsplit]; calc (H + k) + (H + (X - k)) = 2 * H + (k + (X - k)) := by ring
        _ = X ^ (d - 1) := by rw [hsumk, hH]
    rw [two_mul_safeBandSum_eq_mul hk_le, hlen, hsum_end, ← Nat.add_mul, Nat.sub_add_cancel hk,
      Nat.add_mul, Nat.one_mul, hpow]
  have hpart2 : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ X + 1 →
      2 * safeBandSum (H + k) (H + X - k) + (2 * k - 1) * X ^ (d - 1) = X ^ d := by
    intro k hk1 hk; apply Nat.add_right_cancel (m := X ^ (d - 1))
    have h2k1 : 1 ≤ 2 * k := le_trans hk1 (by rw [Nat.two_mul]; exact Nat.le_add_right k k)
    calc 2 * safeBandSum (H + k) (H + X - k) + (2 * k - 1) * X ^ (d - 1) + X ^ (d - 1)
        = 2 * safeBandSum (H + k) (H + X - k) + ((2 * k - 1) + 1) * X ^ (d - 1) := by ring
      _ = X ^ d + X ^ (d - 1) := by rw [Nat.sub_add_cancel h2k1, hpart1 k hk]
  refine ⟨hpart1 y, hpart2 y, fun hy => ?_⟩
  have hstep := hpart2 (y + 1) (Nat.succ_pos y)
    (le_trans (show 2 * (y + 1) = (2 * y + 1) + 1 by ring).le (Nat.add_le_add_right hy 1))
  rwa [← Nat.add_assoc, show H + X - (y + 1) = H + X - 1 - y by rw [Nat.sub_sub, Nat.add_comm 1 y],
    show 2 * (y + 1) - 1 = 2 * y + 1 from Nat.sub_eq_of_eq_add (by ring)] at hstep

/-- Symmetric `y`-peeled square law on `safeBandSum` (`2 * y ≤ X + 1`). -/
theorem yPeeled_sq_safeBand {X y : ℕ} (hX : 1 ≤ X) (hy : 2 * y ≤ X + 1) :
    2 * safeBandSum y (X - y) + 2 * y * X = X ^ 2 + X ∧
    (2 * safeBandSum y (X - y) + 2 * y * X) - X = X ^ 2 ∧
    2 * (safeBandSum y (X - y) : ℤ) - (X : ℤ) + 2 * (y : ℤ) * (X : ℤ) = (X : ℤ) ^ 2 := by
  have hmain : 2 * safeBandSum y (X - y) + 2 * y * X = X ^ 2 + X := by
    simpa [halfSumB] using (yPeeled_pow_safeBand (d := 2) (X := X) (y := y) le_rfl hX).1 hy
  have hz : ((2 * safeBandSum y (X - y) + 2 * y * X : ℕ) : ℤ) = ((X ^ 2 + X : ℕ) : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) hmain
  push_cast at hz
  refine ⟨hmain, by rw [hmain, Nat.add_sub_cancel], ?_⟩
  calc 2 * (safeBandSum y (X - y) : ℤ) - (X : ℤ) + 2 * (y : ℤ) * (X : ℤ)
      = (2 * (safeBandSum y (X - y) : ℤ) + 2 * (y : ℤ) * (X : ℤ)) - (X : ℤ) := by ring
    _ = (X : ℤ) ^ 2 := by rw [hz]; ring

/-- Symmetric `y`-peeled square law on bare `endpointSumFromTo` (`2 * y ≤ X`). -/
theorem yPeeled_sq_nat {X y : ℕ} (hX : 1 ≤ X) (hy : 2 * y ≤ X) :
    2 * endpointSumFromTo y (X - y) + 2 * y * X = X ^ 2 + X ∧
    2 * endpointSumFromTo y (X - y) - X + 2 * y * X = X ^ 2 := by
  have hy_le : y ≤ X - y := Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact hy)
  have hmain : 2 * endpointSumFromTo y (X - y) + 2 * y * X = X ^ 2 + X := by
    simpa only [safeBandSum_of_le hy_le] using (yPeeled_sq_safeBand hX (Nat.le_succ_of_le hy)).1
  have hX_le : X ≤ 2 * endpointSumFromTo y (X - y) := by
    simpa only [Nat.add_sub_cancel' (le_of_two_mul_le_succ hX (Nat.le_succ_of_le hy))] using
      add_le_two_mul_endpointSumFromTo_nat hy_le
  refine ⟨hmain, Nat.add_right_cancel (m := X) ?_⟩
  calc 2 * endpointSumFromTo y (X - y) - X + 2 * y * X + X
      = (2 * endpointSumFromTo y (X - y) - X + X) + 2 * y * X := by ring
    _ = X ^ 2 + X := by rw [Nat.sub_add_cancel hX_le, hmain]

/-- All-degree (`d ≥ 2`) symmetric `y`-peeled power laws on bare `endpointSumFromTo`. -/
theorem yPeeled_pow_nat {d X y : ℕ} (hd : 2 ≤ d) (hX : 1 ≤ X) :
    (2 * y ≤ X → 2 * endpointSumFromTo (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y) +
      2 * y * X ^ (d - 1) = X ^ d + X ^ (d - 1)) ∧
    (1 ≤ y → 2 * y ≤ X → 2 * endpointSumFromTo (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y) +
      (2 * y - 1) * X ^ (d - 1) = X ^ d) ∧
    (2 * y + 2 ≤ X → 2 * endpointSumFromTo (halfSumB (d - 1) X + y + 1) (halfSumB (d - 1) X + X - 1 - y) +
      (2 * y + 1) * X ^ (d - 1) = X ^ d) := by
  have hband := yPeeled_pow_safeBand (d := d) (X := X) (y := y) hd hX; set H := halfSumB (d - 1) X
  have hle_of_two : ∀ k : ℕ, 2 * k ≤ X → H + k ≤ H + X - k := fun k hk => by
    rw [Nat.add_sub_assoc (le_of_two_mul_le_succ hX (Nat.le_succ_of_le hk)) H]
    exact Nat.add_le_add_left (Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact hk)) H
  refine ⟨fun hy => by simpa only [safeBandSum_of_le (hle_of_two y hy)] using hband.1 (Nat.le_succ_of_le hy),
    fun hy1 hy => by simpa only [safeBandSum_of_le (hle_of_two y hy)] using hband.2.1 hy1 (Nat.le_succ_of_le hy),
    fun hy => ?_⟩
  have hle_s : H + y + 1 ≤ H + X - 1 - y := by
    have h0 := hle_of_two (y + 1) (le_trans (show 2 * (y + 1) = 2 * y + 2 by ring).le hy)
    rwa [← Nat.add_assoc, show H + X - (y + 1) = H + X - 1 - y by rw [Nat.sub_sub, Nat.add_comm 1 y]] at h0
  simpa only [safeBandSum_of_le hle_s] using hband.2.2 (Nat.le_trans (Nat.le_succ (2 * y + 1)) hy)

/-- Exact symmetric layer extraction (`y → y + 1`): peeling one shell extracts `X ^ (d - 1)`. -/
theorem yPeeled_layer_extract_nat {d X y : ℕ} (hd : 2 ≤ d) (hX : 1 ≤ X) (hy : 2 * y + 2 ≤ X) :
    endpointSumFromTo (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y) -
      endpointSumFromTo (halfSumB (d - 1) X + (y + 1)) (halfSumB (d - 1) X + X - (y + 1)) =
      X ^ (d - 1) := by
  have h0 := (yPeeled_pow_nat (d := d) (X := X) (y := y) hd hX).1 (Nat.le_trans (Nat.le_add_right _ 2) hy)
  have h1 := (yPeeled_pow_nat (d := d) (X := X) (y := y + 1) hd hX).1
    (le_trans (show 2 * (y + 1) = 2 * y + 2 by ring).le hy)
  set S0 := endpointSumFromTo (halfSumB (d - 1) X + y) (halfSumB (d - 1) X + X - y)
  set S1 := endpointSumFromTo (halfSumB (d - 1) X + (y + 1)) (halfSumB (d - 1) X + X - (y + 1))
  refine Nat.sub_eq_of_eq_add (two_mul_left_cancel_nat (Nat.add_right_cancel (m := 2 * y * X ^ (d - 1)) ?_))
  calc 2 * S0 + 2 * y * X ^ (d - 1) = 2 * S1 + 2 * (y + 1) * X ^ (d - 1) := h0.trans h1.symm
    _ = 2 * (X ^ (d - 1) + S1) + 2 * y * X ^ (d - 1) := by ring

/-- Unconditional `[CommRing R]` `y`-peeled partial-root laws via `sHat` (valid for all `X, H, y ∈ R`). -/
theorem yPeeled_pow_sHat_ring {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    (X H y : R) (hH : 2 * H + X = X ^ (d - 1)) :
    sHat (H + y) (H + X - y) + 2 * y * X ^ (d - 1) = X ^ d + X ^ (d - 1) ∧
    sHat (H + y) (H + X - y) + (2 * y - 1) * X ^ (d - 1) = X ^ d ∧
    sHat (H + y + 1) (H + X - 1 - y) + (2 * y + 1) * X ^ (d - 1) = X ^ d ∧
    sHat (H + y) (H + X - 1 - y) + 2 * y * X ^ (d - 1) + X = X ^ d + 2 * y := by
  have hpow := pow_eq_mul_pow_pred X (Nat.le_trans (Nat.le_succ 1) hd)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold sHat; rw [hpow, ← hH]; ring)

-- Section 4: Master Cardano Cubic Band-Collapse & MUR Semiprime Differences

/-- Signed integer degree-2 half-sum `X * (X - 1) / 2`. -/
def halfSumZ (X : ℤ) : ℤ := X * (X - 1) / 2

private theorem two_dvd_mul_pred_int (X : ℤ) : (2 : ℤ) ∣ X * (X - 1) := by
  set q := X / 2; have hdm : X % 2 + 2 * q = X := Int.emod_add_mul_ediv X 2
  rcases Int.emod_two_eq_zero_or_one X with h0 | h1
  · refine ⟨q * (X - 1), ?_⟩; rw [h0, zero_add] at hdm; rw [← hdm]; ring
  · refine ⟨X * q, ?_⟩; rw [h1] at hdm; rw [← hdm]; ring

theorem halfSumZ_two_mul_add_self (X : ℤ) : 2 * halfSumZ X + X = X ^ 2 := by
  unfold halfSumZ; rw [Int.mul_ediv_cancel' (two_dvd_mul_pred_int X)]; ring

theorem X2HalfSum_cast_eq_halfSumZ {X : ℕ} (hX : 1 ≤ X) :
    ((X2HalfSum X : ℕ) : ℤ) = halfSumZ (X : ℤ) := by
  have hsq : 2 * X2HalfSum X + X = X * X :=
    (two_mul_halfSumB_add_self (show 1 ≤ 2 from Nat.le_succ 1) hX).trans (by ring)
  have hnat : ((2 * X2HalfSum X + X : ℕ) : ℤ) = ((X * X : ℕ) : ℤ) := congrArg (Nat.cast (R := ℤ)) hsq
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hnat
  have h2 : (2 : ℤ) * ((X2HalfSum X : ℕ) : ℤ) = (2 : ℤ) * halfSumZ (X : ℤ) := by
    calc (2 : ℤ) * ((X2HalfSum X : ℕ) : ℤ) = (2 * ((X2HalfSum X : ℕ) : ℤ) + (X : ℤ)) - (X : ℤ) := by ring
      _ = (2 * halfSumZ (X : ℤ) + (X : ℤ)) - (X : ℤ) := by rw [hnat, show (X : ℤ) * (X : ℤ) = (X : ℤ) ^ 2 by ring, ← halfSumZ_two_mul_add_self (X : ℤ)]
      _ = (2 : ℤ) * halfSumZ (X : ℤ) := by ring
  exact Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero 1)) h2

/-- Case A (`2 * s = c - b + 1`): exact Cardano cubic band-collapse over `ℤ`. -/
theorem cardano_band_collapse_odd_parity {X b c s : ℤ} (hs : 2 * s = c - b + 1) :
    sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = (X + b) * (X ^ 2 + c) ∧
    sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = X ^ 3 + b * X ^ 2 + c * X + b * c := by
  have hfac : sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = (X + b) * (X ^ 2 + c) := by
    unfold sHat
    calc _ = (X + b) * ((2 * halfSumZ X + X) + 2 * s + b - 1) := by ring
      _ = (X + b) * (X ^ 2 + c) := by rw [halfSumZ_two_mul_add_self X, hs]; ring
  exact ⟨hfac, hfac.trans (by ring)⟩

/-- Case A cubic equation equivalence: `X^3 + b*X^2 + c*X + d = 0 ↔ sHat (...) = b * c - d`. -/
theorem cardano_band_collapse_odd_parity_iff {X b c d s : ℤ} (hs : 2 * s = c - b + 1) :
    X ^ 3 + b * X ^ 2 + c * X + d = 0 ↔
      sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = b * c - d := by
  rw [(cardano_band_collapse_odd_parity hs).2]
  exact ⟨fun h => by calc _ = (X ^ 3 + b * X ^ 2 + c * X + d) + (b * c - d) := by ring
      _ = b * c - d := by rw [h, zero_add],
    fun h => by calc _ = (X ^ 3 + b * X ^ 2 + c * X + b * c) - (b * c - d) := by ring
      _ = 0 := by rw [h, sub_self]⟩

/-- Zero-band cubic factorization (`d = b * c`): vanishing splits `X = -b ∨ X^2 + c = 0`. -/
theorem cardano_zero_band_factoring {X b c s : ℤ} (hs : 2 * s = c - b + 1) :
    sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = 0 ↔ X = -b ∨ X ^ 2 + c = 0 := by
  rw [(cardano_band_collapse_odd_parity hs).1, Int.mul_eq_zero]
  have hxb : X + b = 0 ↔ X = -b :=
    ⟨fun h => by calc X = (X + b) - b := by ring
        _ = -b := by rw [h]; ring,
     fun h => by rw [h]; ring⟩
  rw [hxb]

/-- Case B (`2 * s = c - b`): even-parity cubic band-collapse over `ℤ` with residual `+ X`. -/
theorem cardano_band_collapse_even_parity {X b c s : ℤ} (hs : 2 * s = c - b) :
    sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) + X =
      X ^ 3 + b * X ^ 2 + c * X + b * (c - 1) := by
  unfold sHat
  calc _ = (X + b) * ((2 * halfSumZ X + X) + 2 * s + b - 1) + X := by ring
    _ = X ^ 3 + b * X ^ 2 + c * X + b * (c - 1) := by rw [halfSumZ_two_mul_add_self X, hs]; ring

/-- Constructive parity-free half-shift Cardano band-collapse in any `[CommRing R]` with `2 * half = 1`. -/
theorem cardano_band_collapse_half_ring {R : Type*} [CommRing R] (half : R) (hhalf : 2 * half = 1)
    (X b c : R) :
    let H := X * (X - 1) * half; let s := (c - b + 1) * half
    sHat (H + s) (H + s + X + b - 1) = (X + b) * (X ^ 2 + c) ∧
    sHat (H + s) (H + s + X + b - 1) = X ^ 3 + b * X ^ 2 + c * X + b * c := by
  dsimp only; unfold sHat
  have hfac : ((X * (X - 1) * half + (c - b + 1) * half + X + b - 1) -
      (X * (X - 1) * half + (c - b + 1) * half) + 1) *
      ((X * (X - 1) * half + (c - b + 1) * half) +
        (X * (X - 1) * half + (c - b + 1) * half + X + b - 1)) = (X + b) * (X ^ 2 + c) := by
    calc _ = (X + b) * ((X * (X - 1) + (c - b + 1)) * (2 * half) + X + b - 1) := by ring
      _ = (X + b) * (X ^ 2 + c) := by rw [hhalf]; ring
  exact ⟨hfac, hfac.trans (by ring)⟩

/-- Exact parity-free rational Cardano band-collapse over `ℚ` (`s_Q = (c - b + 1) / 2`). -/
theorem cardano_band_collapse_rat_exact (X b c : ℚ) :
    let H_Q : ℚ := X * (X - 1) / 2; let s_Q : ℚ := (c - b + 1) / 2
    sHat (H_Q + s_Q) (H_Q + s_Q + X + b - 1) = (X + b) * (X ^ 2 + c) ∧
    sHat (H_Q + s_Q) (H_Q + s_Q + X + b - 1) = X ^ 3 + b * X ^ 2 + c * X + b * c := by
  dsimp only; unfold sHat; exact ⟨by ring, by ring⟩

/-- *Ars Magna* depressed cubic (`b = 0`, `2 * s = c + 1`): `X^3 + c*X = d`. -/
theorem arsMagna_depressed_cubic_band_iff {X c d s : ℤ} (hs : 2 * s = c + 1) :
    X ^ 3 + c * X = d ↔ sHat (halfSumZ X + s) (halfSumZ X + s + X - 1) = d := by
  have h := (cardano_band_collapse_odd_parity (X := X) (b := 0) (c := c) (s := s) (by rw [hs]; ring)).2
  rw [show sHat (halfSumZ X + s) (halfSumZ X + s + X - 1) = X ^ 3 + c * X by simpa only [add_zero, zero_mul] using h]

/-- *Ars Magna* cube-and-squares (`c = 0`, `2 * s = 1 - b`): `X^3 + b*X^2 = d`. -/
theorem arsMagna_cube_and_squares_band_iff {X b d s : ℤ} (hs : 2 * s = 1 - b) :
    X ^ 3 + b * X ^ 2 = d ↔ sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = d := by
  have h := (cardano_band_collapse_odd_parity (X := X) (b := b) (c := 0) (s := s) (by rw [hs]; ring)).2
  rw [show sHat (halfSumZ X + s) (halfSumZ X + s + X + b - 1) = X ^ 3 + b * X ^ 2 by
    simpa only [zero_mul, mul_zero, add_zero] using h]

/-- MUR semiprime rectangle area as an exact shifted wave band (`r < M`). -/
theorem mur_sq_sub_sq_eq_band {M r : ℕ} (hr : r < M) :
    M ^ 2 - r ^ 2 = 2 * endpointSumFromTo r (M - 1) + (M - r) := by
  have hM1 : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le r) hr; have hr_pred : r ≤ M - 1 := Nat.le_pred_of_lt hr
  rw [sq_sub_sq_eq_mul_nat (Nat.le_of_lt hr), two_mul_endpointSumFromTo_nat hr_pred, Nat.sub_add_cancel hM1]
  calc (M - r) * (M + r) = (M - r) * ((r + (M - 1)) + 1) := by rw [Nat.add_assoc, Nat.sub_add_cancel hM1, Nat.add_comm]
    _ = (M - r) * (r + (M - 1)) + (M - r) := by ring

/-- Constructive MUR bridge matching `SemiprimeDifference.product_sub_shifted_predecessors` on `(M - r, M + r)`. -/
theorem mur_rectangle_predecessor_bridge {M r : ℕ} (hr2 : r + 2 ≤ M) :
    (M - r) * (M + r) = 2 * endpointSumFromTo r (M - 1) + (M - r) ∧
    (2 * endpointSumFromTo r (M - 1) + (M - r)) - ((M - r - 1) * (M + r - 1) - 1) = 2 * M ∧
    (M ^ 2 - r ^ 2) - ((M - r - 1) * (M + r - 1) - 1) = (M - r) + (M + r) := by
  have hr : r < M := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) hr2
  have h2p : 2 ≤ M - r := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hr2)
  have h2q : 2 ≤ M + r := Nat.le_trans h2p (Nat.le_trans (Nat.sub_le M r) (Nat.le_add_right M r))
  set u := M - r - 1; set v := M + r - 1
  have huv1 : 1 ≤ u * v := Nat.mul_pos (Nat.le_sub_of_add_le h2p) (Nat.le_sub_of_add_le h2q)
  have hp_eq : M - r = u + 1 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) h2p)).symm
  have hq_eq : M + r = v + 1 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) h2q)).symm
  have hprod_eq : (M - r) * (M + r) = M ^ 2 - r ^ 2 := (sq_sub_sq_eq_mul_nat (Nat.le_of_lt hr)).symm
  have hband := hprod_eq.trans (mur_sq_sub_sq_eq_band hr)
  have hsum_sides : (M - r) + (M + r) = 2 * M := by
    calc (M - r) + (M + r) = (M - r + r) + M := by ring
      _ = 2 * M := by rw [Nat.sub_add_cancel (Nat.le_of_lt hr)]; ring
  have hpred : (M - r) * (M + r) - (u * v - 1) = (M - r) + (M + r) := Nat.sub_eq_of_eq_add (by
    calc (M - r) * (M + r) = (u + 1) * (v + 1) := by rw [hp_eq, hq_eq]
      _ = (u + v + 1) + (u * v - 1 + 1) := by rw [Nat.sub_add_cancel huv1]; ring
      _ = (M - r) + (M + r) + (u * v - 1) := by rw [hp_eq, hq_eq]; ring)
  exact ⟨hband, by rw [← hband, hpred, hsum_sides], by rw [← hprod_eq, hpred]⟩

/-- Same-midpoint MUR difference of two semiprime rectangles collapses to the radius band `[r₁, r₂ - 1]`. -/
theorem mur_same_midpoint_diff_band {M r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2M : r₂ ≤ M) :
    (M ^ 2 - r₁ ^ 2) - (M ^ 2 - r₂ ^ 2) = 2 * endpointSumFromTo r₁ (r₂ - 1) + (r₂ - r₁) := by
  have h1le2 : r₁ ^ 2 ≤ r₂ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt h12) 2
  have h2leM : r₂ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h2M 2
  have hdiff : (M ^ 2 - r₁ ^ 2) - (M ^ 2 - r₂ ^ 2) = r₂ ^ 2 - r₁ ^ 2 :=
    Nat.sub_eq_of_eq_add (Nat.add_right_cancel (m := r₁ ^ 2) (by
      calc M ^ 2 - r₁ ^ 2 + r₁ ^ 2 = M ^ 2 := Nat.sub_add_cancel (Nat.le_trans h1le2 h2leM)
        _ = M ^ 2 - r₂ ^ 2 + (r₂ ^ 2 - r₁ ^ 2 + r₁ ^ 2) := by rw [Nat.sub_add_cancel h1le2, Nat.sub_add_cancel h2leM]
        _ = r₂ ^ 2 - r₁ ^ 2 + (M ^ 2 - r₂ ^ 2) + r₁ ^ 2 := by ring))
  rw [hdiff]; exact mur_sq_sub_sq_eq_band h12

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge
