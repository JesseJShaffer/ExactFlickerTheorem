module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.ModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.SignedModularSignatures

@[expose] public section

-- ============================================================================
-- SECTION 1: QUOTIENT-PRESERVING SIGNED MODULAR SIGNATURE (`{Q_ℤ, r_ℕ}`)
-- ============================================================================

/-- **Rule 2 Guardrail (`GUARD-44` Signed Lift):**
    Quotient-preserving signed modular signature `{Q_ℤ, r_ℕ}` for any `x : ℤ` and `F > 0`.
    Never collapses to a standalone residue without its signed Euclidean quotient carry. -/
structure SignedQRSignature (F : ℕ) where
  quotient : ℤ
  remainder : ℕ
  deriving DecidableEq, Repr

/-- Canonical Euclidean decomposition `x = quotient * F + remainder` with `0 ≤ remainder < F`,
    totalized with symmetric `!0` lock `(0, 0)` at `F = 0`. -/
def signedQRSignatureOf (x : ℤ) (F : ℕ) : SignedQRSignature F :=
  if F = 0 then
    { quotient := 0, remainder := 0 }
  else
    { quotient := x / (F : ℤ)
      remainder := (x % (F : ℤ)).toNat }

/-- Symmetric `!0` modulus totalization (`F = 0` maps every `x : ℤ` to `{0, 0}`). -/
theorem signedQRSignatureOf_bangZero_modulus (x : ℤ) :
    signedQRSignatureOf x 0 = { quotient := 0, remainder := 0 } := rfl

/-- Lossless reconstruction of `x : ℤ` from its `{Q_ℤ, r_ℕ}` carrier. -/
def reconstructSignedCoord {F : ℕ} (sig : SignedQRSignature F) : ℤ :=
  sig.quotient * (F : ℤ) + (sig.remainder : ℤ)

-- ============================================================================
-- SECTION 2: COMPATIBILITY, RECONSTRUCTION, SIGNED CARRY & DUAL CLOCK PROJECTION
-- ============================================================================

/-- Exact agreement with Stage-1 `ModularSignatures` / `qrEncode` on non-negative coordinates `(n : ℤ)`. -/
theorem signedQRSignatureOf_nonneg_compat (n F : ℕ) (hF : 0 < F) :
    (signedQRSignatureOf (n : ℤ) F).quotient = ((n / F : ℕ) : ℤ) ∧
    (signedQRSignatureOf (n : ℤ) F).remainder = n % F ∧
    (signedQRSignatureOf (n : ℤ) F).remainder = (ModularSignatures.FullModularSignature n F).2 := by
  unfold signedQRSignatureOf ModularSignatures.FullModularSignature ModularTopologies.qrEncode
  rw [ite_eq_right (Nat.ne_of_gt hF)]
  dsimp only
  have hdiv : (n : ℤ) / (F : ℤ) = ((n / F : ℕ) : ℤ) := by exact_mod_cast rfl
  have hmod : (n : ℤ) % (F : ℤ) = ((n % F : ℕ) : ℤ) := by exact_mod_cast rfl
  refine ⟨hdiv, ?_, ?_⟩ <;> (rw [hmod, Int.toNat_natCast])

/-- Remainder range bound `0 ≤ (signedQRSignatureOf x F).remainder < F`. -/
theorem signedQRSignatureOf_rem_lt (x : ℤ) (F : ℕ) (hF : 0 < F) :
    (signedQRSignatureOf x F).remainder < F := by
  unfold signedQRSignatureOf
  rw [ite_eq_right (Nat.ne_of_gt hF)]
  dsimp only
  have hF_int : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF
  have h_nn : 0 ≤ x % (F : ℤ) := Int.emod_nonneg x (ne_of_gt hF_int)
  have h_lt : x % (F : ℤ) < (F : ℤ) := Int.emod_lt_of_pos x hF_int
  have h_eq : ((x % (F : ℤ)).toNat : ℤ) = x % (F : ℤ) := Int.toNat_of_nonneg h_nn
  exact_mod_cast (h_eq.symm ▸ h_lt)

/-- Lossless reconstruction `reconstructSignedCoord (signedQRSignatureOf x F) = x`. -/
theorem reconstruct_signedQRSignatureOf (x : ℤ) (F : ℕ) (hF : 0 < F) :
    reconstructSignedCoord (signedQRSignatureOf x F) = x := by
  unfold reconstructSignedCoord signedQRSignatureOf
  rw [ite_eq_right (Nat.ne_of_gt hF)]
  dsimp only
  have hF_int : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF
  have h_nonneg : 0 ≤ x % (F : ℤ) := Int.emod_nonneg x (ne_of_gt hF_int)
  rw [Int.toNat_of_nonneg h_nonneg]
  have h_div := Int.mul_ediv_add_emod x (F : ℤ)
  linarith

/-- Signed Quotient Carry Law on the Zero-Phase Channel (`r = 0`, including pure SQ-A `±p^2`):
    Under reflection `x ↦ -x`, zero phase stays `0` while the signed quotient negates cleanly. -/
theorem signed_neg_zero_phase_carry (Q : ℤ) (F : ℕ) (hF : 0 < F) :
    signedQRSignatureOf (-(Q * (F : ℤ))) F =
      { quotient := -Q, remainder := 0 } := by
  unfold signedQRSignatureOf
  rw [ite_eq_right (Nat.ne_of_gt hF)]
  have hF_ne : (F : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hF)
  have h_rw : -(Q * (F : ℤ)) = (-Q) * (F : ℤ) := by ring
  rw [h_rw, Int.mul_ediv_cancel _ hF_ne, Int.mul_emod_left]
  rfl

/-- Signed Quotient Carry Law on Sheared Channels (`0 < r < F`):
    Under reflection `x ↦ -x`, the quotient shifts to `-Q - 1` and phase reflects to `F - r`. -/
theorem signed_neg_nonzero_phase_carry (Q : ℤ) (F r : ℕ) (h_pos : 0 < r) (h_lt : r < F) :
    signedQRSignatureOf (-(Q * (F : ℤ) + (r : ℤ))) F =
      { quotient := -Q - 1, remainder := F - r } := by
  unfold signedQRSignatureOf
  rw [ite_eq_right (Nat.ne_of_gt (lt_trans h_pos h_lt))]
  have hF_pos : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr (lt_trans h_pos h_lt)
  have hF_ne : (F : ℤ) ≠ 0 := ne_of_gt hF_pos
  have hr_le : r ≤ F := h_lt.le
  have hsub_cast : ((F - r : ℕ) : ℤ) = (F : ℤ) - (r : ℤ) := Int.ofNat_sub hr_le
  have h_decomp : -(Q * (F : ℤ) + (r : ℤ)) = ((F - r : ℕ) : ℤ) + (-Q - 1) * (F : ℤ) := by
    rw [hsub_cast]; ring
  have h_rem_nn : (0 : ℤ) ≤ ((F - r : ℕ) : ℤ) := Int.natCast_nonneg (F - r)
  have h_rem_lt : ((F - r : ℕ) : ℤ) < (F : ℤ) := by
    rw [hsub_cast]
    have hrZ : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr h_pos
    linarith
  have h_div : (-(Q * (F : ℤ) + (r : ℤ))) / (F : ℤ) = -Q - 1 := by
    rw [h_decomp, Int.add_mul_ediv_right _ _ hF_ne, Int.ediv_eq_zero_of_lt h_rem_nn h_rem_lt, zero_add]
  have h_mod : (-(Q * (F : ℤ) + (r : ℤ))) % (F : ℤ) = ((F - r : ℕ) : ℤ) := by
    rw [h_decomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h_rem_nn h_rem_lt]
  rw [h_div, h_mod, Int.toNat_natCast]

/-- Second Timing Chain (`mod p^2`) to First Timing Chain (`mod p`) Lossless Projection on `ℤ`:
    Both the remainder and the signed quotient project exactly from `p^2` to `p`. -/
theorem second_clock_projects_to_first_clock (x : ℤ) (p : ℕ) (hp : 0 < p) :
    let sig2 := signedQRSignatureOf x (p * p)
    let sig1 := signedQRSignatureOf x p
    sig2.remainder % p = sig1.remainder ∧
    sig1.quotient = sig2.quotient * (p : ℤ) + ((sig2.remainder / p : ℕ) : ℤ) := by
  dsimp only
  set sig2 := signedQRSignatureOf x (p * p)
  set sig1 := signedQRSignatureOf x p
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  have h_rec2 := reconstruct_signedQRSignatureOf x (p * p) hp2
  have h_rec1 := reconstruct_signedQRSignatureOf x p hp
  unfold reconstructSignedCoord at h_rec2 h_rec1
  have h_sub : sig2.remainder = (sig2.remainder / p) * p + sig2.remainder % p := by
    have h := Nat.div_add_mod sig2.remainder p
    linarith
  have h_rem_lt : sig2.remainder % p < p := Nat.mod_lt _ hp
  have h_sig1_lt : sig1.remainder < p := signedQRSignatureOf_rem_lt x p hp
  have h_sub_z : (sig2.remainder : ℤ) =
      ((sig2.remainder / p : ℕ) : ℤ) * (p : ℤ) + ((sig2.remainder % p : ℕ) : ℤ) := by
    exact_mod_cast h_sub
  have h_eq_x :
      (sig2.quotient * (p : ℤ) + ((sig2.remainder / p : ℕ) : ℤ)) * (p : ℤ) +
          ((sig2.remainder % p : ℕ) : ℤ) =
      sig1.quotient * (p : ℤ) + (sig1.remainder : ℤ) := by
    calc (sig2.quotient * (p : ℤ) + ((sig2.remainder / p : ℕ) : ℤ)) * (p : ℤ) +
            ((sig2.remainder % p : ℕ) : ℤ)
        = sig2.quotient * ((p * p : ℕ) : ℤ) + (sig2.remainder : ℤ) := by
            rw [h_sub_z]; push_cast; ring
      _ = x := h_rec2
      _ = sig1.quotient * (p : ℤ) + (sig1.remainder : ℤ) := h_rec1.symm
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have h1Z : ((sig2.remainder % p : ℕ) : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr h_rem_lt
  have h2Z : (sig1.remainder : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr h_sig1_lt
  have hq_eq : sig2.quotient * (p : ℤ) + ((sig2.remainder / p : ℕ) : ℤ) = sig1.quotient := by
    nlinarith [Int.natCast_nonneg (sig2.remainder % p), Int.natCast_nonneg sig1.remainder]
  have hr_z : ((sig2.remainder % p : ℕ) : ℤ) = (sig1.remainder : ℤ) := by
    rw [hq_eq] at h_eq_x; linarith
  exact ⟨Nat.cast_injective hr_z, hq_eq.symm⟩

/-- Pure SQ-A Isolation on the Signed Second Clock:
    `x.natAbs = p^2 ↔ r₂(x) = 0 ∧ |Q₂(x)| = 1` (preventing `k * p^2` multiples from masquerading as pure SQ-A). -/
theorem pure_sqa_iff_r2_zero_and_natAbs_q2_eq_one (x : ℤ) (p : ℕ) (hp : 1 < p) :
    x.natAbs = p * p ↔
      (signedQRSignatureOf x (p * p)).remainder = 0 ∧
      (signedQRSignatureOf x (p * p)).quotient.natAbs = 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp2 : 0 < p * p := Nat.mul_pos hp0 hp0
  have hrec := reconstruct_signedQRSignatureOf x (p * p) hp2
  unfold reconstructSignedCoord at hrec
  constructor
  · intro habs
    rcases Int.natAbs_eq x with hpos | hneg
    · have hx : x = ((p * p : ℕ) : ℤ) := by rw [hpos, habs]
      have h1 : signedQRSignatureOf x (p * p) = { quotient := 1, remainder := 0 } := by
        rw [hx]
        unfold signedQRSignatureOf
        rw [ite_eq_right (Nat.ne_of_gt hp2)]
        have hne : ((p * p : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp2)
        rw [Int.ediv_self hne, Int.emod_self]; rfl
      rw [h1]; exact ⟨rfl, rfl⟩
    · have hx : x = -(1 * ((p * p : ℕ) : ℤ)) := by rw [hneg, habs]; ring
      rw [hx, signed_neg_zero_phase_carry 1 (p * p) hp2]
      exact ⟨rfl, rfl⟩
  · rintro ⟨hr0, hq1⟩
    rw [hr0, Nat.cast_zero, add_zero] at hrec
    rw [← hrec, Int.natAbs_mul, hq1, one_mul, Int.natAbs_natCast]

end

#print axioms signedQRSignatureOf_bangZero_modulus
#print axioms signedQRSignatureOf_nonneg_compat
#print axioms signedQRSignatureOf_rem_lt
#print axioms reconstruct_signedQRSignatureOf
#print axioms signed_neg_zero_phase_carry
#print axioms signed_neg_nonzero_phase_carry
#print axioms second_clock_projects_to_first_clock
#print axioms pure_sqa_iff_r2_zero_and_natAbs_q2_eq_one

end ExactFlickerTheorem.Topologies.SignedModularSignatures
