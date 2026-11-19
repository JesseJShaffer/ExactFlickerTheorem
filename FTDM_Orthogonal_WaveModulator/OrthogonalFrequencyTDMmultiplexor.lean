module

public import FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

@[expose] public section

/-- Exact integer-scaled Ramanujan / comb orthogonality weight (`q - 1` on-slot, `-1` off-slot). -/
def wOrth (q r r0 : ℕ) : ℤ :=
  if r % q = r0 % q then (q : ℤ) - 1 else -1

structure FDMHarmonicMode where
  q : ℕ
  k : ℕ
  bandFlag : BurauPseudoGapRepresentation.FDMBandFlag
  deriving DecidableEq, Repr

structure TDMFDMCell where
  slot : TimeDivisionGapMultiplexor.TDMTimeSlot
  mode : FDMHarmonicMode
  w_orth : ℤ

theorem tdm_fdm_zero_one_anchor {q : ℕ} (hq : 2 ≤ q) :
    (0 / q = 0 ∧ 0 % q = 0 ∧ wOrth q 0 0 = (q : ℤ) - 1) ∧
    (1 / q = 0 ∧ 1 % q = 1 ∧ wOrth q 1 0 = -1) := by
  have h1q : 1 < q := by linarith
  have h1div : 1 / q = 0 := Nat.div_eq_zero_iff.mpr (Or.inr h1q)
  have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt h1q
  refine ⟨⟨Nat.zero_div q, Nat.zero_mod q, by simp [wOrth]⟩, ⟨h1div, h1mod, ?_⟩⟩
  unfold wOrth
  rw [h1mod, Nat.zero_mod]
  norm_num

theorem tdm_fdm_shear_covariance {q X s r0 : ℕ} (hq : 0 < q) :
    (X + s * q) / q = X / q + s ∧
    (X + s * q) % q = X % q ∧
    wOrth q (X + s * q) r0 = wOrth q X r0 := by
  have hmod : (X + s * q) % q = X % q := Nat.add_mul_mod_self_right X s q
  exact ⟨Nat.add_mul_div_right X s hq, hmod, by unfold wOrth; rw [hmod]⟩

/-- `Step229.depthBand_eq_gated_wOrth`: Higher Burau depth bands are `wOrth` evaluated on the preceding TDM quotient `⌊n / p^k⌋`,
    gated by the preceding zero-phase pulse `D_{p,k}(n)`! -/
theorem depthBand_eq_gated_wOrth {p : ℕ} (hp : 0 < p) (k n : ℕ) :
    BurauGapRepresentation.depthBand p k (n : ℤ) =
      BurauGapRepresentation.depthPulse p k (n : ℤ) *
        wOrth p (BurauGapRepresentation.readTDMBurauState (p ^ k) n).zExp 0 := by
  have dp_nat : ∀ e : ℕ, BurauGapRepresentation.depthPulse p e (n : ℤ) =
      if p ^ e ∣ n then 1 else 0 := fun e => by
    simp only [BurauGapRepresentation.depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast]
  unfold BurauGapRepresentation.depthBand BurauGapRepresentation.readTDMBurauState wOrth
  rw [dp_nat (k + 1), dp_nat k]
  simp only [Nat.zero_mod]
  by_cases hBase : p ^ k ∣ n
  · have hProd := Nat.mul_div_cancel' hBase
    have hNext : p ^ (k + 1) ∣ n ↔ p ∣ n / p ^ k := by
      conv_lhs => rw [← hProd, pow_succ]
      exact mul_dvd_mul_iff_left (pow_pos hp k).ne'
    have hPhase : p ^ (k + 1) ∣ n ↔ (n / p ^ k) % p = 0 :=
      hNext.trans Nat.dvd_iff_mod_eq_zero
    by_cases h : (n / p ^ k) % p = 0
    · simp [hBase, h, hPhase.mpr h]
    · simp [hBase, h, mt hPhase.mp h]
  · have hNext : ¬ (p ^ (k + 1) ∣ n) :=
      fun h => hBase ((Nat.pow_dvd_pow p (Nat.le_succ k)).trans h)
    simp [hBase, hNext]

theorem fdm_carrier_frame_identities (q : ℤ) :
    (q - 1) + (q - 1) * (-1) = 0 ∧
    (q - 1) ^ 2 + (q - 1) * (-1) ^ 2 = q * (q - 1) ∧
    2 * (q - 1) * (-1) + (q - 2) * (-1) ^ 2 = -q :=
  ⟨by ring, by ring, by ring⟩

theorem localized_window_parseval_qr_tail_parabola (q r_tail : ℤ) :
    let E_tail := q * r_tail * (q - r_tail)
    4 * E_tail + q * (q - 2 * r_tail) ^ 2 = q ^ 3 := by
  dsimp only; ring

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
