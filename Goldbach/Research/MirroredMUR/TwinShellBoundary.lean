import Goldbach.Research.MirroredMUR.SquareTailPairBudget
import TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge

/-! A twin prime slot and one specified composite debit of a square shell
are two observations of the same source pulses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open TwinPrimes.TwinWaveFunctions
open TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge

/-- The product head reads exactly the existing two-arm quadratic decoder.
Oddness and the common lower threshold preserve the prime seed on each arm. -/
theorem product_head_iff_shift_decoders {Q h m : ℕ} (wing : InPolignacSquareHorizonWing Q h m) :
    scheduledHeadHits (Q-1) ((m-h)*(m+h)) = ∅ ↔ ClearsShiftDecodersBelow Q h m := by
  obtain ⟨low, _, odd⟩ := wing
  have fit : h ≤ m := by omega
  rw [scheduled_head_empty]
  constructor
  · intro clear p pp three below hit
    apply clear p pp (by omega) (Nat.mul_le_mul (by omega : p ≤ m-h) (by omega : p ≤ m+h))
    exact ((shiftJ_identities_and_dvd_iff pp.pos fit).2.2).mp hit
  · intro dec p pp below _ hit
    by_cases two : p=2
    · subst p
      have upperOdd : (m+h)%2=1 := by omega
      have zero := Nat.mod_eq_zero_of_dvd hit
      rw [Nat.mul_mod,odd,upperOdd] at zero
      omega
    exact dec p pp (by have := pp.two_le; omega) (by have := pp.two_le; omega)
      (((shiftJ_identities_and_dvd_iff pp.pos fit).2.2).mpr hit)

/-- The fixed address S(S+2) is the last integer of the open shell.
It remains in the shortened head exactly when its two known factors are twins. -/
theorem shell_top_head_iff_twins {S : ℕ} (large : 4 ≤ S) :
    S*(S+2) ∈ oddShellHead S ↔ TwinAt S := by
  have composite : ¬(S*(S+2)).Prime := Nat.not_prime_mul (by omega) (by omega)
  have self : tailProduct S S = S*(S+2) := by unfold tailProduct; rw [show 2*(S+1)-S=S+2 by omega]
  have cutoff : shellSourceCutoff S < S := by
    have enough : 2 ≤ (2*S+3).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold shellSourceCutoff
    omega
  have catalog := earlier_tail_addresses_eq (width := 1) (by omega) large
  change _ ↔ S.Prime ∧ (S+2).Prime
  constructor
  · intro head
    have member : S*(S+2) ∈ earlierTailAddresses 1 S := by
      rw [catalog]
      exact Finset.mem_filter.mpr ⟨head,composite⟩
    obtain ⟨q, source, eq⟩ := Finset.mem_image.mp member
    obtain ⟨win, _, top, _⟩ := Finset.mem_filter.mp source
    obtain rfl := tail_product_injective top (Nat.le_refl S) (eq.trans self.symm)
    obtain ⟨_, lp,rp⟩ := (ForwardBitmapStepping.mem_frameWinners (by omega)).mp win
    exact ⟨lp, (show 2*(q+1)-q=q+2 by omega) ▸ rp⟩
  · rintro ⟨lp,rp⟩
    have win : S ∈ FlickerFTDMTransmission.frameWinners 1 (2*(S+1)) :=
      (ForwardBitmapStepping.mem_frameWinners (by omega)).mpr ⟨⟨lp.two_le,by omega⟩,
        lp,(show 2*(S+1)-S=S+2 by omega).symm ▸ rp⟩
    have source : S ∈ earlierTailSources 1 S := Finset.mem_filter.mpr
      ⟨win,cutoff,Nat.le_refl S,lp.eq_two_or_odd.resolve_left (by omega)⟩
    have member : S*(S+2) ∈ earlierTailAddresses 1 S := Finset.mem_image.mpr ⟨S,source,self⟩
    exact (Finset.mem_filter.mp (catalog ▸ member)).1

/-- At m=6k the smaller table through floor(sqrt(6k+1)) suffices to
forecast this shell debit, using the native decoder on both twin rails. -/
theorem twin_slot_iff_boundary_forecasts {k : ℕ} (positive : 1 ≤ k) :
    (IsTwinPrimeSlot k ↔ scheduledHeadHits (6*k+1).sqrt ((6*k-1)*(6*k+1)) = ∅) ∧
    (IsTwinPrimeSlot k ↔ (6*k-1)*(6*k+1) ∈ oddShellHead (6*k-1)) := by
  let m := 6*k
  let Q := (m+1).sqrt+1
  have m6 : 6 ≤ m := by dsimp [m]; omega
  have size : 3 ≤ Q := by
    have lo : 2 ≤ (m+1).sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [Q]; omega
  have cap : (m+1).sqrt < m-1 := by
    apply Nat.sqrt_lt.mpr
    have diff := Nat.sub_add_cancel (by omega : 1 ≤ m)
    have quad := Nat.mul_le_mul_right (m-1) (by omega : 5 ≤ m-1)
    nlinarith
  have wing : InPolignacSquareHorizonWing Q 1 m := by
    refine ⟨by dsimp [Q]; omega, Nat.lt_succ_sqrt _, ?_⟩
    dsimp [m]; omega
  have decode := (polignac_squareHorizon_zero_obstruction_and_iff size).2 wing
  have product := product_head_iff_shift_decoders wing
  change ((m-1).Prime ∧ (m+1).Prime ↔ scheduledHeadHits (m+1).sqrt ((m-1)*(m+1))=∅) ∧
    ((m-1).Prime ∧ (m+1).Prime ↔ (m-1)*(m+1) ∈ oddShellHead (m-1))
  constructor
  · exact (product.trans decode).symm
  · have top := (shell_top_head_iff_twins (S := m-1) (by omega)).symm
    change (m-1).Prime ∧ (m-1+2).Prime ↔ (m-1)*(m-1+2) ∈ oddShellHead (m-1) at top
    rwa [show m-1+2=m+1 by omega] at top

/-- Twin infinitude quantifies over arbitrarily large boundary occurrences.
Legendre's independent count in this same ledger quantifies over every shell. -/
theorem unbounded_twins_iff_boundary_occurrences :
    (∀ B : ℕ, ∃ k, B < k ∧ IsTwinPrimeSlot k) ↔
      ∀ B : ℕ, ∃ k, B < k ∧ (6*k-1)*(6*k+1) ∈ oddShellHead (6*k-1) := by
  constructor
  · intro twins B
    obtain ⟨k,above,slot⟩ := twins B
    exact ⟨k,above,(twin_slot_iff_boundary_forecasts (by omega)).2.mp slot⟩
  · intro occurrences B
    obtain ⟨k,above,top⟩ := occurrences B
    exact ⟨k,above,(twin_slot_iff_boundary_forecasts (by omega)).2.mpr top⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
