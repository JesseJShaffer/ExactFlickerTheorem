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
  have fit : h ≤ m := le_trans (Nat.le_add_right h Q) low
  rw [scheduled_head_empty]
  constructor
  · intro clear p pp _ below hit
    apply clear p pp (Nat.le_sub_of_add_le (Nat.succ_le_of_lt below))
      (Nat.mul_le_mul (le_trans (le_of_lt below) (Nat.le_sub_of_add_le' low)) (by linarith : p ≤ m+h))
    exact ((shiftJ_identities_and_dvd_iff pp.pos fit).2.2).mp hit
  · intro dec p pp below _ hit
    by_cases two : p=2
    · subst p
      have hsub : m - h + h = m := Nat.sub_add_cancel fit
      have hgap : (m - h) + 2 * h = m + h := by linarith only [hsub]
      have upperOdd : (m+h)%2=1 := by
        rw [← hgap, Nat.add_mul_mod_self_left, odd]
      have zero := Nat.mod_eq_zero_of_dvd hit
      rw [Nat.mul_mod,odd,upperOdd] at zero
      norm_num at zero
    have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne pp.two_le (Ne.symm two))
    have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero fun hQ0 => by
      rw [hQ0, Nat.zero_sub] at below
      exact Nat.not_le_of_lt pp.pos below
    have hQsub : Q - 1 + 1 = Q := Nat.sub_add_cancel hQpos
    exact dec p pp hp3 (by linarith only [below, hQsub])
      (((shiftJ_identities_and_dvd_iff pp.pos fit).2.2).mpr hit)

/-- The fixed address S(S+2) is the last integer of the open shell.
It remains in the shortened head exactly when its two known factors are twins. -/
theorem shell_top_head_iff_twins {S : ℕ} (large : 4 ≤ S) :
    S*(S+2) ∈ oddShellHead S ↔ TwinAt S := by
  have composite : ¬(S*(S+2)).Prime := Nat.not_prime_mul (by linarith) (by linarith)
  have hdiff : ∀ n : ℕ, 2*(n+1)-n = n+2 := fun _ => Nat.sub_eq_of_eq_add (by ring)
  have self : tailProduct S S = S*(S+2) := by unfold tailProduct; rw [hdiff S]
  have cutoff : shellSourceCutoff S < S := by
    have enough : 2 ≤ (2*S+3).sqrt := Nat.le_sqrt.mpr (by linarith)
    have upper : (2*S+3).sqrt ≤ S+1 :=
      Nat.le_of_lt_succ (show (2*S+3).sqrt < (S+1)+1 from Nat.sqrt_lt.mpr (by nlinarith))
    have hsub := Nat.sub_add_cancel upper
    unfold shellSourceCutoff
    linarith
  have catalog := earlier_tail_addresses_eq (width := 1) Nat.one_pos large
  change _ ↔ S.Prime ∧ (S+2).Prime
  constructor
  · intro head
    have member : S*(S+2) ∈ earlierTailAddresses 1 S := by
      rw [catalog]
      exact Finset.mem_filter.mpr ⟨head,composite⟩
    obtain ⟨q, source, eq⟩ := Finset.mem_image.mp member
    obtain ⟨win, _, top, _⟩ := Finset.mem_filter.mp source
    obtain rfl := tail_product_injective top (Nat.le_refl S) (eq.trans self.symm)
    obtain ⟨_, lp,rp⟩ := (ForwardBitmapStepping.mem_frameWinners Nat.one_pos).mp win
    exact ⟨lp, hdiff q ▸ rp⟩
  · rintro ⟨lp,rp⟩
    have win : S ∈ FlickerFTDMTransmission.frameWinners 1 (2*(S+1)) :=
      (ForwardBitmapStepping.mem_frameWinners Nat.one_pos).mpr
        ⟨⟨lp.two_le, by rw [Nat.mul_div_cancel_left (S+1) Nat.zero_lt_two]; exact Nat.le_succ S⟩,
        lp, (hdiff S).symm ▸ rp⟩
    have source : S ∈ earlierTailSources 1 S := Finset.mem_filter.mpr
      ⟨win,cutoff,Nat.le_refl S,lp.eq_two_or_odd.resolve_left (by linarith)⟩
    have member : S*(S+2) ∈ earlierTailAddresses 1 S := Finset.mem_image.mpr ⟨S,source,self⟩
    exact (Finset.mem_filter.mp (catalog ▸ member)).1

/-- At m=6k the smaller table through floor(sqrt(6k+1)) suffices to
forecast this shell debit, using the native decoder on both twin rails. -/
theorem twin_slot_iff_boundary_forecasts {k : ℕ} (positive : 1 ≤ k) :
    (IsTwinPrimeSlot k ↔ scheduledHeadHits (6*k+1).sqrt ((6*k-1)*(6*k+1)) = ∅) ∧
    (IsTwinPrimeSlot k ↔ (6*k-1)*(6*k+1) ∈ oddShellHead (6*k-1)) := by
  let m := 6*k
  let Q := (m+1).sqrt+1
  have m6 : 6 ≤ m := by dsimp [m]; linarith
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (by linarith)
  have size : 3 ≤ Q := by
    have lo : 2 ≤ (m+1).sqrt := Nat.le_sqrt.mpr (by linarith)
    dsimp [Q]; linarith
  have cap : (m+1).sqrt < m-1 := by
    apply Nat.sqrt_lt.mpr
    have quad := Nat.mul_le_mul_right (m-1) (by linarith : 5 ≤ m-1)
    nlinarith
  have wing : InPolignacSquareHorizonWing Q 1 m := by
    refine ⟨?_, Nat.lt_succ_sqrt _, (wheel_6k_pm1_coprime_2_3 positive).1⟩
    have hcap_le : (m+1).sqrt + 1 ≤ m-1 := Nat.succ_le_of_lt cap
    dsimp [Q]; linarith
  have decode := (polignac_squareHorizon_zero_obstruction_and_iff size).2 wing
  have product := product_head_iff_shift_decoders wing
  change ((m-1).Prime ∧ (m+1).Prime ↔ scheduledHeadHits (m+1).sqrt ((m-1)*(m+1))=∅) ∧
    ((m-1).Prime ∧ (m+1).Prime ↔ (m-1)*(m+1) ∈ oddShellHead (m-1))
  constructor
  · exact (product.trans decode).symm
  · have top := (shell_top_head_iff_twins (S := m-1) (by linarith)).symm
    change (m-1).Prime ∧ (m-1+2).Prime ↔ (m-1)*(m-1+2) ∈ oddShellHead (m-1) at top
    rwa [show m-1+2=m+1 by linarith] at top

/-- Twin infinitude quantifies over arbitrarily large boundary occurrences.
Legendre's independent count in this same ledger quantifies over every shell. -/
theorem unbounded_twins_iff_boundary_occurrences :
    (∀ B : ℕ, ∃ k, B < k ∧ IsTwinPrimeSlot k) ↔
      ∀ B : ℕ, ∃ k, B < k ∧ (6*k-1)*(6*k+1) ∈ oddShellHead (6*k-1) := by
  constructor
  · intro twins B
    obtain ⟨k,above,slot⟩ := twins B
    exact ⟨k,above,(twin_slot_iff_boundary_forecasts (Nat.lt_of_le_of_lt (Nat.zero_le B) above)).2.mp slot⟩
  · intro occurrences B
    obtain ⟨k,above,top⟩ := occurrences B
    exact ⟨k,above,(twin_slot_iff_boundary_forecasts (Nat.lt_of_le_of_lt (Nat.zero_le B) above)).2.mpr top⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
