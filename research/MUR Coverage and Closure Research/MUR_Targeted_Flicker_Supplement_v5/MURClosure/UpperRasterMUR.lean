import MURClosure.FullPvenLedger

/-!
# Upper FTDM prime rasters and the exact strict MUR ledger

An upper prime bank is reflected into the native lower-coordinate winner
frame. The reflection preserves cardinality on the physical interval.
Every failed reflection is counted by its actual least-prime owner through
the full square cutoff, with arbitrary cofactor rank retained.

For C(M) = primes in [M+1, 2M-3], the exact winner term is the strict lower
frame a < M. A prime midpoint is outside this chosen upper bank.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- Upper-prime successes reflect exactly into the corresponding native lower frame. -/
theorem upperRaster_prime_reflection_eq_frameWinners
    (A E lo hi : ℕ) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hupper : E ≤ 2 * lo) (hhi : hi ≤ E - 2) :
    let D := nativeRasterPrimeBank A lo hi hlo
    ((D.filter (fun g => (E - g).Prime)).image (fun g => E - g)) =
      (frameWinners A E).filter (fun a => E - a ∈ D) := by
  dsimp only
  ext a
  constructor
  · intro ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hgD, hrefPrime⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgl, hgh, hgPrime⟩ := (mem_nativeRasterPrimeBank hlo).mp hgD
    have hgE : g ≤ E := hgh.trans (hhi.trans (Nat.sub_le E 2))
    have hsum : E - g + g = E := Nat.sub_add_cancel hgE
    have hhalf : E - g ≤ E / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    have hreflect : E - (E - g) = g := Nat.sub_sub_self hgE
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact (mem_frameWinners hA).mpr
        ⟨⟨hrefPrime.two_le, hhalf⟩, hrefPrime, by simpa only [hreflect] using hgPrime⟩
    · simpa only [hreflect] using hgD
  · intro ha
    obtain ⟨haW, hrefD⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨_, hahalf⟩, haPrime, _⟩ := (mem_frameWinners hA).mp haW
    have haE : a ≤ E := hahalf.trans (Nat.div_le_self E 2)
    have hreflect : E - (E - a) = a := Nat.sub_sub_self haE
    exact Finset.mem_image.mpr
      ⟨E - a, Finset.mem_filter.mpr
        ⟨hrefD, by simpa only [hreflect] using haPrime⟩, hreflect⟩

theorem card_upperRaster_prime_reflection
    (A E lo hi : ℕ) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hupper : E ≤ 2 * lo) (hhi : hi ≤ E - 2) :
    let D := nativeRasterPrimeBank A lo hi hlo
    (D.filter (fun g => (E - g).Prime)).card =
      ((frameWinners A E).filter (fun a => E - a ∈ D)).card := by
  dsimp only
  rw [← upperRaster_prime_reflection_eq_frameWinners A E lo hi hA hlo hupper hhi]
  symm
  apply Finset.card_image_of_injOn
  intro g hg k hk heq
  have hgE : g ≤ E := ((mem_nativeRasterPrimeBank hlo).mp
    (Finset.mem_filter.mp hg).1).2.1.trans (hhi.trans (Nat.sub_le E 2))
  have hkE : k ≤ E := ((mem_nativeRasterPrimeBank hlo).mp
    (Finset.mem_filter.mp hk).1).2.1.trans (hhi.trans (Nat.sub_le E 2))
  have htwice := congrArg (fun n : ℕ => E - n) heq
  simpa only [Nat.sub_sub_self hgE, Nat.sub_sub_self hkE] using htwice

/-- Every possible composite owner lies below an upper bank's lower endpoint.
Thus all target-dividing owner seeds are absent automatically. -/
theorem upperRaster_owner_seed_absent (A E lo hi : ℕ) (hlo : 2 ≤ lo)
    (hupper : E ≤ 2 * lo) :
    ∀ p ∈ fullPvenOwnerPrimes (E - lo), p ∉ nativeRasterPrimeBank A lo hi hlo := by
  intro p hp hpD
  obtain ⟨hpPrime, hpsq⟩ := mem_fullPvenOwnerPrimes.mp hp
  have hU : E - lo ≤ lo :=
    Nat.sub_le_of_le_add (by simpa only [two_mul] using hupper)
  have hle : lo ≤ p := ((mem_nativeRasterPrimeBank hlo).mp hpD).1
  have hs : p * p ≤ p := hpsq.trans (hU.trans hle)
  nlinarith [hpPrime.two_le]

/-- Exact upper-prime-raster balance, with automatic target-dividing-source pruning.
All reflected composite ranks are retained through sqrt(E-lo). -/
theorem upperRaster_fullPven_balance
    (A E lo hi : ℕ) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hupper : E ≤ 2 * lo) (hhi : hi ≤ E - 2) :
    let D := nativeRasterPrimeBank A lo hi hlo
    ((frameWinners A E).filter (fun a => E - a ∈ D)).card +
      ∑ p ∈ (fullPvenOwnerPrimes (E - lo)).filter (fun p => ¬ p ∣ E),
        (alignedOwnedPvenCofactors E D (E - hi) (E - lo) p).card =
      Nat.primeCounting hi - Nat.primeCounting (lo - 1) := by
  intro D
  have hD : ∀ g ∈ D, g.Prime ∧ 2 ≤ E - g ∧ E - hi ≤ E - g ∧ E - g ≤ E - lo := by
    intro g hg
    obtain ⟨hgl, hgh, hgPrime⟩ := (mem_nativeRasterPrimeBank hlo).mp hg
    have hgE : g ≤ E := hgh.trans (hhi.trans (Nat.sub_le E 2))
    have hE2 : 2 ≤ E := (hlo.trans hgl).trans hgE
    have hg2 : g + 2 ≤ E := (Nat.le_sub_iff_add_le hE2).mp (hgh.trans hhi)
    exact ⟨hgPrime, Nat.le_sub_of_add_le (by simpa only [add_comm] using hg2),
      Nat.sub_le_sub_left hgh E, Nat.sub_le_sub_left hgl E⟩
  have hseed : ∀ p ∈ fullPvenOwnerPrimes (E - lo), p ∣ E → p ∉ D := by
    intro p hp _
    exact upperRaster_owner_seed_absent A E lo hi hlo hupper p hp
  have hlos := fullPvenLosses_card_eq_nonresonant_cofactor_sum E D (E - hi) (E - lo) hD hseed
  have hwin := card_upperRaster_prime_reflection A E lo hi hA hlo hupper hhi
  have hcard : D.card = Nat.primeCounting hi - Nat.primeCounting (lo - 1) :=
    card_nativeRasterPrimeBank A lo hi hlo
  rw [← hcard, ← hlos, ← hwin]
  exact Finset.card_filter_add_card_filter_not (fun g => (E - g).Prime)

/-- The user's concrete strict upper MUR prime bank, supplied by the native raster. -/
def murUpperPrimeBank (A M : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  nativeRasterPrimeBank A (M + 1) (2 * M - 3) (by linarith)

theorem mem_murUpperPrimeBank {A M g : ℕ} (hM : 3 ≤ M) :
    g ∈ murUpperPrimeBank A M hM ↔ M < g ∧ g ≤ 2 * M - 3 ∧ g.Prime := by
  simpa only [murUpperPrimeBank, Nat.add_one_le_iff] using
    (mem_nativeRasterPrimeBank (A := A) (hi := 2 * M - 3) (a := g)
      (by linarith : 2 ≤ M + 1))

theorem card_murUpperPrimeBank (A M : ℕ) (hM : 3 ≤ M) :
    (murUpperPrimeBank A M hM).card = Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  simpa only [murUpperPrimeBank, Nat.add_sub_cancel] using
    card_nativeRasterPrimeBank A (M + 1) (2 * M - 3) (by linarith : 2 ≤ M + 1)

/-- At E=2M with M>=3, the chosen bank corresponds exactly to strict off-midpoint winners.
The endpoint 2 cannot be a winner because its other endpoint would be even and at least four. -/
theorem murUpperPrimeBank_frameWinners_eq_strict (A M : ℕ) (hA : 0 < A) (hM : 3 ≤ M) :
    ((frameWinners A (2 * M)).filter (fun a => 2 * M - a ∈ murUpperPrimeBank A M hM)) =
      (frameWinners A (2 * M)).filter (fun a => a < M) := by
  ext a
  constructor
  · intro ha
    obtain ⟨haW, hrefD⟩ := Finset.mem_filter.mp ha
    have hlow : M < 2 * M - a := (mem_murUpperPrimeBank hM).mp hrefD |>.1
    have hahalf := ((mem_frameWinners hA).mp haW).1.2
    have haM : a ≤ M := by
      simpa only [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)] using hahalf
    have haE : a ≤ 2 * M := by linarith
    have hsum : 2 * M - a + a = 2 * M := Nat.sub_add_cancel haE
    exact Finset.mem_filter.mpr ⟨haW, by linarith⟩
  · intro ha
    obtain ⟨haW, halt⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨ha2, _⟩, _, hrefPrime⟩ := (mem_frameWinners hA).mp haW
    have haE : a ≤ 2 * M := by linarith
    have hsum : 2 * M - a + a = 2 * M := Nat.sub_add_cancel haE
    have ha3 : 3 ≤ a := by
      by_contra hnot
      have haeq : a = 2 := by linarith
      have hdiv : 2 ∣ 2 * M - 2 := Nat.dvd_sub (dvd_mul_right 2 M) (dvd_refl 2)
      have hp : (2 * M - 2).Prime := by simpa only [haeq] using hrefPrime
      have heq : 2 = 2 * M - 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv
      have hsub : 2 * M - 2 + 2 = 2 * M := Nat.sub_add_cancel (by linarith)
      linarith
    exact Finset.mem_filter.mpr ⟨haW, (mem_murUpperPrimeBank hM).mpr
      ⟨by linarith, Nat.sub_le_sub_left ha3 (2 * M), hrefPrime⟩⟩

/-- Exact full-rank H-bridge for C(M)=primes[M+1,2M-3].
There is no uncounted residual composite species and no positive-margin premise. -/
theorem murUpperPrimeBank_fullPven_balance (A M : ℕ) (hA : 0 < A) (hM : 3 ≤ M) :
    let D := murUpperPrimeBank A M hM
    ((frameWinners A (2 * M)).filter (fun a => a < M)).card +
      ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
        (alignedOwnedPvenCofactors (2 * M) D 3 (M - 1) p).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  dsimp only
  have hL : 2 * M - (2 * M - 3) = 3 := Nat.sub_sub_self (by linarith)
  have hU : 2 * M - (M + 1) = M - 1 := by
    have hfirst : 2 * M - (M + 1) + (M + 1) = 2 * M := Nat.sub_add_cancel (by linarith)
    have hsecond : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
    linarith
  have h := upperRaster_fullPven_balance A (2 * M) (M + 1) (2 * M - 3)
    hA (by linarith) (by linarith) (Nat.sub_le_sub_left (by norm_num : 2 ≤ 3) (2 * M))
  dsimp only at h
  change ((frameWinners A (2 * M)).filter
      (fun a => 2 * M - a ∈ murUpperPrimeBank A M hM)).card +
    ∑ p ∈ (fullPvenOwnerPrimes (2 * M - (M + 1))).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M hM)
        (2 * M - (2 * M - 3)) (2 * M - (M + 1)) p).card =
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting ((M + 1) - 1) at h
  rw [hL, hU, Nat.add_sub_cancel, murUpperPrimeBank_frameWinners_eq_strict A M hA hM] at h
  exact h

end FiveUP.MUR.ReciprocalCofactor
