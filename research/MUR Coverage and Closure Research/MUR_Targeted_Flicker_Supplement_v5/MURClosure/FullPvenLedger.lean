import MURClosure.NativeCofactorAdapter
import MURClosure.TargetedFlicker
import MURClosure.NativePvenCofactor
import Goldbach.Research.PvenChannelPartition

/-!
# Full physical Pven losses and FTDM raster prime banks

Every composite reflected endpoint is assigned to its actual least prime
owner. All ranks are retained through the square cutoff. The native FTDM
raster supplies prime banks on arbitrary physical intervals; the paired read
keeps the full samples at both addresses. No positive all-target margin is
assumed or asserted by these exact ledger identities.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
  (frameWinners pairedRead pairedRead_at)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping
  (mem_frameWinners)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  (buildFTDMLocalWindowSet mkFTDMLocalWindowSet decodeFTDMSample)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (readTDMBurauState)

/-- Complete possible least-prime owners under the physical upper horizon. -/
def fullPvenOwnerPrimes (U : ℕ) : Finset ℕ :=
  (Finset.Icc 2 U.sqrt).filter Nat.Prime

/-- Every composite reflected endpoint, with no rank restriction. -/
def fullPvenLosses (E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun a => ¬ (E - a).Prime)

/-- The disjoint donor row belonging to the actual least-prime owner. -/
def fullPvenDonorRow (E : ℕ) (D : Finset ℕ) (p : ℕ) : Finset ℕ :=
  D.filter (fun a => ¬ (E - a).Prime ∧ (E - a).minFac = p)

theorem mem_fullPvenOwnerPrimes {U p : ℕ} :
    p ∈ fullPvenOwnerPrimes U ↔ p.Prime ∧ p * p ≤ U := by
  simp only [fullPvenOwnerPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.two_le, h.2⟩, h.1⟩⟩

theorem fullPvenDonorRows_disjoint (E : ℕ) (D : Finset ℕ) {p q : ℕ}
    (hne : p ≠ q) :
    Disjoint (fullPvenDonorRow E D p) (fullPvenDonorRow E D q) := by
  apply Finset.disjoint_left.mpr
  intro a hp hq
  exact hne ((Finset.mem_filter.mp hp).2.2.symm.trans
    (Finset.mem_filter.mp hq).2.2)

/-- Exact full-rank partition by LPF; no overlap allowance is needed. -/
theorem fullPvenLosses_card_eq_owner_sum (E : ℕ) (D : Finset ℕ) (U : ℕ)
    (hD : ∀ a ∈ D, 2 ≤ E - a ∧ E - a ≤ U) :
    (fullPvenLosses E D).card =
      ∑ p ∈ fullPvenOwnerPrimes U, (fullPvenDonorRow E D p).card := by
  have hmap : Set.MapsTo (fun a => (E - a).minFac)
      (fullPvenLosses E D) (fullPvenOwnerPrimes U) := by
    intro a ha
    obtain ⟨haD, hcomp⟩ := Finset.mem_filter.mp ha
    obtain ⟨h2, hU⟩ := hD a haD
    have hn1 : E - a ≠ 1 := by intro h; rw [h] at h2; norm_num at h2
    apply mem_fullPvenOwnerPrimes.mpr
    have hsq : (E - a).minFac * (E - a).minFac ≤ E - a := by
      simpa only [pow_two] using
        (Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num : 0 < 2) h2) hcomp)
    exact ⟨Nat.minFac_prime hn1, hsq.trans hU⟩
  have h := Finset.card_eq_sum_card_fiberwise hmap
  simpa only [fullPvenLosses, fullPvenDonorRow, Finset.filter_filter, and_assoc] using h

/-- The native FTDM survivor count and all owned losses exhaust the prime bank. -/
theorem native_fullPven_balance {A E : ℕ} (D : Finset ℕ) (U : ℕ)
    (hA : 0 < A)
    (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hU : ∀ a ∈ D, E - a ≤ U) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      ∑ p ∈ fullPvenOwnerPrimes U, (fullPvenDonorRow E D p).card = D.card := by
  have hphys : ∀ a ∈ D, 2 ≤ E - a ∧ E - a ≤ U := by
    intro a ha
    have hp := (hD a ha).1
    have htwice : a * 2 ≤ E :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp (hD a ha).2
    exact ⟨Nat.le_sub_of_add_le (by linarith [hp.two_le]), hU a ha⟩
  rw [← fullPvenLosses_card_eq_owner_sum E D U hphys,
    native_prime_donor_winners_eq D hA hD]
  exact Finset.card_filter_add_card_filter_not (fun a => (E - a).Prime)

/-- A target-dividing owner has no row once its possible prime seed is absent. -/
theorem fullPvenDonorRow_eq_empty_of_seed_absent
    (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hpE : p ∣ E)
    (hD : ∀ a ∈ D, a.Prime ∧ 2 ≤ E - a) (hseed : p ∉ D) :
    fullPvenDonorRow E D p = ∅ := by
  have hempty := upperProperStrikeDonors_eq_empty_of_seed_absent
    E D p hp hpE (fun a ha => (hD a ha).1) hseed
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨haD, hc, hmin⟩ := Finset.mem_filter.mp ha
  have hnpos : 0 < E - a := lt_of_lt_of_le (by norm_num : 0 < 2) (hD a haD).2
  have hs : p * p ≤ E - a := by
    rw [← hmin]
    simpa only [pow_two] using Nat.minFac_sq_le_self hnpos hc
  have hd : p ∣ E - a := hmin ▸ Nat.minFac_dvd (E - a)
  have hhit : a ∈ upperProperStrikeDonors E D p := Finset.mem_filter.mpr ⟨haD, hs, hd⟩
  rw [hempty] at hhit
  simp at hhit

/-- Pruning target-dividing sources is equality for the full owned loss count. -/
theorem fullPvenLosses_card_eq_nonresonant_sum
    (E : ℕ) (D : Finset ℕ) (U : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ 2 ≤ E - a ∧ E - a ≤ U)
    (hseed : ∀ p ∈ fullPvenOwnerPrimes U, p ∣ E → p ∉ D) :
    (fullPvenLosses E D).card =
      ∑ p ∈ (fullPvenOwnerPrimes U).filter (fun p => ¬ p ∣ E),
        (fullPvenDonorRow E D p).card := by
  rw [fullPvenLosses_card_eq_owner_sum E D U (fun a ha => (hD a ha).2)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hpE : p ∣ E := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
  rw [fullPvenDonorRow_eq_empty_of_seed_absent E D p
    (mem_fullPvenOwnerPrimes.mp hp).1 hpE
    (fun a ha => ⟨(hD a ha).1, (hD a ha).2.1⟩) (hseed p hp hpE)]
  exact Finset.card_empty

/-- The LPF donor fiber is the native clipped owned-composite Pven fiber. -/
theorem fullPvenDonorRow_eq_ownedLosses
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hD : ∀ a ∈ D, 2 ≤ E - a ∧ L ≤ E - a ∧ E - a ≤ U) :
    fullPvenDonorRow E D p = ownedPvenDonorLosses E D L U p := by
  apply Finset.filter_congr
  intro a ha
  rw [mem_nativeOwnedCompositeWindow]
  obtain ⟨h2, hL, hU⟩ := hD a ha
  simp only [h2, hL, hU, true_and]

/-- Complete arbitrary-rank losses are the exact sum of aligned owned cofactors. -/
theorem fullPvenLosses_card_eq_cofactor_sum
    (E : ℕ) (D : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, 2 ≤ E - a ∧ L ≤ E - a ∧ E - a ≤ U) :
    (fullPvenLosses E D).card =
      ∑ p ∈ fullPvenOwnerPrimes U,
        (alignedOwnedPvenCofactors E D L U p).card := by
  rw [fullPvenLosses_card_eq_owner_sum E D U
    (fun a ha => ⟨(hD a ha).1, (hD a ha).2.2⟩)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [fullPvenDonorRow_eq_ownedLosses E D L U p hD]
  exact card_ownedPvenDonorLosses E D L U p (mem_fullPvenOwnerPrimes.mp hp).1

/-- Full FTDM balance in native owned reciprocal coordinates, without a cubic guard. -/
theorem native_fullPven_cofactor_balance {A E : ℕ} (D : Finset ℕ) (L U : ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hclip : ∀ a ∈ D, L ≤ E - a ∧ E - a ≤ U) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      ∑ p ∈ fullPvenOwnerPrimes U,
        (alignedOwnedPvenCofactors E D L U p).card = D.card := by
  have hphys : ∀ a ∈ D, 2 ≤ E - a ∧ L ≤ E - a ∧ E - a ≤ U := by
    intro a ha
    have hp := (hD a ha).1
    have htwice : a * 2 ≤ E :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp (hD a ha).2
    exact ⟨Nat.le_sub_of_add_le (by linarith [hp.two_le]), hclip a ha⟩
  rw [← fullPvenLosses_card_eq_cofactor_sum E D L U hphys,
    native_prime_donor_winners_eq D hA hD]
  exact Finset.card_filter_add_card_filter_not (fun a => (E - a).Prime)

/-- Summing unique owner rows preserves the exact physical nonalignment credit. -/
theorem sum_ownedPvenCofactors_eq_aligned_add_excess
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (∑ p ∈ owners, (ownedPvenCofactors L U p).card) =
      (∑ p ∈ owners, (alignedOwnedPvenCofactors E D L U p).card) +
      ∑ p ∈ owners, (nonalignedOwnedPvenProducts E D L U p).card := by
  calc
    _ = ∑ p ∈ owners,
        ((alignedOwnedPvenCofactors E D L U p).card +
          (nonalignedOwnedPvenProducts E D L U p).card) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [card_ownedPvenCofactors_eq_donor_add_excess E D L U p (howners p hp),
        card_ownedPvenDonorLosses E D L U p (howners p hp)]
    _ = _ := Finset.sum_add_distrib

/-- Exact full-rank compensation for ambient products that face no selected prime donor. -/
theorem native_fullPven_ambient_excess_balance {A E : ℕ}
    (D : Finset ℕ) (L U : ℕ)
    (hA : 0 < A) (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E / 2)
    (hclip : ∀ a ∈ D, L ≤ E - a ∧ E - a ≤ U) :
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      (∑ p ∈ fullPvenOwnerPrimes U, (ownedPvenCofactors L U p).card) =
        D.card + ∑ p ∈ fullPvenOwnerPrimes U,
          (nonalignedOwnedPvenProducts E D L U p).card := by
  rw [sum_ownedPvenCofactors_eq_aligned_add_excess E D
    (fullPvenOwnerPrimes U) L U (fun p hp => (mem_fullPvenOwnerPrimes.mp hp).1)]
  rw [← Nat.add_assoc, native_fullPven_cofactor_balance D L U hA hD hclip]

/-- Exact nonresonant cofactor sum when every target-dividing donor seed is excluded. -/
theorem fullPvenLosses_card_eq_nonresonant_cofactor_sum
    (E : ℕ) (D : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ 2 ≤ E - a ∧ L ≤ E - a ∧ E - a ≤ U)
    (hseed : ∀ p ∈ fullPvenOwnerPrimes U, p ∣ E → p ∉ D) :
    (fullPvenLosses E D).card =
      ∑ p ∈ (fullPvenOwnerPrimes U).filter (fun p => ¬ p ∣ E),
        (alignedOwnedPvenCofactors E D L U p).card := by
  rw [fullPvenLosses_card_eq_nonresonant_sum E D U
    (fun a ha => ⟨(hD a ha).1, (hD a ha).2.1, (hD a ha).2.2.2⟩) hseed]
  apply Finset.sum_congr rfl
  intro p hp
  rw [fullPvenDonorRow_eq_ownedLosses E D L U p (fun a ha => (hD a ha).2)]
  exact card_ownedPvenDonorLosses E D L U p
    (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1

/-- The native FTDM raster's prime bank on an arbitrary inclusive segment. -/
def nativeRasterPrimeBank (A lo hi : ℕ) (hlo : 2 ≤ lo) : Finset ℕ :=
  (buildFTDMLocalWindowSet A lo hi hlo).primeSet

theorem nativeRasterPrimeBank_eq_primes (A lo hi : ℕ) (hlo : 2 ≤ lo) :
    nativeRasterPrimeBank A lo hi hlo = (Finset.Icc lo hi).filter Nat.Prime := by
  ext n
  simp only [nativeRasterPrimeBank, buildFTDMLocalWindowSet,
    Finset.mem_filter, beq_iff_eq]
  exact and_congr_right fun hn =>
    (ExactFlickerTheorem.Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal
      (hlo.trans (Finset.mem_Icc.mp hn).1)).1.symm

theorem mem_nativeRasterPrimeBank {A lo hi a : ℕ} (hlo : 2 ≤ lo) :
    a ∈ nativeRasterPrimeBank A lo hi hlo ↔ lo ≤ a ∧ a ≤ hi ∧ a.Prime := by
  rw [nativeRasterPrimeBank_eq_primes]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem card_nativeRasterPrimeBank (A lo hi : ℕ) (hlo : 2 ≤ lo) :
    (nativeRasterPrimeBank A lo hi hlo).card =
      Nat.primeCounting hi - Nat.primeCounting (lo - 1) := by
  rw [nativeRasterPrimeBank_eq_primes]
  exact prime_interval_card lo hi

/-- Specializing the existing interval raster to the requested N-to-N-squared segment. -/
theorem nativeRasterPrimeBank_square_segment (A N : ℕ) (hN : 2 ≤ N) :
    nativeRasterPrimeBank A N (N * N) hN = (Finset.Icc N (N * N)).filter Nat.Prime ∧
      (nativeRasterPrimeBank A N (N * N) hN).card =
        Nat.primeCounting (N * N) - Nat.primeCounting (N - 1) :=
  ⟨nativeRasterPrimeBank_eq_primes A N (N * N) hN,
   card_nativeRasterPrimeBank A N (N * N) hN⟩

/-- The Goldbach read at a raster address retains both complete native samples. -/
theorem nativeRasterPrimeBank_pairedRead {A E lo hi a : ℕ}
    (hA : 0 < A) (hlo : 2 ≤ lo) (hhi : hi ≤ E)
    (ha : a ∈ nativeRasterPrimeBank A lo hi hlo) :
    pairedRead A E (readTDMBurauState A a) =
      (decodeFTDMSample A a, decodeFTDMSample A (E - a)) := by
  exact pairedRead_at hA (((mem_nativeRasterPrimeBank hlo).mp ha).2.1.trans hhi)

/-- A lower-side raster prime bank fits the native unordered FTDM winner interface. -/
theorem nativeRasterPrimeBank_fullPven_balance
    (A E lo hi : ℕ) (hA : 0 < A) (hlo : 2 ≤ lo) (hhi : hi ≤ E / 2) :
    let D := nativeRasterPrimeBank A lo hi hlo
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      ∑ p ∈ fullPvenOwnerPrimes (E - lo), (fullPvenDonorRow E D p).card =
        Nat.primeCounting hi - Nat.primeCounting (lo - 1) := by
  dsimp only
  rw [← card_nativeRasterPrimeBank A lo hi hlo]
  apply native_fullPven_balance _ _ hA
  · intro a ha
    obtain ⟨hal, hah, hap⟩ := (mem_nativeRasterPrimeBank hlo).mp ha
    exact ⟨hap, hah.trans hhi⟩
  · intro a ha
    exact Nat.sub_le_sub_left ((mem_nativeRasterPrimeBank hlo).mp ha).1 E

/-- The lower raster's reflected clip feeds directly into the exact full-rank cofactor ledger. -/
theorem nativeRasterPrimeBank_full_cofactor_balance
    (A E lo hi : ℕ) (hA : 0 < A) (hlo : 2 ≤ lo) (hhi : hi ≤ E / 2) :
    let D := nativeRasterPrimeBank A lo hi hlo
    (D.filter (fun a => a ∈ frameWinners A E)).card +
      ∑ p ∈ fullPvenOwnerPrimes (E - lo),
        (alignedOwnedPvenCofactors E D (E - hi) (E - lo) p).card =
          Nat.primeCounting hi - Nat.primeCounting (lo - 1) := by
  dsimp only
  rw [← card_nativeRasterPrimeBank A lo hi hlo]
  apply native_fullPven_cofactor_balance _ _ _ hA
  · intro a ha
    obtain ⟨_, hah, hap⟩ := (mem_nativeRasterPrimeBank hlo).mp ha
    exact ⟨hap, hah.trans hhi⟩
  · intro a ha
    obtain ⟨hal, hah, _⟩ := (mem_nativeRasterPrimeBank hlo).mp ha
    exact ⟨Nat.sub_le_sub_left hah E, Nat.sub_le_sub_left hal E⟩

end FiveUP.MUR.ReciprocalCofactor
