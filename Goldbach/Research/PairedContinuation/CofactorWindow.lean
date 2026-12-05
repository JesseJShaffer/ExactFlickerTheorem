import Goldbach.Research.PairedContinuation.PeanoOwnerWindow

/-! Localize the last upper owners by their prime cofactors before reading
the reflected lower addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open Goldbach.Research.SquareTailCoverage (sources mem_sources)

/-- Enumerate each candidate by its least owner q and its greatest factor r,
including the diagonal q=r. Both prime lists use the square-root evaluator. -/
def upperProducts (z L H : ℕ) : Finset ℕ :=
  let owners := (Finset.Icc z H.sqrt).filter fun q => isPrimeSqrtExec q
  owners.biUnion fun q =>
    (((Finset.Icc q (H/q)).filter fun r => isPrimeSqrtExec r ∧ L ≤ q*r).image (q*·))

/-- The quotient upper bound is below the square of the least eligible
source. A hypothetical composite quotient would then have a smaller LPF. -/
theorem composite_mem_upperProducts {A z L H n : ℕ} (hz : 0 < z) (hlo : L ≤ n)
    (hi : n ≤ H) (hn : 2 ≤ n) (floor : H/z < z^2)
    (head : earlierOwnersClear A z n) (hc : ¬ n.Prime) : n ∈ upperProducts z L H := by
  obtain ⟨hq, hd⟩ := window_source_of_composite hn hi head hc
  rw [firstPulseOwner_eq hn] at hq hd
  let q := n.minFac
  obtain ⟨hrange, hp⟩ := Finset.mem_filter.mp hq
  obtain ⟨hzq, hroot⟩ := Finset.mem_Icc.mp hrange
  obtain ⟨r, hprod⟩ := hd
  change n = q*r at hprod
  have hqr : q ≤ r := by
    have hsq := Nat.minFac_sq_le_self (by linarith : 0 < n) hc
    change q^2 ≤ n at hsq
    rw [sq, hprod] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp.pos
  have hrH : r ≤ H/q := (Nat.le_div_iff_mul_le hp.pos).mpr
    (calc r*q = n := (Nat.mul_comm ..).trans hprod.symm
          _ ≤ H := hi)
  have hzr : r ≤ H/z := (Nat.le_div_iff_mul_le hz).mpr (by
    calc
      r*z ≤ r*q := Nat.mul_le_mul_left _ hzq
      _ ≤ H := by simpa only [mul_comm r q, ← hprod] using hi)
  have hr : r.Prime := by
    by_contra h
    have h₂ : 2 ≤ r := hp.two_le.trans hqr
    have hdiv : r.minFac ∣ n := hprod ▸ (Nat.minFac_dvd r).trans (dvd_mul_left r q)
    have hqf := Nat.minFac_le_of_dvd (Nat.minFac_prime (fun h1 => by linarith)).two_le hdiv
    exact (not_le.mpr floor) (((Nat.pow_le_pow_left (hzq.trans hqf) 2).trans
      (Nat.minFac_sq_le_self (by linarith) h)).trans hzr)
  apply Finset.mem_biUnion.mpr
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzq, hroot⟩,
    (isPrimeSqrtExec_eq_true_iff_prime _).mpr hp⟩, Finset.mem_image.mpr ⟨r, ?_, hprod.symm⟩⟩
  simp only [Finset.mem_filter, Finset.mem_Icc, isPrimeSqrtExec_eq_true_iff_prime]
  exact ⟨⟨hqr, hrH⟩, hr, hprod ▸ hlo⟩

/-- To bound every clipped interval, it suffices to start each test at its
first actual product. The empty clip has zero cost. -/
theorem local_product_cap (P : Finset ℕ) {a b w k : ℕ} (hw : b ≤ a+w)
    (atProducts : ∀ n ∈ P, (P.filter fun m => n ≤ m ∧ m ≤ n+w).card ≤ k) :
    (P.filter fun m => a ≤ m ∧ m ≤ b).card ≤ k := by
  let C := P.filter fun m => a ≤ m ∧ m ≤ b
  change C.card ≤ k
  by_cases hn : C.Nonempty
  · let n := C.min' hn
    obtain ⟨hnP, hclip⟩ := Finset.mem_filter.mp (C.min'_mem hn)
    apply le_trans _ (atProducts n hnP)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxP, hxI⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxP, C.min'_le x hx, by linarith [hclip.1, hxI.2]⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Deduplicate by the physical coordinate before counting. A losing
prime lower address maps injectively to an actual product on the upper side. -/
theorem frame_product_budget {A E z L H l u : ℕ} (C : Finset ℕ) (hA : 0 < A)
    (hz : 0 < z) (floor : H/z < z^2)
    (bank : ∀ a ∈ C, a.Prime ∧ a ≤ E/2 ∧ L ≤ E-a ∧ E-a ≤ H ∧
      l ≤ E-a ∧ E-a ≤ u ∧ earlierOwnersClear A z (E-a)) :
    C.card ≤ (C.filter fun a => a ∈ frameWinners A E).card +
      ((upperProducts z L H).filter fun m => l ≤ m ∧ m ≤ u).card := by
  let bad := C.filter fun a => a ∉ frameWinners A E
  have badBound : bad.card ≤ ((upperProducts z L H).filter fun m => l ≤ m ∧ m ≤ u).card := by
    apply Finset.card_le_card_of_injOn (fun a => E-a)
    · intro a ha
      obtain ⟨hC, hm⟩ := Finset.mem_filter.mp ha
      obtain ⟨hp, hmid, hL, hH, hl, hu, hhead⟩ := bank a hC
      have h₂ := hp.two_le
      have hc : ¬ (E-a).Prime := fun h => hm ((mem_frameWinners hA).mpr ⟨⟨h₂,hmid⟩,hp,h⟩)
      exact Finset.mem_filter.mpr ⟨composite_mem_upperProducts (n := E-a) hz hL hH
        (Nat.le_sub_of_add_le (by linarith [Nat.div_mul_le_self E 2])) floor hhead hc, hl, hu⟩
    · intro a ha b hb eqn
      have ham := (bank a (Finset.mem_filter.mp ha).1).2.1
      have hbm := (bank b (Finset.mem_filter.mp hb).1).2.1
      change E-a = E-b at eqn
      have haE := Nat.sub_add_cancel (ham.trans (Nat.div_le_self E 2))
      have hbE := Nat.sub_add_cancel (hbm.trans (Nat.div_le_self E 2))
      linarith
  have split := Finset.card_filter_add_card_filter_not (s := C) (fun a => a ∈ frameWinners A E)
  change _ + bad.card = C.card at split
  linarith

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
