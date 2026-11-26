import MURClosure.CayleyChordEnergy
import MURClosure.UpperRasterMUR

/-!
# Native upper-bank escape from an exact Cayley energy deficit

The radius bank is the image of the actual native upper-prime bank. Its
obstruction catalog contains exactly the radii with nonprime lower endpoint.
The strict energy comparison remains an explicit quantitative hypothesis.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- Original radii of the actual native upper primes in [M+1,2M-3]. -/
def nativeCayleyUpperRadii (A M : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  (murUpperPrimeBank A M hM).image (fun g => g - M)

/-- The complete reflected-nonprime catalog on those same physical radii. -/
def nativeCayleyObstructionRadii (A M : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  (nativeCayleyUpperRadii A M hM).filter (fun r => ¬ (M - r).Prime)

/-- Radius membership retains the strict upper bank and its actual prime endpoint. -/
theorem mem_nativeCayleyUpperRadii {A M r : ℕ} (hM : 3 ≤ M) :
    r ∈ nativeCayleyUpperRadii A M hM ↔
      0 < r ∧ r ≤ M - 3 ∧ (M + r).Prime := by
  have hM3 : M - 3 + 3 = M := Nat.sub_add_cancel hM
  have hE3 : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  constructor
  · intro hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hMg, hgU, hgP⟩ := (mem_murUpperPrimeBank hM).mp hg
    have hadd : g - M + M = g := Nat.sub_add_cancel hMg.le
    refine ⟨Nat.sub_pos_iff_lt.mpr hMg, by linarith, ?_⟩
    simpa only [Nat.add_comm M, hadd] using hgP
  · rintro ⟨hr0, hrU, hrP⟩
    apply Finset.mem_image.mpr
    refine ⟨M + r, (mem_murUpperPrimeBank hM).mpr ⟨by linarith, by linarith, hrP⟩, ?_⟩
    exact Nat.add_sub_cancel_left M r

/-- Translation to radii preserves the complete native upper-prime supply. -/
theorem card_nativeCayleyUpperRadii (A M : ℕ) (hM : 3 ≤ M) :
    (nativeCayleyUpperRadii A M hM).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  rw [nativeCayleyUpperRadii, Finset.card_image_of_injOn]
  · exact card_murUpperPrimeBank A M hM
  · intro g hg k hk heq
    have hgM := ((mem_murUpperPrimeBank hM).mp hg).1.le
    have hkM := ((mem_murUpperPrimeBank hM).mp hk).1.le
    have h := congrArg (fun n => n + M) heq
    simpa only [Nat.sub_add_cancel hgM, Nat.sub_add_cancel hkM] using h

/-- The obstruction catalog keeps every reflected nonprime on the actual upper rail. -/
theorem mem_nativeCayleyObstructionRadii {A M r : ℕ} (hM : 3 ≤ M) :
    r ∈ nativeCayleyObstructionRadii A M hM ↔
      0 < r ∧ r ≤ M - 3 ∧ (M + r).Prime ∧ ¬ (M - r).Prime := by
  simp only [nativeCayleyObstructionRadii, Finset.mem_filter,
    mem_nativeCayleyUpperRadii hM, and_assoc]

private theorem nativeCayley_reflection {M r : ℕ} (hr : r ≤ M) :
    2 * M - (M - r) = M + r := by
  have hsub : M - r + r = M := Nat.sub_add_cancel hr
  have hle : M - r ≤ 2 * M := (Nat.sub_le M r).trans (by linarith)
  have hsum := Nat.sub_add_cancel hle
  linarith

/-- Escaping the complete catalog is exactly a native winner at the reflected radius. -/
theorem mem_nativeCayleyEscape {A M r : ℕ} (hA : 0 < A) (hM : 3 ≤ M) :
    r ∈ nativeCayleyUpperRadii A M hM \ nativeCayleyObstructionRadii A M hM ↔
      0 < r ∧ r ≤ M - 3 ∧ M - r ∈ frameWinners A (2 * M) := by
  constructor
  · intro hr
    obtain ⟨hrR, hrC⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hr0, hrU, hrP⟩ := (mem_nativeCayleyUpperRadii hM).mp hrR
    have hlo : (M - r).Prime := by
      by_contra hnot
      exact hrC (Finset.mem_filter.mpr ⟨hrR, hnot⟩)
    refine ⟨hr0, hrU, (mem_frameWinners hA).mpr ⟨⟨hlo.two_le, ?_⟩, hlo, ?_⟩⟩
    · simpa only [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)] using Nat.sub_le M r
    · simpa only [nativeCayley_reflection (hrU.trans (Nat.sub_le M 3))] using hrP
  · rintro ⟨hr0, hrU, hrW⟩
    obtain ⟨_, hlo, hupper⟩ := (mem_frameWinners hA).mp hrW
    have hrP : (M + r).Prime := by
      simpa only [nativeCayley_reflection (hrU.trans (Nat.sub_le M 3))] using hupper
    refine Finset.mem_sdiff.mpr ⟨(mem_nativeCayleyUpperRadii hM).mpr ⟨hr0, hrU, hrP⟩, ?_⟩
    intro hrC
    exact (Finset.mem_filter.mp hrC).2 hlo

/-- A supplied deficit on the actual bank yields both prime endpoints and a native witness. -/
theorem nativeCayley_energy_deficit_escape (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hgap : nativeCayleyBankEnergy M 0 (M - 2)
        (nativeCayleyUpperRadii A M (by linarith)) <
      nativeCayleyBankEnergy M 0 (M - 2)
        (nativeCayleyObstructionRadii A M (by linarith))) :
    ∃ r ∈ nativeCayleyUpperRadii A M (by linarith),
      (M + r).Prime ∧ (M - r).Prime ∧
        M - r ∈ frameWinners A (2 * M) ∧ M - r < M := by
  have hM3 : 3 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hsub3 := Nat.sub_add_cancel hM3
  have hsub2 := Nat.sub_add_cancel (show 2 ≤ M by linarith)
  have hR : ∀ r ∈ nativeCayleyUpperRadii A M hM3, 0 < r ∧ r < M - 2 := by
    intro r hr
    obtain ⟨hr0, hrU, _⟩ := (mem_nativeCayleyUpperRadii hM3).mp hr
    exact ⟨hr0, by linarith⟩
  have hC : ∀ r ∈ nativeCayleyObstructionRadii A M hM3, 0 ≤ r ∧ r ≤ M - 2 := by
    intro r hr
    exact ⟨Nat.zero_le r, (hR r (Finset.mem_filter.mp hr).1).2.le⟩
  obtain ⟨r, hr, _⟩ := nativeCayleyBankEnergy_deficit_witness hMpos (Nat.sub_le M 2)
    (nativeCayleyUpperRadii A M hM3) (nativeCayleyObstructionRadii A M hM3) hR hC hgap
  have hrR := (Finset.mem_sdiff.mp hr).1
  obtain ⟨hr0, _, hrW⟩ := (mem_nativeCayleyEscape hA hM3).mp hr
  exact ⟨r, hrR, ((mem_nativeCayleyUpperRadii hM3).mp hrR).2.2,
    ((mem_frameWinners hA).mp hrW).2.1, hrW, Nat.sub_lt hMpos hr0⟩

/-- The energy comparison connects directly to the existing native lower-coordinate frame. -/
theorem nativeCayley_energy_deficit_winner (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hgap : nativeCayleyBankEnergy M 0 (M - 2)
        (nativeCayleyUpperRadii A M (by linarith)) <
      nativeCayleyBankEnergy M 0 (M - 2)
        (nativeCayleyObstructionRadii A M (by linarith))) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  obtain ⟨r, _, _, _, hrW, hrM⟩ := nativeCayley_energy_deficit_escape A M hA hM hgap
  exact ⟨M - r, hrW, hrM⟩

end FiveUP.MUR.ReciprocalCofactor
