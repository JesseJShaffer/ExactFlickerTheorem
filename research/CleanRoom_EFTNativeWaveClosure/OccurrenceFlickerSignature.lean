module

public import OccurrenceFrameFloor
public import NativeFlickerWaveTurnover
public import Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Topologies.Domains.ExactExponentDomains_PrimeEx
open Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
  (phaseSix_eDepthExec_eq_factorization)

theorem occurrence_count_depth {N x p : ℕ} (hx : 1 ≤ x)
    (hp : p.Prime) (h : p ≤ N) :
    (shellOccurrences N x).count p = eDepthExec x p := by
  rw [shellOccurrences,List.count_filter, Nat.primeFactorsList_count_eq,
    phaseSix_eDepthExec_eq_factorization hx hp]
  rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.ble_eq]
  exact Nat.not_lt.mpr h

theorem occurrence_to_bank {N x : ℕ} (hl : N*N < x) :
    (shellOccurrences N x).toFinset = sharpFrontierSources N x := by
  ext p
  rw [List.mem_toFinset,occurrence_source_iff hl]

/-- Source and multiplicity read in the very same physical row. -/
theorem occurrence_native_row (n t r N p : ℕ)
    (hl : N*N < (generatedStage n).primorial*t+r)
    (hu : (generatedStage n).primorial*t+r < (N+1)*(N+1)) :
    let x := (generatedStage n).primorial*t+r
    p ∈ shellOccurrences N x ↔
      ∃ row ∈ (nativeFullFlickerRead n t r).lpfRows,
        row.prime = p ∧ p*p ≤ x ∧ row.exp = (shellOccurrences N x).count p := by
  intro x
  have hx : 1 ≤ x := Nat.zero_lt_of_lt hl
  rw [occurrence_source_iff hl]
  constructor
  · intro h
    obtain ⟨hN,hp,hd,hs⟩ := Finset.mem_filter.mp h
    have hh : p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x :=
      (mem_primeDivisorSupport_iff hx).mpr ⟨hp,hd⟩
    unfold nativeFullFlickerRead
    simp only [ExactSpecies.PrimeEX.DehydratingPrimeEx.lpfExactSignature]
    exact ⟨_,List.mem_map.mpr ⟨p,by simpa using hh,rfl⟩,rfl,hs,
      (occurrence_count_depth hx hp (Finset.mem_Icc.mp hN).2).symm⟩
  · rintro ⟨row,h,he,hs,_⟩
    have hs' : p ∈ nativeProperShadowSources x :=
      (native_shadow_source_iff_full_row n t r p).mpr ⟨row,h,he,hs⟩
    obtain ⟨hp,hd⟩ := (mem_primeDivisorSupport_iff hx).mp (Finset.mem_filter.mp hs').1
    have hN : p ≤ N := le_of_not_gt fun h' =>
      hu.not_ge ((Nat.mul_le_mul h' h').trans hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hN⟩,hp,hd,hs⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
