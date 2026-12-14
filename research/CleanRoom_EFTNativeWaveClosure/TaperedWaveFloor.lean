module

public import TaperedLeastPair
public import NearestSquareWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

theorem tapered_frame_address {i j N : ℕ} (hi : i ∈ Finset.range N)
    (hj : j ∈ Finset.range N) :
    N*N < N*N+i+j+1 ∧ N*N+i+j+1 < (N+1)*(N+1) := by
  have h := Finset.mem_range.mp hi
  have k := Finset.mem_range.mp hj
  constructor <;> linarith

/-- Absolute error on the sum of the prime contribution and the signed
first-source debit. The certificate applies at every positive shell index. -/
theorem tapered_shell_error {N : ℕ} (hn : 1 ≤ N) (B : ℕ) :
    |phaseTriangle (N*N) N (taperedDebit N B) +
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) -
      (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2| ≤ (B:ℚ)*N*((N:ℚ)^2-1)/12 := by
  have he : phaseTriangle (N*N) N (taperedShadow N B) =
      phaseTriangle (N*N) N (taperedDebit N B) +
        taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
    unfold phaseTriangle
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := tapered_frame_address hi hj
    exact tapered_shadow_split hn h1 h2 B
  rw [← he]
  exact tapered_triangle_error hn (N*N) B

theorem tapered_shell_floor {N : ℕ} (hn : 1 ≤ N) (B : ℕ) :
    taperedFloor N B - phaseTriangle (N*N) N (taperedDebit N B) ≤
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have h := (abs_le.mp (tapered_shell_error hn B)).1
  unfold taperedFloor
  linarith only [h]

theorem tapered_witness_stages {N B : ℕ} (hn : 2 ≤ N) (hb : 0 < B)
    (hc : phaseTriangle (N*N) N (taperedDebit N B) < taperedFloor N B) :
    ∃ x, x.Prime ∧ N*N < x ∧ x < (N+1)*(N+1) ∧
      ∀ j : ℕ, (generatedStage j).primorial ≤ 2*N →
        let W := (generatedStage j).primorial
        let s := nearStart N W x
        1 ≤ s/W ∧ s%W < W ∧ s/W*W+s%W=s ∧
        N*N < s/W*W+s%W ∧ (s/W+1)*W+s%W ≤ (N+1)*(N+1) ∧
        x ∈ waveInterval W (s%W) (s/W) ∧ ¬ waveIsDead W (s%W) (s/W) := by
  have h := (sub_pos.mpr hc).trans_le (tapered_shell_floor (by linarith : 1 ≤ N) B)
  have hp := pos_of_mul_pos_right h (tapered_mass_pos hn hb).le
  have hex : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range N, (N*N+i+j+1).Prime := by
    by_contra! hno
    apply hp.not_ge
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    simp [hno i hi j hj]
  obtain ⟨i,hi,j,hj,hp'⟩ := hex
  obtain ⟨hl,hu⟩ := tapered_frame_address hi hj
  refine ⟨_,hp',hl,hu,fun a ha => ?_⟩
  have hw : 2 ≤ (generatedStage a).primorial := by
    rw [(generatedStage_invariant a).2.2.1]
    exact genPrimorial_two_le _
  exact near_live_frame hl hu hw ha hp'

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
