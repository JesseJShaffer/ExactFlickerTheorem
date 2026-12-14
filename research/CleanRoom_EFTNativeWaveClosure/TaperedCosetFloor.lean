module

public import TaperedLaneDebit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

def cosetCharge (N W h B : ℕ) : ℚ :=
  ∑ a ∈ translatedCoset W (N*N), laneTriangle (N*N+a) W h (laneDebit N h B)

def cosetPrimeWeight (N W h : ℕ) : ℚ :=
  ∑ a ∈ translatedCoset W (N*N),
    laneTriangle (N*N+a) W h (fun x => if x.Prime then 1 else 0)

/-- Full physical sum with all unit slots at the same square phase. -/
theorem tapered_coset_floor {N W h : ℕ} (hw : 0 < W) (hn : 1 ≤ N)
    (hh : W*h ≤ N) (B : ℕ) :
    ((translatedCoset W (N*N)).card:ℚ) * laneFloor W h B - cosetCharge N W h B ≤
    taperedMass h B * cosetPrimeWeight N W h := by
  have he := Finset.sum_le_sum (s := translatedCoset W (N*N)) (fun a ha =>
    lane_debit_floor hw hn (Finset.mem_filter.mp ha).2 (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) _) hh B)
  simpa only [cosetCharge,cosetPrimeWeight,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.mul_sum] using he

/-- All lanes share the same complete tile at a given shift. -/
theorem tapered_coset_tile {N W h i j a : ℕ} (hw : 0 < W) (hh : W*h ≤ N)
    (hi : i ∈ Finset.range h) (hj : j ∈ Finset.range h)
    (ha : a ∈ translatedCoset W (N*N)) :
    let z := 0+i+j+1
    let δ := (N*N)%W
    let t := (N*N)/W+z
    1 ≤ t ∧ δ < W ∧ t*W+δ=N*N+W*z ∧
    N*N < t*W+δ ∧ (t+1)*W+δ ≤ (N+1)*(N+1) ∧
    N*N+a+W*z ∈ waveInterval W δ t := by
  intro z δ t
  have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hz : 1 ≤ z := Nat.succ_pos _
  have h1 : t*W+δ=N*N+W*z := by
    unfold t δ
    linarith only [Nat.div_add_mod (N*N) W]
  have h2 : N*N < t*W+δ := h1.symm ▸ Nat.lt_add_of_pos_right (Nat.mul_pos hw hz)
  have h3 : (t+1)*W+δ ≤ (N+1)*(N+1) := by
    have he : z+1 ≤ h+h := by
      unfold z
      linarith only [Finset.mem_range.mp hi,Finset.mem_range.mp hj]
    linarith only [Nat.mul_le_mul_left W he,h1,hh]
  exact ⟨hz.trans (Nat.le_add_left _ _),Nat.mod_lt _ hw,h1,h2,h3,
    Finset.mem_Ico.mpr ⟨by linarith only [h1,Nat.zero_le a],by linarith only [h1,ha']⟩⟩

theorem tapered_live_coset {N W h B : ℕ} (hw : 2 ≤ W) (hh : 2 ≤ h) (hb : 0 < B)
    (hfit : W*h ≤ N)
    (hcost : cosetCharge N W h B <
      ((translatedCoset W (N*N)).card:ℚ) * laneFloor W h B) :
    let δ := (N*N)%W
    ∃ t : ℕ, 1 ≤ t ∧ δ < W ∧ N*N < t*W+δ ∧ (t+1)*W+δ ≤ (N+1)*(N+1) ∧
      ¬ waveIsDead W δ t ∧ ∃ p : ℕ, p.Prime ∧ N*N < p ∧ p < (N+1)*(N+1) := by
  have hw' : 0 < W := by linarith
  have hn : 1 ≤ N := (Nat.mul_pos hw' (by linarith : 0 < h)).trans_le hfit
  have hg := (sub_pos.mpr hcost).trans_le (tapered_coset_floor hw' hn hfit B)
  have hp := pos_of_mul_pos_right hg (tapered_mass_pos hh hb).le
  have hex : ∃ a ∈ translatedCoset W (N*N), ∃ i ∈ Finset.range h, ∃ j ∈ Finset.range h,
      (N*N+a+W*(0+i+j+1)).Prime := by
    by_contra! hno
    apply hp.not_ge
    unfold cosetPrimeWeight laneTriangle phaseTriangle
    refine Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun i hi =>
      Finset.sum_nonpos fun j hj => ?_
    simp only [ite_eq_right (hno a ha i hi j hj),le_refl]
  obtain ⟨a,ha,i,hi,j,hj,hp'⟩ := hex
  obtain ⟨ht,hδ,_,hl,hu,hm⟩ := tapered_coset_tile hw' hfit hi hj ha
  let t := (N*N)/W+(0+i+j+1)
  have hlive : ¬ waveIsDead W ((N*N)%W) t := fun hd => hd _ hm hp'
  exact ⟨t,ht,hδ,hl,hu,hlive,live_frame_to_legendre hl hu hlive⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
