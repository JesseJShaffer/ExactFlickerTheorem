module

public import TripleQuotientRecovery
public import KuramaTail9V3Relay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- Count slots inward from the appropriate edge of the shell.
The pronic address is the last left slot. -/
def nearDistance (N x : ℕ) : ℕ :=
  if x ≤ N*(N+1) then x-(N*N+1) else N*N+2*N-x

def nearStart (N W x : ℕ) : ℕ :=
  let y := nearDistance N x
  if x ≤ N*(N+1) then N*N+1+y/W*W else (N+1)*(N+1)-(y/W+1)*W

theorem near_distance_lt {N x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    nearDistance N x < N := by
  unfold nearDistance
  split
  · linarith only [hl, Nat.sub_add_cancel (show N*N+1 ≤ x from hl), ‹x ≤ N*(N+1)›]
  · have h : x ≤ N*N+2*N := by linarith
    linarith only [Nat.sub_add_cancel h, ‹¬ x ≤ N*(N+1)›]

theorem inward_wave_end_le {N y W : ℕ} (hy : y < N) (hw : W ≤ 2*N) :
    (y/W+1)*W ≤ 2*N := by
  by_cases h : W ≤ N
  · rw [add_mul,one_mul]
    linarith only [Nat.div_mul_le_self y W,hy,h]
  · rw [Nat.div_eq_of_lt (by linarith : y < W),zero_add,one_mul]
    exact hw

theorem near_wave_contains {N W x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hw : 0 < W) (hW : W ≤ 2*N) :
    N*N < nearStart N W x ∧ nearStart N W x ≤ x ∧ x < nearStart N W x + W ∧
      nearStart N W x + W ≤ (N+1)*(N+1) := by
  let y := nearDistance N x
  have ha : y/W*W ≤ y := Nat.div_mul_le_self y W
  have hb : y < (y/W+1)*W := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have hc : (y/W+1)*W ≤ 2*N := inward_wave_end_le (near_distance_lt hl hu) hW
  unfold nearStart
  dsimp only
  by_cases h : x ≤ N*(N+1)
  · rw [ite_eq_left h]
    have he : y+(N*N+1) = x := by
      simp only [y,nearDistance,ite_eq_left h]
      exact Nat.sub_add_cancel hl
    change N*N < N*N+1+y/W*W ∧ _
    refine ⟨(Nat.lt_succ_self _).trans_le (Nat.le_add_right _ _), ?_, ?_, ?_⟩ <;> linarith
  · rw [ite_eq_right h]
    have he : y+x = N*N+2*N := by
      simp only [y,nearDistance,ite_eq_right h]
      exact Nat.sub_add_cancel (by linarith)
    have ht := Nat.sub_add_cancel (show (y/W+1)*W ≤ (N+1)*(N+1) by linarith [Nat.zero_le (N*N)])
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [Nat.zero_le (y/W*W)]

/-- The small tile is the ith child on the left and child q-1-i on
the right. The very first fitting parent is included. -/
theorem near_wave_child {N W q x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hq : 0 < q) (hfit : q*W ≤ 2*N) :
    ∃ k < q, nearStart N W x = nearStart N (q*W) x + k*W := by
  let y := nearDistance N x
  let i := y/W%q
  have hi : i < q := Nat.mod_lt _ hq
  have hd : q*(y/(q*W))+i = y/W := by
    rw [mul_comm q W, ← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod _ _
  unfold nearStart
  dsimp only
  by_cases h : x ≤ N*(N+1)
  · refine ⟨i,hi,?_⟩
    rw [ite_eq_left h,ite_eq_left h]
    change N*N+1+y/W*W = N*N+1+y/(q*W)*(q*W)+i*W
    rw [← hd]
    ring
  · let k := q-(i+1)
    have hk : k+(i+1) = q := Nat.sub_add_cancel hi
    refine ⟨k,by linarith,?_⟩
    rw [ite_eq_right h,ite_eq_right h]
    have hh : (y/(q*W)+1)*(q*W) ≤ 2*N := inward_wave_end_le (near_distance_lt hl hu) hfit
    have hb : (y/(q*W)+1)*(q*W) = (y/W+1)*W + k*W := by
      rw [← hd]
      linarith only [congrArg (fun a => a*W) hk]
    have he := Nat.sub_add_cancel (show (y/(q*W)+1)*(q*W) ≤ (N+1)*(N+1) by linarith [Nat.zero_le (N*N), Nat.zero_le (k*W)])
    change (N+1)*(N+1)-(y/W+1)*W = (N+1)*(N+1)-(y/(q*W)+1)*(q*W)+k*W
    have hs := Nat.sub_add_cancel (show (y/W+1)*W ≤ (N+1)*(N+1) by linarith [Nat.zero_le (N*N), Nat.zero_le (k*W)])
    linarith only [he,hs,hb]

theorem generated_near_wave_child {N n x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hfit : (generatedStage (n+1)).primorial ≤ 2*N) :
    ∃ k < genPrimeAt (n+1), nearStart N (generatedStage n).primorial x =
      nearStart N (generatedStage (n+1)).primorial x + k*(generatedStage n).primorial := by
  rw [tail9_v3_next_width] at hfit ⊢
  exact near_wave_child hl hu (genPrimeAt_prime _).pos hfit


/-- Quotient, offset, start, both half-open boundaries and the
selected address all refer to the same physical tile. -/
theorem near_live_frame {N W x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hw : 2 ≤ W) (hW : W ≤ 2*N) (hx : x.Prime) :
    let s := nearStart N W x
    let j := s/W
    let δ := s%W
    1 ≤ j ∧ δ < W ∧ j*W+δ = s ∧ N*N < j*W+δ ∧ (j+1)*W+δ ≤ (N+1)*(N+1) ∧
      x ∈ waveInterval W δ j ∧ ¬ waveIsDead W δ j := by
  let s := nearStart N W x
  have hp : 0 < W := by linarith
  obtain ⟨h1,h2,h3,h4⟩ := near_wave_contains hl hu hp hW
  have hs : s/W*W+s%W = s := by
    rw [mul_comm (s/W) W,Nat.div_add_mod]
  have he : (s/W+1)*W+s%W = s+W := by linarith only [hs]
  have hw' : W ≤ s := by
    have h : 2*N ≤ N*N+1 := by
      cases N with
      | zero => simp
      | succ n => nlinarith
    exact hW.trans (h.trans h1)
  have hm : x ∈ waveInterval W (s%W) (s/W) := by
    apply Finset.mem_Ico.mpr
    rw [hs,he]
    exact ⟨h2,h3⟩
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using hw'),
    Nat.mod_lt _ hp,hs,hs.symm ▸ h1,he.trans_le h4,hm,fun hd => hd x hm hx⟩

def physicalPairRead (N z n x : ℕ) : ℤ :=
  let W := (generatedStage n).primorial
  recoveredPairPrice N z x (cubicWaveMarks n (x/W) (x%W))

theorem physical_pair_read_eq {N z n x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    physicalPairRead N z n x = recoveredPairPrice N z x (sharpFrontierSources N x) := by
  let W := (generatedStage n).primorial
  have he : (nativeFullFlickerRead n (x/W) (x%W)).physical = x := Nat.div_add_mod x W
  have hc := cubic_wave_marks_eq (he.symm ▸ hl : N*N < (nativeFullFlickerRead n (x/W) (x%W)).physical)
    (he.symm ▸ hu : (nativeFullFlickerRead n (x/W) (x%W)).physical < (N+1)*(N+1))
  rw [he] at hc
  exact congrArg (recoveredPairPrice N z x) hc

def physicalShellScore (N z n : ℕ) : ℤ :=
  ∑ x ∈ Finset.Ico (N*N+1) ((N+1)*(N+1)), physicalPairRead N z n x

/-- Only the coordinate chart changes under promotion. -/
theorem physical_shell_score_independent (N z n k : ℕ) :
    physicalShellScore N z n = physicalShellScore N z k := by
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
  have hl : N*N < x := h1
  rw [physical_pair_read_eq hl h2,physical_pair_read_eq hl h2]

/-- The same positive address works at every currently fitting
primorial. The shell sign is a hypothesis. -/
theorem positive_shell_all_fitting_stages {N z n : ℕ}
    (hn : 2 ≤ N) (h2 : 2 ≤ z) (hz : N < (z+1)^3)
    (hpos : 0 < physicalShellScore N z n) :
    ∃ x : ℕ, x.Prime ∧ N*N < x ∧ x < (N+1)*(N+1) ∧
      ∀ j : ℕ, (generatedStage j).primorial ≤ 2*N →
        let W := (generatedStage j).primorial
        let s := nearStart N W x
        x ∈ waveInterval W (s%W) (s/W) ∧ ¬ waveIsDead W (s%W) (s/W) := by
  have hsome : ∃ x ∈ Finset.Ico (N*N+1) ((N+1)*(N+1)), 0 < physicalPairRead N z n x := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos h)
  obtain ⟨x,hx,hx'⟩ := hsome
  obtain ⟨h1,hU⟩ := Finset.mem_Ico.mp hx
  have hL : N*N < x := h1
  rw [physical_pair_read_eq hL hU] at hx'
  have hp : x.Prime := by
    have hk := hx'.trans_le (recovered_pair_prime_floor hn h2 hz hL hU)
    by_contra h
    simp [h] at hk
  refine ⟨x,hp,hL,hU,fun j hj => ?_⟩
  have hw : 2 ≤ (generatedStage j).primorial := by
    rw [(generatedStage_invariant j).2.2.1]
    exact genPrimorial_two_le _
  exact (near_live_frame hL hU hw hj hp).2.2.2.2.2


/-- The first shell is covered at width two. -/
theorem nearest_wave_first_shell :
    nearStart 1 2 3 = 2 ∧ 3 ∈ waveInterval 2 0 1 ∧ ¬ waveIsDead 2 0 1 := by
  have hm : 3 ∈ waveInterval 2 0 1 := Finset.mem_Ico.mpr (by norm_num)
  exact ⟨rfl,hm,fun h => h 3 hm Nat.prime_three⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
