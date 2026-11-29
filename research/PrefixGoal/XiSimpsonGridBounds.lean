module

public import RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
public import research.PrefixGoal.XiSimpsonWindowAssembly

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal.XiWindows

open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaKernelAndXiMomentsBridge FixedPoint36SimpsonEngine XiP36WindowNodeAndM4Engine
open scoped BigOperators

@[expose] public section

def windowLo (v : List ℕ) (step r : ℕ) : ℕ := v.getD r 0 * step / (3 * P36)

def windowHi (v : List ℕ) (step r : ℕ) : ℕ := (v.getD r 0 * step + (3*P36-1)) / (3*P36)

/-- Exponential seeds and a checked vector sum enclose one physical window. -/
theorem checked_window {ks m N fuel a half eA12L eA12H eA2L eA2H eL eH : ℕ}
    {A B : ℝ} {v : List ℕ} (hN : 1 ≤ N) (hfuel : 2*N+1 ≤ 2^fuel)
    (h8 : 8*N < 2^13) (hks : 2*ks < 256)
    (ha : A = (a : ℝ)/P36) (hh : (B-A)/(2*(N:ℝ)) = ((2*half:ℕ):ℝ)/P36)
    (ha12 : ((a/2:ℕ):ℝ)/P36 = A/2) (haEv : (a+1)/2 = a/2)
    (haLim : a/2 ≤ 128*P36) (ha2Lim : 2*a ≤ 128*P36) (hhLim : half ≤ P36/16)
    (seed12 : expPos36_any (a/2) ((a+1)/2) = (eA12L,eA12H))
    (seed2 : expPos36_any (2*a) (2*a) = (eA2L,eA2H))
    (seedh : expPos36_small half half = (eL,eH))
    (verified : simpRangeVecSum N (xiBandPacked36Win ks m a (2*half) 1 1 eA12L eA12H eA2L eA2H eL eH)
      fuel 0 (2*N+1) = v)
    (r : ℕ) (hr : r < m) :
    (windowLo v (2*half) r : ℝ)/P36 ≤
      compositeSimpsonAB (fun u => u^(2*(ks+r))*polyaKernelPhi u) A B N ∧
      compositeSimpsonAB (fun u => u^(2*(ks+r))*polyaKernelPhi u) A B N ≤
        (windowHi v (2*half) (m+r) : ℝ)/P36 := by
  rw [haEv] at seed12
  have ea := expPos36_any_sound haLim ha12.le ha12.ge
  have twice : ((2*a:ℕ):ℝ)/P36 = 2*A := by rw [ha]; push_cast; ring
  have eb := expPos36_any_sound ha2Lim twice.le twice.ge
  have eh := expPos36_small_sound (wLo := half) (wHi := half)
    (w := (half : ℝ)/P36) hhLim le_rfl le_rfl
  rw [seed12] at ea
  rw [seed2] at eb
  rw [seedh] at eh
  have win := xi_band_packed_simpson_bracket36 (cNum := 1) (cDen := 1)
    hN hfuel h8 (by norm_num) (by norm_num) hks hr ha hh
    ea.2.1 ea.2.2 eb.2.1 eb.2.2 eh.2.1 eh.2.2
  dsimp only at win
  rw [verified] at win
  simpa only [windowLo, windowHi, Nat.cast_one, div_one] using win

/-- Summing the rounded window bounds retains the two endpoint roundings at every seam. -/
theorem join_bounds (f : ℝ → ℝ) (W N : ℕ) (h : ℝ) (hN : 0 < N) (lo hi : ℕ → ℕ)
    {l u : ℕ} (sumLo : ∑ w ∈ Finset.range W, lo w = l) (sumHi : ∑ w ∈ Finset.range W, hi w = u)
    (windows : ∀ w < W, (lo w : ℝ)/P36 ≤
      compositeSimpsonAB f (2*(w:ℝ)*N*h) (2*((w+1:ℕ):ℝ)*N*h) N ∧
      compositeSimpsonAB f (2*(w:ℝ)*N*h) (2*((w+1:ℕ):ℝ)*N*h) N ≤ (hi w : ℝ)/P36) :
    (l:ℝ)/P36 ≤ compositeSimpsonAB f 0 (2*(W:ℝ)*N*h) (W*N) ∧
    compositeSimpsonAB f 0 (2*(W:ℝ)*N*h) (W*N) ≤ (u:ℝ)/P36 := by
  rw [← sum_equal_windows f W N h hN, ← sumLo, ← sumHi]
  push_cast
  simp only [Nat.cast_add, Nat.cast_one] at windows
  rw [Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun w hw => (windows w (Finset.mem_range.mp hw)).1,
    Finset.sum_le_sum fun w hw => (windows w (Finset.mem_range.mp hw)).2⟩

end

#print axioms checked_window
#print axioms join_bounds

end ExactFlickerTheorem.Research.PrefixGoal.XiWindows
