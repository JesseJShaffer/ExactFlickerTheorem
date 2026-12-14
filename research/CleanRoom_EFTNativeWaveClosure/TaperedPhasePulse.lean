module

public import CollarUniformFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

/-- N copies of an N-slot clip, with each copy translated by one. -/
def phaseTriangle (L N : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (L+i+j+1)

def pulseBow (d x : ℕ) : ℚ :=
  (↑(x%d):ℚ) * ((d:ℚ) - ↑(x%d))

theorem pulse_bow_range {d : ℕ} (hd : 0 < d) (x : ℕ) :
    0 ≤ pulseBow d x ∧ 4*pulseBow d x ≤ (d:ℚ)^2 := by
  unfold pulseBow
  have h : (↑(x%d):ℚ) ≤ d := by exact_mod_cast (Nat.mod_lt x hd).le
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h),by
    nlinarith only [sq_nonneg ((d:ℚ)-2*↑(x%d))]⟩

theorem pulse_bow_delta {d : ℕ} (hd : 0 < d) (x : ℕ) :
    pulseBow d (x+1) - pulseBow d x = (d:ℚ) - 1 - 2*↑(x%d) := by
  have he : (x+1)%d = (x%d+1)%d := by rw [Nat.mod_add_mod]
  have h := Nat.mod_lt x hd
  unfold pulseBow
  rw [he]
  rcases (show x%d+1 ≤ d from h).eq_or_lt with hh|hh
  · rw [hh,Nat.mod_self,Nat.cast_zero]
    have hc : (↑(x%d):ℚ)+1=d := by exact_mod_cast hh
    rw [← hc]
    ring
  · rw [Nat.mod_eq_of_lt hh,Nat.cast_add,Nat.cast_one]
    ring

theorem pulse_bow_second {d : ℕ} (hd : 0 < d) (x : ℕ) :
    2*((d:ℚ)*↑(bPulse d (x+1) 0)-1) =
    (pulseBow d (x+1+1)-pulseBow d (x+1)) -
      (pulseBow d (x+1)-pulseBow d x) := by
  rw [pulse_bow_delta hd,pulse_bow_delta hd]
  have hs (k : ℕ) : (↑(k%d):ℚ)+(d:ℚ)*↑(k/d)=k := by
    exact_mod_cast Nat.mod_add_div k d
  have hdiv : x/d ≤ (x+1)/d := Nat.div_le_div_right (Nat.le_succ x)
  simp only [bPulse,add_zero,Nat.add_sub_cancel,Nat.cast_sub hdiv]
  have hh := hs (x+1)
  rw [Nat.cast_add,Nat.cast_one] at hh
  linarith only [hs x,hh]

theorem phase_triangle_pulse {d : ℕ} (hd : 0 < d) (L N : ℕ) :
    2 * (phaseTriangle L N (fun x => (d:ℚ)*↑(bPulse d x 0)) - (N:ℚ)^2) =
      (pulseBow d (L+N+N)-pulseBow d (L+N)) -
      (pulseBow d (L+N)-pulseBow d L) := by
  let g (x : ℕ) := pulseBow d (x+1)-pulseBow d x
  have ht (a : ℕ) (f : ℕ → ℚ) :
      (∑ i ∈ Finset.range N, (f (a+i+1)-f (a+i)))=f (a+N)-f a := by
    simpa only [add_zero,← add_assoc] using Finset.sum_range_sub (fun i => f (a+i)) N
  have h (a : ℕ) :
      (∑ j ∈ Finset.range N, 2*((d:ℚ)*↑(bPulse d (a+j+1) 0)-1))=g (a+N)-g a := by
    simp_rw [pulse_bow_second hd]
    exact ht a g
  have hsum := Finset.sum_congr (s₁:=Finset.range N) (s₂:=Finset.range N)
    rfl (fun i _ => h (L+i))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul,mul_one] at hsum
  have horder (i : ℕ) : L+i+N=L+N+i := by ac_rfl
  simp_rw [horder] at hsum
  unfold g at hsum
  rw [ht (L+N) (pulseBow d), ht L (pulseBow d)] at hsum
  unfold phaseTriangle
  rw [pow_two]
  simpa only [← Finset.mul_sum] using hsum

theorem phase_triangle_pulse_bound {d : ℕ} (hd : 0 < d) (L N : ℕ) :
    |phaseTriangle L N (fun x => (d:ℚ)*↑(bPulse d x 0)) - (N:ℚ)^2| ≤ (d:ℚ)^2/4 := by
  have h := phase_triangle_pulse hd L N
  obtain ⟨ha,hb⟩ := pulse_bow_range hd L
  obtain ⟨hc,he⟩ := pulse_bow_range hd (L+N)
  obtain ⟨hf,hg⟩ := pulse_bow_range hd (L+N+N)
  rw [abs_le]
  constructor <;> linarith only [h,ha,hb,hc,he,hf,hg]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
