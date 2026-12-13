module

public import TaperedWaveFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

def laneTriangle (A W h : ℕ) (f : ℕ → ℚ) : ℚ :=
  phaseTriangle 0 h (fun z => f (A+W*z))

def freeRayLabels (W r : ℕ) : Finset ℕ := r.primeFactors.filter (fun p => ¬p ∣ W)

theorem lane_pulse_translate {d W : ℕ} (hd : 0 < d) (hw : 0 < W)
    (hc : W.Coprime d) (A : ℕ) :
    ∃ b : ℕ, ∀ z : ℕ, 0 < z → bPulse d (A+W*z) 0 = bPulse d (b+z) 0 := by
  have hex : ∃ c, Nat.ModEq d (W*c) 1 := by
    rcases (show 1 ≤ d from hd).eq_or_lt with he|he
    · subst d
      exact ⟨0,by simp [Nat.ModEq]⟩
    obtain ⟨c,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc he
    exact ⟨c,by simpa only [Nat.ModEq,Nat.mod_eq_of_lt he] using h⟩
  obtain ⟨c,hm⟩ := hex
  refine ⟨c*A,fun z hz => ?_⟩
  have he : Nat.ModEq d (W*(c*A+z)) (A+W*z) := by
    rw [mul_add,← mul_assoc]
    simpa only [one_mul] using (hm.mul_right A).add_right (W*z)
  have hdv : d ∣ A+W*z+0 ↔ d ∣ c*A+z+0 := by
    rw [add_zero,add_zero,← he.dvd_iff (dvd_refl d)]
    exact ⟨hc.symm.dvd_of_dvd_mul_left, fun k => dvd_mul_of_dvd_right k _⟩
  have h1 : 1 ≤ A+W*z+0 := by linarith [Nat.mul_pos hw hz]
  have h2 : 1 ≤ c*A+z+0 := by linarith [Nat.zero_le (c*A)]
  by_cases h : d ∣ A+W*z+0
  · rw [(bPulse_eq_one_iff_dvd hd h1).mpr h,(bPulse_eq_one_iff_dvd hd h2).mpr (hdv.mp h)]
  · rw [(bPulse_eq_zero_iff_not_dvd hd h1).mpr h,
        (bPulse_eq_zero_iff_not_dvd hd h2).mpr (mt hdv.mpr h)]

theorem lane_triangle_pulse_bound {d W : ℕ} (hd : 0 < d) (hw : 0 < W)
    (hc : W.Coprime d) (A h : ℕ) :
    |laneTriangle A W h (fun x => (d:ℚ)*↑(bPulse d x 0)) - (h:ℚ)^2| ≤ (d:ℚ)^2/4 := by
  obtain ⟨b,hb⟩ := lane_pulse_translate hd hw hc A
  let f (x : ℕ) := (d:ℚ)*↑(bPulse d x 0)
  have he : laneTriangle A W h f = phaseTriangle b h f := by
    unfold laneTriangle phaseTriangle
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change f (A+W*(0+i+j+1)) = f (b+i+j+1)
    unfold f
    rw [hb _ (Nat.succ_pos _),zero_add,Nat.succ_eq_add_one,← add_assoc,← add_assoc]
  change |laneTriangle A W h f - _| ≤ _
  rw [he]
  exact phase_triangle_pulse_bound hd b h

theorem lane_collapse {r A W : ℕ} (hr : 0 < r) (hw : 0 < W) (ha : A.Coprime W)
    {z : ℕ} (hz : 0 < z) :
    placedRay r (A+W*z) = shadowDivisorWeight (freeRayLabels W r)
      (fun d => (d:ℚ)*↑(bPulse d (A+W*z) 0)) := by
  have hx : 1 ≤ A+W*z+0 := by linarith [Nat.mul_pos hw hz]
  have sub : (freeRayLabels W r).powerset ⊆ r.primeFactors.powerset :=
    fun _ h => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h).trans (Finset.filter_subset _ _))
  unfold placedRay shadowDivisorWeight
  symm
  apply Finset.sum_subset sub
  intro t ht hm
  obtain ⟨_,hp,hp',_⟩ := ray_product_label hr ht
  have hn : ¬ rayProduct t ∣ A+W*z+0 := by
    intro h
    rw [add_zero] at h
    apply hm
    refine Finset.mem_powerset.mpr fun p he => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp ht he,fun hh => ?_⟩
    have hd : p ∣ A+W*z := (Finset.dvd_prod_of_mem id he).trans h
    have hA : p ∣ A := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hh z)).mpr hd
    have bad : p.Coprime p := Nat.Coprime.of_dvd hA hh ha
    exact ((hp' _ he).coprime_iff_not_dvd.mp bad) (dvd_refl _)
  have hg := (bPulse_eq_zero_iff_not_dvd hp hx).mpr hn
  unfold rayProduct at hg
  simp [hg]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
