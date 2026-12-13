module

public import TaperedSupply

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

/-- Symmetry of the active subset of labels for a pulse product. -/
theorem tapered_ray_on_inter (R S : Finset ℕ) (x : ℕ) (hx : 0 < x)
    (hR : ∀ p ∈ R, p.Prime) (hS : ∀ p ∈ R, p ∈ S ↔ p ∣ x) :
    shadowDivisorWeight R (fun d => (d:ℚ)*↑(bPulse d x 0)) =
    shadowDivisorWeight (R ∩ S) (fun d => (d:ℚ)) := by
  have hsub : (R ∩ S).powerset ⊆ R.powerset := by
    intro t ht
    exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans Finset.inter_subset_left)
  have hp (t : Finset ℕ) (ht : t ∈ R.powerset) : 0 < ∏ p ∈ t,p :=
    Finset.prod_pos fun p h => (hR p (Finset.mem_powerset.mp ht h)).pos
  have hx' : 1 ≤ x+0 := by linarith
  unfold shadowDivisorWeight
  rw [← Finset.sum_subset hsub (by
    intro t ht hg
    have he : ¬ (∏ p ∈ t,p) ∣ x+0 := by
      intro hd
      rw [add_zero] at hd
      apply hg
      refine Finset.mem_powerset.mpr fun p hh => ?_
      have ha := Finset.mem_powerset.mp ht hh
      exact Finset.mem_inter.mpr ⟨ha,(hS p ha).mpr ((Finset.dvd_prod_of_mem id hh).trans hd)⟩
    simp [(bPulse_eq_zero_iff_not_dvd (hp _ ht) hx').mpr he])]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ha : t ⊆ x.primeFactors := by
    intro p hh
    obtain ⟨hc,hd⟩ := Finset.mem_inter.mp (Finset.mem_powerset.mp ht hh)
    exact (Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨hR _ hc,(hS _ hc).mp hd⟩
  have hd : (∏ p ∈ t,p) ∣ x := (Finset.prod_dvd_prod_of_subset _ _ id ha).trans
    (Nat.prod_primeFactors_dvd x)
  simp [(bPulse_eq_one_iff_dvd (hp _ (hsub ht)) hx').mpr (by simpa using hd)]

theorem tapered_ray_exchange {r N x : ℕ} (hr : r ∈ Finset.Icc 1 N) (hl : N*N < x) :
    placedRay r x = shadowDivisorWeight (sharpFrontierSources N x)
      (fun d => (d:ℚ)*↑(bPulse d r 0)) := by
  obtain ⟨hp,hN⟩ := Finset.mem_Icc.mp hr
  have hrp {p : ℕ} : p ∈ r.primeFactors ↔ p.Prime ∧ p ∣ r := Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hp)
  have he (p : ℕ) (h : p ∈ r.primeFactors) :
      p ∈ sharpFrontierSources N x ↔ p ∣ x := by
    obtain ⟨hpr,hd⟩ := hrp.mp h
    have hh := (Nat.le_of_dvd hp hd).trans hN
    exact ⟨fun a => (Finset.mem_filter.mp a).2.2.1, fun a =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le,hh⟩,hpr,a,
        (Nat.mul_le_mul hh hh).trans hl.le⟩⟩
  unfold placedRay
  rw [tapered_ray_on_inter r.primeFactors (sharpFrontierSources N x) x
    (Nat.zero_lt_of_lt hl) (fun _ h => (hrp.mp h).1) he,Finset.inter_comm]
  symm
  refine tapered_ray_on_inter _ _ _ hp (fun _ h => (Finset.mem_filter.mp h).2.1) ?_
  intro p h
  rw [hrp,and_iff_right (Finset.mem_filter.mp h).2.1]

def taperedLabel (N B d : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 N, taperedWeight N B r * ((d:ℚ)*↑(bPulse d r 0))

theorem tapered_shadow_on_sources {N x : ℕ} (hl : N*N < x) (B : ℕ) :
    taperedShadow N B x =
    shadowDivisorWeight (sharpFrontierSources N x) (taperedLabel N B) := by
  unfold taperedShadow
  rw [Finset.sum_congr rfl (fun r h => congrArg (fun u => taperedWeight N B r * u)
    (tapered_ray_exchange h hl))]
  unfold shadowDivisorWeight taperedLabel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem tapered_unit_label (N B : ℕ) : taperedLabel N B 1 = taperedMass N B := by
  refine Finset.sum_congr rfl fun r hr => ?_
  have h : bPulse 1 r 0 = 1 := (bPulse_eq_one_iff_dvd (by norm_num) (show 1 ≤ r+0 by
    rw [add_zero]; exact (Finset.mem_Icc.mp hr).1)).mpr (one_dvd _)
  simp [h]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
