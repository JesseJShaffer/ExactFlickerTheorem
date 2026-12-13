module

public import QuadRayBill

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

def quadVisible (h u : ℕ) := u.primeFactors.filter (fun p => p ≤ h)

theorem quad_filter_read {u h : ℕ} (f : ℕ → ℚ) (hf : ∀ d, h < d → f d = 0) :
    shadowDivisorWeight u.primeFactors f = shadowDivisorWeight (quadVisible h u) f := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans (Finset.filter_subset _ _))
  · intro t ht hn
    have hs := Finset.mem_powerset.mp ht
    have h1 : h < ∏ p ∈ t,p := by
      apply lt_of_not_ge
      intro he
      apply hn
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨hs hp, ?_⟩
      have hv := Finset.prod_pos (s:=t) (f:=id) (fun r hr =>
        (Nat.prime_of_mem_primeFactors (hs hr)).pos)
      exact (Nat.le_of_dvd hv (Finset.dvd_prod_of_mem id hp)).trans he
    rw [hf _ h1,mul_zero]

theorem quad_filter_pulse {u : ℕ} (hu : 0 < u) (h : ℕ) :
    (∑ p ∈ rungPrimes h,slotBond h p 1*(↑(bPulse p u 0):ℚ)) =
    ∑ p ∈ quadVisible h u,slotBond h p 1 := by
  have hs : quadVisible h u = (rungPrimes h).filter (fun p => p ∣ u) := by
    ext p
    simp only [quadVisible,rungPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨⟨⟨hp.1.1.pos,hp.2⟩,hp.1.1⟩,hp.1.2.1⟩,
      fun hp => ⟨⟨hp.1.2,hp.2,hu.ne'⟩,hp.1.1.2⟩⟩
  rw [hs,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have ht := (Finset.mem_filter.mp hp).2.pos
  have hh : 1 ≤ u+0 := hu
  split
  · rename_i hd
    rw [(bPulse_eq_one_iff_dvd ht hh).mpr hd,Nat.cast_one,mul_one]
  rename_i hd
  rw [(bPulse_eq_zero_iff_not_dvd ht hh).mpr hd,Nat.cast_zero,mul_zero]

def quadSignal (h : ℕ) (S : Finset ℕ) : ℚ :=
  2*slotG h 1*shadowDivisorWeight S (slotG h) - quadRead h S - 1/3*∑ p ∈ S,slotBond h p 1

theorem quad_mirror_at {h q x : ℕ} (hh : 0 < h) (hq : 0 < q) (hx : 0 < x) :
    quadMirror h q x = if q ∣ x then (q:ℚ)*quadSignal h (quadVisible h (x/q)) else 0 := by
  rw [quadMirror,quadPlainRay,lifted_row,quadRay,quad_small_at hq hx]
  split
  · rename_i hd
    have hu := Nat.div_pos (Nat.le_of_dvd hx hd) hq
    have hb : 0 < (h.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos h
    rw [slot_full_physical hh hu,quad_filter_pulse hu,quadSignal,quadRead,quadRead,
      quad_filter_read (u:=x/q) (slotG h) (fun _ hd => slotG_off hd),
      quad_filter_read (u:=x/q) (h:=h) (fun d => (slotG h d)^2)
        (fun _ hd => by rw [slotG_off hd];norm_num),lifted_slot_one hh]
    field_simp
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
