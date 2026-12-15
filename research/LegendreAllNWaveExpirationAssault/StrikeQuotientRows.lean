import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open ExactSpecies.SignedRSC_CarrierBridge

/-- Keep the actual ordinate of every #132 strike. -/
theorem strike_quotient_rows {G : Type} [AddCommMonoid G]
    {a b d : ℕ} (hd : 0 < d) (f : ℕ → G) :
    ∑ p ∈ powerStrikeInterval a b d, f p =
    ∑ i ∈ range (b/d-a/d), f ((a/d+1+i)*d) := by
  symm
  refine sum_bij (fun i _ => (a/d+1+i)*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have he := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp (by linarith),
      (Nat.le_div_iff_mul_le hd).mp ?_⟩,dvd_mul_left ..⟩
    linarith only [Nat.lt_sub_iff_add_lt.mp he]
  · intro i _ j _ h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hd h)
  intro p hp
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  obtain ⟨u,rfl⟩ := hp
  rw [mul_comm d u] at h ⊢
  obtain ⟨h1,h2⟩ := mem_Ioc.mp h
  have h3 := (Nat.div_lt_iff_lt_mul hd).mpr h1
  have h4 := (Nat.le_div_iff_mul_le hd).mpr h2
  refine ⟨u-(a/d+1),mem_range.mpr (Nat.lt_sub_iff_add_lt.mpr ?_),?_⟩
  · linarith [Nat.sub_add_cancel (show a/d+1 ≤ u from h3)]
  rw [Nat.add_sub_of_le (show a/d+1 ≤ u from h3)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
