import AnalyticRailGram
import AnalyticClipSupports
import SupportCombs
import AnalyticStrikeFold

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
variable {P : Finset ℕ} {p A B : ℕ}

theorem strike_read (h : primeRails P) (hp : p ∈ P) (L : ℝ) (u : ℕ) :
    railRead P (railTop L) (p*u) =
      railRead (P.erase p) (railDrop L p) u := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (h _ hp).one_lt
  have hz : (p:ℝ)-1 ≠ 0 := by linarith
  have he := sum_powerset_insert (notMem_erase p P)
    (fun S => (railMass S * railTop L S)*(combTrack S (p*u):ℝ))
  rw [insert_erase hp,←sum_add_distrib] at he
  unfold railRead
  rw [he]
  refine sum_congr rfl fun S hs => ?_
  have hm : p ∉ S := fun hi => notMem_erase _ _ (mem_powerset.mp hs hi)
  rw [rail_mass_insert (h _ hp) hm, rail_top_insert hm,comb_insert hm,
    ite_eq_left (dvd_mul_right ..), comb_remove (rail_sub (rail_erase h p) hs) (h _ hp) hm]
  push_cast
  field_simp
  ring

theorem strike_energy_exact (h : primeRails P) (hp : p ∈ P) (L : ℝ) (A B : ℕ) :
    (∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) =
    ∑ u ∈ Ioc (A/p) (B/p), railRead (P.erase p) (railDrop L p) u ^ 2 := by
  have h0 := (h _ hp).pos
  symm
  apply sum_bij' (fun u _ => p*u) (fun x _ => x/p)
  · intro u hu
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul h0).mp hl,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le h0).mp hr⟩,dvd_mul_right ..⟩
  · intro x hx
    obtain ⟨hi,hd⟩ := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul h0).mpr
      (by rw [Nat.div_mul_cancel hd]; exact (mem_Ioc.mp hi).1),Nat.div_le_div_right (mem_Ioc.mp hi).2⟩
  · exact fun u _ => Nat.mul_div_cancel_left u h0
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun u _ => by rw [strike_read h hp]

theorem strike_square_clip (ha : A ≤ B) (h : primeRails P) (hp : p ∈ P) (L : ℝ) :
    (∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) ≤
      (((B:ℝ)-A)/p+1)*railArea (P.erase p) (fun S => railDrop L p S ^ 2) +
        railBill (P.erase p) (railDrop L p)^2 := by
  rw [strike_energy_exact h hp]
  have hg := (abs_le.mp (rail_gram_clip (show A/p ≤ B/p from Nat.div_le_div_right ha)
    (rail_erase h p) (rail_drop_pos p L))).2
  refine (sub_le_iff_le_add'.mp hg).trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _)
  · have h0 := (h _ hp).pos
    have h1 : (0:ℝ) < p := by positivity
    have hU : ((B/p:ℕ):ℝ)*p ≤ B := by exact_mod_cast Nat.div_mul_le_self B p
    have hL : (A:ℝ) < (↑(A/p:ℕ)+1)*p := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ A h0 : A < (A/p+1)*p)
    rw [←sub_le_iff_le_add,le_div_iff₀ h1]
    linarith
  exact sum_nonneg fun _ _ => mul_nonneg (rail_mass_nonneg _) (sq_nonneg _)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
