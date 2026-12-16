import Goldbach.Research.LegendreConicPairs.ShearChoice
import Goldbach.Research.LegendreConicPairs.OppositeShears
import Goldbach.Research.LegendreGammaCrossing.ReciprocalNormGrid
import Goldbach.Research.LegendreGammaCrossing.RoundReturn
import Goldbach.Research.LegendreGammaCrossing.RoundCells
import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar Topologies.PrimeModularSignatures
variable {N x a b m n k : ℕ} {u v : ℤ}

theorem reflect_return (hr : x%12 = 11) (ha : inertCell x a b)
    (hc : x.Coprime b) (hf : x=m*n)
    (h0 : (u,v) ≠ (0,0)) (hl : u.natAbs^2 < x) (hh : v.natAbs^2 < x)
    (hs : acrossShears a b m n u v) :
    ∃ c d : ℕ, inertCell x c d ∧ shearChoice a b m n c d := by
  have he := norm_grid_value hr ha hf hc hs.1 hs.2 h0 hl hh
  have h := shear_magnitudes hs
  rcases reduce_inert_form hr hl he with hd | ⟨hd,h1,h2⟩
  · exact ⟨_,_,hd,h⟩
  refine ⟨_,_,hd,?_⟩
  have hp : (x:ℤ) ∣ (a:ℤ)^2-3*b^2 := by
    have hi : (a:ℤ)^2+x = 3*b^2 := by exact_mod_cast ha.2.2
    rw [←hi]; ring_nf; simp
  rw [Nat.cast_sub h1.le,Nat.cast_sub h2.le]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact h.elim (fun h => Or.inr (across_reflect hp hf hc h))
    (fun h => Or.inl (across_reflect hp (hf.trans (mul_comm ..)) hc h))

theorem round_return (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x)
    (ha : roundCell k x a b) (hc : x.Coprime (2*a*b)) (hf : x=m*n)
    (h0 : (u,v) ≠ (0,0)) (hl : u.natAbs^2 < x) (hh : v.natAbs^2 < x)
    (hs : acrossShears a b m n u v) :
    ∃ c d : ℕ, roundCell k x c d ∧ shearChoice a b m n c d := by
  obtain ⟨hc1,hc2⟩ := Nat.coprime_mul_iff_right.mp hc
  have he := round_grid_value ha hf hc2 hs.1 hs.2
  have h := shear_magnitudes hs
  have hz : 0 < u.natAbs+v.natAbs := Nat.pos_of_ne_zero fun h =>
    h0 (Prod.ext (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).1)
      (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).2))
  have hp : (x:ℤ) ∣ (a:ℤ)^2+(k:ℤ)*b^2 := by
    rw [show (a:ℤ)^2+(k:ℤ)*b^2 = x by exact_mod_cast ha.2.2.1]
  have hca := (Nat.coprime_mul_iff_right.mp hc1).2
  rcases round_reduce hr hn hz hl hh he with hd | ⟨rfl,hd⟩ | ⟨rfl,i,hi,hd⟩
  · exact ⟨_,_,hd,h⟩
  · exact ⟨_,_,hd,choice_interchange hp hf hca (by simpa using h)⟩
  exact ⟨_,_,hd,choice_interchange hp hf hca (by rw [hi,Nat.cast_mul] at h; exact h)⟩

theorem split_returns_cell (hx : x ∈ railRows N) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n) :
    ∃ c d : ℕ, railCell x c d ∧ shearChoice a b m n c d := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  have hp : 0 < m*n := hf ▸ Nat.zero_lt_of_lt hl
  obtain ⟨u,v,h0,hm,hn,h1,h2⟩ := opposite_norm_grid (N := N) a b
    (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp) (by nlinarith)
  have h3 := (Nat.pow_le_pow_left hm 2).trans_lt (by nlinarith : N^2 < x)
  have h4 := (Nat.pow_le_pow_left hn 2).trans_lt (by nlinarith : N^2 < x)
  have hs : acrossShears a b m n u v := ⟨h1,h2⟩
  unfold railCell at ha ⊢
  by_cases h : x%12 = 11
  · simp only [ite_eq_left h] at ha ⊢
    exact reflect_return h ha (Nat.coprime_mul_iff_right.mp hu).2 hf h0 h3 h4 hs
  simp only [ite_eq_right h] at ha ⊢
  have hw : roundRoute (if x%12 = 7 then 3 else 1) x := by
    by_cases ht : x%12 = 7
    · exact Or.inr ⟨ite_eq_left ht,ht⟩
    refine Or.inl ⟨ite_eq_right ht,?_⟩
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton,h,ht,or_false] at hr
    rw [←Nat.mod_mod_of_dvd x (by norm_num : 4 ∣ 12)]
    rcases hr with hr|hr <;> rw [hr]
  exact round_return hw (shell_bounds hi).2 ha hu hf h0 h3 h4 hs

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
