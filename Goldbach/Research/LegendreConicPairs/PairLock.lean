import Goldbach.Research.LegendreConicPairs.PairDenominator
import Goldbach.Research.LegendreConicPairs.OppositeShears
import Goldbach.Research.LegendreConicPairs.ArcMirror
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x a b c d m n : ℕ}

theorem opposite_det {u v s t : ℤ} (hf : x=m*n) (hu : x.Coprime (2*a*b))
    (h : acrossShears a b m n u v) (g : acrossShears a b m n s t) :
    (x:ℤ) ∣ u*t-v*s := by
  have h1 := mul_dvd_mul h.1 g.2
  have h2 := mul_dvd_mul g.1 h.2
  have hd : (x:ℤ) ∣ (2*a*b:ℕ)*(u*t-v*s) := by
    rw [hf]; push_cast
    convert dvd_sub h1 h2 using 1
    ring
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
  exact Int.natCast_dvd.mpr (hu.dvd_of_dvd_mul_left hd)

def pathRuler (x a b : ℕ) (w : Bool × ℕ × ℕ) :=
  conicMark x a b w.2.1 (railOrient w.1*w.2.2)

def pathCells (N x : ℕ) := (univ : Finset Bool) ×ˢ railCells N x

theorem path_norm (hc : railCell x c d) (i : Bool) :
    (c:ℤ)^2+railShift x*(railOrient i*d)^2 =
      if x%12 = 11 then -(x:ℤ) else x := by
  cases i <;> simpa [railOrient] using cell_signed_value hc

theorem path_decomposition (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hc : railCell x c d) (i : Bool) :
    x = pathRuler x a b (i,c,d) * pathRuler x a b (!i,c,d) ∧
    acrossShears a b (pathRuler x a b (i,c,d)) (pathRuler x a b (!i,c,d))
      c (railOrient i*d) := by
  have h := conic_opposite hx ha hu (path_norm hc i)
  rw [show -(railOrient i*d) = railOrient (!i)*d by cases i <;> simp [railOrient]] at h
  exact h

theorem path_injective (hi : x ∈ shellSet N) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) :
    Set.InjOn (pathRuler x a b) ↑(pathCells N x) := by
  rintro ⟨i,c,d⟩ hc ⟨j,s,t⟩ hs he
  have hx := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have h1 := (mem_rail_cells hi (c,d)).mp (mem_product.mp hc).2
  have h2 := (mem_rail_cells hi (s,t)).mp (mem_product.mp hs).2
  obtain ⟨hf,hr⟩ := path_decomposition hx ha hu h1 i
  obtain ⟨hg,hq⟩ := path_decomposition hx ha hu h2 j
  rw [←he] at hg hq
  have hh := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_mul_pos_right (hf ▸ hx : 0 < _ * _)) (hf.symm.trans hg)
  rw [←hh] at hq
  have h := opposite_det hf hu hr hq
  have hn : ¬(x:ℤ) ∣ (c:ℤ)*t+d*s := by
    intro h'
    have ht := Nat.mul_pos (rail_cell_positive h1).1 (rail_cell_positive h2).2
    exact Nat.not_dvd_of_pos_of_lt (Nat.add_pos_left ht _) (rail_sum_strict h1 h2)
      (by exact_mod_cast h')
  cases i <;> cases j <;> norm_num [railOrient] at h
  · exact Prod.ext rfl (Prod.ext (rail_direction_lock hx h1 h2 h).1
      (rail_direction_lock hx h1 h2 h).2)
  · exact False.elim (hn (by rw [←dvd_neg]; convert h using 1; ring))
  · exact False.elim (hn h)
  have h' := rail_direction_lock hx h1 h2 (by rw [←dvd_neg]; convert h using 1; ring)
  exact Prod.ext rfl (Prod.ext h'.1 h'.2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
