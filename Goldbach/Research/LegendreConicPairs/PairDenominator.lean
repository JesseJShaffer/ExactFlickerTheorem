import Goldbach.Research.LegendreConicPairs.OppositeShears
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x m n a b : ℕ} {u v : ℤ}

/-- Read the ruler of the sum shear. Its complementary ruler is obtained by reflecting v. -/
def conicMark (x a b : ℕ) (u v : ℤ) :=
  (((b:ℚ)*u+a*v)/x).den

theorem conic_mark (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n)
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x)
    (hs : acrossShears a b m n u v) : conicMark x a b u v = m := by
  obtain ⟨⟨i,h1⟩,⟨j,h2⟩⟩ := hs
  have h3 : m.Coprime j.natAbs := by
    apply opposite_unit (u := u) (v := -v) (j := i) hx ha hu (hf.trans (mul_comm ..))
    · rwa [neg_sq]
    · simpa only [mul_neg,sub_neg_eq_add] using h2
    simpa only [mul_neg,←sub_eq_add_neg] using h1
  have hp : 0 < m*n := hf ▸ hx
  have hm : 0 < m := Nat.pos_of_mul_pos_right hp
  have hn : 0 < n := Nat.pos_of_mul_pos_left hp
  have he : (b:ℚ)*u+a*v = (n:ℚ)*j := by exact_mod_cast h2
  have hr : ((b:ℚ)*u+a*v)/x = j/((m:ℤ):ℚ) := by
    rw [he,hf]; push_cast; field_simp
  rw [conicMark,hr]
  apply Int.ofNat_inj.mp
  exact Rat.den_div_eq_of_coprime (by exact_mod_cast hm)
    (by simpa only [Int.natAbs_natCast] using h3.symm)

theorem conic_opposite (hx : 0 < x) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b))
    (hv : u^2+railShift x*v^2 = if x%12 = 11 then -(x:ℤ) else x) :
    x = conicMark x a b u v * conicMark x a b u (-v) ∧
    acrossShears a b (conicMark x a b u v) (conicMark x a b u (-v)) u v := by
  obtain ⟨m,n,hf,hs⟩ := opposite_split ha hv
  have hr : acrossShears a b n m u (-v) := by
    simpa only [acrossShears,mul_neg,sub_neg_eq_add,←sub_eq_add_neg] using And.symm hs
  rw [conic_mark hx ha hu hf hv hs,
    conic_mark hx ha hu (hf.trans (mul_comm ..)) (by rwa [neg_sq]) hr]
  exact ⟨hf,hs⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
