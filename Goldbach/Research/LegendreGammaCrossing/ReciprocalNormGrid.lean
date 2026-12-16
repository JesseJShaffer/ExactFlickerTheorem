import Goldbach.Research.LegendreGammaCrossing.InertForm
import Topologies.CoordinateGridTopology

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.CoordinateGridTopology
variable {N x a b d e : ℕ} {u v : ℤ}

/-- Opposite shears on complementary rulers. No independence of d and e
is required, even when a power is split between the rulers. -/
theorem opposite_norm_grid (a b : ℕ) (hd : 0 < d) (he : 0 < e) (hs : d*e < (N+1)^2) :
    ∃ u v : ℤ, (u,v) ≠ (0,0) ∧ u.natAbs ≤ N ∧ v.natAbs ≤ N ∧
      (d:ℤ) ∣ b*u-a*v ∧ (e:ℤ) ∣ b*u+a*v := by
  let grid := range (N+1) ×ˢ range (N+1)
  let phase (w : ℕ × ℕ) :=
    ((toGridCoord d hd (b*w.1+a*(N-w.2))).r_slot,
     (toGridCoord e he (b*w.1+a*w.2)).r_slot)
  have hcard : (range d ×ˢ range e).card < grid.card := by
    simpa only [grid,card_product,card_range,sq] using hs
  have hm : Set.MapsTo phase grid ((range d ×ˢ range e) : Finset (ℕ × ℕ)) :=
    fun i _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr (Nat.mod_lt _ he)⟩
  obtain ⟨i,hi,j,hj,hn,hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hm
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  obtain ⟨h3,h4⟩ := mem_product.mp hj
  have bound (r t : ℕ) (hr : r ∈ range (N+1)) (ht : t ∈ range (N+1)) :
      ((t:ℤ)-r).natAbs ≤ N := by
    have hr' : (r:ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)
    have ht' : (t:ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    constructor <;> linarith [Int.natCast_nonneg r,Int.natCast_nonneg t]
  refine ⟨(j.1:ℤ)-i.1,(j.2:ℤ)-i.2,?_,bound _ _ h1 h3,bound _ _ h2 h4,?_,?_⟩
  · intro hz
    have ha : (j.1:ℤ) = i.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
    have hb : (j.2:ℤ) = i.2 := sub_eq_zero.mp (congrArg Prod.snd hz)
    exact hn (Prod.ext (by exact_mod_cast ha.symm) (by exact_mod_cast hb.symm))
  · have h : Nat.ModEq d (b*i.1+a*(N-i.2)) (b*j.1+a*(N-j.2)) := congrArg Prod.fst hh
    have ht := h.dvd
    push_cast [Nat.le_of_lt_succ (mem_range.mp h2),Nat.le_of_lt_succ (mem_range.mp h4)] at ht
    convert ht using 1
    ring
  · have h : Nat.ModEq e (b*i.1+a*i.2) (b*j.1+a*j.2) := congrArg Prod.snd hh
    have ht := h.dvd
    push_cast at ht
    convert ht using 1
    ring

theorem norm_product_dvd (hc : inertCell x a b) (h : x = d*e)
    (hd : (d:ℤ) ∣ b*u-a*v) (he : (e:ℤ) ∣ b*u+a*v) :
    (x:ℤ) ∣ b^2*(3*v^2-u^2) := by
  have hh : (a:ℤ)^2+x = 3*b^2 := by exact_mod_cast hc.2.2
  have hp : (x:ℤ) ∣ (b*u-a*v)*(b*u+a*v) := by
    rw [h,Nat.cast_mul]
    exact mul_dvd_mul hd he
  rw [show (b:ℤ)^2*(3*v^2-u^2) = x*v^2-(b*u-a*v)*(b*u+a*v) by
    linear_combination -v^2*hh]
  exact dvd_sub (dvd_mul_right _ _) hp

theorem norm_grid_value (hr : x%12 = 11) (hc : inertCell x a b)
    (h : x = d*e) (hb : x.Coprime b)
    (hd : (d:ℤ) ∣ b*u-a*v) (he : (e:ℤ) ∣ b*u+a*v)
    (hn : (u,v) ≠ (0,0)) (hu : u.natAbs^2 < x) (hv : v.natAbs^2 < x) :
    u.natAbs^2+x = 3*v.natAbs^2 := by
  have ht := norm_product_dvd hc h hd he
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact inert_norm_exact hr hn hu hv
    (Int.natCast_dvd.mpr ((hb.pow_right 2).dvd_of_dvd_mul_left ht))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
