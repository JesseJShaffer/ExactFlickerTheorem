import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails
import Topologies.CoordinateGridTopology

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.CoordinateGridTopology
open ShiftedGammaPrimeRailsAndGoldbachBridge

/-- The two shifts have c = 0 and c = 1. The signs of both coordinates
are kept until after forming the integer norm. -/
def normEntry (c : ℕ) (a b : ℤ) : ℤ := a^2 + c*a*b + b^2

def normLine (s : ℕ) :=
  (range (s+1) ×ˢ range (s+1)).image fun v => (v.1:ℤ)-v.2

def normCells (s : ℕ) := (normLine s ×ˢ normLine s).erase (0,0)

theorem norm_line_bound {s : ℕ} {a : ℤ} (ha : a ∈ normLine s) : a.natAbs ≤ s := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  have h1 : (v.1:ℤ) ≤ s := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hv).1)
  have h2 : (v.2:ℤ) ≤ s := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hv).2)
  rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
  exact ⟨by linarith [Int.natCast_nonneg v.1],by linarith [Int.natCast_nonneg v.2]⟩

def normRuler (c s : ℕ) := ∏ v ∈ normCells s, (normEntry c v.1 v.2).natAbs

def affineRuler (c s : ℕ) := ∏ j ∈ Icc 1 s, (j^2 + c*j + 1)

variable {p s c j : ℕ}

theorem affine_gaussian (s : ℕ) : affineRuler 0 s = gaussianGammaProd s := by
  simp [affineRuler,gaussianGammaProd]

theorem affine_eisenstein (s : ℕ) : affineRuler 1 s = eisensteinGammaProd s := by
  simp [affineRuler,eisensteinGammaProd]

theorem norm_hit (hp : p.Prime) :
    p ∣ normRuler c s ↔ ∃ v ∈ normCells s, (p:ℤ) ∣ normEntry c v.1 v.2 := by
  simp only [normRuler,(Nat.prime_iff.mp hp).dvd_finsetProd_iff,Int.natCast_dvd]

/-- Reduce the affine zero j to a difference of two grid points. Both
coordinates of the difference have size at most s, even when j is large. -/
theorem grid_compress (hp : p.Prime) (hs : p < (s+1)^2) (j : ℕ) :
    ∃ v ∈ normCells s, (p:ℤ) ∣ v.1-j*v.2 := by
  let grid := range (s+1) ×ˢ range (s+1)
  let phase (v : ℕ × ℕ) := (toGridCoord p hp.pos (v.1+j*v.2)).r_slot
  have hcard : (range p).card < grid.card := by
    simpa only [grid,card_range,card_product,sq] using hs
  have hm : Set.MapsTo phase grid (range p) :=
    fun v _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  obtain ⟨u,hu,v,hv,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hm
  have hh (x y : ℕ) (hx : x ∈ range (s+1)) (hy : y ∈ range (s+1)) :
      (x:ℤ)-y ∈ normLine s :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  let a := (v.1:ℤ)-u.1
  let b := (u.2:ℤ)-v.2
  refine ⟨(a,b),mem_erase.mpr ⟨?_,mem_product.mpr
    ⟨hh _ _ (mem_product.mp hv).1 (mem_product.mp hu).1,
     hh _ _ (mem_product.mp hu).2 (mem_product.mp hv).2⟩⟩,?_⟩
  · intro hz
    have ha : (v.1:ℤ) = u.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
    have hb : (u.2:ℤ) = v.2 := sub_eq_zero.mp (congrArg Prod.snd hz)
    exact hn (Prod.ext (by exact_mod_cast ha.symm) (by exact_mod_cast hb))
  have hd : (p:ℤ) ∣ a-j*b := by
    have hr : Nat.ModEq p (u.1+j*u.2) (v.1+j*v.2) := he
    have h := (Int.natCast_modEq_iff.mpr hr).dvd
    push_cast at h
    convert h using 1
    unfold a b
    ring
  exact hd

theorem compress_root (hp : p.Prime) (hs : p < (s+1)^2) (hj : p ∣ j^2+c*j+1) :
    p ∣ normRuler c s := by
  obtain ⟨⟨a,b⟩,hv,hd⟩ := grid_compress hp hs j
  change (p:ℤ) ∣ a-j*b at hd
  refine (norm_hit hp).mpr ⟨(a,b),hv,?_⟩
  have hq : (p:ℤ) ∣ (j:ℤ)^2+c*j+1 := by exact_mod_cast hj
  change (p:ℤ) ∣ normEntry c a b
  rw [show normEntry c a b =
      (a-j*b)*(a+(j+(c:ℤ))*b)+((j:ℤ)^2+c*j+1)*b^2 by unfold normEntry; ring]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hq _)

theorem affine_to_norm (hp : p.Prime) (hs : p < (s+1)^2)
    (h : p ∣ affineRuler c j) : p ∣ normRuler c s := by
  obtain ⟨a,_,ha⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp h
  exact compress_root hp hs ha

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
