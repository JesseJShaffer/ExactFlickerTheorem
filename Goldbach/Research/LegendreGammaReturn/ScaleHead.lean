import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x a b r p : ℕ}

def legClear (r a b : ℕ) : Prop := ∀ p ∈ pulseBank r, ¬(p ∣ a ∧ p ∣ b)
instance legClearRead (r a b : ℕ) : Decidable (legClear r a b) :=
  inferInstanceAs (Decidable (∀ p ∈ pulseBank r, ¬(p ∣ a ∧ p ∣ b)))

def markedRows (N r : ℕ) := (railRows N).filter fun x =>
  ∃ w ∈ railCells N x, legClear r w.1 w.2

def markedSingles (N r : ℕ) := markedRows N r \ repeatedRows N

def markedCost (N r : ℕ) := markedRows N r ∩ repeatedRows N

theorem full_marked (N r : ℕ) : fullRows N ⊆ markedRows N r := by
  intro y hy
  obtain ⟨hx,w,hw,hm⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨hx,w,hw,fun t ht hh => ?_⟩
  have hp := (mem_filter.mp ht).2
  have hc := (Nat.coprime_mul_iff_right.mp hm).2.symm.of_dvd_left hh.2
  have hd := (hp.coprime_iff_not_dvd.mp hc)
  have h : railCell y w.1 w.2 := (mem_rail_cells (mem_filter.mp hx).1 _).mp hw
  unfold railCell at h
  apply hd
  split at h
  · apply (Nat.dvd_add_iff_right (dvd_pow hh.1 (by norm_num : 2 ≠ 0))).mpr
    rw [h.2.2]
    exact dvd_mul_of_dvd_right (dvd_pow hh.2 (by norm_num : 2 ≠ 0)) _
  rw [←h.2.2.1]
  exact dvd_add (dvd_pow hh.1 (by norm_num : 2 ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow hh.2 (by norm_num : 2 ≠ 0)) _)

theorem leg_clear_read (hx : x ∈ railRows N) (h : railCell x a b) :
    legClear r a b ↔ isZRough r (parentLift N (gammaEntry x a b).den) := by
  obtain ⟨_,c,d,ha,hb,hc,_⟩ := gamma_decode hx h
  constructor
  · intro he p hp hd
    exact he p hp ⟨ha ▸ dvd_mul_of_dvd_left hd c,hb ▸ dvd_mul_of_dvd_left hd d⟩
  intro he p hp hh
  have ht := (mem_filter.mp hp).2
  have hd := (ht.dvd_mul.mp (hh.1.trans (dvd_of_eq ha))).resolve_left (he p hp)
  have hf := (ht.dvd_mul.mp (hh.2.trans (dvd_of_eq hb))).resolve_left (he p hp)
  exact ht.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) hf

theorem scale_gap (hx : x ∈ railRows N) (h : railCell x a b)
    (hf : x ∉ fullRows N) : 1 < parentLift N (gammaEntry x a b).den := by
  have hh := (mem_filter.mp hx).1
  have he := (gamma_decode hx h).1
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hh).1
  have ht := Nat.pos_of_mul_pos_right
    (show 0 < parentLift N (gammaEntry x a b).den *
      (parentLift N (gammaEntry x a b).den*(gammaEntry x a b).den) from
      by rw [← mul_assoc,←sq,←he]; exact hp)
  apply lt_of_le_of_ne ht
  intro h1
  obtain ⟨_,c,d,ha,hb,hc,_⟩ := gamma_decode hx h
  rw [←h1,one_mul] at ha hb
  apply hf
  refine mem_filter.mpr ⟨hx,(a,b),(mem_rail_cells hh _).mpr h,?_⟩
  exact rail_primitive h (rail_six_unit (mem_filter.mp hx).2) (ha ▸ hb ▸ hc)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
