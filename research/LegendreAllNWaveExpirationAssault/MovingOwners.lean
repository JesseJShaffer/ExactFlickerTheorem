import OrderedPayments
import ExteriorGrid
import PowerChange
import SignedCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- A source can enter and exit in the same window. Count only the net mark. -/
def sourceSwing (N z p : ℕ) : ℤ :=
  crest30 (max 5 ((z+2*N)/p)) - crest30 (max 5 (z/p))

def movingOwners (N z : ℕ) := (oldExterior N).filter (fun p => sourceSwing N z p ≠ 0)

theorem swing_size (N z p : ℕ) : |sourceSwing N z p| ≤ 1 := by
  unfold sourceSwing
  rcases crest_values (max 5 ((z+2*N)/p)) with h|h <;>
    rcases crest_values (max 5 (z/p)) with g|g <;> norm_num [h,g]

theorem swing_at_square {N p : ℕ} (hn : 10 ≤ N) (hp : p ∈ oldExterior N) :
    sourceSwing N (N*N) p = (firstMark (shellTop N) p : ℤ) - firstMark (N*N) p := by
  obtain ⟨_,hy,hp'⟩ := exterior_source hp
  have ht := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hy
  rw [shell_top_eval] at ht
  have hl : 5 ≤ N*N/p := (Nat.le_div_iff_mul_le hp'.pos).mpr
    (by nlinarith only [ht,Nat.mul_le_mul_right N hn])
  have hu : N*N/p ≤ (N*N+2*N)/p := Nat.div_le_div_right (by simp)
  rw [sourceSwing,max_eq_right hl,max_eq_right (hl.trans hu),
    first_cast,first_cast,shell_top_eval]

theorem swing_hit {N z p : ℕ} (hp : p ∈ movingOwners N z) :
    p*((z+2*N)/p) ∈ Ioc z (z+2*N) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have h : z/p < (z+2*N)/p := by
    refine lt_of_le_of_ne (Nat.div_le_div_right (by simp)) ?_
    intro h
    exact he (by rw [sourceSwing,h,sub_self])
  exact mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul
    (exterior_source hp).2.2.pos).mp h,Nat.mul_div_le _ _⟩

/-- Every active mark owns its last physical address. Assigning this
particular address works also for windows shifted off the square. -/
theorem moving_card {N z : ℕ} (hz : z ≤ N*N) : (movingOwners N z).card ≤ 2*N := by
  have hh : (Ioc z (z+2*N)).card = 2*N := by simp
  rw [← hh]
  apply card_le_card_of_injOn (fun p => p*((z+2*N)/p)) (fun _ hp => swing_hit hp)
  intro p hp q hq he
  obtain ⟨_,_,hp'⟩ := exterior_source (mem_filter.mp hp).1
  obtain ⟨hn,_,hq'⟩ := exterior_source (mem_filter.mp hq).1
  change p*((z+2*N)/p) = q*((z+2*N)/q) at he
  have h : q ∣ p*((z+2*N)/p) := by rw [he]; exact dvd_mul_right _ _
  rcases hq'.dvd_mul.mp h with h|h
  · exact (((Nat.dvd_prime hp').mp h).resolve_left hq'.ne_one).symm
  · have hm := (mem_Ioc.mp (swing_hit hp)).1
    have hpos : 0 < (z+2*N)/p := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
    have hx : z+2*N ≤ shellTop N := by rw [shell_top_eval]; linarith
    exact False.elim (hn.not_ge ((Nat.le_of_dvd hpos h).trans
      ((Nat.div_le_div_right hx).trans (exterior_ceiling (mem_filter.mp hp).1).2)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
