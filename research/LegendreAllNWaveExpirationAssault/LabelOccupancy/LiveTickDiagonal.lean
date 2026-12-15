import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import TickTent
import EvenLabelEnergy
import LiftedSupply
import LiftedColumns
import ComplementSigns
import FixedScreenColumns
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N : ℕ} {i : Contact}

def liveLabels (N : ℕ) :=
  (contacts N N.sqrt).filter fun j => upperSign N j.2 ≠ 0

theorem live_tick_owner (hn : 16 ≤ N) (hi : i ∈ liveLabels N) :
    i.2.minFac = i.1+1 ∧ upperSign N i.2 ^ 2 = 1 := by
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  have h4 : 4 ≤ N := by linarith
  obtain ⟨hp,hz,_,_,he,_⟩ := contact_coordinates (Nat.le_sqrt.mpr h4) hi
  have hx : i.2 ∈ headRows N N.sqrt := (mem_filter.mp (mem_sigma.mp hi).2).1
  rw [upperSign_grid h4 hx] at hf ⊢
  refine ⟨by_contra fun hm => hf (sub_eq_zero.mpr
    (column_overlap_neutral h4 hp hz (mem_sigma.mp hi).2 hm).symm),?_⟩
  have hh := complementary_species hn hp hz
    (show (i.1+1)*(i.2/(i.1+1)) ∈ headRows N N.sqrt by rwa [he])
  rw [he] at hh
  rcases hh with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · rw [h,one_pow]
  · exact False.elim (hf h)
  rw [h]
  norm_num

theorem live_tick_count (hn : 16 ≤ N) :
    tickDiagonal N (contacts N N.sqrt) = ((liveLabels N).card:ℤ) := by
  have hh := sum_subset (s₁:=liveLabels N) (s₂:=contacts N N.sqrt) (filter_subset _ _)
    (f:=fun i => upperSign N i.2 ^ 2) (fun i hi h => by
      have he : upperSign N i.2 = 0 := by_contra fun hf => h (mem_filter.mpr ⟨hi,hf⟩)
      rw [he]; norm_num)
  rw [tickDiagonal,←hh,sum_congr rfl (fun _ hi => (live_tick_owner hn hi).2)]
  simp

theorem live_tick_source_bound (hn : 16 ≤ N) :
    tickDiagonal N (contacts N N.sqrt) ≤ ((headRows N N.sqrt).card:ℤ) := by
  rw [live_tick_count hn,Int.ofNat_le]
  apply card_le_card_of_injOn (fun i => i.2)
  · exact fun i hi => (mem_filter.mp (mem_sigma.mp (mem_filter.mp hi).1).2).1
  rintro ⟨a,x⟩ hi ⟨b,y⟩ hj h
  change x = y at h
  subst y
  have ha : x.minFac = a+1 := (live_tick_owner hn hi).1
  have hb : x.minFac = b+1 := (live_tick_owner hn hj).1
  rw [Nat.succ.inj (ha.symm.trans hb)]

/-- One slot for each pair of consecutive offsets. -/
theorem live_tick_width (hn : 16 ≤ N) :
    tickDiagonal N (contacts N N.sqrt) ≤ (N:ℤ) := by
  apply (live_tick_source_bound hn).trans
  rw [Int.ofNat_le]
  apply le_trans _ (card_range N).le
  have hor {x} (hx : x ∈ headRows N N.sqrt) : Odd x := by
    have hs : 2 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
    exact Nat.not_even_iff_odd.mp fun h =>
      (above_bank_iff.mp (mem_filter.mp hx).2 2 Nat.prime_two (even_iff_two_dvd.mp h)).not_ge hs
  apply card_le_card_of_injOn (fun x => (x-(N*N+1))/2)
  · intro x hx
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    linarith [Nat.sub_add_cancel (show N*N+1 ≤ x from l)]
  intro x hx y hy h
  obtain ⟨a,ha⟩ := hor hx
  obtain ⟨b,hb⟩ := hor hy
  have hd {v} (hv : v ∈ headRows N N.sqrt) :
      2*((v-(N*N+1))/2)+(N*N+1) ≤ v ∧ v < 2*((v-(N*N+1))/2)+(N*N+1)+2 := by
    have he := Nat.sub_add_cancel (show N*N+1 ≤ v from (mem_Ioc.mp (mem_filter.mp hv).1).1)
    constructor <;> linarith [Nat.mul_div_le (v-(N*N+1)) 2,
      Nat.lt_div_mul_add (a:=v-(N*N+1)) (show 0 < 2 by norm_num)]
  have h1 := hd hx
  have h2 := hd hy
  change (x-(N*N+1))/2 = (y-(N*N+1))/2 at h
  rw [h] at h1
  rcases lt_trichotomy a b with h'|h'|h' <;> linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
