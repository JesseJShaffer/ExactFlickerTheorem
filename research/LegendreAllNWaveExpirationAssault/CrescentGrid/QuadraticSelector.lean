import SingletonMirror
import ResidualRead

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x d p q r : ℕ}

/-- A polynomial test on every nonsquare column. No label for d is required. -/
def quadraticColumns (N x : ℕ) :=
  (squareRemovedAt N 0 x).filter fun d => shellBank N x*d*d ≤ N*N+2*N

theorem quadratic_ceiling (hd : gridRoot N < d) (hp : p*d*d ≤ N*N+2*N) :
    p ≤ gridRoot N := by
  apply le_of_not_gt
  intro hz
  have h : (gridRoot N+1)^3 ≤ p*d*d := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hz hd) hd
  exact ((icbrtNat_spec _).2.trans_le h).not_ge hp

theorem quadratic_light (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (hl : shellBank N x ≤ gridRoot N) :
    squareRemovedAt N 0 x = clippedOuter N N x := by
  have he : shortEdges N b x = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_not_pos fun h => (short_forces_heavy hb hz hx h).1.not_ge hl)
  have hn := square_removed_pairs (x:=x) hb hz
  rw [fixed_grid_column hx,he,image_empty] at hn
  rw [←outer_digit_set (mem_filter.mp hx).1,←square_removed_primes (Nat.zero_le _)]
  exact (filter_true_of_mem fun a ha => by
    by_contra hv
    exact notMem_empty a (hn ▸ (show a ∈ (squareRemovedAt N 0 x).filter (fun d => ¬d.Prime)
      from mem_filter.mpr ⟨ha,hv⟩))).symm

theorem quadratic_orientation (hs : p*(q*r) ∈ shellSet N) (_hp : 0 < p)
    (hq : Odd q) (hr : Odd r) (hv : N < p*q) :
    p*q*q ≤ N*N+2*N ↔ q ≤ r := by
  refine ⟨fun h => le_of_not_gt fun hlt => ?_,fun h =>
    (Nat.mul_le_mul_left (p*q) h).trans (by rw [mul_assoc]; exact (mem_Ioc.mp hs).2)⟩
  have hgap : r+2 ≤ q := by
    obtain ⟨i,hi⟩ := hq
    obtain ⟨j,hj⟩ := hr
    have hij : j < i := by linarith
    linarith
  have h1 := (mem_Ioc.mp hs).1
  nlinarith only [h1,h,hv,Nat.mul_le_mul_left (p*q) hgap]

theorem quadratic_selector_read (hb : N < (b+1)^3) (hz : 2 ≤ gridRoot N)
    (hx : x ∈ headRows N b) :
    (quadraticColumns N x).card =
    (if shellBank N x = 1 then (clippedOuter N N x).card
     else if 0 < singletonCost N N x then 1 else 0) := by
  have hm := (mem_filter.mp hx).1
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hp : 1 ≤ shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd _ h0) h0
  by_cases hl : shellBank N x ≤ gridRoot N
  · rw [quadraticColumns,quadratic_light hb (by linarith) hx hl]
    by_cases he : shellBank N x = 1
    · rw [ite_eq_left he,filter_true_of_mem]
      intro d hd
      have hn := ((clipped_outer_mem hm le_rfl).mp hd).2.1
      rw [he,one_mul]
      exact (Nat.mul_le_mul hn hn).trans (Nat.le_add_right ..)
    rw [ite_eq_right he]
    rcases Nat.eq_zero_or_pos (singletonCost N N x) with hs|hs
    · rw [ite_eq_right hs.not_gt]
      rw [singletonCost,ite_eq_left (And.intro (lt_of_le_of_ne hp (Ne.symm he)) hl)] at hs
      exact Nat.eq_zero_of_le_zero ((card_filter_le ..).trans hs.le)
    obtain ⟨pp,_,_,q,r,pq,pr,hq,hr,_,_,hv,hx',hm',_⟩ := singleton_mirror hb hx hs
    have ho := pq.odd_of_ne_two (hz.trans_lt hq).ne'
    have hou := pr.odd_of_ne_two (hz.trans_lt hr).ne'
    have ht : shellBank N x*(q*r) ∈ shellSet N := by rw [hx']; exact hm
    have hqr := quadratic_orientation ht pp.pos ho hou hv
    have hrv : N < shellBank N x*r := (paired_cube_cut hb).trans_le
      (Nat.mul_le_mul (PowerBitmapAndBackfillClock.above_bank_iff.mp (mem_filter.mp hx).2 _
        pp (bank_dvd _ h0)) hr)
    rw [mul_comm q r] at ht
    have hrq := quadratic_orientation ht pp.pos hou ho hrv
    rw [ite_eq_left hs,hm']
    simp only [filter_insert,filter_singleton]
    rcases lt_trichotomy q r with he'|he'|he'
    · simp [hqr.mpr he'.le,mt hrq.mp he'.not_ge]
    · subst r; simp [hqr.mpr le_rfl]
    · simp [hrq.mpr he'.le,mt hqr.mp he'.not_ge]
  rw [ite_eq_right (fun e => hl (e.le.trans (by linarith)))]
  have hzero : singletonCost N N x = 0 := by simp [singletonCost,hl]
  rw [hzero,ite_eq_right (lt_irrefl 0),card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
  obtain ⟨ht,hc⟩ := mem_filter.mp hd
  exact hl (quadratic_ceiling (mem_Ioc.mp (mem_filter.mp (mem_filter.mp ht).1).1).1 hc)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
