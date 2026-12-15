import TurnProjected
import TurnHeadOnly
import TurnResidual
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b p : ℕ}

/-- A missing upper strike belongs to a strict pair over the unit, or
    to a triprime over a single early prime. A repeated upper factor
    still contributes just one distinct label. -/
theorem projected_strike_shape (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hd : shellBank N x ≤ N.sqrt) (hp : p ∈ outerBand N x) :
    let z := icbrtNat (N*N+2*N)
    let d := shellBank N x
    p.Prime ∧ z < p ∧ p ≤ N ∧ ∃ r, r.Prime ∧ z < r ∧ x = d*(p*r) ∧
      ((d = 1 ∧ N < r ∧ outerBand N x = {p}) ∨
       (d.Prime ∧ b < d ∧ r ≤ N ∧ outerBand N x = {p,r})) := by
  intro z d
  obtain ⟨hm,hz⟩ := mem_filter.mp hp
  obtain ⟨pp,hl,_⟩ := (proper_read_on_shell hx).mp hm
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (bank_dvd z h0) h0
  obtain ⟨r,he⟩ := outer_dvd_residue hx hp
  have he' : x = d*(p*r) := by
    rw [←he]
    exact (Nat.mul_div_cancel' (bank_dvd z h0)).symm
  have hs : d*(p*r) ∈ shellSet N := he' ▸ hx
  have hv : N < p*r := (reciprocal_shell_cut hs).mp (hd.trans (Nat.sqrt_le_self N))
  have hr1 : 1 < r := lt_of_not_ge fun h =>
    hv.not_ge ((Nat.mul_le_mul hl h).trans (by simp))
  have hc : isZRough z (p*r) := he ▸ bank_residual_clear z h0
  have hu : p*r < (z+1)^3 :=
    ((Nat.le_mul_of_pos_left _ hd0).trans (mem_Ioc.mp hs).2).trans_lt (icbrtNat_spec _).2
  have pr := (factor_forced pp.one_lt hr1 hu hc).2
  have hz' := above_bank_iff.mp hc r pr (dvd_mul_left _ _)
  have heq (q : ℕ) (hq : q ∈ outerBand N x) : q = p ∨ q = r := by
    have pq := ((proper_read_on_shell hx).mp (mem_filter.mp hq).1).1
    have hu' := outer_dvd_residue hx hq
    rw [he,pq.dvd_mul,Nat.prime_dvd_prime_iff_eq pq pp,Nat.prime_dvd_prime_iff_eq pq pr] at hu'
    exact hu'
  refine ⟨pp,hz,hl,r,pr,hz',he',?_⟩
  rcases Nat.eq_or_lt_of_le hd0 with hd1|hd1
  · have hl' : N < r := by
      rw [show d = 1 from hd1.symm,one_mul] at hs
      exact (reciprocal_shell_cut hs).mp hl
    refine Or.inl ⟨hd1.symm,hl',?_⟩
    ext q
    rw [mem_singleton]
    refine ⟨fun hq => (heq q hq).resolve_right ?_,fun h => h.symm ▸ hp⟩
    rintro rfl
    exact hl'.not_ge (((proper_read_on_shell hx).mp (mem_filter.mp hq).1).2.1)
  have pd := small_bank_prime hx hr hb hd1 (hd.trans (outer_cut_ge N))
  have hi : b < d := above_bank_iff.mp hr d pd (bank_dvd z h0)
  have hl' : r ≤ N := by
    apply (reciprocal_shell_cut (show r*(d*p) ∈ shellSet N by
      rw [mul_comm,mul_assoc]; exact hs)).mpr
    exact (paired_cube_cut hb).trans_le (Nat.mul_le_mul hi hz)
  have hq : r ∈ outerBand N x := mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
    ⟨pr,hl',by rw [he']; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩,hz'⟩
  refine Or.inr ⟨pd,hi,hl',?_⟩
  ext q
  rw [mem_insert,mem_singleton]
  exact ⟨heq q,fun h => h.elim (fun h' => h'.symm ▸ hp) (fun h' => h'.symm ▸ hq)⟩

theorem projected_at_most_two (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hd : shellBank N x ≤ N.sqrt) :
    (outerBand N x).card ≤ 2 := by
  rcases (outerBand N x).eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  obtain ⟨_,_,_,r,_,_,_,h⟩ := projected_strike_shape hx hr hb hd hp
  rcases h with ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · simp [he]
  rw [he]
  exact le_trans (card_insert_le ..) (by simp)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
