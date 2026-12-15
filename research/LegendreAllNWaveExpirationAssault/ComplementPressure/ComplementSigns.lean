import ComplementArms
import CrossingBalance
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N p u a b : ℕ}

theorem prime_arm_sign (hp : p ≤ gridRoot N)
    (hx : p*u ∈ headRows N N.sqrt) (hu : u.Prime) :
    1 - gridLoad N N (p*u) = 1 := by
  have hs := (mem_filter.mp hx).1
  have hN := (reciprocal_shell_cut hs).mp (hp.trans (grid_root_le N))
  have he : placedDigits N (p*u) (gridRoot N) N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro d hd
    obtain ⟨l,r,h⟩ := (placed_digit_iff hs).mp hd
    have h1 : 1 < d := by
      have hl : 1 ≤ p := Nat.pos_of_mul_pos_right
        (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1)
      exact (hl.trans hp).trans_lt l
    have h0 : 0 < p := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1)
    have hdu := ((cleared_digit_prime hx h h1 r).dvd_mul.mp h).resolve_left
      (fun he => (hp.trans_lt l).not_ge (Nat.le_of_dvd h0 he))
    exact (r.trans_lt hN).ne ((hu.eq_one_or_self_of_dvd d hdu).resolve_left h1.ne')
  simp [gridLoad,he]

/-- A cube is the only positive exceptional cofactor on this middle column. -/
theorem complementary_species (hn : 16 ≤ N) (hs : N.sqrt < p) (hz : p ≤ gridRoot N)
    (hx : p*u ∈ headRows N N.sqrt) :
    (1 - gridLoad N N (p*u) = 1 ∧ (u.Prime ∨ u = p*p)) ∨
    (1 - gridLoad N N (p*u) = 0 ∧ ¬u.Prime ∧ u ≠ p*p ∧
      (¬isZRough (gridRoot N) u ∨ u.sqrt*u.sqrt = u)) ∨
    (1 - gridLoad N N (p*u) = -1 ∧ isZRough (gridRoot N) u ∧
      ∃ a b, u = a*b ∧ a.Prime ∧ b.Prime ∧ gridRoot N < a ∧ a < b ∧ b ≤ N) := by
  have h4 : 4 ≤ N := by linarith
  by_cases hu : u.Prime
  · exact .inl ⟨prime_arm_sign hz hx hu,.inl hu⟩
  obtain ⟨a,b,rfl,ha,hb,an,bn,ab⟩ := cofactor_two_arms h4 hs hz hx hu
  have hit := cofactor_upper_digits h4 hz ha hb an bn hx
  by_cases hb' : b ≤ gridRoot N
  · obtain ⟨_,rfl,rfl⟩ := three_below_grid hn hz (ab.trans hb') hb' (mem_filter.mp hx).1
    exact .inl ⟨by simp [gridLoad,hit,hb'],.inr rfl⟩
  have hn' : a*b ≠ p*p := by
    intro h
    have hd : b ∣ p*p := h ▸ dvd_mul_left b a
    have hp := hb.dvd_mul.mp hd
    have h0 : 0 < p := Nat.zero_lt_of_lt hs
    exact hb' ((Nat.le_of_dvd h0 (hp.elim id id)).trans hz)
  have hl := lt_of_not_ge hb'
  by_cases ha' : a ≤ gridRoot N
  · right
    left
    refine ⟨?_,hu,hn',.inl fun h => (above_bank_iff.mp h _ ha (dvd_mul_right ..)).not_ge ha'⟩
    simp [gridLoad,hit,filter_insert,filter_singleton,not_lt.mpr ha',hl]
  have hr : isZRough (gridRoot N) (a*b) := by
    refine above_bank_iff.mpr fun d hd h => ?_
    rcases hd.dvd_mul.mp h with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hd ha).mp h).symm ▸ lt_of_not_ge ha'
    exact ((Nat.prime_dvd_prime_iff_eq hd hb).mp h).symm ▸ hl
  rcases Nat.eq_or_lt_of_le ab with rfl|h
  · exact .inr (.inl ⟨by simp [gridLoad,hit,filter_singleton,hl],hu,hn',.inr (by rw [Nat.sqrt_eq])⟩)
  exact .inr (.inr ⟨by simp [gridLoad,hit,filter_insert,filter_singleton,lt_of_not_ge ha',hl,h.ne],
    hr,_,_,rfl,ha,hb,lt_of_not_ge ha',h,bn⟩)

theorem complementary_support (hn : 16 ≤ N) (hs : N.sqrt < p) (hz : p ≤ gridRoot N)
    (hx : p*u ∈ headRows N N.sqrt) :
    1 - gridLoad N N (p*u) ≠ 0 ↔
      u = p*p ∨ (isZRough (gridRoot N) u ∧ u.sqrt*u.sqrt ≠ u) := by
  rcases complementary_species hn hs hz hx with ⟨h,hu|he⟩|⟨h,_,he,hr⟩|⟨h,hr,a,b,hu,ha,hb,_,hab,_⟩
  · have hN := (reciprocal_shell_cut (mem_filter.mp hx).1).mp (hz.trans (grid_root_le N))
    have hr : isZRough (gridRoot N) u := above_bank_iff.mpr fun q hq hd => by
      rw [(Nat.prime_dvd_prime_iff_eq hq hu).mp hd]
      exact (grid_root_le N).trans_lt hN
    have hne : u.sqrt*u.sqrt ≠ u := by
      intro he
      have h' : u ∣ u.sqrt*u.sqrt := he.symm ▸ dvd_refl _
      have hd := (hu.dvd_mul.mp h').elim id id
      have hp : 0 < u.sqrt := Nat.pos_of_mul_pos_left (he.symm ▸ hu.pos : 0 < u.sqrt*u.sqrt)
      have hv := Nat.le_of_dvd hp hd
      nlinarith [hu.one_lt]
    simp [h,hr,hne]
  · rw [h]; simp [he]
  · rcases hr with hr|hr <;> simp [h,he,hr]
  have hne : u.sqrt*u.sqrt ≠ u := by
    intro he
    have hd : b ∣ u.sqrt*u.sqrt := by rw [he,hu]; exact dvd_mul_left ..
    have hv := Nat.le_of_dvd
      (Nat.pos_of_mul_pos_left (he.symm ▸ hu.symm ▸ Nat.mul_pos ha.pos hb.pos :
        0 < u.sqrt*u.sqrt)) ((hb.dvd_mul.mp hd).elim id id)
    nlinarith
  simp [h,hr,hne]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
