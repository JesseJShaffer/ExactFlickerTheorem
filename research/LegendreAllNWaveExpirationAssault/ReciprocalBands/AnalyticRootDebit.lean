import AnalyticBandReserve
import ReciprocalSmallBranch
import ReciprocalSourceBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx

noncomputable section

variable {N p x y z : ℕ}

theorem positive_no_late (hx : x ∈ shellSet N) (hz : y ≤ z)
    (he : N < (y+1)*(z+1)) :
    0 < bandValue y z x ↔ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ N → p ≤ y := by
  have hv : 0 < bandValue y z x ↔ (lateLow y z x).card + (upperBand z x).card = 0 := by
    unfold bandValue
    constructor
    · intro h
      rcases (mul_pos_iff.mp h) with h|h
      · have h1 : (lateLow y z x).card < 1 := by exact_mod_cast sub_pos.mp h.1
        have h2 : (upperBand z x).card < 1 := by exact_mod_cast sub_pos.mp h.2
        linarith
      have h1 : 1 < (lateLow y z x).card := by exact_mod_cast sub_neg.mp h.1
      have h2 : 1 < (upperBand z x).card := by exact_mod_cast sub_neg.mp h.2
      obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h1
      exact (h2.not_ge (separated_pair_exclusion hx he (mem_filter.mp hp).1
        (mem_filter.mp hq).1 hpq (mem_filter.mp hp).2 (mem_filter.mp hq).2)).elim
    intro h
    simp [Nat.add_eq_zero_iff.mp h |>.1,Nat.add_eq_zero_iff.mp h |>.2]
  rw [hv,band_source_sum hx hz,card_eq_zero]
  constructor
  · intro he p hp hd hw
    by_contra! h
    have ht : p ∈ (priceBand y N).filter (· ∣ x) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hw⟩,hp⟩,hd⟩
    rw [he] at ht
    exact notMem_empty _ ht
  intro h
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hf,hd⟩ := mem_filter.mp hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hf
  exact (mem_Ioc.mp hi).1.not_ge (h p hp hd (mem_Ioc.mp hi).2)

/-- Only these shapes can cause a positive first-strike debit past the
    short-side cube threshold. The last branch includes repeated powers. -/
theorem positive_root_debit (hx : x ∈ shellSet N) (hn : 0 < N)
    (hz : N.sqrt ≤ z) (hp : p.Prime) (hd : p ∣ x) (hpN : p ≤ N.sqrt)
    (hc : isZRough (p-1) x) (hj : N < p^3) (hv : 0 < bandValue N.sqrt z x) :
    (∃ a, a.Prime ∧ N < a ∧ x = a*p) ∨
    (∃ a h, a.Prime ∧ N < a ∧ h.Prime ∧ p ≤ h ∧ h ≤ N.sqrt ∧
      h^3 < N*N ∧ h*p ≤ N ∧ x = a*(h*p)) ∨
    (bigOmega x = 5 ∧ p^5 ≤ x ∧ ∀ a : ℕ, a.Prime → a ∣ x → a ≤ N.sqrt) := by
  have he := (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ hz))
  have hs := (positive_no_late hx hz he).mp hv
  have hm (q : ℕ) (hq : q.Prime) (hdq : q ∣ x) : p ≤ q := by
    have ht := above_bank_iff.mp hc q hq hdq
    exact le_trans (Nat.sub_add_cancel hp.one_le).symm.le ht
  by_cases ha : ∃ a : ℕ, a.Prime ∧ a ∣ x ∧ N < a
  · obtain ⟨a,ha,hd',hN⟩ := ha
    rcases exterior_first_cut hx hn hp hd hN ha hd' (hpN.trans (Nat.sqrt_le_self N)) hj hm with
      h | ⟨g,hg,h1,h2,h3,h4⟩
    · exact Or.inl ⟨a,ha,hN,h⟩
    have hgx : g ∣ x := by rw [h4]; exact dvd_mul_of_dvd_right (dvd_mul_right g p) a
    have hgN := le_trans (Nat.le_mul_of_pos_right g hp.pos) h3
    exact Or.inr (Or.inl ⟨a,g,ha,hN,hg,h1,hs g hg hgx hgN,h2,h3,h4⟩)
  have ht : ∀ a : ℕ, a.Prime → a ∣ x → a ≤ N.sqrt :=
    fun a h h' => hs a h h' (le_of_not_gt fun e => ha ⟨a,h,h',e⟩)
  have h5 := five_small_only hx hn hc (by rwa [Nat.sub_add_cancel hp.one_le]) ht
  rw [Nat.sub_add_cancel hp.one_le] at h5
  exact Or.inr (Or.inr ⟨h5.1,h5.2,ht⟩)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
