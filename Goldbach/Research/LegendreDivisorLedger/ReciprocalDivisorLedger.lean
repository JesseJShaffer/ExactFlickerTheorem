import Goldbach.Research.LegendreDivisorLedger.ReciprocalUpperCredit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.PrimePulseGeneratorSource

variable {x y z b d N U : ℕ} {A : Finset ℕ}

/-- On the reciprocal head a divisor up to the square root either divides
    the low bank product, or is itself an upper prime. -/
theorem short_divisor_dichotomy (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hd : d ∣ x) (hn : d ≤ N) :
    d ∣ bankPart z x ∨ d ∈ upperBand z x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have ha := Nat.mul_div_cancel' (bank_dvd z hx1)
  by_cases h : d.Coprime (x / bankPart z x)
  · exact Or.inl (h.dvd_of_dvd_mul_right (by rwa [ha]))
  obtain ⟨p,hp,hpd,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hz := above_bank_iff.mp (bank_residual_clear z hx1) p hp hpv
  have hd1 := Nat.pos_of_dvd_of_pos hd hx1
  obtain ⟨u,rfl⟩ := hpd
  have hu : 0 < u := Nat.pos_of_mul_pos_left hd1
  have hu1 : u = 1 := by
    by_contra hne
    have hmu := Nat.minFac_prime hne
    have hdv : u.minFac ∣ x := ((Nat.minFac_dvd u).trans (dvd_mul_left u p)).trans hd
    have hyl := (above_bank_iff.mp hc _ hmu hdv).trans_le (Nat.minFac_le hu)
    exact (he.trans_le (Nat.mul_le_mul hyl hz)).not_ge ((mul_comm u p).le.trans hn)
  rw [hu1,mul_one] at hn ⊢
  exact Or.inr ((upper_residual_iff hx).mpr ⟨hp,hn,hpv⟩)

/-- No primality predicate on either factor axis. -/
def rectangleHits (N z x : ℕ) :=
  (Ioc z N).filter fun d => bPulse d 0 x = 1

theorem rectangle_read (hx : 1 ≤ x) :
    d ∈ rectangleHits N z x ↔ z < d ∧ d ≤ N ∧ d ∣ x := by
  rw [rectangleHits,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hz,hn⟩,h⟩
    exact ⟨hz,hn,by simpa using (bPulse_eq_one_iff_dvd (Nat.one_le_of_lt hz)
      (show 1 ≤ 0+x by simpa using hx)).mp h⟩
  · rintro ⟨hz,hn,h⟩
    exact ⟨⟨hz,hn⟩,(bPulse_eq_one_iff_dvd (Nat.one_le_of_lt hz)
      (by simpa using hx)).mpr (by simpa using h)⟩

theorem rectangle_account (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) :
    (rectangleHits N z x).card =
      (rectangleHits N z (bankPart z x)).card + (upperBand z x).card := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd := bank_dvd z hx1
  have hb := Nat.pos_of_dvd_of_pos hd hx1
  have hdis : Disjoint (rectangleHits N z (bankPart z x)) (upperBand z x) := by
    refine disjoint_left.mpr fun p hp ha => ?_
    have pp := ((upper_residual_iff hx).mp ha).1
    obtain ⟨hz,_,hp'⟩ := (rectangle_read hb).mp hp
    exact hz.not_ge ((bank_support hx1 pp).mp hp').2
  rw [← card_union_of_disjoint hdis]
  apply congrArg card
  ext d
  rw [rectangle_read hx1,mem_union,rectangle_read hb]
  constructor
  · rintro ⟨hz,hn,hx'⟩
    exact (short_divisor_dichotomy hx hc he hx' hn).imp_left (fun h => ⟨hz,hn,h⟩)
  · rintro (⟨hz,hn,h⟩|hp)
    · exact ⟨hz,hn,h.trans hd⟩
    · obtain ⟨ht,hz⟩ := mem_filter.mp hp
      exact ⟨hz,((proper_read_on_shell hx).mp ht).2⟩

def returnedHits (N z b x : ℕ) :=
  (rectangleHits N z (bankPart z x)).card + upperCredit N z b x

/-- Comparing the full grid to the absorbed columns gives a one-sided
    certificate at any scan depth, exact above the adaptive cap. -/
theorem rectangle_prime_account (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3) (hy : y ≤ z) (hz : z ≤ N) :
    let supply := (if bankPart z x = 1 then 1 else 0) + returnedHits N z b x
    let demand := (if x.Prime then 1 else 0) + (rectangleHits N z x).card
    supply ≤ demand ∧ (x < (y+1)*(b+1)^2 → supply = demand) := by
  dsimp only [returnedHits]
  rw [rectangle_account hx hc he]
  rcases upper_credit_or_unread (b := b) hx hc he hu hy hz with h|h
  · exact ⟨by linarith,fun _ => by linarith⟩
  obtain ⟨h0,hp,hl,_,hsize,_⟩ := h
  rw [ite_eq_right hp.ne_one,h0]
  exact ⟨by simp only [zero_add,add_zero]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _),fun h =>
    (h.not_ge ((Nat.mul_le_mul_right _ hl).trans hsize)).elim⟩

theorem rectangle_clip_floor (hb : ∀ x ∈ A, x ∈ shellSet N ∧ isZRough y x ∧ x ≤ U)
    (he : N < (y+1)*(z+1)) (hu : U < (z+1)^3) (hy : y ≤ z) (hz : z ≤ N) :
    let supply := (A.filter fun x => bankPart z x = 1).card + ∑ x ∈ A, returnedHits N z b x
    let demand := (A.filter Nat.Prime).card + ∑ x ∈ A, (rectangleHits N z x).card
    supply ≤ demand ∧ (U < (y+1)*(b+1)^2 → supply = demand) := by
  intro supply demand
  have h (x : ℕ) (hx : x ∈ A) :=
    rectangle_prime_account (b := b) (hb x hx).1 (hb x hx).2.1 he
      ((hb x hx).2.2.trans_lt hu) hy hz
  unfold supply demand
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  exact ⟨sum_le_sum fun x hx => (h x hx).1,fun h' =>
    sum_congr rfl fun x hx => (h x hx).2 ((hb x hx).2.2.trans_lt h')⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
