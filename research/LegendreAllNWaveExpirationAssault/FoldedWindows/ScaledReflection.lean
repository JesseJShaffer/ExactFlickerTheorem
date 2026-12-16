import PrimePulseGenerator.PrimePulseGeneratorSource
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PrimePulseGenerator.PrimePulseGeneratorSource

/-- Source d on the rectangle scaled down by e in both coordinates. -/
def scaledMarks (N x e : ℕ) :=
  (Ioc 0 (N/e)).filter fun d => bPulse (e^2*d) (N*N) (x-N*N) = 1

variable {N x y d e : ℕ}

theorem scaled_marks_iff (hx : x ∈ shellSet N) (he : 0 < e) :
    d ∈ scaledMarks N x e ↔ 0 < d ∧ d ≤ N/e ∧ e^2*d ∣ x := by
  rw [scaledMarks,mem_filter,mem_Ioc,← and_assoc]
  apply and_congr_right
  intro h
  have hl := (mem_Ioc.mp hx).1
  have hh := Nat.add_sub_of_le hl.le
  rw [bPulse_eq_one_iff_dvd (Nat.mul_pos (pow_pos he _) h.1)
    (by rw [hh]; exact Nat.one_le_of_lt hl),hh]

theorem scaled_marks_empty (hx : x ∈ shellSet N) (he : 0 < e) (h : ¬ e^2 ∣ x) :
    scaledMarks N x e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun d hd => h ((dvd_mul_right _ d).trans ((scaled_marks_iff hx he).mp hd).2.2)

/-- The smaller side of each reflected pair survives exactly once on the
scaled shell, even when its endpoints are fractional after rescaling. -/
theorem scaled_reflection (hx : x ∈ shellSet N) (he : 0 < e)
    (hy : e^2*y = x) (hd : d ∈ y.divisors) :
    y/d ∈ y.divisors ∧ y/(y/d) = d ∧ (d ≤ N/e ↔ N/e < y/d) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  obtain ⟨hv,hn⟩ := Nat.mem_divisors.mp hd
  have hm : d*e*(y/d*e) = x := by
    calc
      _ = e^2*(d*(y/d)) := by ring
      _ = x := by rw [Nat.mul_div_cancel' hv,hy]
  refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,hn⟩,Nat.div_div_self hv hn,?_⟩
  rw [Nat.le_div_iff_mul_le he,Nat.div_lt_iff_lt_mul he]
  constructor
  · exact fun h => lt_of_not_ge fun hb => hl.not_ge (hm.ge.trans (Nat.mul_le_mul h hb))
  intro h
  exact le_of_not_gt fun hb =>
    (by nlinarith only [hu] : x < (N+1)*(N+1)).not_ge ((Nat.mul_le_mul hb h).trans hm.le)

theorem scaled_half_count (hx : x ∈ shellSet N) (he : 0 < e)
    (hy : e^2*y = x) :
    2*(scaledMarks N x e).card = y.divisors.card := by
  have hn : y ≠ 0 := fun h => by
    rw [h,mul_zero] at hy
    exact (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1).ne' hy.symm
  have hf : y.divisors.filter (· ≤ N/e) = scaledMarks N x e := by
    ext d
    rw [mem_filter,Nat.mem_divisors,scaled_marks_iff hx he,← hy]
    constructor
    · rintro ⟨⟨hd,_⟩,hle⟩
      exact ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),hle,
        Nat.mul_dvd_mul_left _ hd⟩
    rintro ⟨_,hle,hd⟩
    exact ⟨⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos he _) hd,hn⟩,hle⟩
  have hc : (y.divisors.filter (· ≤ N/e)).card =
      (y.divisors.filter (fun d => ¬d ≤ N/e)).card := by
    refine card_bij' (fun d _ => y/d) (fun d _ => y/d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hv,h⟩ := mem_filter.mp hd
      have hh := scaled_reflection hx he hy hv
      exact mem_filter.mpr ⟨hh.1,(hh.2.2.mp h).not_ge⟩
    · intro d hd
      obtain ⟨hv,h⟩ := mem_filter.mp hd
      have hh := scaled_reflection hx he hy hv
      exact mem_filter.mpr ⟨hh.1,le_of_not_gt (fun ho => h (hh.2.2.mpr ho))⟩
    all_goals exact fun d hd => (scaled_reflection hx he hy (mem_filter.mp hd).1).2.1
  have ht := card_filter_add_card_filter_not (s:=y.divisors) (· ≤ N/e)
  rwa [←hc,hf,←two_mul] at ht

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
