import VerticalCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import SignedCrest

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Keep both endpoints on the very same two banks. -/
def recycled (x Y : ℕ) :=
  depthProduct (Y/6) (firstMark x) * depthProduct Y.sqrt (aboveMark x)

def newSources (X Y : ℕ) := depthProduct Y (fun p => if X < p then 1 else 0)

theorem recycled_pos (x Y : ℕ) : 0 < recycled x Y :=
  Nat.mul_pos (depth_pos _ _) (depth_pos _ _)

theorem newSources_pos (X Y : ℕ) : 0 < newSources X Y := depth_pos _ _

theorem recycled_at {p x Y : ℕ} (hp : p.Prime) (hx : x ≤ Y) :
    (recycled x Y).factorization p =
      (if p ≤ Y/6 then firstMark x p else 0) + aboveMark x p := by
  rw [recycled,Nat.factorization_mul (depth_pos _ _).ne' (depth_pos _ _).ne',
    Finsupp.add_apply,depth_at hp,depth_at hp]
  by_cases h : p ≤ Y.sqrt
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,above_below_square hp (hx.trans_lt (Nat.sqrt_lt.mp (lt_of_not_ge h)))]

theorem mark_above {x p : ℕ} (h : x < p) : firstMark x p = 0 := by
  norm_num [firstMark,Nat.div_eq_of_lt h,crest30]

theorem mark_new {x p : ℕ} (hl : p ≤ x) (hu : x < 2*p) : firstMark x p = 1 := by
  have h : x/p = 1 := Nat.div_eq_of_lt_le (by simpa) (by simpa)
  norm_num [firstMark,h,crest30]

/-- Exact separation of the new prime product from signed old-source movement.
Every factor on the left and the first two factors on the right can be read
with the smaller of the two prefix cuts appropriate to its depth. -/
theorem source_exchange {X Y : ℕ} (hx : X ≤ Y) (hy : Y ≤ 2*X) :
    crestValue Y * recycled X Y = crestValue X * recycled Y Y * newSources X Y := by
  have hl := Nat.mul_pos (crest_pos Y) (recycled_pos X Y)
  have hr := Nat.mul_pos (crest_pos X) (recycled_pos Y Y)
  apply Nat.eq_of_factorization_eq hl.ne' (Nat.mul_pos hr (newSources_pos _ _)).ne'
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (crest_pos _).ne' (recycled_pos _ _).ne',
      Nat.factorization_mul hr.ne' (newSources_pos _ _).ne',
      Nat.factorization_mul (crest_pos _).ne' (recycled_pos _ _).ne']
    simp only [Finsupp.add_apply,crest_split _ hp,recycled_at hp hx,recycled_at hp (le_refl Y),
      newSources,depth_at hp]
    rcases lt_or_ge Y p with h|h
    · rw [mark_above h,mark_above (hx.trans_lt h)]
      simp only [ite_eq_right (not_le_of_gt h),ite_self]; ring
    rw [ite_eq_left h]
    rcases lt_or_ge X p with he|he
    · have hc : ¬p ≤ Y/6 := by
        intro h'
        have hh := (Nat.le_div_iff_mul_le (by norm_num : 0<6)).mp h'
        linarith
      rw [ite_eq_right hc,ite_eq_right hc,ite_eq_left he,
        mark_new h (by linarith),mark_above he]
      ring
    rw [ite_eq_right (not_lt_of_ge he)]
    rcases le_or_gt p (Y/6) with hc|hc
    · rw [ite_eq_left hc,ite_eq_left hc]; ring
    · have e : firstMark Y p = firstMark X p := congrArg Int.toNat
        (crest_middle_vanishes hp.pos hx hc he)
      rw [e]; ring
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem newSources_gt_one_iff (X Y : ℕ) :
    1 < newSources X Y ↔ ∃ p : ℕ, p.Prime ∧ X < p ∧ p ≤ Y := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.ne'
    have he := (hp.dvd_iff_one_le_factorization (newSources_pos X Y).ne').mp hd
    rw [newSources,depth_at hp] at he
    split_ifs at he with hu hl
    · exact ⟨p,hp,hl,hu⟩
    all_goals norm_num at he
  · rintro ⟨p,hp,hl,hu⟩
    have h : p ∣ newSources X Y := by
      rw [hp.dvd_iff_one_le_factorization (newSources_pos X Y).ne',newSources,
        depth_at hp,ite_eq_left hu,ite_eq_left hl]
    exact hp.one_lt.trans_le (Nat.le_of_dvd (newSources_pos X Y) h)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
