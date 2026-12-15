import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N b t u x y d : ℕ}

/-- A key is the predecessor of a prime. The key is fixed by the distance
before either endpoint of the translated pair is inspected. -/
def lagKeys (N d : ℕ) :=
  (Ico N.sqrt (gridRoot N)).filter fun t => (t+1).Prime ∧ t+1 ∣ d

def sharedSteps (N x y : ℕ) :=
  (Ico N.sqrt (gridRoot N)).filter fun t => t+1 ∣ x ∧ t+1 ∣ y

theorem lag_key_unique (hd : 0 < d) (hm : d < N) : (lagKeys N d).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht u hu
  by_contra h
  obtain ⟨ht,pt,dt⟩ := mem_filter.mp ht
  obtain ⟨hu,pu,du⟩ := mem_filter.mp hu
  have hc := (Nat.coprime_primes pt pu).mpr (show t+1 ≠ u+1 by simpa using h)
  have he := Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd dt du)
  exact (Nat.lt_succ_sqrt N).not_ge
    ((Nat.mul_le_mul (Nat.succ_le_succ (mem_Ico.mp ht).1)
      (Nat.succ_le_succ (mem_Ico.mp hu).1)).trans (he.trans hm.le))

theorem short_half_distance (h2 : 2 ≤ b) (hx : x ∈ headRows N b)
    (hy : y ∈ headRows N b) (hlt : x < y) :
    ∃ d, 0 < d ∧ d < N ∧ y = x+2*d := by
  have ho {a : ℕ} (ha : a ∈ headRows N b) : Odd a :=
    Nat.not_even_iff_odd.mp fun h =>
      (above_bank_iff.mp (mem_filter.mp ha).2 _ Nat.prime_two (even_iff_two_dvd.mp h)).not_ge h2
  obtain ⟨i,hi⟩ := ho hx
  obtain ⟨j,hj⟩ := ho hy
  have e := Nat.sub_add_cancel (show i ≤ j by linarith)
  exact ⟨j-i,by linarith,by linarith [(mem_Ioc.mp (mem_filter.mp hx).1).1,
    (mem_Ioc.mp (mem_filter.mp hy).1).2],by linarith⟩

theorem shared_by_lag (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hx : x ∈ headRows N b) :
    sharedSteps N x (x+2*d) = (lagKeys N d).filter fun t => t+1 ∣ x := by
  ext t
  simp only [sharedSteps,lagKeys,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hl,hu⟩,hd,he⟩
    have ht : 2 < t+1 := Nat.lt_succ_of_le (h2.trans (hs.trans hl))
    have hp := placed_below_cube (mem_filter.mp hx).1 (mem_filter.mp hx).2 hb hs
      (show 1 ≤ N.sqrt by linarith) le_rfl
      ((placed_digit_iff (mem_filter.mp hx).1).mpr ⟨Nat.lt_succ_of_le hl,hu,hd⟩)
    have h0 := (hp.dvd_mul.mp ((Nat.dvd_add_right hd).mp he)).resolve_left
      (fun hh => ht.not_ge (Nat.le_of_dvd (by norm_num) hh))
    exact ⟨⟨⟨hl,hu⟩,hp,h0⟩,hd⟩
  rintro ⟨⟨ht,_,hd⟩,hx'⟩
  exact ⟨ht,hx',dvd_add hx' (dvd_mul_of_dvd_right hd _)⟩

theorem off_diagonal_single_owner (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hx : x ∈ headRows N b) (hy : y ∈ headRows N b) (hlt : x < y) :
    (sharedSteps N x y).card ≤ 1 := by
  obtain ⟨d,hd,hm,rfl⟩ := short_half_distance h2 hx hy hlt
  rw [shared_by_lag hb h2 hs hx]
  exact (card_filter_le ..).trans (lag_key_unique hd hm)

/-- The shift acts on the cofactor. Its half-step is strictly below the owner. -/
theorem complement_shift (hd : 0 < d) (hm : d < N) (ht : t ∈ lagKeys N d)
    (hx : t+1 ∣ x) : ∃ u j, 0 < j ∧ j ≤ N.sqrt ∧ d = (t+1)*j ∧
      x = (t+1)*u ∧ x+2*d = (t+1)*(u+2*j) := by
  obtain ⟨hi,_,j,rfl⟩ := mem_filter.mp ht
  obtain ⟨u,rfl⟩ := hx
  have hj : j ≤ N.sqrt := le_of_not_gt fun h =>
    (Nat.lt_succ_sqrt N).not_ge ((Nat.mul_le_mul (Nat.succ_le_succ
      (mem_Ico.mp hi).1) h).trans hm.le)
  exact ⟨u,j,Nat.pos_of_mul_pos_left hd,hj,rfl,rfl,by ring⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
