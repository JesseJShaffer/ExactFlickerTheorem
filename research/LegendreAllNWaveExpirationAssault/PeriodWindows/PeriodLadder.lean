import PeriodResponse
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

def periodLags (N : ℕ) := List.range' (N.sqrt + 1) N.sqrt
def shiftStarts (N : ℕ) := Ioc (N*N) (N*N+2*N-(periodLags N).sum)

variable {N m : ℕ}

theorem lag_band : m ∈ periodLags N ↔ N.sqrt < m ∧ m ≤ 2*N.sqrt := by
  rw [periodLags,List.mem_range']
  constructor
  · rintro ⟨i,hi,rfl⟩
    constructor <;> linarith
  rintro ⟨hl,hu⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨i,?_,by simpa only [one_mul] using hi⟩
  linarith

theorem lag_multiple (hp : 0 < m) (hm : m ≤ 2*N.sqrt) :
    ∃ a ∈ periodLags N, m ∣ a := by
  rcases lt_or_ge N.sqrt m with h|h
  · exact ⟨m,lag_band.mpr ⟨h,hm⟩,dvd_refl _⟩
  exact ⟨m*(N.sqrt/m+1),lag_band.mpr ⟨Nat.lt_mul_div_succ _ hp,
    by linarith only [h,Nat.mul_div_le N.sqrt m]⟩,dvd_mul_right ..⟩

theorem shift_clear {f : ℕ → ℕ} (hp : 0 < m) (hm : m ≤ 2*N.sqrt)
    (hf : ∀ i, f (i+m) = f i) (x : ℕ) : shiftRead (periodLags N) f x % 2 = 0 :=
  shift_even hf (lag_multiple hp hm) x

theorem shift_span_bound (N : ℕ) : 2*(periodLags N).sum ≤ 3*N+N.sqrt := by
  rw [periodLags,List.sum_range',mul_one]
  have h := Nat.div_mul_le_self (N.sqrt*(N.sqrt-1)) 2
  rw [Nat.mul_sub,Nat.mul_one] at h ⊢
  have hs : N.sqrt ≤ N.sqrt*N.sqrt := Nat.le_mul_self _
  have he := Nat.sub_add_cancel hs
  nlinarith only [h,he,Nat.sqrt_le N]

/-- There are strictly more response coordinates than possible small kernels. -/
theorem shift_surplus (hn : 30 ≤ N) : gridRoot N < (shiftStarts N).card := by
  have ht : 5 ≤ N.sqrt := (Nat.le_sqrt.mpr (by linarith))
  have hh : 5*N.sqrt ≤ N := (Nat.mul_le_mul_right _ ht).trans (Nat.sqrt_le N)
  have hg : 5*gridRoot N < 2*N := by
    have h1 : 125*(N*N+2*N) < (2*N)^3 := by
      nlinarith only [Nat.mul_le_mul_right N hn,Nat.mul_le_mul_right (N*N) hn,hn]
    have hu : (gridRoot N)^3 ≤ N*N+2*N := (icbrtNat_spec _).1
    apply lt_of_not_ge
    intro h
    nlinarith only [h1,hu,Nat.pow_le_pow_left h 3]
  rw [shiftStarts,Nat.card_Ioc]
  exact Nat.lt_sub_of_add_lt (Nat.lt_sub_of_add_lt (by linarith [shift_span_bound N]))

theorem shift_mem {x : ℕ} :
    x ∈ shiftStarts N ↔ N*N < x ∧ x+(periodLags N).sum ≤ N*N+2*N := by
  rw [shiftStarts,mem_Ioc]
  apply and_congr_right
  exact fun h => ⟨fun hu => Nat.add_le_of_le_sub (le_of_not_gt fun hh =>
    (Nat.zero_lt_of_lt h).not_ge (hu.trans (Nat.sub_eq_zero_of_le hh.le).le)) hu,
    Nat.le_sub_of_add_le⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
