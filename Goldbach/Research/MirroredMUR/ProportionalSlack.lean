import Goldbach.Research.MirroredMUR.BitmapRemainder

/-! Primorial-stage envelope in pure discrete arithmetic. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff)

/-- In the changing native primorial stage W ≤ E < qW, Euclid's first
missing divisor bounds q and hence E in terms of W alone. -/
theorem primorial_stage_envelope {z q E : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (span : E<q*primorialUpTo z) :
    q≤primorialUpTo z+1 ∧ E<(primorialUpTo z+1)*primorialUpTo z := by
  let W := primorialUpTo z
  let r := (W+1).minFac
  have wp := primorialUpTo_pos z
  have pr : r.Prime := Nat.minFac_prime (by dsimp [W]; omega : W+1≠1)
  have div : r∣W+1 := Nat.minFac_dvd _
  have after : z<r := by
    by_contra! low
    have dw : r∣W := (prime_dvd_primorialUpTo_iff pr).mpr low
    exact pr.not_dvd_one ((Nat.dvd_add_right dw).mp div)
  have first : q≤r := by by_contra! h; exact next.2.2 _ after h pr
  have qr : q≤W+1 := first.trans (Nat.minFac_le (by dsimp [W]; omega))
  exact ⟨qr,span.trans_le (Nat.mul_le_mul_right W qr)⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
