import Goldbach.Research.MirroredMUR.BitmapRemainder

/-! A small prime chain certifies the slack of the actual upper anchor at
every size. The first offset outside the twelve-unit cover has a sharp example. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ForwardBitmapStepping (oddSlot)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

/-- Each consecutive pair of displayed primes is at most 2h+2 apart. Extra
primes between links can only improve the lower summand. -/
def primeLinks (h p : ℕ) : List ℕ → ℕ → Prop
  | [], last => p=last
  | q::qs, last => p<q ∧ q≤p+2*h+2 ∧ q.Prime ∧ primeLinks h q qs last

theorem primeLinks_supply {h p last n : ℕ} {qs : List ℕ} (links : primeLinks h p qs last)
    (pp : p.Prime) (p3 : 3≤p) (pn : p≤n) (odd : n%2=1) (top : n≤last+2*h) :
    n-floorPrime n≤2*h := by
  induction qs generalizing p with
  | nil =>
    have eq : p=last := links
    have le := (floorPrime_spec (p3.trans pn)).2.2.2 p pp pn
    omega
  | cons q qs ih =>
    obtain ⟨lt,gap,pq,tail⟩ := links
    by_cases near : n≤p+2*h
    · have le := (floorPrime_spec (p3.trans pn)).2.2.2 p pp pn
      omega
    · have po := pp.eq_two_or_odd.resolve_left (by omega : p≠2)
      exact ih tail pq (by omega) (by omega)

/-- A finite list of small prime certificates supplies the whole offset band.
The incoming anchor and its successor are unrestricted in size. -/
theorem twelve_units_through_535 {n : ℕ} (lo : 3≤n) (hi : n≤535) (odd : n%2=1) :
    n-floorPrime n≤12 := by
  apply primeLinks_supply (h := 6) (p := 3) (last := 523) (qs :=
    [17,31,43,53,67,79,89,103,113,127,139,151,163,173,181,193,199,211,223,233,241,
     251,263,277,283,293,307,317,331,337,349,359,373,383,397,409,421,433,443,457,
     467,479,491,503,509,523]) _ Nat.prime_three (by omega) lo odd (by omega)
  norm_num [primeLinks]

theorem bitmap_twelve_of_short_offset {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) (short : oddSlot s≤535) :
    bitmapRemainder P s≤12 :=
  (anchor_remainder_bound hp h3 next stop).1.trans
    (twelve_units_through_535 (by unfold oddSlot; omega) short (by unfold oddSlot; omega))

theorem bitmap_twelve_of_short_gap {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) (gap : Q-P≤534) :
    bitmapRemainder P s≤12 :=
  bitmap_twelve_of_short_offset hp h3 next stop (by unfold oddSlot; omega)

/-- At the next odd offset 523 is the best companion for the donor P itself. -/
theorem anchor_at_537 (P : ℕ) : donorRemainder (P+537) P=14 := by
  obtain ⟨pp,_,top,largest⟩ := floorPrime_spec (by omega : 3≤537)
  have le := largest 523 (by norm_num) (by omega)
  have eq : floorPrime 537=523 := by
    by_contra! ne
    generalize floorPrime 537 = p at pp top le ne
    interval_cases p <;> norm_num at *
  simp [donorRemainder,eq]

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
