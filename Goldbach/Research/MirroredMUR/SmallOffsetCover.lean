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
    rw [← eq] at top
    exact Nat.sub_le_iff_le_add'.mpr (top.trans (Nat.add_le_add_right le (2 * h)))
  | cons q qs ih =>
    obtain ⟨lt,gap,pq,tail⟩ := links
    by_cases near : n≤p+2*h
    · have le := (floorPrime_spec (p3.trans pn)).2.2.2 p pp pn
      exact Nat.sub_le_iff_le_add'.mpr (near.trans (Nat.add_le_add_right le (2 * h)))
    · have po := pp.eq_two_or_odd.resolve_left (((by norm_num : 2 < 3).trans_le p3).ne')
      have hgt : p + 2 * h < n := Nat.lt_of_not_ge near
      have hne : p + 2 * h + 1 ≠ n := by
        intro heq
        have hmod : (p + 2 * h + 1) % 2 = 0 := by
          rw [Nat.add_mod (p + 2 * h) 1 2, Nat.add_mod p (2 * h) 2, po,
            Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 h)]
        rw [heq, odd] at hmod
        exact Nat.zero_ne_one hmod.symm
      exact ih tail pq (p3.trans lt.le)
        (gap.trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hgt) hne)))

/-- A finite list of small prime certificates supplies the whole offset band.
The incoming anchor and its successor are unrestricted in size. -/
theorem twelve_units_through_535 {n : ℕ} (lo : 3≤n) (hi : n≤535) (odd : n%2=1) :
    n-floorPrime n≤12 := by
  apply primeLinks_supply (h := 6) (p := 3) (last := 523) (qs :=
    [17,31,43,53,67,79,89,103,113,127,139,151,163,173,181,193,199,211,223,233,241,
     251,263,277,283,293,307,317,331,337,349,359,373,383,397,409,421,433,443,457,
     467,479,491,503,509,523]) _ Nat.prime_three le_rfl lo odd (hi.trans (by norm_num : 535 ≤ 523 + 2 * 6))
  norm_num [primeLinks]

theorem bitmap_twelve_of_short_offset {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) (short : oddSlot s≤535) :
    bitmapRemainder P s≤12 :=
  (anchor_remainder_bound hp h3 next stop).1.trans
    (twelve_units_through_535
      (by unfold oddSlot; exact Nat.le_add_right 3 (2 * s))
      short
      (by
        unfold oddSlot
        rw [Nat.add_mod 3 (2 * s) 2, Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 s)]))

theorem bitmap_twelve_of_short_gap {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) (gap : Q-P≤534) :
    bitmapRemainder P s≤12 :=
  bitmap_twelve_of_short_offset hp h3 next stop (by
    unfold oddSlot
    have hQ : Q ≤ P + 534 := Nat.sub_le_iff_le_add'.mp gap
    have h1 : P + (3 + 2 * s) ≤ P + 535 := by
      calc P + (3 + 2 * s) = P + 3 + 2 * s := (Nat.add_assoc P 3 (2 * s)).symm
        _ ≤ Q + 1 := stop
        _ ≤ P + 534 + 1 := Nat.add_le_add_right hQ 1
        _ = P + 535 := Nat.add_assoc P 534 1
    exact Nat.le_of_add_le_add_left h1)

/-- At the next odd offset 523 is the best companion for the donor P itself. -/
theorem anchor_at_537 (P : ℕ) : donorRemainder (P+537) P=14 := by
  obtain ⟨pp,_,top,largest⟩ := floorPrime_spec (by norm_num : 3≤537)
  have le := largest 523 (by norm_num) (by norm_num)
  have eq : floorPrime 537=523 := by
    by_contra! ne
    generalize floorPrime 537 = p at pp top le ne
    interval_cases p <;> norm_num at *
  simp [donorRemainder,eq]

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
