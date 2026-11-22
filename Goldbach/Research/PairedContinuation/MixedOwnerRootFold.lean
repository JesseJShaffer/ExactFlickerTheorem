import Goldbach.Research.PairedContinuation.LegendreBisectionOverlap

/-! Mixed first owners on a physical fold, using two smaller prime-pair frames. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MixedOwnerRootFold

open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)

/-- A factor product u*v meeting the width test can be reconstructed by checking
    the integer square root and its successor for the first divisor. -/
theorem two_root_candidates {m n K w u v : Nat} (uw : 1 <= u) (width : w < n)
    (divisors : u*v = K) (left : m*v <= n*u+w) (right : n*u <= m*v+w) :
    let g := (m*K/n).sqrt
    u = g \/ u = g+1 := by
  have pos : 0 < n := Nat.zero_lt_of_lt width
  have pred := Nat.sub_add_cancel uw
  have step : n*(u-1) + n = n*u := by rw [<- Nat.mul_succ, Nat.succ_eq_add_one, pred]
  have lo : n*(u-1) <= m*v := by linarith
  have hi : m*v < n*(u+1) := by rw [Nat.mul_succ]; linarith
  have below : (u-1)^2 <= m*K/n := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have a := Nat.mul_le_mul_left (n*(u-1)) (Nat.sub_le u 1)
    have b := Nat.mul_le_mul_right u lo
    rw [<- divisors]
    nlinarith only [a,b]
  have above : m*K/n < (u+1)^2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have a := Nat.mul_lt_mul_of_pos_right hi uw
    have b := Nat.mul_le_mul_left (n*(u+1)) (Nat.le_succ u)
    rw [<- divisors]
    nlinarith only [a,b]
  have floor := Nat.le_sqrt'.mpr below
  have ceiling := Nat.sqrt_lt'.mpr above
  dsimp only
  cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ceiling) with
  | inl eq => exact Or.inl eq.symm
  | inr less => exact Or.inr (by linarith)

/-- Within a common shell the two tests yield at most one divisor pair per frame pair. -/
theorem unique_divisors_in_wing {m n K w u v u' v' : Nat} (separated : 2*w < m+n)
    (hu : 0 < u) (hv : 0 < v) (hv' : 0 < v')
    (product : u*v = K) (product' : u'*v' = K)
    (left : m*v <= n*u+w) (right : n*u <= m*v+w)
    (left' : m*v' <= n*u'+w) (right' : n*u' <= m*v'+w) :
    u = u' /\ v = v' := by
  have exclude {i j k l : Nat} (jpos : 0 < j) (equal : i*j = k*l)
      (first : m*j <= n*i+w) (second : n*k <= m*l+w) : Not (i < k) := by
    intro rises
    have falls : l < j := by
      by_contra! up
      have le := Nat.mul_le_mul_left k up
      have lt := Nat.mul_lt_mul_of_pos_right rises jpos
      linarith
    have a := Nat.mul_le_mul_left m (Nat.succ_le_of_lt falls)
    have b := Nat.mul_le_mul_left n (Nat.succ_le_of_lt rises)
    rw [Nat.mul_succ] at a b
    linarith
  have equal := product.trans product'.symm
  have same := le_antisymm (le_of_not_gt (exclude hv' equal.symm left' right))
    (le_of_not_gt (exclude hv equal left right'))
  exact And.intro same (Nat.eq_of_mul_eq_mul_left hu (by rwa [<- same] at equal))

/-- Cross two actual FTDM winners on 2m and 2n. The resulting semiprimes have
    their certified LPFs and charge one off-diagonal radius at the specified target. -/
theorem mixed_credit_from_frames {A m n u v M : Nat} (hA : 0 < A)
    (hu : u <= m) (hv : v <= n) (first : Membership.mem (frameWinners A (2*m)) (m-u))
    (second : Membership.mem (frameWinners A (2*n)) (n-v)) (ordered : m+u <= n-v)
    (target : m*n = M+u*v) (C : Finset Nat)
    (row : Membership.mem C (min ((m-u)*(n+v)) ((m+u)*(n-v))))
    (off : Ne ((m-u)*(n+v)) ((m+u)*(n-v))) :
    let x := (m-u)*(n+v)
    let y := (m+u)*(n-v)
    x+y = 2*M /\ x.minFac = m-u /\ y.minFac = m+u /\
      Membership.mem (ShellFactorGeometry.pairedLoss M C) (min x y) := by
  have subM := Nat.sub_add_cancel hu
  have subN := Nat.sub_add_cancel hv
  have f := (mem_frameWinners hA).mp first
  have g := (mem_frameWinners hA).mp second
  have upperM : 2*m-(m-u) = m+u := Nat.sub_eq_of_eq_add (by linarith)
  have upperN : 2*n-(n-v) = n+v := Nat.sub_eq_of_eq_add (by linarith)
  rw [upperM] at f
  rw [upperN] at g
  let x := (m-u)*(n+v)
  let y := (m+u)*(n-v)
  have sum : x+y=2*M := by
    dsimp only [x,y]
    nlinarith only [target, congrArg (fun a => a*(n+v)) subM, congrArg (fun b => (m+u)*b) subN]
  have lowX : x.minFac = m-u := (minFac_and_gpfOf_semiprime f.2.1 g.2.2 (by linarith)).1
  have lowY : y.minFac = m+u := (minFac_and_gpfOf_semiprime f.2.2 g.2.1 ordered).1
  have npX : Not (Nat.Prime x) := Nat.not_prime_mul f.2.1.ne_one g.2.2.ne_one
  have npY : Not (Nat.Prime y) := Nat.not_prime_mul f.2.2.ne_one g.2.1.ne_one
  refine And.intro sum (And.intro lowX (And.intro lowY ?_))
  change Membership.mem (ShellFactorGeometry.pairedLoss M C) (min x y)
  change Ne x y at off
  change Membership.mem C (min x y) at row
  simp only [ShellFactorGeometry.pairedLoss, lowerCharges, upperCharges, Finset.mem_erase,
    Finset.mem_inter, Finset.mem_filter, row, true_and]
  rcases le_total x y with lo | hi
  . rw [min_eq_left lo, Nat.sub_eq_of_eq_add (show 2*M = y+x by linarith)]
    exact And.intro (by intro h; exact off (by linarith)) (And.intro npX npY)
  . rw [min_eq_right hi, Nat.sub_eq_of_eq_add sum.symm]
    exact And.intro (by intro h; exact off (by linarith)) (And.intro npY npX)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MixedOwnerRootFold
