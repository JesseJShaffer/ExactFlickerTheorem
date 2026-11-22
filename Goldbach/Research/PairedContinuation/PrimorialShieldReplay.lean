import Goldbach.Research.PairedContinuation.TwoSourceReplay

/-! A physical starting phase for every midpoint, with a full signed owner count. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos derivedGeneratorFinset
   mem_derivedGeneratorFinset_iff_prime prime_dvd_primorialUpTo_iff IsNextPrimeAboveCutoff)

/-- Multiply the prefix primes absent from the midpoint. -/
def shieldRadius (M z : Nat) : Nat :=
  ((derivedGeneratorFinset z).filter (fun p => Not (Dvd.dvd p M))).prod id

theorem shield_radius_spec (M z : Nat) :
    0 < shieldRadius M z /\ shieldRadius M z <= primorialUpTo z /\
    forall p : Nat, p.Prime -> Dvd.dvd p (primorialUpTo z) ->
      (Dvd.dvd p (shieldRadius M z) <-> Not (Dvd.dvd p M)) := by
  let P := (derivedGeneratorFinset z).filter (fun p => Not (Dvd.dvd p M))
  have facts {p : Nat} (member : Membership.mem P p) : p.Prime /\ Not (Dvd.dvd p M) := by
    have hit := Finset.mem_filter.mp member
    exact And.intro (mem_derivedGeneratorFinset_iff_prime.mp hit.1).2 hit.2
  have cop : (shieldRadius M z).Coprime M := Nat.Coprime.prod_left fun p hp =>
    (facts hp).1.coprime_iff_not_dvd.mpr (facts hp).2
  have divides : Dvd.dvd (shieldRadius M z) (primorialUpTo z) :=
    Finset.prod_dvd_prod_of_subset P (derivedGeneratorFinset z) id (Finset.filter_subset ..)
  refine And.intro (Finset.prod_pos (fun p hp => (facts hp).1.pos))
    (And.intro (Nat.le_of_dvd (primorialUpTo_pos z) divides) ?_)
  intro p pp head
  constructor
  . intro onRadius onM
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      (Exists.intro p (And.intro pp (And.intro onRadius onM)))) cop
  . intro missed
    have member := mem_derivedGeneratorFinset_iff_prime.mpr
      (And.intro ((prime_dvd_primorialUpTo_iff pp).mp head) pp)
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr (And.intro member missed))

private theorem both_clear {M d W : Nat} (bd : d<=M)
    (split : forall p : Nat, p.Prime -> Dvd.dvd p W -> (Dvd.dvd p d <-> Not (Dvd.dvd p M))) :
    (M-d).Coprime W /\ (M+d).Coprime W := by
  have sum := Nat.sub_add_cancel bd
  constructor <;> by_contra bad
  . cases Nat.Prime.not_coprime_iff_dvd.mp bad with
    | intro p h =>
      have side := split p h.1 h.2.2
      have lock := @Nat.dvd_add_right p (M-d) d h.2.1
      rw [sum] at lock
      by_cases m : Dvd.dvd p M
      . exact (side.mp (lock.mp m)) m
      . exact m (lock.mpr (side.mpr m))
  . cases Nat.Prime.not_coprime_iff_dvd.mp bad with
    | intro p h =>
      have side := split p h.1 h.2.2
      by_cases m : Dvd.dvd p M
      . exact (side.mp ((Nat.dvd_add_right m).mp h.2.1)) m
      . exact m ((Nat.dvd_add_left (side.mpr m)).mp h.2.1)

def shieldStart (M z q h : Nat) : Nat :=
  M - (shieldRadius M z + primorialUpTo z * (q*h-1))

def signedDoubleCopies (E x W N q h : Nat) : Finset Nat :=
  (Finset.range N).filter fun j =>
    let a := address x W j
    ownedEither q h (a : Int) /\ ownedEither q h (-((E-a : Nat) : Int))

/-- Every sufficiently deep *prescribed* midpoint has this jointly clear prefix
    strand and this exact double-owner population. Every address is off the diagonal. -/
theorem every_midpoint_shield_replay {M z q h : Nat} (next : IsNextPrimeAboveCutoff z q)
    (afterQ : IsNextPrimeAboveCutoff q h) (fit : h+primorialUpTo z*(q*h) < M) :
    let W := primorialUpTo z
    let x := shieldStart M z q h
    x.Coprime W /\ (2*M-x).Coprime W /\
    (forall j, j < q*h -> M-W*(q*h) <= address x W j /\ h < address x W j /\ address x W j < M) /\
    (signedDoubleCopies (2*M) x W (q*h) q h).card = doubleCount (2*M) q h := by
  let W := primorialUpTo z
  let r := shieldRadius M z
  let d := r+W*(q*h-1)
  let x := shieldStart M z q h
  have radius := shield_radius_spec M z
  have pq : 0 < q*h := Nat.mul_pos next.1.pos afterQ.1.pos
  have step : W*(q*h-1)+W = W*(q*h) := by rw [<- Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pq]
  have depth : d <= W*(q*h) := by dsimp only [d]; linarith [show r<=W from radius.2.1]
  change h+W*(q*h)<M at fit
  have dm : d<=M := by linarith
  have sum : x+d=M := Nat.sub_add_cancel dm
  have clear := both_clear dm (W := W) (by
    intro p pp head
    have turn : Dvd.dvd p (W*(q*h-1)) := head.trans (dvd_mul_right W _)
    exact (Nat.dvd_add_left turn).trans (radius.2.2 p pp head))
  have reflected : 2*M-x = M+d := Nat.sub_eq_of_eq_add (by linarith)
  have span := Nat.sub_add_cancel (show W*(q*h)<=M by linarith)
  have rows (j : Nat) (jr : j < q*h) : M-W*(q*h) <= address x W j /\ h < address x W j /\ address x W j < M := by
    have small := Nat.mul_le_mul_left W (Nat.le_sub_one_of_lt jr)
    have pos := show 0<r from radius.1
    change x+(r+W*(q*h-1))=M at sum
    dsimp only [address]
    have lo : M-W*(q*h) <= x := by linarith only [span,sum,show r+W*(q*h-1)<=W*(q*h) from depth]
    exact And.intro (lo.trans (Nat.le_add_right ..))
      (And.intro ((show h < M-W*(q*h) by linarith only [fit,span]).trans_le (lo.trans (Nat.le_add_right ..)))
        (by linarith only [sum,pos,small]))
  have high : (2*M-x).Coprime W := by rw [reflected]; exact clear.2
  refine And.intro clear.1 (And.intro high (And.intro rows ?_))
  apply successive_primorial_owners next afterQ clear.1 high
  intro j jr
  have row := rows j jr
  have under : address x W j <= 2*M := by linarith [row.2.2]
  have upper : h < 2*M-address x W j := by linarith only [Nat.sub_add_cancel under,row.2.2,row.2.1]
  exact And.intro under (And.intro row.2.1 upper)

/-- In every open square shell longer on one side than the two-source wave,
    the constructed strand and its reflection lie strictly inside that shell. -/
theorem every_fitting_square_shell {s z q h : Nat} (next : IsNextPrimeAboveCutoff z q)
    (afterQ : IsNextPrimeAboveCutoff q h) (fit : primorialUpTo z*(q*h)<s) :
    let M := s*(s+1)
    let W := primorialUpTo z
    let x := shieldStart M z q h
    (forall j, j<q*h -> s^2 < address x W j /\ address x W j < M /\
      M < 2*M-address x W j /\ 2*M-address x W j < (s+1)^2) /\
    (signedDoubleCopies (2*M) x W (q*h) q h).card = doubleCount (2*M) q h := by
  let W := primorialUpTo z
  let M := s*(s+1)
  let x := shieldStart M z q h
  change W*(q*h)<s at fit
  have hp : h <= W*(q*h) := Nat.le_of_dvd (Nat.mul_pos (primorialUpTo_pos z) (Nat.mul_pos next.1.pos afterQ.1.pos))
    ((dvd_mul_left h q).trans (dvd_mul_left (q*h) W))
  have s1 : 1<=s := Nat.zero_lt_of_lt fit
  have square := Nat.mul_le_mul_left s s1
  have wide : h+W*(q*h)<M := by dsimp [M]; nlinarith
  have tally := every_midpoint_shield_replay next afterQ wide
  refine And.intro ?_ tally.2.2.2
  intro j jr
  have row := tally.2.2.1 j jr
  change M-W*(q*h)<=address x W j /\ h<address x W j /\ address x W j<M at row
  have span := Nat.sub_add_cancel (show W*(q*h)<=M by linarith)
  have under := Nat.sub_add_cancel (show address x W j<=2*M by linarith [row.2.2])
  dsimp only [M] at span under row
  exact And.intro (by nlinarith only [span,row.1,fit]) (And.intro row.2.2
    (And.intro (by nlinarith only [under,row.2.2]) (by nlinarith only [under,row.1,span,fit])))

/-- On the 30-clock every square shell from s=2311 onward contains at least
    two distinct off-midpoint double strikes on the explicitly chosen strand. -/
theorem shell_after_2310_double_hits {s : Nat} (fit : 2310 < s) :
    let M := s*(s+1)
    let x := shieldStart M 5 7 11
    (forall j, j<77 -> s^2 < address x 30 j /\ address x 30 j < M /\
      M < 2*M-address x 30 j /\ 2*M-address x 30 j < (s+1)^2) /\
    2 <= (signedDoubleCopies (2*M) x 30 77 7 11).card := by
  have first : IsNextPrimeAboveCutoff 5 7 := by
    refine And.intro (by norm_num) (And.intro (by norm_num) ?_)
    intro m lo hi
    interval_cases m
    norm_num
  have second : IsNextPrimeAboveCutoff 7 11 := by
    refine And.intro (by norm_num) (And.intro (by norm_num) ?_)
    intro m lo hi
    interval_cases m <;> norm_num
  have result := every_fitting_square_shell first second (show primorialUpTo 5*(7*11)<s from fit)
  exact And.intro result.1 ((double_count_floor (by norm_num : 2<=7) (by norm_num : 2<=11)).trans_eq result.2.symm)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay
