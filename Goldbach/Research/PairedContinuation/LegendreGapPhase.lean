import LegendreClosure.LegendreSingleSquareShellCapstone
import PrimePulseGenerator.PrimeKnowledgeRules

/-! Passing from exact gap witnesses to open square shells with the physical square phase. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.PrimePulseGenerator

/-- A consecutive-prime gap cannot cross two successive square boundaries. -/
def SquarePhaseGapBound : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬r.Prime) → q < (p.sqrt+2)^2

theorem legendre_iff_square_phase_gap : LegendreConjectureTarget ↔ SquarePhaseGapBound := by
  constructor
  · intro leg p q _ _ _ adjacent
    obtain ⟨r,low,high,rp⟩ := leg (p.sqrt+1) (Nat.le_add_left 1 p.sqrt)
    have pr := (Nat.lt_succ_sqrt p).trans low
    have qr : q ≤ r := by
      by_contra! h
      exact adjacent r pr h rp
    exact qr.trans_lt (by simpa only [sq, Nat.add_assoc] using high)
  · intro gap s hs
    by_cases base : s=1
    · subst s
      exact ⟨2,by norm_num,by norm_num,Nat.prime_two⟩
    have two : 1*2 ≤ s*s := Nat.mul_le_mul hs (Nat.succ_le_of_lt (lt_of_le_of_ne hs (Ne.symm base)))
    let p := Nat.findGreatest Nat.Prime (s*s)
    have pp : p.Prime := Nat.findGreatest_spec two Nat.prime_two
    have le : p ≤ s*s := Nat.findGreatest_le _
    have pl : p < s*s := lt_of_le_of_ne le (fun e => Nat.not_prime_mul base base (e ▸ pp))
    have floor := Nat.sqrt_lt.mpr pl
    let next := Nat.exists_infinite_primes (p+1)
    let q := Nat.find next
    have hq : p+1 ≤ q ∧ q.Prime := Nat.find_spec next
    have pq : p < q := hq.1
    have adjacent (r : ℕ) (pr : p < r) (rq : r < q) (rp : r.Prime) : False :=
      (Nat.not_lt_of_ge (Nat.find_min' next (show p+1 ≤ r ∧ r.Prime from ⟨pr,rp⟩))) rq
    have lo : s*s < q := by
      by_contra! h
      exact Nat.findGreatest_is_greatest pq h hq.2
    have hi := gap p q pp hq.2 pq adjacent
    have lim : p.sqrt+2 ≤ s+1 := by linarith
    exact ⟨q,lo,hi.trans_le (by simpa only [sq] using Nat.mul_le_mul lim lim),hq.2⟩

/-- The two prime endpoints occupy the same square shell or adjacent square shells. -/
theorem square_phase_gap_iff_shell_advance (p q : ℕ) :
    q < (p.sqrt+2)^2 ↔ q.sqrt ≤ p.sqrt+1 := by
  rw [sq,← Nat.sqrt_lt]
  constructor <;> intro h <;> linarith

/-- The headroom available to a gap decreases by exactly its start offset above the last square. -/
theorem square_phase_gap_iff_headroom {p q : ℕ} (pq : p ≤ q) :
    q < (p.sqrt+2)^2 ↔ q-p+(p-p.sqrt^2) < 4*p.sqrt+4 := by
  have sqle := Nat.sqrt_le p
  have h1 := Nat.sub_add_cancel pq
  have h2 := Nat.sub_add_cancel (show p.sqrt^2 ≤ p by simpa only [sq] using sqle)
  constructor <;> intro h <;> nlinarith

/-- An anchor-complete Stage 2 generator has exactly the same phase test as its true successor. -/
theorem generated_gap_iff_square_phase {primes : List ℕ} {p q : ℕ}
    (pp : p.Prime) (p3 : 3 ≤ p) (qp : q.Prime) (pq : p < q) (bertrand : q < 2*p)
    (adjacent : ∀ r, p < r → r < q → ¬r.Prime)
    (complete : PrimeKnowledgeRules.IsAnchorCompletePrimeList primes p) :
    PrimePulseGeneratorSource.nextPrimeGapNat primes p + (p-p.sqrt^2) < 4*p.sqrt+4 ↔
      q < (p.sqrt+2)^2 := by
  have hn := PrimeKnowledgeRules.nextPrimeNat_eq_next_prime pp p3 qp pq bertrand adjacent complete
  change p+PrimePulseGeneratorSource.nextPrimeGapNat primes p=q at hn
  rw [square_phase_gap_iff_headroom pq.le,← show PrimePulseGeneratorSource.nextPrimeGapNat primes p=q-p by rw [← hn, Nat.add_sub_cancel_left]]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
