import Goldbach.Research.MirroredMUR.Stage23DonorWindow
import Goldbach.Research.MirroredMUR.ShellIndexSlack

/-! Integer consumers of an explicit predecessor-prime window. The prime-gap
record and the large-argument analytic theorem are parameters. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

/-- A finite maximum gap below A and a strict relative gap above A. The
window itself has one prime endpoint, with no assumption on prime pairs. -/
structure PredecessorWindows (A G D : ℕ) : Prop where
  initial : ∀ n, 3 ≤ n → n ≤ A → ∃ p ≤ n, p.Prime ∧ n ≤ p+G
  eventual : ∀ n, A < n → ∃ p ≤ n, p.Prime ∧ D*(n-p) < n

theorem PredecessorWindows.small {A G D n : ℕ} (w : PredecessorWindows A G D)
    (three : 3 ≤ n) (bound : n ≤ A) : n-floorPrime n ≤ G := by
  obtain ⟨p,le,prime,gap⟩ := w.initial n three bound
  have := (floorPrime_spec three).2.2.2 p prime le
  omega

theorem PredecessorWindows.large {A G D n : ℕ} (w : PredecessorWindows A G D)
    (three : 3 ≤ n) (above : A < n) : D*(n-floorPrime n) < n := by
  obtain ⟨p,le,prime,gap⟩ := w.eventual n above
  have best := (floorPrime_spec three).2.2.2 p prime le
  exact (Nat.mul_le_mul_left D (Nat.sub_le_sub_left best n)).trans_lt gap

/-- At a legal P-to-Q step the old anchor is the actual predecessor of E-3. -/
theorem step_anchor_predecessor {P Q s : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s ≤ Q+1) :
    floorPrime (P+2*s) = P := by
  obtain ⟨prime,_,le,best⟩ := floorPrime_spec (n := P+2*s) (by omega)
  refine le_antisymm ?_ (best P hp (by omega))
  by_contra! after
  exact next.2.2 _ after (by omega) prime

/-- Two consecutive applications of the same one-prime window control the
optimal two-prime slack, retaining both small-argument branches. -/
theorem two_predecessor_windows {A G D P Q s : ℕ} (w : PredecessorWindows A G D)
    (hp : P.Prime) (h3 : 3 ≤ P) (next : IsNextPrimeAboveCutoff P Q)
    (stop : P+3+2*s ≤ Q+1) :
    let n := P+2*s
    let c := 3+2*s
    let X := bitmapRemainder P s
    X ≤ c-floorPrime c ∧ (n ≤ A → c ≤ G+3) ∧
      (A < n → D*(c-3) < n) ∧ (c ≤ A → X ≤ G) ∧
      (A < n → A < c → D^2*X < n+3*D) := by
  intro n c X
  have anchor := step_anchor_predecessor hp h3 next stop
  have best : X ≤ c-floorPrime c := (anchor_remainder_bound hp h3 next stop).1
  have n3 : 3 ≤ n := by dsimp [n]; omega
  have c3 : 3 ≤ c := by dsimp [c]; omega
  have offset : n-floorPrime n = c-3 := by dsimp [n,c]; rw [anchor]; omega
  have first (h : A < n) : D*(c-3) < n := offset ▸ w.large n3 h
  refine ⟨best, fun h => ?_,first, fun h => best.trans (w.small c3 h), fun hn hc => ?_⟩
  · have small := w.small n3 h
    omega
  · have second := (Nat.mul_le_mul_left D best).trans_lt (w.large c3 hc)
    have both := Nat.mul_le_mul_left D second.le
    have eq : D*c = D*(c-3)+3*D := by
      calc
        D*c = D*((c-3)+3) := congrArg (D*·) (by omega)
        _ = _ := by ring
    rw [← Nat.mul_assoc, ← sq] at both
    have := first hn
    omega

private def primeLadder (gap last a : ℕ) : List ℕ → Prop
  | [] => last ≤ a+gap
  | b::bs => b.Prime ∧ b ≤ a+gap+1 ∧ primeLadder gap last b bs

private theorem prime_ladder_gap {gap last n : ℕ} (three : 3 ≤ n) (stop : n ≤ last)
    {a : ℕ} (xs : List ℕ) (ladder : primeLadder gap last a xs) (prime : a.Prime)
    (start : a ≤ n) : n-floorPrime n ≤ gap := by
  induction xs generalizing a with
  | nil =>
    change last ≤ a+gap at ladder
    have := (floorPrime_spec three).2.2.2 a prime start
    omega
  | cons b bs ih =>
    obtain ⟨bp,spacing,rest⟩ := ladder
    by_cases next : b ≤ n
    · exact ih rest bp next
    · have := (floorPrime_spec three).2.2.2 a prime start
      omega

/-- The small offset anchors have spacing at most fourteen. At an odd
address the possible integer slack is even. -/
theorem odd_predecessor_through_535 {n : ℕ} (three : 3 ≤ n) (stop : n ≤ 535)
    (odd : n%2=1) : n-floorPrime n ≤ 12 := by
  have gap := prime_ladder_gap (gap := 13) three stop (a := 3)
    [17,31,43,53,67,79,89,103,113,127,139,151,163,173,181,193,199,211,223,233,241,
     251,263,277,283,293,307,317,331,337,349,359,373,383,397,409,421,433,443,457,467,
     479,491,503,509,523] (by norm_num [primeLadder]) Nat.prime_three three
  have fp := floorPrime_spec three
  have parity := fp.1.eq_two_or_odd.resolve_left (by omega : floorPrime n ≠ 2)
  omega

/-- Every shift of every prime step with gap at most 534 has an even
correction in {0,2,4,6,8,10,12}, without an analytic input. -/
theorem bitmap_slack_on_short_steps {P Q s : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s ≤ Q+1) (gap : Q-P ≤ 534) :
    bitmapRemainder P s ≤ 12 := by
  exact (anchor_remainder_bound hp h3 next stop).1.trans
    (odd_predecessor_through_535 (n := 3+2*s) (by omega) (by omega) (by omega))

/-- Ramaré–Saouter, Theorem 3, above the threshold together with the
Young–Potler predecessor record below it. These inputs are explicit. -/
abbrev RamareSaouterWindows := PredecessorWindows 10726905041 381 28314000

/-- Three simultaneous bounds for the native least even slack, with X in
integer addresses and E the original even target. -/
theorem explicit_bitmap_slack {P Q s : ℕ} (w : RamareSaouterWindows)
    (hp : P.Prime) (h3 : 3 ≤ P) (next : IsNextPrimeAboveCutoff P Q)
    (stop : P+3+2*s ≤ Q+1) :
    let E := P+3+2*s
    let X := bitmapRemainder P s
    (E ≤ 15063048003 → X ≤ 12) ∧
      (X ≤ 380 ∨ 801682596000000*X < E+84941997) ∧ 18500000*X < E := by
  intro E X
  have e : E=P+3+2*s := rfl
  have x : X=bitmapRemainder P s := rfl
  have even : X%2=0 := by dsimp [X,bitmapRemainder]; omega
  obtain ⟨best,small,large,initial,twice⟩ := two_predecessor_windows w hp h3 next stop
  change X ≤ (3+2*s)-floorPrime (3+2*s) at best
  norm_num1 at small large initial twice
  have close (limit : E ≤ 15063048003) : X ≤ 12 := by
    have clip : 3+2*s ≤ 535 := by
      by_cases old : P+2*s ≤ 10726905041
      · have := small old
        omega
      · have := large (by omega)
        omega
    exact best.trans (odd_predecessor_through_535 (by omega) clip (by omega))
  have bound : X ≤ 380 ∨ 801682596000000*X < E+84941997 := by
    by_cases medium : 3+2*s ≤ 10726905041
    · have := initial medium
      exact Or.inl (by omega)
    · have far : 10726905041 < P+2*s := by omega
      have := twice far (by omega)
      exact Or.inr (by omega)
  refine ⟨close,bound,?_⟩
  by_cases covered : E ≤ 223093290
  · have zero := (stage23_previous_bitmap hp h3 next stop covered).2
    change X=0 at zero
    omega
  by_cases short : E ≤ 15063048003
  · have := close short
    omega
  rcases bound with smallX | tinyX <;> omega

/-- Ordinary positive prime summands at every even target, including 4. -/
theorem even_pair_with_explicit_slack (w : RamareSaouterWindows) {E : ℕ}
    (low : 4 ≤ E) (even : E%2=0) :
    ∃ a b X : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ X%2=0 ∧ a+b+X=E ∧
      (E ≤ 15063048003 → X ≤ 12) ∧
      (X ≤ 380 ∨ 801682596000000*X < E+84941997) ∧ 18500000*X < E := by
  by_cases four : E=4
  · subst E
    exact ⟨2,2,0,by norm_num⟩
  obtain ⟨P,⟨hp,h3,Q,s,next,rfl,stop⟩,_⟩ :=
    ForwardBitmapStepping.unique_step (show 6 ≤ E by omega) even
  obtain ⟨a,b,pa,pb,order,sum⟩ := (bitmap_remainder_optimal hp h3 next stop).1
  exact ⟨a,b,_,pa,pb,order,by unfold bitmapRemainder; omega,sum,
    explicit_bitmap_slack w hp h3 next stop⟩

/-- The very same single-prime window hits every prescribed square shell
in this range. At the upper cutoff its strict inequality matters. -/
theorem square_shell_from_explicit_windows (w : RamareSaouterWindows) {S : ℕ}
    (low : 191 ≤ S) (high : S ≤ 56627998) :
    ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  let n := shellTop S
  have three : 3 ≤ n := by dsimp [n,shellTop]; nlinarith
  obtain ⟨prime,_,le,_⟩ := floorPrime_spec three
  have top : n=S^2+2*S := by dsimp [n,shellTop]; ring
  refine ⟨_,prime,?_,by nlinarith⟩
  by_cases initial : n ≤ 10726905041
  · have gap := w.small three initial
    omega
  · have gap := w.large three (lt_of_not_ge initial)
    have cap : n ≤ 2*S*28314000 := by
      change S*(S+2) ≤ _
      nlinarith [Nat.mul_le_mul_left S high]
    omega

private def squareOffsets : ℕ → List ℕ → Prop
  | _, [] => True
  | S, h::hs => 0 < h ∧ h ≤ 2*S ∧ (S*S+h).Prime ∧ squareOffsets (S+1) hs

private theorem prime_of_square_offsets (hs : List ℕ) {start S : ℕ}
    (valid : squareOffsets start hs) (lo : start ≤ S) (hi : S < start+hs.length) :
    ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  induction hs generalizing start with
  | nil => simp at hi; omega
  | cons h hs ih =>
    obtain ⟨positive,inside,prime,tail⟩ := valid
    by_cases first : S=start
    · subst S
      exact ⟨_,prime,by nlinarith,by nlinarith⟩
    · exact ih tail (by omega) (by simp only [List.length_cons] at hi; omega)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 3000000 in
/-- The finite initial seeds for the constant-381 predecessor window. Each
offset names its prime, and each primality proof is checked in Lean. -/
theorem initial_square_shells {S : ℕ} (lo : 1 ≤ S) (hi : S ≤ 190) :
    ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  let offsets : List ℕ :=
    [1,1,2,1,4,1,4,3,2,1,6,5,4,1,2,1,4,7,6,1,2,3,12,1,
     6,1,4,3,12,7,6,7,2,7,4,1,4,3,2,1,12,13,12,13,2,13,4,5,
     10,3,8,3,10,1,12,1,2,7,10,7,6,3,20,3,4,1,4,13,22,3,10,5,
     4,1,14,3,10,5,6,21,2,9,10,1,4,15,4,9,6,1,6,3,14,1,4,5,
     4,9,2,7,10,23,4,15,2,3,18,13,6,1,2,3,12,5,4,1,2,7,12,1,
     12,3,2,1,4,1,10,27,8,1,6,7,18,1,4,7,4,7,12,3,8,9,28,7,
     6,1,2,7,28,1,6,13,8,3,4,1,10,3,20,1,10,5,4,7,14,25,4,5,
     10,1,2,3,18,17,6,1,4,3,10,1,10,25,4,1,6,7,12,9,8,7]
  have count : offsets.length = 190 := rfl
  exact prime_of_square_offsets offsets (by norm_num [offsets,squareOffsets]) lo (by omega)

/-- All-index bound for the number of shells to step backwards. The square
cost counts both sides of the factorization of a difference of squares. -/
theorem explicit_backward_shell_slack (w : RamareSaouterWindows) {S : ℕ} (pos : 1 ≤ S) :
    56627999*backwardShellSlack S ≤ S := by
  by_cases early : S ≤ 56627998
  · have witness : ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
      by_cases small : S ≤ 190
      · exact initial_square_shells pos small
      · exact square_shell_from_explicit_windows w (by omega) early
    rw [(zero_shell_slack_iff pos).mpr witness]
    omega
  let n := shellTop S
  let t := (floorPrime n).sqrt
  let d := backwardShellSlack S
  have eq : d+t=S := Nat.sub_add_cancel (last_occupied_square_shell pos).2.1
  have high : 10726905041 < n := by dsimp [n,shellTop]; nlinarith
  have gap := w.large (n := n) (by omega) high
  have cost : d*(S+t+2) ≤ n-floorPrime n := shell_slack_cost pos
  have total := (Nat.mul_le_mul_left 28314000 cost).trans_lt gap
  have coarse : 28314000*d < S := by
    apply Nat.lt_of_mul_lt_mul_right (a := S+2)
    calc
      28314000*d*(S+2) ≤ 28314000*(d*(S+t+2)) := by rw [Nat.mul_assoc]; gcongr; omega
      _ < S*(S+2) := total
  have weight : 56627999*(S+1) ≤ 28314000*(S+t+2) := by omega
  have strict : 56627999*d < S+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := S+1)
    calc
      56627999*d*(S+1) = d*(56627999*(S+1)) := by ring
      _ ≤ d*(28314000*(S+t+2)) := Nat.mul_le_mul_left d weight
      _ = 28314000*(d*(S+t+2)) := by ring
      _ < n := total
      _ ≤ (S+1)*(S+1) := by dsimp [n,shellTop]; nlinarith
  exact Nat.le_of_lt_succ strict

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
