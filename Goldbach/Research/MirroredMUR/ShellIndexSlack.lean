import Goldbach.Research.MirroredMUR.ProportionalSlack
import Goldbach.Research.MirroredMUR.ShellFTDMReadout

/-! Integer displacement to the last occupied open square shell. The
predecessor prime is taken at the upper end of the prescribed shell. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

/-- Last physical integer strictly below the next square. -/
def shellTop (S : ℕ) : ℕ := S*(S+2)

def backwardShellSlack (S : ℕ) : ℕ := S - (floorPrime (shellTop S)).sqrt

private theorem shell_top_succ (S : ℕ) : shellTop S + 1 = (S+1)^2 := by
  unfold shellTop
  ring

private theorem shell_top_three {S : ℕ} (pos : 1 ≤ S) : 3 ≤ shellTop S :=
  Nat.mul_le_mul pos (Nat.add_le_add_right pos 2 : 3 ≤ S+2)

/-- The predecessor lies strictly in this shell, whose index is maximal
among all occupied indices up to S. This includes the first shell. -/
theorem last_occupied_square_shell {S : ℕ} (pos : 1 ≤ S) :
    let p := floorPrime (shellTop S)
    p.Prime ∧ p.sqrt ≤ S ∧ p.sqrt^2 < p ∧ p < (p.sqrt+1)^2 ∧
      ∀ t ≤ S, (∃ r, r.Prime ∧ t^2 < r ∧ r < (t+1)^2) → t ≤ p.sqrt := by
  let p := floorPrime (shellTop S)
  obtain ⟨prime, three, top, greatest⟩ := floorPrime_spec (shell_top_three pos)
  have pl : p < (S+1)*(S+1) := by
    have limit := shell_top_succ S
    rw [sq] at limit
    rw [← limit]
    exact Nat.lt_succ_of_le top
  have lower : p.sqrt^2 < p := by
    have le : p.sqrt^2 ≤ p := by simpa [sq] using Nat.sqrt_le p
    apply lt_of_le_of_ne le
    intro exactSquare
    rw [sq] at exactSquare
    have notOne : p.sqrt ≠ 1 := by
      intro eq
      rw [eq, one_mul] at exactSquare
      change 3 ≤ p at three
      rw [← exactSquare] at three
      exact Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ three)
    exact Nat.not_prime_mul notOne notOne ((congrArg Nat.Prime exactSquare).mpr prime)
  refine ⟨prime, Nat.le_of_lt_succ (Nat.sqrt_lt.mpr pl), lower, Nat.lt_succ_sqrt' p, ?_⟩
  rintro t ht ⟨r, rp, lowerR, upperR⟩
  have limit : (t+1)^2 ≤ shellTop S+1 := by
    rw [shell_top_succ, sq, sq]
    exact Nat.mul_le_mul (Nat.add_le_add_right ht 1) (Nat.add_le_add_right ht 1)
  have rp_le : r ≤ p := greatest r rp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le upperR limit))
  exact Nat.le_sqrt.mpr (by simpa only [sq] using lowerR.le.trans rp_le)

/-- Zero backward slack is equivalent to Legendre at the prescribed index. -/
theorem zero_shell_slack_iff {S : ℕ} (pos : 1 ≤ S) :
    backwardShellSlack S = 0 ↔ ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  obtain ⟨prime, earlier, lo, hi, latest⟩ := last_occupied_square_shell pos
  unfold backwardShellSlack
  constructor
  · intro zero
    have eq : (floorPrime (shellTop S)).sqrt = S :=
      le_antisymm earlier (Nat.sub_eq_zero_iff_le.mp zero)
    rw [eq] at lo hi
    exact ⟨_, prime, lo, hi⟩
  · intro win
    exact Nat.sub_eq_zero_of_le (latest S le_rfl win)

/-- An empty next shell advances the integer slack by exactly one.
An occupied next shell resets it by `zero_shell_slack_iff`. -/
theorem shell_slack_step_of_empty {S : ℕ} (pos : 1 ≤ S)
    (empty : ¬ ∃ p, p.Prime ∧ (S+1)^2 < p ∧ p < (S+1+1)^2) :
    backwardShellSlack (S+1) = backwardShellSlack S + 1 := by
  obtain ⟨oldPrime, oldLe, oldLo, oldHi, oldMax⟩ := last_occupied_square_shell pos
  obtain ⟨newPrime, newLe, newLo, newHi, newMax⟩ :=
    last_occupied_square_shell (S := S+1) (pos.trans (Nat.le_succ S))
  have strict : (floorPrime (shellTop (S+1))).sqrt ≤ S := by
    by_contra! after
    have eq : (floorPrime (shellTop (S+1))).sqrt = S+1 :=
      le_antisymm newLe (Nat.succ_le_of_lt after)
    rw [eq] at newLo newHi
    exact empty ⟨_, newPrime, newLo, newHi⟩
  have upper := oldMax _ strict ⟨_, newPrime, newLo, newHi⟩
  have lower := newMax _ (oldLe.trans (Nat.le_succ S)) ⟨_, oldPrime, oldLo, oldHi⟩
  unfold backwardShellSlack
  rw [le_antisymm upper lower]
  exact Nat.sub_add_comm oldLe

/-- The slack at the end of any consecutive empty run is at least its length. -/
theorem empty_run_le_shell_slack {first S : ℕ} (pos : 1 ≤ S) (start : first ≤ S)
    (empty : ∀ t, first ≤ t → t ≤ S → ¬ ∃ p, p.Prime ∧ t^2 < p ∧ p < (t+1)^2) :
    S-first+1 ≤ backwardShellSlack S := by
  obtain ⟨prime, earlier, lo, hi, _⟩ := last_occupied_square_shell pos
  have before : (floorPrime (shellTop S)).sqrt < first := by
    by_contra! inside
    exact empty _ inside earlier ⟨_, prime, lo, hi⟩
  unfold backwardShellSlack
  exact Nat.le_sub_of_add_le (calc
    S - first + 1 + (floorPrime (shellTop S)).sqrt
      = S - first + ((floorPrime (shellTop S)).sqrt + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1]
    _ ≤ S - first + first := Nat.add_le_add_left (Nat.succ_le_of_lt before) _
    _ = S := Nat.sub_add_cancel start)

/-- Crossing d whole shell boundaries consumes at least d*(S+t+2) units
of physical predecessor gap, where t is the last occupied shell index. -/
theorem shell_slack_cost {S : ℕ} (pos : 1 ≤ S) :
    backwardShellSlack S * (S+(floorPrime (shellTop S)).sqrt+2) ≤
      shellTop S-floorPrime (shellTop S) := by
  let p := floorPrime (shellTop S)
  let t := p.sqrt
  let d := backwardShellSlack S
  have previous := last_occupied_square_shell pos
  have add : d+t=S := Nat.sub_add_cancel previous.2.1
  have upper : p < (t+1)^2 := previous.2.2.2.1
  have eq : (t+1)^2 + d*(S+t+2) = shellTop S+1 := by
    rw [shell_top_succ, ← add]
    ring
  change d*(S+t+2) ≤ shellTop S-p
  exact Nat.le_sub_of_add_le (Nat.le_of_succ_le_succ (calc
    d*(S+t+2)+p+1 = (p+1)+d*(S+t+2) := by ring
    _ ≤ (t+1)^2+d*(S+t+2) := Nat.add_le_add_right (Nat.succ_le_of_lt upper) _
    _ = shellTop S+1 := eq))

/-- Integer form of the short-interval transfer. At any endpoint B where
the predecessor gap satisfies g^40 ≤ B^21, the shell slack satisfies d^20 < S. -/
theorem shell_slack_twentieth_power {S : ℕ} (pos : 1 ≤ S)
    (gap : (shellTop S-floorPrime (shellTop S))^40 ≤ (shellTop S)^21) :
    (backwardShellSlack S)^20 < S := by
  let d := backwardShellSlack S
  have cost : d*(S+2) ≤ shellTop S-floorPrime (shellTop S) :=
    (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.le_add_right S (floorPrime (shellTop S)).sqrt) 2)).trans
      (shell_slack_cost pos)
  by_contra! large
  change S ≤ d^20 at large
  have square : S^2 ≤ d^40 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left large 2
  have grow : S^19 < (S+2)^19 := by
    gcongr
    exact Nat.lt_add_of_pos_right Nat.zero_lt_two
  have strict : (shellTop S)^21 < (shellTop S)^21 := calc
    (shellTop S)^21 = (S^2 * S^19)*(S+2)^21 := by rw [shellTop, mul_pow, ← pow_add]
    _ < (S^2 * (S+2)^19)*(S+2)^21 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left grow (by positivity)) (by positivity)
    _ ≤ (d^40 * (S+2)^19)*(S+2)^21 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ square)
    _ = (d*(S+2))^40 := by rw [mul_pow, mul_assoc, ← pow_add]
    _ ≤ (shellTop S-floorPrime (shellTop S))^40 := Nat.pow_le_pow_left cost 40
    _ ≤ (shellTop S)^21 := gap
  exact (lt_irrefl _) strict

/-- A prime returned by the displacement has FTDM amplitude one in its
own open shell for every compatible head wheel and cube cutoff. -/
theorem last_shell_prime_has_unit_amplitude {S ws z : ℕ} (pos : 1 ≤ S)
    (below : z ≤ (floorPrime (shellTop S)).sqrt)
    (cube : shellTop (floorPrime (shellTop S)).sqrt < (z+1)^3)
    (headFits : ∀ q, q.Prime → q ∣ ws → q ≤ z) :
    shellPrimeAmplitude z (floorPrime (shellTop S)).sqrt (floorPrime (shellTop S)) = 1 := by
  classical
  let p := floorPrime (shellTop S)
  let t := p.sqrt
  obtain ⟨prime, _, lo, hi, _⟩ := last_occupied_square_shell pos
  have lower : t^2 < p := lo
  have upper : p ≤ shellTop t := by
    have hlt : p < shellTop t + 1 := by
      rw [shell_top_succ]
      exact hi
    exact Nat.le_of_lt_succ hlt
  have shell : SingleSquareShell t (t^2+1) (shellTop t) :=
    ⟨Nat.lt_succ_self _, (Nat.succ_le_of_lt lower).trans upper,
      by rw [← shell_top_succ t]; exact Nat.lt_succ_self _⟩
  have free (q : ℕ) (qp : q.Prime) (small : q ≤ z) : ¬q ∣ p := by
    intro divides
    have same : q = p := (Nat.prime_dvd_prime_iff_eq qp prime).mp divides
    have less : t < p := Nat.sqrt_lt_self prime.one_lt
    change z ≤ t at below
    exact ((small.trans below).trans_lt less).ne same
  have live : p ∈ bp1RoughSurvivors ws z (t^2+1) (shellTop t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower, upper⟩, prime.two_le,
      Nat.coprime_of_dvd (fun q qp hit hw => free q qp (headFits q qp hw) hit), free⟩
  exact (shell_amplitude_at shell cube live).trans (ite_eq_left prime)

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
