module

public import PrimePulseGenerator.SquareOnsetWaveSumBridge
public import ExactSpecies.SignedPvenDefinitions
public import Operations.OMC.SignedPvenFTDMBridge
public import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow

@[expose] public section

attribute [local instance 10] Classical.propDecidable

open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge
  (diff_sq_eq_endpoints_add_two_mul_interiorGapSum_step)
open ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions
  (inSignedPvenComp)
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (SingleSquareShell bp1RoughSurvivors)

/-- Exact Linear Wave-Step Width of the Legendre Bracket (`#131` Stage-2 Weld):
    `(n + 1)^2 = n^2 + (2n + 1)`, yielding `2n - 1` strictly interior candidates in `(n^2, (n + 1)^2)`. -/
theorem legendre_bracket_sq_step_eq_two_n_add_one (n : Nat) :
    (n + 1) * (n + 1) = n * n + (2 * n + 1) := by
  have h_step := (diff_sq_eq_endpoints_add_two_mul_interiorGapSum_step n 0).1
  have h_le : n * n <= (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have h_sub := Nat.sub_add_cancel h_le
  have h_gap0 : Topologies.PureBaseN.interiorGapSum n (n + 1) = 0 := by
    unfold Topologies.PureBaseN.interiorGapSum
    rw [Nat.sub_self]
    rfl
  rw [h_gap0, Nat.mul_zero, Nat.add_zero] at h_step
  linarith

/-- Total Square Extinction Inside Every Open Legendre Window `(n^2, (n + 1)^2)`:
    Zero `SQ-A` prime squares and zero composite `PS_SQ` squares exist strictly between
    `n^2` and `(n + 1)^2`. -/
theorem legendre_open_window_zero_squares (n T : Nat) :
    Not (n * n < T * T /\ T * T < (n + 1) * (n + 1)) := by
  intro h_both
  by_cases h_le : T <= n
  . have h_sq_le : T * T <= n * n := Nat.mul_le_mul h_le h_le
    exact not_lt_of_ge h_sq_le h_both.1
  . have h_gt : n < T := lt_of_not_ge h_le
    have h_succ_le : n + 1 <= T := Nat.succ_le_of_lt h_gt
    have h_sq_ge : (n + 1) * (n + 1) <= T * T := Nat.mul_le_mul h_succ_le h_succ_le
    exact not_lt_of_ge h_sq_ge h_both.2

/-- Strict P-ven Owner Horizon & Asymmetric Cofactor Law on `(n^2, (n + 1)^2)`:
    Every composite `m` in `(n^2, (n + 1)^2)` has prime first-owner `d = m.minFac <= n`,
    strictly larger cofactor `d < m / d` (zero diagonal `d^2` hits), and signed P-ven
    membership `inSignedPvenComp d (m : Int)`. -/
theorem legendre_composite_owned_by_pven_le_n {n m : Nat}
    (h_lo : n * n < m) (h_hi : m < (n + 1) * (n + 1)) (h_comp : Not (Nat.Prime m)) :
    Nat.Prime m.minFac /\ m.minFac <= n /\ m.minFac < m / m.minFac /\
    inSignedPvenComp m.minFac (m : Int) := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le (n * n)) h_lo
  have hm_ne1 : Ne m 1 := by
    intro hm1
    rw [hm1] at h_lo h_hi
    have hn0 : n = 0 := by
      by_cases hn_pos : 0 < n
      . have hn1 : 1 <= n := Nat.succ_le_of_lt hn_pos
        have h1_le : 1 <= n * n := Nat.mul_le_mul hn1 hn1
        exact False.elim (not_lt_of_ge h1_le h_lo)
      . exact Nat.eq_zero_of_not_pos hn_pos
    rw [hn0] at h_hi
    exact lt_irrefl 1 h_hi
  have hd_prime : Nat.Prime m.minFac := Nat.minFac_prime hm_ne1
  have hd_sq_le : m.minFac * m.minFac <= m := by simpa [sq] using Nat.minFac_sq_le_self hm_pos h_comp
  have hd_sq_lt : m.minFac * m.minFac < (n + 1) * (n + 1) := lt_of_le_of_lt hd_sq_le h_hi
  have hd_le_n : m.minFac <= n := by
    by_cases h_ge : n + 1 <= m.minFac
    . exact False.elim (not_lt_of_ge (Nat.mul_le_mul h_ge h_ge) hd_sq_lt)
    . exact Nat.lt_succ_iff.mp (lt_of_not_ge h_ge)
  have h_fac : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hd_lt_cof : m.minFac < m / m.minFac := by
    by_cases hc_le : m / m.minFac <= m.minFac
    . have hm_le_sq : m <= m.minFac * m.minFac :=
        calc
          m = m.minFac * (m / m.minFac) := h_fac.symm
          _ <= m.minFac * m.minFac := Nat.mul_le_mul_left m.minFac hc_le
      have hm_eq_sq : m = m.minFac * m.minFac := le_antisymm hm_le_sq hd_sq_le
      rw [hm_eq_sq] at h_lo h_hi
      exact False.elim (legendre_open_window_zero_squares n m.minFac (And.intro h_lo h_hi))
    . exact lt_of_not_ge hc_le
  have hd_lt_m : m.minFac < m := by
    calc
      m.minFac = m.minFac * 1 := (Nat.mul_one m.minFac).symm
      _ < m.minFac * (m / m.minFac) :=
        Nat.mul_lt_mul_of_pos_left (lt_trans hd_prime.one_lt hd_lt_cof) hd_prime.pos
      _ = m := h_fac
  have hin_pven : inSignedPvenComp m.minFac (m : Int) := by
    unfold inSignedPvenComp
    rw [Int.natAbs_natCast]
    exact And.intro hd_lt_m rfl
  exact And.intro hd_prime (And.intro hd_le_n (And.intro hd_lt_cof hin_pven))

/-- Stage-11 `#128` Single-Square-Shell Signed P-ven Weld:
    Every `BP_1` rough survivor `m` inside a `SingleSquareShell S A B` is EITHER prime
    OR a strictly distinct-factor signed P-ven composite owned by a `BP_2` prime `z3 < d <= S`. -/
theorem legendre_shell_bp1_survivor_prime_or_bp2_distinct_pven
    {W_s z3 S A B m : Nat}
    (hShell : SingleSquareShell S A B)
    (hm : Membership.mem (bp1RoughSurvivors W_s z3 A B) m) :
    Nat.Prime m \/
    (Nat.Prime m.minFac /\ z3 < m.minFac /\ m.minFac <= S /\
      m.minFac < m / m.minFac /\ inSignedPvenComp m.minFac (m : Int)) := by
  by_cases hp : Nat.Prime m
  . exact Or.inl hp
  . right
    unfold bp1RoughSurvivors at hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have h_lo : S * S < m := by
      have hS2 : S * S < A := by simpa [sq] using hShell.1
      exact lt_of_lt_of_le hS2 hm.1.1
    have h_hi : m < (S + 1) * (S + 1) := by
      have hS2' : B < (S + 1) * (S + 1) := by simpa [sq] using hShell.2.2
      exact lt_of_le_of_lt hm.1.2 hS2'
    have h_own := legendre_composite_owned_by_pven_le_n h_lo h_hi hp
    have hd_pr := h_own.1
    have hd_le_S := h_own.2.1
    have hd_lt_cof := h_own.2.2.1
    have hin_pven := h_own.2.2.2
    have hz3_lt : z3 < m.minFac := by
      by_cases hle : m.minFac <= z3
      . exact False.elim (hm.2.2.2 m.minFac hd_pr hle (Nat.minFac_dvd m))
      . exact lt_of_not_ge hle
    exact And.intro hd_pr (And.intro hz3_lt (And.intro hd_le_S (And.intro hd_lt_cof hin_pven)))

end

#print axioms legendre_bracket_sq_step_eq_two_n_add_one
#print axioms legendre_open_window_zero_squares
#print axioms legendre_composite_owned_by_pven_le_n
#print axioms legendre_shell_bp1_survivor_prime_or_bp2_distinct_pven

end ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow
