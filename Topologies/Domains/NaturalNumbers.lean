module

public import Mathlib.Topology.Order
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.Domains.NaturalNumbers

@[expose] public section

/-- Extensible typed 5UP Procession interface `P_α : Index → State` (`5UP Registry` §7). -/
abbrev ProcessionMap (Index State : Type) : Type := Index → State

/-- Shared cardinal baseplate `X = N` (`UnionSets` alignment carrier over `[lo, hi]`). -/
structure UnionSetBaseplate where
  carrier : Finset ℕ

/-- Branch-free `ℕ` minimum (`GUARD-31`) and maximum. -/
def natMin (a b : ℕ) : ℕ := a - (a - b)
def natMax (a b : ℕ) : ℕ := a + (b - a)

/-- Structural-recursion base-2 integer logarithm `⌊log_2 n⌋` (`0` for `n ≤ 1`) for exact dyadic shells. -/
def ilog2ExecAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 2 ≤ n then 1 + ilog2ExecAux fuel (n / 2) else 0

def ilog2Exec (n : ℕ) : ℕ := ilog2ExecAux n n

/-- $O(\log n)$ binary-halving integer square root `⌊√n⌋` (`GUARD-40`, `Step256a` pattern, reducible by `rfl` without recursion depth blowup). -/
def isqrtLoop (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    cond (Nat.ble hi lo) lo
      (let mid := (lo + hi + 1) / 2
       cond (Nat.ble (mid * mid) n)
         (isqrtLoop n mid hi fuel)
         (isqrtLoop n lo (mid - 1) fuel))

def isqrtExec (n : ℕ) : ℕ :=
  cond (Nat.ble n 1) n (isqrtLoop n 1 n (ilog2Exec n + 2))

/-- Linear structural-recursion interval sum `∑_{m = a}^{a + len - 1} f m` (`GUARD-33`). -/
def sumFromTo (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => sumFromTo f a len + f (a + len)

/-- Strictly positive natural carrier `{n : ℕ | 1 ≤ n}` and discrete clopen fiber chart. -/
def NatPosSet : Set ℕ := {n : ℕ | 1 ≤ n}

structure DiscreteFiberChart where
  memBool : ℕ → Bool
  carrier : Set ℕ := {n : ℕ | memBool n = true}

theorem natMin_le_left (a b : ℕ) : natMin a b ≤ a :=
  Nat.sub_le a (a - b)

theorem natMin_le_right (a b : ℕ) : natMin a b ≤ b := by
  rcases le_total a b with hab | hba
  · rw [natMin, Nat.sub_eq_zero_of_le hab, Nat.sub_zero]
    exact hab
  · rw [natMin, Nat.sub_sub_self hba]

theorem le_natMin_iff {c a b : ℕ} : c ≤ natMin a b ↔ c ≤ a ∧ c ≤ b := by
  constructor
  · exact fun h => ⟨h.trans (natMin_le_left a b), h.trans (natMin_le_right a b)⟩
  · rintro ⟨hca, hcb⟩
    rcases le_total a b with hab | hba
    · rw [natMin, Nat.sub_eq_zero_of_le hab, Nat.sub_zero]
      exact hca
    · rw [natMin, Nat.sub_sub_self hba]
      exact hcb

theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, natMin, Nat.sub_eq_zero_of_le hab, Nat.sub_zero]
  · rw [min_eq_right hba, natMin, Nat.sub_sub_self hba]

private theorem ble_true_iff_nat {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

private theorem ble_false_iff_nat {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ble_true_iff_nat]
  exact ⟨Nat.lt_of_not_ge, Nat.not_le_of_gt⟩

private theorem ilog2ExecAux_spec {fuel n : ℕ} (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    2 ^ ilog2ExecAux fuel n ≤ n ∧ n < 2 ^ (ilog2ExecAux fuel n + 1) := by
  induction fuel generalizing n with
  | zero => linarith
  | succ fuel ih =>
    unfold ilog2ExecAux
    by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceIte]
      have hdiv_mod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have hmod_le : n % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num))
      have hm1 : 1 ≤ n / 2 := Nat.div_pos h2 (by norm_num)
      have hm_fuel : n / 2 ≤ fuel := by
        have h2q : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        linarith
      obtain ⟨hlo, hhi⟩ := ih hm1 hm_fuel
      have hhi_le : n / 2 + 1 ≤ 2 ^ (ilog2ExecAux fuel (n / 2) + 1) := Nat.succ_le_of_lt hhi
      have h2lo : 2 * 2 ^ ilog2ExecAux fuel (n / 2) ≤ n :=
        (Nat.mul_le_mul_left 2 hlo).trans (Nat.mul_div_le n 2)
      have h2hi : n + 1 ≤ 2 * 2 ^ (ilog2ExecAux fuel (n / 2) + 1) := by
        have hmul : 2 * (n / 2 + 1) ≤ 2 * 2 ^ (ilog2ExecAux fuel (n / 2) + 1) :=
          Nat.mul_le_mul_left 2 hhi_le
        linarith
      have hp1 : 2 ^ (1 + ilog2ExecAux fuel (n / 2)) = 2 * 2 ^ ilog2ExecAux fuel (n / 2) := by
        ring
      have hp2 :
          2 ^ (1 + ilog2ExecAux fuel (n / 2) + 1) =
            2 * 2 ^ (ilog2ExecAux fuel (n / 2) + 1) := by
        ring
      rw [hp1, hp2]
      exact ⟨h2lo, Nat.lt_of_succ_le h2hi⟩
    · simp only [h2, ↓reduceIte]
      have hn_lt2 : n ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h2)
      have hn1 : n = 1 := le_antisymm hn_lt2 hn
      subst hn1
      norm_num

theorem ilog2Exec_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ilog2Exec n ≤ n ∧ n < 2 ^ (ilog2Exec n + 1) :=
  ilog2ExecAux_spec hn le_rfl

private theorem isqrtLoop_spec {fuel n lo hi : ℕ}
    (h_le : lo ≤ hi)
    (h_lo : lo * lo ≤ n)
    (h_hi : n < (hi + 1) * (hi + 1))
    (h_span : hi < lo + 2 ^ fuel) :
    isqrtLoop n lo hi fuel * isqrtLoop n lo hi fuel ≤ n ∧
      n < (isqrtLoop n lo hi fuel + 1) * (isqrtLoop n lo hi fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [isqrtLoop, pow_zero] at h_span ⊢
    have h_eq : hi = lo := le_antisymm (Nat.lt_succ_iff.mp h_span) h_le
    subst h_eq
    exact ⟨h_lo, h_hi⟩
  | succ fuel ih =>
    unfold isqrtLoop
    cases hble : Nat.ble hi lo
    · simp only [Bool.cond_false]
      have hlt_le : lo + 1 ≤ hi := Nat.succ_le_of_lt (ble_false_iff_nat.mp hble)
      set mid := (lo + hi + 1) / 2
      have hdm : 2 * mid + (lo + hi + 1) % 2 = lo + hi + 1 := Nat.div_add_mod (lo + hi + 1) 2
      have hrem_le : (lo + hi + 1) % 2 ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.mod_lt (lo + hi + 1) (by norm_num))
      have h_pow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have h_span_le : hi + 1 ≤ lo + 2 * 2 ^ fuel := by
        rw [← h_pow]
        exact Nat.succ_le_of_lt h_span
      have h2mid_le : 2 * mid ≤ lo + hi + 1 := Nat.mul_div_le (lo + hi + 1) 2
      have h_lo_mid : lo + 1 ≤ mid := by
        by_contra hgt
        have hm_le : mid ≤ lo := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hgt)
        linarith
      have h_mid_hi : mid ≤ hi := by
        by_contra hgt
        have hm_ge : hi + 1 ≤ mid := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        linarith
      cases hmid : Nat.ble (mid * mid) n
      · simp only [Bool.cond_false]
        have hn_lt : n < mid * mid := ble_false_iff_nat.mp hmid
        have h_mid_pos : 1 ≤ mid := by linarith
        have h_mid_sub : mid - 1 + 1 = mid := Nat.sub_add_cancel h_mid_pos
        have h_le' : lo ≤ mid - 1 := by linarith
        have h_hi' : n < (mid - 1 + 1) * (mid - 1 + 1) := by rw [h_mid_sub]; exact hn_lt
        have h_mid_bound : mid ≤ lo + 2 ^ fuel := by
          by_contra hgt
          have hm_ge : lo + 2 ^ fuel + 1 ≤ mid := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          linarith
        have h_span' : mid - 1 < lo + 2 ^ fuel :=
          lt_of_lt_of_le (Nat.sub_lt h_mid_pos (by norm_num)) h_mid_bound
        exact ih h_le' h_lo h_hi' h_span'
      · simp only [Bool.cond_true]
        have hmid_le : mid * mid ≤ n := ble_true_iff_nat.mp hmid
        have h_span' : hi < mid + 2 ^ fuel := by
          by_contra hge
          have hh_ge : mid + 2 ^ fuel ≤ hi := Nat.le_of_not_gt hge
          linarith
        exact ih h_mid_hi hmid_le h_hi h_span'
    · simp only [Bool.cond_true]
      have hge : hi ≤ lo := ble_true_iff_nat.mp hble
      have h_eq : hi = lo := le_antisymm hge h_le
      subst h_eq
      exact ⟨h_lo, h_hi⟩

theorem isqrtExec_spec (n : ℕ) :
    isqrtExec n * isqrtExec n ≤ n ∧ n < (isqrtExec n + 1) * (isqrtExec n + 1) := by
  unfold isqrtExec
  cases h1 : Nat.ble n 1
  · simp only [Bool.cond_false]
    have hn2 : 2 ≤ n := Nat.succ_le_of_lt (ble_false_iff_nat.mp h1)
    have hn1 : 1 ≤ n := by linarith
    have hlog_le : n + 1 ≤ 2 ^ (ilog2Exec n + 1) := Nat.succ_le_of_lt (ilog2Exec_spec hn1).2
    have h_hi : n < (n + 1) * (n + 1) :=
      Nat.lt_of_succ_le (by nlinarith)
    have h_pow : 2 ^ (ilog2Exec n + 2) = 2 * 2 ^ (ilog2Exec n + 1) := by ring
    have h_span : n < 1 + 2 ^ (ilog2Exec n + 2) :=
      Nat.lt_of_succ_le (by linarith)
    exact isqrtLoop_spec hn1 (by norm_num; exact hn1) h_hi h_span
  · simp only [Bool.cond_true]
    have hn_le : n ≤ 1 := ble_true_iff_nat.mp h1
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · norm_num
    · have hn_eq : n = 1 := le_antisymm hn_le (Nat.succ_le_of_lt hn_pos)
      subst hn_eq
      norm_num

theorem isqrtExec_eq_sqrt (n : ℕ) : isqrtExec n = Nat.sqrt n := by
  obtain ⟨hlo, hhi⟩ := isqrtExec_spec n
  have hslo : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hshi : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  apply le_antisymm
  · by_contra h_gt
    have h_le : Nat.sqrt n + 1 ≤ isqrtExec n := Nat.succ_le_of_lt (Nat.lt_of_not_ge h_gt)
    have h_sq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ isqrtExec n * isqrtExec n :=
      Nat.mul_le_mul h_le h_le
    exact (Nat.not_lt_of_ge (h_sq.trans hlo)) hshi
  · by_contra h_gt
    have h_le : isqrtExec n + 1 ≤ Nat.sqrt n := Nat.succ_le_of_lt (Nat.lt_of_not_ge h_gt)
    have h_sq : (isqrtExec n + 1) * (isqrtExec n + 1) ≤ Nat.sqrt n * Nat.sqrt n :=
      Nat.mul_le_mul h_le h_le
    exact (Nat.not_lt_of_ge (h_sq.trans hslo)) hhi

theorem sumFromTo_succ (f : ℕ → ℕ) (a len : ℕ) :
    sumFromTo f a (len + 1) = sumFromTo f a len + f (a + len) := rfl

set_option linter.concreteInstances false in
theorem discreteFiberChart_isClopen [TopologicalSpace ℕ] [DiscreteTopology ℕ]
    (C : DiscreteFiberChart) : IsClopen C.carrier :=
  ⟨isClosed_discrete C.carrier, isOpen_discrete C.carrier⟩

end

end ExactFlickerTheorem.Topologies.Domains.NaturalNumbers
