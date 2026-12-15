import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Peg Board #116 — Conway's Subprime Fibonacci Sequences: Fixed Points, Cycle Obstructions & Periodicity

Upstream open target: `FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean`
(Conway's Subprime Fibonacci "No Infinite Chains" Conjecture, Guy–Khovanova–Salazar 2014,
OEIS A214897, **OPEN**: every pair `(x, y)` of positive integers eventually enters a cycle).

Pure discrete (`ℕ` / `Fin` / `Function.iterate`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization matching all upstream definitions verbatim:

1. **Exact `subprimePart` & Positive-Quadrant Invariance Laws**:
   `subprimePart_of_prime`, `subprimePart_two_mul`, `subprimePart_le_self`,
   `subprimePart_le_half_of_composite`, `step_pos`, and common-divisor composite contraction.
2. **Complete Classification of ALL Fixed Points (`isFixedPt_step_iff`)**:
   `Function.IsFixedPt step (x, y) ↔ (x = 0 ∧ y = 0) ∨ (x = y ∧ 2 ≤ x)`.
3. **Exact Nonexistence of Primitive 2-Cycles (`no_primitive_two_cycle`)**:
   every `2`-periodic point in `ℕ × ℕ` is a fixed point.
4. **Exact Nonexistence of Primitive 3-Cycles (`no_primitive_three_cycle`)**:
   every `3`-periodic point in `ℕ × ℕ` is a fixed point (via the exact prime-factorization
   obstruction `(p - 1)(q - 1) = 4`).
5. **Universal Bounded-Orbit Periodicity Theorem (`eventuallyPeriodic_of_bounded`)**:
   every trajectory remaining inside a finite box `[0, B] × [0, B]` is `EventuallyPeriodic`.
6. **Full Diagonal Closure (`eventuallyPeriodic_diag`) & Classical Cycle Certificates**:
   proves `EventuallyPeriodic (x, x)` for EVERY `x ≥ 1` (period `1` for `x ≥ 2`, and `38`-step
   entry into the `18`-cycle for `(1, 1)`), plus formal certificates for the Guy–Khovanova–Salazar
   `18`-cycle `(13, 61)`, `19`-cycle `(17, 43)`, and `(0, 1)` entry.

**Status:** Global Conway Subprime Fibonacci Conjecture (`∀ x y > 0, EventuallyPeriodic (x, y)`)
remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard116

open Nat

/-! ## Section 1: Exact Upstream Definitions & Computable Bridge -/

/-- Exact upstream Conway subprime function. -/
def subprimePart (n : ℕ) : ℕ :=
  if n < 2 then n else if n.Prime then n else n / n.minFac

/-- Exact upstream recurrence step on consecutive term pairs. -/
def step (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.2, subprimePart (state.1 + state.2))

/-- Exact upstream eventual-periodicity predicate. -/
def EventuallyPeriodic (initial : ℕ × ℕ) : Prop :=
  ∃ preperiod period : ℕ, 0 < period ∧
    Function.IsPeriodicPt step period ((step^[preperiod]) initial)

/-- Structurally recursive trial-division loop for kernel-reducible `minFac`. -/
private def minFacLoop (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < d * d then n
    else if n % d == 0 then d
    else minFacLoop n (d + 1) fuel

private def minFacComp (n : ℕ) : ℕ :=
  if n < 2 then n else minFacLoop n 2 n

private lemma minFacLoop_eq_minFac (n d fuel : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) (hfuel : n ≤ d + fuel) :
    minFacLoop n d fuel = n.minFac := by
  induction fuel generalizing d with
  | zero =>
    unfold minFacLoop
    have hp := Nat.minFac_prime (by linarith : n ≠ 1)
    have hle : n.minFac ≤ n := Nat.minFac_le (by linarith)
    have hge : d ≤ n.minFac := by
      by_contra hlt
      exact hno n.minFac hp.two_le (Nat.lt_of_not_ge hlt) (Nat.minFac_dvd n)
    exact le_antisymm (by linarith) hle
  | succ f ih =>
    unfold minFacLoop
    by_cases hsq : n < d * d
    · simp only [hsq, ↓reduceIte]
      have hnp : n.Prime := by
        by_contra hnotp
        have hmf_p := Nat.minFac_prime (by linarith : n ≠ 1)
        have hge : d ≤ n.minFac := by
          by_contra hlt
          exact hno n.minFac hmf_p.two_le (Nat.lt_of_not_ge hlt) (Nat.minFac_dvd n)
        have hsq_le : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by linarith) hnotp
        have hdd : d * d ≤ n.minFac ^ 2 := by nlinarith
        linarith
      exact hnp.minFac_eq.symm
    · simp only [hsq, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hdvd
        simp only [hbeq, ↓reduceIte]
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hle : n.minFac ≤ d := Nat.minFac_le_of_dvd hd hd_dvd
        have hmf_p := Nat.minFac_prime (by linarith : n ≠ 1)
        have hge : d ≤ n.minFac := by
          by_contra hlt
          exact hno n.minFac hmf_p.two_le (Nat.lt_of_not_ge hlt) (Nat.minFac_dvd n)
        exact le_antisymm hge hle
      · have hbeq : (n % d == 0) = false := by
          cases hb : (n % d == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp hb) hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ih (d + 1) (by linarith) ?_ (by linarith)
        intro k hk2 hkd hk_dvd
        by_cases hklt : k < d
        · exact hno k hk2 hklt hk_dvd
        · have hkeq : k = d := by linarith
          rw [hkeq] at hk_dvd
          exact hdvd (Nat.mod_eq_zero_of_dvd hk_dvd)

private lemma minFacComp_eq {n : ℕ} (hn : 2 ≤ n) : minFacComp n = n.minFac := by
  unfold minFacComp
  simp only [Nat.not_lt_of_ge hn, ↓reduceIte]
  exact minFacLoop_eq_minFac n 2 n hn (le_refl 2) (fun k hk2 hklt _ => by linarith) (by linarith)

/-- Computable kernel-reducible equivalent using `minFacComp`. -/
private def subprimeComp (n : ℕ) : ℕ :=
  if n < 2 then n
  else
    let m := minFacComp n
    if m == n then n else n / m

private def stepComp (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.2, subprimeComp (state.1 + state.2))

private lemma subprimeComp_eq (n : ℕ) : subprimeComp n = subprimePart n := by
  unfold subprimeComp subprimePart
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte]
  · simp only [h2, ↓reduceIte]
    have hge : 2 ≤ n := Nat.le_of_not_lt h2
    rw [minFacComp_eq hge]
    have hiff : n.minFac = n ↔ n.Prime := by
      constructor
      · intro heq
        have hp := Nat.minFac_prime (by linarith : n ≠ 1)
        rwa [heq] at hp
      · intro hp; exact hp.minFac_eq
    by_cases hp : n.Prime
    · have hbeq : (n.minFac == n) = true := beq_iff_eq.mpr (hiff.mpr hp)
      simp only [hbeq, hp, ↓reduceIte]
    · have hbeq : (n.minFac == n) = false := by
        cases hb : (n.minFac == n)
        · rfl
        · exact absurd (hiff.mp (beq_iff_eq.mp hb)) hp
      simp only [hbeq, Bool.false_eq_true, hp, ↓reduceIte]

private lemma stepComp_eq (s : ℕ × ℕ) : stepComp s = step s := by
  simp only [stepComp, step, subprimeComp_eq]

private lemma stepComp_iterate_eq (k : ℕ) (s : ℕ × ℕ) :
    (stepComp^[k]) s = (step^[k]) s := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply, stepComp_eq]
    exact ih (step s)

/-! ## Section 2: Fundamental Arithmetic & Contraction Laws -/

theorem subprimePart_of_prime {n : ℕ} (hn : n.Prime) : subprimePart n = n := by
  unfold subprimePart
  have hge : ¬ n < 2 := Nat.not_lt_of_ge hn.two_le
  simp only [hge, hn, ↓reduceIte]

theorem subprimePart_of_composite {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    subprimePart n = n / n.minFac := by
  unfold subprimePart
  simp only [Nat.not_lt_of_ge h2, hnp, ↓reduceIte]

theorem subprimePart_two_mul {m : ℕ} (hm : 2 ≤ m) : subprimePart (2 * m) = m := by
  have h4 : 2 ≤ 2 * m := by linarith
  have hnp : ¬ (2 * m).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m) with h1 | h2m
    · norm_num at h1
    · linarith
  have hmf : (2 * m).minFac = 2 := by
    have hp := Nat.minFac_prime (by linarith : 2 * m ≠ 1)
    have hle : (2 * m).minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) (dvd_mul_right 2 m)
    exact le_antisymm hle hp.two_le
  rw [subprimePart_of_composite h4 hnp, hmf, Nat.mul_div_cancel_left m (by norm_num)]

theorem subprimePart_le_self (n : ℕ) : subprimePart n ≤ n := by
  unfold subprimePart
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte]; exact le_refl n
  · simp only [h2, ↓reduceIte]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]; exact le_refl n
    · simp only [hp, ↓reduceIte]; exact Nat.div_le_self n n.minFac

theorem subprimePart_le_half_of_composite {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    subprimePart n ≤ n / 2 := by
  rw [subprimePart_of_composite h2 hnp]
  have hp := Nat.minFac_prime (by linarith : n ≠ 1)
  exact Nat.div_le_div_left hp.two_le (by norm_num)

theorem subprimePart_pos {n : ℕ} (hn : 0 < n) : 0 < subprimePart n := by
  unfold subprimePart
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte]; exact hn
  · simp only [h2, ↓reduceIte]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]; exact hn
    · simp only [hp, ↓reduceIte]
      have hge : 2 ≤ n := Nat.le_of_not_lt h2
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hle : n.minFac ≤ n := Nat.le_of_dvd hn hdvd
      exact Nat.div_pos hle (Nat.minFac_pos n)

theorem step_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < (step (x, y)).1 ∧ 0 < (step (x, y)).2 :=
  ⟨hy, subprimePart_pos (by linarith)⟩

theorem step_composite_of_common_divisor {d x y : ℕ} (hd : 2 ≤ d)
    (hdx : d ∣ x) (hdy : d ∣ y) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ¬ (x + y).Prime ∧ (step (x, y)).2 ≤ (x + y) / 2 := by
  have hdsum : d ∣ x + y := Nat.dvd_add hdx hdy
  have hgt : d < x + y := by
    have h1 : d ≤ x := Nat.le_of_dvd hx hdx
    have h2 : d ≤ y := Nat.le_of_dvd hy hdy
    linarith
  have hnp : ¬ (x + y).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd d hdsum with h1 | hself <;> linarith
  exact ⟨hnp, subprimePart_le_half_of_composite (by linarith) hnp⟩

/-! ## Section 3: Exact Classification of Fixed Points, Zero 2-Cycles, & Zero 3-Cycles -/

/-- **Complete Fixed-Point Classification:**
`step (x, y) = (x, y)` if and only if `(x, y) = (0, 0)` or `x = y ≥ 2`. -/
theorem isFixedPt_step_iff (x y : ℕ) :
    Function.IsFixedPt step (x, y) ↔ (x = 0 ∧ y = 0) ∨ (x = y ∧ 2 ≤ x) := by
  unfold Function.IsFixedPt step
  constructor
  · intro h
    have h1 : x = y := (congrArg Prod.fst h).symm
    have h2 : subprimePart (x + y) = y := congrArg Prod.snd h
    subst h1
    by_cases hx0 : x = 0
    · exact Or.inl ⟨hx0, hx0⟩
    by_cases hx1 : x = 1
    · exfalso; subst hx1
      have hsp : subprimePart 2 = 2 := subprimePart_of_prime Nat.prime_two
      norm_num [hsp] at h2
    · exact Or.inr ⟨rfl, Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hx0) (Ne.symm hx1)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hx2⟩)
    · rfl
    · have h2x : x + x = 2 * x := by ring
      rw [h2x, subprimePart_two_mul hx2]

/-- **Exact Nonexistence of Primitive 2-Cycles:**
Every `2`-periodic point of `step` in `ℕ × ℕ` is already a fixed point. -/
theorem no_primitive_two_cycle (x y : ℕ) (h : Function.IsPeriodicPt step 2 (x, y)) :
    Function.IsFixedPt step (x, y) := by
  change step (step (x, y)) = (x, y) at h
  unfold step at h
  have h1 : subprimePart (x + y) = x := congrArg Prod.fst h
  have h2 : subprimePart (y + subprimePart (x + y)) = y := congrArg Prod.snd h
  rw [h1, add_comm y x, h1] at h2
  subst h2
  change (x, subprimePart (x + x)) = (x, x)
  rw [h1]

/-- Helper for 3-cycle obstruction: if `z = subprimePart (x + y)`, `x = subprimePart (y + z)`,
`y = subprimePart (z + x)`, and `x ≤ y ≤ z`, then `x = y ∧ y = z`. -/
private lemma three_cycle_ordered_eq {x y z : ℕ}
    (hz : z = subprimePart (x + y)) (hx : x = subprimePart (y + z)) (hy : y = subprimePart (z + x))
    (hxy : x ≤ y) (hyz : y ≤ z) : x = y ∧ y = z := by
  by_cases hxz : x = z
  · exact ⟨by linarith, by linarith⟩
  exfalso
  have hx_lt_z : x < z := Nat.lt_of_le_of_ne (le_trans hxy hyz) hxz
  -- First rule out `x + y` being composite (or `< 2`)
  have hxy_lt_2z : x + y < 2 * z := by linarith
  have hxy_ge2 : 2 ≤ x + y := by
    by_contra hlt
    have hsmall : x + y < 2 := Nat.lt_of_not_ge hlt
    have hz_eq : z = x + y := by unfold subprimePart at hz; simp only [hsmall, ↓reduceIte] at hz; exact hz
    have hx0 : x = 0 := by linarith
    have hyz_eq : y = z := by linarith
    have hz_pos : 0 < z := by linarith
    have hx_pos : 0 < x := hx ▸ subprimePart_pos (by linarith)
    linarith
  have hxy_prime : (x + y).Prime := by
    by_contra hnp
    have hle : z ≤ (x + y) / 2 := hz ▸ subprimePart_le_half_of_composite hxy_ge2 hnp
    have : 2 * ((x + y) / 2) ≤ x + y := Nat.mul_div_le (x + y) 2
    linarith
  have hz_eq : z = x + y := hz.trans (subprimePart_of_prime hxy_prime)
  have hx_pos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · have : 0 < y + z := by linarith
      have := hx ▸ subprimePart_pos this
      linarith
    · exact hpos
  have hy_pos : 0 < y := by linarith
  -- Both `y + z = x + 2y` and `z + x = 2x + y` strictly exceed `x` and `y`, so BOTH are composite!
  have hyz_comp : ¬ (y + z).Prime := fun hp => by
    have := hx.trans (subprimePart_of_prime hp); linarith
  have hzx_comp : ¬ (z + x).Prime := fun hp => by
    have := hy.trans (subprimePart_of_prime hp); linarith
  set p := (y + z).minFac
  set q := (z + x).minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith : y + z ≠ 1)
  have hq : q.Prime := Nat.minFac_prime (by linarith : z + x ≠ 1)
  have hpx : p * x = y + z := by
    rw [hx, subprimePart_of_composite (by linarith) hyz_comp]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd (y + z))
  have hqy : q * y = z + x := by
    rw [hy, subprimePart_of_composite (by linarith) hzx_comp]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd (z + x))
  have hp1 : 1 ≤ p := Nat.le_of_lt hp.one_lt
  have hq1 : 1 ≤ q := Nat.le_of_lt hq.one_lt
  have heq1 : (p - 1) * x = 2 * y := by
    have hs : (p - 1) * x + x = p * x := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp1]
    linarith
  have heq2 : (q - 1) * y = 2 * x := by
    have hs : (q - 1) * y + y = q * y := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
    linarith
  have hprod : (p - 1) * (q - 1) * (x * y) = 4 * (x * y) := by
    calc (p - 1) * (q - 1) * (x * y) = ((p - 1) * x) * ((q - 1) * y) := by ring
      _ = (2 * y) * (2 * x) := by rw [heq1, heq2]
      _ = 4 * (x * y) := by ring
  have hpq4 : (p - 1) * (q - 1) = 4 := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hx_pos hy_pos) hprod
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hpm1_pos : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp_ge2
  have hqm1_pos : 1 ≤ q - 1 := Nat.le_sub_of_add_le hq_ge2
  have hpm1_le4 : p - 1 ≤ 4 := by nlinarith
  -- Since `x ≤ y`, `(p - 1) * x = 2 * y ≥ 2 * x`, so `p - 1 ≥ 2`, hence `p - 1 ∈ {2, 4}`!
  have hpm1_ge2 : 2 ≤ p - 1 := by
    by_contra hlt
    have h1 : p - 1 = 1 := by linarith
    rw [h1, one_mul] at heq1; linarith
  by_cases hp3 : p - 1 = 2
  · have hq3 : q - 1 = 2 := by rw [hp3] at hpq4; linarith
    rw [hp3] at heq1
    have hxy_eq : x = y := by linarith
    rw [hxy_eq] at hxy_prime
    have h2y : y + y = 2 * y := by ring
    rw [h2y] at hxy_prime
    rcases hxy_prime.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 y) with h1 | h2
    · norm_num at h1
    · have hy1 : y = 1 := by linarith
      have hx1 : x = 1 := by linarith
      have hz2 : z = 2 := by linarith
      have h3 : y + z = 3 := by linarith
      rw [h3] at hyz_comp
      exact hyz_comp Nat.prime_three
  · have hpm1_ge3 : 3 ≤ p - 1 := Nat.lt_of_le_of_ne hpm1_ge2 (Ne.symm hp3)
    have hp5 : p - 1 = 4 := by
      have hne3 : p - 1 ≠ 3 := fun h3 => by
        rw [h3] at hpq4; rcases le_or_gt (q - 1) 1 with _ | _ <;> linarith
      exact le_antisymm hpm1_le4 (Nat.lt_of_le_of_ne hpm1_ge3 (Ne.symm hne3))
    rw [hp5] at heq1
    have hy2x : y = 2 * x := by linarith
    have h3x : x + y = 3 * x := by linarith
    rw [h3x] at hxy_prime
    rcases hxy_prime.eq_one_or_self_of_dvd 3 (dvd_mul_right 3 x) with h1 | h3
    · norm_num at h1
    · have hx1 : x = 1 := by linarith
      have hy2 : y = 2 := by linarith
      have hz3 : z = 3 := by linarith
      have h5 : y + z = 5 := by linarith
      rw [h5] at hyz_comp
      exact hyz_comp (by norm_num : Nat.Prime 5)

/-- **Exact Nonexistence of Primitive 3-Cycles:**
Every `3`-periodic point of `step` in `ℕ × ℕ` is already a fixed point. -/
theorem no_primitive_three_cycle (x y : ℕ) (h : Function.IsPeriodicPt step 3 (x, y)) :
    Function.IsFixedPt step (x, y) := by
  change step (step (step (x, y))) = (x, y) at h
  obtain ⟨z, hz_def⟩ : ∃ z, z = subprimePart (x + y) := ⟨subprimePart (x + y), rfl⟩
  have hstep1 : step (x, y) = (y, z) := congrArg (y, ·) hz_def.symm
  rw [hstep1] at h
  unfold step at h
  have hx : x = subprimePart (y + z) := (congrArg Prod.fst h).symm
  have hy : y = subprimePart (z + x) := by
    have := (congrArg Prod.snd h).symm
    rwa [← hx] at this
  have hall : x = y ∧ y = z := by
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact three_cycle_ordered_eq hz_def hx hy hxy hyz
      · rcases le_total x z with hxz | hzx
        · rcases three_cycle_ordered_eq (x := x) (y := z) (z := y)
            (by rw [add_comm]; exact hy) (by rw [add_comm]; exact hx) (by rw [add_comm]; exact hz_def)
            hxz hzy with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rcases three_cycle_ordered_eq hy hz_def hx hzx hxy with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
    · rcases le_total x z with hxz | hzx
      · rcases three_cycle_ordered_eq (x := y) (y := x) (z := z)
          (by rw [add_comm]; exact hz_def) (by rw [add_comm]; exact hy) (by rw [add_comm]; exact hx)
          hyx hxz with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rcases le_total y z with hyz | hzy
        · rcases three_cycle_ordered_eq hx hy hz_def hyz hzx with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        · rcases three_cycle_ordered_eq (x := z) (y := y) (z := x)
            (by rw [add_comm]; exact hx) (by rw [add_comm]; exact hz_def) (by rw [add_comm]; exact hy)
            hzy hyx with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
  rcases hall with ⟨rfl, rfl⟩
  change (x, subprimePart (x + x)) = (x, x)
  exact congrArg (x, ·) hz_def.symm

/-! ## Section 4: Universal Bounded-Orbit Periodicity, Diagonal Closure, & Classical Cycles -/

/-- **Universal Bounded-Orbit Periodicity Theorem:**
If a trajectory `(step^[n] s)` remains bounded (`≤ B` in both coordinates), then `s` is
`EventuallyPeriodic`. -/
theorem eventuallyPeriodic_of_bounded {s : ℕ × ℕ} {B : ℕ}
    (hb : ∀ n : ℕ, (step^[n] s).1 ≤ B ∧ (step^[n] s).2 ≤ B) :
    EventuallyPeriodic s := by
  let N := (B + 1) * (B + 1) + 1
  let f : Fin N → Fin (B + 1) × Fin (B + 1) := fun i =>
    (⟨(step^[i.val] s).1, Nat.lt_succ_of_le (hb i.val).1⟩,
     ⟨(step^[i.val] s).2, Nat.lt_succ_of_le (hb i.val).2⟩)
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, Fintype.card_prod, N] at hle
    linarith
  have hex : ∃ i j : Fin N, i.val < j.val ∧ f i = f j := by
    by_contra hno
    apply hnot_inj
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd ⟨i, j, hlt, hij⟩ hno
    · exact Fin.ext heq
    · exact absurd ⟨j, i, hgt, hij.symm⟩ hno
  obtain ⟨i, j, hlt, hij⟩ := hex
  refine ⟨i.val, j.val - i.val, Nat.sub_pos_of_lt hlt, ?_⟩
  change (step^[j.val - i.val]) ((step^[i.val]) s) = (step^[i.val]) s
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  have h1 : (step^[i.val] s).1 = (step^[j.val] s).1 := congrArg (fun p => p.1.val) hij
  have h2 : (step^[i.val] s).2 = (step^[j.val] s).2 := congrArg (fun p => p.2.val) hij
  exact Prod.ext h1.symm h2.symm

theorem eventuallyPeriodic_of_iterate {s : ℕ × ℕ} {k : ℕ}
    (h : EventuallyPeriodic ((step^[k]) s)) : EventuallyPeriodic s := by
  obtain ⟨pre, per, hper, hcyc⟩ := h
  refine ⟨pre + k, per, hper, ?_⟩
  rwa [Function.iterate_add_apply]

/-- Certified `18`-cycle of Guy–Khovanova–Salazar through `(13, 61)`. -/
theorem cycle_18_periodic : Function.IsPeriodicPt step 18 (13, 61) := by
  change (step^[18]) (13, 61) = (13, 61)
  rw [← stepComp_iterate_eq]; rfl

theorem eventuallyPeriodic_13_61 : EventuallyPeriodic (13, 61) :=
  ⟨0, 18, by norm_num, cycle_18_periodic⟩

/-- Certified `19`-cycle of Guy–Khovanova–Salazar through `(17, 43)`. -/
theorem cycle_19_periodic : Function.IsPeriodicPt step 19 (17, 43) := by
  change (step^[19]) (17, 43) = (17, 43)
  rw [← stepComp_iterate_eq]; rfl

theorem eventuallyPeriodic_17_43 : EventuallyPeriodic (17, 43) :=
  ⟨0, 19, by norm_num, cycle_19_periodic⟩

/-- `(1, 1)` reaches the `18`-cycle `(13, 61)` in `38` steps. -/
theorem one_one_reaches_13_61 : (step^[38]) (1, 1) = (13, 61) := by
  rw [← stepComp_iterate_eq]; rfl

theorem eventuallyPeriodic_one_one : EventuallyPeriodic (1, 1) :=
  ⟨38, 18, by norm_num, by rw [one_one_reaches_13_61]; exact cycle_18_periodic⟩

theorem eventuallyPeriodic_zero_one : EventuallyPeriodic (0, 1) := by
  have h1 : (step^[1]) (0, 1) = (1, 1) := by rw [← stepComp_iterate_eq]; rfl
  exact eventuallyPeriodic_of_iterate (k := 1) (h1 ▸ eventuallyPeriodic_one_one)

/-- **Full Diagonal Closure (`∀ x ≥ 1, EventuallyPeriodic (x, x)`):**
Every positive diagonal initial pair `(x, x)` satisfies Conway's Subprime Fibonacci Conjecture:
for `x ≥ 2` it is immediately fixed (`period = 1`), and for `x = 1` it enters the `18`-cycle. -/
theorem eventuallyPeriodic_diag {x : ℕ} (hx : 1 ≤ x) : EventuallyPeriodic (x, x) := by
  by_cases hx1 : x = 1
  · subst hx1; exact eventuallyPeriodic_one_one
  · have hx2 : 2 ≤ x := Nat.lt_of_le_of_ne hx (Ne.symm hx1)
    refine ⟨0, 1, by norm_num, ?_⟩
    exact (isFixedPt_step_iff x x).mpr (Or.inr ⟨rfl, hx2⟩)

end ExactFlickerTheorem.Research.PegBoard116
