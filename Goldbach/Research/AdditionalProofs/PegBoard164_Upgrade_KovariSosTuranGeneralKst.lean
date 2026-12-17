import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #164 Upgrade — Full General `K_{s, t}`-Free Kővári–Sós–Turán Theorem (1954)

Pure discrete (`ℕ` / `Finset` / `SimpleGraph`, zero continuous imports) formalization upgrading the
`K_{2, t}` cherry bound to the full general `K_{t, s}`-free Kővári–Sós–Turán / Zarankiewicz
theorem for EVERY `s ≥ 1` and `t : ℕ`:

1. **Exact `s`-Star Double-Counting (`bipartite_s_star_double_count`):**
   For any bipartite edge set `E` on `U × V` and every `s : ℕ`,
   `∑ u ∈ U, Nat.choose (leftDeg V E u) s = ∑ S ∈ V.powersetCard s, commonNeighborsCard U E S`.
2. **Exact Pure-`ℕ` Discrete Convexity & Balanced Jensen (`nat_choose_discrete_convex`,
   `nat_choose_balanced_jensen`) + Closed-Form Falling-Factorial Power Bound
   (`nat_falling_factorial_convexity`):**
   - Exact supporting-line convexity of `Nat.choose · s` in pure `ℕ` shows that
     `∑ u ∈ U, Nat.choose (f u) s` is bounded below by the balanced allocation
     `(m - r) * Nat.choose q s + r * Nat.choose (q + 1) s` (`q = E / m`, `r = E % m`).
   - Pure-`ℕ` Chebyshev power-mean induction gives the closed-form lower bound for all `s ≥ 1`:
     `(E - (s - 1) * m) ^ s ≤ m ^ (s - 1) * (Nat.factorial s * ∑ u ∈ U, Nat.choose (f u) s)`.
3. **General `K_{t, s}`-Free Kővári–Sós–Turán Capstones:**
   - `kovari_sos_turan_Kst_exact_choose`: exact binomial sum bound `≤ (t - 1) * Nat.choose V.card s`.
   - `kovari_sos_turan_Kst_power_bound`:
     `(E.card - (s - 1) * U.card) ^ s ≤ (t - 1) * U.card ^ (s - 1) * Nat.descFactorial V.card s`.
   - `kovari_sos_turan_simpleGraph_zarankiewicz`: unipartite `SimpleGraph V` Zarankiewicz bound
     `(2 * G.edgeFinset.card - (s - 1) * Fintype.card V) ^ s ≤ (t - 1) * (Fintype.card V) ^ (s - 1) * Nat.descFactorial (Fintype.card V) s`.
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBack3

open Finset

-- ============================================================================
-- Section 1: Bipartite `s`-Star Double-Counting
-- ============================================================================

/-- Left degree of `u` into `V` inside bipartite edge set `E`. -/
def leftDeg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset β) (E : Finset (α × β)) (u : α) : ℕ :=
  (V.filter fun v => (u, v) ∈ E).card

/-- Common left neighborhood in `U` of every vertex of `S` in bipartite edge set `E`. -/
def commonNeighbors {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (E : Finset (α × β)) (S : Finset β) : Finset α :=
  U.filter fun u => ∀ v ∈ S, (u, v) ∈ E

theorem mem_commonNeighbors {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {E : Finset (α × β)} {S : Finset β} {u : α} :
    u ∈ commonNeighbors U E S ↔ u ∈ U ∧ ∀ v ∈ S, (u, v) ∈ E :=
  mem_filter

/-- Number of common left neighbors in `U` adjacent in `E` to every vertex of `S`. -/
def commonNeighborsCard {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (E : Finset (α × β)) (S : Finset β) : ℕ :=
  (commonNeighbors U E S).card

/-- Sum of left degrees over `U` equals `E.card` whenever `E ⊆ U ×ˢ V`. -/
theorem sum_leftDeg_eq_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} (hE : E ⊆ U ×ˢ V) :
    ∑ u ∈ U, leftDeg V E u = E.card := by
  unfold leftDeg
  rw [← card_sigma]
  refine Finset.card_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, h2⟩ := mem_sigma.mp (mem_coe.mp hp)
    exact mem_coe.mpr (mem_filter.mp h2).2
  · intro p _ q _ h
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  · intro e he
    have he' := mem_coe.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp (hE he')
    exact ⟨⟨e.1, e.2⟩, mem_coe.mpr (mem_sigma.mpr ⟨hu, mem_filter.mpr ⟨hv, he'⟩⟩), rfl⟩

/-- **Exact `s`-Star Double-Counting Identity:**
counting pairs `(u, S)` with `u ∈ U`, `S ⊆ V`, `S.card = s`, and `∀ v ∈ S, (u, v) ∈ E`
by `u` first and by `S` first gives
`∑ u ∈ U, Nat.choose (leftDeg V E u) s = ∑ S ∈ V.powersetCard s, commonNeighborsCard U E S`. -/
theorem bipartite_s_star_double_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (E : Finset (α × β)) (s : ℕ) :
    ∑ u ∈ U, Nat.choose (leftDeg V E u) s =
      ∑ S ∈ V.powersetCard s, commonNeighborsCard U E S := by
  have hlhs : ∀ u ∈ U, Nat.choose (leftDeg V E u) s =
      ((V.filter fun v => (u, v) ∈ E).powersetCard s).card := fun u _ => by
    rw [Finset.card_powersetCard, leftDeg]
  rw [sum_congr rfl hlhs]
  unfold commonNeighborsCard commonNeighbors
  rw [← card_sigma, ← card_sigma]
  refine Finset.card_nbij (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hu, hS⟩ := mem_sigma.mp (mem_coe.mp hx)
    obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
    have hSV : x.2 ⊆ V := fun v hv => (mem_filter.mp (hSsub hv)).1
    have hSadj : ∀ v ∈ x.2, (x.1, v) ∈ E := fun v hv => (mem_filter.mp (hSsub hv)).2
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hSV, hScard⟩,
      mem_filter.mpr ⟨hu, hSadj⟩⟩)
  · intro x _ y _ h
    have h1 : x.2 = y.2 := congrArg Sigma.fst h
    have h2 : x.1 = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro y hy
    obtain ⟨hS, hu⟩ := mem_sigma.mp (mem_coe.mp hy)
    obtain ⟨hSV, hScard⟩ := mem_powersetCard.mp hS
    obtain ⟨huU, hSadj⟩ := mem_filter.mp hu
    have hSsub : y.1 ⊆ V.filter fun v => (y.2, v) ∈ E := fun v hv =>
      mem_filter.mpr ⟨hSV hv, hSadj v hv⟩
    exact ⟨⟨y.2, y.1⟩, mem_coe.mpr (mem_sigma.mpr ⟨huU,
      mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩), rfl⟩

-- ============================================================================
-- Section 2: Pure-`ℕ` Discrete Convexity & Falling-Factorial Power Bounds
-- ============================================================================

/-- Discrete second-difference convexity of `Nat.choose · s`:
for `a ≤ b`, `C(a + 1, s) + C(b, s) ≤ C(a, s) + C(b + 1, s)`. -/
theorem nat_choose_discrete_convex {a b s : ℕ} (hab : a ≤ b) :
    Nat.choose (a + 1) s + Nat.choose b s ≤ Nat.choose a s + Nat.choose (b + 1) s := by
  cases s with
  | zero => simp
  | succ s' =>
    rw [Nat.choose_succ_succ a s', Nat.choose_succ_succ b s']
    have hle : Nat.choose a s' ≤ Nat.choose b s' := Nat.choose_le_choose s' hab
    linarith

/-- Pure-`ℕ` supporting-line inequality for `Nat.choose · (s + 1)` at anchor `q`:
`C(q, s + 1) + x * C(q, s) ≤ C(x, s + 1) + q * C(q, s)` for all `x, q, s : ℕ`. -/
theorem nat_choose_supporting_line (x q s : ℕ) :
    Nat.choose q (s + 1) + x * Nat.choose q s ≤
      Nat.choose x (s + 1) + q * Nat.choose q s := by
  rcases le_total q x with hqx | hxq
  · have hstep : ∀ k : ℕ,
        Nat.choose q (s + 1) + k * Nat.choose q s ≤ Nat.choose (q + k) (s + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show q + (k + 1) = (q + k) + 1 by ring, Nat.choose_succ_succ (q + k) s]
        have hmono : Nat.choose q s ≤ Nat.choose (q + k) s :=
          Nat.choose_le_choose s (Nat.le_add_right q k)
        have hmul : (k + 1) * Nat.choose q s = k * Nat.choose q s + Nat.choose q s := by ring
        linarith
    have hk := hstep (x - q)
    rw [Nat.add_sub_of_le hqx] at hk
    have hsplit : x * Nat.choose q s = q * Nat.choose q s + (x - q) * Nat.choose q s := by
      have hx : q + (x - q) = x := Nat.add_sub_of_le hqx
      calc x * Nat.choose q s = (q + (x - q)) * Nat.choose q s := by rw [hx]
        _ = q * Nat.choose q s + (x - q) * Nat.choose q s := by ring
    linarith
  · have hstep : ∀ k : ℕ,
        Nat.choose (x + k) (s + 1) ≤ Nat.choose x (s + 1) + k * Nat.choose (x + k) s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show x + (k + 1) = (x + k) + 1 by ring, Nat.choose_succ_succ (x + k) s]
        have hmono : Nat.choose (x + k) s ≤ Nat.choose ((x + k) + 1) s :=
          Nat.choose_le_choose s (Nat.le_succ (x + k))
        have hmul : k * Nat.choose (x + k) s + Nat.choose (x + k) s ≤
            (k + 1) * Nat.choose ((x + k) + 1) s := by
          calc k * Nat.choose (x + k) s + Nat.choose (x + k) s
              = (k + 1) * Nat.choose (x + k) s := by ring
            _ ≤ (k + 1) * Nat.choose ((x + k) + 1) s := Nat.mul_le_mul_left (k + 1) hmono
        linarith
    have hk := hstep (q - x)
    rw [Nat.add_sub_of_le hxq] at hk
    have hsplit : q * Nat.choose q s = x * Nat.choose q s + (q - x) * Nat.choose q s := by
      have hq : x + (q - x) = q := Nat.add_sub_of_le hxq
      calc q * Nat.choose q s = (x + (q - x)) * Nat.choose q s := by rw [hq]
        _ = x * Nat.choose q s + (q - x) * Nat.choose q s := by ring
    linarith

/-- **Exact Discrete Jensen for Binomial Coefficients (Pure `ℕ`):**
for any `U : Finset α`, `f : α → ℕ`, and `s : ℕ`, writing `E = ∑ u ∈ U, f u`, `m = U.card`,
`q = E / m`, and `r = E % m`, the sum `∑ u ∈ U, Nat.choose (f u) s` is bounded below by
the balanced allocation `(m - r) * Nat.choose q s + r * Nat.choose (q + 1) s`. -/
theorem nat_choose_balanced_jensen {α : Type*} (U : Finset α) (f : α → ℕ) (s : ℕ) :
    let E := ∑ u ∈ U, f u
    let m := U.card
    (m - E % m) * Nat.choose (E / m) s + (E % m) * Nat.choose (E / m + 1) s ≤
      ∑ u ∈ U, Nat.choose (f u) s := by
  dsimp only
  set E := ∑ u ∈ U, f u
  set m := U.card
  set q := E / m
  set r := E % m
  rcases eq_or_ne m 0 with hm0 | hmpos
  · have hU : U = ∅ := Finset.card_eq_zero.mp hm0
    subst hU
    simp [E, m, r]
  · have hm_gt : 0 < m := Nat.pos_of_ne_zero hmpos
    have hr_le : r ≤ m := le_of_lt (Nat.mod_lt E hm_gt)
    have hdivmod : m * q + r = E := Nat.div_add_mod E m
    cases s with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, sum_const, smul_eq_mul]
      exact le_of_eq (Nat.sub_add_cancel hr_le)
    | succ s' =>
      have hsum_ineq :
          ∑ u ∈ U, (Nat.choose q (s' + 1) + f u * Nat.choose q s') ≤
            ∑ u ∈ U, (Nat.choose (f u) (s' + 1) + q * Nat.choose q s') :=
        sum_le_sum fun u _ => nat_choose_supporting_line (f u) q s'
      rw [sum_add_distrib, sum_add_distrib] at hsum_ineq
      simp only [sum_const, smul_eq_mul, ← sum_mul] at hsum_ineq
      change m * Nat.choose q (s' + 1) + E * Nat.choose q s' ≤
        (∑ u ∈ U, Nat.choose (f u) (s' + 1)) + m * (q * Nat.choose q s') at hsum_ineq
      have hcancel : m * Nat.choose q (s' + 1) + r * Nat.choose q s' ≤
          ∑ u ∈ U, Nat.choose (f u) (s' + 1) := by
        have hEexp : E * Nat.choose q s' =
            m * (q * Nat.choose q s') + r * Nat.choose q s' := by
          calc E * Nat.choose q s' = (m * q + r) * Nat.choose q s' := by rw [← hdivmod]
            _ = m * (q * Nat.choose q s') + r * Nat.choose q s' := by ring
        linarith
      have hrewrite :
          (m - r) * Nat.choose q (s' + 1) + r * Nat.choose (q + 1) (s' + 1) =
            m * Nat.choose q (s' + 1) + r * Nat.choose q s' := by
        rw [Nat.choose_succ_succ q s']
        have hm_split : m = (m - r) + r := (Nat.sub_add_cancel hr_le).symm
        calc (m - r) * Nat.choose q (s' + 1) + r * (Nat.choose q s' + Nat.choose q (s' + 1))
            = ((m - r) + r) * Nat.choose q (s' + 1) + r * Nat.choose q s' := by ring
          _ = m * Nat.choose q (s' + 1) + r * Nat.choose q s' := by rw [← hm_split]
      rw [hrewrite]
      exact hcancel

/-- Truncated power lower bound on falling factorials in pure `ℕ`:
for all `d, s : ℕ`, `(d - (s - 1)) ^ s ≤ Nat.descFactorial d s`. -/
theorem nat_sub_pow_le_descFactorial (d s : ℕ) :
    (d - (s - 1)) ^ s ≤ Nat.descFactorial d s := by
  have hgen : ∀ j : ℕ, j ≤ s → (d - (s - 1)) ^ j ≤ Nat.descFactorial d j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ s - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hj)
      rw [pow_succ', Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_left hj_le d) (ih (Nat.le_of_succ_le hj))
  exact hgen s le_rfl

/-- Pure-`ℕ` Chebyshev power-sum inequality:
`(∑ u ∈ U, g u) * (∑ u ∈ U, (g u) ^ k) ≤ U.card * ∑ u ∈ U, (g u) ^ (k + 1)`. -/
theorem nat_chebyshev_pow {α : Type*} (U : Finset α) (g : α → ℕ) (k : ℕ) :
    (∑ u ∈ U, g u) * (∑ u ∈ U, (g u) ^ k) ≤ U.card * ∑ u ∈ U, (g u) ^ (k + 1) := by
  have hpair : ∀ x y : ℕ, x * y ^ k + y * x ^ k ≤ x ^ (k + 1) + y ^ (k + 1) := by
    have hord : ∀ x y : ℕ, x ≤ y → x * y ^ k + y * x ^ k ≤ x ^ (k + 1) + y ^ (k + 1) := by
      intro x y hxy
      have hpow : x ^ k ≤ y ^ k := Nat.pow_le_pow_left hxy k
      have hx : x + (y - x) = y := Nat.add_sub_of_le hxy
      have hp : x ^ k + (y ^ k - x ^ k) = y ^ k := Nat.add_sub_of_le hpow
      have hid : x * y ^ k + y * x ^ k + (y - x) * (y ^ k - x ^ k) =
          x ^ (k + 1) + y ^ (k + 1) := by
        rw [pow_succ', pow_succ']
        calc x * y ^ k + y * x ^ k + (y - x) * (y ^ k - x ^ k)
            = x * (x ^ k + (y ^ k - x ^ k)) + (x + (y - x)) * x ^ k +
                (y - x) * (y ^ k - x ^ k) := by rw [hx, hp]
          _ = x * x ^ k + (x + (y - x)) * (x ^ k + (y ^ k - x ^ k)) := by ring
          _ = x * x ^ k + y * y ^ k := by rw [hx, hp]
      linarith [Nat.zero_le ((y - x) * (y ^ k - x ^ k))]
    intro x y
    rcases le_total x y with h | h
    · exact hord x y h
    · have := hord y x h
      linarith
  have h2 : 2 * ((∑ u ∈ U, g u) * (∑ u ∈ U, (g u) ^ k)) ≤
      2 * (U.card * ∑ u ∈ U, (g u) ^ (k + 1)) := by
    have hlhs : 2 * ((∑ u ∈ U, g u) * (∑ u ∈ U, (g u) ^ k)) =
        ∑ u ∈ U, ∑ w ∈ U, (g u * (g w) ^ k + g w * (g u) ^ k) := by
      have h1 : (∑ u ∈ U, g u) * (∑ w ∈ U, (g w) ^ k) =
          ∑ u ∈ U, ∑ w ∈ U, g u * (g w) ^ k := sum_mul_sum U U g (fun w => (g w) ^ k)
      have h2' : (∑ u ∈ U, g u) * (∑ w ∈ U, (g w) ^ k) =
          ∑ u ∈ U, ∑ w ∈ U, g w * (g u) ^ k := by
        rw [mul_comm, sum_mul_sum]
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => mul_comm _ _
      have hadd : ∑ u ∈ U, ∑ w ∈ U, (g u * (g w) ^ k + g w * (g u) ^ k) =
          (∑ u ∈ U, ∑ w ∈ U, g u * (g w) ^ k) + (∑ u ∈ U, ∑ w ∈ U, g w * (g u) ^ k) := by
        simp_rw [sum_add_distrib]
      linarith
    have hrhs : 2 * (U.card * ∑ u ∈ U, (g u) ^ (k + 1)) =
        ∑ u ∈ U, ∑ w ∈ U, ((g u) ^ (k + 1) + (g w) ^ (k + 1)) := by
      have hadd : ∑ u ∈ U, ∑ w ∈ U, ((g u) ^ (k + 1) + (g w) ^ (k + 1)) =
          (∑ u ∈ U, ∑ _w ∈ U, (g u) ^ (k + 1)) + (∑ _u ∈ U, ∑ w ∈ U, (g w) ^ (k + 1)) := by
        simp_rw [sum_add_distrib]
      rw [hadd]
      simp only [sum_const, smul_eq_mul, ← mul_sum]
      ring
    rw [hlhs, hrhs]
    exact sum_le_sum fun u _ => sum_le_sum fun w _ => hpair (g u) (g w)
  linarith

/-- Pure-`ℕ` Power-Mean / Hölder inequality:
for every `s ≥ 1`, `(∑ u ∈ U, g u) ^ s ≤ U.card ^ (s - 1) * ∑ u ∈ U, (g u) ^ s`. -/
theorem nat_finset_sum_pow_le {α : Type*} (U : Finset α) (g : α → ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ u ∈ U, g u) ^ s ≤ U.card ^ (s - 1) * ∑ u ∈ U, (g u) ^ s := by
  have hgen : ∀ k : ℕ,
      (∑ u ∈ U, g u) ^ (k + 1) ≤ U.card ^ k * ∑ u ∈ U, (g u) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (∑ u ∈ U, g u) ^ (k + 2)
          = (∑ u ∈ U, g u) * (∑ u ∈ U, g u) ^ (k + 1) := pow_succ' _ _
        _ ≤ (∑ u ∈ U, g u) * (U.card ^ k * ∑ u ∈ U, (g u) ^ (k + 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = U.card ^ k * ((∑ u ∈ U, g u) * ∑ u ∈ U, (g u) ^ (k + 1)) := by ring
        _ ≤ U.card ^ k * (U.card * ∑ u ∈ U, (g u) ^ (k + 2)) :=
            Nat.mul_le_mul_left _ (nat_chebyshev_pow U g (k + 1))
        _ = U.card ^ (k + 1) * ∑ u ∈ U, (g u) ^ (k + 2) := by rw [pow_succ]; ring
  have hs' : (s - 1) + 1 = s := Nat.sub_add_cancel hs
  simpa [hs'] using hgen (s - 1)

/-- **Pure-`ℕ` Falling-Factorial Power Convexity Bound (`nat_falling_factorial_convexity`):**
for any `U : Finset α`, `f : α → ℕ`, and `s ≥ 1`,
`((∑ u ∈ U, f u) - (s - 1) * U.card) ^ s ≤ U.card ^ (s - 1) * (Nat.factorial s * ∑ u ∈ U, Nat.choose (f u) s)`. -/
theorem nat_falling_factorial_convexity {α : Type*} (U : Finset α) (f : α → ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    ((∑ u ∈ U, f u) - (s - 1) * U.card) ^ s ≤
      U.card ^ (s - 1) * (Nat.factorial s * ∑ u ∈ U, Nat.choose (f u) s) := by
  have htrunc : (∑ u ∈ U, f u) - (s - 1) * U.card ≤ ∑ u ∈ U, (f u - (s - 1)) := by
    rw [Nat.sub_le_iff_le_add]
    have hconst : (s - 1) * U.card = ∑ _u ∈ U, (s - 1) := by
      rw [sum_const, smul_eq_mul, mul_comm]
    rw [hconst, ← sum_add_distrib]
    exact sum_le_sum fun u _ => le_tsub_add
  calc ((∑ u ∈ U, f u) - (s - 1) * U.card) ^ s
      ≤ (∑ u ∈ U, (f u - (s - 1))) ^ s := Nat.pow_le_pow_left htrunc s
    _ ≤ U.card ^ (s - 1) * ∑ u ∈ U, (f u - (s - 1)) ^ s :=
        nat_finset_sum_pow_le U (fun u => f u - (s - 1)) hs
    _ ≤ U.card ^ (s - 1) * ∑ u ∈ U, Nat.descFactorial (f u) s :=
        Nat.mul_le_mul_left _ (sum_le_sum fun u _ => nat_sub_pow_le_descFactorial (f u) s)
    _ = U.card ^ (s - 1) * (Nat.factorial s * ∑ u ∈ U, Nat.choose (f u) s) := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun u _ => Nat.descFactorial_eq_factorial_mul_choose (f u) s

-- ============================================================================
-- Section 3: Full General `K_{t, s}`-Free Kővári–Sós–Turán Capstones
-- ============================================================================

/-- **Capstone 1 — Exact Binomial Kővári–Sós–Turán Bound (`kovari_sos_turan_Kst_exact_choose`):**
if every `s`-subset `S ⊆ V` has at most `t - 1` common neighbors in `U` (`K_{t, s}`-free), then
`∑ u ∈ U, Nat.choose (leftDeg V E u) s ≤ (t - 1) * Nat.choose V.card s`. -/
theorem kovari_sos_turan_Kst_exact_choose {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} {s t : ℕ}
    (hfree : ∀ S ∈ V.powersetCard s, commonNeighborsCard U E S ≤ t - 1) :
    ∑ u ∈ U, Nat.choose (leftDeg V E u) s ≤ (t - 1) * Nat.choose V.card s := by
  rw [bipartite_s_star_double_count]
  calc ∑ S ∈ V.powersetCard s, commonNeighborsCard U E S
      ≤ ∑ _S ∈ V.powersetCard s, (t - 1) := sum_le_sum hfree
    _ = (V.powersetCard s).card * (t - 1) := by rw [sum_const, smul_eq_mul]
    _ = (t - 1) * Nat.choose V.card s := by rw [Finset.card_powersetCard, mul_comm]

/-- **Balanced-Allocation Corollary (`kovari_sos_turan_Kst_balanced_choose`):**
under `E ⊆ U ×ˢ V` and `K_{t, s}`-freeness, writing `m = U.card`, `q = E.card / m`,
`r = E.card % m`, the exact discrete Jensen lower bound is at most `(t - 1) * Nat.choose V.card s`. -/
theorem kovari_sos_turan_Kst_balanced_choose {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} {s t : ℕ}
    (hE : E ⊆ U ×ˢ V)
    (hfree : ∀ S ∈ V.powersetCard s, commonNeighborsCard U E S ≤ t - 1) :
    (U.card - E.card % U.card) * Nat.choose (E.card / U.card) s +
        (E.card % U.card) * Nat.choose (E.card / U.card + 1) s ≤
      (t - 1) * Nat.choose V.card s := by
  have hj := nat_choose_balanced_jensen U (leftDeg V E) s
  dsimp only at hj
  rw [sum_leftDeg_eq_card hE] at hj
  exact hj.trans (kovari_sos_turan_Kst_exact_choose hfree)

/-- **Capstone 2 — Full General `K_{t, s}`-Free Kővári–Sós–Turán Power Bound (1954):**
for ALL `s ≥ 1`, `t : ℕ`, and any `K_{t, s}`-free bipartite edge set `E ⊆ U ×ˢ V`,
`(E.card - (s - 1) * U.card) ^ s ≤ (t - 1) * U.card ^ (s - 1) * Nat.descFactorial V.card s`. -/
theorem kovari_sos_turan_Kst_power_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} {s t : ℕ}
    (hs : 1 ≤ s)
    (hE : E ⊆ U ×ˢ V)
    (hfree : ∀ S ∈ V.powersetCard s, commonNeighborsCard U E S ≤ t - 1) :
    (E.card - (s - 1) * U.card) ^ s ≤
      (t - 1) * U.card ^ (s - 1) * Nat.descFactorial V.card s := by
  have hconv := nat_falling_factorial_convexity U (leftDeg V E) hs
  rw [sum_leftDeg_eq_card hE] at hconv
  have hchoose := kovari_sos_turan_Kst_exact_choose hfree
  calc (E.card - (s - 1) * U.card) ^ s
      ≤ U.card ^ (s - 1) * (Nat.factorial s * ∑ u ∈ U, Nat.choose (leftDeg V E u) s) := hconv
    _ ≤ U.card ^ (s - 1) * (Nat.factorial s * ((t - 1) * Nat.choose V.card s)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose)
    _ = (t - 1) * U.card ^ (s - 1) * (Nat.factorial s * Nat.choose V.card s) := by ring
    _ = (t - 1) * U.card ^ (s - 1) * Nat.descFactorial V.card s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]

/-- **Capstone 3 — Unipartite `SimpleGraph` Zarankiewicz / Kővári–Sós–Turán Theorem:**
if a finite simple graph `G` on `V` contains no complete bipartite `K_{t, s}` subgraph
(no disjoint `A, B : Finset V` with `A.card = t`, `B.card = s`, and all cross-edges present),
then for every `s ≥ 1`:
`(2 * G.edgeFinset.card - (s - 1) * Fintype.card V) ^ s ≤ (t - 1) * (Fintype.card V) ^ (s - 1) * Nat.descFactorial (Fintype.card V) s`. -/
theorem kovari_sos_turan_simpleGraph_zarankiewicz
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s)
    (hfree : ¬ ∃ (A B : Finset V),
      Disjoint A B ∧ A.card = t ∧ B.card = s ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    (2 * G.edgeFinset.card - (s - 1) * Fintype.card V) ^ s ≤
      (t - 1) * (Fintype.card V) ^ (s - 1) * Nat.descFactorial (Fintype.card V) s := by
  let E : Finset (V × V) := (univ ×ˢ univ).filter fun p => G.Adj p.1 p.2
  have hEsub : E ⊆ (univ : Finset V) ×ˢ (univ : Finset V) := filter_subset _ _
  have hmemE : ∀ u v : V, (u, v) ∈ E ↔ G.Adj u v := fun u v => by
    simp [E]
  have hdeg : ∀ u : V, leftDeg (univ : Finset V) E u = G.degree u := fun u => by
    unfold leftDeg
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [hmemE, SimpleGraph.mem_neighborFinset]
  have hEcard : E.card = 2 * G.edgeFinset.card := by
    rw [← sum_leftDeg_eq_card hEsub]
    calc ∑ u ∈ (univ : Finset V), leftDeg (univ : Finset V) E u
        = ∑ u : V, G.degree u := sum_congr rfl fun u _ => hdeg u
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hfreeBip : ∀ S ∈ (univ : Finset V).powersetCard s,
      commonNeighborsCard (univ : Finset V) E S ≤ t - 1 := by
    intro S hS
    have hScard : S.card = s := (mem_powersetCard.mp hS).2
    cases t with
    | zero =>
      exfalso
      exact hfree ⟨∅, S, disjoint_empty_left S, rfl, hScard, by simp⟩
    | succ t' =>
      by_contra hlt
      have hge : t' + 1 ≤ (commonNeighbors (univ : Finset V) E S).card := by
        simp only [Nat.add_sub_cancel] at hlt
        exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      obtain ⟨A, hAN, hAcard⟩ := Finset.exists_subset_card_eq hge
      have hmemN : ∀ a ∈ A, ∀ v ∈ S, G.Adj a v := fun a haA v hvS =>
        (hmemE a v).mp ((mem_commonNeighbors.mp (hAN haA)).2 v hvS)
      have hdisj : Disjoint A S := by
        rw [Finset.disjoint_left]
        intro a haA haS
        exact G.ne_of_adj (hmemN a haA a haS) rfl
      exact hfree ⟨A, S, hdisj, hAcard, hScard, hmemN⟩
  have hpow := kovari_sos_turan_Kst_power_bound hs hEsub hfreeBip
  simpa only [hEcard, card_univ] using hpow

end ExactFlickerTheorem.Research.PegBoardCircleBack3
