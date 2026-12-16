import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #144 — Avoiding Monotone 5-Term Arithmetic Progressions in `ℤ` (`ErdosProblems/195.lean`)

Full pure-discrete formalization of Adenwalla's (2022) upper bound `k ≤ 4` and Geneson's
(2019) upper bound `k ≤ 5` on Erdős Problem #195, closing BOTH unclaimed `research solved`
targets from `FormalConjectures/ErdosProblems/195.lean`:
- `erdos_195.variants.leq_4_bound` (`4 ≥ sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`), and
- `erdos_195.variants.leq_5_bound` (`5 ≥ sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`).

The explicit witness bijection `adenwallaEquiv : ℕ ≃ ℤ` interleaves octic-growth nonnegative
blocks `P_r = [L_r, L_{r+1})` and negative blocks `N_r = [-L_{r+1}, -L_r)` (`L_r = ∑_{j < r} 8^j`,
length `8^r = 2^(3r)`), each ordered by `3r`-bit reversal of `x mod 2^(3r)` with alternating
flips `flip(P_r) = (r % 2 == 1)` and `flip(N_r) = (r % 2 == 0)`.

Companion open conjecture `erdos_195` (determining whether the exact value is `3` or `4`)
remains explicitly **OPEN** and is not claimed here.
-/

open Finset

namespace PegBoard144_Erdos195AvoidMonotone5AP

/-! ### Part 1: Exact upstream `HasMonotoneAP` definitions -/

/-- A list `s` is a monotone arithmetic progression of length `l` with first term `a` and
difference `d` (either forward or reverse). -/
def List.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n => a + n • d) ∨
    s = (List.range l).reverse.map (fun n => a + n • d)

/-- A list `s` is a monotone arithmetic progression of length `l`. -/
def List.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, List.IsAPOfLengthWith s l a d

/-- A function `f : β → α` has a monotone `k`-term arithmetic progression if there is a strictly
increasing index list `l` whose image `l.map f` is a `k`-term arithmetic progression. -/
def HasMonotoneAP {α β : Type*} [AddCommMonoid α] [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, List.IsAPOfLength (l.map f) k ∧ l.Pairwise (· < ·)

/-- Downward monotonicity: if `f` has a monotone `k`-AP and `m ≤ k`, then `f` has a monotone `m`-AP. -/
lemma hasMonotoneAP_of_le {α β : Type*} [AddCommMonoid α] [Preorder β]
    {f : β → α} {m k : ℕ} (hmk : m ≤ k) (h : HasMonotoneAP f k) : HasMonotoneAP f m := by
  obtain ⟨l, ⟨a, d, hap⟩, hpw⟩ := h
  refine ⟨l.take m, ?_, List.Pairwise.take hpw⟩
  rw [List.map_take]
  rcases hap with hfwd | hrev
  · rw [hfwd, ← List.map_take, List.take_range, Nat.min_eq_left hmk]
    exact ⟨a, d, Or.inl rfl⟩
  · rw [hrev, ← List.map_take]
    have htake : (List.range k).reverse.take m =
        (List.range m).reverse.map (fun n => (k - m) + n) := by
      have hsplit : List.range k = List.range (k - m) ++ (List.range m).map (fun n => (k - m) + n) := by
        conv_lhs => rw [← Nat.sub_add_cancel hmk]
        exact List.range_add
      rw [hsplit, List.reverse_append, List.map_reverse, List.take_left' (by simp)]
    rw [htake, List.map_map]
    refine ⟨a + (k - m) • d, d, Or.inr ?_⟩
    congr 1; funext n; simp only [Function.comp_apply, add_nsmul, add_assoc]

/-! ### Part 2: Bit-reversal involution and 2-adic bit comparison -/

/-- `m`-bit reversal of `x mod 2^m`. -/
private def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x => (x % 2) * 2 ^ m + bitRev m (x / 2)

private lemma bitRev_lt : ∀ (m x : ℕ), bitRev m x < 2 ^ m
  | 0, _ => by simp [bitRev]
  | m + 1, x => by
      simp only [bitRev, pow_succ]
      have h1 := bitRev_lt m (x / 2)
      have h2 : (x % 2) * 2 ^ m ≤ 1 * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt x (by norm_num)))
      linarith

private lemma bitRev_involutive : ∀ (m x : ℕ), bitRev m (bitRev m x) = x % 2 ^ m
  | 0, _ => by simp [bitRev, Nat.mod_one]
  | m + 1, x => by
      have hrec : ∀ (k a b : ℕ), b < 2 ^ k →
          bitRev (k + 1) (a * 2 ^ k + b) = bitRev k b * 2 + a % 2 := by
        intro k; induction k with
        | zero =>
          intro a b hb
          have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
          subst hb0; simp [bitRev]
        | succ k ihk =>
          intro a b hb
          have hrew : a * 2 ^ (k + 1) + b = b + 2 * (a * 2 ^ k) := by rw [pow_succ]; ring
          have hm2 : (a * 2 ^ (k + 1) + b) % 2 = b % 2 := by rw [hrew, Nat.add_mul_mod_self_left]
          have hd2 : (a * 2 ^ (k + 1) + b) / 2 = a * 2 ^ k + b / 2 := by
            rw [hrew, Nat.add_mul_div_left _ _ (by norm_num), add_comm]
          have hbd : b / 2 < 2 ^ k := by rw [pow_succ] at hb; exact Nat.div_lt_of_lt_mul (by linarith)
          conv_lhs => rw [bitRev]
          rw [hm2, hd2, ihk a (b / 2) hbd]
          conv_rhs => rw [bitRev]
          rw [pow_succ]; ring
      change bitRev (m + 1) ((x % 2) * 2 ^ m + bitRev m (x / 2)) = x % 2 ^ (m + 1)
      rw [hrec m (x % 2) (bitRev m (x / 2)) (bitRev_lt m (x / 2)),
        bitRev_involutive m (x / 2), Nat.mod_mod, pow_succ, mul_comm (2 ^ m) 2, Nat.mod_mul]
      ring

private lemma bitRev_lt_of_bit_lt :
    ∀ {m t u v : ℕ}, t < m → u % 2 ^ t = v % 2 ^ t →
      (u / 2 ^ t) % 2 = 0 → (v / 2 ^ t) % 2 = 1 → bitRev m u < bitRev m v
  | 0, _, _, _, htm, _, _, _ => absurd htm (Nat.not_lt_zero _)
  | m + 1, 0, u, v, _, _, hu, hv => by
      simp only [pow_zero, Nat.div_one] at hu hv
      simp only [bitRev, hu, hv, zero_mul, zero_add, one_mul]
      linarith [bitRev_lt m (u / 2)]
  | m + 1, t + 1, u, v, htm, hmod, hu, hv => by
      have hm2 : u % 2 = v % 2 := by
        have h1 : (u % 2 ^ (t + 1)) % 2 = u % 2 := by rw [pow_succ', Nat.mod_mul_right_mod]
        have h2 : (v % 2 ^ (t + 1)) % 2 = v % 2 := by rw [pow_succ', Nat.mod_mul_right_mod]
        rw [← h1, ← h2, hmod]
      have hmd : (u / 2) % 2 ^ t = (v / 2) % 2 ^ t := by
        have h1 : (u % 2 ^ (t + 1)) / 2 = (u / 2) % 2 ^ t := by rw [pow_succ', Nat.mod_mul_right_div_self]
        have h2 : (v % 2 ^ (t + 1)) / 2 = (v / 2) % 2 ^ t := by rw [pow_succ', Nat.mod_mul_right_div_self]
        rw [← h1, ← h2, hmod]
      have hu' : ((u / 2) / 2 ^ t) % 2 = 0 := by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hu
      have hv' : ((v / 2) / 2 ^ t) % 2 = 1 := by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hv
      have hih := bitRev_lt_of_bit_lt (Nat.lt_of_succ_lt_succ htm) hmd hu' hv'
      simp only [bitRev, hm2]; linarith

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

private lemma v2_spec : ∀ n : ℕ, 0 < n → ∃ q : ℕ, n = 2 ^ v2 n * (2 * q + 1) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ k =>
      simp only [v2]
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hpos : 0 < (k + 1) / 2 := Nat.div_pos (by
          by_contra hlt; push Not at hlt; have hk0 : k = 0 := by linarith
          subst hk0; norm_num at hev) (by norm_num)
        obtain ⟨q, hq⟩ := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by norm_num)) hpos
        refine ⟨q, ?_⟩
        have hdiv : 2 * ((k + 1) / 2) = k + 1 := by linarith [Nat.div_add_mod (k + 1) 2]
        rw [pow_add, pow_one, mul_assoc, ← hq, hdiv]
      · simp only [hev, ↓reduceIte, pow_zero, one_mul]
        have hm1 : (k + 1) % 2 = 1 := le_antisymm
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) (Nat.pos_of_ne_zero hev)
        exact ⟨(k + 1) / 2, by linarith [Nat.div_add_mod (k + 1) 2]⟩

private lemma v2_lt_of_lt_pow {n m : ℕ} (hn : 0 < n) (hnm : n < 2 ^ m) : v2 n < m := by
  obtain ⟨q, hq⟩ := v2_spec n hn
  have h1 : 2 ^ v2 n ≤ n := by
    conv_rhs => rw [hq]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  by_contra hge; push Not at hge
  exact absurd (Nat.lt_of_le_of_lt h1 hnm) (not_lt_of_ge (Nat.pow_le_pow_right (by norm_num) hge))

private def intBit (t : ℕ) (x : ℤ) : ℕ :=
  ((x % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat / 2 ^ t) % 2

private lemma emod_pow_div_eq_intBit {m t : ℕ} (htm : t < m) (x : ℤ) :
    (((x % ((2 ^ m : ℕ) : ℤ)).toNat) / 2 ^ t) % 2 = intBit t x := by
  have h2m : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := m) (by norm_num)
  have h2t : (0 : ℤ) < ((2 ^ (t + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := t + 1) (by norm_num)
  have hdvd : ((2 ^ (t + 1) : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 htm
  have hnat : (x % ((2 ^ m : ℕ) : ℤ)).toNat % 2 ^ (t + 1) = (x % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat := by
    suffices h : (((x % ((2 ^ m : ℕ) : ℤ)).toNat % 2 ^ (t + 1) : ℕ) : ℤ) =
        (((x % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) by exact_mod_cast h
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2m)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2t)), Int.emod_emod_of_dvd x hdvd]
  unfold intBit
  rw [← hnat, pow_succ', Nat.mod_mul_left_div_self, Nat.mod_mod]

private lemma intBit_add_step {x d : ℤ} (hd : d ≠ 0) :
    let t := v2 d.natAbs
    x % ((2 ^ t : ℕ) : ℤ) = (x + d) % ((2 ^ t : ℕ) : ℤ) ∧ intBit t (x + d) = 1 - intBit t x := by
  intro t
  obtain ⟨q, hq⟩ := v2_spec d.natAbs (Int.natAbs_pos.mpr hd)
  have hd_eq : d = ((2 ^ t : ℕ) : ℤ) * (2 * q + 1) ∨ d = -(((2 ^ t : ℕ) : ℤ) * (2 * q + 1)) := by
    rcases Int.natAbs_eq d with h | h
    · left; rw [h, hq]; push_cast; ring
    · right; rw [h, hq]; push_cast; ring
  have hmod_t : x % ((2 ^ t : ℕ) : ℤ) = (x + d) % ((2 ^ t : ℕ) : ℤ) := by
    rcases hd_eq with h | h
    · rw [h, Int.add_mul_emod_self_left]
    · rw [h, show x + -(((2 ^ t : ℕ) : ℤ) * (2 * q + 1)) = x + ((2 ^ t : ℕ) : ℤ) * (-(2 * q + 1)) by ring,
        Int.add_mul_emod_self_left]
  refine ⟨hmod_t, ?_⟩
  have hmod_t1 : (x + d) % ((2 ^ (t + 1) : ℕ) : ℤ) = (x + ((2 ^ t : ℕ) : ℤ)) % ((2 ^ (t + 1) : ℕ) : ℤ) := by
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    rcases hd_eq with h | h
    · exact ⟨(q : ℤ), by rw [h, pow_succ]; push_cast; ring⟩
    · exact ⟨-(q : ℤ) - 1, by rw [h, pow_succ]; push_cast; ring⟩
  unfold intBit; rw [hmod_t1]
  have h2t1 : (0 : ℤ) < ((2 ^ (t + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := t + 1) (by norm_num)
  have hnn : 0 ≤ x % ((2 ^ (t + 1) : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt h2t1)
  set r : ℕ := (x % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat
  have hr_lt : r < 2 ^ (t + 1) := by
    have : (r : ℤ) < ((2 ^ (t + 1) : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hnn]; exact Int.emod_lt_of_pos x h2t1
    exact_mod_cast this
  have hsh : ((x + ((2 ^ t : ℕ) : ℤ)) % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat = (r + 2 ^ t) % 2 ^ (t + 1) := by
    suffices h : ((((x + ((2 ^ t : ℕ) : ℤ)) % ((2 ^ (t + 1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
        (((r + 2 ^ t) % 2 ^ (t + 1) : ℕ) : ℤ) by exact_mod_cast h
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2t1)), Int.natCast_emod, Nat.cast_add,
      Int.toNat_of_nonneg hnn, Int.add_emod (x % _), Int.emod_emod, ← Int.add_emod]
  rw [hsh]
  have h2t_pos : 0 < 2 ^ t := Nat.pow_pos (by norm_num)
  by_cases hlt : r < 2 ^ t
  · have hsum_lt : r + 2 ^ t < 2 ^ (t + 1) := by rw [pow_succ]; linarith
    rw [Nat.mod_eq_of_lt hsum_lt, Nat.div_eq_of_lt hlt, Nat.add_div_right r h2t_pos,
      Nat.div_eq_of_lt hlt]
  · have hge : 2 ^ t ≤ r := le_of_not_gt hlt
    have hsub_lt : r - 2 ^ t < 2 ^ t := by rw [pow_succ] at hr_lt; linarith [Nat.sub_add_cancel hge]
    have hmod_r : (r + 2 ^ t) % 2 ^ (t + 1) = r - 2 ^ t := by
      have h1 : r + 2 ^ t = (r - 2 ^ t) + 2 ^ (t + 1) := by rw [pow_succ]; linarith [Nat.sub_add_cancel hge]
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; linarith)]
    have hdiv_r : r / 2 ^ t = 1 := by
      rw [← Nat.sub_add_cancel hge, Nat.add_div_right _ h2t_pos, Nat.div_eq_of_lt hsub_lt]
    rw [hmod_r, Nat.div_eq_of_lt hsub_lt, hdiv_r]

/-! ### Part 3: Octic block geometry and explicit bijection `adenwallaEquiv : ℕ ≃ ℤ` -/

private def octL (r : ℕ) : ℕ := ∑ j ∈ Finset.range r, 8 ^ j

private lemma octL_succ (r : ℕ) : octL (r + 1) = octL r + 8 ^ r := Finset.sum_range_succ _ r

private lemma seven_mul_octL (r : ℕ) : 7 * octL r + 1 = 8 ^ r := by
  induction r with
  | zero => simp [octL]
  | succ r ih => rw [octL_succ, pow_succ]; linarith

private lemma octL_succ_eq (r : ℕ) : octL (r + 1) = 8 * octL r + 1 := by
  rw [octL_succ]; linarith [seven_mul_octL r]

private lemma octL_strictMono : StrictMono octL :=
  strictMono_nat_of_lt_succ fun r => by rw [octL_succ]; linarith [Nat.pow_pos (a := 8) (n := r) (by norm_num)]

private def findBlockAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, y => if octL fuel ≤ y then fuel else findBlockAux fuel y

private lemma findBlockAux_spec :
    ∀ (fuel y : ℕ), y < octL fuel → octL (findBlockAux fuel y) ≤ y ∧ y < octL (findBlockAux fuel y + 1)
  | 0, y, hy => absurd hy (by simp [octL])
  | fuel + 1, y, hy => by
      simp only [findBlockAux]
      split_ifs with hle
      · exact ⟨hle, hy⟩
      · exact findBlockAux_spec fuel y (lt_of_not_ge hle)

private lemma lt_octL_succ (y : ℕ) : y < octL (y + 1) := by
  induction y with
  | zero => simp [octL]
  | succ k ih => rw [octL_succ]; linarith [Nat.one_le_pow (k + 1) 8 (by norm_num)]

private def octBlock (y : ℕ) : ℕ := findBlockAux (y + 1) y

private lemma octBlock_spec (y : ℕ) : octL (octBlock y) ≤ y ∧ y < octL (octBlock y + 1) :=
  findBlockAux_spec (y + 1) y (lt_octL_succ y)

private lemma octBlock_unique {y r : ℕ} (hlo : octL r ≤ y) (hhi : y < octL (r + 1)) : octBlock y = r := by
  have ⟨h1, h2⟩ := octBlock_spec y
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [octL_strictMono.monotone (show octBlock y + 1 ≤ r from hlt)]
  · linarith [octL_strictMono.monotone (show r + 1 ≤ octBlock y from hgt)]

private def posInBlock (m : ℕ) (flip : Bool) (x : ℤ) : ℕ :=
  let p := bitRev m (x % ((2 ^ m : ℕ) : ℤ)).toNat
  if flip then 2 ^ m - 1 - p else p

private lemma posInBlock_lt (m : ℕ) (flip : Bool) (x : ℤ) : posInBlock m flip x < 2 ^ m := by
  unfold posInBlock; have hp := bitRev_lt m (x % ((2 ^ m : ℕ) : ℤ)).toNat
  cases flip
  · simpa using hp
  · simp only [↓reduceIte]
    linarith [Nat.sub_add_cancel (Nat.one_le_pow m 2 (by norm_num)),
      Nat.sub_le (2 ^ m - 1) (bitRev m (x % ((2 ^ m : ℕ) : ℤ)).toNat)]

private def invPosInBlock (start : ℤ) (m : ℕ) (flip : Bool) (pos : ℕ) : ℤ :=
  let u : ℕ := bitRev m (if flip then 2 ^ m - 1 - pos else pos)
  start + ((u : ℤ) - start) % ((2 ^ m : ℕ) : ℤ)

private lemma invPosInBlock_left_inv (start : ℤ) (m : ℕ) (flip : Bool) (x : ℤ)
    (hlo : start ≤ x) (hhi : x < start + ((2 ^ m : ℕ) : ℤ)) :
    invPosInBlock start m flip (posInBlock m flip x) = x := by
  have h2m : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := m) (by norm_num)
  have hfi : (if flip then 2 ^ m - 1 - posInBlock m flip x else posInBlock m flip x) =
      bitRev m (x % ((2 ^ m : ℕ) : ℤ)).toNat := by
    unfold posInBlock; cases flip
    · rfl
    · simp only [↓reduceIte]
      exact Nat.sub_sub_self (Nat.le_sub_one_of_lt (bitRev_lt m _))
  unfold invPosInBlock; dsimp only; rw [hfi, bitRev_involutive]
  have hnn : 0 ≤ x % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt h2m)
  have hlt : (x % ((2 ^ m : ℕ) : ℤ)).toNat < 2 ^ m := by
    have : ((x % ((2 ^ m : ℕ) : ℤ)).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; exact Int.emod_lt_of_pos x h2m
    exact_mod_cast this
  rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
    Int.emod_eq_of_lt (by linarith) (by linarith)]; ring

private lemma invPosInBlock_bounds (start : ℤ) (m : ℕ) (flip : Bool) (pos : ℕ) :
    start ≤ invPosInBlock start m flip pos ∧ invPosInBlock start m flip pos < start + ((2 ^ m : ℕ) : ℤ) := by
  have h2m : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := m) (by norm_num)
  unfold invPosInBlock; dsimp only
  exact ⟨by linarith [Int.emod_nonneg (((bitRev m (if flip then 2 ^ m - 1 - pos else pos) : ℕ) : ℤ) - start) (ne_of_gt h2m)],
    by linarith [Int.emod_lt_of_pos (((bitRev m (if flip then 2 ^ m - 1 - pos else pos) : ℕ) : ℤ) - start) h2m]⟩

private lemma invPosInBlock_right_inv (start : ℤ) (m : ℕ) (flip : Bool) (pos : ℕ) (hpos : pos < 2 ^ m) :
    posInBlock m flip (invPosInBlock start m flip pos) = pos := by
  let p := if flip then 2 ^ m - 1 - pos else pos
  have hp_lt : p < 2 ^ m := by
    dsimp only [p]; cases flip
    · simpa using hpos
    · simp only [↓reduceIte]
      linarith [Nat.sub_add_cancel (Nat.one_le_pow m 2 (by norm_num)), Nat.sub_le (2 ^ m - 1) pos]
  have hmod : (invPosInBlock start m flip pos) % ((2 ^ m : ℕ) : ℤ) = ((bitRev m p : ℕ) : ℤ) := by
    unfold invPosInBlock; dsimp only
    change (start + ((bitRev m p : ℤ) - start) % ((2 ^ m : ℕ) : ℤ)) % ((2 ^ m : ℕ) : ℤ) = _
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, show start + ((bitRev m p : ℤ) - start) = (bitRev m p : ℤ) by ring]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast bitRev_lt m p)
  unfold posInBlock; rw [hmod, Int.toNat_natCast, bitRev_involutive, Nat.mod_eq_of_lt hp_lt]
  dsimp only [p]; cases flip
  · rfl
  · simp only [↓reduceIte]; exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hpos)

private def zBlockIdx (x : ℤ) : ℕ :=
  if 0 ≤ x then 2 * octBlock x.toNat else 2 * octBlock (-x - 1).toNat + 1

private def encodeZ (x : ℤ) : ℕ :=
  if 0 ≤ x then
    let r := octBlock x.toNat
    2 * octL r + posInBlock (3 * r) (r % 2 == 1) x
  else
    let r := octBlock (-x - 1).toNat
    2 * octL r + 8 ^ r + posInBlock (3 * r) (r % 2 == 0) x

private def decodeZ (n : ℕ) : ℤ :=
  let r := octBlock (n / 2)
  let off := n - 2 * octL r
  if off < 8 ^ r then invPosInBlock (octL r : ℤ) (3 * r) (r % 2 == 1) off
  else invPosInBlock (-(octL (r + 1) : ℤ)) (3 * r) (r % 2 == 0) (off - 8 ^ r)

private lemma two_pow_three_mul (r : ℕ) : 2 ^ (3 * r) = 8 ^ r := by rw [pow_mul]; norm_num

private lemma encodeZ_decodeZ (n : ℕ) : encodeZ (decodeZ n) = n := by
  set r := octBlock (n / 2); have ⟨hlo, hhi⟩ := octBlock_spec (n / 2)
  have hn_lo : 2 * octL r ≤ n := by linarith [Nat.div_add_mod n 2, Nat.zero_le (n % 2)]
  have hn_hi : n < 2 * octL (r + 1) := by linarith [Nat.div_add_mod n 2, Nat.mod_lt n (by norm_num : 0 < 2)]
  set off := n - 2 * octL r
  have hoff_lt2 : off < 2 * 8 ^ r := by rw [octL_succ] at hn_hi; linarith [Nat.sub_add_cancel hn_lo]
  unfold decodeZ; dsimp only
  by_cases hlt : off < 8 ^ r
  · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have hb := invPosInBlock_bounds (octL r : ℤ) (3 * r) (r % 2 == 1) off; rw [two_pow_three_mul] at hb
    set x := invPosInBlock (octL r : ℤ) (3 * r) (r % 2 == 1) off
    have hx_nn : 0 ≤ x := le_trans (Nat.cast_nonneg _) hb.1
    have hr_eq : octBlock x.toNat = r := octBlock_unique
      (by have : ((octL r : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by rw [Int.toNat_of_nonneg hx_nn]; exact hb.1
          exact_mod_cast this)
      (by have : (x.toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg hx_nn, octL_succ]; push_cast; exact hb.2
          exact_mod_cast this)
    unfold encodeZ; simp only [hx_nn, ↓reduceIte, hr_eq]
    rw [invPosInBlock_right_inv _ _ _ _ (by rw [two_pow_three_mul]; exact hlt)]
    exact Nat.add_sub_of_le hn_lo
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    have hge : 8 ^ r ≤ off := le_of_not_gt hlt
    have hb := invPosInBlock_bounds (-(octL (r + 1) : ℤ)) (3 * r) (r % 2 == 0) (off - 8 ^ r)
    rw [two_pow_three_mul] at hb
    set x := invPosInBlock (-(octL (r + 1) : ℤ)) (3 * r) (r % 2 == 0) (off - 8 ^ r)
    have hhi_neg : x < -(octL r : ℤ) := by
      have : -(octL (r + 1) : ℤ) + ((8 ^ r : ℕ) : ℤ) = -(octL r : ℤ) := by rw [octL_succ]; push_cast; ring
      linarith [hb.2]
    have hx_neg : ¬ 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℤ) (octL r)]
    have hnn : 0 ≤ -x - 1 := by linarith
    have hr_eq : octBlock (-x - 1).toNat = r := octBlock_unique
      (by have : ((octL r : ℕ) : ℤ) ≤ ((-x - 1).toNat : ℤ) := by rw [Int.toNat_of_nonneg hnn]; linarith
          exact_mod_cast this)
      (by have : ((-x - 1).toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hnn]; linarith [hb.1]
          exact_mod_cast this)
    unfold encodeZ; simp only [hx_neg, ↓reduceIte, hr_eq]
    rw [invPosInBlock_right_inv _ _ _ _ (by rw [two_pow_three_mul]; linarith [Nat.sub_add_cancel hge])]
    linarith [Nat.sub_add_cancel hge, Nat.sub_add_cancel hn_lo]

private lemma decodeZ_encodeZ (x : ℤ) : decodeZ (encodeZ x) = x := by
  unfold encodeZ
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]; set r := octBlock x.toNat; have ⟨hlo, hhi⟩ := octBlock_spec x.toNat
    have hp_lt : posInBlock (3 * r) (r % 2 == 1) x < 8 ^ r := by rw [← two_pow_three_mul]; exact posInBlock_lt _ _ _
    set n := 2 * octL r + posInBlock (3 * r) (r % 2 == 1) x
    have hr_eq : octBlock (n / 2) = r := octBlock_unique
      (by dsimp only [n]; rw [Nat.mul_add_div (by norm_num)]; exact Nat.le_add_right _ _)
      (Nat.div_lt_of_lt_mul (by dsimp only [n]; rw [octL_succ]; linarith))
    unfold decodeZ; dsimp only; rw [hr_eq, show n - 2 * octL r = posInBlock (3 * r) (r % 2 == 1) x from Nat.add_sub_cancel_left _ _]
    simp only [hp_lt, ↓reduceIte]
    refine invPosInBlock_left_inv (octL r : ℤ) (3 * r) (r % 2 == 1) x ?_ ?_
    · have : ((octL r : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by exact_mod_cast hlo
      rwa [Int.toNat_of_nonneg hx] at this
    · rw [two_pow_three_mul]; have : (x.toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by exact_mod_cast hhi
      rw [Int.toNat_of_nonneg hx, octL_succ] at this; push_cast at this ⊢; exact this
  · simp only [hx, ↓reduceIte]; set r := octBlock (-x - 1).toNat; have ⟨hlo, hhi⟩ := octBlock_spec (-x - 1).toNat
    have hp_lt : posInBlock (3 * r) (r % 2 == 0) x < 8 ^ r := by rw [← two_pow_three_mul]; exact posInBlock_lt _ _ _
    set n := 2 * octL r + 8 ^ r + posInBlock (3 * r) (r % 2 == 0) x
    have hr_eq : octBlock (n / 2) = r := octBlock_unique
      ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by dsimp only [n]; linarith))
      (Nat.div_lt_of_lt_mul (by dsimp only [n]; rw [octL_succ]; linarith))
    unfold decodeZ; dsimp only; rw [hr_eq, show n - 2 * octL r = 8 ^ r + posInBlock (3 * r) (r % 2 == 0) x by
      dsimp only [n]; rw [add_assoc, Nat.add_sub_cancel_left]]
    have hnl : ¬ 8 ^ r + posInBlock (3 * r) (r % 2 == 0) x < 8 ^ r := by linarith
    simp only [hnl, ↓reduceIte, Nat.add_sub_cancel_left]; have hnn : 0 ≤ -x - 1 := by linarith
    refine invPosInBlock_left_inv (-(octL (r + 1) : ℤ)) (3 * r) (r % 2 == 0) x ?_ ?_
    · have : ((-x - 1).toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by exact_mod_cast hhi
      rw [Int.toNat_of_nonneg hnn] at this; linarith
    · rw [two_pow_three_mul]; have : ((octL r : ℕ) : ℤ) ≤ ((-x - 1).toNat : ℤ) := by exact_mod_cast hlo
      rw [Int.toNat_of_nonneg hnn] at this; rw [octL_succ]; push_cast; linarith

/-- Explicit bijection `adenwallaEquiv : ℕ ≃ ℤ` avoiding every monotone 5-term AP. -/
def adenwallaEquiv : ℕ ≃ ℤ where
  toFun := decodeZ
  invFun := encodeZ
  left_inv := encodeZ_decodeZ
  right_inv := decodeZ_encodeZ

/-! ### Part 4: Unified bit-flip lemma and proof of zero monotone 5-APs -/

private lemma pos_bounds {z : ℤ} {r : ℕ} (hz : 0 ≤ z) (hr : octBlock z.toNat = r) :
    (octL r : ℤ) ≤ z ∧ z < (octL (r + 1) : ℤ) := by
  have ⟨h1, h2⟩ := octBlock_spec z.toNat; rw [hr] at h1 h2
  have h1' : ((octL r : ℕ) : ℤ) ≤ (z.toNat : ℤ) := by exact_mod_cast h1
  have h2' : (z.toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  rw [Int.toNat_of_nonneg hz] at h1' h2'; exact ⟨h1', h2'⟩

private lemma neg_bounds {z : ℤ} {r : ℕ} (hz : ¬ 0 ≤ z) (hr : octBlock (-z - 1).toNat = r) :
    -(octL (r + 1) : ℤ) ≤ z ∧ z < -(octL r : ℤ) := by
  have hnn : 0 ≤ -z - 1 := by linarith
  have ⟨h1, h2⟩ := octBlock_spec (-z - 1).toNat; rw [hr] at h1 h2
  have h1' : ((octL r : ℕ) : ℤ) ≤ ((-z - 1).toNat : ℤ) := by exact_mod_cast h1
  have h2' : ((-z - 1).toNat : ℤ) < ((octL (r + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  rw [Int.toNat_of_nonneg hnn] at h1' h2'; exact ⟨by linarith, by linarith⟩

private lemma pos_ge_block {z : ℤ} {r : ℕ} (hz : (octL r : ℤ) ≤ z) : r ≤ octBlock z.toNat := by
  have hb := (pos_bounds (le_trans (Nat.cast_nonneg _) hz) rfl).2
  have hlt : octL r < octL (octBlock z.toNat + 1) := by
    have : ((octL r : ℕ) : ℤ) < ((octL (octBlock z.toNat + 1) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  exact Nat.le_of_lt_succ (octL_strictMono.lt_iff_lt.mp hlt)

private lemma neg_ge_block {z : ℤ} {r : ℕ} (hz : z < -(octL r : ℤ)) : r ≤ octBlock (-z - 1).toNat := by
  have hb := (neg_bounds (by linarith [Nat.cast_nonneg (α := ℤ) (octL r)]) rfl).1
  have hlt : octL r < octL (octBlock (-z - 1).toNat + 1) := by
    have : ((octL r : ℕ) : ℤ) < ((octL (octBlock (-z - 1).toNat + 1) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  exact Nat.le_of_lt_succ (octL_strictMono.lt_iff_lt.mp hlt)

private lemma ne_one_sub_self {a : ℕ} (ha : a < 2) (h : 1 - a = a) : False := by
  by_cases h0 : a = 0
  · rw [h0] at h; norm_num at h
  · have h1 : a = 1 := le_antisymm (Nat.le_of_lt_succ ha) (Nat.pos_of_ne_zero h0)
    rw [h1] at h; norm_num at h

private lemma zBlockIdx_le_of_encodeZ_lt {x y : ℤ} (h : encodeZ x < encodeZ y) :
    zBlockIdx x ≤ zBlockIdx y := by
  have hr : ∀ z : ℤ,
      (0 ≤ z → 2 * octL (octBlock z.toNat) ≤ encodeZ z ∧ encodeZ z < 2 * octL (octBlock z.toNat) + 8 ^ octBlock z.toNat) ∧
      (¬ 0 ≤ z → 2 * octL (octBlock (-z - 1).toNat) + 8 ^ octBlock (-z - 1).toNat ≤ encodeZ z ∧
        encodeZ z < 2 * octL (octBlock (-z - 1).toNat + 1)) := fun z =>
    ⟨fun hz => by
      unfold encodeZ; simp only [hz, ↓reduceIte]
      have hp := posInBlock_lt (3 * octBlock z.toNat) (octBlock z.toNat % 2 == 1) z; rw [two_pow_three_mul] at hp
      exact ⟨Nat.le_add_right _ _, by linarith⟩,
     fun hz => by
      unfold encodeZ; simp only [hz, ↓reduceIte]
      have hp := posInBlock_lt (3 * octBlock (-z - 1).toNat) (octBlock (-z - 1).toNat % 2 == 0) z
      rw [two_pow_three_mul] at hp; rw [octL_succ]; exact ⟨Nat.le_add_right _ _, by linarith⟩⟩
  by_contra hgt; push Not at hgt; unfold zBlockIdx at hgt
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ↓reduceIte] at hgt
  · have hL := octL_strictMono.monotone (show octBlock y.toNat + 1 ≤ octBlock x.toNat by linarith)
    rw [octL_succ] at hL; linarith [(hr x).1 hx, (hr y).1 hy]
  · have hL := octL_strictMono.monotone (show octBlock (-y - 1).toNat + 1 ≤ octBlock x.toNat by linarith)
    linarith [(hr x).1 hx, (hr y).2 hy]
  · have hle : octBlock y.toNat ≤ octBlock (-x - 1).toNat := by linarith
    have hL := octL_strictMono.monotone hle
    have h8 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 8) hle
    linarith [(hr x).2 hx, (hr y).1 hy]
  · have hL := octL_strictMono.monotone (show octBlock (-y - 1).toNat + 1 ≤ octBlock (-x - 1).toNat by linarith)
    linarith [(hr x).2 hx, (hr y).2 hy, Nat.pow_pos (a := 8) (n := octBlock (-x - 1).toNat) (by norm_num)]

/-- Unified bit-orientation lemma inside any `2^m`-block: if `0 < |y - x| < 2^m` and
`posInBlock m flip x < posInBlock m flip y`, then `intBit (v2 (y - x).natAbs) x` equals
`0` when `flip = false` and `1` when `flip = true`. -/
private lemma block_pair_bit {m : ℕ} {flip : Bool} {x y : ℤ}
    (hne : x ≠ y) (habs : (y - x).natAbs < 2 ^ m)
    (hpos_lt : posInBlock m flip x < posInBlock m flip y) :
    intBit (v2 (y - x).natAbs) x = if flip then 1 else 0 := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have ht_lt : v2 (y - x).natAbs < m := v2_lt_of_lt_pow (Int.natAbs_pos.mpr hd) habs
  have ⟨hmod_t, hflip_bit⟩ := intBit_add_step (x := x) hd
  rw [add_sub_cancel] at hmod_t hflip_bit
  set u := (x % ((2 ^ m : ℕ) : ℤ)).toNat; set v := (y % ((2 ^ m : ℕ) : ℤ)).toNat
  have huv_mod : u % 2 ^ v2 (y - x).natAbs = v % 2 ^ v2 (y - x).natAbs := by
    have hdvd : ((2 ^ v2 (y - x).natAbs : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_of_lt ht_lt)
    have h2m : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := m) (by norm_num)
    suffices h : ((u % 2 ^ v2 (y - x).natAbs : ℕ) : ℤ) = ((v % 2 ^ v2 (y - x).natAbs : ℕ) : ℤ) by exact_mod_cast h
    rw [Int.natCast_emod, Int.natCast_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt h2m)),
      Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt h2m)),
      Int.emod_emod_of_dvd x hdvd, Int.emod_emod_of_dvd y hdvd, hmod_t]
  have hu : (u / 2 ^ v2 (y - x).natAbs) % 2 = intBit (v2 (y - x).natAbs) x := emod_pow_div_eq_intBit ht_lt x
  have hv : (v / 2 ^ v2 (y - x).natAbs) % 2 = 1 - intBit (v2 (y - x).natAbs) x := by
    rw [emod_pow_div_eq_intBit ht_lt y, hflip_bit]
  have hbit_lt : intBit (v2 (y - x).natAbs) x < 2 := Nat.mod_lt _ (by norm_num)
  cases flip
  · unfold posInBlock at hpos_lt; simp only [Bool.false_eq_true, ↓reduceIte] at hpos_lt ⊢
    change bitRev m u < bitRev m v at hpos_lt
    by_contra hne0
    have hge1 : 1 ≤ intBit (v2 (y - x).natAbs) x := Nat.pos_of_ne_zero hne0
    have hb1 : intBit (v2 (y - x).natAbs) x = 1 := by linarith
    rw [hb1] at hu hv
    linarith [bitRev_lt_of_bit_lt ht_lt huv_mod.symm (by simpa using hv) hu]
  · unfold posInBlock at hpos_lt; simp only [↓reduceIte] at hpos_lt ⊢
    change 2 ^ m - 1 - bitRev m u < 2 ^ m - 1 - bitRev m v at hpos_lt
    have hrev_gt : bitRev m v < bitRev m u := by
      have hlu := Nat.le_sub_one_of_lt (bitRev_lt m u)
      have hlv := Nat.le_sub_one_of_lt (bitRev_lt m v)
      linarith [Nat.sub_add_cancel hlu, Nat.sub_add_cancel hlv]
    by_contra hne1
    have hlt1 : intBit (v2 (y - x).natAbs) x < 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hbit_lt) hne1
    have hb0 : intBit (v2 (y - x).natAbs) x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1)
    rw [hb0] at hu hv
    linarith [bitRev_lt_of_bit_lt ht_lt huv_mod hu (by simpa using hv)]

private lemma pos_pair_bit {x y : ℤ} {r : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hrx : octBlock x.toNat = r) (hry : octBlock y.toNat = r)
    (hne : x ≠ y) (hlt : encodeZ x < encodeZ y) :
    intBit (v2 (y - x).natAbs) x = r % 2 := by
  have hbx := pos_bounds hx hrx; have hby := pos_bounds hy hry
  have hstep : (octL (r + 1) : ℤ) = (octL r : ℤ) + ((8 ^ r : ℕ) : ℤ) := by rw [octL_succ]; push_cast; ring
  have habs : (y - x).natAbs < 2 ^ (3 * r) := by
    rw [two_pow_three_mul]
    have : ((y - x).natAbs : ℤ) < ((8 ^ r : ℕ) : ℤ) := by
      rcases Int.natAbs_eq (y - x) with h | h <;> linarith
    exact_mod_cast this
  have hpos : posInBlock (3 * r) (r % 2 == 1) x < posInBlock (3 * r) (r % 2 == 1) y := by
    unfold encodeZ at hlt; simp only [hx, hy, ↓reduceIte, hrx, hry] at hlt; linarith
  have hb := block_pair_bit hne habs hpos
  have hr2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : r % 2 = 0
  · rw [h0] at hb ⊢; simpa using hb
  · have hge1 : 1 ≤ r % 2 := Nat.pos_of_ne_zero h0
    have h1 : r % 2 = 1 := by linarith
    rw [h1] at hb ⊢; simpa using hb

private lemma neg_pair_bit {x y : ℤ} {r : ℕ}
    (hx : ¬ 0 ≤ x) (hy : ¬ 0 ≤ y)
    (hrx : octBlock (-x - 1).toNat = r) (hry : octBlock (-y - 1).toNat = r)
    (hne : x ≠ y) (hlt : encodeZ x < encodeZ y) :
    intBit (v2 (y - x).natAbs) x = 1 - r % 2 := by
  have hbx := neg_bounds hx hrx; have hby := neg_bounds hy hry
  have hstep : (octL (r + 1) : ℤ) = (octL r : ℤ) + ((8 ^ r : ℕ) : ℤ) := by rw [octL_succ]; push_cast; ring
  have habs : (y - x).natAbs < 2 ^ (3 * r) := by
    rw [two_pow_three_mul]
    have : ((y - x).natAbs : ℤ) < ((8 ^ r : ℕ) : ℤ) := by
      rcases Int.natAbs_eq (y - x) with h | h <;> linarith
    exact_mod_cast this
  have hpos : posInBlock (3 * r) (r % 2 == 0) x < posInBlock (3 * r) (r % 2 == 0) y := by
    unfold encodeZ at hlt; simp only [hx, hy, ↓reduceIte, hrx, hry] at hlt; linarith
  have hb := block_pair_bit hne habs hpos
  have hr2 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : r % 2 = 0
  · rw [h0] at hb ⊢; simpa using hb
  · have hge1 : 1 ≤ r % 2 := Nat.pos_of_ne_zero h0
    have h1 : r % 2 = 1 := by linarith
    rw [h1] at hb ⊢; simpa using hb

private lemma no_3ap_in_same_block {x d : ℤ} (hd : d ≠ 0)
    (h12 : encodeZ x < encodeZ (x + d)) (h23 : encodeZ (x + d) < encodeZ (x + 2 * d))
    (hb : zBlockIdx x = zBlockIdx (x + 2 * d)) : False := by
  have hb1 : zBlockIdx x = zBlockIdx (x + d) := by
    linarith [zBlockIdx_le_of_encodeZ_lt h12, zBlockIdx_le_of_encodeZ_lt h23]
  have hflip := (intBit_add_step (x := x) hd).2
  have hbit_lt : intBit (v2 d.natAbs) x < 2 := Nat.mod_lt _ (by norm_num)
  have hpar_eq : ∀ {a b : ℤ}, zBlockIdx a = zBlockIdx b → (0 ≤ a ↔ 0 ≤ b) := by
    intro a b heq; unfold zBlockIdx at heq
    by_cases ha : 0 ≤ a <;> by_cases hb' : 0 ≤ b <;> simp only [ha, hb', ↓reduceIte] at heq
    · exact iff_of_true ha hb'
    · exfalso; have hm := congrArg (· % 2) heq; norm_num [Nat.mul_mod_right, Nat.add_mod] at hm
    · exfalso; have hm := congrArg (· % 2) heq; norm_num [Nat.mul_mod_right, Nat.add_mod] at hm
    · exact iff_of_false ha hb'
  by_cases hx : 0 ≤ x
  · have h1 := (hpar_eq hb1).mp hx; have h2 := (hpar_eq hb).mp hx
    unfold zBlockIdx at hb1 hb; simp only [hx, h1, h2, ↓reduceIte] at hb1 hb
    set r := octBlock x.toNat
    have hr1 : octBlock (x + d).toNat = r := by linarith
    have hr2 : octBlock (x + 2 * d).toNat = r := by linarith
    have b1 : intBit (v2 (x + d - x).natAbs) x = r % 2 := pos_pair_bit hx h1 rfl hr1 (fun h => hd (by linarith)) h12
    have b2 := pos_pair_bit h1 h2 hr1 hr2 (fun h => hd (by linarith)) h23
    rw [show x + d - x = d by ring] at b1
    rw [show x + 2 * d - (x + d) = d by ring, hflip] at b2
    exact ne_one_sub_self hbit_lt (b2.trans b1.symm)
  · have h1 : ¬ 0 ≤ x + d := fun hm => hx ((hpar_eq hb1).mpr hm)
    have h2 : ¬ 0 ≤ x + 2 * d := fun hm => hx ((hpar_eq hb).mpr hm)
    unfold zBlockIdx at hb1 hb; simp only [hx, h1, h2, ↓reduceIte] at hb1 hb
    set r := octBlock (-x - 1).toNat
    have hr1 : octBlock (-(x + d) - 1).toNat = r := by linarith
    have hr2 : octBlock (-(x + 2 * d) - 1).toNat = r := by linarith
    have b1 : intBit (v2 (x + d - x).natAbs) x = 1 - r % 2 := neg_pair_bit hx h1 rfl hr1 (fun h => hd (by linarith)) h12
    have b2 := neg_pair_bit h1 h2 hr1 hr2 (fun h => hd (by linarith)) h23
    rw [show x + d - x = d by ring] at b1
    rw [show x + 2 * d - (x + d) = d by ring, hflip] at b2
    exact ne_one_sub_self hbit_lt (b2.trans b1.symm)

private lemma mod_two_succ (n : ℕ) : (n + 1) % 2 = 1 - n % 2 := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : n % 2 = 0
  · rw [Nat.add_mod, h0]
  · have hge1 : 1 ≤ n % 2 := Nat.pos_of_ne_zero h0
    rw [Nat.add_mod, show n % 2 = 1 by linarith]

private lemma octL_gap_contradiction {a b : ℕ} {D : ℤ}
    (hD_lt : D < (8 ^ a : ℤ)) (hD_ge : (octL b : ℤ) - (octL (a + 1) : ℤ) ≤ D) (hab : a < b) :
    b = a + 1 := by
  by_contra hne
  have hge2 : a + 2 ≤ b := Nat.lt_of_le_of_ne hab (Ne.symm hne)
  have hLb : (octL (a + 2) : ℤ) ≤ (octL b : ℤ) := by exact_mod_cast octL_strictMono.monotone hge2
  have hLstep : (octL (a + 2) : ℤ) = (octL (a + 1) : ℤ) + (8 ^ (a + 1) : ℤ) := by rw [octL_succ]; push_cast; ring
  have h8step : (8 ^ (a + 1) : ℤ) = 8 * (8 ^ a : ℤ) := by rw [pow_succ]; ring
  have h8pos : (0 : ℤ) < (8 ^ a : ℤ) := by exact_mod_cast Nat.pow_pos (a := 8) (n := a) (by norm_num)
  linarith

private lemma intBit_add_two_mul {d : ℤ} (hd : d ≠ 0) (z : ℤ) :
    intBit (v2 d.natAbs) (z + 2 * d) = intBit (v2 d.natAbs) z := by
  have h1 := (intBit_add_step (x := z) hd).2
  have h2 := (intBit_add_step (x := z + d) hd).2
  have hlt : intBit (v2 d.natAbs) z < 2 := Nat.mod_lt _ (by norm_num)
  rw [show z + d + d = z + 2 * d by ring, h1] at h2
  rw [h2, Nat.sub_sub_self (Nat.le_of_lt_succ hlt)]

private lemma no_5ap_neg {x1 x2 x3 x4 x5 d : ℤ} (hd_neg : d < 0)
    (hx2 : x2 = x1 + d) (hx3 : x3 = x1 + 2 * d) (hx4 : x4 = x1 + 3 * d) (hx5 : x5 = x1 + 4 * d)
    (henc12 : encodeZ x1 < encodeZ x2) (henc23 : encodeZ x2 < encodeZ x3)
    (henc34 : encodeZ x3 < encodeZ x4) (henc45 : encodeZ x4 < encodeZ x5) : False := by
  have hd_ne : d ≠ 0 := ne_of_lt hd_neg
  have hb12 := zBlockIdx_le_of_encodeZ_lt henc12
  have hb23 := zBlockIdx_le_of_encodeZ_lt henc23
  have hb34 := zBlockIdx_le_of_encodeZ_lt henc34
  have hb45 := zBlockIdx_le_of_encodeZ_lt henc45
  have hbit_2d := intBit_add_two_mul hd_ne
  have hbit_3d : ∀ z : ℤ, intBit (v2 d.natAbs) (z + 3 * d) = 1 - intBit (v2 d.natAbs) z := fun z => by
    have h2 := (intBit_add_step (x := z + 2 * d) hd_ne).2
    rw [show z + 2 * d + d = z + 3 * d by ring, hbit_2d z] at h2; exact h2
  have hx3_neg : ¬ 0 ≤ x3 := fun hx3_nn => by
    have hx2_nn : 0 ≤ x2 := (by linarith); have hx1_nn : 0 ≤ x1 := (by linarith)
    have hr12 := pos_ge_block (le_trans (pos_bounds hx2_nn rfl).1 (by linarith : x2 ≤ x1))
    have hr23 := pos_ge_block (le_trans (pos_bounds hx3_nn rfl).1 (by linarith : x3 ≤ x2))
    unfold zBlockIdx at hb12 hb23; simp only [hx1_nn, hx2_nn, hx3_nn, ↓reduceIte] at hb12 hb23
    exact no_3ap_in_same_block hd_ne (hx2 ▸ henc12) (hx2 ▸ hx3 ▸ henc23)
      (hx3 ▸ by unfold zBlockIdx; simp only [hx1_nn, hx3_nn, ↓reduceIte]; linarith)
  have hx4_neg : ¬ 0 ≤ x4 := (by linarith); have hx5_neg : ¬ 0 ≤ x5 := (by linarith)
  set n3 := octBlock (-x3 - 1).toNat; set n4 := octBlock (-x4 - 1).toNat; set n5 := octBlock (-x5 - 1).toNat
  have hn34 : n3 ≤ n4 := by unfold zBlockIdx at hb34; simp only [hx3_neg, hx4_neg, ↓reduceIte] at hb34; linarith
  have hn45 : n4 ≤ n5 := by unfold zBlockIdx at hb45; simp only [hx4_neg, hx5_neg, ↓reduceIte] at hb45; linarith
  have hno3 : ∀ (z0 z1 z2 z3 : ℤ), z1 = z0 + d → z2 = z0 + 2 * d → z3 = z0 + 3 * d →
      ¬ 0 ≤ z1 → ¬ 0 ≤ z2 → ¬ 0 ≤ z3 → zBlockIdx z0 ≤ zBlockIdx z1 →
      octBlock (-z1 - 1).toNat < octBlock (-z2 - 1).toNat →
      octBlock (-z2 - 1).toNat < octBlock (-z3 - 1).toNat → False := by
    intro z0 z1 z2 z3 hz1 hz2 hz3 hn1 hn2 hn3 hb01 h12 h23
    set a := octBlock (-z1 - 1).toNat; set b := octBlock (-z2 - 1).toNat; set c := octBlock (-z3 - 1).toNat
    have hLa : (octL (a + 1) : ℤ) ≤ (octL b : ℤ) := by exact_mod_cast octL_strictMono.monotone h12
    have hLb : (octL (b + 1) : ℤ) ≤ (octL c : ℤ) := by exact_mod_cast octL_strictMono.monotone h23
    have hLb1 : (octL (b + 1) : ℤ) = 8 * (octL b : ℤ) + 1 := by rw [octL_succ_eq]; push_cast; ring
    have hz0_ge : (octL b : ℤ) ≤ z0 := by linarith [neg_bounds (r := a) hn1 rfl, neg_bounds (r := c) hn3 rfl]
    have hz0_nn : 0 ≤ z0 := le_trans (Nat.cast_nonneg _) hz0_ge
    have hp0 := pos_ge_block hz0_ge
    unfold zBlockIdx at hb01; simp only [hz0_nn, hn1, ↓reduceIte] at hb01; linarith
  by_cases h34 : n3 = n4
  · have h45_lt : n4 < n5 := by
      by_contra heq; have h34' : x4 = x3 + d := (by linarith); have h35' : x5 = x3 + 2 * d := (by linarith)
      exact no_3ap_in_same_block hd_ne (h34' ▸ henc34) (h34' ▸ h35' ▸ henc45)
        (h35' ▸ by unfold zBlockIdx; simp only [hx3_neg, hx5_neg, ↓reduceIte]; linarith)
    by_cases hx2_nn : 0 ≤ x2
    · have hx1_nn : 0 ≤ x1 := (by linarith); set q := octBlock x2.toNat
      have hq_le : q ≤ n3 := by unfold zBlockIdx at hb23; simp only [hx2_nn, hx3_neg, ↓reduceIte] at hb23; linarith
      have hq1 : octBlock x1.toNat = q := by
        have := pos_ge_block (le_trans (pos_bounds hx2_nn rfl).1 (by linarith : x2 ≤ x1))
        unfold zBlockIdx at hb12; simp only [hx1_nn, hx2_nn, ↓reduceIte] at hb12; linarith
      by_cases hq_eq : q = n3
      · have b1 := pos_pair_bit hx1_nn hx2_nn (hq1.trans hq_eq) hq_eq (by linarith) henc12
        have b2 : intBit (v2 (x4 - x3).natAbs) x3 = 1 - n3 % 2 := neg_pair_bit hx3_neg hx4_neg rfl h34.symm (by linarith) henc34
        rw [show x2 - x1 = d by linarith] at b1; rw [show x4 - x3 = d by linarith, hx3, hbit_2d] at b2
        exact ne_one_sub_self (Nat.mod_lt _ (by norm_num)) (b2.symm.trans b1)
      · have hLq : (octL (q + 1) : ℤ) ≤ (octL n3 : ℤ) := by
          exact_mod_cast octL_strictMono.monotone (Nat.lt_of_le_of_ne hq_le hq_eq)
        linarith [pos_bounds hx1_nn hq1, pos_bounds (r := q) hx2_nn rfl, neg_bounds (r := n3) hx3_neg rfl]
    · set n2 := octBlock (-x2 - 1).toNat
      have hn2_lt : n2 < n3 := by
        have hn23 : n2 ≤ n3 := by unfold zBlockIdx at hb23; simp only [hx2_nn, hx3_neg, ↓reduceIte] at hb23; linarith
        by_contra heq; have h23' : x3 = x2 + d := (by linarith); have h24' : x4 = x2 + 2 * d := (by linarith)
        exact no_3ap_in_same_block hd_ne (h23' ▸ henc23) (h23' ▸ h24' ▸ henc34)
          (h24' ▸ by unfold zBlockIdx; simp only [hx2_nn, hx4_neg, ↓reduceIte]; linarith)
      have hLn2 : (octL (n2 + 1) : ℤ) ≤ (octL n3 : ℤ) := by exact_mod_cast octL_strictMono.monotone hn2_lt
      have hLn5 : (octL (n3 + 1) : ℤ) ≤ (octL n5 : ℤ) := by exact_mod_cast octL_strictMono.monotone (by linarith : n3 + 1 ≤ n5)
      have hLn3 : (octL (n3 + 1) : ℤ) = 8 * (octL n3 : ℤ) + 1 := by rw [octL_succ_eq]; push_cast; ring
      have hx1_ge : (octL n3 : ℤ) ≤ x1 := by linarith [neg_bounds (r := n2) hx2_nn rfl, neg_bounds (r := n5) hx5_neg rfl]
      have hx1_nn : 0 ≤ x1 := le_trans (Nat.cast_nonneg _) hx1_ge
      have hp1 := pos_ge_block hx1_ge
      unfold zBlockIdx at hb12; simp only [hx1_nn, hx2_nn, ↓reduceIte] at hb12; linarith
  · have h34_lt : n3 < n4 := Nat.lt_of_le_of_ne hn34 h34
    have h45_eq : n4 = n5 := by
      by_contra hne
      exact hno3 x2 x3 x4 x5 (by linarith) (by linarith) (by linarith) hx3_neg hx4_neg hx5_neg
        hb23 h34_lt (Nat.lt_of_le_of_ne hn45 hne)
    by_cases hx2_nn : 0 ≤ x2
    · have hx1_nn : 0 ≤ x1 := (by linarith); set q := octBlock x2.toNat
      have hq_le : q ≤ n3 := by unfold zBlockIdx at hb23; simp only [hx2_nn, hx3_neg, ↓reduceIte] at hb23; linarith
      have hq1 : octBlock x1.toNat = q := by
        have := pos_ge_block (le_trans (pos_bounds hx2_nn rfl).1 (by linarith : x2 ≤ x1))
        unfold zBlockIdx at hb12; simp only [hx1_nn, hx2_nn, ↓reduceIte] at hb12; linarith
      have hLq1 : (octL (q + 1) : ℤ) = (octL q : ℤ) + (8 ^ q : ℤ) := by rw [octL_succ]; push_cast; ring
      have hD_lt : -d < (8 ^ q : ℤ) := by linarith [pos_bounds hx1_nn hq1, pos_bounds (r := q) hx2_nn rfl]
      have hq_eq : q = n3 := by
        by_contra hne
        have hLq : (octL (q + 1) : ℤ) ≤ (octL n3 : ℤ) := by exact_mod_cast octL_strictMono.monotone (Nat.lt_of_le_of_ne hq_le hne)
        linarith [pos_bounds (r := q) hx2_nn rfl, neg_bounds (r := n3) hx3_neg rfl, Nat.cast_nonneg (α := ℤ) (octL q)]
      have hn4_eq : n4 = n3 + 1 := octL_gap_contradiction (hq_eq ▸ hD_lt)
        (by linarith [neg_bounds (r := n3) hx3_neg rfl, neg_bounds (r := n4) hx4_neg rfl]) h34_lt
      have b1 := pos_pair_bit hx1_nn hx2_nn (hq1.trans hq_eq) hq_eq (by linarith) henc12
      have b2 := neg_pair_bit hx4_neg hx5_neg hn4_eq (h45_eq.symm.trans hn4_eq) (by linarith) henc45
      rw [show x2 - x1 = d by linarith] at b1
      rw [show x5 - x4 = d by linarith, hx4, hbit_3d, mod_two_succ,
        Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.mod_lt n3 (by norm_num)))] at b2
      exact ne_one_sub_self (Nat.mod_lt _ (by norm_num)) (b2.trans b1.symm)
    · set n2 := octBlock (-x2 - 1).toNat
      have hn23 : n2 ≤ n3 := by unfold zBlockIdx at hb23; simp only [hx2_nn, hx3_neg, ↓reduceIte] at hb23; linarith
      have hn2_eq : n2 = n3 := by
        by_contra hne; exact hno3 x1 x2 x3 x4 hx2 hx3 hx4 hx2_nn hx3_neg hx4_neg hb12 (Nat.lt_of_le_of_ne hn23 hne) h34_lt
      have hD_lt : -d < (8 ^ n3 : ℤ) := by
        have : (octL (n3 + 1) : ℤ) = (octL n3 : ℤ) + (8 ^ n3 : ℤ) := by rw [octL_succ]; push_cast; ring
        linarith [neg_bounds hx2_nn hn2_eq, neg_bounds (r := n3) hx3_neg rfl]
      have hn4_eq : n4 = n3 + 1 := octL_gap_contradiction hD_lt
        (by linarith [neg_bounds (r := n3) hx3_neg rfl, neg_bounds (r := n4) hx4_neg rfl]) h34_lt
      have b1 : intBit (v2 (x3 - x2).natAbs) x2 = 1 - n3 % 2 := neg_pair_bit hx2_nn hx3_neg hn2_eq rfl (by linarith) henc23
      have b2 := neg_pair_bit hx4_neg hx5_neg hn4_eq (h45_eq.symm.trans hn4_eq) (by linarith) henc45
      rw [show x3 - x2 = d by linarith] at b1
      rw [show x5 - x4 = d by linarith, show x4 = x2 + 2 * d by linarith, hbit_2d, mod_two_succ,
        Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.mod_lt n3 (by norm_num)))] at b2
      exact ne_one_sub_self (Nat.mod_lt _ (by norm_num)) (b1.symm.trans b2)

private lemma no_5ap_pos {x1 x2 x3 x4 x5 d : ℤ} (hd_pos : 0 < d)
    (hx2 : x2 = x1 + d) (hx3 : x3 = x1 + 2 * d) (hx4 : x4 = x1 + 3 * d) (hx5 : x5 = x1 + 4 * d)
    (henc12 : encodeZ x1 < encodeZ x2) (henc23 : encodeZ x2 < encodeZ x3)
    (henc34 : encodeZ x3 < encodeZ x4) (henc45 : encodeZ x4 < encodeZ x5) : False := by
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hb12 := zBlockIdx_le_of_encodeZ_lt henc12
  have hb23 := zBlockIdx_le_of_encodeZ_lt henc23
  have hb34 := zBlockIdx_le_of_encodeZ_lt henc34
  have hb45 := zBlockIdx_le_of_encodeZ_lt henc45
  have hbit_2d := intBit_add_two_mul hd_ne
  have hx3_nn : 0 ≤ x3 := by
    by_contra hx3_neg; have hx2_neg : ¬ 0 ≤ x2 := (by linarith); have hx1_neg : ¬ 0 ≤ x1 := (by linarith)
    have hr12 := neg_ge_block (lt_of_lt_of_le (by linarith : x1 < x2) (le_of_lt (neg_bounds hx2_neg rfl).2))
    have hr23 := neg_ge_block (lt_of_lt_of_le (by linarith : x2 < x3) (le_of_lt (neg_bounds hx3_neg rfl).2))
    unfold zBlockIdx at hb12 hb23; simp only [hx1_neg, hx2_neg, hx3_neg, ↓reduceIte] at hb12 hb23
    exact no_3ap_in_same_block hd_ne (hx2 ▸ henc12) (hx2 ▸ hx3 ▸ henc23)
      (hx3 ▸ by unfold zBlockIdx; simp only [hx1_neg, hx3_neg, ↓reduceIte]; linarith)
  have hx4_nn : 0 ≤ x4 := (by linarith); have hx5_nn : 0 ≤ x5 := (by linarith)
  set p3 := octBlock x3.toNat; set p4 := octBlock x4.toNat; set p5 := octBlock x5.toNat
  have hp34 : p3 ≤ p4 := by unfold zBlockIdx at hb34; simp only [hx3_nn, hx4_nn, ↓reduceIte] at hb34; linarith
  have hp45 : p4 ≤ p5 := by unfold zBlockIdx at hb45; simp only [hx4_nn, hx5_nn, ↓reduceIte] at hb45; linarith
  have hx2_nn : 0 ≤ x2 := by
    by_contra hx2_neg
    have hq_lt : octBlock (-x2 - 1).toNat < p3 := by
      unfold zBlockIdx at hb23; simp only [hx2_neg, hx3_nn, ↓reduceIte] at hb23; linarith
    have hx1_lt : x1 < -(octL p3 : ℤ) := by linarith [pos_bounds (r := p3) hx3_nn rfl]
    have hx1_neg : ¬ 0 ≤ x1 := by linarith [Nat.cast_nonneg (α := ℤ) (octL p3)]
    have hq1 := neg_ge_block hx1_lt
    unfold zBlockIdx at hb12; simp only [hx1_neg, hx2_neg, ↓reduceIte] at hb12; linarith
  have hno3 : ∀ (z0 z1 z2 z3 : ℤ), z1 = z0 + d → z2 = z0 + 2 * d → z3 = z0 + 3 * d →
      0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → zBlockIdx z0 ≤ zBlockIdx z1 →
      octBlock z1.toNat < octBlock z2.toNat → octBlock z2.toNat < octBlock z3.toNat → False := by
    intro z0 z1 z2 z3 hz1 hz2 hz3 hp1 hp2 hp3 hb01 h12 h23
    set a := octBlock z1.toNat; set b := octBlock z2.toNat; set c := octBlock z3.toNat
    have hLa : (octL (a + 1) : ℤ) ≤ (octL b : ℤ) := by exact_mod_cast octL_strictMono.monotone h12
    have hLb : (octL (b + 1) : ℤ) ≤ (octL c : ℤ) := by exact_mod_cast octL_strictMono.monotone h23
    have hLb1 : (octL (b + 1) : ℤ) = 8 * (octL b : ℤ) + 1 := by rw [octL_succ_eq]; push_cast; ring
    have hz0_lt : z0 < -(octL b : ℤ) := by linarith [pos_bounds (r := a) hp1 rfl, pos_bounds (r := c) hp3 rfl]
    have hz0_neg : ¬ 0 ≤ z0 := by linarith [Nat.cast_nonneg (α := ℤ) (octL b)]
    have hq0 := neg_ge_block hz0_lt
    unfold zBlockIdx at hb01; simp only [hz0_neg, hp1, ↓reduceIte] at hb01; linarith
  set p2 := octBlock x2.toNat
  have hp23 : p2 ≤ p3 := by unfold zBlockIdx at hb23; simp only [hx2_nn, hx3_nn, ↓reduceIte] at hb23; linarith
  by_cases h34 : p3 = p4
  · have h45_lt : p4 < p5 := by
      by_contra heq; have h34' : x4 = x3 + d := (by linarith); have h35' : x5 = x3 + 2 * d := (by linarith)
      exact no_3ap_in_same_block hd_ne (h34' ▸ henc34) (h34' ▸ h35' ▸ henc45)
        (h35' ▸ by unfold zBlockIdx; simp only [hx3_nn, hx5_nn, ↓reduceIte]; linarith)
    have hp2_lt : p2 < p3 := by
      by_contra heq; have h23' : x3 = x2 + d := (by linarith); have h24' : x4 = x2 + 2 * d := (by linarith)
      exact no_3ap_in_same_block hd_ne (h23' ▸ henc23) (h23' ▸ h24' ▸ henc34)
        (h24' ▸ by unfold zBlockIdx; simp only [hx2_nn, hx4_nn, ↓reduceIte]; linarith)
    have hLp2 : (octL (p2 + 1) : ℤ) ≤ (octL p3 : ℤ) := by exact_mod_cast octL_strictMono.monotone hp2_lt
    have hLp5 : (octL (p3 + 1) : ℤ) ≤ (octL p5 : ℤ) := by exact_mod_cast octL_strictMono.monotone (by linarith : p3 + 1 ≤ p5)
    have hLp3 : (octL (p3 + 1) : ℤ) = 8 * (octL p3 : ℤ) + 1 := by rw [octL_succ_eq]; push_cast; ring
    have hx1_lt : x1 < -(octL p3 : ℤ) := by linarith [pos_bounds (r := p2) hx2_nn rfl, pos_bounds (r := p5) hx5_nn rfl]
    have hx1_neg : ¬ 0 ≤ x1 := by linarith [Nat.cast_nonneg (α := ℤ) (octL p3)]
    have hq1 := neg_ge_block hx1_lt
    unfold zBlockIdx at hb12; simp only [hx1_neg, hx2_nn, ↓reduceIte] at hb12; linarith
  · have h34_lt : p3 < p4 := Nat.lt_of_le_of_ne hp34 h34
    have h45_eq : p4 = p5 := by
      by_contra hne
      exact hno3 x2 x3 x4 x5 (by linarith) (by linarith) (by linarith) hx3_nn hx4_nn hx5_nn
        hb23 h34_lt (Nat.lt_of_le_of_ne hp45 hne)
    have hp2_eq : p2 = p3 := by
      by_contra hne; exact hno3 x1 x2 x3 x4 hx2 hx3 hx4 hx2_nn hx3_nn hx4_nn hb12 (Nat.lt_of_le_of_ne hp23 hne) h34_lt
    have hd_lt : d < (8 ^ p3 : ℤ) := by
      have : (octL (p3 + 1) : ℤ) = (octL p3 : ℤ) + (8 ^ p3 : ℤ) := by rw [octL_succ]; push_cast; ring
      linarith [pos_bounds hx2_nn hp2_eq, pos_bounds (r := p3) hx3_nn rfl]
    have hp4_eq : p4 = p3 + 1 := octL_gap_contradiction hd_lt
      (by linarith [pos_bounds (r := p3) hx3_nn rfl, pos_bounds (r := p4) hx4_nn rfl]) h34_lt
    have b1 : intBit (v2 (x3 - x2).natAbs) x2 = p3 % 2 := pos_pair_bit hx2_nn hx3_nn hp2_eq rfl (by linarith) henc23
    have b2 := pos_pair_bit hx4_nn hx5_nn hp4_eq (h45_eq.symm.trans hp4_eq) (by linarith) henc45
    rw [show x3 - x2 = d by linarith] at b1
    rw [show x5 - x4 = d by linarith, show x4 = x2 + 2 * d by linarith, hbit_2d, mod_two_succ] at b2
    exact ne_one_sub_self (Nat.mod_lt _ (by norm_num)) (b2.symm.trans b1)

/-- Core obstruction: `adenwallaEquiv` contains NO monotone 5-term arithmetic progression. -/
theorem not_hasMonotoneAP_five_adenwalla : ¬ HasMonotoneAP adenwallaEquiv 5 := by
  rintro ⟨l, ⟨a, d₀, hap⟩, hpw⟩
  have hlen : l.length = 5 := by
    have hm : (l.map adenwallaEquiv).length = 5 := by rcases hap with h | h <;> rw [h] <;> simp
    simpa using hm
  rcases l with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | ⟨i5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  have hi12 : i1 < i2 := (List.pairwise_cons.mp hpw).1 i2 (by simp)
  have hi23 : i2 < i3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 i3 (by simp)
  have hi34 : i3 < i4 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 i4 (by simp)
  have hi45 : i4 < i5 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 i5 (by simp)
  set x1 := adenwallaEquiv i1; set x2 := adenwallaEquiv i2; set x3 := adenwallaEquiv i3
  set x4 := adenwallaEquiv i4; set x5 := adenwallaEquiv i5
  have hinv : ∀ u : ℕ, encodeZ (adenwallaEquiv u) = u := encodeZ_decodeZ
  have henc12 : encodeZ x1 < encodeZ x2 := by simpa [x1, x2, hinv] using hi12
  have henc23 : encodeZ x2 < encodeZ x3 := by simpa [x2, x3, hinv] using hi23
  have henc34 : encodeZ x3 < encodeZ x4 := by simpa [x3, x4, hinv] using hi34
  have henc45 : encodeZ x4 < encodeZ x5 := by simpa [x4, x5, hinv] using hi45
  have hstep : ∃ d : ℤ, d ≠ 0 ∧ x2 = x1 + d ∧ x3 = x1 + 2 * d ∧ x4 = x1 + 3 * d ∧ x5 = x1 + 4 * d := by
    rcases hap with h | h <;> simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil, List.cons.injEq, and_true] at h
    · have hd0 : d₀ ≠ 0 := fun h0 => absurd (congrArg encodeZ (by have := h.1; have := h.2.1; subst h0; simp at *; linarith)) (ne_of_lt henc12)
      exact ⟨d₀, hd0, by have := h.1; have := h.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.2.2; simp at *; linarith⟩
    · have hd0 : -d₀ ≠ 0 := fun h0 => absurd (congrArg encodeZ (by
        have h0' : d₀ = 0 := neg_eq_zero.mp h0; have := h.1; have := h.2.1; subst h0'; simp at *; linarith)) (ne_of_lt henc12)
      exact ⟨-d₀, hd0, by have := h.1; have := h.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.2.1; simp at *; linarith,
        by have := h.1; have := h.2.2.2.2; simp at *; linarith⟩
  obtain ⟨d, hd_ne, hx2, hx3, hx4, hx5⟩ := hstep
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · exact no_5ap_neg hd_neg hx2 hx3 hx4 hx5 henc12 henc23 henc34 henc45
  · exact no_5ap_pos hd_pos hx2 hx3 hx4 hx5 henc12 henc23 henc34 henc45

/-! ### Part 5: Exact upstream targets (`leq_4_bound` and `leq_5_bound`) -/

/-- **Adenwalla (2022):** `sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 4`.
Exact upstream target `erdos_195.variants.leq_4_bound`. -/
theorem erdos_195_leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  refine csSup_le' fun k hk => ?_
  by_contra hgt; push Not at hgt
  exact not_hasMonotoneAP_five_adenwalla (hasMonotoneAP_of_le hgt (hk adenwallaEquiv))

/-- **Geneson (2019):** `sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 5`.
Exact upstream target `erdos_195.variants.leq_5_bound`. -/
theorem erdos_195_leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} :=
  le_trans erdos_195_leq_4_bound (by norm_num)

end PegBoard144_Erdos195AvoidMonotone5AP
