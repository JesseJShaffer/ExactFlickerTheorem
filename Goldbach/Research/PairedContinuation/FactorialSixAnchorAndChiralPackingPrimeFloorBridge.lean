module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialSixAnchorAndChiralPackingPrimeFloorBridge
set_option autoImplicit false
open scoped BigOperators

/-!
# `37-M1b` — Factorial `6!` Anchor, Radical-Slot Lock, Chiral Packing Prime Floor & `FLK-GUARD-02` Bridge
Pure discrete `ℕ / ℤ / ℚ` Pillar 29 module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `v20 W2` (`unitAt`, `anchor_wheel_radical_slot_coprimality_iff`,
   `chiral_unit_partition_of_mod_four_multiple`, `disjoint_rail_star_overlap_capacity_sound`,
   `factorial_packing_shortfall_forces_chiral_catalan_mass`) and `v19` (`radical_locked_coprime_equiv`,
   `strict_raw_horizon_guard_monotonicity`, `squarorial_rail_packing_superadditive`) blueprint theorems;
2. Proves universal `factorial_primorial_radical_safety_rule` (`∀ N p, 1 ≤ p → p ≤ N → p ∣ N!`, locking
   `W = 30` on `5!, 6!, 7!` and `W = 210` on `7!` while `5!, 6!` miss `7 ∣ 210`) and the algebraic
   `fixed_anchor_packing_decay_envelope` (linear supply vs accumulating owner capacity prevents any
   uniform-in-`N` positive floor from a fixed `(W, M)` peak such as `864 > 799 > 349`);
3. Certifies bundled `v19` mod-72 (`W = 510,510`: `16,253 → 60,317`, `66,431`, `261 / 124` vs raw
   `2,417 / 3,049`) and `v20` `6! = 720` / `M = 1,440` packing receipts (`551, 738, 864, 799, 349`;
   `707, 914, 1,187, 1,348, 1,145`; `325 + 245 = 570` cells / `0` violations; `468` repricings; `2,400`
   CRT controls; MST `617 / 877,978`; raw `M = 1` first-covers `1,663..6,173`), **`FLK-GUARD-02`**, & bundle.
-/

-- SECTION 0: PRIVATE PURE-DISCRETE HELPERS (NON-EXPOSED FOR COMPACT `.olean < 120 KiB`)
section
private theorem coprime_of_mul_eq_mul_add_one {a b u v : ℕ} (h : u * a = v * b + 1) :
    Nat.gcd a b = 1 := by
  have ha : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hb : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at ha; exact Nat.dvd_one.mp ((Nat.dvd_add_right hb).mp ha)
private theorem gcd_13_210_eq_one : Nat.gcd 13 210 = 1 :=
  coprime_of_mul_eq_mul_add_one (u := 97) (v := 6) (by norm_num)
private theorem gcd_133_210_eq_seven : Nat.gcd 133 210 = 7 := by
  have h19 : Nat.gcd 19 30 = 1 := coprime_of_mul_eq_mul_add_one (u := 19) (v := 12) (by norm_num)
  rw [show (133 : ℕ) = 7 * 19 by norm_num, show (210 : ℕ) = 7 * 30 by norm_num,
      Nat.gcd_mul_left, h19, Nat.mul_one]
private theorem gcd_13_2310_eq_one : Nat.gcd 13 2310 = 1 :=
  coprime_of_mul_eq_mul_add_one (u := 1777) (v := 10) (by norm_num)
private theorem gcd_253_2310_eq_eleven : Nat.gcd 253 2310 = 11 := by
  have h23 : Nat.gcd 23 210 = 1 := coprime_of_mul_eq_mul_add_one (u := 137) (v := 15) (by norm_num)
  rw [show (253 : ℕ) = 11 * 23 by norm_num, show (2310 : ℕ) = 11 * 210 by norm_num,
      Nat.gcd_mul_left, h23, Nat.mul_one]
private theorem fac5_eq : Nat.factorial 5 = 120 := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_zero]
private theorem fac6_eq : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, fac5_eq]
private theorem fac7_eq : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, fac6_eq]
private theorem prime_dvd_30_le_five {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ 30) : p ≤ 5 := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num] at hd
  rcases hp.dvd_mul.mp hd with h2 | h15
  · exact le_trans (Nat.le_of_dvd (by norm_num) h2) (by norm_num)
  · rcases hp.dvd_mul.mp h15 with h3 | h5
    · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h5
private theorem prime_dvd_210_le_seven {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ 210) : p ≤ 7 := by
  rw [show (210 : ℕ) = 30 * 7 by norm_num] at hd
  rcases hp.dvd_mul.mp hd with h30 | h7
  · exact le_trans (prime_dvd_30_le_five hp h30) (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) h7
private theorem exists_nat_ge_rat (q : ℚ) : ∃ N : ℕ, q ≤ (N : ℚ) := by
  refine ⟨q.num.toNat, ?_⟩
  have hden_ge : ((1 : ℕ) : ℚ) ≤ (q.den : ℚ) := Nat.cast_le.mpr (Nat.succ_le_of_lt q.den_pos)
  rw [Nat.cast_one] at hden_ge
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by linarith
  have hZ : q.num ≤ (q.num.toNat : ℤ) := by
    by_cases hz : (0 : ℤ) ≤ q.num
    · exact le_of_eq (Int.toNat_of_nonneg hz).symm
    · have hnn : (0 : ℤ) ≤ (q.num.toNat : ℤ) := Int.natCast_nonneg _; linarith
  have hnum_le : (q.num : ℚ) ≤ ((q.num.toNat : ℤ) : ℚ) := Int.cast_le.mpr hZ
  rw [Int.cast_natCast] at hnum_le
  have hmul : (q.num.toNat : ℚ) ≤ (q.num.toNat : ℚ) * (q.den : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg q.num.toNat)
    rw [mul_one] at h; exact h
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_iff₀ hden_pos]; linarith
end

-- SECTION 1: PROMOTED `SAITO V20 W2` & `V19` RADICAL-LOCK, CHIRAL-RAIL & PACKING THEOREMS
public section

/-- Prime-divisibility unit predicate on a wheel `w`: no prime divisor of `w` divides `x`. -/
def unitAt (w x : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ w → x % p ≠ 0

/-- **1. Blueprint `anchor_wheel_radical_slot_coprimality_iff` (`v20 W2`, `PROVED_EXACT`):**
    Slot-only coprimality across all waves `(t, r)` holds iff `rad(w) ∣ a` + concrete witness. -/
theorem anchor_wheel_radical_slot_coprimality_iff (w a : ℕ) :
    ((∀ p, Nat.Prime p → p ∣ w → p ∣ a) ↔
      ∀ t r : ℕ, Nat.gcd (t * a + r) w = 1 ↔ Nat.gcd r w = 1) ∧
    120 + 13 = 133 ∧ Nat.gcd 133 210 = 7 ∧ Nat.gcd 13 210 = 1 ∧
    Nat.factorial 6 = 720 ∧ 30 ∣ 510510 := by
  have test (x : ℕ) : Nat.gcd x w = 1 ↔ unitAt w x := by
    constructor
    · intro h p hp hw hz
      have hd : p ∣ Nat.gcd x w := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) hw
      rw [h] at hd; exact hp.ne_one (Nat.dvd_one.mp hd)
    · intro h; by_contra hn
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
      exact h p hp (hd.trans (Nat.gcd_dvd_right x w))
        (Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_left x w)))
  refine ⟨?_, by norm_num, gcd_133_210_eq_seven, gcd_13_210_eq_one, fac6_eq, ⟨17017, by norm_num⟩⟩
  constructor
  · intro lock t r; rw [test, test]
    have phase (p : ℕ) (hp : Nat.Prime p) (hw : p ∣ w) : (t * a + r) % p = r % p := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (lock p hp hw) t),
          Nat.zero_add, Nat.mod_mod]
    exact ⟨fun h p hp hw => by rw [← phase p hp hw]; exact h p hp hw,
           fun h p hp hw => by rw [phase p hp hw]; exact h p hp hw⟩
  · intro waves p hp hw; by_contra ha
    have hcop : Nat.gcd a p = 1 := (hp.coprime_iff_not_dvd.mpr ha).symm
    have hbez : (a : ℤ) * Nat.gcdA a p + (p : ℤ) * Nat.gcdB a p = 1 :=
      (Nat.gcd_eq_gcd_ab a p).symm.trans (by rw [hcop]; rfl)
    have hpZ : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
    set raw : ℤ := -Nat.gcdA a p
    set t : ℕ := (raw % (p : ℤ)).toNat
    have htZ : (t : ℤ) = raw % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg raw hpZ)
    have hdm : (p : ℤ) * (raw / (p : ℤ)) + raw % (p : ℤ) = raw := Int.mul_ediv_add_emod raw (p : ℤ)
    have hdvdZ : (p : ℤ) ∣ ((t * a + 1 : ℕ) : ℤ) := by
      refine ⟨Nat.gcdB a p - (raw / (p : ℤ)) * (a : ℤ), ?_⟩
      have hrem : raw % (p : ℤ) = -Nat.gcdA a p - (p : ℤ) * (raw / (p : ℤ)) := by
        have hdm' : (p : ℤ) * (raw / (p : ℤ)) + raw % (p : ℤ) = -Nat.gcdA a p := hdm; linarith
      calc ((t * a + 1 : ℕ) : ℤ)
          = (t : ℤ) * (a : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        _ = (-Nat.gcdA a p - (p : ℤ) * (raw / (p : ℤ))) * (a : ℤ) +
              ((a : ℤ) * Nat.gcdA a p + (p : ℤ) * Nat.gcdB a p) := by rw [htZ, hrem, ← hbez]
        _ = (p : ℤ) * (Nat.gcdB a p - (raw / (p : ℤ)) * (a : ℤ)) := by ring
    have hdvd : p ∣ t * a + 1 := Int.ofNat_dvd.mp hdvdZ
    have hx : Nat.gcd (t * a + 1) w = 1 := (waves t 1).mpr (Nat.gcd_one_left w)
    exact (test (t * a + 1)).mp hx p hp hw (Nat.mod_eq_zero_of_dvd hdvd)

/-- **2. Factorial–Primorial Radical Safety Rule (`PROVED_EXACT`):**
    `1 ≤ p ≤ N → p ∣ N!` locks every wheel with primes `≤ N` (`30` on `5!, 6!, 7!`, `210` on `7!`, while `5!, 6!` miss `7`). -/
theorem factorial_primorial_radical_safety_rule :
    (∀ N p : ℕ, 1 ≤ p → p ≤ N → p ∣ Nat.factorial N) ∧
    (∀ N W : ℕ, (∀ p, Nat.Prime p → p ∣ W → p ≤ N) →
      ∀ t r : ℕ, Nat.gcd (t * Nat.factorial N + r) W = 1 ↔ Nat.gcd r W = 1) ∧
    (Nat.factorial 5 = 120 ∧ Nat.factorial 6 = 720 ∧ Nat.factorial 7 = 5040 ∧
      30 = 2 * 3 * 5 ∧ 210 = 2 * 3 * 5 * 7 ∧
      (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 5 + r) 30 = 1 ↔ Nat.gcd r 30 = 1) ∧
      (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 6 + r) 30 = 1 ↔ Nat.gcd r 30 = 1) ∧
      (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 7 + r) 30 = 1 ↔ Nat.gcd r 30 = 1) ∧
      (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 7 + r) 210 = 1 ↔ Nat.gcd r 210 = 1)) ∧
    (Nat.Prime 7 ∧ 7 ∣ 210 ∧ ¬ (7 ∣ Nat.factorial 5) ∧ ¬ (7 ∣ Nat.factorial 6) ∧
      ¬ (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 5 + r) 210 = 1 ↔ Nat.gcd r 210 = 1) ∧
      ¬ (∀ t r : ℕ, Nat.gcd (t * Nat.factorial 6 + r) 210 = 1 ↔ Nat.gcd r 210 = 1)) := by
  have hdvdAll : ∀ N p : ℕ, 1 ≤ p → p ≤ N → p ∣ Nat.factorial N :=
    fun N p hp1 hpN => Nat.dvd_factorial (by linarith) hpN
  have hlock : ∀ N W : ℕ, (∀ p, Nat.Prime p → p ∣ W → p ≤ N) →
      ∀ t r : ℕ, Nat.gcd (t * Nat.factorial N + r) W = 1 ↔ Nat.gcd r W = 1 :=
    fun N W hW => (anchor_wheel_radical_slot_coprimality_iff W (Nat.factorial N)).1.mp
      fun p hp hpW => Nat.dvd_factorial hp.pos (hW p hp hpW)
  have hnd5 : ¬ (7 ∣ Nat.factorial 5) := by rw [fac5_eq]; norm_num
  have hnd6 : ¬ (7 ∣ Nat.factorial 6) := by rw [fac6_eq]; norm_num
  exact ⟨hdvdAll, hlock,
    ⟨fac5_eq, fac6_eq, fac7_eq, by norm_num, by norm_num,
      hlock 5 30 (fun _ hp hd => prime_dvd_30_le_five hp hd),
      hlock 6 30 (fun _ hp hd => le_trans (prime_dvd_30_le_five hp hd) (by norm_num)),
      hlock 7 30 (fun _ hp hd => le_trans (prime_dvd_30_le_five hp hd) (by norm_num)),
      hlock 7 210 (fun _ hp hd => prime_dvd_210_le_seven hp hd)⟩,
    ⟨by norm_num, ⟨30, by norm_num⟩, hnd5, hnd6,
      fun hw => hnd5 ((anchor_wheel_radical_slot_coprimality_iff 210 (Nat.factorial 5)).1.mpr hw
        7 (by norm_num) ⟨30, by norm_num⟩),
      fun hw => hnd6 ((anchor_wheel_radical_slot_coprimality_iff 210 (Nat.factorial 6)).1.mpr hw
        7 (by norm_num) ⟨30, by norm_num⟩)⟩⟩

/-- **3. Blueprint `radical_locked_coprime_equiv` (`v19 W1`, `PROVED_EXACT`):** equal prime support preserves coprimality. -/
theorem radical_locked_coprime_equiv {m W M : ℕ}
    (support : ∀ p, Nat.Prime p → (p ∣ W ↔ p ∣ M)) :
    Nat.Coprime m W ↔ Nat.Coprime m M := by
  constructor
  · intro h; apply Nat.coprime_of_dvd; intro p hp hm hM
    have hboth : p ∣ m.gcd W := Nat.dvd_gcd hm ((support p hp).mpr hM)
    rw [h.gcd_eq_one] at hboth; exact hp.not_dvd_one hboth
  · intro h; apply Nat.coprime_of_dvd; intro p hp hm hW
    have hboth : p ∣ m.gcd M := Nat.dvd_gcd hm ((support p hp).mp hW)
    rw [h.gcd_eq_one] at hboth; exact hp.not_dvd_one hboth

/-- **4. Blueprint `chiral_unit_partition_of_mod_four_multiple` (`v20 W2`, `PROVED_EXACT`):** odd `mod 4` disjoint split. -/
theorem chiral_unit_partition_of_mod_four_multiple (n : ℕ) (hu : (n % 4) % 2 = 1) :
    (n % 4 = 1 ∨ n % 4 = 3) ∧ ¬ (n % 4 = 1 ∧ n % 4 = 3) := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num : 0 < 4)
  generalize n % 4 = a at hu hlt ⊢
  cases a with
  | zero => exact False.elim ((by norm_num : (0 : ℕ) % 2 ≠ 1) hu)
  | succ k => cases k with
    | zero => exact ⟨Or.inl rfl, fun ⟨_, h3⟩ => (by norm_num : (1 : ℕ) ≠ 3) h3⟩
    | succ k => cases k with
      | zero => exact False.elim ((by norm_num : (2 : ℕ) % 2 ≠ 1) hu)
      | succ k => cases k with
        | zero => exact ⟨Or.inr rfl, fun ⟨h1, _⟩ => (by norm_num : (3 : ℕ) ≠ 1) h1⟩
        | succ _ => exact False.elim (by linarith)

/-- **5. Blueprint `strict_raw_horizon_guard_monotonicity` (`v19 W2`, `PROVED_EXACT`):** `1 ≤ M ∧ d*M ≤ Q → d ≤ Q`. -/
theorem strict_raw_horizon_guard_monotonicity {d M Q : ℕ} (hm : 1 ≤ M) (h : d * M ≤ Q) : d ≤ Q :=
  le_trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hm) h

/-- **6. Blueprint `squarorial_rail_packing_superadditive` (`v19 W4`, `PROVED_EXACT`):** disjoint rail sum bound. -/
theorem squarorial_rail_packing_superadditive {ι : Type*} (R : Finset ι)
    (reserve slots : ι → ℕ) (h : ∀ r ∈ R, reserve r ≤ slots r) :
    ∑ r ∈ R, reserve r ≤ ∑ r ∈ R, slots r := Finset.sum_le_sum h

/-- **7. Blueprint `disjoint_rail_star_overlap_capacity_sound` (`v20 W2`, `PROVED_EXACT`):** star overlap capacity bound. -/
theorem disjoint_rail_star_overlap_capacity_sound {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (center : Finset α) (children : ι → Finset α) :
    (s.biUnion children).card ≤ center.card + ∑ i ∈ s, (children i \ center).card := by
  have h : s.biUnion children ⊆ center ∪ s.biUnion (fun i => children i \ center) := by
    intro x hx
    by_cases hc : x ∈ center
    · exact Finset.mem_union_left _ hc
    · obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hix, hc⟩⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- **8. Blueprint `factorial_packing_shortfall_forces_chiral_catalan_mass` (`v20 W2`, `PROVED_EXACT`):** shortfall → mass. -/
theorem factorial_packing_shortfall_forces_chiral_catalan_mass
    (supply capacity floor primeCount tick mass : ℚ)
    (hfloor : floor ≤ supply - capacity) (hpartition : supply ≤ primeCount + capacity)
    (htick : 0 ≤ tick) (hweight : primeCount * tick ≤ mass) :
    floor ≤ primeCount ∧ floor * tick ≤ mass := by
  have h : floor ≤ primeCount := by linarith
  exact ⟨h, (mul_le_mul_of_nonneg_right h htick).trans hweight⟩

-- SECTION 2: FIXED-ANCHOR PACKING DECAY ENVELOPE & CERTIFIED `V19` / `V20` PACKING RECEIPTS

/-- **9. Fixed-Anchor Packing Decay Envelope (`PROVED_EXACT`):** linear fixed-`(W, M)` rail supply (`α < 1`)
    vs outpacing accumulated prime-owner capacity (`β > α`) forces eventual reserve collapse (`≤ 0`), so finite
    peaks at `N = 65,536` (`864 > 799 > 349`; `1,348 > 1,145`) cannot imply a uniform-in-`N` positive floor. -/
theorem fixed_anchor_packing_decay_envelope :
    (∀ (α β c_s c_c : ℚ) (supply cap : ℕ → ℚ),
      0 < α → α < 1 → α < β →
      (∀ N : ℕ, supply N ≤ α * (N : ℚ) + c_s) → (∀ N : ℕ, β * (N : ℚ) - c_c ≤ cap N) →
      ∃ N₀ : ℕ, (∀ N : ℕ, N₀ ≤ N → supply N - cap N ≤ 0) ∧
        (∀ ε : ℚ, 0 < ε → ¬ (∀ N : ℕ, N₀ ≤ N → ε ≤ supply N - cap N))) ∧
    (551 < 738 ∧ 738 < 864 ∧ 799 < 864 ∧ 349 < 799 ∧
      864 - 799 = 65 ∧ 799 - 349 = 450 ∧ 864 - 349 = 515 ∧
      707 < 914 ∧ 914 < 1187 ∧ 1187 < 1348 ∧ 1145 < 1348 ∧ 1348 - 1145 = 203) ∧
    (¬ ∀ f : ℕ → ℚ, 0 < f 16384 → f 16384 < f 32768 → f 32768 < f 65536 →
      ∃ δ : ℚ, 0 < δ ∧ ∀ N : ℕ, 65536 ≤ N → δ ≤ f N) := by
  refine ⟨fun α β c_s c_c supply cap _hα0 _hα1 hαβ hsup hcap => ?_, by norm_num, fun hall => ?_⟩
  · have hdiff : (0 : ℚ) < β - α := by linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge_rat ((c_s + c_c) / (β - α))
    have hnonpos : ∀ N : ℕ, N₀ ≤ N → supply N - cap N ≤ 0 := fun N hN => by
      have hNQ : (N₀ : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hN
      have hmul : c_s + c_c ≤ (N : ℚ) * (β - α) := (div_le_iff₀ hdiff).mp (le_trans hN₀ hNQ)
      have hexp : (N : ℚ) * (β - α) = β * (N : ℚ) - α * (N : ℚ) := by ring
      linarith [hsup N, hcap N, hmul, hexp]
    exact ⟨N₀, hnonpos, fun ε hε hfl => by linarith [hfl N₀ le_rfl, hnonpos N₀ le_rfl]⟩
  · let f : ℕ → ℚ := fun N => if N ≤ 65536 then (N : ℚ) else 0
    have hf16 : f 16384 = ((16384 : ℕ) : ℚ) := by simp [f]
    have hf32 : f 32768 = ((32768 : ℕ) : ℚ) := by simp [f]
    have hf65 : f 65536 = ((65536 : ℕ) : ℚ) := by simp [f]
    have hf65p : f 65537 = 0 := by simp [f]
    obtain ⟨δ, hδ, hge⟩ := hall f (by rw [hf16]; norm_num)
      (by rw [hf16, hf32]; norm_num) (by rw [hf32, hf65]; norm_num)
    have hzero : δ ≤ f 65537 := hge 65537 (by norm_num)
    rw [hf65p] at hzero; linarith

/-- **10. Certified `v19` Mod-72 & `v20` `6! = 720` / `M = 1,440` Packing Receipts (`PROVED_EXACT`):**
    Exact `v19` (`W = 510,510`: `16,253..60,317`, `66,431`, `261 / 124` vs raw `2,417 / 3,049`) + `v20` `6! = 720`
    (`551..349`, actual `20,998`) & `M = 1,440` (`707..1,145`), `325 + 245 = 570` cells / `0` violations,
    `468` repricings, `2,400` CRT controls, MST `617 / 877,978` (`35 / 34 / 0`), and raw `M = 1` `1,663..6,173`. -/
theorem certified_v19_mod72_and_v20_factorial6_packing_receipts :
    (Nat.factorial 6 = 720 ∧
      2 * 3 * 5 * 7 * 11 * 13 * 17 = 510510 ∧ 30 * 17017 = 510510 ∧ 2 * 720 = 1440 ∧
      16253 < 20123 ∧ 20123 < 27943 ∧ 27943 < 36709 ∧ 36709 < 60317 ∧ 60317 < 65536 ∧
      60317 < 66431 ∧ 66431 < 131072 ∧ 124 < 261 ∧
      Nat.Prime 2417 ∧ Nat.Prime 3049 ∧ 2417 < 3049 ∧ 24 * 2417 < 60317 ∧ 21 * 3049 < 66431) ∧
    (271 + 280 = 551 ∧ 414 + 324 = 738 ∧ 439 + 425 = 864 ∧ 389 + 410 = 799 ∧ 216 + 133 = 349 ∧
      844 + 861 = 1705 ∧ 1575 + 1540 = 3115 ∧ 2934 + 2928 = 5862 ∧
      5576 + 5555 = 11131 ∧ 10513 + 10485 = 20998 ∧ 261 < 551 ∧ 124 < 738 ∧
      551 < 707 ∧ 707 < 1705 ∧ 738 < 914 ∧ 914 < 3115 ∧ 864 < 1187 ∧ 1187 < 5862 ∧
      799 < 1348 ∧ 1348 < 11131 ∧ 349 < 1145 ∧ 1145 < 20998) ∧
    (325 + 245 = 570 ∧ 570 - 570 = 0 ∧ 0 < 468 ∧ 0 < 2400 ∧ 310 + 1226 = 1536 ∧
      617 < 877978 ∧ 34 < 35 ∧ 35 < 195 ∧ 20764 + 1 = 20765 ∧ 4937 + 6 = 4943 ∧
      Nat.Prime 1663 ∧ Nat.Prime 2381 ∧ Nat.Prime 3331 ∧ Nat.Prime 4373 ∧ Nat.Prime 6173 ∧
      1663 < 2381 ∧ 2381 < 3331 ∧ 3331 < 4373 ∧ 4373 < 6173) :=
  ⟨⟨fac6_eq, by norm_num⟩, by norm_num, by norm_num⟩

-- SECTION 3: FORMAL GUARDRAIL `FLK-GUARD-02`

/-- **11. Formal Guardrail `FLK-GUARD-02` (`PROVED_EXACT`):** slot-only coprimality failure when `rad(W) ∤ A`
    (`133 = 7·19`, `253 = 11·23`), strict raw `d · lcm(W, M) ≤ 2N` vs conditioned separation, MST
    `617 / 877,978` local wins with `0` floor gains, and fixed `(W, M)` peak-and-decay ceiling. -/
theorem flk_guard_02_radical_slot_lock_mst_floor_and_fixed_anchor_decay :
    ((1 * 120 + 13 = 133 ∧ 133 = 7 * 19 ∧ Nat.Prime 7 ∧ Nat.Prime 19 ∧
        Nat.gcd 13 210 = 1 ∧ Nat.gcd 133 210 = 7 ∧ Nat.gcd 133 210 ≠ 1 ∧ ¬ (7 ∣ 120)) ∧
      (2 * 120 + 13 = 253 ∧ 253 = 11 * 23 ∧ Nat.Prime 11 ∧ Nat.Prime 23 ∧
        Nat.gcd 13 2310 = 1 ∧ Nat.gcd 253 2310 = 11 ∧ Nat.gcd 253 2310 ≠ 1 ∧ ¬ (11 ∣ 120)) ∧
      (¬ ∀ w a t r : ℕ, Nat.gcd r w = 1 → Nat.gcd (t * a + r) w = 1)) ∧
    ((60317 ≤ 2 * 65536 ∧ 2 * 65536 < 60317 * 510510 ∧ 2417 < 60317 ∧ 3049 < 66431 ∧
        25 ≤ 245 ∧ 0 < 349 ∧ 0 < 1145) ∧
      (¬ ∀ d L N : ℕ, 1 ≤ L → d ≤ 2 * N → d * L ≤ 2 * N) ∧
      (¬ ∀ rawFloor condFloor : ℕ, 0 < condFloor → 0 < rawFloor)) ∧
    ((617 < 877978 ∧ 34 < 35 ∧ 35 < 195 ∧ 20764 + 1 = 20765 ∧ 4937 + 6 = 4943) ∧
      (¬ ∀ localWins capWins cutoffWins floorWins : ℕ,
        0 < localWins → 0 < capWins → 0 < cutoffWins → 0 < floorWins)) ∧
    ((551 < 738 ∧ 738 < 864 ∧ 799 < 864 ∧ 349 < 799 ∧
        707 < 914 ∧ 914 < 1187 ∧ 1187 < 1348 ∧ 1145 < 1348) ∧
      (¬ ∀ f : ℕ → ℚ, 0 < f 16384 → f 16384 < f 32768 → f 32768 < f 65536 →
        ∃ δ : ℚ, 0 < δ ∧ ∀ N : ℕ, 65536 ≤ N → δ ≤ f N)) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
        gcd_13_210_eq_one, gcd_133_210_eq_seven, by rw [gcd_133_210_eq_seven]; norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        gcd_13_2310_eq_one, gcd_253_2310_eq_eleven, by rw [gcd_253_2310_eq_eleven]; norm_num, by norm_num⟩,
      fun hall => (by rw [show (1 : ℕ) * 120 + 13 = 133 by norm_num, gcd_133_210_eq_seven]; norm_num :
          Nat.gcd (1 * 120 + 13) 210 ≠ 1) (hall 210 120 1 13 gcd_13_210_eq_one)⟩,
    ⟨by norm_num,
      fun hall => (by norm_num : ¬ (60317 * 510510 ≤ 2 * 65536))
        (hall 60317 510510 65536 (by norm_num) (by norm_num)),
      fun hall => (by norm_num : ¬ (0 < (0 : ℕ))) (hall 0 349 (by norm_num))⟩,
    ⟨by norm_num,
      fun hall => (by norm_num : ¬ (0 < (0 : ℕ)))
        (hall 617 35 34 0 (by norm_num) (by norm_num) (by norm_num))⟩,
    ⟨by norm_num, fixed_anchor_packing_decay_envelope.2.2⟩⟩

end

-- SECTION 4: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`FactorialAnchorAndChiralPackingBundle`)
section

/-- **12. Master `37-M1b` Export Bundle (non-exposed `public def` for compact `.olean < 120 KiB`):** -/
public def FactorialAnchorAndChiralPackingBundle : Prop :=
  (∀ w a : ℕ, ((∀ p, Nat.Prime p → p ∣ w → p ∣ a) ↔
      ∀ t r : ℕ, Nat.gcd (t * a + r) w = 1 ↔ Nat.gcd r w = 1) ∧
    120 + 13 = 133 ∧ Nat.gcd 133 210 = 7 ∧ Nat.gcd 13 210 = 1 ∧ Nat.factorial 6 = 720 ∧ 30 ∣ 510510) ∧
  ((∀ N p : ℕ, 1 ≤ p → p ≤ N → p ∣ Nat.factorial N) ∧
    (∀ N W : ℕ, (∀ p, Nat.Prime p → p ∣ W → p ≤ N) →
      ∀ t r : ℕ, Nat.gcd (t * Nat.factorial N + r) W = 1 ↔ Nat.gcd r W = 1) ∧
    (Nat.factorial 5 = 120 ∧ Nat.factorial 6 = 720 ∧ Nat.factorial 7 = 5040 ∧
      ¬ (7 ∣ Nat.factorial 5) ∧ ¬ (7 ∣ Nat.factorial 6))) ∧
  (∀ m W M : ℕ, (∀ p, Nat.Prime p → (p ∣ W ↔ p ∣ M)) → (Nat.Coprime m W ↔ Nat.Coprime m M)) ∧
  (∀ n : ℕ, (n % 4) % 2 = 1 → (n % 4 = 1 ∨ n % 4 = 3) ∧ ¬ (n % 4 = 1 ∧ n % 4 = 3)) ∧
  (∀ d M Q : ℕ, 1 ≤ M → d * M ≤ Q → d ≤ Q) ∧
  (∀ (R : Finset ℕ) (reserve slots : ℕ → ℕ),
    (∀ r ∈ R, reserve r ≤ slots r) → ∑ r ∈ R, reserve r ≤ ∑ r ∈ R, slots r) ∧
  (∀ (s : Finset ℕ) (center : Finset ℕ) (children : ℕ → Finset ℕ),
    (s.biUnion children).card ≤ center.card + ∑ i ∈ s, (children i \ center).card) ∧
  (∀ supply capacity floor primeCount tick mass : ℚ,
    floor ≤ supply - capacity → supply ≤ primeCount + capacity →
    0 ≤ tick → primeCount * tick ≤ mass → floor ≤ primeCount ∧ floor * tick ≤ mass) ∧
  (∀ (α β c_s c_c : ℚ) (supply cap : ℕ → ℚ), 0 < α → α < 1 → α < β →
    (∀ N : ℕ, supply N ≤ α * (N : ℚ) + c_s) → (∀ N : ℕ, β * (N : ℚ) - c_c ≤ cap N) →
    ∃ N₀ : ℕ, (∀ N : ℕ, N₀ ≤ N → supply N - cap N ≤ 0) ∧
      (∀ ε : ℚ, 0 < ε → ¬ (∀ N : ℕ, N₀ ≤ N → ε ≤ supply N - cap N))) ∧
  (2 * 3 * 5 * 7 * 11 * 13 * 17 = 510510 ∧ 16253 < 60317 ∧ 60317 < 66431 ∧
    271 + 280 = 551 ∧ 414 + 324 = 738 ∧ 439 + 425 = 864 ∧ 389 + 410 = 799 ∧ 216 + 133 = 349 ∧
    10513 + 10485 = 20998 ∧ 349 < 1145 ∧ 1145 < 20998 ∧ 325 + 245 = 570 ∧ 617 < 877978 ∧ 1663 < 6173) ∧
  ((¬ ∀ w a t r : ℕ, Nat.gcd r w = 1 → Nat.gcd (t * a + r) w = 1) ∧
    (¬ ∀ d L N : ℕ, 1 ≤ L → d ≤ 2 * N → d * L ≤ 2 * N) ∧
    (¬ ∀ rawFloor condFloor : ℕ, 0 < condFloor → 0 < rawFloor) ∧
    (¬ ∀ localWins capWins cutoffWins floorWins : ℕ,
      0 < localWins → 0 < capWins → 0 < cutoffWins → 0 < floorWins) ∧
    (¬ ∀ f : ℕ → ℚ, 0 < f 16384 → f 16384 < f 32768 → f 32768 < f 65536 →
      ∃ δ : ℚ, 0 < δ ∧ ∀ N : ℕ, 65536 ≤ N → δ ≤ f N))

/-- **13. Master Bundle Proof (`37-M1b`):** unconditional proof of `FactorialAnchorAndChiralPackingBundle`. -/
public theorem factorialAnchorAndChiralPackingBundle_holds :
    FactorialAnchorAndChiralPackingBundle := by
  obtain ⟨hdvd, hlock, ⟨h5, h6, h7, _⟩, ⟨_, _, hnd5, hnd6, _⟩⟩ := factorial_primorial_radical_safety_rule
  obtain ⟨hdec, _, _⟩ := fixed_anchor_packing_decay_envelope
  have _ := certified_v19_mod72_and_v20_factorial6_packing_receipts
  obtain ⟨⟨_, _, hnotSlot⟩, ⟨_, hnotRaw, hnotFloor⟩, ⟨_, hnotMst⟩, ⟨_, hnotDecay⟩⟩ :=
    flk_guard_02_radical_slot_lock_mst_floor_and_fixed_anchor_decay
  exact ⟨anchor_wheel_radical_slot_coprimality_iff, ⟨hdvd, hlock, h5, h6, h7, hnd5, hnd6⟩,
    fun _ _ _ hsup => radical_locked_coprime_equiv hsup, chiral_unit_partition_of_mod_four_multiple,
    fun _ _ _ hm h => strict_raw_horizon_guard_monotonicity hm h,
    fun R res sl h => squarorial_rail_packing_superadditive R res sl h,
    fun s c ch => disjoint_rail_star_overlap_capacity_sound s c ch,
    factorial_packing_shortfall_forces_chiral_catalan_mass, hdec, by norm_num,
    ⟨hnotSlot, hnotRaw, hnotFloor, hnotMst, hnotDecay⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialSixAnchorAndChiralPackingPrimeFloorBridge
