import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Saito.Run37.FactorialPackingW2

def unitAt (w x : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ w → x % p ≠ 0

theorem anchor_wheel_radical_slot_coprimality_iff (w a : ℕ) :
    ((∀ p, Nat.Prime p → p ∣ w → p ∣ a) ↔
      ∀ t r : ℕ, Nat.gcd (t * a + r) w = 1 ↔ Nat.gcd r w = 1) ∧
    120 + 13 = 133 ∧ Nat.gcd 133 210 = 7 ∧ Nat.gcd 13 210 = 1 ∧
    Nat.factorial 6 = 720 ∧ 30 ∣ 510510 := by
  have test (x : ℕ) : Nat.gcd x w = 1 ↔ unitAt w x := by
    constructor
    · intro h p hp hw hz
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) hw
      rw [h] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    · intro h
      by_contra hn
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
      exact h p hp (hd.trans (Nat.gcd_dvd_right x w))
        (Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_left x w)))
  constructor
  · constructor
    · intro lock t r
      rw [test, test]
      have phase (p : ℕ) (hp : Nat.Prime p) (hw : p ∣ w) :
          (t * a + r) % p = r % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (lock p hp hw)]
        simp
      constructor <;> intro h p hp hw <;>
        simpa only [phase p hp hw] using h p hp hw
    · intro waves p hp hw
      by_contra ha
      letI : NeZero p := ⟨hp.ne_zero⟩
      let b : ZMod p := -(a : ZMod p)⁻¹
      have hi := ZMod.coe_mul_inv_eq_one a (hp.coprime_iff_not_dvd.mpr ha).symm
      have hz : ((b.val * a + 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
        change -(a : ZMod p)⁻¹ * (a : ZMod p) + 1 = 0
        rw [neg_mul, mul_comm ((a : ZMod p)⁻¹) (a : ZMod p), hi]
        simp
      have hx := (waves b.val 1).mpr (by simp)
      exact (test _).mp hx p hp hw
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hz))
  · norm_num [Nat.gcd, Nat.factorial]

theorem chiral_unit_partition_of_mod_four_multiple (n : ℕ)
    (hu : (n % 4) % 2 = 1) :
    (n % 4 = 1 ∨ n % 4 = 3) ∧ ¬ (n % 4 = 1 ∧ n % 4 = 3) := by
  have h := Nat.mod_lt n (by norm_num : 0 < 4)
  generalize n % 4 = a at *
  interval_cases a <;> norm_num at *

theorem disjoint_rail_star_overlap_capacity_sound
    {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (center : Finset α) (children : ι → Finset α) :
    (s.biUnion children).card ≤
      center.card + ∑ i ∈ s, (children i \ center).card := by
  classical
  have h : s.biUnion children ⊆ center ∪ s.biUnion (fun i => children i \ center) := by
    intro x hx
    by_cases hc : x ∈ center
    · exact Finset.mem_union_left _ hc
    · obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_sdiff.mpr ⟨hix, hc⟩⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _))

theorem factorial_packing_shortfall_forces_chiral_catalan_mass
    (supply capacity floor primeCount tick mass : ℚ)
    (hfloor : floor ≤ supply - capacity)
    (hpartition : supply ≤ primeCount + capacity)
    (htick : 0 ≤ tick) (hweight : primeCount * tick ≤ mass) :
    floor ≤ primeCount ∧ floor * tick ≤ mass := by
  have h : floor ≤ primeCount := by linarith
  exact ⟨h, (mul_le_mul_of_nonneg_right h htick).trans hweight⟩

end Saito.Run37.FactorialPackingW2
