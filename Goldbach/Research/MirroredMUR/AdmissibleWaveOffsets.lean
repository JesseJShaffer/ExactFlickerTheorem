import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Prime differences on physical copies of one fixed wave. The only analytic
input to the transfer is the stated prime-tuple theorem for translates. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

def admissibleOffsets (H : Finset ℕ) : Prop :=
  ∀ p, p.Prime → ∃ r < p, ∀ h ∈ H, h % p ≠ r

/-- The natural-number version of DHL[k,2] for admissible translates. -/
def twoPrimesInTranslates (k : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card = k → admissibleOffsets H → ∀ N : ℕ,
    ∃ n ≥ N, ∃ a ∈ H, ∃ b ∈ H, a < b ∧ (n+a).Prime ∧ (n+b).Prime

def recurringPrimeDifference (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ q ≥ N, q.Prime ∧ (q+d).Prime

/-- Infinitely many successful translates give one fixed recurring difference
of this particular tuple, even when the successful two slots vary. -/
theorem recurring_difference_in_tuple {k : ℕ} (tuples : twoPrimesInTranslates k)
    {H : Finset ℕ} (size : H.card = k) (admissible : admissibleOffsets H) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ recurringPrimeDifference (b-a) := by
  classical
  by_contra! noPair
  have stop (ij : ℕ × ℕ) : ∃ N : ℕ, ∀ n ≥ N, ij.1 ∈ H → ij.2 ∈ H → ij.1 < ij.2 →
      ¬((n+ij.1).Prime ∧ (n+ij.2).Prime) := by
    by_cases ok : ij.1 ∈ H ∧ ij.2 ∈ H ∧ ij.1 < ij.2
    · have bad := noPair ij.1 ok.1 ij.2 ok.2.1 ok.2.2
      unfold recurringPrimeDifference at bad
      push Not at bad
      obtain ⟨N, beyond⟩ := bad
      refine ⟨N, fun n hn _ _ _ primes => beyond (n+ij.1) (hn.trans (Nat.le_add_right n ij.1)) primes.1 ?_⟩
      rw [Nat.add_assoc, Nat.add_sub_of_le ok.2.2.le]
      exact primes.2
    · exact ⟨0, fun _ _ ha hb lt _ => ok ⟨ha, hb, lt⟩⟩
  choose cutoff blocks using stop
  obtain ⟨n, above, a, ha, b, hb, lt, pa, pb⟩ := tuples H size admissible ((H.product H).sup cutoff)
  exact blocks (a,b) n ((Finset.le_sup (f := cutoff) (Finset.mem_product.mpr ⟨ha,hb⟩)).trans above)
    ha hb lt ⟨pa,pb⟩

/-- Guaranteed population after removing one least occupied residue for each
listed prime which does not already divide the wave. -/
def residueSieveSupply (W : ℕ) : List ℕ → ℕ → ℕ
  | [], n => n
  | p :: rest, n => residueSieveSupply W rest (if p ∣ W then n else n - n/p)

private theorem omit_one_residue (H : Finset ℕ) {p : ℕ} (pos : 0 < p) :
    ∃ a < p, H.card - H.card/p ≤ (H.filter fun x => x%p ≠ a).card := by
  have bound : H.card < (Finset.range p).card * (H.card/p+1) := by
    rw [Finset.card_range, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  obtain ⟨a, ha, small⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (f := fun n : ℕ => n%p) bound
  have split := H.card_filter_add_card_filter_not (fun n => n%p = a)
  change (H.filter (fun x => x%p = a)).card + (H.filter (fun x => x%p ≠ a)).card = H.card at split
  exact ⟨a, Finset.mem_range.mp ha,
    Nat.sub_le_iff_le_add'.mpr (split.symm.trans_le (Nat.add_le_add_right (Nat.le_of_lt_succ small) _))⟩

theorem sieve_offsets_on_wave (W : ℕ) (rows : List ℕ) (primeRows : ∀ p ∈ rows, p.Prime)
    {H : Finset ℕ} (lattice : ∀ h ∈ H, W ∣ h) {n : ℕ} (supply : n ≤ H.card) :
    ∃ T ⊆ H, residueSieveSupply W rows n ≤ T.card ∧
      ∀ p ∈ rows, ∃ a < p, ∀ h ∈ T, h%p ≠ a := by
  induction rows generalizing H n with
  | nil => exact ⟨H, Finset.Subset.refl _, supply, by simp⟩
  | cons p rest ih =>
    have pp := primeRows p (List.mem_cons_self ..)
    have tail : ∀ q ∈ rest, q.Prime := fun q hq => primeRows q (List.mem_cons_of_mem _ hq)
    by_cases shared : p ∣ W
    · obtain ⟨T, sub, count, omitted⟩ := ih tail lattice supply
      refine ⟨T, sub, by simpa [residueSieveSupply, shared] using count, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨1, pp.one_lt, fun h hh => by
          rw [Nat.mod_eq_zero_of_dvd (shared.trans (lattice h (sub hh)))]
          exact Nat.zero_ne_one⟩
      · exact omitted q later
    · obtain ⟨U, subU, sizeU⟩ := Finset.exists_subset_card_eq supply
      obtain ⟨a, ha, retain⟩ := omit_one_residue U pp.pos
      rw [sizeU] at retain
      have into : U.filter (fun x => x%p ≠ a) ⊆ H := (Finset.filter_subset ..).trans subU
      obtain ⟨T, sub, count, omitted⟩ := ih tail (fun h hh => lattice h (into hh)) retain
      refine ⟨T, sub.trans into, by simpa [residueSieveSupply, shared] using count, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨a, ha, fun h hh => (Finset.mem_filter.mp (sub hh)).2⟩
      · exact omitted q later

private theorem omit_large_modulus (H : Finset ℕ) {p : ℕ} (large : H.card < p) :
    ∃ a < p, ∀ h ∈ H, h%p ≠ a := by
  classical
  have size : H.card < (Finset.range p).card * 1 := by simpa using large
  obtain ⟨a, ha, empty⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (f := fun n : ℕ => n%p) size
  refine ⟨a, Finset.mem_range.mp ha, fun h hh eq => ?_⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ empty))
    (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh,eq⟩⟩)

/-- The exact-physical difference W*(j-i) recurs among offsets in any bank
large enough for the residue sieve to retain k admissible copies. -/
theorem recurring_difference_on_wave {W k K : ℕ} (pos : 0 < W)
    (tuples : twoPrimesInTranslates k) (rows : List ℕ) (primeRows : ∀ p ∈ rows, p.Prime)
    (complete : ∀ p, p.Prime → p ≤ k → p ∈ rows) (enough : k ≤ residueSieveSupply W rows K)
    (U : Finset ℕ) (size : K ≤ U.card) :
    ∃ i ∈ U, ∃ j ∈ U, i < j ∧ recurringPrimeDifference (W*(j-i)) := by
  classical
  let H := U.image (W*·)
  have card : H.card = U.card := Finset.card_image_of_injective _ (fun _ _ eq => Nat.mul_left_cancel pos eq)
  have lattice (h : ℕ) (hh : h ∈ H) : W ∣ h := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact dvd_mul_right W i
  obtain ⟨T, sub, enoughT, omitted⟩ := sieve_offsets_on_wave W rows primeRows lattice (size.trans_eq card.symm)
  obtain ⟨A, keep, kA⟩ := Finset.exists_subset_card_eq (enough.trans enoughT)
  have admissible : admissibleOffsets A := by
    intro p prime
    by_cases small : p ≤ k
    · obtain ⟨a, ha, skip⟩ := omitted p (complete p prime small)
      exact ⟨a,ha,fun h hh => skip h (keep hh)⟩
    · exact omit_large_modulus A (kA.trans_lt (Nat.lt_of_not_ge small))
  obtain ⟨a, ha, b, hb, earlier, gap⟩ := recurring_difference_in_tuple tuples kA admissible
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (sub (keep ha))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (sub (keep hb))
  exact ⟨i, hi, j, hj, (Nat.lt_of_mul_lt_mul_left earlier), by rwa [Nat.mul_sub]⟩

/-- Prime order for the 50-tuple estimate. Removing a least occupied class
in this order gives the listed integer bounds on the ordinary and 420 tracks. -/
def tuplePrimes50 : List ℕ := [2,3,5,7,37,41,43,23,17,13,31,47,29,19,11]

theorem tuplePrimes50_spec (p : ℕ) : p ∈ tuplePrimes50 ↔ p.Prime ∧ p ≤ 50 := by
  constructor
  · simp only [tuplePrimes50, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · rintro ⟨hp, bound⟩
    interval_cases p <;> norm_num [tuplePrimes50] at *

theorem wave_supply_50 :
    residueSieveSupply 2 tuplePrimes50 152 = 50 ∧
    residueSieveSupply 6 tuplePrimes50 102 = 50 ∧
    residueSieveSupply 12 tuplePrimes50 102 = 50 ∧
    residueSieveSupply 30 tuplePrimes50 82 = 50 ∧
    residueSieveSupply 210 tuplePrimes50 71 = 50 ∧
    residueSieveSupply 420 tuplePrimes50 71 = 50 ∧
    residueSieveSupply 614889782588491410 tuplePrimes50 50 = 50 := by
  norm_num [residueSieveSupply, tuplePrimes50, Nat.dvd_iff_mod_eq_zero]

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
