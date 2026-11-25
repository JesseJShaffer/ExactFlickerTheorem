import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Canonical prime words and variable-rank proper-clear bounds

Every positive natural number has one nondecreasing prime-factor word, with
repeated primes retained. For a composite n, proper clearing of prime sources
through z implies that its least prime factor and hence every prime factor
exceeds z. Thus (z+1)^length <= n. The strict physical bound
n <= B < (z+1)^k gives 2 <= length < k for any natural k.

The proper-source guard is p*p <= n; primes themselves are not silently erased.
These results establish canonical ownership and a variable rank bound, not a
complete finite prefix enumeration or a strict donor-surplus estimate.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- A nondecreasing prime-factor word. Repetitions are permitted. -/
def IsPrimeWord (w : List ℕ) : Prop :=
  w.SortedLE ∧ ∀ p ∈ w, p.Prime

theorem primeFactorsList_isPrimeWord (n : ℕ) : IsPrimeWord n.primeFactorsList := by
  exact ⟨Nat.primeFactorsList_sorted n, fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩

/-- Sorting the unique prime-factor multiset gives the unique word, including repeats. -/
theorem prime_word_eq_primeFactorsList {n : ℕ} {w : List ℕ}
    (hw : IsPrimeWord w) (hprod : w.prod = n) : w = n.primeFactorsList := by
  exact List.Perm.eq_of_sortedLE hw.1 (Nat.primeFactorsList_sorted n)
    (Nat.primeFactorsList_unique hprod hw.2)

theorem prime_word_unique {u v : List ℕ} (hu : IsPrimeWord u) (hv : IsPrimeWord v)
    (hprod : u.prod = v.prod) : u = v := by
  exact (prime_word_eq_primeFactorsList hu hprod).trans
    (prime_word_eq_primeFactorsList hv rfl).symm

/-- A product of r factors each at least z is at least z^r. -/
theorem pow_length_le_prod_of_forall_le (z : ℕ) (w : List ℕ)
    (h : ∀ p ∈ w, z ≤ p) : z ^ w.length ≤ w.prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
      have hp : z ≤ p := h p (by simp)
      have ht : z ^ w.length ≤ w.prod := ih (fun q hq => h q (by simp [hq]))
      simpa only [List.length_cons, List.prod_cons, pow_succ'] using Nat.mul_le_mul hp ht

/-- No prime source through z properly owns n. The onset p*p <= n is retained. -/
def ProperClearThrough (z n : ℕ) : Prop :=
  ∀ p, p.Prime → p ≤ z → ¬ (p * p ≤ n ∧ p ∣ n)

theorem minFac_gt_of_properClear {z n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hclear : ProperClearThrough z n) : z < n.minFac := by
  by_contra h
  have hle : n.minFac ≤ z := le_of_not_gt h
  apply hclear n.minFac (Nat.minFac_prime (by omega)) hle
  exact ⟨by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hcomp,
    Nat.minFac_dvd n⟩

theorem prime_factor_gt_of_properClear {z n p : ℕ} (hn : 2 ≤ n)
    (hcomp : ¬ n.Prime) (hclear : ProperClearThrough z n)
    (hp : p.Prime) (hpn : p ∣ n) : z < p := by
  exact (minFac_gt_of_properClear hn hcomp hclear).trans_le
    (Nat.minFac_le_of_dvd hp.two_le hpn)

theorem primeFactorsList_all_gt_of_properClear {z n : ℕ} (hn : 2 ≤ n)
    (hcomp : ¬ n.Prime) (hclear : ProperClearThrough z n) :
    ∀ p ∈ n.primeFactorsList, z < p := by
  intro p hp
  exact prime_factor_gt_of_properClear hn hcomp hclear
    (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

/-- A genuine composite has at least two prime factors, counted with multiplicity. -/
theorem primeFactorsList_length_ge_two_of_composite {n : ℕ}
    (hn : 2 ≤ n) (hcomp : ¬ n.Prime) : 2 ≤ n.primeFactorsList.length := by
  have hpos : 0 < n.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr (by omega))
  have hnotone : n.primeFactorsList.length ≠ 1 := by
    intro hlen
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have hpn : p = n := by simpa only [hp, List.prod_singleton] using
      (Nat.prod_primeFactorsList (by omega : n ≠ 0))
    exact hcomp (hpn ▸ hpprime)
  omega

/-- The proper clear bounds the physical product at the actual multiplicity rank. -/
theorem pow_rank_le_of_properClear {z n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hclear : ProperClearThrough z n) : (z + 1) ^ n.primeFactorsList.length ≤ n := by
  calc
    (z + 1) ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
      pow_length_le_prod_of_forall_le (z + 1) n.primeFactorsList
        (fun p hp => primeFactorsList_all_gt_of_properClear hn hcomp hclear p hp)
    _ = n := Nat.prod_primeFactorsList (by omega)

/-- The cutoff rank k is a variable; the strict B < (z+1)^k boundary is explicit. -/
theorem rank_lt_of_properClear {z n B k : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hclear : ProperClearThrough z n) (hB : n ≤ B) (hthreshold : B < (z + 1) ^ k) :
    n.primeFactorsList.length < k := by
  by_contra h
  have hk : k ≤ n.primeFactorsList.length := le_of_not_gt h
  have hpow : (z + 1) ^ k ≤ (z + 1) ^ n.primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega) hk
  have hsmall : (z + 1) ^ k ≤ B :=
    (hpow.trans (pow_rank_le_of_properClear hn hcomp hclear)).trans hB
  omega

theorem properClear_rank_bounds {z n B k : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hclear : ProperClearThrough z n) (hB : n ≤ B) (hthreshold : B < (z + 1) ^ k) :
    2 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length < k := by
  exact ⟨primeFactorsList_length_ge_two_of_composite hn hcomp,
    rank_lt_of_properClear hn hcomp hclear hB hthreshold⟩

/-- One canonical word owns each surviving composite; all factors and ranks satisfy
the declared proper-clear and physical bounds. This is not a finite enumeration. -/
theorem properClear_canonical_word {z n B k : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime)
    (hclear : ProperClearThrough z n) (hB : n ≤ B) (hthreshold : B < (z + 1) ^ k) :
    ∃! w : List ℕ, IsPrimeWord w ∧ w.prod = n ∧ 2 ≤ w.length ∧ w.length < k ∧
      ∀ p ∈ w, z < p := by
  refine ⟨n.primeFactorsList, ?_, ?_⟩
  · exact ⟨primeFactorsList_isPrimeWord n, Nat.prod_primeFactorsList (by omega),
      primeFactorsList_length_ge_two_of_composite hn hcomp,
      rank_lt_of_properClear hn hcomp hclear hB hthreshold,
      primeFactorsList_all_gt_of_properClear hn hcomp hclear⟩
  · intro w hw
    exact prime_word_eq_primeFactorsList hw.1 hw.2.1

end FiveUP.MUR.ReciprocalCofactor
