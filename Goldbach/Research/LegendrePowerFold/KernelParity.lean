import Goldbach.Research.CubicRSC.NestingDollRSC
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {α : Type} [DecidableEq α]

theorem add_mark_bits (A : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ A, f x % 2 = g x % 2) :
    (∑ x ∈ A, f x) % 2 = (∑ x ∈ A, g x) % 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,Nat.add_mod (g x),
      h x (mem_insert_self ..),ih fun y hy => h y (mem_insert_of_mem hy)]

variable {D t h : ℕ}

/-- Every distinct contributor to the Newton kernel supplies a binary factor.
No assumption of coprimality between the kernel and the amplitude. -/
theorem kernel_binary_factors (hs : Squarefree D) (ht : 0 < t) :
    2^D.primeFactors.card ∣ (D*t^2).divisors.card := by
  have ht' := pow_ne_zero 2 ht.ne'
  have hn := mul_ne_zero hs.ne_zero ht'
  rw [Nat.card_divisors hn,← prod_const]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset D.primeFactors _ _
    (Nat.primeFactors_mono (dvd_mul_right D (t^2)) hn))
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_mul hs.ne_zero ht',Finsupp.add_apply,
    Nat.factorization_eq_one_of_squarefree hs hpr hd,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact ⟨t.factorization p + 1,by ring⟩

theorem composite_kernel_even (hs : Squarefree D) (hD : 1 < D) (hn : ¬ D.Prime)
    (ht : 0 < t) (hc : 2*h = (D*t^2).divisors.card) : h % 2 = 0 := by
  have h2 : 2 ≤ D.primeFactors.card := by
    have hp : 0 < D.primeFactors.card := card_pos.mpr (nonempty_iff_ne_empty.mpr
      (fun h => (Nat.primeFactors_eq_empty.mp h).elim hs.ne_zero hD.ne'))
    apply lt_of_le_of_ne (show 1 ≤ D.primeFactors.card from hp)
    intro he
    obtain ⟨p,he⟩ := card_eq_one.mp he.symm
    have hm := Nat.prod_primeFactors_of_squarefree hs
    rw [he,prod_singleton] at hm
    apply hn
    exact hm ▸ (Nat.mem_primeFactors.mp (show p ∈ D.primeFactors by rw [he]; simp)).1
  have hd := dvd_trans (Nat.pow_dvd_pow 2 h2) (kernel_binary_factors hs ht)
  rw [← hc, sq] at hd
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd)

theorem square_divisors_odd (ht : 0 < t) : Odd (t^2).divisors.card := by
  rw [Nat.card_divisors (pow_ne_zero 2 ht.ne'),Nat.factorization_pow]
  generalize (t^2).primeFactors = S
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (show Odd (1 : ℕ) from ⟨0,rfl⟩)
  | @insert p S hp ih =>
    rw [prod_insert hp,Finsupp.smul_apply,smul_eq_mul]
    exact Odd.mul ⟨t.factorization p,rfl⟩ ih

theorem prime_kernel_odd (hp : D.Prime) (ht : 0 < t) (hlt : t < D)
    (hc : 2*h = (D*t^2).divisors.card) : h % 2 = 1 := by
  have ha := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht hlt)
  rw [(ha.pow_right 2).card_divisors_mul,prime_divisor_count hp] at hc
  rw [Nat.mul_left_cancel (by norm_num) hc]
  exact Nat.odd_iff.mp (square_divisors_odd ht)

/-- All subsets of the amplitude's prime sources occur exactly once. -/
theorem square_scale_count (ht : 0 < t) :
    (t.divisors.filter Squarefree).card = 2^t.primeFactors.card := by
  rw [←card_val,Nat.divisors_filter_squarefree ht.ne',Multiset.card_map,
    card_val,card_powerset,Nat.factors_eq]
  rfl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
