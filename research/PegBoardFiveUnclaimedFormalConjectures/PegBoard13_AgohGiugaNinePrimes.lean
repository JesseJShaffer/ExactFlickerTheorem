import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Peg Board Point #13 — Giuga's Nine-Prime-Factor Lower Bound

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean` (`Nat.Composite`)
- `FormalConjectures/Wikipedia/AgohGiuga.lean`
  (`AgohGiuga.IsStrongGiuga`, `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga`)

Pure discrete proof over `ℕ`, `ZMod p`, and `ℚ`:
1. Block-period reduction of `∑ i ∈ Ioo 0 a, i ^ (a - 1)` in `ZMod p` for every prime `p ∣ a`.
2. Cyclic-generator evaluation of `∑ x : ZMod p, x ^ k` (`-1` if `p - 1 ∣ k`, `0` otherwise).
3. Extraction of `Odd a`, `Squarefree a`, and `∀ p ∈ a.primeFactors, p ∣ a / p - 1`.
4. Deduction of `1 < ∑ p ∈ a.primeFactors, (1 / p : ℚ)`.
5. Pivot comparison at `1 / 24` against `P8 = {3, 5, 7, 11, 13, 17, 19, 23}`, whose reciprocal
   sum is `111429982 / 111546435 < 1`.
-/

/-- Verbatim upstream abbreviation from `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace AgohGiuga

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/AgohGiuga.lean`. -/
def IsStrongGiuga (n : ℕ) : Prop :=
  n.Composite ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)

private theorem sum_Ioo_cast_eq_sum_range {p a k : ℕ} (ha : 0 < a) (hk : k ≠ 0) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ k : ℕ) : ZMod p) =
      ∑ i ∈ Finset.range a, (i : ZMod p) ^ k := by
  push_cast
  have hsplit : Finset.range a = insert 0 (Finset.Ioo 0 a) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · intro hx
      cases x with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr ⟨Nat.succ_pos m, hx⟩
    · rintro (rfl | ⟨_, hx⟩)
      · exact ha
      · exact hx
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ioo 0 a := by
    simp only [Finset.mem_Ioo, lt_self_iff_false, false_and, not_false_eq_true]
  rw [hsplit, Finset.sum_insert h0_not_mem, Nat.cast_zero, zero_pow hk, zero_add]

private theorem sum_range_mul_zmod (p k : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (p * m), (i : ZMod p) ^ k =
      (m : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ k
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul_zmod p k m]
    have hshift :
        ∑ r ∈ Finset.range p, ((p * m + r : ℕ) : ZMod p) ^ k =
          ∑ r ∈ Finset.range p, (r : ZMod p) ^ k := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hshift, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem sum_range_eq_sum_univ_zmod {p : ℕ} [NeZero p] (f : ZMod p → ZMod p) :
    ∑ r ∈ Finset.range p, f (r : ZMod p) = ∑ x : ZMod p, f x := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => f (r : ZMod p)) p]
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun i => ?_
  have hval : ((ZMod.finEquiv p) i).val = i.val := by
    cases p with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rfl
  have hcast : ((i.val : ℕ) : ZMod p) = ZMod.finEquiv p i := by
    rw [← hval, ZMod.natCast_zmod_val]
  exact congrArg f hcast

private theorem sum_pow_zmod_eq_neg_one_of_dvd {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hk : k ≠ 0) (hdvd : p - 1 ∣ k) :
    ∑ x : ZMod p, x ^ k = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := hdvd
  have hterm : ∀ x : ZMod p, x ^ k = if x = 0 then 0 else 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [zero_pow hk]
    · simp only [hx, ↓reduceIte]
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have hfilt : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]

private theorem sum_pow_zmod_eq_zero_of_not_dvd {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hndvd : ¬ (p - 1 ∣ k)) :
    ∑ x : ZMod p, x ^ k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne_one : ((g : ZMod p) ^ k) ≠ 1 := by
    intro h1
    apply hndvd
    rw [← hord]
    refine orderOf_dvd_of_pow_eq_one ?_
    ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1
  have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    have h1 : ∑ x : ZMod p, (g : ZMod p) ^ k * x ^ k =
        ∑ x : ZMod p, ((g : ZMod p) * x) ^ k := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow]
    rw [h1]
    exact Fintype.sum_equiv (Units.mulLeft g) _ _ (fun _ => rfl)
  have hdiff : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hgk_ne_one)

/-- Every strong Giuga number `a` satisfies `p - 1 ∣ a - 1` and `p ∣ a / p - 1` for every prime
divisor `p ∣ a`. -/
theorem strongGiuga_prime_conditions {a p : ℕ} (ha : IsStrongGiuga a)
    (hp : p.Prime) (hpa : p ∣ a) :
    (p - 1 ∣ a - 1) ∧ (p ∣ a / p - 1) ∧ ¬ (p ∣ a / p) := by
  have ha_gt1 : 1 < a := ha.1.1
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
  have ham1_ne0 : a - 1 ≠ 0 := Nat.sub_ne_zero_of_lt ha_gt1
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum_zero : ((1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (hpa.trans ha.2)
  rw [Nat.cast_add, Nat.cast_one, sum_Ioo_cast_eq_sum_range ha_pos ham1_ne0] at hsum_zero
  have hm_eq : a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
  have hblock :
      ∑ i ∈ Finset.range a, (i : ZMod p) ^ (a - 1) =
        ((a / p : ℕ) : ZMod p) * ∑ x : ZMod p, x ^ (a - 1) := by
    conv_lhs => arg 1; rw [hm_eq]
    rw [sum_range_mul_zmod, sum_range_eq_sum_univ_zmod (fun x : ZMod p => x ^ (a - 1))]
  rw [hblock] at hsum_zero
  have hpm1_dvd : p - 1 ∣ a - 1 := by
    by_contra hndvd
    rw [sum_pow_zmod_eq_zero_of_not_dvd hp hndvd, mul_zero, add_zero] at hsum_zero
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero hsum_zero
  rw [sum_pow_zmod_eq_neg_one_of_dvd hp ham1_ne0 hpm1_dvd, mul_neg_one] at hsum_zero
  have hquot_one : ((a / p : ℕ) : ZMod p) = 1 := by
    have h1 : (1 : ZMod p) - ((a / p : ℕ) : ZMod p) = 0 := by
      simpa [sub_eq_add_neg] using hsum_zero
    exact (sub_eq_zero.mp h1).symm
  have hquot_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd ha_pos hpa) hp.pos
  have hp_dvd_sub : p ∣ a / p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hquot_pos, hquot_one, Nat.cast_one, sub_self]
  have hp_ndvd_quot : ¬ (p ∣ a / p) := by
    intro hdiv
    have h0 : ((a / p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    rw [hquot_one] at h0
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h0
  exact ⟨hpm1_dvd, hp_dvd_sub, hp_ndvd_quot⟩

/-- Every strong Giuga number is squarefree. -/
theorem squarefree_of_isStrongGiuga {a : ℕ} (ha : IsStrongGiuga a) : Squarefree a := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpa : p ∣ a := dvd_trans (dvd_mul_right p p) hpp
  have hndvd : ¬ (p ∣ a / p) := (strongGiuga_prime_conditions ha hp hpa).2.2
  apply hndvd
  obtain ⟨k, hk⟩ := hpp
  have hdiv : a / p = p * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨k, hdiv⟩

/-- Every strong Giuga number is odd. -/
theorem odd_of_isStrongGiuga {a : ℕ} (ha : IsStrongGiuga a) : Odd a := by
  by_contra hnot_odd
  have heven : Even a := Nat.not_odd_iff_even.mp hnot_odd
  have h2a : 2 ∣ a := even_iff_two_dvd.mp heven
  have h2_ndvd : ¬ (2 ∣ a / 2) := (strongGiuga_prime_conditions ha Nat.prime_two h2a).2.2
  have hq_gt1 : 1 < a / 2 := by
    have hpos : 0 < a / 2 := Nat.div_pos (Nat.le_of_dvd (lt_trans zero_lt_one ha.1.1) h2a) (by norm_num)
    by_contra hle
    have heq1 : a / 2 = 1 := by linarith
    have ha2 : a = 2 := by
      have := Nat.mul_div_cancel' h2a
      linarith
    rw [ha2] at ha
    exact ha.1.2 Nat.prime_two
  set q := (a / 2).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (ne_of_gt hq_gt1)
  have hq_dvd_half : q ∣ a / 2 := Nat.minFac_dvd (a / 2)
  have hq_dvd_a : q ∣ a := hq_dvd_half.trans (Nat.div_dvd_of_dvd h2a)
  have hq_ne2 : q ≠ 2 := fun h => h2_ndvd (h ▸ hq_dvd_half)
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne2
  have h2_dvd_qm1 : 2 ∣ q - 1 := by
    obtain ⟨t, ht⟩ := hq_odd
    exact ⟨t, by rw [ht, Nat.add_sub_cancel]⟩
  have h2_dvd_am1 : 2 ∣ a - 1 := h2_dvd_qm1.trans (strongGiuga_prime_conditions ha hq_prime hq_dvd_a).1
  obtain ⟨r, hr⟩ := h2a
  obtain ⟨s, hs⟩ := h2_dvd_am1
  have ha1 : 1 ≤ a := le_of_lt ha.1.1
  have hcontra : 2 * r = 2 * s + 1 := by
    have : a - 1 + 1 = a := Nat.sub_add_cancel ha1
    linarith
  have hmod := congrArg (· % 2) hcontra
  norm_num [Nat.mul_mod_right, Nat.add_mod] at hmod

private theorem finset_prod_dvd_of_pairwise_coprime {M : ℕ} :
    ∀ S : Finset ℕ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q) →
      (∀ p ∈ S, p ∣ M) → ∏ p ∈ S, p ∣ M := by
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    intro _ _
    exact one_dvd M
  | cons x s hx ih =>
    intro hcop hdvd
    rw [Finset.prod_cons]
    have hx_dvd : x ∣ M := hdvd x (Finset.mem_cons_self x s)
    have hs_dvd : ∏ p ∈ s, p ∣ M :=
      ih (fun p hp q hq hpq => hcop p (Finset.mem_cons_of_mem hp) q (Finset.mem_cons_of_mem hq) hpq)
        (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have hx_cop : Nat.Coprime x (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop x (Finset.mem_cons_self x s) p (Finset.mem_cons_of_mem hp) (fun h => hx (h ▸ hp))
    exact hx_cop.mul_dvd_of_dvd_of_dvd hx_dvd hs_dvd

/-- Any strong Giuga number `a` satisfies `1 < ∑ p ∈ a.primeFactors, (1 / p : ℚ)`. -/
theorem one_lt_sum_inv_primeFactors_of_isStrongGiuga {a : ℕ} (ha : IsStrongGiuga a) :
    (1 : ℚ) < ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) := by
  have ha_gt1 : 1 < a := ha.1.1
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
  have hsq : Squarefree a := squarefree_of_isStrongGiuga ha
  set S := a.primeFactors
  have hS_nonempty : S.Nonempty := by
    refine ⟨a.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (ne_of_gt ha_gt1),
      Nat.minFac_dvd a, ne_of_gt ha_pos⟩⟩
  have hsum_gt1 : 1 < ∑ p ∈ S, a / p := by
    obtain ⟨p0, hp0⟩ := hS_nonempty
    have hp0_prime : p0.Prime := Nat.prime_of_mem_primeFactors hp0
    have hp0_dvd : p0 ∣ a := Nat.dvd_of_mem_primeFactors hp0
    have hp0_ne_a : p0 ≠ a := fun h => ha.1.2 (h ▸ hp0_prime)
    have hq_ge2 : 2 ≤ a / p0 := by
      have hpos : 0 < a / p0 := Nat.div_pos (Nat.le_of_dvd ha_pos hp0_dvd) hp0_prime.pos
      by_contra hlt
      have heq1 : a / p0 = 1 := by linarith
      have := Nat.mul_div_cancel' hp0_dvd
      rw [heq1, mul_one] at this
      exact hp0_ne_a this
    have hle : a / p0 ≤ ∑ p ∈ S, a / p :=
      Finset.single_le_sum (f := fun p => a / p) (fun _ _ => Nat.zero_le _) hp0
    linarith
  have hdvd_each : ∀ q ∈ S, q ∣ (∑ p ∈ S, a / p) - 1 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hq_sub : q ∣ a / q - 1 := (strongGiuga_prime_conditions ha hq_prime hq_dvd).2.1
    have hq_ge1 : 1 ≤ a / q := Nat.div_pos (Nat.le_of_dvd ha_pos hq_dvd) hq_prime.pos
    have hrest : q ∣ ∑ p ∈ S.erase q, a / p := by
      refine Finset.dvd_sum fun p hp => ?_
      have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ S := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_ne_q
      have hpq : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      obtain ⟨t, ht⟩ := hpq
      refine ⟨t, ?_⟩
      rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hrewrite : (∑ p ∈ S, a / p) - 1 = (a / q - 1) + ∑ p ∈ S.erase q, a / p := by
      rw [← Finset.add_sum_erase S (fun p => a / p) hq]
      have h1 : a / q - 1 + 1 = a / q := Nat.sub_add_cancel hq_ge1
      have h2 : 1 ≤ a / q + ∑ p ∈ S.erase q, a / p := le_trans hq_ge1 (Nat.le_add_right _ _)
      have h3 : (a / q + ∑ p ∈ S.erase q, a / p) - 1 + 1 = a / q + ∑ p ∈ S.erase q, a / p :=
        Nat.sub_add_cancel h2
      linarith
    rw [hrewrite]
    exact dvd_add hq_sub hrest
  have ha_dvd_sub : a ∣ (∑ p ∈ S, a / p) - 1 := by
    have hprod : ∏ p ∈ S, p = a := Nat.prod_primeFactors_of_squarefree hsq
    have h1 := finset_prod_dvd_of_pairwise_coprime S
      (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
      hdvd_each
    rwa [hprod] at h1
  have ha_le_sub : a ≤ (∑ p ∈ S, a / p) - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hsum_gt1) ha_dvd_sub
  have ha_lt_sum : a < ∑ p ∈ S, a / p := by
    have h1 : (∑ p ∈ S, a / p) - 1 + 1 = ∑ p ∈ S, a / p :=
      Nat.sub_add_cancel (le_of_lt hsum_gt1)
    linarith
  have hq_lt : (a : ℚ) < ∑ p ∈ S, ((a / p : ℕ) : ℚ) := by
    exact_mod_cast ha_lt_sum
  have hsum_eq : ∑ p ∈ S, ((a / p : ℕ) : ℚ) = (a : ℚ) * ∑ p ∈ S, (1 / (p : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_div hp_dvd hp_ne0, mul_one_div]
  rw [hsum_eq] at hq_lt
  have ha_qpos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha_pos
  have hmul_lt : (a : ℚ) * 1 < (a : ℚ) * ∑ p ∈ S, (1 / (p : ℚ)) := by
    simpa only [mul_one] using hq_lt
  exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt ha_qpos)

private def firstEightOddPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

private theorem card_firstEightOddPrimes : firstEightOddPrimes.card = 8 := by
  simp [firstEightOddPrimes]

private theorem sum_inv_firstEightOddPrimes_lt_one :
    ∑ q ∈ firstEightOddPrimes, (1 / (q : ℚ)) < 1 := by
  norm_num [firstEightOddPrimes]

private theorem ge_24_of_odd_prime_not_mem {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hnot : p ∉ firstEightOddPrimes) : 24 ≤ p := by
  by_contra hlt
  have hlt' : p < 24 := Nat.lt_of_not_ge hlt
  obtain ⟨k, rfl⟩ := hodd
  have hk_le : k ≤ 11 := by linarith
  have hcases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
    · exfalso; linarith
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_one hp
  · exact hnot (by simp [firstEightOddPrimes])
  · exact hnot (by simp [firstEightOddPrimes])
  · exact hnot (by simp [firstEightOddPrimes])
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨3, rfl⟩ with h | h <;> linarith
  · exact hnot (by simp [firstEightOddPrimes])
  · exact hnot (by simp [firstEightOddPrimes])
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨5, rfl⟩ with h | h <;> linarith
  · exact hnot (by simp [firstEightOddPrimes])
  · exact hnot (by simp [firstEightOddPrimes])
  · rcases hp.eq_one_or_self_of_dvd 3 ⟨7, rfl⟩ with h | h <;> linarith
  · exact hnot (by simp [firstEightOddPrimes])

private theorem sum_inv_le_of_card_le_eight {S : Finset ℕ}
    (hodd_prime : ∀ p ∈ S, p.Prime ∧ Odd p) (hcard : S.card ≤ 8) :
    ∑ p ∈ S, (1 / (p : ℚ)) ≤ ∑ q ∈ firstEightOddPrimes, (1 / (q : ℚ)) := by
  set P8 := firstEightOddPrimes
  have hS_split : S = (S ∩ P8) ∪ (S \ P8) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hP8_split : P8 = (S ∩ P8) ∪ (P8 \ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_S : Disjoint (S ∩ P8) (S \ P8) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisj_P8 : Disjoint (S ∩ P8) (P8 \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_S : S.card = (S ∩ P8).card + (S \ P8).card := by
    conv_lhs => rw [hS_split]
    exact Finset.card_union_of_disjoint hdisj_S
  have hcard_P8 : P8.card = (S ∩ P8).card + (P8 \ S).card := by
    conv_lhs => rw [hP8_split]
    exact Finset.card_union_of_disjoint hdisj_P8
  have hcard_le : (S \ P8).card ≤ (P8 \ S).card := by
    have h8 : P8.card = 8 := card_firstEightOddPrimes
    linarith
  have hleft : ∑ p ∈ S \ P8, (1 / (p : ℚ)) ≤ ((S \ P8).card : ℚ) * (1 / 24 : ℚ) := by
    calc
      ∑ p ∈ S \ P8, (1 / (p : ℚ))
          ≤ ∑ _p ∈ S \ P8, (1 / 24 : ℚ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp_not : p ∉ P8 := (Finset.mem_sdiff.mp hp).2
            have hp24 : 24 ≤ p := ge_24_of_odd_prime_not_mem (hodd_prime p hpS).1
              (hodd_prime p hpS).2 hp_not
            have hp24q : (24 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp24
            exact one_div_le_one_div_of_le (by norm_num) hp24q
      _ = ((S \ P8).card : ℚ) * (1 / 24 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hright : ((P8 \ S).card : ℚ) * (1 / 24 : ℚ) ≤ ∑ q ∈ P8 \ S, (1 / (q : ℚ)) := by
    calc
      ((P8 \ S).card : ℚ) * (1 / 24 : ℚ)
          = ∑ _q ∈ P8 \ S, (1 / 24 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ P8 \ S, (1 / (q : ℚ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqP8 : q ∈ P8 := (Finset.mem_sdiff.mp hq).1
            have hq_bounds : (0 : ℚ) < (q : ℚ) ∧ (q : ℚ) ≤ 24 := by
              simp only [P8, firstEightOddPrimes, Finset.mem_insert, Finset.mem_singleton] at hqP8
              rcases hqP8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
            exact one_div_le_one_div_of_le hq_bounds.1 hq_bounds.2
  have hmid : ((S \ P8).card : ℚ) * (1 / 24 : ℚ) ≤ ((P8 \ S).card : ℚ) * (1 / 24 : ℚ) := by
    have hcard_q : ((S \ P8).card : ℚ) ≤ ((P8 \ S).card : ℚ) := by exact_mod_cast hcard_le
    linarith
  have hsdiff_le : ∑ p ∈ S \ P8, (1 / (p : ℚ)) ≤ ∑ q ∈ P8 \ S, (1 / (q : ℚ)) :=
    le_trans hleft (le_trans hmid hright)
  conv_lhs => rw [hS_split]
  conv_rhs => rw [hP8_split]
  rw [Finset.sum_union hdisj_S, Finset.sum_union hdisj_P8]
  linarith

/--
Giuga showed that any strong Giuga number has at least 9 distinct prime factors.
Ref: G. Giuga, *Su una presumibile proprietà caratteristica dei numeri primi* (1950).
-/
theorem agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga
    (a : ℕ) (ha : IsStrongGiuga a) : 9 ≤ a.primeFactors.card := by
  by_contra hlt
  have hle8 : a.primeFactors.card ≤ 8 := by linarith
  have ha_odd : Odd a := odd_of_isStrongGiuga ha
  have hodd_prime : ∀ p ∈ a.primeFactors, p.Prime ∧ Odd p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := hp_dvd
    have hp_odd : Odd p := (Nat.odd_mul.mp (hm ▸ ha_odd)).1
    exact ⟨hp_prime, hp_odd⟩
  have hsum_gt : (1 : ℚ) < ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) :=
    one_lt_sum_inv_primeFactors_of_isStrongGiuga ha
  have hsum_le : ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) ≤
      ∑ q ∈ firstEightOddPrimes, (1 / (q : ℚ)) :=
    sum_inv_le_of_card_le_eight hodd_prime hle8
  have hsum_lt : ∑ q ∈ firstEightOddPrimes, (1 / (q : ℚ)) < 1 :=
    sum_inv_firstEightOddPrimes_lt_one
  linarith

end AgohGiuga
