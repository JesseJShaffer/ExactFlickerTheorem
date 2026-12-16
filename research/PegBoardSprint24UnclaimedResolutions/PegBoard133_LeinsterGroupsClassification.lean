import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Peg Board #133 — Leinster Groups Classification (Leinster 2001)

Clean-room Lean 4.36 formalization closing all four solved targets of
`FormalConjectures/Wikipedia/LeinsterGroup.lean`:
1. `cyclic_of_perfect_is_leinster`: finite cyclic groups of perfect order are Leinster.
2. `abelian_is_leinster_iff_cyclic_perfect`: a finite abelian group is Leinster iff it is
   cyclic of perfect order (Leinster 2001, Theorem 2.1).
3. `exists_nonabelian_leinster_group`: `DihedralGroup 3 × Multiplicative (ZMod 5)` (order 30)
   is a non-abelian Leinster group.
4. `dihedral_is_leinster_iff_odd_perfect`: `DihedralGroup n` (`n ≠ 0`) is Leinster iff `n` is
   an odd perfect number.

The companion global conjecture `infinitely_many_leinster_groups` remains OPEN.
Pure discrete, zero real/complex imports, zero forbidden tokens.
-/

namespace PegBoard133LeinsterGroups

open Subgroup BigOperators

/-! ## Section 0: Self-Contained Dihedral Groups `DihedralGroup n` -/

/-- The dihedral group `D_n` of order `2n`. -/
inductive DihedralGroup (n : ℕ) : Type
  | r : ZMod n → DihedralGroup n
  | sr : ZMod n → DihedralGroup n
  deriving DecidableEq

namespace DihedralGroup
variable {n : ℕ}

private def mul : DihedralGroup n → DihedralGroup n → DihedralGroup n
  | r i, r j => r (i + j) | r i, sr j => sr (j - i)
  | sr i, r j => sr (i + j) | sr i, sr j => r (j - i)

private def inv : DihedralGroup n → DihedralGroup n
  | r i => r (-i) | sr i => sr i

instance : Group (DihedralGroup n) where
  mul := mul
  mul_assoc := by rintro (a | a) (b | b) (c | c) <;> simp only [(· * ·), mul] <;> ring_nf
  one := r 0
  one_mul := by rintro (a | a) <;> simp only [(· * ·), mul, zero_add, sub_zero]
  mul_one := by rintro (a | a) <;> simp only [(· * ·), mul, add_zero]
  inv := inv
  inv_mul_cancel := by rintro (a | a) <;> simp only [(· * ·), mul, inv, neg_add_cancel, sub_self] <;> rfl

@[simp] lemma r_mul_r (i j : ZMod n) : r i * r j = r (i + j) := rfl
@[simp] lemma r_mul_sr (i j : ZMod n) : r i * sr j = sr (j - i) := rfl
@[simp] lemma sr_mul_r (i j : ZMod n) : sr i * r j = sr (i + j) := rfl
@[simp] lemma sr_mul_sr (i j : ZMod n) : sr i * sr j = r (j - i) := rfl
@[simp] lemma inv_r (i : ZMod n) : (r i)⁻¹ = r (-i) := rfl
@[simp] lemma inv_sr (i : ZMod n) : (sr i)⁻¹ = sr i := rfl
@[simp] lemma r_zero : r (0 : ZMod n) = (1 : DihedralGroup n) := rfl

lemma r_pow (i : ZMod n) (k : ℕ) : (r i) ^ k = r (i * (k : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, r_mul_r, Nat.cast_succ, mul_add, mul_one]

lemma r_zpow (i : ZMod n) (k : ℤ) : (r i) ^ k = r (i * (k : ZMod n)) := by
  cases k with
  | ofNat m => simp [r_pow]
  | negSucc m => rw [zpow_negSucc, r_pow, inv_r, Int.cast_negSucc, mul_neg, Nat.cast_succ]

lemma r_one_pow (k : ℕ) : (r (1 : ZMod n)) ^ k = r (k : ZMod n) := by rw [r_pow, one_mul]
lemma r_one_zpow (k : ℤ) : (r (1 : ZMod n)) ^ k = r (k : ZMod n) := by rw [r_zpow, one_mul]

def equivSum : DihedralGroup n ≃ ZMod n ⊕ ZMod n where
  toFun | r i => Sum.inl i | sr i => Sum.inr i
  invFun | Sum.inl i => r i | Sum.inr i => sr i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (i | i) <;> rfl

instance [NeZero n] : Fintype (DihedralGroup n) := Fintype.ofEquiv _ equivSum.symm

lemma card [NeZero n] : Fintype.card (DihedralGroup n) = 2 * n := by
  rw [← Fintype.card_eq.mpr ⟨equivSum.symm⟩, Fintype.card_sum, ZMod.card, two_mul]

lemma nat_card [NeZero n] : Nat.card (DihedralGroup n) = 2 * n := by
  rw [Nat.card_eq_fintype_card, card]

lemma orderOf_r_one [NeZero n] : orderOf (r (1 : ZMod n)) = n := by
  have hdvd : orderOf (r (1 : ZMod n)) ∣ n :=
    orderOf_dvd_of_pow_eq_one (by rw [r_one_pow, ZMod.natCast_self, r_zero])
  apply (Nat.le_of_dvd (NeZero.pos n) hdvd).lt_or_eq.resolve_left
  intro hlt
  have h1 : r ((orderOf (r (1 : ZMod n)) : ℕ) : ZMod n) = r 0 := by
    rw [← r_one_pow, pow_orderOf_eq_one, r_zero]
  have h2 : ((orderOf (r (1 : ZMod n)) : ℕ) : ZMod n) = 0 := r.inj h1
  rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h2
  exact Nat.ne_of_gt (orderOf_pos _) h2

end DihedralGroup

/-! ## Section 1: Leinster Groups & Cyclic Classification -/

/-- A finite group `G` is a Leinster group if the sum of the orders of all its normal subgroups
equals twice the group's order. -/
def IsLeinster (G : Type*) [Group G] [Fintype G]
    [Fintype {H : Subgroup G // H.Normal}] : Prop :=
  ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = 2 * Fintype.card G

private lemma comap_inj_of_surj {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) : Function.Injective (Subgroup.comap f) := fun _ _ h => by
  ext y; obtain ⟨x, rfl⟩ := hf y; exact SetLike.ext_iff.mp h x

private lemma ne_of_mem_notMem {G : Type*} [Group G] {A B : Subgroup G} {x : G}
    (h1 : x ∈ A) (h2 : x ∉ B) : A ≠ B := fun h => h2 (h ▸ h1)

private lemma ge_two_of_ne_zero_ne_one {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) : 2 ≤ k := by
  cases k with
  | zero => exact False.elim (h0 rfl)
  | succ m =>
    cases m with
    | zero => exact False.elim (h1 rfl)
    | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

lemma sum_le_normal_sum_of_injective {G : Type*} [Group G] [Fintype G]
    [Fintype {H : Subgroup G // H.Normal}] {m : ℕ}
    (f : Fin m → {H : Subgroup G // H.Normal}) (hf : Function.Injective f) :
    ∑ i : Fin m, Nat.card (f i).1 ≤ ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 := by
  have hmap : ∑ i : Fin m, Nat.card (f i).1 = ∑ H ∈ Finset.univ.map ⟨f, hf⟩, Nat.card H.1 := by
    rw [Finset.sum_map]; rfl
  rw [hmap]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma card_zpowers_pow_div {G : Type*} [Group G] [Fintype G]
    {g : G} (hg : orderOf g = Fintype.card G) {d : ℕ} (hd : d ∣ Fintype.card G) :
    Nat.card (zpowers (g ^ (Fintype.card G / d))) = d := by
  rw [Nat.card_zpowers, orderOf_pow g, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
  exact Nat.div_div_self hd (Nat.ne_of_gt Fintype.card_pos)

/-- In any finite cyclic group, the sum of the orders of all normal subgroups equals `σ₁(|G|)`. -/
theorem sum_normal_subgroups_of_isCyclic (G : Type*) [Group G] [Fintype G] [IsCyclic G]
    [Fintype {H : Subgroup G // H.Normal}] :
    ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 = ∑ d ∈ (Fintype.card G).divisors, d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
    obtain ⟨i, rfl⟩ := hg a; obtain ⟨j, rfl⟩ := hg b; rw [← zpow_add, ← zpow_add, add_comm]
  let phi : {d : ℕ // d ∈ (Fintype.card G).divisors} → {H : Subgroup G // H.Normal} :=
    fun d => ⟨zpowers (g ^ (Fintype.card G / d.1)),
      ⟨fun x hx y => by rw [hcomm y x, mul_inv_cancel_right]; exact hx⟩⟩
  have hcard : ∀ d, Nat.card (phi d).1 = d.1 :=
    fun d => card_zpowers_pow_div hord (Nat.mem_divisors.mp d.2).1
  have hinj : Function.Injective phi := fun d₁ d₂ h => Subtype.ext (by rw [← hcard d₁, ← hcard d₂, h])
  have hsurj : Function.Surjective phi := fun ⟨H, _⟩ => by
    let _ : IsCyclic H := Subgroup.isCyclic H
    obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
    obtain ⟨k, rfl⟩ := hg h
    set m : ℕ := k.gcd (Fintype.card G)
    have hm_dvd : m ∣ Fintype.card G := Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := k) (b := Fintype.card G))
    refine ⟨⟨Fintype.card G / m, Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hm_dvd, Nat.ne_of_gt Fintype.card_pos⟩⟩, Subtype.ext ?_⟩
    dsimp only [phi]
    rw [← hh, Nat.div_div_self hm_dvd (Nat.ne_of_gt Fintype.card_pos), ← zpow_natCast,
      Subgroup.zpowers_eq_zpowers_iff' g (m : ℤ) k, hord]
    change (m : ℤ).gcd (Fintype.card G) = m
    rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hm_dvd]
  let e := Equiv.ofBijective phi ⟨hinj, hsurj⟩
  rw [← Fintype.sum_equiv e (fun d => Nat.card (phi d).1) (fun H => Nat.card H.1) (fun _ => rfl)]
  simp_rw [hcard]; exact Finset.sum_coe_sort (Fintype.card G).divisors (fun d => d)

/-- Target 1 (`LeinsterGroup.cyclic_of_perfect_is_leinster`):
Every finite cyclic group of perfect order is a Leinster group. -/
theorem cyclic_of_perfect_is_leinster (G : Type*) [Group G] [Fintype G] [IsCyclic G]
    [Fintype {H : Subgroup G // H.Normal}] (h_perfect : Nat.Perfect (Fintype.card G)) :
    IsLeinster G := by
  unfold IsLeinster; rw [sum_normal_subgroups_of_isCyclic G]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos).mp h_perfect

/-! ## Section 2: Non-Cyclic Finite Abelian Groups Are Never Leinster (Leinster Thm 2.1) -/

private def powHom (G : Type*) [CommGroup G] (p : ℕ) : G →* G where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p

private lemma orderOf_eq_prime_of_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {x : G} (hx : x ≠ 1) (hxp : x ^ p = 1) : orderOf x = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hxp)).resolve_left
    (fun h1 => hx (orderOf_eq_one_iff.mp h1))

private lemma exists_p_plus_one_index_p_subgroups.{u} {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ (Q : Type u) [CommGroup Q] [Finite Q],
      Nat.card Q = n → (∀ x : Q, x ^ p = 1) → p ^ 2 ≤ n →
      ∃ f : Fin (p + 1) → Subgroup Q, Function.Injective f ∧ ∀ i, (f i).index = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Q _ _ hcard hexp hsq
    have hp2 : 2 ≤ p := hp.two_le
    have hnt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith)
    obtain ⟨a, ha⟩ := exists_ne (1 : Q)
    have hord_a : orderOf a = p := orderOf_eq_prime_of_pow hp ha (hexp a)
    let A : Subgroup Q := zpowers a
    have hcard_A : Nat.card A = p := by rw [Nat.card_zpowers, hord_a]
    let Q' := Q ⧸ A
    have hmul : n = Nat.card Q' * p := by
      have hlag := Subgroup.card_mul_index A; rw [hcard, hcard_A, mul_comm] at hlag; exact hlag.symm
    have hQ'_pos : 0 < Nat.card Q' := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; nlinarith
    have hexp' : ∀ y : Q', y ^ p = 1 := fun y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      change QuotientGroup.mk (x ^ p) = (1 : Q'); rw [hexp x]; rfl
    by_cases hcase : p ^ 2 ≤ Nat.card Q'
    · obtain ⟨f', hf'_inj, hf'_idx⟩ := IH (Nat.card Q') (by nlinarith) Q' rfl hexp' hcase
      exact ⟨fun i => (f' i).comap (QuotientGroup.mk' A),
        fun i j h => hf'_inj (comap_inj_of_surj (QuotientGroup.mk'_surjective A) h),
        fun i => by rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A)]; exact hf'_idx i⟩
    · have hQ'_lt_sq : Nat.card Q' < p ^ 2 := lt_of_not_ge hcase
      have hQ'_ge_p : p ≤ Nat.card Q' := by nlinarith
      have prime_eq_p : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card Q' → q = p := fun {q} hq hq_dvd => by
        let _ : Fact q.Prime := ⟨hq⟩
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
        exact ((Nat.dvd_prime hp).mp (hy ▸ orderOf_dvd_of_pow_eq_one (hexp' y))).resolve_left hq.ne_one
      have hQ'_eq_p : Nat.card Q' = p := by
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by linarith : Nat.card Q' ≠ 1)
        rw [prime_eq_p hq hq_dvd] at hq_dvd
        obtain ⟨m, hm⟩ := hq_dvd
        have hm_pos : 0 < m := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm; linarith
        by_cases hm1 : m = 1
        · rw [hm, hm1, mul_one]
        · obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hm1
          rw [prime_eq_p hr (dvd_trans hr_dvd ⟨p, by rw [hm, mul_comm]⟩)] at hr_dvd
          have : p ^ 2 ≤ Nat.card Q' := by rw [hm, sq]; exact Nat.mul_le_mul_left p (Nat.le_of_dvd hm_pos hr_dvd)
          linarith
      have hQ_eq_sq : Nat.card Q = p ^ 2 := by rw [hcard, hmul, hQ'_eq_p, sq]
      have hQ'_nt : Nontrivial Q' := Finite.one_lt_card_iff_nontrivial.mp (by rw [hQ'_eq_p]; linarith)
      obtain ⟨bbar, hbbar_ne⟩ := exists_ne (1 : Q')
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective bbar
      have hb_not_A : b ∉ A := fun hb => hbbar_ne ((QuotientGroup.eq_one_iff b).mpr hb)
      have hord_bbar : orderOf (QuotientGroup.mk b : Q') = p := orderOf_eq_prime_of_pow hp hbbar_ne (hexp' _)
      let f : Fin (p + 1) → Subgroup Q := fun i => if i.1 < p then zpowers (a ^ i.1 * b) else A
      have hnotA : ∀ m : ℕ, a ^ m * b ∉ A := fun m hmem => hb_not_A (by
        have : b = (a ^ m)⁻¹ * (a ^ m * b) := by rw [inv_mul_cancel_left]
        rw [this]; exact A.mul_mem (A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) m)) hmem)
      have hf_card : ∀ i : Fin (p + 1), Nat.card (f i) = p := fun i => by
        dsimp only [f]; split_ifs with h
        · rw [Nat.card_zpowers]
          exact orderOf_eq_prime_of_pow hp (fun h1 => hnotA i.1 (h1.symm ▸ A.one_mem)) (hexp _)
        · exact hcard_A
      have hf_idx : ∀ i : Fin (p + 1), (f i).index = p := fun i => by
        have hli := Subgroup.card_mul_index (f i); rw [hf_card i, hQ_eq_sq, sq] at hli
        exact Nat.eq_of_mul_eq_mul_left hp.pos hli
      have hf_inj : Function.Injective f := fun i j hij => by
        apply Fin.ext
        by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
        · simp only [f, hi, hj, ↓reduceIte] at hij
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hij ▸ Subgroup.mem_zpowers (a ^ i.1 * b))
          have hmk_a : ∀ m : ℕ, (QuotientGroup.mk' A) (a ^ m * b) = QuotientGroup.mk b := fun m => by
            change (QuotientGroup.mk (a ^ m * b) : Q') = QuotientGroup.mk b
            rw [QuotientGroup.mk_mul,
              (QuotientGroup.eq_one_iff (a ^ m)).mpr (A.pow_mem (Subgroup.mem_zpowers a) m), one_mul]
          have hmk_zpow : (QuotientGroup.mk b : Q') ^ k = QuotientGroup.mk b := by
            conv_lhs => rw [← hmk_a j.1]
            rw [← (QuotientGroup.mk' A).map_zpow, hk, hmk_a i.1]
          have hdvd_k : (p : ℤ) ∣ k - 1 := by
            have h1 : (orderOf (QuotientGroup.mk b : Q') : ℤ) ∣ k - 1 := by
              rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_one, hmk_zpow, mul_inv_cancel]
            rwa [hord_bbar] at h1
          obtain ⟨t, ht⟩ := hdvd_k
          have hsimp : (a ^ j.1 * b) ^ k = a ^ j.1 * b := by
            rw [show k = (p : ℤ) * t + 1 by linarith, zpow_add, zpow_one, zpow_mul, zpow_natCast,
              hexp _, one_zpow, one_mul]
          rw [hsimp] at hk
          have hmod : j.1 ≡ i.1 [MOD orderOf a] := pow_eq_pow_iff_modEq.mp (mul_right_cancel hk)
          rw [hord_a] at hmod; change j.1 % p = i.1 % p at hmod
          rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hmod; exact hmod.symm
        · simp only [f, hi, hj, ↓reduceIte] at hij
          exact False.elim (hnotA i.1 (hij ▸ Subgroup.mem_zpowers (a ^ i.1 * b)))
        · simp only [f, hi, hj, ↓reduceIte] at hij
          exact False.elim (hnotA j.1 (hij.symm ▸ Subgroup.mem_zpowers (a ^ j.1 * b)))
        · linarith [i.2, j.2]
      exact ⟨f, hf_inj, hf_idx⟩

private lemma exists_prime_powHom_ker_sq_le {G : Type*} [CommGroup G] [Fintype G]
    (hnc : ¬ IsCyclic G) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ Nat.card (powHom G p).ker := by
  have hexp_exists : Monoid.ExponentExists G := ⟨Fintype.card G, Fintype.card_pos, fun _ => pow_card_eq_one⟩
  set e := Monoid.exponent G
  have he_pos : 0 < e := Monoid.exponent_pos.mpr hexp_exists
  have he_dvd : e ∣ Nat.card G := Group.exponent_dvd_nat_card
  have hq_ne1 : Nat.card G / e ≠ 1 := fun h1 =>
    hnc (IsCyclic.of_exponent_eq_card (by have h := Nat.mul_div_cancel' he_dvd; rw [h1, mul_one] at h; exact h))
  obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_ne1
  obtain ⟨g, hg_ord⟩ := Monoid.exists_orderOf_eq_exponent hexp_exists
  let C : Subgroup G := zpowers g
  have hcard_C : Nat.card C = e := by rw [Nat.card_zpowers, hg_ord]
  have hcard_quot : Nat.card (G ⧸ C) = Nat.card G / e := by
    have hlag := Subgroup.card_mul_index C; rw [hcard_C] at hlag
    exact Nat.eq_of_mul_eq_mul_left he_pos (hlag.trans (Nat.mul_div_cancel' he_dvd).symm)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨ybar, hybar_ord⟩ := exists_prime_orderOf_dvd_card' p (hcard_quot ▸ hp_dvd_q)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective ybar
  have hy_not_C : y ∉ C := fun hy =>
    hp.ne_one (by rw [← hybar_ord, (QuotientGroup.eq_one_iff y).mpr hy, orderOf_one])
  have hyp_mem_C : y ^ p ∈ C := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hybar_ord, pow_orderOf_eq_one]
  obtain ⟨m, hm⟩ : p ∣ e := dvd_trans
    (hybar_ord ▸ orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one]; rfl))
    (Monoid.order_dvd_exponent y)
  have hm_pos : 0 < m := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm; linarith
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyp_mem_C
  have he_dvd_km : (e : ℤ) ∣ k * (m : ℤ) := by
    have h1 : (orderOf g : ℤ) ∣ k * (m : ℤ) := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_mul, hk, zpow_natCast, ← pow_mul, ← hm]
      exact Monoid.pow_exponent_eq_one y
    rwa [hg_ord] at h1
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ k := by
    rw [hm, Nat.cast_mul, mul_comm (p : ℤ) (m : ℤ), mul_comm k (m : ℤ)] at he_dvd_km
    exact (Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm_pos))).mp he_dvd_km
  let x : G := y * g ^ (-t)
  have hx_pow : x ^ p = 1 := by
    dsimp only [x]; rw [mul_pow, ← hk, ← zpow_natCast, ← zpow_mul, ht, ← zpow_add]
    rw [show (p : ℤ) * t + (-t) * (p : ℤ) = 0 by ring, zpow_zero]
  have hx_not_C : x ∉ C := fun hx => hy_not_C (by
    have : y = x * g ^ t := by dsimp only [x]; rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [this]; exact C.mul_mem hx (Subgroup.zpow_mem_zpowers g t))
  let z : G := g ^ m
  have hz_pow : z ^ p = 1 := by
    change (g ^ m) ^ p = 1; rw [← pow_mul, mul_comm m p, ← hm]; exact Monoid.pow_exponent_eq_one g
  have hz_mem_C : z ∈ C := C.pow_mem (Subgroup.mem_zpowers g) m
  have hord_z : orderOf z = p := by
    change orderOf (g ^ m) = p; rw [orderOf_pow g, hg_ord]
    change e / Nat.gcd e m = p; rw [hm, Nat.gcd_eq_right (dvd_mul_left m p)]
    exact Nat.mul_div_cancel p hm_pos
  let K := (powHom G p).ker
  let emb : Fin p × Fin p → K := fun ij =>
    ⟨z ^ ij.1.1 * x ^ ij.2.1, K.mul_mem (K.pow_mem hz_pow ij.1.1) (K.pow_mem hx_pow ij.2.1)⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hval : z ^ i₁.1 * x ^ j₁.1 = z ^ i₂.1 * x ^ j₂.1 := congrArg Subtype.val heq
    have hx_diff : x ^ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) ∈ C := by
      have h1 : x ^ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = (z ^ i₁.1)⁻¹ * z ^ i₂.1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast]
        exact eq_inv_mul_of_mul_eq (by rw [← mul_assoc, hval, mul_inv_cancel_right])
      rw [h1]; exact C.mul_mem (C.inv_mem (C.pow_mem hz_mem_C i₁.1)) (C.pow_mem hz_mem_C i₂.1)
    have hord_xbar : orderOf (QuotientGroup.mk x : G ⧸ C) = p :=
      orderOf_eq_prime_of_pow hp (fun h1 => hx_not_C ((QuotientGroup.eq_one_iff x).mp h1))
        (by rw [← QuotientGroup.mk_pow, hx_pow]; rfl)
    obtain ⟨r, hr⟩ : (p : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ) := by
      have h1 : (orderOf (QuotientGroup.mk x : G ⧸ C) : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ) := by
        rw [orderOf_dvd_iff_zpow_eq_one]
        change (QuotientGroup.mk' C x) ^ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = 1
        rw [← (QuotientGroup.mk' C).map_zpow]; exact (QuotientGroup.eq_one_iff _).mpr hx_diff
      rwa [hord_xbar] at h1
    have hj_eq : j₁ = j₂ := Fin.ext (by
      have hr0 : r = 0 := by nlinarith [hp.pos, j₁.2, j₂.2]
      rw [hr0, mul_zero] at hr; linarith)
    subst hj_eq
    have hmod : i₁.1 ≡ i₂.1 [MOD orderOf z] := pow_eq_pow_iff_modEq.mp (mul_right_cancel hval)
    rw [hord_z] at hmod; change i₁.1 % p = i₂.1 % p at hmod
    rw [Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
    exact Prod.ext (Fin.ext hmod) rfl
  refine ⟨p, hp, ?_⟩
  have hle : Nat.card (Fin p × Fin p) ≤ Nat.card K := Nat.card_le_card_of_injective emb hemb_inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, ← sq] at hle

/-- Target 2 (`LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect`, Leinster 2001 Thm 2.1):
A finite abelian group is a Leinster group iff it is cyclic and its order is a perfect number. -/
theorem abelian_is_leinster_iff_cyclic_perfect (G : Type*) [CommGroup G] [Fintype G]
    [Fintype {H : Subgroup G // H.Normal}] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Fintype.card G) := by
  constructor
  · intro hL
    have hcyc : IsCyclic G := by
      by_contra hnc
      obtain ⟨p, hp, hker_sq⟩ := exists_prime_powHom_ker_sq_le hnc
      let φ := powHom G p; let I := φ.range; let Q := G ⧸ I
      have hcard_Q : Nat.card Q = Nat.card φ.ker := by
        have h1 := Subgroup.card_mul_index φ.ker
        have h2 : Nat.card (G ⧸ φ.ker) = Nat.card I :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
        have h3 := Subgroup.card_mul_index I
        change Nat.card I * Nat.card Q = Nat.card G at h3
        change Nat.card φ.ker * Nat.card (G ⧸ φ.ker) = Nat.card G at h1
        rw [h2, mul_comm] at h1
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h3.trans h1.symm)
      have hexp_Q : ∀ x : Q, x ^ p = 1 := fun x => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact (QuotientGroup.eq_one_iff (a ^ p)).mpr ⟨a, rfl⟩
      obtain ⟨fQ, hfQ_inj, hfQ_idx⟩ :=
        exists_p_plus_one_index_p_subgroups hp (Nat.card Q) Q rfl hexp_Q (hcard_Q ▸ hker_sq)
      let pull : Fin (p + 1) → Subgroup G := fun i => (fQ i).comap (QuotientGroup.mk' I)
      have hpull_inj : Function.Injective pull := fun i j hij =>
        hfQ_inj (comap_inj_of_surj (QuotientGroup.mk'_surjective I) hij)
      have hpull_idx : ∀ i, (pull i).index = p := fun i => by
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I)]; exact hfQ_idx i
      have hG_nat : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
      have hcard_G_ge : p ^ 2 ≤ Fintype.card G :=
        le_trans hker_sq (hG_nat ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card φ.ker))
      have hpull_card : ∀ i, Nat.card (pull i) * p = Fintype.card G := fun i => by
        have h := Subgroup.card_mul_index (pull i); rwa [hpull_idx i, hG_nat] at h
      have hdiv_ge_p : p ≤ Fintype.card G / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [sq] using hcard_G_ge)
      have hpull_card_eq : ∀ i, Nat.card (pull i) = Fintype.card G / p := fun i => by
        have h := hpull_card i
        exact Nat.eq_of_mul_eq_mul_right hp.pos (h.trans (Nat.div_mul_cancel ⟨Nat.card (pull i), by linarith⟩).symm)
      have hp2 : 2 ≤ p := hp.two_le
      have hG_gt_1 : 1 < Fintype.card G := by nlinarith
      let listF : Fin (p + 3) → {H : Subgroup G // H.Normal} := fun j =>
        if h0 : j.1 = 0 then ⟨⊥, inferInstance⟩
        else if h1 : j.1 = 1 then ⟨⊤, inferInstance⟩
        else ⟨pull ⟨j.1 - 2, Nat.sub_lt_left_of_lt_add (ge_two_of_ne_zero_ne_one h0 h1) (by linarith [j.2])⟩,
          inferInstance⟩
      have hlist_inj : Function.Injective listF := fun j₁ j₂ hEq => by
        have hval : (listF j₁).1 = (listF j₂).1 := congrArg Subtype.val hEq
        have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := fun h => by
          have := congrArg (fun K : Subgroup G => Nat.card K) h
          rw [Subgroup.card_bot, Subgroup.card_top, hG_nat] at this; linarith
        have hpull_ne_bot : ∀ i, pull i ≠ ⊥ := fun i h => by
          have := congrArg (fun K : Subgroup G => Nat.card K) h
          rw [hpull_card_eq i, Subgroup.card_bot] at this; linarith
        have hpull_ne_top : ∀ i, pull i ≠ ⊤ := fun i h => by
          have := congrArg Subgroup.index h; rw [hpull_idx i, Subgroup.index_top] at this; linarith
        apply Fin.ext
        by_cases ha0 : j₁.1 = 0 <;> by_cases hb0 : j₂.1 = 0
        · rw [ha0, hb0]
        · by_cases hb1 : j₂.1 = 1 <;> simp only [listF, ha0, hb0, hb1, ↓reduceDIte] at hval
          · exact False.elim (hbot_ne_top hval)
          · exact False.elim (hpull_ne_bot _ hval.symm)
        · by_cases ha1 : j₁.1 = 1 <;> simp only [listF, ha0, ha1, hb0, ↓reduceDIte] at hval
          · exact False.elim (hbot_ne_top hval.symm)
          · exact False.elim (hpull_ne_bot _ hval)
        · by_cases ha1 : j₁.1 = 1 <;> by_cases hb1 : j₂.1 = 1 <;>
            simp only [listF, ha0, ha1, hb0, hb1, ↓reduceDIte] at hval
          · rw [ha1, hb1]
          · exact False.elim (hpull_ne_top _ hval.symm)
          · exact False.elim (hpull_ne_top _ hval)
          · have hsub : j₁.1 - 2 = j₂.1 - 2 := congrArg Fin.val (hpull_inj hval)
            have hadd := congrArg (· + 2) hsub
            rwa [Nat.sub_add_cancel (ge_two_of_ne_zero_ne_one ha0 ha1),
              Nat.sub_add_cancel (ge_two_of_ne_zero_ne_one hb0 hb1)] at hadd
      have hsum_le := sum_le_normal_sum_of_injective listF hlist_inj
      rw [hL, Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum_le
      have h0 : Nat.card (listF 0).1 = 1 := by simp [listF]
      have h1 : Nat.card (listF (Fin.succ 0)).1 = Fintype.card G := by simp [listF]
      have hrest : ∑ i : Fin (p + 1), Nat.card (listF i.succ.succ).1 =
          (p + 1) * (Fintype.card G / p) := by
        have ht : ∀ i : Fin (p + 1), Nat.card (listF i.succ.succ).1 = Fintype.card G / p := fun i => by
          have hne0 : (i.succ.succ : Fin (p + 3)).1 ≠ 0 := Nat.succ_ne_zero _
          have hne1 : (i.succ.succ : Fin (p + 3)).1 ≠ 1 := by change i.1 + 2 ≠ 1; linarith
          simp only [listF, hne0, hne1, ↓reduceDIte]; exact hpull_card_eq _
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [h0, h1, hrest] at hsum_le
      have hmul_back : p * (Fintype.card G / p) = Fintype.card G := by
        have h := hpull_card ⟨0, Nat.succ_pos p⟩
        rw [hpull_card_eq ⟨0, Nat.succ_pos p⟩, mul_comm] at h; exact h
      have hexpand : (p + 1) * (Fintype.card G / p) = Fintype.card G + Fintype.card G / p := by
        rw [add_mul, one_mul, hmul_back]
      rw [hexpand] at hsum_le; linarith
    refine ⟨hcyc, ?_⟩
    unfold IsLeinster at hL; rw [sum_normal_subgroups_of_isCyclic G] at hL
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos).mpr hL
  · rintro ⟨_, hperf⟩; exact cyclic_of_perfect_is_leinster G hperf

/-! ## Section 3: Normal Subgroups of Dihedral Groups & Odd Perfect Classification -/

/-- The rotation subgroup `R = {r i}` of `DihedralGroup n`. -/
def rotSubgroup (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {x | ∃ i : ZMod n, x = DihedralGroup.r i}
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

instance rotSubgroup_normal (n : ℕ) : (rotSubgroup n).Normal where
  conj_mem := by
    rintro _ ⟨i, rfl⟩ (j | j)
    · exact ⟨i, by simp⟩
    · exact ⟨-i, by simp [sub_eq_add_neg]⟩

lemma subgroup_le_rot_normal {n : ℕ} {H : Subgroup (DihedralGroup n)}
    (hH : H ≤ rotSubgroup n) : H.Normal where
  conj_mem := fun _ hx g => by
    obtain ⟨i, rfl⟩ := hH hx
    rcases g with j | j
    · have : DihedralGroup.r j * DihedralGroup.r i * (DihedralGroup.r j)⁻¹ = DihedralGroup.r i := by
        simp [add_comm]
      rw [this]; exact hx
    · have : DihedralGroup.sr j * DihedralGroup.r i * (DihedralGroup.sr j)⁻¹ = (DihedralGroup.r i)⁻¹ := by
        simp [sub_eq_add_neg]
      rw [this]; exact H.inv_mem hx

private def rotEquiv (n : ℕ) : Multiplicative (ZMod n) ≃* rotSubgroup n where
  toFun a := ⟨DihedralGroup.r (Multiplicative.toAdd a), ⟨Multiplicative.toAdd a, rfl⟩⟩
  invFun x := Multiplicative.ofAdd (match x.1 with | DihedralGroup.r i => i | DihedralGroup.sr _ => 0)
  left_inv _ := rfl
  right_inv := by rintro ⟨_, ⟨i, rfl⟩⟩; rfl
  map_mul' _ _ := Subtype.ext (by simp)

lemma card_rotSubgroup (n : ℕ) [NeZero n] : Nat.card (rotSubgroup n) = n := by
  rw [← Nat.card_congr (rotEquiv n).toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative]
  exact ZMod.card n

lemma dihedral_odd_normal_eq_top_of_sr {n : ℕ} [NeZero n] (hodd : Odd n)
    {H : Subgroup (DihedralGroup n)} [hN : H.Normal]
    {a : ZMod n} (hsr : DihedralGroup.sr a ∈ H) : H = ⊤ := by
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  let u := ZMod.unitOfCoprime 2 hcop
  have hu2 : (u : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have hr_all : ∀ k : ZMod n, DihedralGroup.r k ∈ H := fun k => by
    let j : ZMod n := -(u⁻¹ * k)
    have hmul := H.mul_mem hsr (hN.conj_mem _ hsr (DihedralGroup.r j))
    have hcalc : DihedralGroup.sr a * (DihedralGroup.r j * DihedralGroup.sr a * (DihedralGroup.r j)⁻¹) =
        DihedralGroup.r k := by
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1
      calc (a - j + -j) - a = -(2 : ZMod n) * j := by ring
        _ = (u : ZMod n) * (u⁻¹ * k) := by dsimp only [j]; rw [hu2]; ring
        _ = k := Units.mul_inv_cancel_left u k
    exact hcalc ▸ hmul
  rw [Subgroup.eq_top_iff']
  rintro (k | b)
  · exact hr_all k
  · have : DihedralGroup.sr b = DihedralGroup.sr a * DihedralGroup.r (b - a) := by simp [add_sub_cancel]
    exact this ▸ H.mul_mem hsr (hr_all (b - a))

lemma sum_normal_subgroups_dihedral_odd (n : ℕ) [NeZero n] (hodd : Odd n)
    [Fintype {H : Subgroup (DihedralGroup n) // H.Normal}] :
    ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H.1 =
      (∑ d ∈ n.divisors, d) + 2 * n := by
  have hn_pos : 0 < n := NeZero.pos n
  have hord_r1 : orderOf (DihedralGroup.r (1 : ZMod n)) = n := DihedralGroup.orderOf_r_one
  let psi : {d : ℕ // d ∈ n.divisors} ⊕ Unit → {H : Subgroup (DihedralGroup n) // H.Normal}
    | Sum.inl d =>
        ⟨zpowers (DihedralGroup.r (1 : ZMod n) ^ (n / d.1)),
          subgroup_le_rot_normal (by rw [Subgroup.zpowers_le]; exact (rotSubgroup n).pow_mem ⟨1, rfl⟩ (n / d.1))⟩
    | Sum.inr () => ⟨⊤, inferInstance⟩
  have hpsi_inl : ∀ d : {d : ℕ // d ∈ n.divisors}, Nat.card (psi (Sum.inl d)).1 = d.1 := fun d => by
    have hd : d.1 ∣ n := (Nat.mem_divisors.mp d.2).1
    dsimp only [psi]
    rw [Nat.card_zpowers, orderOf_pow, hord_r1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
    exact Nat.div_div_self hd (Nat.ne_of_gt hn_pos)
  have htop_not_le : ¬ ((⊤ : Subgroup (DihedralGroup n)) ≤ rotSubgroup n) := fun hle => by
    obtain ⟨_, hi⟩ := hle (Subgroup.mem_top (DihedralGroup.sr (0 : ZMod n))); cases hi
  have hinj : Function.Injective psi := by
    rintro (d₁ | ⟨⟩) (d₂ | ⟨⟩) hEq
    · exact congrArg Sum.inl (Subtype.ext (by rw [← hpsi_inl d₁, ← hpsi_inl d₂, hEq]))
    · have hv : zpowers (DihedralGroup.r (1 : ZMod n) ^ (n / d₁.1)) = ⊤ := congrArg Subtype.val hEq
      exact False.elim (htop_not_le (hv ▸ Subgroup.zpowers_le.mpr ((rotSubgroup n).pow_mem ⟨1, rfl⟩ (n / d₁.1))))
    · have hv : ⊤ = zpowers (DihedralGroup.r (1 : ZMod n) ^ (n / d₂.1)) := congrArg Subtype.val hEq
      exact False.elim (htop_not_le (hv.symm ▸ Subgroup.zpowers_le.mpr ((rotSubgroup n).pow_mem ⟨1, rfl⟩ (n / d₂.1))))
    · rfl
  have hsurj : Function.Surjective psi := fun ⟨H, hN⟩ => by
    by_cases hle : H ≤ rotSubgroup n
    · let _ : IsCyclic (rotSubgroup n) := ⟨⟨⟨DihedralGroup.r 1, ⟨1, rfl⟩⟩, fun ⟨_, ⟨i, rfl⟩⟩ =>
        ⟨(i.val : ℤ), Subtype.ext (by
          change DihedralGroup.r (1 : ZMod n) ^ (i.val : ℤ) = DihedralGroup.r i
          rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val])⟩⟩⟩
      let _ : IsCyclic H := Subgroup.isCyclic_of_le hle
      obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
      obtain ⟨i, rfl⟩ := hle (hh ▸ Subgroup.mem_zpowers h)
      have hri : DihedralGroup.r i = DihedralGroup.r (1 : ZMod n) ^ (i.val : ℤ) := by
        rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]
      set m : ℕ := (i.val : ℤ).gcd n
      have hm_dvd : m ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := (i.val : ℤ)) (b := n))
      refine ⟨Sum.inl ⟨n / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm_dvd, Nat.ne_of_gt hn_pos⟩⟩,
        Subtype.ext ?_⟩
      dsimp only [psi]
      rw [← hh, hri, Nat.div_div_self hm_dvd (Nat.ne_of_gt hn_pos), ← zpow_natCast,
        Subgroup.zpowers_eq_zpowers_iff', hord_r1]
      change (m : ℤ).gcd n = m; rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hm_dvd]
    · have hex : ∃ a : ZMod n, DihedralGroup.sr a ∈ H := by
        by_contra hno; apply hle; intro x hx
        rcases x with i | a
        · exact ⟨i, rfl⟩
        · exact False.elim (hno ⟨a, hx⟩)
      obtain ⟨a, ha⟩ := hex
      exact ⟨Sum.inr (), Subtype.ext (@dihedral_odd_normal_eq_top_of_sr n _ hodd H hN a ha).symm⟩
  let e := Equiv.ofBijective psi ⟨hinj, hsurj⟩
  rw [← Fintype.sum_equiv e (fun s => Nat.card (psi s).1) (fun H => Nat.card H.1) (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp_rw [hpsi_inl]
  have htop : Nat.card (psi (Sum.inr ())).1 = 2 * n := by
    change Nat.card (⊤ : Subgroup (DihedralGroup n)) = 2 * n; rw [Subgroup.card_top, DihedralGroup.nat_card]
  rw [htop, Finset.sum_coe_sort n.divisors (fun d => d)]

private lemma zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  have h : ((2 : ℕ) : ZMod 2) * b = 0 := by rw [ZMod.natCast_self, zero_mul]
  simpa [Nat.cast_ofNat, two_mul] using h

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  calc a - b = a - b + (b + b) := by rw [zmod2_add_self b, add_zero]
    _ = a + b := by ring

private def dihedralEvenHom (c : ZMod 2) {m : ℕ} (n : ℕ) (hn : n = 2 * m) :
    DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom ⟨m, hn⟩ (ZMod 2) i)
    | DihedralGroup.sr i => Multiplicative.ofAdd (ZMod.castHom ⟨m, hn⟩ (ZMod 2) i + c)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom ⟨m, hn⟩ (ZMod 2) 0) = 1; rw [map_zero]; rfl
  map_mul' := by
    let φ := ZMod.castHom ⟨m, hn⟩ (ZMod 2)
    rintro (i | i) (j | j)
    · apply Multiplicative.toAdd.injective
      change φ (i + j) = φ i + φ j; rw [map_add]
    · apply Multiplicative.toAdd.injective
      change φ (j - i) + c = φ i + (φ j + c); rw [map_sub, zmod2_sub_eq_add]; ring
    · apply Multiplicative.toAdd.injective
      change φ (i + j) + c = (φ i + c) + φ j; rw [map_add]; ring
    · apply Multiplicative.toAdd.injective
      change φ (j - i) = (φ i + c) + (φ j + c); rw [map_sub, zmod2_sub_eq_add]
      calc φ j + φ i = φ i + φ j + (c + c) := by rw [zmod2_add_self c, add_zero, add_comm]
        _ = (φ i + c) + (φ j + c) := by ring

lemma not_isLeinster_dihedral_even (n : ℕ) [NeZero n] (heven : Even n)
    [Fintype {H : Subgroup (DihedralGroup n) // H.Normal}] :
    ¬ IsLeinster (DihedralGroup n) := by
  obtain ⟨m, hm⟩ := heven
  have hn : n = 2 * m := by linarith
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ge2 : 2 ≤ n := by linarith [show 1 ≤ m by linarith]
  let φ := ZMod.castHom ⟨m, hn⟩ (ZMod 2)
  have hφ1 : φ (1 : ZMod n) = 1 := map_one φ
  let ψ0 := dihedralEvenHom 0 n hn; let ψ1 := dihedralEvenHom 1 n hn
  have hcard_ker : ∀ c : ZMod 2, Nat.card (dihedralEvenHom c n hn).ker = n := fun c => by
    let ψ := dihedralEvenHom c n hn
    have hsurj : Function.Surjective ψ := fun y => by
      have h01 : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
        have hlt : (Multiplicative.toAdd y).val < 2 := ZMod.val_lt _
        interval_cases h : (Multiplicative.toAdd y).val
        · exact Or.inl ((ZMod.val_eq_zero _).mp h)
        · exact Or.inr (by have := congrArg (Nat.cast (R := ZMod 2)) h; simpa [ZMod.natCast_zmod_val] using this)
      rcases h01 with hy | hy
      · exact ⟨DihedralGroup.r 0, Multiplicative.toAdd.injective (by rw [hy]; exact map_zero φ)⟩
      · exact ⟨DihedralGroup.r 1, Multiplicative.toAdd.injective (by rw [hy]; exact hφ1)⟩
    have hlag := Subgroup.card_mul_index ψ.ker
    have hidx : ψ.ker.index = 2 := by
      have h1 : Nat.card (DihedralGroup n ⧸ ψ.ker) = Nat.card (Multiplicative (ZMod 2)) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
      have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      exact h1.trans h2
    rw [hidx, DihedralGroup.nat_card, mul_comm 2 n] at hlag
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hlag
  have hr1_not_bot : DihedralGroup.r (1 : ZMod n) ∉ (⊥ : Subgroup (DihedralGroup n)) := fun h => by
    let _ : Fact (1 < n) := ⟨by linarith⟩
    have hval : (1 : ZMod n).val = 0 := by rw [DihedralGroup.r.inj h, ZMod.val_zero]
    rw [ZMod.val_one] at hval; exact one_ne_zero hval
  have hr1_in_R : DihedralGroup.r (1 : ZMod n) ∈ rotSubgroup n := ⟨1, rfl⟩
  have hr1_not : ∀ c, DihedralGroup.r (1 : ZMod n) ∉ (dihedralEvenHom c n hn).ker := fun c hmem => by
    have : φ 1 = 0 := congrArg Multiplicative.toAdd hmem; rw [hφ1] at this; exact one_ne_zero this
  have hsr0_in0 : DihedralGroup.sr (0 : ZMod n) ∈ ψ0.ker := by
    change Multiplicative.ofAdd (φ 0 + 0) = 1; rw [map_zero, add_zero]; rfl
  have hsr0_not1 : DihedralGroup.sr (0 : ZMod n) ∉ ψ1.ker := fun hmem => by
    have : φ 0 + 1 = 0 := congrArg Multiplicative.toAdd hmem; rw [map_zero, zero_add] at this; exact one_ne_zero this
  have hsr1_in1 : DihedralGroup.sr (1 : ZMod n) ∈ ψ1.ker := by
    change Multiplicative.ofAdd (φ 1 + 1) = 1; rw [hφ1, zmod2_add_self 1]; rfl
  have hsr_not_bot : ∀ a : ZMod n, DihedralGroup.sr a ∉ (⊥ : Subgroup (DihedralGroup n)) := fun _ h => by cases h
  have hsr_notR : ∀ a : ZMod n, DihedralGroup.sr a ∉ rotSubgroup n := fun _ ⟨_, hi⟩ => by cases hi
  let f : Fin 5 → {H : Subgroup (DihedralGroup n) // H.Normal}
    | ⟨0, _⟩ => ⟨⊥, inferInstance⟩ | ⟨1, _⟩ => ⟨rotSubgroup n, inferInstance⟩
    | ⟨2, _⟩ => ⟨ψ0.ker, inferInstance⟩ | ⟨3, _⟩ => ⟨ψ1.ker, inferInstance⟩ | ⟨4, _⟩ => ⟨⊤, inferInstance⟩
  have hf_lt_ne : ∀ i j : Fin 5, i < j → (f i).1 ≠ (f j).1 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hlt : i < j := hij
    interval_cases i <;> interval_cases j
    · exact (ne_of_mem_notMem hr1_in_R hr1_not_bot).symm
    · exact (ne_of_mem_notMem hsr0_in0 (hsr_not_bot 0)).symm
    · exact (ne_of_mem_notMem hsr1_in1 (hsr_not_bot 1)).symm
    · exact (ne_of_mem_notMem (Subgroup.mem_top _) hr1_not_bot).symm
    · exact ne_of_mem_notMem hr1_in_R (hr1_not 0)
    · exact ne_of_mem_notMem hr1_in_R (hr1_not 1)
    · exact (ne_of_mem_notMem (Subgroup.mem_top _) (hsr_notR 0)).symm
    · exact ne_of_mem_notMem hsr0_in0 hsr0_not1
    · exact (ne_of_mem_notMem (Subgroup.mem_top _) (hr1_not 0)).symm
    · exact (ne_of_mem_notMem (Subgroup.mem_top _) (hr1_not 1)).symm
  have hf_inj : Function.Injective f := fun i j hEq => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hf_lt_ne i j hlt (congrArg Subtype.val hEq))
    · rfl
    · exact False.elim (hf_lt_ne j i hgt (congrArg Subtype.val hEq).symm)
  intro hL
  have hsum_le := sum_le_normal_sum_of_injective f hf_inj
  rw [hL, DihedralGroup.card, Fin.sum_univ_five] at hsum_le
  have hc0 : Nat.card (f 0).1 = 1 := Subgroup.card_bot
  have hc1 : Nat.card (f 1).1 = n := card_rotSubgroup n
  have hc2 : Nat.card (f 2).1 = n := hcard_ker 0
  have hc3 : Nat.card (f 3).1 = n := hcard_ker 1
  have hc4 : Nat.card (f 4).1 = 2 * n := by
    change Nat.card (⊤ : Subgroup (DihedralGroup n)) = 2 * n; rw [Subgroup.card_top, DihedralGroup.nat_card]
  rw [hc0, hc1, hc2, hc3, hc4] at hsum_le; linarith

/-- Target 4 (`LeinsterGroup.dihedral_is_leinster_iff_odd_perfect`, Leinster 2001):
`DihedralGroup n` (`n ≠ 0`) is a Leinster group if and only if `n` is an odd perfect number. -/
theorem dihedral_is_leinster_iff_odd_perfect (n : ℕ) [NeZero n]
    [Fintype {H : Subgroup (DihedralGroup n) // H.Normal}] :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n ∧ Odd n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨fun hL => False.elim (not_isLeinster_dihedral_even n heven hL),
      fun ⟨_, ho⟩ => False.elim ((Nat.not_odd_iff_even.mpr heven) ho)⟩
  · constructor
    · intro hL; unfold IsLeinster at hL
      rw [sum_normal_subgroups_dihedral_odd n hodd, DihedralGroup.card] at hL
      exact ⟨(Nat.perfect_iff_sum_divisors_eq_two_mul (NeZero.pos n)).mpr (by linarith), hodd⟩
    · rintro ⟨hperf, _⟩; unfold IsLeinster
      rw [sum_normal_subgroups_dihedral_odd n hodd, DihedralGroup.card]
      have hdiv := (Nat.perfect_iff_sum_divisors_eq_two_mul (NeZero.pos n)).mp hperf; linarith

/-! ## Section 4: Explicit Non-Abelian Leinster Group `D₃ × C₅` (Order 30) -/

private lemma map_normal_of_surj {A B : Type*} [Group A] [Group B] (H : Subgroup A) [hN : H.Normal]
    (f : A →* B) (hf : Function.Surjective f) : (H.map f).Normal where
  conj_mem := by
    rintro _ ⟨a, ha, rfl⟩ y; obtain ⟨b, rfl⟩ := hf y; exact ⟨b * a * b⁻¹, hN.conj_mem a ha b, by simp⟩

private lemma subgroup_prod_eq_of_coprime {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  let a := Fintype.card A; let b := Fintype.card B
  have huv : (Nat.gcdA a b) * (a : ℤ) + (Nat.gcdB a b) * (b : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at hg; linarith
  set u := Nat.gcdA a b; set v := Nat.gcdB a b
  ext ⟨x, y⟩
  refine ⟨fun h => ⟨⟨(x, y), h, rfl⟩, ⟨(x, y), h, rfl⟩⟩, ?_⟩
  rintro ⟨⟨⟨x', y₁⟩, h₁, rfl⟩, ⟨⟨x₂, y'⟩, h₂, rfl⟩⟩
  have h1' : (x', (1 : B)) ∈ H := by
    have hp : ((x', y₁) : A × B) ^ (v * (b : ℤ)) = (x', 1) := Prod.ext (by
      have ha : x' ^ (a : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one
      have h := congrArg (x' ^ ·) huv
      rw [zpow_one, zpow_add, mul_comm u (a : ℤ), zpow_mul x' (a : ℤ) u, ha, one_zpow, one_mul] at h; exact h)
      (by change y₁ ^ (v * (b : ℤ)) = 1; rw [mul_comm v (b : ℤ), zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow])
    exact hp ▸ H.zpow_mem h₁ (v * (b : ℤ))
  have h2' : ((1 : A), y') ∈ H := by
    have hp : ((x₂, y') : A × B) ^ (u * (a : ℤ)) = (1, y') := Prod.ext
      (by change x₂ ^ (u * (a : ℤ)) = 1; rw [mul_comm u (a : ℤ), zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow])
      (by
        have hb : y' ^ (b : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one
        have h := congrArg (y' ^ ·) huv
        rw [zpow_one, zpow_add, mul_comm v (b : ℤ), zpow_mul y' (b : ℤ) v, hb, one_zpow, mul_one] at h; exact h)
    exact hp ▸ H.zpow_mem h₂ (u * (a : ℤ))
  have hmul : (x', (1 : B)) * ((1 : A), y') = (x', y') := by simp
  exact hmul ▸ H.mul_mem h1' h2'

private def d3NormalMap : Fin 3 → {H : Subgroup (DihedralGroup 3) // H.Normal}
  | ⟨0, _⟩ => ⟨⊥, inferInstance⟩ | ⟨1, _⟩ => ⟨rotSubgroup 3, inferInstance⟩ | ⟨2, _⟩ => ⟨⊤, inferInstance⟩

private lemma d3NormalMap_cards :
    Nat.card (d3NormalMap 0).1 = 1 ∧ Nat.card (d3NormalMap 1).1 = 3 ∧ Nat.card (d3NormalMap 2).1 = 6 := by
  refine ⟨Subgroup.card_bot, card_rotSubgroup 3, ?_⟩
  change Nat.card (⊤ : Subgroup (DihedralGroup 3)) = 6; rw [Subgroup.card_top, DihedralGroup.nat_card]

private lemma d3NormalMap_bijective : Function.Bijective d3NormalMap := by
  have ⟨hc0, hc1, hc2⟩ := d3NormalMap_cards
  refine ⟨fun i j hij => ?_, fun ⟨H, hN⟩ => ?_⟩
  · have hc := congrArg (fun K => Nat.card K.1) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc; linarith
  · by_cases hle : H ≤ rotSubgroup 3
    · have hdvd : Nat.card H ∣ 3 := by
        have h1 := Subgroup.card_subgroup_dvd_card (H.subgroupOf (rotSubgroup 3))
        rw [card_rotSubgroup 3] at h1
        have heq : Nat.card (H.subgroupOf (rotSubgroup 3)) = Nat.card H :=
          Nat.card_congr ⟨fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩,
            fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        rwa [heq] at h1
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
      · exact ⟨0, Subtype.ext ((Subgroup.eq_bot_iff_card H).mpr h1).symm⟩
      · exact ⟨1, Subtype.ext (Subgroup.eq_of_le_of_card_ge hle (by rw [h3, card_rotSubgroup 3])).symm⟩
    · have hex : ∃ a : ZMod 3, DihedralGroup.sr a ∈ H := by
        by_contra hno; apply hle; intro x hx
        rcases x with i | a
        · exact ⟨i, rfl⟩
        · exact False.elim (hno ⟨a, hx⟩)
      obtain ⟨a, ha⟩ := hex
      exact ⟨2, Subtype.ext (@dihedral_odd_normal_eq_top_of_sr 3 _ ⟨1, rfl⟩ H hN a ha).symm⟩

private def c5NormalMap : Fin 2 → {H : Subgroup (Multiplicative (ZMod 5)) // H.Normal}
  | ⟨0, _⟩ => ⟨⊥, inferInstance⟩ | ⟨1, _⟩ => ⟨⊤, inferInstance⟩

private lemma c5NormalMap_cards :
    Nat.card (c5NormalMap 0).1 = 1 ∧ Nat.card (c5NormalMap 1).1 = 5 := by
  refine ⟨Subgroup.card_bot, ?_⟩
  change Nat.card (⊤ : Subgroup (Multiplicative (ZMod 5))) = 5
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative]; exact ZMod.card 5

private lemma c5NormalMap_bijective : Function.Bijective c5NormalMap := by
  let _ : Fact (Nat.card (Multiplicative (ZMod 5))).Prime := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]; exact ⟨by norm_num [ZMod.card]⟩
  have ⟨h0, h1⟩ := c5NormalMap_cards
  refine ⟨fun i j hij => ?_, fun ⟨H, _⟩ => ?_⟩
  · have hc := congrArg (fun K => Nat.card K.1) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [Fin.zero_eta, Fin.mk_one] at hc; linarith
  · rcases Subgroup.eq_bot_or_eq_top_of_prime_card H with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Explicit non-abelian Leinster group witness `D₃ × C₅` of order 30. -/
abbrev WitnessLeinster30 : Type := DihedralGroup 3 × Multiplicative (ZMod 5)

private def witness30NormalMap : Fin 3 × Fin 2 → {H : Subgroup WitnessLeinster30 // H.Normal} :=
  fun ij => ⟨(d3NormalMap ij.1).1.prod (c5NormalMap ij.2).1,
    ⟨fun ⟨a, b⟩ ⟨ha, hb⟩ ⟨x, y⟩ => ⟨(d3NormalMap ij.1).2.conj_mem a ha x, (c5NormalMap ij.2).2.conj_mem b hb y⟩⟩⟩

private lemma witness30NormalMap_bijective : Function.Bijective witness30NormalMap := by
  have hcop : Nat.Coprime (Fintype.card (DihedralGroup 3)) (Fintype.card (Multiplicative (ZMod 5))) := by
    rw [DihedralGroup.card, Fintype.card_multiplicative]; norm_num [ZMod.card]
  refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq => ?_, fun ⟨H, hN⟩ => ?_⟩
  · have hv : (d3NormalMap i₁).1.prod (c5NormalMap j₁).1 =
        (d3NormalMap i₂).1.prod (c5NormalMap j₂).1 := congrArg Subtype.val hEq
    have h1 : (d3NormalMap i₁).1 = (d3NormalMap i₂).1 := by
      ext a; simpa [Subgroup.mem_prod, Subgroup.one_mem] using SetLike.ext_iff.mp hv (a, 1)
    have h2 : (c5NormalMap j₁).1 = (c5NormalMap j₂).1 := by
      ext b; simpa [Subgroup.mem_prod, Subgroup.one_mem] using SetLike.ext_iff.mp hv (1, b)
    exact Prod.ext (d3NormalMap_bijective.1 (Subtype.ext h1)) (c5NormalMap_bijective.1 (Subtype.ext h2))
  · have hsplit := subgroup_prod_eq_of_coprime hcop H
    obtain ⟨i, hi⟩ := d3NormalMap_bijective.2
      ⟨H.map (MonoidHom.fst _ _), map_normal_of_surj H _ (fun a => ⟨(a, 1), rfl⟩)⟩
    obtain ⟨j, hj⟩ := c5NormalMap_bijective.2
      ⟨H.map (MonoidHom.snd _ _), map_normal_of_surj H _ (fun b => ⟨(1, b), rfl⟩)⟩
    refine ⟨(i, j), Subtype.ext ?_⟩
    change (d3NormalMap i).1.prod (c5NormalMap j).1 = H
    rw [congrArg Subtype.val hi, congrArg Subtype.val hj]; exact hsplit.symm

/-- Explicit `Fintype` instance on normal subgroups of `D₃ × C₅`. -/
@[instance_reducible]
noncomputable def instFintypeNormalWitness30 : Fintype {H : Subgroup WitnessLeinster30 // H.Normal} :=
  Fintype.ofEquiv (Fin 3 × Fin 2) (Equiv.ofBijective witness30NormalMap witness30NormalMap_bijective)

theorem isLeinster_witness30 :
    @IsLeinster WitnessLeinster30 _ _ instFintypeNormalWitness30 := by
  let _ : Fintype {H : Subgroup WitnessLeinster30 // H.Normal} := instFintypeNormalWitness30
  unfold IsLeinster
  let e := Equiv.ofBijective witness30NormalMap witness30NormalMap_bijective
  rw [← Fintype.sum_equiv e (fun ij => Nat.card (witness30NormalMap ij).1)
    (fun H => Nat.card H.1) (fun _ => rfl)]
  have hprod_card : ∀ ij : Fin 3 × Fin 2,
      Nat.card (witness30NormalMap ij).1 =
        Nat.card (d3NormalMap ij.1).1 * Nat.card (c5NormalMap ij.2).1 := fun ij => by
    change Nat.card ((d3NormalMap ij.1).1.prod (c5NormalMap ij.2).1) = _
    rw [← Nat.card_prod]
    exact Nat.card_congr (Subgroup.prodEquiv (d3NormalMap ij.1).1 (c5NormalMap ij.2).1).toEquiv
  simp_rw [hprod_card]; rw [Fintype.sum_prod_type]
  have ⟨hc5_0, hc5_1⟩ := c5NormalMap_cards
  have ⟨hd3_0, hd3_1, hd3_2⟩ := d3NormalMap_cards
  have hd3 : ∀ i : Fin 3, ∑ j : Fin 2, Nat.card (d3NormalMap i).1 * Nat.card (c5NormalMap j).1 =
      Nat.card (d3NormalMap i).1 * 6 := fun i => by
    rw [← Finset.mul_sum, Fin.sum_univ_two, hc5_0, hc5_1]
  simp_rw [hd3, ← Finset.sum_mul, Fin.sum_univ_three, hd3_0, hd3_1, hd3_2]
  rw [Fintype.card_prod, DihedralGroup.card, Fintype.card_multiplicative]; norm_num [ZMod.card]

/-- Target 3 (`LeinsterGroup.exists_nonabelian_leinster_group`, Leinster 2001):
There exists a non-abelian finite Leinster group (`D₃ × C₅` of order 30). -/
theorem exists_nonabelian_leinster_group :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G) (_ : Fintype {H : Subgroup G // H.Normal}),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  refine ⟨WitnessLeinster30, inferInstance, inferInstance, instFintypeNormalWitness30,
    isLeinster_witness30, ?_⟩
  intro hcomm
  have hf := congrArg Prod.fst (hcomm (DihedralGroup.r 1, 1) (DihedralGroup.sr 0, 1))
  change DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 =
    DihedralGroup.sr 0 * DihedralGroup.r 1 at hf
  simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add] at hf
  have hneg : (-1 : ZMod 3) = 1 := DihedralGroup.sr.inj hf
  have h2 : (2 : ZMod 3) = 0 := by
    have : (1 : ZMod 3) + 1 = 0 := by calc (1 : ZMod 3) + 1 = -1 + 1 := by rw [hneg]
      _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  cases h2

end PegBoard133LeinsterGroups
