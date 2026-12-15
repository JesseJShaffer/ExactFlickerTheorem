import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #21 — Erdős Problem 1189 (Simpson's Bound `n ≤ 2 ^ (M.card - 1)`)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/1189.lean`
  - `Erdos1189.IsCoveringSet`
  - `Erdos1189.IsIrreducibleCoveringSet`
  - `Erdos1189.erdos_1189.variants.simpson`

Pure discrete proof over `ℕ` and `ℤ` (zero real/complex imports, zero polynomials):
for any `n ∈ M` in an irreducible covering set `M`, shift the covering residues so `0` is
covered uniquely by `n`, construct explicit Bezout axis points `z(p, j, v)` for
`p ∈ n.primeFactors`, `j < n.factorization p`, `1 ≤ v < p`, and show that no `m ∈ M.erase n`
can cover two distinct axis points. Counting yields
`∑ p ∈ n.primeFactors, n.factorization p * (p - 1) ≤ M.card - 1`, whence `n ≤ 2 ^ (M.card - 1)`.
-/

namespace Erdos1189

/-- `M` is a covering set: all its elements are $> 1$ and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

private theorem succ_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => le_rfl
  | k + 1 => by
    have ih := succ_le_two_pow k
    calc
      k + 1 + 1 ≤ (k + 1) + (k + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) _
      _ = 2 * (k + 1) := (two_mul (k + 1)).symm
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private theorem prime_le_two_pow_pred {p : ℕ} (hp : p.Prime) : p ≤ 2 ^ (p - 1) := by
  have h := succ_le_two_pow (p - 1)
  rwa [Nat.sub_add_cancel hp.one_le] at h

private theorem prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  rw [← Nat.support_factorization n]
  exact Nat.prod_factorization_pow_eq_self hn

private theorem nat_le_two_pow_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    n ≤ 2 ^ (∑ p ∈ n.primeFactors, n.factorization p * (p - 1)) := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
        (prod_primeFactors_pow hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, (2 ^ (p - 1)) ^ (n.factorization p) := by
        refine Finset.prod_le_prod fun p hp => ?_
        exact Nat.pow_le_pow_left (prime_le_two_pow_pred (Nat.prime_of_mem_primeFactors hp)) _
    _ = ∏ p ∈ n.primeFactors, 2 ^ (n.factorization p * (p - 1)) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, mul_comm]
    _ = 2 ^ (∑ p ∈ n.primeFactors, n.factorization p * (p - 1)) := by
        rw [Finset.prod_pow_eq_pow_sum]

private theorem coprime_mul_dvd_int {a b : ℕ} {z : ℤ} (hcop : Nat.Coprime a b)
    (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) : ((a * b : ℕ) : ℤ) ∣ z := by
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have hg := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  refine ⟨l * Nat.gcdA a b + k * Nat.gcdB a b, ?_⟩
  rw [Nat.cast_mul]
  calc
    z = z * 1 := (mul_one z).symm
    _ = z * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hbez]
    _ = (b : ℤ) * l * ((a : ℤ) * Nat.gcdA a b) + (a : ℤ) * k * ((b : ℤ) * Nat.gcdB a b) := by
        rw [mul_add]; nth_rw 1 [hl]; rw [hk]
    _ = (a : ℤ) * (b : ℤ) * (l * Nat.gcdA a b + k * Nat.gcdB a b) := by ring

private theorem finset_prod_coprime_dvd_int {S : Finset ℕ} {f : ℕ → ℕ} {z : ℤ}
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime (f x) (f y))
    (hdvd : ∀ x ∈ S, (f x : ℤ) ∣ z) : ((∏ x ∈ S, f x : ℕ) : ℤ) ∣ z := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.cast_one]
    exact one_dvd z
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hcop_s : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Nat.Coprime (f u) (f v) := fun u hu v hv huv =>
      hcop u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv
    have hdvd_s : ∀ u ∈ s, (f u : ℤ) ∣ z := fun u hu => hdvd u (Finset.mem_insert_of_mem hu)
    have hxs_cop : Nat.Coprime (f x) (∏ u ∈ s, f u) := by
      refine Nat.Coprime.prod_right fun u hu => ?_
      exact hcop x (Finset.mem_insert_self x s) u (Finset.mem_insert_of_mem hu)
        (fun h => hxs (h ▸ hu))
    exact coprime_mul_dvd_int hxs_cop (hdvd x (Finset.mem_insert_self x s)) (ih hcop_s hdvd_s)

private def axisPoint (L p j v : ℕ) : ℤ :=
  let P := p ^ (L.factorization p)
  let R := L / P
  ((v * p ^ j : ℕ) : ℤ) * ((R : ℤ) * Nat.gcdB P R)

private theorem coprime_ordProj_div {L p : ℕ} (hL : L ≠ 0) (hp : p.Prime) :
    Nat.Coprime (p ^ (L.factorization p)) (L / p ^ (L.factorization p)) := by
  set P := p ^ (L.factorization p)
  set R := L / P
  have hPR : P * R = L := Nat.mul_div_cancel' (Nat.ordProj_dvd L p)
  have hp_not_dvd_R : ¬ p ∣ R := by
    intro hpR
    have hmul : P * p ∣ P * R := mul_dvd_mul_left P hpR
    rw [hPR, ← pow_succ] at hmul
    have hle : L.factorization p + 1 ≤ L.factorization p :=
      (hp.pow_dvd_iff_le_factorization hL).mp hmul
    exact Nat.not_succ_le_self (L.factorization p) hle
  exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_R).pow_left (L.factorization p)

private theorem axisPoint_modEq_self {L p j v : ℕ} (hL : L ≠ 0) (hp : p.Prime) :
    axisPoint L p j v ≡ ((v * p ^ j : ℕ) : ℤ) [ZMOD ((p ^ (L.factorization p) : ℕ) : ℤ)] := by
  set P := p ^ (L.factorization p)
  set R := L / P
  have hcop : Nat.Coprime P R := coprime_ordProj_div hL hp
  have hbez : (1 : ℤ) = (P : ℤ) * Nat.gcdA P R + (R : ℤ) * Nat.gcdB P R := by
    have hg := Nat.gcd_eq_gcd_ab P R
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  rw [Int.modEq_iff_dvd]
  refine ⟨((v * p ^ j : ℕ) : ℤ) * Nat.gcdA P R, ?_⟩
  change ((v * p ^ j : ℕ) : ℤ) - ((v * p ^ j : ℕ) : ℤ) * ((R : ℤ) * Nat.gcdB P R) =
    (P : ℤ) * (((v * p ^ j : ℕ) : ℤ) * Nat.gcdA P R)
  have hdiff : (1 : ℤ) - (R : ℤ) * Nat.gcdB P R = (P : ℤ) * Nat.gcdA P R := by linarith
  calc
    ((v * p ^ j : ℕ) : ℤ) - ((v * p ^ j : ℕ) : ℤ) * ((R : ℤ) * Nat.gcdB P R)
        = ((v * p ^ j : ℕ) : ℤ) * (1 - (R : ℤ) * Nat.gcdB P R) := by ring
    _ = ((v * p ^ j : ℕ) : ℤ) * ((P : ℤ) * Nat.gcdA P R) := by rw [hdiff]
    _ = (P : ℤ) * (((v * p ^ j : ℕ) : ℤ) * Nat.gcdA P R) := by ring

private theorem axisPoint_dvd_other {L p q j v : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    ((q ^ (L.factorization q) : ℕ) : ℤ) ∣ axisPoint L p j v := by
  set P := p ^ (L.factorization p)
  set R := L / P
  have hPR : P * R = L := Nat.mul_div_cancel' (Nat.ordProj_dvd L p)
  have hqL : q ^ (L.factorization q) ∣ P * R := by
    rw [hPR]
    exact Nat.ordProj_dvd L q
  have hcop_qp : Nat.Coprime (q ^ (L.factorization q)) P :=
    ((Nat.coprime_primes hq hp).mpr hqp).pow (L.factorization q) (L.factorization p)
  have hqR : q ^ (L.factorization q) ∣ R := hcop_qp.dvd_of_dvd_mul_left hqL
  have hqR_int : ((q ^ (L.factorization q) : ℕ) : ℤ) ∣ (R : ℤ) := Int.ofNat_dvd.mpr hqR
  unfold axisPoint
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqR_int _) _

private theorem not_pow_succ_dvd_mul_pow {p j v : ℕ} (hp : p.Prime) (hv1 : 1 ≤ v) (hvp : v < p) :
    ¬ p ^ (j + 1) ∣ v * p ^ j := by
  intro hdvd
  rw [pow_succ'] at hdvd
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hpv : p ∣ v := (mul_dvd_mul_iff_right (Nat.ne_of_gt hpj_pos)).mp hdvd
  have hle : p ≤ v := Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one hv1) hpv
  exact not_lt_of_ge hle hvp

private theorem triple_finset_card (n : ℕ) :
    (n.primeFactors.biUnion fun p =>
      (Finset.range (n.factorization p)).biUnion fun j =>
        (Finset.Ico 1 p).image fun v => (p, j, v)).card =
      ∑ p ∈ n.primeFactors, n.factorization p * (p - 1) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_biUnion]
    · have hinner : ∀ j ∈ Finset.range (n.factorization p),
          ((Finset.Ico 1 p).image fun v => (p, j, v)).card = p - 1 := by
        intro j _
        rw [Finset.card_image_of_injective]
        · exact Nat.card_Ico 1 p
        · intro a b hab
          exact (Prod.mk.inj (Prod.mk.inj hab).2).2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨v₂, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_biUnion.mp ht1 with ⟨j₁, _, ht1'⟩
    rcases Finset.mem_image.mp ht1' with ⟨v₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨j₂, _, ht2'⟩
    rcases Finset.mem_image.mp ht2' with ⟨v₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem mem_triple_finset_iff {n p j v : ℕ} :
    (p, j, v) ∈ (n.primeFactors.biUnion fun p =>
      (Finset.range (n.factorization p)).biUnion fun j =>
        (Finset.Ico 1 p).image fun v => (p, j, v)) ↔
      p ∈ n.primeFactors ∧ j < n.factorization p ∧ 1 ≤ v ∧ v < p := by
  constructor
  · intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨p', hp', h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨j', hj', h2⟩
    rcases Finset.mem_image.mp h2 with ⟨v', hv', heq⟩
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hj_eq : j' = j := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hv_eq : v' = v := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hj_eq; subst hv_eq
    exact ⟨hp', Finset.mem_range.mp hj', (Finset.mem_Ico.mp hv').1, (Finset.mem_Ico.mp hv').2⟩
  · rintro ⟨hp, hj, hv1, hvp⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_Ico.mpr ⟨hv1, hvp⟩, rfl⟩

/-- Simpson [Si85] proved $n_k \leq 2^{k-1}$ for every element of an irreducible covering set
of size $k$. -/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  intro n hnM
  rcases hM with ⟨⟨hgt1, a, ha⟩, hirred⟩
  have hn_gt1 : 1 < n := hgt1 n hnM
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn_gt1)
  have hnot_cov_erase : ¬ IsCoveringSet (M.erase n) :=
    hirred (M.erase n) (Finset.erase_ssubset hnM)
  have hgt1_erase : ∀ m ∈ M.erase n, 1 < m := fun m hm => hgt1 m (Finset.mem_of_mem_erase hm)
  have hex_z0 : ∃ z₀ : ℤ, ∀ m ∈ M.erase n, ¬ (z₀ ≡ a m [ZMOD m]) := by
    by_contra hall
    push Not at hall
    exact hnot_cov_erase ⟨hgt1_erase, a, hall⟩
  rcases hex_z0 with ⟨z₀, hz₀_miss⟩
  have hz₀_hit_n : z₀ ≡ a n [ZMOD n] := by
    rcases ha z₀ with ⟨m, hmM, hzm⟩
    by_cases hmn : m = n
    · rwa [hmn] at hzm
    · exact False.elim (hz₀_miss m (Finset.mem_erase.mpr ⟨hmn, hmM⟩) hzm)
  let b : ℕ → ℤ := fun m => a m - z₀
  have hb_cov : ∀ z : ℤ, ∃ m ∈ M, z ≡ b m [ZMOD m] := by
    intro z
    rcases ha (z + z₀) with ⟨m, hmM, hzm⟩
    refine ⟨m, hmM, ?_⟩
    have hsub := hzm.sub_right z₀
    simpa [b] using hsub
  have hb_n_zero : b n ≡ 0 [ZMOD n] := by
    have hsub := hz₀_hit_n.symm.sub_right z₀
    simpa [b] using hsub
  have hb_miss_zero : ∀ m ∈ M.erase n, ¬ ((m : ℤ) ∣ b m) := by
    intro m hmE hdvd
    have hmod0 : (0 : ℤ) ≡ b m [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using hdvd)
    have hadd := hmod0.add_right z₀
    have hhit : z₀ ≡ a m [ZMOD m] := by simpa [b] using hadd
    exact hz₀_miss m hmE hhit
  set L : ℕ := M.lcm id
  have hL0 : L ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun m hm => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hgt1 m hm))
  have hm_dvd_L : ∀ m ∈ M, m ∣ L := fun m hm => Finset.dvd_lcm hm
  set T : Finset (ℕ × ℕ × ℕ) :=
    n.primeFactors.biUnion fun p =>
      (Finset.range (n.factorization p)).biUnion fun j =>
        (Finset.Ico 1 p).image fun v => (p, j, v)
  have hex_owner : ∀ t ∈ T, ∃ m ∈ M.erase n, axisPoint L t.1 t.2.1 t.2.2 ≡ b m [ZMOD m] := by
    rintro ⟨p, j, v⟩ ht
    rcases mem_triple_finset_iff.mp ht with ⟨hp_mem, hj_lt, hv1, hvp⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    rcases hb_cov (axisPoint L p j v) with ⟨m, hmM, hzm⟩
    by_cases hmn : m = n
    · exfalso
      rw [hmn] at hzm
      have hz_mod0 : axisPoint L p j v ≡ 0 [ZMOD n] := hzm.trans hb_n_zero
      have hn_dvd_z : (n : ℤ) ∣ axisPoint L p j v := by
        have h := Int.modEq_iff_dvd.mp hz_mod0.symm
        simpa using h
      have hle_n : j + 1 ≤ n.factorization p := Nat.succ_le_of_lt hj_lt
      have hle_L : n.factorization p ≤ L.factorization p :=
        Nat.factorization_le_iff_dvd hn0 hL0 |>.mpr (hm_dvd_L n hnM) p
      have hpow_dvd_n : p ^ (j + 1) ∣ n :=
        dvd_trans (Nat.pow_dvd_pow p hle_n) (Nat.ordProj_dvd n p)
      have hpow_dvd_L : p ^ (j + 1) ∣ p ^ (L.factorization p) :=
        Nat.pow_dvd_pow p (le_trans hle_n hle_L)
      have hpow_dvd_z : ((p ^ (j + 1) : ℕ) : ℤ) ∣ axisPoint L p j v :=
        dvd_trans (Int.ofNat_dvd.mpr hpow_dvd_n) hn_dvd_z
      have hmod_pj : axisPoint L p j v ≡ ((v * p ^ j : ℕ) : ℤ) [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)] :=
        (axisPoint_modEq_self hL0 hp).of_dvd (Int.ofNat_dvd.mpr hpow_dvd_L)
      have hpow_dvd_vpj_int : ((p ^ (j + 1) : ℕ) : ℤ) ∣ ((v * p ^ j : ℕ) : ℤ) := by
        have hdiff := Int.modEq_iff_dvd.mp hmod_pj
        exact (dvd_sub_left hpow_dvd_z).mp hdiff
      exact not_pow_succ_dvd_mul_pow hp hv1 hvp (Int.ofNat_dvd.mp hpow_dvd_vpj_int)
    · exact ⟨m, Finset.mem_erase.mpr ⟨hmn, hmM⟩, hzm⟩
  have howner_key : ∀ (m : ℕ), m ∈ M.erase n → ∀ p j v : ℕ, (p, j, v) ∈ T →
      axisPoint L p j v ≡ b m [ZMOD m] →
      ¬ ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ axisPoint L p j v ∧ j < m.factorization p := by
    intro m hmE p j v ht hzm
    have hmM : m ∈ M := Finset.mem_of_mem_erase hmE
    have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hgt1 m hmM))
    rcases mem_triple_finset_iff.mp ht with ⟨hp_mem, _, hv1, hvp⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hnot_m_dvd_z : ¬ ((m : ℤ) ∣ axisPoint L p j v) := by
      intro hdvd
      have hmod0 : (0 : ℤ) ≡ axisPoint L p j v [ZMOD m] :=
        Int.modEq_iff_dvd.mpr (by simpa using hdvd)
      have hbm0 : (0 : ℤ) ≡ b m [ZMOD m] := hmod0.trans hzm
      have hmdvd_bm : (m : ℤ) ∣ b m := by
        have h := Int.modEq_iff_dvd.mp hbm0
        simpa using h
      exact hb_miss_zero m hmE hmdvd_bm
    have hmL_fac : ∀ q, m.factorization q ≤ L.factorization q :=
      (Nat.factorization_le_iff_dvd hm0 hL0).mpr (hm_dvd_L m hmM)
    have hnot_pm_dvd_z : ¬ ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ axisPoint L p j v := by
      intro hpmdvd
      have hall_q : ∀ q ∈ m.primeFactors,
          ((q ^ (m.factorization q) : ℕ) : ℤ) ∣ axisPoint L p j v := by
        intro q hq_mem
        by_cases hqp : q = p
        · rwa [hqp]
        · have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          have hqpow : q ^ (m.factorization q) ∣ q ^ (L.factorization q) :=
            Nat.pow_dvd_pow q (hmL_fac q)
          exact dvd_trans (Int.ofNat_dvd.mpr hqpow) (axisPoint_dvd_other hp hq hqp)
      have hcop_q : ∀ q₁ ∈ m.primeFactors, ∀ q₂ ∈ m.primeFactors, q₁ ≠ q₂ →
          Nat.Coprime (q₁ ^ (m.factorization q₁)) (q₂ ^ (m.factorization q₂)) := by
        intro q₁ hq₁ q₂ hq₂ hne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
          (Nat.prime_of_mem_primeFactors hq₂)).mpr hne).pow _ _
      have hprod_dvd : ((∏ q ∈ m.primeFactors, q ^ (m.factorization q) : ℕ) : ℤ) ∣
          axisPoint L p j v :=
        finset_prod_coprime_dvd_int hcop_q hall_q
      rw [prod_primeFactors_pow hm0] at hprod_dvd
      exact hnot_m_dvd_z hprod_dvd
    refine ⟨hnot_pm_dvd_z, ?_⟩
    by_contra hge
    have hle : m.factorization p ≤ j := not_lt.mp hge
    have hpm_dvd_pL : p ^ (m.factorization p) ∣ p ^ (L.factorization p) :=
      Nat.pow_dvd_pow p (hmL_fac p)
    have hmod_pm : axisPoint L p j v ≡ ((v * p ^ j : ℕ) : ℤ)
        [ZMOD ((p ^ (m.factorization p) : ℕ) : ℤ)] :=
      (axisPoint_modEq_self hL0 hp).of_dvd (Int.ofNat_dvd.mpr hpm_dvd_pL)
    have hpm_dvd_vpj : ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ ((v * p ^ j : ℕ) : ℤ) := by
      refine Int.ofNat_dvd.mpr ?_
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hle) v
    have hpm_dvd_z : ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ axisPoint L p j v := by
      have hdiff := Int.modEq_iff_dvd.mp hmod_pm
      exact (dvd_sub_right hpm_dvd_vpj).mp hdiff
    exact hnot_pm_dvd_z hpm_dvd_z
  let φ : ℕ × ℕ × ℕ → ℕ := fun t =>
    if h : t ∈ T then Classical.choose (hex_owner t h) else 0
  have hφ_maps : Set.MapsTo φ (T : Set (ℕ × ℕ × ℕ)) (M.erase n : Set ℕ) := by
    intro t ht
    have ht' : t ∈ T := ht
    simp only [φ, dite_eq_left ht']
    exact (Classical.choose_spec (hex_owner t ht')).1
  have hφ_inj : Set.InjOn φ (T : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨p₁, j₁, v₁⟩ ht₁ ⟨p₂, j₂, v₂⟩ ht₂ heq
    have ht₁' : (p₁, j₁, v₁) ∈ T := ht₁
    have ht₂' : (p₂, j₂, v₂) ∈ T := ht₂
    set m : ℕ := φ (p₁, j₁, v₁)
    have hmE : m ∈ M.erase n := hφ_maps ht₁
    have hmM : m ∈ M := Finset.mem_of_mem_erase hmE
    have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hgt1 m hmM))
    have hmL_fac : ∀ q, m.factorization q ≤ L.factorization q :=
      (Nat.factorization_le_iff_dvd hm0 hL0).mpr (hm_dvd_L m hmM)
    have hz₁_mod : axisPoint L p₁ j₁ v₁ ≡ b m [ZMOD m] := by
      simpa only [m, φ, dite_eq_left ht₁'] using (Classical.choose_spec (hex_owner (p₁, j₁, v₁) ht₁')).2
    have hz₂_mod : axisPoint L p₂ j₂ v₂ ≡ b m [ZMOD m] := by
      have hspec := (Classical.choose_spec (hex_owner (p₂, j₂, v₂) ht₂')).2
      have hm2 : φ (p₂, j₂, v₂) = m := heq.symm
      simp only [φ, dite_eq_left ht₂'] at hm2
      rwa [hm2] at hspec
    rcases mem_triple_finset_iff.mp ht₁' with ⟨hp₁_mem, _, hv₁1, hv₁p⟩
    rcases mem_triple_finset_iff.mp ht₂' with ⟨hp₂_mem, _, hv₂1, hv₂p⟩
    have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
    have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
    rcases howner_key m hmE p₁ j₁ v₁ ht₁' hz₁_mod with ⟨hnot_p₁_z₁, hj₁_lt⟩
    rcases howner_key m hmE p₂ j₂ v₂ ht₂' hz₂_mod with ⟨_, hj₂_lt⟩
    have hz₁₂ : axisPoint L p₁ j₁ v₁ ≡ axisPoint L p₂ j₂ v₂ [ZMOD m] :=
      hz₁_mod.trans hz₂_mod.symm
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      have hp₁_dvd_z₂ : ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ) ∣ axisPoint L p₂ j₂ v₂ :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p₁ (hmL_fac p₁)))
          (axisPoint_dvd_other hp₂ hp₁ hne)
      have hz₁₂_p₁ : axisPoint L p₁ j₁ v₁ ≡ axisPoint L p₂ j₂ v₂
          [ZMOD ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ)] :=
        hz₁₂.of_dvd (Int.ofNat_dvd.mpr (Nat.ordProj_dvd m p₁))
      have hp₁_dvd_z₁ : ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ) ∣ axisPoint L p₁ j₁ v₁ := by
        have hdiff := Int.modEq_iff_dvd.mp hz₁₂_p₁
        exact (dvd_sub_right hp₁_dvd_z₂).mp hdiff
      exact hnot_p₁_z₁ hp₁_dvd_z₁
    subst hp_eq
    have hpm_dvd_pL : p₁ ^ (m.factorization p₁) ∣ p₁ ^ (L.factorization p₁) :=
      Nat.pow_dvd_pow p₁ (hmL_fac p₁)
    have hmod₁ : axisPoint L p₁ j₁ v₁ ≡ ((v₁ * p₁ ^ j₁ : ℕ) : ℤ)
        [ZMOD ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ)] :=
      (axisPoint_modEq_self hL0 hp₁).of_dvd (Int.ofNat_dvd.mpr hpm_dvd_pL)
    have hmod₂ : axisPoint L p₁ j₂ v₂ ≡ ((v₂ * p₁ ^ j₂ : ℕ) : ℤ)
        [ZMOD ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ)] :=
      (axisPoint_modEq_self hL0 hp₁).of_dvd (Int.ofNat_dvd.mpr hpm_dvd_pL)
    have hvp_mod : ((v₁ * p₁ ^ j₁ : ℕ) : ℤ) ≡ ((v₂ * p₁ ^ j₂ : ℕ) : ℤ)
        [ZMOD ((p₁ ^ (m.factorization p₁) : ℕ) : ℤ)] :=
      hmod₁.symm.trans ((hz₁₂.of_dvd (Int.ofNat_dvd.mpr (Nat.ordProj_dvd m p₁))).trans hmod₂)
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | heqj | hgt
      · exfalso
        have hle_m : j₁ + 1 ≤ m.factorization p₁ := Nat.succ_le_of_lt hj₁_lt
        have hle_j₂ : j₁ + 1 ≤ j₂ := Nat.succ_le_of_lt hlt
        have hmod_step := hvp_mod.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p₁ hle_m))
        have hdvd₂ : ((p₁ ^ (j₁ + 1) : ℕ) : ℤ) ∣ ((v₂ * p₁ ^ j₂ : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p₁ hle_j₂) v₂)
        have hdvd₁ : ((p₁ ^ (j₁ + 1) : ℕ) : ℤ) ∣ ((v₁ * p₁ ^ j₁ : ℕ) : ℤ) :=
          (dvd_sub_right hdvd₂).mp (Int.modEq_iff_dvd.mp hmod_step)
        exact not_pow_succ_dvd_mul_pow hp₁ hv₁1 hv₁p (Int.ofNat_dvd.mp hdvd₁)
      · exact heqj
      · exfalso
        have hle_m : j₂ + 1 ≤ m.factorization p₁ := Nat.succ_le_of_lt hj₂_lt
        have hle_j₁ : j₂ + 1 ≤ j₁ := Nat.succ_le_of_lt hgt
        have hmod_step := hvp_mod.symm.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p₁ hle_m))
        have hdvd₁ : ((p₁ ^ (j₂ + 1) : ℕ) : ℤ) ∣ ((v₁ * p₁ ^ j₁ : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p₁ hle_j₁) v₁)
        have hdvd₂ : ((p₁ ^ (j₂ + 1) : ℕ) : ℤ) ∣ ((v₂ * p₁ ^ j₂ : ℕ) : ℤ) :=
          (dvd_sub_right hdvd₁).mp (Int.modEq_iff_dvd.mp hmod_step)
        exact not_pow_succ_dvd_mul_pow hp₁ hv₂1 hv₂p (Int.ofNat_dvd.mp hdvd₂)
    subst hj_eq
    have hle_m : j₁ + 1 ≤ m.factorization p₁ := Nat.succ_le_of_lt hj₁_lt
    have hmod_step : ((v₁ * p₁ ^ j₁ : ℕ) : ℤ) ≡ ((v₂ * p₁ ^ j₁ : ℕ) : ℤ)
        [ZMOD ((p₁ ^ (j₁ + 1) : ℕ) : ℤ)] :=
      hvp_mod.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p₁ hle_m))
    have hmod_nat : v₁ * p₁ ^ j₁ ≡ v₂ * p₁ ^ j₁ [MOD p₁ ^ (j₁ + 1)] :=
      Int.natCast_modEq_iff.mp hmod_step
    rw [pow_succ'] at hmod_nat
    have hv_mod : v₁ ≡ v₂ [MOD p₁] :=
      Nat.ModEq.mul_right_cancel' (Nat.ne_of_gt (pow_pos hp₁.pos j₁)) hmod_nat
    have hv_eq : v₁ = v₂ := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv₁p, Nat.mod_eq_of_lt hv₂p] at hv_mod
      exact hv_mod
    subst hv_eq
    rfl
  have hcard_le : T.card ≤ (M.erase n).card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  rw [triple_finset_card n, Finset.card_erase_of_mem hnM] at hcard_le
  exact le_trans (nat_le_two_pow_sum_factorization hn0) (Nat.pow_le_pow_right (by norm_num) hcard_le)

end Erdos1189
