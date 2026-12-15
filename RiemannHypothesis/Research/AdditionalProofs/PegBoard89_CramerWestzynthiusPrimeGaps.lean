import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SmoothNumbers

set_option autoImplicit false

/-!
# Peg Board Point #92 — Cramér's Conjecture (Westzynthius's Prime-Gap Lower Bound)

Unconditional Lean 4.36 proof of `CramerConjecture.cramer_conjecture.variants.westzynthius` from
`FormalConjectures/Wikipedia/CramerConjecture.lean`:

  `theorem cramer_conjecture.variants.westzynthius (M : ℝ) :`
  `  ∃ᶠ n : ℕ in Filter.atTop, M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ)`

Elementary proof (without PNT, Rankin's trick, or Mertens's theorem):
1. Fix `K = max ⌈M⌉₊ 1`, `C = 3 * K`, `B = 4 * C ^ 2 + 1`, and `w = 2 ^ (16 * B)`.
2. Harmonic lower bound `∑_{n=1}^{2^t} 1/n ≥ 1 + t / 2` plus finite Euler product
   `∑_{n=1}^w 1/n ≤ ∏_{p ≤ w} (1 - 1/p)⁻¹` yields `∏_{p ≤ w} (1 - 1/p) ≤ 1 / (8 * B)`.
3. For large `y = u ^ 4`, killing multiples of primes in `(w, y]` leaves `S₁ ⊆ [1, C * y]`
   covered by `(w + 1)`-smooth numbers (`Nat.smoothNumbersUpTo_card_le`) and products `m * q`
   (`1 ≤ m ≤ C`, `q ≤ C * y` prime, via `Chebyshev.pi_le_log4_mul_div`), so
   `S₁.card ≤ B * y / log y`.
4. Greedy residue choice over `p ≤ w` leaves `S₂ ⊆ S₁` with `S₂.card ≤ (1 / 8) * y / log y`.
5. Chebyshev's `θ(4 * y) - θ(y) ≥ y` provides at least `(1 / 2) * y / log y > S₂.card` primes
   in `(y, 4 * y]`; each `j ∈ S₂` is killed by a distinct prime `q_j ∈ (y, 4 * y]`.
6. CRT over all chosen primes (product `Q`) gives `x ∈ [Q, 2 * Q)` with `x + 1, ..., x + C * y`
   all composite and `log x ≤ log(2 * Q) ≤ 3 * y`. Letting `p_n` be the largest prime `≤ x`
   yields `n ≥ N₀`, `log p_n ≤ 3 * y`, and `primeGap n ≥ C * y ≥ M * log p_n`.
-/

/-- The prime gap: the difference between the $(n+1)$-th and $n$-th prime. -/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace CramerConjecture

section WestzynthiusHelpers

private lemma harmonic_two_pow_ge (t : ℕ) :
    1 + (t : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ t), (1 : ℝ) / (n : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (t + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ t) ∪ Finset.Ioc (2 ^ t) (2 ^ (t + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      refine ⟨fun ⟨h1, h2⟩ => (le_or_gt n (2 ^ t)).elim (fun h => Or.inl ⟨h1, h⟩)
        (fun h => Or.inr ⟨h, h2⟩), fun h => h.elim
        (fun ⟨h1, h2⟩ => ⟨h1, h2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))⟩)
        (fun ⟨h1, h2⟩ => ⟨Nat.one_le_two_pow.trans h1.le, h2⟩)⟩
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ t)) (Finset.Ioc (2 ^ t) (2 ^ (t + 1))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        not_lt_of_ge (Finset.mem_Icc.mp h1).2 (Finset.mem_Ioc.mp h2).1
    rw [hsplit, Finset.sum_union hdisj]
    have hblock :
        (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)), (1 : ℝ) / (n : ℝ) := by
      calc
        (1 : ℝ) / 2 = ((2 ^ t : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ)) := by
          push_cast; rw [pow_succ]; have : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          field_simp [this.ne']
        _ = ∑ _n ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)), (1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
            show 2 ^ (t + 1) - 2 ^ t = 2 ^ t by rw [pow_succ, mul_two, Nat.add_sub_cancel]]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le
            (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1)
            (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
    push_cast; linarith

private lemma geom_sum_one_div_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
  rw [geom_sum_eq (ne_of_lt hlt1),
    show ((1 : ℝ) / (p : ℝ)) ^ (E + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (E + 1)) by ring,
    show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, neg_div_neg_eq, ← one_div]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (E + 1) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma euler_finite_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ S : Finset ℕ, (∀ n ∈ S, n ≠ 0 ∧ ∀ q ∈ n.primeFactors, q ∈ P) →
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    have hsub : S ⊆ {1} := fun n hn => by
      rcases hS n hn with ⟨hn0, hfac⟩
      refine Finset.mem_singleton.mpr (by_contra fun hne1 => ?_)
      obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      exact Finset.notMem_empty q (hfac q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩))
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by simp
  | @insert p P hp_notmem ih =>
    intro S hS
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    let E : ℕ := S.sup (fun n => n.factorization p)
    let S' : Finset ℕ := S.image (fun n => n / p ^ (n.factorization p))
    have hS'_ok : ∀ m ∈ S', m ≠ 0 ∧ ∀ q ∈ m.primeFactors, q ∈ P := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hnS, rfl⟩
      rcases hS n hnS with ⟨hn0, hfac⟩
      have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hmul := Nat.mul_div_cancel' hdvd
      refine ⟨fun h0 => hn0 (by rw [h0, mul_zero] at hmul; exact hmul.symm), fun q hq => ?_⟩
      have hqm := Nat.mem_primeFactors.mp hq
      have hqin := hfac q (Nat.mem_primeFactors.mpr ⟨hqm.1, hqm.2.1.trans (Nat.div_dvd_of_dvd hdvd), hn0⟩)
      exact Finset.mem_of_mem_insert_of_ne hqin fun hqp =>
        Nat.not_dvd_ordCompl hqm.1 hn0 (hqp ▸ hqm.2.1)
    let g : ℕ × ℕ → ℕ := fun pair => p ^ pair.1 * pair.2
    have hsub : S ⊆ (Finset.range (E + 1) ×ˢ S').image g := fun n hnS =>
      Finset.mem_image.mpr ⟨(n.factorization p, n / p ^ (n.factorization p)),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun n => n.factorization p) hnS)),
          Finset.mem_image_of_mem _ hnS⟩, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)⟩
    have hsum_le : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
        ∑ pair ∈ Finset.range (E + 1) ×ˢ S', (1 : ℝ) / (g pair : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
          (fun _ _ => by positivity))
    have hprod_split :
        ∑ pair ∈ Finset.range (E + 1) ×ˢ S', (1 : ℝ) / (g pair : ℝ) =
          (∑ e ∈ Finset.range (E + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
            (∑ m ∈ S', (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g, Nat.cast_mul, Nat.cast_pow, one_div_pow, one_div_mul_one_div]
    have h2_nn : (0 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
      positivity
    rw [Finset.prod_insert hp_notmem]
    exact (hprod_split ▸ hsum_le).trans (mul_le_mul (geom_sum_one_div_le hp E)
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) S' hS'_ok)
      (Finset.sum_nonneg (fun _ _ => by positivity)) h2_nn)

private lemma prod_one_sub_inv_prime_le (t : ℕ) :
    ∏ p ∈ Nat.primesLE (2 ^ t), (1 - (1 : ℝ) / (p : ℝ)) ≤ (1 + (t : ℝ) / 2)⁻¹ := by
  have heuler := euler_finite_product_bound (Nat.primesLE (2 ^ t))
    (fun _ hp => Nat.prime_of_mem_primesLE hp) (Finset.Icc 1 (2 ^ t)) (fun n hn => by
      refine ⟨Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1, fun q hq => ?_⟩
      have hqm := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hqm.2.1).trans
        (Finset.mem_Icc.mp hn).2, hqm.1⟩)
  have hcomb : 1 + (t : ℝ) / 2 ≤ ∏ p ∈ Nat.primesLE (2 ^ t), (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    (harmonic_two_pow_ge t).trans heuler
  rw [Finset.prod_inv_distrib] at hcomb
  simpa [inv_inv] using inv_anti₀ (by positivity : (0 : ℝ) < 1 + (t : ℝ) / 2) hcomb

private lemma greedy_sieve_step (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ r : ℕ, ((S.filter (fun j => ¬ (p ∣ r + j))).card : ℝ) ≤
      (1 - (1 : ℝ) / (p : ℝ)) * (S.card : ℝ) := by
  have hsum : ∑ c ∈ Finset.range p, (S.filter (fun j => j % p = c)).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun j => j % p) (s := S) (t := Finset.range p)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hp))).symm
  have hex : ∃ c ∈ Finset.range p, S.card ≤ p * (S.filter (fun j => j % p = c)).card := by
    by_contra hnot; push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne') hnot
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨c, hc, hge⟩
  have hc_lt : c < p := Finset.mem_range.mp hc
  let r : ℕ := p - c
  have hdvd_iff : ∀ j : ℕ, p ∣ r + j ↔ j % p = c := fun j => by
    constructor
    · intro hdvd
      have h3 : (r + j % p) % p = 0 := by simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd hdvd
      have hpos_sum : 0 < r + j % p := Nat.add_pos_left (Nat.sub_pos_of_lt hc_lt) _
      have hlt_2p : r + j % p < 2 * p := by
        have := Nat.mod_lt j hp; have := Nat.sub_le p c; linarith
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h3
      have heq_p : r + j % p = p := by
        cases k with
        | zero => simp only [mul_zero] at hk; exact (ne_of_gt hpos_sum hk).elim
        | succ k' =>
          cases k' with
          | zero => simpa using hk
          | succ k'' =>
            have : 2 * p ≤ p * (k'' + 2) := by
              rw [mul_comm 2 p]
              exact Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'')))
            linarith
      have : r + c = p := Nat.sub_add_cancel hc_lt.le
      linarith
    · intro hmod
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, show c = c % p from (Nat.mod_eq_of_lt hc_lt).symm, ← Nat.add_mod,
        Nat.sub_add_cancel hc_lt.le, Nat.mod_self]
  have hcomp :
      (S.filter (fun j => ¬ (p ∣ r + j))).card + (S.filter (fun j => j % p = c)).card = S.card := by
    rw [← Finset.filter_congr (fun j _ => hdvd_iff j),
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (em (p ∣ r + j)).elim
      (fun hd => Or.inr ⟨h, hd⟩) (fun hd => Or.inl ⟨h, hd⟩)⟩
  refine ⟨r, ?_⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hgeR : (S.card : ℝ) ≤ (p : ℝ) * ((S.filter (fun j => j % p = c)).card : ℝ) := by
    exact_mod_cast hge
  have hcompR : ((S.filter (fun j => ¬ (p ∣ r + j))).card : ℝ) +
      ((S.filter (fun j => j % p = c)).card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcomp
  have hdiv : (S.card : ℝ) / (p : ℝ) ≤ ((S.filter (fun j => j % p = c)).card : ℝ) :=
    (div_le_iff₀ hpR).mpr (by linarith)
  have : (1 - (1 : ℝ) / (p : ℝ)) * (S.card : ℝ) = (S.card : ℝ) - (S.card : ℝ) / (p : ℝ) := by ring
  linarith

private lemma greedy_sieve_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (S₀ : Finset ℕ) :
    ∃ a : ℕ → ℕ,
      (((S₀.filter (fun j => ∀ p ∈ P, ¬ (p ∣ a p + j))).card : ℝ) ≤
        (S₀.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p P hp_notmem ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    obtain ⟨a, ha⟩ := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    let S_prev := S₀.filter (fun j => ∀ q ∈ P, ¬ (q ∣ a q + j))
    obtain ⟨r, hr⟩ := greedy_sieve_step S_prev hp.pos
    let a' : ℕ → ℕ := fun q => if q = p then r else a q
    have hfilt : S₀.filter (fun j => ∀ q ∈ insert p P, ¬ (q ∣ a' q + j)) =
        S_prev.filter (fun j => ¬ (p ∣ r + j)) := by
      ext j
      simp only [Finset.mem_filter, S_prev, Finset.mem_insert, forall_eq_or_imp, a', ite_true]
      refine ⟨fun ⟨hj, hpj, hPj⟩ => ⟨⟨hj, fun q hq => ?_⟩, hpj⟩,
        fun ⟨⟨hj, hPj⟩, hpj⟩ => ⟨hj, hpj, fun q hq => ?_⟩⟩
      · simpa [show q ≠ p from fun h => hp_notmem (h ▸ hq)] using hPj q hq
      · simpa [show q ≠ p from fun h => hp_notmem (h ▸ hq)] using hPj q hq
    refine ⟨a', ?_⟩
    rw [hfilt, Finset.prod_insert hp_notmem]
    have hfac_nn : (0 : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
      linarith
    calc ((S_prev.filter (fun j => ¬ (p ∣ r + j))).card : ℝ)
        ≤ (1 - (1 : ℝ) / (p : ℝ)) * (S_prev.card : ℝ) := hr
      _ ≤ (1 - (1 : ℝ) / (p : ℝ)) * ((S₀.card : ℝ) * ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left ha hfac_nn
      _ = (S₀.card : ℝ) * ((1 - (1 : ℝ) / (p : ℝ)) * ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) := by ring

private lemma crt_finset_primes (M : Finset ℕ) (hM : ∀ p ∈ M, p.Prime) (res : ℕ → ℕ) :
    ∃ x₀ < ∏ p ∈ M, p, ∀ p ∈ M, x₀ % p = res p % p := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | @insert p M hp_notmem ih =>
    have hp : p.Prime := hM p (Finset.mem_insert_self p M)
    have hM' : ∀ q ∈ M, q.Prime := fun q hq => hM q (Finset.mem_insert_of_mem hq)
    obtain ⟨x₁, _, hx₁⟩ := ih hM'
    have hcop : Nat.Coprime p (∏ q ∈ M, q) :=
      Finset.prod_induction _ (fun m => Nat.Coprime p m) (fun _ _ ha hb => ha.mul_right hb)
        (Nat.coprime_one_right p) fun q hq =>
        (Nat.coprime_primes hp (hM' q hq)).mpr fun h => hp_notmem (h ▸ hq)
    let z := (Nat.chineseRemainder hcop (res p) x₁).1
    have hzp := (Nat.chineseRemainder hcop (res p) x₁).2.1
    have hzM := (Nat.chineseRemainder hcop (res p) x₁).2.2
    refine ⟨z % ∏ q ∈ insert p M, q,
      Nat.mod_lt z (Finset.prod_pos fun q hq => (hM q hq).pos), fun q hq => ?_⟩
    rw [Nat.mod_mod_of_dvd z (Finset.dvd_prod_of_mem _ hq)]
    rcases Finset.mem_insert.mp hq with rfl | hqM
    · exact hzp
    · exact (hzM.of_dvd (Finset.dvd_prod_of_mem _ hqM)).trans (hx₁ q hqM)

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num; linarith [Real.log_two_lt_d9]

private lemma log_nat_le_self {n : ℕ} (hn : 0 < n) : Real.log (n : ℝ) ≤ (n : ℝ) := by
  linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]

private lemma log_four_mul_le_two_log {y : ℕ} (hy : 16 ≤ y) :
    Real.log ((4 * y : ℕ) : ℝ) ≤ 2 * Real.log (y : ℝ) := by
  have h1 : ((4 * y : ℕ) : ℝ) ≤ (y : ℝ) ^ 2 := by
    have hnat : 4 * y ≤ y * y := Nat.mul_le_mul_right y (le_trans (by norm_num) hy)
    simpa [sq] using (show ((4 * y : ℕ) : ℝ) ≤ ((y * y : ℕ) : ℝ) by exact_mod_cast hnat)
  have h2 := Real.log_le_log (by exact_mod_cast (show 0 < 4 * y by linarith)) h1
  rw [Real.log_pow] at h2; simpa using h2

private lemma theta_diff_ge {u : ℕ} (hu : 1000 ≤ u) :
    ((u ^ 4 : ℕ) : ℝ) ≤
      Chebyshev.theta ((4 * u ^ 4 : ℕ) : ℝ) - Chebyshev.theta ((u ^ 4 : ℕ) : ℝ) := by
  have huR : (1000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu2 : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
  have hu3 : (u : ℝ) ≤ (u : ℝ) ^ 3 := by nlinarith
  have h1_u3 : (1 : ℝ) ≤ (u : ℝ) ^ 3 := by nlinarith
  have hge := Chebyshev.theta_ge (4 * u ^ 4)
  have hle := Chebyshev.theta_le_log4_mul_x (x := ((u ^ 4 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog_u : Real.log (u : ℝ) ≤ (u : ℝ) := log_nat_le_self (by linarith)
  have hlog_4y1 : Real.log ((4 * (u : ℝ) ^ 4) + 1) ≤ 9 * (u : ℝ) ^ 3 := by
    have h1 := Real.log_le_log (by positivity)
      (show (4 * (u : ℝ) ^ 4) + 1 ≤ 5 * (u : ℝ) ^ 4 by nlinarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog5 : Real.log 5 ≤ 5 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
    push_cast at h1; linarith
  have hsqrt_4y : Real.sqrt (4 * (u : ℝ) ^ 4) = 2 * (u : ℝ) ^ 2 := by
    rw [show 4 * (u : ℝ) ^ 4 = (2 * (u : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog_4y : Real.log (4 * (u : ℝ) ^ 4) ≤ 6 * (u : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; linarith [log_four_lt_two]
  have herr2 : 2 * Real.sqrt (4 * (u : ℝ) ^ 4) * Real.log (4 * (u : ℝ) ^ 4) ≤ 24 * (u : ℝ) ^ 3 := by
    rw [hsqrt_4y]; nlinarith [sq_nonneg (u : ℝ)]
  have hmain : (33 : ℝ) * (u : ℝ) ^ 3 ≤ (2 * Real.log 2 - 1) * (u : ℝ) ^ 4 := by
    have hu4 : (u : ℝ) ^ 4 = (u : ℝ) * (u : ℝ) ^ 3 := by ring
    have h1 : (33 : ℝ) * (u : ℝ) ^ 3 ≤ (0.38 : ℝ) * (u : ℝ) ^ 4 := by
      rw [hu4]; nlinarith [pow_pos hu_pos 3]
    have h2 : (0.38 : ℝ) * (u : ℝ) ^ 4 ≤ (2 * Real.log 2 - 1) * (u : ℝ) ^ 4 := by
      nlinarith [pow_pos hu_pos 4]
    linarith
  rw [hlog4_eq] at hle; push_cast at hge hle ⊢; nlinarith

private lemma theta_ge_half {u : ℕ} (hu : 1000 ≤ u) :
    ((u ^ 4 : ℕ) : ℝ) / 2 ≤ Chebyshev.theta ((u ^ 4 : ℕ) : ℝ) := by
  have huR : (1000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu2 : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
  have hu3 : (u : ℝ) ≤ (u : ℝ) ^ 3 := by nlinarith
  have h1_u3 : (1 : ℝ) ≤ (u : ℝ) ^ 3 := by nlinarith
  have hge := Chebyshev.theta_ge (u ^ 4)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_u : Real.log (u : ℝ) ≤ (u : ℝ) := log_nat_le_self (by linarith)
  have hlog_y1 : Real.log ((u : ℝ) ^ 4 + 1) ≤ 5 * (u : ℝ) ^ 3 := by
    have h1 := Real.log_le_log (by positivity)
      (show (u : ℝ) ^ 4 + 1 ≤ 2 * (u : ℝ) ^ 4 by nlinarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h2lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1; linarith
  have hsqrt_y : Real.sqrt ((u : ℝ) ^ 4) = (u : ℝ) ^ 2 := by
    rw [show (u : ℝ) ^ 4 = ((u : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog_y : Real.log ((u : ℝ) ^ 4) ≤ 4 * (u : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  have herr2 : 2 * Real.sqrt ((u : ℝ) ^ 4) * Real.log ((u : ℝ) ^ 4) ≤ 8 * (u : ℝ) ^ 3 := by
    rw [hsqrt_y]; nlinarith [sq_nonneg (u : ℝ)]
  have hmain : (13 : ℝ) * (u : ℝ) ^ 3 ≤ (Real.log 2 - 1 / 2) * (u : ℝ) ^ 4 := by
    have hu4 : (u : ℝ) ^ 4 = (u : ℝ) * (u : ℝ) ^ 3 := by ring
    have h1 : (13 : ℝ) * (u : ℝ) ^ 3 ≤ (0.19 : ℝ) * (u : ℝ) ^ 4 := by
      rw [hu4]; nlinarith [pow_pos hu_pos 3]
    have h2 : (0.19 : ℝ) * (u : ℝ) ^ 4 ≤ (Real.log 2 - 1 / 2) * (u : ℝ) ^ 4 := by
      nlinarith [pow_pos hu_pos 4]
    linarith
  push_cast at hge ⊢; nlinarith

private lemma band_survivor_card_le {C w u : ℕ} (hC : 3 ≤ C) (hu1000 : 1000 ≤ u)
    (hu_sm : 4 * (2 ^ (w + 1) + C) * C ≤ u) :
    let y := u ^ 4
    let S₁ := (Finset.Icc 1 (C * y)).filter (fun j => ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j))
    (S₁.card : ℝ) ≤ ((4 * C ^ 2 + 1 : ℕ) : ℝ) * (y : ℝ) / Real.log (y : ℝ) := by
  intro y S₁
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu1000
  have hy_ge_u : u ≤ y := by simpa [y] using Nat.pow_le_pow_right hu_pos (show 1 ≤ 4 by norm_num)
  have hy_ge_16 : 16 ≤ y := (le_trans (by norm_num) hu1000).trans hy_ge_u
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy_ge_16
  have hlog_y_pos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hy_ge_16))
  have hS₁_sub : S₁ ⊆ Nat.smoothNumbersUpTo (C * y) (w + 1) ∪
      ((Finset.Icc 1 C) ×ˢ (C * y).primesLE).image (fun pair => pair.1 * pair.2) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_Icc, hj_no⟩
    rcases Finset.mem_Icc.mp hj_Icc with ⟨hj_pos, hj_le⟩
    by_cases hsm : j ∈ Nat.smoothNumbers (w + 1)
    · exact Finset.mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨hj_le, hsm⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Nat.mem_smoothNumbers_iff_forall_le] at hsm; push Not at hsm
      obtain ⟨q, hq_le_j, hq_prime, hq_dvd, hq_gt_w⟩ := hsm (Nat.pos_iff_ne_zero.mp hj_pos)
      have hq_gt_y : y < q := by_contra fun hle_y => hj_no q
        (Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨not_lt.mp hle_y, hq_prime⟩,
          fun h => not_lt_of_ge (Nat.mem_primesLE.mp h).1 hq_gt_w⟩) hq_dvd
      let m := j / q
      have hmq : m * q = j := Nat.div_mul_cancel hq_dvd
      have hm_pos : 1 ≤ m := by_contra fun h0 =>
        Nat.pos_iff_ne_zero.mp hj_pos
          (by rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmq; exact hmq.symm)
      have hm_le_C : m ≤ C := by_contra fun hgt =>
        not_lt_of_ge hj_le ((Nat.mul_lt_mul_of_pos_right (not_le.mp hgt) hy_pos).trans
          (hmq ▸ Nat.mul_lt_mul_of_pos_left hq_gt_y hm_pos))
      exact Finset.mem_image.mpr ⟨(m, q), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_C⟩, Nat.mem_primesLE.mpr ⟨hq_le_j.trans hj_le, hq_prime⟩⟩,
        hmq⟩
  have hcard_nat : S₁.card ≤ (Nat.smoothNumbersUpTo (C * y) (w + 1)).card + C * Nat.primeCounting (C * y) := by
    calc S₁.card ≤ _ := Finset.card_le_card hS₁_sub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
      _ = _ := by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.primesLE_card_eq_primeCounting]
  have hsmooth_nat : (Nat.smoothNumbersUpTo (C * y) (w + 1)).card ≤ 2 ^ (w + 1) * (C * y).sqrt :=
    (Nat.smoothNumbersUpTo_card_le (C * y) (w + 1)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num)
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_range (w + 1)).le)))
  have hsqrt_le : ((C * y).sqrt : ℝ) ≤ Real.sqrt ((C * y : ℕ) : ℝ) := by
    have h1 : ((C * y).sqrt : ℝ) ^ 2 ≤ ((C * y : ℕ) : ℝ) := by
      have h := Nat.sqrt_le (C * y); rw [← sq] at h; exact_mod_cast h
    simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt h1
  have hpi := Chebyshev.pi_le_log4_mul_div (x := ((C * y : ℕ) : ℝ))
    (by exact_mod_cast lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul hC hy_ge_16))
  rw [Nat.floor_natCast] at hpi
  have hpi_bound : (Nat.primeCounting (C * y) : ℝ) ≤
      4 * (C : ℝ) * (y : ℝ) / Real.log (y : ℝ) + Real.sqrt ((C * y : ℕ) : ℝ) := by
    have hlog_Cy_ge : Real.log (y : ℝ) ≤ Real.log ((C * y : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hy_pos) (by exact_mod_cast Nat.le_mul_of_pos_left y hC_pos)
    have hdiv_step : Real.log 4 * ((C * y : ℕ) : ℝ) / Real.log (Real.sqrt ((C * y : ℕ) : ℝ)) ≤
        4 * (C : ℝ) * (y : ℝ) / Real.log (y : ℝ) := by
      rw [Real.log_sqrt (Nat.cast_nonneg _), div_div_eq_mul_div]
      have h4 : Real.log 4 * ((C * y : ℕ) : ℝ) * 2 ≤ 4 * (C : ℝ) * (y : ℝ) := by
        push_cast; nlinarith [log_four_lt_two,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) y)]
      exact (div_le_div_of_nonneg_right h4 (lt_of_lt_of_le hlog_y_pos hlog_Cy_ge).le).trans
        (div_le_div_of_nonneg_left (by positivity) hlog_y_pos hlog_Cy_ge)
    linarith
  have hsmooth_tail : (((2 ^ (w + 1) : ℕ) : ℝ) + (C : ℝ)) * Real.sqrt ((C * y : ℕ) : ℝ) ≤
      (y : ℝ) / Real.log (y : ℝ) := by
    have hsqrt_Cy : Real.sqrt ((C * y : ℕ) : ℝ) ≤ (C : ℝ) * (u : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg C),
        show Real.sqrt (y : ℝ) = (u : ℝ) ^ 2 by
          rw [show (y : ℝ) = ((u : ℝ) ^ 2) ^ 2 by simp [y]; ring, Real.sqrt_sq (by positivity)]]
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (le_trans (by norm_num) hC)
      have hsqrt_C : Real.sqrt (C : ℝ) ≤ (C : ℝ) := by
        simpa [Real.sqrt_sq (Nat.cast_nonneg C)] using Real.sqrt_le_sqrt (show (C : ℝ) ≤ (C : ℝ) ^ 2 by nlinarith)
      exact mul_le_mul_of_nonneg_right hsqrt_C (by positivity)
    have hlog_y_le : Real.log (y : ℝ) ≤ 4 * (u : ℝ) := by
      rw [show (y : ℝ) = (u : ℝ) ^ 4 by simp [y], Real.log_pow]; push_cast
      linarith [log_nat_le_self hu_pos]
    have hcoeff : (4 * (((2 ^ (w + 1) : ℕ) : ℝ) + (C : ℝ)) * (C : ℝ)) ≤ (u : ℝ) := by
      exact_mod_cast hu_sm
    refine (le_div_iff₀ hlog_y_pos).mpr ?_
    calc ((((2 ^ (w + 1) : ℕ) : ℝ) + (C : ℝ)) * Real.sqrt ((C * y : ℕ) : ℝ)) * Real.log (y : ℝ)
        ≤ ((((2 ^ (w + 1) : ℕ) : ℝ) + (C : ℝ)) * ((C : ℝ) * (u : ℝ) ^ 2)) * (4 * (u : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_Cy (by positivity)) hlog_y_le hlog_y_pos.le (by positivity)
      _ = (4 * (((2 ^ (w + 1) : ℕ) : ℝ) + (C : ℝ)) * (C : ℝ)) * (u : ℝ) ^ 3 := by ring
      _ ≤ (u : ℝ) * (u : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (y : ℝ) := by simp [y]; ring
  have h1 : (S₁.card : ℝ) ≤ ((Nat.smoothNumbersUpTo (C * y) (w + 1)).card : ℝ) +
      (C : ℝ) * (Nat.primeCounting (C * y) : ℝ) := by exact_mod_cast hcard_nat
  have h2 : ((Nat.smoothNumbersUpTo (C * y) (w + 1)).card : ℝ) ≤
      ((2 ^ (w + 1) : ℕ) : ℝ) * Real.sqrt ((C * y : ℕ) : ℝ) :=
    (by exact_mod_cast hsmooth_nat : _ ≤ ((2 ^ (w + 1) : ℕ) : ℝ) * ((C * y).sqrt : ℝ)).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  have hCpi : (C : ℝ) * (Nat.primeCounting (C * y) : ℝ) ≤
      4 * (C : ℝ) ^ 2 * (y : ℝ) / Real.log (y : ℝ) + (C : ℝ) * Real.sqrt ((C * y : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpi_bound (Nat.cast_nonneg C)
    linarith [show (C : ℝ) * (4 * (C : ℝ) * (y : ℝ) / Real.log (y : ℝ) + Real.sqrt ((C * y : ℕ) : ℝ)) =
      4 * (C : ℝ) ^ 2 * (y : ℝ) / Real.log (y : ℝ) + (C : ℝ) * Real.sqrt ((C * y : ℕ) : ℝ) by ring]
  rw [show ((4 * C ^ 2 + 1 : ℕ) : ℝ) * (y : ℝ) / Real.log (y : ℝ) =
    4 * (C : ℝ) ^ 2 * (y : ℝ) / Real.log (y : ℝ) + (y : ℝ) / Real.log (y : ℝ) by push_cast; ring]
  linarith

private lemma card_le_big_primes {u : ℕ} (hu : 1000 ≤ u) {S₂ : Finset ℕ}
    (hS₂ : (S₂.card : ℝ) ≤ (1 / 8 : ℝ) * ((u ^ 4 : ℕ) : ℝ) / Real.log ((u ^ 4 : ℕ) : ℝ)) :
    S₂.card ≤ ((4 * u ^ 4).primesLE \ (u ^ 4).primesLE).card := by
  set y := u ^ 4
  have hy_ge_16 : 16 ≤ y :=
    (le_trans (by norm_num) hu).trans
      (by simpa [y] using Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hu) (show 1 ≤ 4 by norm_num))
  have hlog_y_pos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hy_ge_16))
  set Pbig : Finset ℕ := (4 * y).primesLE \ y.primesLE
  have hsub : y.primesLE ⊆ (4 * y).primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_mul_of_pos_left y (by norm_num)),
      (Nat.mem_primesLE.mp hp).2⟩
  have hsum_diff : ∑ q ∈ Pbig, Real.log (q : ℝ) =
      Chebyshev.theta ((4 * y : ℕ) : ℝ) - Chebyshev.theta (y : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log (4 * y), Chebyshev.theta_eq_sum_primesLE_log y,
      Finset.sum_sdiff_eq_sub hsub]
  have hsum_le : ∑ q ∈ Pbig, Real.log (q : ℝ) ≤ (Pbig.card : ℝ) * Real.log ((4 * y : ℕ) : ℝ) :=
    (Finset.sum_le_sum (g := fun _ => Real.log ((4 * y : ℕ) : ℝ)) fun q hq => by
      have hqm := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1
      exact Real.log_le_log (by exact_mod_cast hqm.2.pos) (by exact_mod_cast hqm.1)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hPbig_ge : (y : ℝ) ≤ (Pbig.card : ℝ) * (2 * Real.log (y : ℝ)) := by
    have h1 : (y : ℝ) ≤ (Pbig.card : ℝ) * Real.log ((4 * y : ℕ) : ℝ) := by
      linarith [theta_diff_ge hu]
    exact h1.trans (mul_le_mul_of_nonneg_left (log_four_mul_le_two_log hy_ge_16) (Nat.cast_nonneg _))
  have hS2_leR : (S₂.card : ℝ) ≤ (Pbig.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (y : ℝ) / Real.log (y : ℝ) ≤ (Pbig.card : ℝ) :=
      (div_le_iff₀ hlog_y_pos).mpr (by linarith)
    have h2 : (1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ) ≤ (1 / 2 : ℝ) * (y : ℝ) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_y_pos.le
    linarith
  exact_mod_cast hS2_leR

private lemma crt_composite_run {C w y : ℕ} (hy16 : 16 ≤ y) (hwy : w < y)
    (hprim_gt : 4 * y < primorial y) (a : ℕ → ℕ)
    (hS₂_card :
      let S₁ := (Finset.Icc 1 (C * y)).filter (fun j => ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j))
      let S₂ := S₁.filter (fun j => ∀ p ∈ w.primesLE, ¬ (p ∣ a p + j))
      (S₂.card : ℝ) ≤ (1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ))
    (hS₂_le_big :
      let S₁ := (Finset.Icc 1 (C * y)).filter (fun j => ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j))
      let S₂ := S₁.filter (fun j => ∀ p ∈ w.primesLE, ¬ (p ∣ a p + j))
      S₂.card ≤ ((4 * y).primesLE \ y.primesLE).card) :
    ∃ x : ℕ, primorial y ≤ x ∧ Real.log (x : ℝ) ≤ 3 * (y : ℝ) ∧
      ∀ j ∈ Finset.Icc 1 (C * y), ¬ (x + j).Prime := by
  classical
  set S₁ : Finset ℕ :=
    (Finset.Icc 1 (C * y)).filter (fun j => ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j))
  set S₂ : Finset ℕ := S₁.filter (fun j => ∀ p ∈ w.primesLE, ¬ (p ∣ a p + j))
  have hlog_y_pos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hy16))
  obtain ⟨Qset, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hS₂_le_big
  let eqv : {j // j ∈ S₂} ≃ {q // q ∈ Qset} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hQcard.symm)
  let Mset : Finset ℕ := y.primesLE ∪ Qset
  have hdisj_MQ : Disjoint y.primesLE Qset :=
    Finset.disjoint_left.mpr fun _ hp hpQ => (Finset.mem_sdiff.mp (hQsub hpQ)).2 hp
  have hM_prime : ∀ p ∈ Mset, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primesLE
      (fun hp2 => Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hQsub hp2)).1)
  let res : ℕ → ℕ := fun p =>
    if _ : p ∈ w.primesLE then a p
    else if hpQ : p ∈ Qset then (p - (eqv.symm ⟨p, hpQ⟩).1 % p) % p
    else 0
  obtain ⟨x₀, hx₀_lt, hx₀_mod⟩ := crt_finset_primes Mset hM_prime res
  set Q : ℕ := ∏ p ∈ Mset, p
  have hQ_eq : Q = primorial y * ∏ q ∈ Qset, q := by
    rw [show Q = ∏ p ∈ y.primesLE ∪ Qset, p from rfl, Finset.prod_union hdisj_MQ,
      primorial_eq_prod_primesLE]
  have hprodQ_pos : 0 < ∏ q ∈ Qset, q :=
    Finset.prod_pos fun q hq => (hM_prime q (Finset.mem_union_right _ hq)).pos
  have hQ_ge_prim : primorial y ≤ Q := by rw [hQ_eq]; exact Nat.le_mul_of_pos_right _ hprodQ_pos
  set x : ℕ := x₀ + Q
  have hx_ge_Q : Q ≤ x := Nat.le_add_left Q x₀
  have hx_lt_2Q : x < 2 * Q := by show x₀ + Q < 2 * Q; linarith
  have hx_mod : ∀ p ∈ Mset, x % p = res p % p := fun p hp => by
    have hdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    calc x % p = (x₀ + Q) % p := rfl
      _ = x₀ % p := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      _ = res p % p := hx₀_mod p hp
  have hlog_2Q_le : Real.log ((2 * Q : ℕ) : ℝ) ≤ 3 * (y : ℝ) := by
    have hQset_posR : (0 : ℝ) < ((∏ q ∈ Qset, q : ℕ) : ℝ) := by exact_mod_cast hprodQ_pos
    have hprim_posR : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
    rw [show ((2 * Q : ℕ) : ℝ) = 2 * ((primorial y : ℝ) * ((∏ q ∈ Qset, q : ℕ) : ℝ)) by
        rw [hQ_eq]; push_cast; ring,
      Real.log_mul (by norm_num) (mul_pos hprim_posR hQset_posR).ne',
      Real.log_mul hprim_posR.ne' hQset_posR.ne']
    have hlog2 : Real.log 2 ≤ (y : ℝ) / 4 := by
      have : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy16
      linarith [Real.log_two_lt_d9]
    have hlog_prim : Real.log (primorial y : ℝ) ≤ 2 * (y : ℝ) := by
      have heq : Real.log (primorial y : ℝ) = Chebyshev.theta (y : ℝ) := by
        rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
      rw [heq]
      nlinarith [Chebyshev.theta_le_log4_mul_x (x := (y : ℝ)) (Nat.cast_nonneg y),
        log_four_lt_two, Nat.cast_nonneg (α := ℝ) y]
    have hlog_Qset : Real.log ((∏ q ∈ Qset, q : ℕ) : ℝ) ≤ (y : ℝ) / 4 := by
      rw [Nat.cast_prod, Real.log_prod (fun q hq => by
        exact_mod_cast (hM_prime q (Finset.mem_union_right _ hq)).pos.ne')]
      have hsum_le : ∑ q ∈ Qset, Real.log (q : ℝ) ≤ (S₂.card : ℝ) * Real.log ((4 * y : ℕ) : ℝ) := by
        rw [← hQcard]
        exact (Finset.sum_le_sum (g := fun _ => Real.log ((4 * y : ℕ) : ℝ)) fun q hq => by
          have hqm := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hQsub hq)).1
          exact Real.log_le_log (by exact_mod_cast hqm.2.pos) (by exact_mod_cast hqm.1)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hmul := mul_le_mul hS₂_card (log_four_mul_le_two_log hy16)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * y by linarith))) (by positivity)
      have hsimp : ((1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ)) * (2 * Real.log (y : ℝ)) = (y : ℝ) / 4 := by
        field_simp [hlog_y_pos.ne']; ring
      linarith
    linarith
  have hlog_x_le : Real.log (x : ℝ) ≤ 3 * (y : ℝ) :=
    (Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (primorial_pos y) (hQ_ge_prim.trans hx_ge_Q))
      (by exact_mod_cast hx_lt_2Q.le)).trans hlog_2Q_le
  refine ⟨x, hQ_ge_prim.trans hx_ge_Q, hlog_x_le, fun j hj hprime_xj => ?_⟩
  have hex_prime : ∃ r : ℕ, r.Prime ∧ r ≤ 4 * y ∧ r ∣ x + j := by
    by_cases hS1 : j ∈ S₁
    · by_cases hS2 : j ∈ S₂
      · let qSub := eqv ⟨j, hS2⟩
        have hq_Q : qSub.1 ∈ Qset := qSub.2
        have hq_M : qSub.1 ∈ Mset := Finset.mem_union_right _ hq_Q
        have hq_prime : qSub.1.Prime := hM_prime qSub.1 hq_M
        have hq_not_w : qSub.1 ∉ w.primesLE := fun hmem =>
          (Finset.mem_sdiff.mp (hQsub hq_Q)).2
            (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hmem).1.trans hwy.le, hq_prime⟩)
        have hx_mod_q : x % qSub.1 = (qSub.1 - j % qSub.1) % qSub.1 := by
          have heqv : (eqv.symm ⟨qSub.1, hq_Q⟩).1 = j :=
            congrArg Subtype.val (eqv.symm_apply_apply ⟨j, hS2⟩)
          rw [hx_mod qSub.1 hq_M]
          simp only [res, hq_not_w, ↓reduceDIte, hq_Q, heqv, Nat.mod_mod]
        refine ⟨qSub.1, hq_prime,
          (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hQsub hq_Q)).1).1,
          Nat.dvd_of_mod_eq_zero ?_⟩
        have hms : (x + j) % qSub.1 =
            ((qSub.1 - j % qSub.1) % qSub.1 + (j % qSub.1) % qSub.1) % qSub.1 := by
          rw [Nat.add_mod, hx_mod_q, Nat.mod_mod]
        rw [hms, ← Nat.add_mod, Nat.sub_add_cancel (Nat.mod_lt j hq_prime.pos).le, Nat.mod_self]
      · have hnot : ¬ ∀ p ∈ w.primesLE, ¬ (p ∣ a p + j) :=
          fun h => hS2 (Finset.mem_filter.mpr ⟨hS1, h⟩)
        push Not at hnot; rcases hnot with ⟨p, hp_w, hp_dvd⟩
        have hp_prime := Nat.prime_of_mem_primesLE hp_w
        have hp_y : p ∈ y.primesLE :=
          Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp_w).trans hwy.le, hp_prime⟩
        have hx_mod_p : x % p = a p % p := by
          rw [hx_mod p (Finset.mem_union_left _ hp_y)]; simp [res, hp_w]
        refine ⟨p, hp_prime,
          (Nat.le_of_mem_primesLE hp_y).trans (Nat.le_mul_of_pos_left y (by norm_num)),
          Nat.dvd_of_mod_eq_zero ?_⟩
        rw [Nat.add_mod, hx_mod_p, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hp_dvd
    · have hnot : ¬ ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j) :=
        fun h => hS1 (Finset.mem_filter.mpr ⟨hj, h⟩)
      push Not at hnot; rcases hnot with ⟨p, hp_band, hp_dvd_j⟩
      have hp_y := (Finset.mem_sdiff.mp hp_band).1
      have hp_not_w := (Finset.mem_sdiff.mp hp_band).2
      have hp_not_Q := Finset.disjoint_left.mp hdisj_MQ hp_y
      have hx_mod_p : x % p = 0 := by
        rw [hx_mod p (Finset.mem_union_left _ hp_y)]; simp [res, hp_not_w, hp_not_Q]
      exact ⟨p, Nat.prime_of_mem_primesLE hp_y,
        (Nat.le_of_mem_primesLE hp_y).trans (Nat.le_mul_of_pos_left y (by norm_num)),
        Nat.dvd_add (Nat.dvd_of_mod_eq_zero hx_mod_p) hp_dvd_j⟩
  rcases hex_prime with ⟨r, hr_prime, hr_le, hr_dvd⟩
  have hr_eq := (Nat.prime_dvd_prime_iff_eq hr_prime hprime_xj).mp hr_dvd
  have hj_pos := (Finset.mem_Icc.mp hj).1
  exact ne_of_lt (by linarith [hprim_gt, hQ_ge_prim, hx_ge_Q]) hr_eq

private lemma primorial_lower_bounds {u N₀ : ℕ} (hu1000 : 1000 ≤ u)
    (huN0 : 2 * Nat.nth Nat.Prime N₀ + 100 ≤ u) :
    4 * u ^ 4 < primorial (u ^ 4) ∧ Nat.nth Nat.Prime N₀ + 1 ≤ primorial (u ^ 4) := by
  set y := u ^ 4
  have hy_ge_u : u ≤ y := by
    simpa [y] using Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hu1000) (show 1 ≤ 4 by norm_num)
  have hlog_prim : Real.log (primorial y : ℝ) = Chebyshev.theta (y : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hprim_ge_exp : Real.exp ((y : ℝ) / 2) ≤ (primorial y : ℝ) := by
    have h1 := Real.exp_le_exp.mpr (show (y : ℝ) / 2 ≤ Real.log (primorial y : ℝ) by
      linarith [theta_ge_half hu1000])
    rwa [Real.exp_log (by exact_mod_cast primorial_pos y)] at h1
  have hexp_poly : 1 + (y : ℝ) / 2 + ((y : ℝ) / 2) ^ 2 / 2 ≤ Real.exp ((y : ℝ) / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (y : ℝ) / 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num at h; linarith
  have hy_R : (1000 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (hu1000.trans hy_ge_u)
  have h4y_lt : ((4 * y : ℕ) : ℝ) < (primorial y : ℝ) := by push_cast; nlinarith
  have hN0_le : ((Nat.nth Nat.Prime N₀ + 1 : ℕ) : ℝ) ≤ (primorial y : ℝ) := by
    have huN : ((2 * Nat.nth Nat.Prime N₀ + 100 : ℕ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (huN0.trans hy_ge_u)
    push_cast at huN ⊢; nlinarith
  exact ⟨by exact_mod_cast h4y_lt, by exact_mod_cast hN0_le⟩

private lemma exists_large_prime_gap (M : ℝ) (N₀ : ℕ) :
    ∃ n ≥ N₀, M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ) := by
  let K : ℕ := max (Nat.ceil M) 1
  have hK_ge1 : 1 ≤ K := le_max_right _ 1
  have hM_le_K : M ≤ (K : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast le_max_left (Nat.ceil M) 1)
  let C : ℕ := 3 * K
  have hC_ge3 : 3 ≤ C := by dsimp [C]; linarith
  let B : ℕ := 4 * C ^ 2 + 1
  let t : ℕ := 16 * B
  let w : ℕ := 2 ^ t
  let u : ℕ := max (max (max (w + 1) 1000) (4 * (2 ^ (w + 1) + C) * C))
    (2 * Nat.nth Nat.Prime N₀ + 100)
  have hu_w1 : w + 1 ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hu_1000 : 1000 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hu_sm : 4 * (2 ^ (w + 1) + C) * C ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have hu_N0 : 2 * Nat.nth Nat.Prime N₀ + 100 ≤ u := le_max_right _ _
  let y : ℕ := u ^ 4
  have hy_ge_u : u ≤ y := by
    simpa [y] using Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hu_1000) (show 1 ≤ 4 by norm_num)
  have hy_16 : 16 ≤ y := (le_trans (by norm_num) hu_1000).trans hy_ge_u
  have hlog_y_pos : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hy_16))
  let S₁ : Finset ℕ :=
    (Finset.Icc 1 (C * y)).filter (fun j => ∀ p ∈ y.primesLE \ w.primesLE, ¬ (p ∣ j))
  have hS₁_card : (S₁.card : ℝ) ≤ (B : ℝ) * (y : ℝ) / Real.log (y : ℝ) :=
    band_survivor_card_le hC_ge3 hu_1000 hu_sm
  obtain ⟨a, ha⟩ := greedy_sieve_finset w.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp) S₁
  let S₂ : Finset ℕ := S₁.filter (fun j => ∀ p ∈ w.primesLE, ¬ (p ∣ a p + j))
  have hS₂_card : (S₂.card : ℝ) ≤ (1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ) := by
    have hprod_le : ∏ p ∈ w.primesLE, (1 - (1 : ℝ) / (p : ℝ)) ≤ (8 * (B : ℝ))⁻¹ :=
      (prod_one_sub_inv_prime_le t).trans
        (inv_anti₀ (by exact_mod_cast Nat.mul_pos (by norm_num : 0 < 8) (Nat.succ_pos (4 * C ^ 2)))
          (by dsimp [t]; push_cast; linarith))
    have hprod_nn : (0 : ℝ) ≤ ∏ p ∈ w.primesLE, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
        have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
        linarith
    have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.succ_pos (4 * C ^ 2)
    calc (S₂.card : ℝ) ≤ (S₁.card : ℝ) * ∏ p ∈ w.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := ha
      _ ≤ ((B : ℝ) * (y : ℝ) / Real.log (y : ℝ)) * (8 * (B : ℝ))⁻¹ :=
          mul_le_mul hS₁_card hprod_le hprod_nn (by positivity)
      _ = (1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ) := by field_simp [hB_posR.ne', hlog_y_pos.ne']
  have hprim_lb := primorial_lower_bounds hu_1000 hu_N0
  obtain ⟨x, hx_ge_prim, hlog_x_le, hcomp_run⟩ := crt_composite_run hy_16
    (lt_of_lt_of_le (Nat.lt_of_succ_le hu_w1) hy_ge_u) hprim_lb.1 a hS₂_card
    (card_le_big_primes hu_1000 hS₂_card)
  let m := Nat.count Nat.Prime (x + 1)
  have hm_ge : N₀ + 1 ≤ m := by
    rw [← Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N₀]
    exact Nat.count_monotone Nat.Prime ((hprim_lb.2.trans hx_ge_prim).trans (Nat.le_succ x))
  let n := m - 1
  have hn_succ : n + 1 = m := Nat.sub_add_cancel (le_trans (Nat.succ_pos N₀) hm_ge)
  have hpn_le_x : Nat.nth Nat.Prime n ≤ x :=
    Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count
      (Nat.sub_lt (le_trans (Nat.succ_pos N₀) hm_ge) Nat.zero_lt_one))
  have hpn1_gt : x + C * y < Nat.nth Nat.Prime (n + 1) := by
    have hge_x1 : x + 1 ≤ Nat.nth Nat.Prime (n + 1) := by
      rw [hn_succ]; exact Nat.le_nth_count Nat.infinite_setOfPred_prime (x + 1)
    by_contra hle; push Not at hle
    let j := Nat.nth Nat.Prime (n + 1) - x
    have hxj : x + j = Nat.nth Nat.Prime (n + 1) :=
      Nat.add_sub_of_le ((Nat.le_succ x).trans hge_x1)
    exact hcomp_run j
      (Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le' hge_x1, Nat.sub_le_of_le_add (by linarith)⟩)
      (hxj.symm ▸ Nat.prime_nth_prime (n + 1))
  have hgap_ge : C * y ≤ primeGap n :=
    Nat.le_sub_of_add_le' (lt_of_le_of_lt (Nat.add_le_add_right hpn_le_x (C * y)) hpn1_gt).le
  have hlog_pn_le : Real.log (Nat.nth Nat.Prime n : ℝ) ≤ 3 * (y : ℝ) :=
    (Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime n).pos)
      (by exact_mod_cast hpn_le_x)).trans hlog_x_le
  have hlog_pn_nn : 0 ≤ Real.log (Nat.nth Nat.Prime n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime n).one_le)
  refine ⟨n, by simpa [n] using Nat.sub_le_sub_right hm_ge 1, ?_⟩
  have hgap_R : ((C * y : ℕ) : ℝ) ≤ (primeGap n : ℝ) := by exact_mod_cast hgap_ge
  have hCy_eq : ((C * y : ℕ) : ℝ) = (K : ℝ) * (3 * (y : ℝ)) := by dsimp [C]; push_cast; ring
  have h1 := mul_le_mul_of_nonneg_right hM_le_K hlog_pn_nn
  have h2 := mul_le_mul_of_nonneg_left hlog_pn_le (Nat.cast_nonneg K)
  linarith

end WestzynthiusHelpers

/-- **Westzynthius's Theorem** [We31]: for every real $M$, infinitely many indices $n$ satisfy
$p_{n+1} - p_n \ge M \log p_n$. -/
theorem cramer_conjecture.variants.westzynthius (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ) :=
  Filter.frequently_atTop.mpr (exists_large_prime_gap M)

end CramerConjecture
