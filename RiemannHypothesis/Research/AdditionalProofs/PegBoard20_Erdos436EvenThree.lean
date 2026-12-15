import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Peg Board Point #20 — Erdős Problem 436 (Lehmer–Lehmer 1962, Even `k`, `m = 3`)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/436.lean`
  - `Erdos436.IsPowerResidue`
  - `Erdos436.r`
  - `Erdos436.runLimsup`
  - `Erdos436.erdos_436.variants.even_three`

Proof follows Lehmer & Lehmer [LeLe62]: reduce even `k` to quadratic residues (`k = 2`),
select `p ≡ 5 [MOD 8]` and `(p / q) = (q / 3)` for all primes `5 ≤ q ≤ B + 2` via CRT and
Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`), and apply quadratic reciprocity
so every integer `m ≤ B + 2` with `m % 3 = 2` is a quadratic non-residue modulo `p`.
-/

open Filter

namespace Erdos436

/-- `IsPowerResidue k p a` means that $a$ is a $k$th power residue modulo $p$, that is,
$p \nmid a$ and $a \equiv x^k \pmod{p}$ for some $x$. -/
def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

/-- `r k m p` is the least $r \geq 1$ such that $r, r + 1, \ldots, r + m - 1$ are all $k$th
power residues modulo $p$, or `⊤` if there is no such $r$. -/
noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

/-- $\Lambda(k, m) = \limsup_{p \to \infty} r(k, m, p)$, where $p$ runs over the primes. -/
noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

@[inherit_doc] local notation "Λ" => runLimsup

private theorem isPowerResidue_two_of_even {k p a : ℕ} (hk : Even k)
    (h : IsPowerResidue k p a) : IsPowerResidue 2 p a := by
  rcases hk with ⟨j, rfl⟩
  rcases h with ⟨ha0, x, hx⟩
  refine ⟨ha0, x ^ j, ?_⟩
  rw [sq, ← pow_add, hx]

private theorem r_two_le_of_even {k m p : ℕ} (hk : Even k) :
    r 2 m p ≤ r k m p := by
  unfold r
  refine le_iInf₂ fun n hn => ?_
  refine iInf₂_le n ⟨hn.1, fun i hi => isPowerResidue_two_of_even hk (hn.2 i hi)⟩

private theorem coprime_of_modEq {a c m : ℕ} (hmod : a ≡ c [MOD m])
    (hcop : Nat.Coprime c m) : Nat.Coprime a m := by
  have hgcd : Nat.gcd a m = Nat.gcd c m := by
    rw [Nat.ModEq] at hmod
    rw [Nat.gcd_comm a m, Nat.gcd_rec m a, hmod, ← Nat.gcd_rec m c, Nat.gcd_comm]
  rw [Nat.Coprime, hgcd]
  exact hcop

private theorem exists_modEq_finset (S : Finset ℕ) (P : ℕ → ℕ → Prop)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (hP : ∀ x ∈ S, ∃ c : ℕ, Nat.Coprime c x ∧ P x c) :
    ∃ a : ℕ, Nat.Coprime a (∏ x ∈ S, x) ∧ ∀ x ∈ S, ∃ c : ℕ, a ≡ c [MOD x] ∧ P x c := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
  | @insert x s hxs ih =>
    have hcop_s : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Nat.Coprime u v := fun u hu v hv huv =>
      hcop u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv
    have hP_s : ∀ u ∈ s, ∃ c : ℕ, Nat.Coprime c u ∧ P u c := fun u hu =>
      hP u (Finset.mem_insert_of_mem hu)
    rcases hP x (Finset.mem_insert_self x s) with ⟨cx, hcx_cop, hPx⟩
    rcases ih hcop_s hP_s with ⟨a₀, ha₀_cop, ha₀_mod⟩
    set M : ℕ := ∏ y ∈ s, y
    have hcop_xM : Nat.Coprime x M := by
      refine Nat.Coprime.prod_right fun y hy => ?_
      have hne : x ≠ y := fun h => hxs (h ▸ hy)
      exact hcop x (Finset.mem_insert_self x s) y (Finset.mem_insert_of_mem hy) hne
    let cr := Nat.chineseRemainder hcop_xM cx a₀
    have hcr_x : cr.1 ≡ cx [MOD x] := cr.2.1
    have hcr_M : cr.1 ≡ a₀ [MOD M] := cr.2.2
    have hcr_cop_x : Nat.Coprime cr.1 x := coprime_of_modEq hcr_x hcx_cop
    have hcr_cop_M : Nat.Coprime cr.1 M := coprime_of_modEq hcr_M ha₀_cop
    refine ⟨cr.1, ?_, ?_⟩
    · rw [Finset.prod_insert hxs]
      exact hcr_cop_x.mul_right hcr_cop_M
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact ⟨cx, hcr_x, hPx⟩
      · rcases ha₀_mod y hys with ⟨cy, hay, hPy⟩
        have hyM : y ∣ M := Finset.dvd_prod_of_mem id hys
        exact ⟨cy, (hcr_M.of_dvd hyM).trans hay, hPy⟩

private theorem exists_quad_nonresidue {q : ℕ} [hq_fact : Fact q.Prime] (hq2 : q ≠ 2) :
    ∃ c : ℕ, Nat.Coprime c q ∧ legendreSym q (c : ℤ) = -1 := by
  have hq : q.Prime := hq_fact.out
  have hrc : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  rcases quadraticChar_exists_neg_one hrc with ⟨z, hz⟩
  have hz_eq : ((z.val : ℤ) : ZMod q) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hleg : legendreSym q (z.val : ℤ) = -1 := by
    rw [legendreSym, hz_eq, hz]
  have hndvd : ¬ q ∣ z.val := by
    intro hdvd
    have hz0 : z = 0 := by
      rw [← ZMod.natCast_zmod_val z]
      exact (ZMod.natCast_eq_zero_iff z.val q).mpr hdvd
    rw [hz0, quadraticChar_zero] at hz
    norm_num at hz
  exact ⟨z.val, (hq.coprime_iff_not_dvd.mpr hndvd).symm, hleg⟩

private theorem legendreSym_at_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = ZMod.χ₈ p := by
  have hrc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp
  have hq2 : quadraticChar (ZMod p) 2 = ZMod.χ₈ (Fintype.card (ZMod p)) :=
    MulChar.IsQuadratic.eq_of_eq_coe (quadraticChar_isQuadratic (ZMod p)) ZMod.isQuadratic_χ₈ hrc
      ((quadraticChar_eq_pow_of_char_ne_two' hrc 2).trans (FiniteField.two_pow_card hrc))
  have h2 : (2 : ZMod p) = ((2 : ℤ) : ZMod p) := by norm_cast
  rw [legendreSym, ← h2, hq2, ZMod.card p]

private theorem quadraticChar_card_card_aux {F F' : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field F'] [Fintype F'] [DecidableEq F']
    (hF : ringChar F ≠ 2) (hF' : ringChar F' ≠ 2) (h : ringChar F' ≠ ringChar F) :
    quadraticChar F (Fintype.card F') =
      quadraticChar F' (quadraticChar F (-1) * Fintype.card F) := by
  let χ := (quadraticChar F).ringHomComp (algebraMap ℤ F')
  have hχ₁ : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
    refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
    simpa only [MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg, Int.cast_one, χ] using
      Ring.neg_one_ne_one_of_char_ne_two hF'
  have hcard := Char.card_pow_card hχ₁ ((quadraticChar_isQuadratic F).comp _) h hF'
  rw [← quadraticChar_eq_pow_of_char_ne_two' hF'] at hcard
  exact (MulChar.IsQuadratic.eq_of_eq_coe (quadraticChar_isQuadratic F')
    (quadraticChar_isQuadratic F) hF' hcard).symm

private theorem legendreSym_qr_one_mod_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 1) (hq : q ≠ 2) : legendreSym q p = legendreSym p q := by
  have hp2_mod : p % 2 = 1 := by
    have hdiv : p % 2 = (p % 4) % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)).symm
    rw [hdiv, hp]
  have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hp2_mod; norm_num at hp2_mod
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  have hrc_p : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp_ne2
  have hrc_q : ringChar (ZMod q) ≠ 2 := (ZMod.ringChar_zmod_n q).substr hq
  have hrc_pq : ringChar (ZMod q) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n q, ZMod.ringChar_zmod_n p]
    exact hpq.symm
  have hcc := quadraticChar_card_card_aux hrc_p hrc_q hrc_pq
  rw [ZMod.card p, ZMod.card q] at hcc
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hrc_p, ZMod.card p, ZMod.χ₄_eq_neg_one_pow hp2_mod,
      ZMod.neg_one_pow_div_two_of_one_mod_four hp]
  rw [hneg1, Int.cast_one, one_mul] at hcc
  have hnc_p : ((p : ℤ) : ZMod q) = (p : ZMod q) := by norm_cast
  have hnc_q : ((q : ℤ) : ZMod p) = (q : ZMod p) := by norm_cast
  rw [legendreSym, legendreSym, hnc_p, hnc_q, hcc]

private theorem legendreSym_eq_of_modEq {q p c : ℕ} [Fact q.Prime]
    (hmod : p ≡ c [MOD q]) : legendreSym q (p : ℤ) = legendreSym q (c : ℤ) := by
  have hcast : ((p : ℤ) : ZMod q) = ((c : ℤ) : ZMod q) := by
    simp only [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff p c q).mpr hmod
  simp only [legendreSym, hcast]

private theorem mod_four_eq_one_of_mod_eight_eq_five {p : ℕ} (h : p % 8 = 5) : p % 4 = 1 := by
  have hdiv : p % 4 = (p % 8) % 4 := (Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8)).symm
  rw [hdiv, h]

private theorem mod_two_eq_one_of_mod_eight_eq_five {p : ℕ} (h : p % 8 = 5) : p % 2 = 1 := by
  have hdiv : p % 2 = (p % 8) % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)).symm
  rw [hdiv, h]

private theorem legendreSym_eq_mod_three (B p : ℕ) [Fact p.Prime]
    (h2 : legendreSym p (2 : ℤ) = -1)
    (hQ : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ B + 2 →
      legendreSym p (q : ℤ) = if q % 3 = 1 then 1 else -1) :
    ∀ m : ℕ, m ≤ B + 2 → m % 3 ≠ 0 →
      legendreSym p (m : ℤ) = if m % 3 = 1 then 1 else -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_le hm3
    have hm0 : m ≠ 0 := fun h => hm3 (by rw [h])
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, legendreSym.at_one]
      norm_num
    set q : ℕ := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hm1
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_le_m : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hq_dvd
    have hq_le : q ≤ B + 2 := le_trans hq_le_m hm_le
    set k : ℕ := m / q
    have hqk : q * k = m := Nat.mul_div_cancel' hq_dvd
    have hk_lt : k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hq_prime.one_lt
    have hk_le : k ≤ B + 2 := le_trans (le_of_lt hk_lt) hm_le
    have hq3 : q % 3 ≠ 0 := by
      intro hq0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq0
      have h3m : 3 ∣ m := dvd_trans h3q hq_dvd
      exact hm3 (Nat.mod_eq_zero_of_dvd h3m)
    have hk3 : k % 3 ≠ 0 := by
      intro hk0
      have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk0
      have h3m : 3 ∣ m := by
        rw [← hqk]
        exact dvd_mul_of_dvd_right h3k q
      exact hm3 (Nat.mod_eq_zero_of_dvd h3m)
    have hleg_q : legendreSym p (q : ℤ) = if q % 3 = 1 then 1 else -1 := by
      by_cases hq2 : q = 2
      · rw [hq2]
        simpa using h2
      have hq3_ne : q ≠ 3 := fun h => hq3 (by rw [h])
      have hq4_ne : q ≠ 4 := fun h => by
        rw [h] at hq_prime
        have h4 : ¬ Nat.Prime (2 * 2) := Nat.not_prime_mul (by norm_num) (by norm_num)
        exact h4 hq_prime
      have hq_ge5 : 5 ≤ q := by
        have hq_ge2 : 2 ≤ q := hq_prime.two_le
        have hq_ge3 : 3 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne hq_ge2 (Ne.symm hq2))
        have hq_ge4 : 4 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne hq_ge3 (Ne.symm hq3_ne))
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hq_ge4 (Ne.symm hq4_ne))
      exact hQ q hq_prime hq_ge5 hq_le
    have hleg_k : legendreSym p (k : ℤ) = if k % 3 = 1 then 1 else -1 :=
      ih k hk_lt hk_le hk3
    have hmul : legendreSym p (m : ℤ) = legendreSym p (q : ℤ) * legendreSym p (k : ℤ) := by
      rw [← hqk, Nat.cast_mul, legendreSym.mul]
    rw [hmul, hleg_q, hleg_k]
    have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by
      have hlt : q % 3 < 3 := Nat.mod_lt q (by norm_num)
      rcases Nat.lt_succ_iff.mp hlt with hle2
      rcases eq_or_lt_of_le hle2 with h2eq | hlt2
      · right; exact h2eq
      · have hle1 : q % 3 ≤ 1 := Nat.lt_succ_iff.mp hlt2
        rcases eq_or_lt_of_le hle1 with h1eq | hlt1
        · left; exact h1eq
        · exact False.elim (hq3 (Nat.lt_one_iff.mp hlt1))
    have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by
      have hlt : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      rcases Nat.lt_succ_iff.mp hlt with hle2
      rcases eq_or_lt_of_le hle2 with h2eq | hlt2
      · right; exact h2eq
      · have hle1 : k % 3 ≤ 1 := Nat.lt_succ_iff.mp hlt2
        rcases eq_or_lt_of_le hle1 with h1eq | hlt1
        · left; exact h1eq
        · exact False.elim (hk3 (Nat.lt_one_iff.mp hlt1))
    have hm_mod : m % 3 = ((q % 3) * (k % 3)) % 3 := by
      rw [← hqk, Nat.mul_mod]
    rcases hq_mod with hq1 | hq2 <;> rcases hk_mod with hk1 | hk2
    · rw [hq1, hk1] at hm_mod
      rw [hq1, hk1, hm_mod]
      norm_num
    · rw [hq1, hk2] at hm_mod
      rw [hq1, hk2, hm_mod]
      norm_num
    · rw [hq2, hk1] at hm_mod
      rw [hq2, hk1, hm_mod]
      norm_num
    · rw [hq2, hk2] at hm_mod
      rw [hq2, hk2, hm_mod]
      norm_num

private theorem exists_prime_ge_with_r_two_three_ge (B M : ℕ) :
    ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (B : ℕ∞) ≤ r 2 3 p := by
  let Q : Finset ℕ := (Finset.Icc 5 (B + 2)).filter Nat.Prime
  let S : Finset ℕ := insert 8 Q
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ 5 ≤ q ∧ q ≤ B + 2 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hIcc, hp⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h5, hB⟩
    exact ⟨hp, h5, hB⟩
  have h8_not_Q : 8 ∉ Q := by
    intro h8
    have hp8 : Nat.Prime 8 := (hQ_props 8 h8).1
    have h8np : ¬ Nat.Prime (2 * 4) := Nat.not_prime_mul (by norm_num) (by norm_num)
    exact h8np hp8
  have hcop_8_q : ∀ q ∈ Q, Nat.Coprime 8 q := by
    intro q hq
    have hp : q.Prime := (hQ_props q hq).1
    have hq_ge5 : 5 ≤ q := (hQ_props q hq).2.1
    have hq_ne2 : q ≠ 2 := fun h => by rw [h] at hq_ge5; norm_num at hq_ge5
    have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hp).mpr hq_ne2.symm
    have h8eq : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8eq]
    exact h2q.pow_left 3
  have hcop_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxQ <;>
    rcases Finset.mem_insert.mp hy with rfl | hyQ
    · exact False.elim (hxy rfl)
    · exact hcop_8_q y hyQ
    · exact (hcop_8_q x hxQ).symm
    · exact (Nat.coprime_primes (hQ_props x hxQ).1 (hQ_props y hyQ).1).mpr hxy
  let P : ℕ → ℕ → Prop := fun x c =>
    if x = 8 then c = 5
    else if x % 3 = 1 then c = 1
    else ∀ (hx : x.Prime), @legendreSym x ⟨hx⟩ (c : ℤ) = -1
  have hP_S : ∀ x ∈ S, ∃ c : ℕ, Nat.Coprime c x ∧ P x c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · refine ⟨5, by norm_num, ?_⟩
      simp only [P, ↓reduceIte]
    · have hp : x.Prime := (hQ_props x hxQ).1
      have hge5 : 5 ≤ x := (hQ_props x hxQ).2.1
      have hne8 : x ≠ 8 := fun h => h8_not_Q (h ▸ hxQ)
      have hne2 : x ≠ 2 := fun h => by rw [h] at hge5; norm_num at hge5
      by_cases hx3 : x % 3 = 1
      · refine ⟨1, Nat.coprime_one_left x, ?_⟩
        simp only [P, ite_eq_right hne8, hx3, ↓reduceIte]
      · have : Fact x.Prime := ⟨hp⟩
        rcases exists_quad_nonresidue hne2 with ⟨c, hc_cop, hc_leg⟩
        refine ⟨c, hc_cop, ?_⟩
        simp only [P, ite_eq_right hne8, ite_eq_right hx3]
        intro _
        exact hc_leg
  rcases exists_modEq_finset S P hcop_S hP_S with ⟨a, ha_cop, ha_mod⟩
  set D : ℕ := ∏ x ∈ S, x
  have hD_pos : 0 < D := by
    refine Finset.prod_pos fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · norm_num
    · exact (hQ_props x hxQ).1.pos
  rcases Nat.forall_exists_prime_gt_and_modEq M (Nat.ne_of_gt hD_pos) ha_cop with
    ⟨p, hp_gt, hp_prime, hp_mod_D⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_mod8 : p % 8 = 5 := by
    rcases ha_mod 8 (Finset.mem_insert_self 8 Q) with ⟨c, hac, hPc⟩
    simp only [P, ↓reduceIte] at hPc
    subst hPc
    have h8D : 8 ∣ D := Finset.dvd_prod_of_mem id (Finset.mem_insert_self 8 Q)
    have hmod8 : p ≡ 5 [MOD 8] := (hp_mod_D.of_dvd h8D).trans hac
    rw [Nat.ModEq] at hmod8
    simpa using hmod8
  have hp_mod4 : p % 4 = 1 := mod_four_eq_one_of_mod_eight_eq_five hp_mod8
  have hp_mod2 : p % 2 = 1 := mod_two_eq_one_of_mod_eight_eq_five hp_mod8
  have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hp_mod2; norm_num at hp_mod2
  have hleg2 : legendreSym p (2 : ℤ) = -1 := by
    rw [legendreSym_at_two hp_ne2, ZMod.χ₈_nat_eq_if_mod_eight, hp_mod2, hp_mod8]
    norm_num
  have hlegQ : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ B + 2 →
      legendreSym p (q : ℤ) = if q % 3 = 1 then 1 else -1 := by
    intro q hqp hq5 hqB
    have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, hqB⟩, hqp⟩
    have hqS : q ∈ S := Finset.mem_insert_of_mem hqQ
    have hq_ne8 : q ≠ 8 := fun h => h8_not_Q (h ▸ hqQ)
    have hq_ne2 : q ≠ 2 := fun h => by rw [h] at hq5; norm_num at hq5
    have : Fact q.Prime := ⟨hqp⟩
    rcases ha_mod q hqS with ⟨c, hac, hPc⟩
    have hqD : q ∣ D := Finset.dvd_prod_of_mem id hqS
    have hp_mod_q : p ≡ c [MOD q] := (hp_mod_D.of_dvd hqD).trans hac
    have hqr : legendreSym p (q : ℤ) = legendreSym q (c : ℤ) := by
      rw [← legendreSym_qr_one_mod_four hp_mod4 hq_ne2]
      exact legendreSym_eq_of_modEq hp_mod_q
    rw [hqr]
    by_cases hq3 : q % 3 = 1
    · simp only [P, ite_eq_right hq_ne8, hq3, ↓reduceIte] at hPc ⊢
      subst hPc
      simp only [Nat.cast_one, legendreSym.at_one]
    · simp only [P, ite_eq_right hq_ne8, ite_eq_right hq3] at hPc ⊢
      exact hPc hqp
  have hleg_all : ∀ m : ℕ, m ≤ B + 2 → m % 3 ≠ 0 →
      legendreSym p (m : ℤ) = if m % 3 = 1 then 1 else -1 :=
    legendreSym_eq_mod_three B p hleg2 hlegQ
  refine ⟨p, le_of_lt hp_gt, hp_prime, ?_⟩
  unfold r
  refine le_iInf₂ fun n hn => ?_
  by_contra hlt
  have hn_lt : n < B := by
    have hlt_coe : (n : ℕ∞) < (B : ℕ∞) := lt_of_not_ge hlt
    exact_mod_cast hlt_coe
  have hmod3_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hex_bad : ∃ i < 3, (n + i) ≤ B + 2 ∧ (n + i) % 3 = 2 := by
    rcases Nat.lt_succ_iff.mp hmod3_lt with hle2
    rcases eq_or_lt_of_le hle2 with h2eq | hlt2
    · refine ⟨0, by norm_num, by linarith, by simpa using h2eq⟩
    · have hle1 : n % 3 ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases eq_or_lt_of_le hle1 with h1eq | hlt1
      · refine ⟨1, by norm_num, by linarith, ?_⟩
        rw [Nat.add_mod, h1eq]
      · have h0eq : n % 3 = 0 := Nat.lt_one_iff.mp hlt1
        refine ⟨2, by norm_num, by linarith, ?_⟩
        rw [Nat.add_mod, h0eq]
  rcases hex_bad with ⟨i, hi3, hni_le, hni_mod⟩
  have hni_ne0 : (n + i) % 3 ≠ 0 := by rw [hni_mod]; norm_num
  have hleg_neg : legendreSym p ((n + i : ℕ) : ℤ) = -1 := by
    rw [hleg_all (n + i) hni_le hni_ne0, hni_mod]
    norm_num
  have hnot_sq : ¬ IsSquare ((n + i : ℕ) : ZMod p) :=
    (legendreSym.eq_neg_one_iff' p).mp hleg_neg
  rcases (hn.2 i hi3).2 with ⟨x, hx⟩
  exact hnot_sq ⟨x, by rw [← sq, hx]⟩

/-- Lehmer and Lehmer [LeLe62] proved $\Lambda(k, 3) = \infty$ for all even $k$. -/
theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → Λ k 3 = ⊤ := by
  intro k _ hk
  refine eq_top_iff.mpr ?_
  have hbound : ∀ B : ℕ, (B : ℕ∞) ≤ Λ k 3 := by
    intro B
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
    intro M
    rcases exists_prime_ge_with_r_two_three_ge B M with ⟨p, hMp, hp_prime, hBr⟩
    exact ⟨p, hMp, hp_prime, le_trans hBr (r_two_le_of_even hk)⟩
  cases hval : Λ k 3 with
  | top => exact le_rfl
  | coe N =>
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := by
      rw [← hval]
      exact hbound (N + 1)
    have hnat : N + 1 ≤ N := by exact_mod_cast hle
    exact False.elim (Nat.not_succ_le_self N hnat)

end Erdos436
