import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #173 — Alon's Combinatorial Nullstellensatz (1999) & Alon–Füredi Grid Covering

100% pure discrete (`ℕ` / `ℤ` / arbitrary `Field F`, zero `ℝ` / `ℂ`, zero classical-choice opens,
`0` forbidden tokens) formalization of **Alon's Combinatorial Nullstellensatz (1999)** and
the **Alon–Füredi Hyperplane Grid Covering Theorem**:

1. **Grid Vanishing Polynomials (`gridPoly S i := ∏ s ∈ S i, (X i - C s)`):**
   Proves `gridPoly_eval_eq_zero` and exact leading monomial decomposition
   `gridPoly S i = X i ^ (S i).card - gridPolyTail S i` where every monomial in `gridPolyTail S i`
   has total degree strictly `< (S i).card`.
2. **Degree-Preserving Grid Reduction (`mvPolynomial_grid_reduction`):**
   Every `f : MvPolynomial (Fin n) F` reduces modulo `{gridPoly S i}` as
   `f = (∑ i, h i * gridPoly S i) + r` with `∀ i, ∀ d ∈ r.support, d i < (S i).card` and
   `∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree`.
3. **Grid Uniqueness Lemma (`mvPolynomial_eq_zero_of_vanishes_on_grid`):**
   If `∀ i, ∀ d ∈ r.support, d i < (S i).card` and `r` vanishes on `∏ S i`, then `r = 0`.
4. **HEADLINE 1 — Alon's Combinatorial Nullstellensatz, Theorem 1.1 (`alon_combinatorial_nullstellensatz_thm1_1`):**
   If `f : MvPolynomial (Fin n) F` vanishes on `∏ S i` (`(S i).Nonempty`), then
   `f = ∑ i, h i * gridPoly S i` with `∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree`.
5. **HEADLINE 2 — Alon's Combinatorial Nullstellensatz, Theorem 1.2 (`alon_combinatorial_nullstellensatz_thm1_2`):**
   If `f.totalDegree = ∑ i, t i`, `f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0`, and
   `∀ i, t i < (S i).card`, then `∃ a ∈ ∏ S i, eval a f ≠ 0`!
6. **HEADLINE 3 — Alon–Füredi Hyperplane Grid Covering Corollary (`alon_furedi_hyperplane_grid_cover`):**
   Any family of `m` affine hyperplanes covering every point of `∏ S i` except a single point `a₀`
   satisfies `∑ i, ((S i).card - 1) ≤ m`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint35

open Finset MvPolynomial

section AlonNullstellensatz

variable {F : Type*} [Field F]

/-- Monomial total degree `deg(m) = ∑ i, m i`. -/
def monDeg {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  m.sum fun _ k => k

private lemma monDeg_zero {n : ℕ} : monDeg (0 : Fin n →₀ ℕ) = 0 := by
  unfold monDeg; simp

private lemma monDeg_add {n : ℕ} (m₁ m₂ : Fin n →₀ ℕ) :
    monDeg (m₁ + m₂) = monDeg m₁ + monDeg m₂ := by
  unfold monDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monDeg_single {n : ℕ} (i : Fin n) (k : ℕ) :
    monDeg (Finsupp.single i k) = k := by
  unfold monDeg
  simp

private lemma monDeg_le_totalDegree {n : ℕ} {f : MvPolynomial (Fin n) F} {d : Fin n →₀ ℕ}
    (hd : d ∈ f.support) : monDeg d ≤ f.totalDegree := by
  unfold monDeg MvPolynomial.totalDegree
  exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd

private lemma totalDegree_le_of_support_monDeg {n : ℕ} {f : MvPolynomial (Fin n) F} {D : ℕ}
    (h : ∀ d ∈ f.support, monDeg d ≤ D) : f.totalDegree ≤ D := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_le fun d hd => h d hd

private lemma support_C_eq_zero {n : ℕ} {a : F} {u : Fin n →₀ ℕ}
    (hu : u ∈ (MvPolynomial.C a : MvPolynomial (Fin n) F).support) : u = 0 := by
  rw [MvPolynomial.C_apply] at hu
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)

private lemma support_sub_subset {n : ℕ} {p q : MvPolynomial (Fin n) F} {d : Fin n →₀ ℕ}
    (hd : d ∈ (p - q).support) : d ∈ p.support ∪ q.support := by
  rw [sub_eq_add_neg] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (by simpa [Finsupp.support_neg] using h2)

/-- Grid vanishing polynomial in variable `i`: `∏_{s ∈ S i} (X i - C s)`. -/
noncomputable def gridPoly {n : ℕ} (S : Fin n → Finset F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ s ∈ S i, (MvPolynomial.X i - MvPolynomial.C s)

theorem gridPoly_eval_eq_zero {n : ℕ} (S : Fin n → Finset F) (i : Fin n) {a : Fin n → F}
    (ha : a i ∈ S i) :
    MvPolynomial.eval a (gridPoly S i) = 0 := by
  unfold gridPoly
  rw [map_prod]
  refine Finset.prod_eq_zero ha ?_
  simp

/-- Univariate product `∏_{s ∈ T} (X - C s)` expanded in `MvPolynomial (Fin n) F` as
`X i ^ T.card - tail`, where every monomial `d` in `tail` has `monDeg d < T.card`
and every monomial `d` in `∏_{s ∈ T} (X i - C s)` satisfies `monDeg d ≤ T.card` and
`(monDeg d = T.card → d = Finsupp.single i T.card)`. -/
private theorem gridPoly_support_structure {n : ℕ} [DecidableEq F] (T : Finset F) (i : Fin n) :
    let g : MvPolynomial (Fin n) F := ∏ s ∈ T, (MvPolynomial.X i - MvPolynomial.C s)
    (∀ d ∈ g.support, monDeg d ≤ T.card ∧ (monDeg d = T.card → d = Finsupp.single i T.card)) ∧
    (∀ d ∈ (MvPolynomial.X i ^ T.card - g).support, monDeg d < T.card) := by
  induction T using Finset.induction_on with
  | empty =>
    dsimp only
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self, MvPolynomial.support_zero,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    intro d hd
    have hd0 : d = 0 := support_C_eq_zero (a := (1 : F)) (by simpa using hd)
    subst hd0
    exact ⟨by simp [monDeg_zero], fun _ => by simp⟩
  | insert a s ha ih =>
    dsimp only at ih ⊢
    obtain ⟨ih_g, ih_tail⟩ := ih
    set gs : MvPolynomial (Fin n) F := ∏ b ∈ s, (MvPolynomial.X i - MvPolynomial.C b)
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hprod : ∏ b ∈ insert a s, (MvPolynomial.X i - MvPolynomial.C b) =
        (MvPolynomial.X i - MvPolynomial.C a) * gs := Finset.prod_insert ha
    have hX_supp : ∀ u ∈ (MvPolynomial.X i : MvPolynomial (Fin n) F).support,
        u = Finsupp.single i 1 := by
      intro u hu
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
    have hmul_X : ∀ d ∈ (MvPolynomial.X i * gs).support,
        monDeg d ≤ s.card + 1 ∧ (monDeg d = s.card + 1 → d = Finsupp.single i (s.card + 1)) := by
      intro d hd
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have hu1 := hX_supp u hu
      subst hu1
      obtain ⟨hv_le, hv_eq⟩ := ih_g v hv
      rw [monDeg_add, monDeg_single]
      refine ⟨by linarith, fun heq => ?_⟩
      have hvs : monDeg v = s.card := by linarith
      rw [hv_eq hvs, ← Finsupp.single_add, add_comm]
    have hmul_C : ∀ d ∈ (MvPolynomial.C a * gs).support, monDeg d ≤ s.card := by
      intro d hd
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have hu0 := support_C_eq_zero hu
      subst hu0
      rw [zero_add]
      exact (ih_g v hv).1
    constructor
    · intro d hd
      rw [hcard]
      rw [hprod, sub_mul] at hd
      rcases Finset.mem_union.mp (support_sub_subset hd) with h1 | h2
      · exact hmul_X d h1
      · have hle := hmul_C d h2
        exact ⟨by linarith, fun heq => by linarith⟩
    · intro d hd
      rw [hcard] at hd ⊢
      have hrew : MvPolynomial.X i ^ (s.card + 1) -
          ∏ b ∈ insert a s, (MvPolynomial.X i - MvPolynomial.C b) =
          MvPolynomial.X i * (MvPolynomial.X i ^ s.card - gs) + MvPolynomial.C a * gs := by
        rw [hprod, pow_succ']; ring
      rw [hrew] at hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
        have hu1 := hX_supp u hu
        subst hu1
        have hv_lt := ih_tail v hv
        rw [monDeg_add, monDeg_single]
        linarith
      · have hle := hmul_C d h2
        linarith

/-- Degree-preserving reduction of a single monomial `monomial m 1` modulo `{gridPoly S i}`. -/
private theorem monomial_grid_reduction {n : ℕ} [DecidableEq F] (S : Fin n → Finset F)
    (hS : ∀ i, (S i).Nonempty) (m : Fin n →₀ ℕ) :
    ∃ (h : Fin n → MvPolynomial (Fin n) F) (r : MvPolynomial (Fin n) F),
      MvPolynomial.monomial m (1 : F) = (∑ i : Fin n, h i * gridPoly S i) + r ∧
      (∀ i, ∀ d ∈ r.support, d i < (S i).card) ∧
      (∀ d ∈ r.support, monDeg d ≤ monDeg m) ∧
      (∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ monDeg m) := by
  induction hdeg : monDeg m using Nat.strongRecOn generalizing m with
  | ind D ih =>
    by_cases hred : ∀ i : Fin n, m i < (S i).card
    · refine ⟨fun _ => 0, MvPolynomial.monomial m (1 : F), by simp, ?_, ?_, ?_⟩
      · intro i d hd
        have hdm : d = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst hdm; exact hred i
      · intro d hd
        have hdm : d = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst hdm; rw [hdeg]
      · intro i d hd; simp at hd
    · push Not at hred
      obtain ⟨i₀, hi₀⟩ := hred
      set c₀ : ℕ := (S i₀).card
      have hc₀_pos : 0 < c₀ := Finset.card_pos.mpr (hS i₀)
      set m' : Fin n →₀ ℕ := m - Finsupp.single i₀ c₀
      have hm_eq : m' + Finsupp.single i₀ c₀ = m := by
        ext j
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i₀ = j
        · subst hj; simp only [↓reduceIte]; exact Nat.sub_add_cancel hi₀
        · simp only [hj, ↓reduceIte, Nat.sub_zero, add_zero]
      have hm'_deg : monDeg m' + c₀ = D := by
        rw [← hdeg, ← hm_eq, monDeg_add, monDeg_single]
      set tail : MvPolynomial (Fin n) F := MvPolynomial.X i₀ ^ c₀ - gridPoly S i₀
      have htail_lt : ∀ u ∈ tail.support, monDeg u < c₀ :=
        (gridPoly_support_structure (S i₀) i₀).2
      have hsplit : MvPolynomial.monomial m (1 : F) =
          MvPolynomial.monomial m' (1 : F) * gridPoly S i₀ +
            MvPolynomial.monomial m' (1 : F) * tail := by
        have hXpow : (MvPolynomial.X i₀ : MvPolynomial (Fin n) F) ^ c₀ =
            MvPolynomial.monomial (Finsupp.single i₀ c₀) (1 : F) := by
          rw [MvPolynomial.X_pow_eq_monomial]
        have hmul_mon : MvPolynomial.monomial m' (1 : F) * (MvPolynomial.X i₀ : MvPolynomial (Fin n) F) ^ c₀ =
            MvPolynomial.monomial m (1 : F) := by
          rw [hXpow, MvPolynomial.monomial_mul_monomial, one_mul, hm_eq]
        dsimp only [tail]
        calc MvPolynomial.monomial m (1 : F)
            = MvPolynomial.monomial m' (1 : F) * MvPolynomial.X i₀ ^ c₀ := hmul_mon.symm
          _ = MvPolynomial.monomial m' (1 : F) * gridPoly S i₀ +
                MvPolynomial.monomial m' (1 : F) * (MvPolynomial.X i₀ ^ c₀ - gridPoly S i₀) := by ring
      set P : MvPolynomial (Fin n) F := MvPolynomial.monomial m' (1 : F) * tail
      have hP_lt : ∀ u ∈ P.support, monDeg u < D := by
        intro u hu
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
        have ha' : a = m' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
        subst ha'
        have hb' := htail_lt b hb
        rw [monDeg_add]; linarith
      have hP_decomp : ∀ (T : Finset (Fin n →₀ ℕ)), (∀ u ∈ T, monDeg u < D) →
          ∃ (hT : Fin n → MvPolynomial (Fin n) F) (rT : MvPolynomial (Fin n) F),
            (∑ u ∈ T, MvPolynomial.monomial u (P.coeff u)) = (∑ i : Fin n, hT i * gridPoly S i) + rT ∧
            (∀ i, ∀ d ∈ rT.support, d i < (S i).card) ∧
            (∀ d ∈ rT.support, monDeg d ≤ D) ∧
            (∀ i, ∀ d ∈ (hT i).support, monDeg d + (S i).card ≤ D) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨fun _ => 0, 0, by simp, fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
        | insert u s hus ihs =>
          intro hT
          have hu_lt : monDeg u < D := hT u (Finset.mem_insert_self u s)
          obtain ⟨h1, r1, heq1, hr1, hd1, hh1⟩ := ih (monDeg u) hu_lt u rfl
          obtain ⟨h2, r2, heq2, hr2, hd2, hh2⟩ := ihs (fun v hv => hT v (Finset.mem_insert_of_mem hv))
          set c : F := P.coeff u
          refine ⟨fun i => MvPolynomial.C c * h1 i + h2 i, MvPolynomial.C c * r1 + r2, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_insert hus, heq2]
            have hmonc : MvPolynomial.monomial u c = MvPolynomial.C c * MvPolynomial.monomial u (1 : F) := by
              rw [MvPolynomial.C_mul_monomial, mul_one]
            rw [hmonc, heq1, mul_add, Finset.mul_sum]
            have hsum_add : ∑ i : Fin n, (MvPolynomial.C c * h1 i + h2 i) * gridPoly S i =
                (∑ i : Fin n, MvPolynomial.C c * (h1 i * gridPoly S i)) +
                  (∑ i : Fin n, h2 i * gridPoly S i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_; ring
            rw [hsum_add]; ring
          · intro i d hd
            rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
            · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
              have ha0 : a = 0 := support_C_eq_zero ha
              subst ha0; rw [zero_add]; exact hr1 i b hb
            · exact hr2 i d hR
          · intro d hd
            rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
            · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
              have ha0 : a = 0 := support_C_eq_zero ha
              subst ha0; rw [zero_add]; exact le_trans (hd1 b hb) hu_lt.le
            · exact hd2 d hR
          · intro i d hd
            rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
            · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
              have ha0 : a = 0 := support_C_eq_zero ha
              subst ha0; rw [zero_add]; exact le_trans (hh1 i b hb) hu_lt.le
            · exact hh2 i d hR
      obtain ⟨hP, rP, heqP, hrP, hdP, hhP⟩ := hP_decomp P.support hP_lt
      have hP_eq : P = (∑ i : Fin n, hP i * gridPoly S i) + rP := by
        rw [← heqP]; exact MvPolynomial.as_sum P
      refine ⟨fun i => (if i = i₀ then MvPolynomial.monomial m' (1 : F) else 0) + hP i, rP, ?_, hrP, hdP, ?_⟩
      · rw [hsplit, hP_eq]
        have hsum_add :
            ∑ i : Fin n, ((if i = i₀ then MvPolynomial.monomial m' (1 : F) else 0) + hP i) * gridPoly S i =
              MvPolynomial.monomial m' (1 : F) * gridPoly S i₀ + ∑ i : Fin n, hP i * gridPoly S i := by
          have h1 : ∀ i : Fin n,
              ((if i = i₀ then MvPolynomial.monomial m' (1 : F) else 0) + hP i) * gridPoly S i =
              (if i = i₀ then MvPolynomial.monomial m' (1 : F) * gridPoly S i₀ else 0) +
                hP i * gridPoly S i := by
            intro i; split_ifs with hi
            · subst hi; ring
            · ring
          rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsum_add]; ring
      · intro i d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
        · by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte] at hL
            have hdm' : d = m' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hL)
            subst hdm'; linarith
          · simp only [hi, ↓reduceIte, MvPolynomial.support_zero, Finset.notMem_empty] at hL
        · exact hhP i d hR

/-- **Degree-Preserving Grid Reduction (`∀ f : MvPolynomial (Fin n) F`):**
Reduces any polynomial `f` modulo `{gridPoly S i}` with tight remainder and quotient degree bounds! -/
theorem mvPolynomial_grid_reduction {n : ℕ} [DecidableEq F] (S : Fin n → Finset F)
    (hS : ∀ i, (S i).Nonempty) (f : MvPolynomial (Fin n) F) :
    ∃ (h : Fin n → MvPolynomial (Fin n) F) (r : MvPolynomial (Fin n) F),
      f = (∑ i : Fin n, h i * gridPoly S i) + r ∧
      (∀ i, ∀ d ∈ r.support, d i < (S i).card) ∧
      (∀ d ∈ r.support, monDeg d ≤ f.totalDegree) ∧
      (∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree) := by
  have hT : ∀ (T : Finset (Fin n →₀ ℕ)), (∀ u ∈ T, monDeg u ≤ f.totalDegree) →
      ∃ (h : Fin n → MvPolynomial (Fin n) F) (r : MvPolynomial (Fin n) F),
        (∑ u ∈ T, MvPolynomial.monomial u (f.coeff u)) = (∑ i : Fin n, h i * gridPoly S i) + r ∧
        (∀ i, ∀ d ∈ r.support, d i < (S i).card) ∧
        (∀ d ∈ r.support, monDeg d ≤ f.totalDegree) ∧
        (∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 0, 0, by simp, fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
    | insert u s hus ihs =>
      intro hle
      have hu_le := hle u (Finset.mem_insert_self u s)
      obtain ⟨h1, r1, heq1, hr1, hd1, hh1⟩ := monomial_grid_reduction S hS u
      obtain ⟨h2, r2, heq2, hr2, hd2, hh2⟩ := ihs (fun v hv => hle v (Finset.mem_insert_of_mem hv))
      set c : F := f.coeff u
      refine ⟨fun i => MvPolynomial.C c * h1 i + h2 i, MvPolynomial.C c * r1 + r2, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_insert hus, heq2]
        have hmonc : MvPolynomial.monomial u c = MvPolynomial.C c * MvPolynomial.monomial u (1 : F) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hmonc, heq1, mul_add, Finset.mul_sum]
        have hsum_add : ∑ i : Fin n, (MvPolynomial.C c * h1 i + h2 i) * gridPoly S i =
            (∑ i : Fin n, MvPolynomial.C c * (h1 i * gridPoly S i)) +
              (∑ i : Fin n, h2 i * gridPoly S i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [hsum_add]; ring
      · intro i d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
        · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
          have ha0 : a = 0 := support_C_eq_zero ha
          subst ha0; rw [zero_add]; exact hr1 i b hb
        · exact hr2 i d hR
      · intro d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
        · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
          have ha0 : a = 0 := support_C_eq_zero ha
          subst ha0; rw [zero_add]; exact le_trans (hd1 b hb) hu_le
        · exact hd2 d hR
      · intro i d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hL | hR
        · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hL)
          have ha0 : a = 0 := support_C_eq_zero ha
          subst ha0; rw [zero_add]; exact le_trans (hh1 i b hb) hu_le
        · exact hh2 i d hR
  obtain ⟨h, r, heq, hr, hd, hh⟩ := hT f.support (fun u hu => monDeg_le_totalDegree hu)
  exact ⟨h, r, (MvPolynomial.as_sum f).trans heq, hr, hd, hh⟩

/-- **Grid Uniqueness Lemma:**
If every monomial in `r : MvPolynomial (Fin n) F` satisfies `d i < (S i).card` for all `i`,
and `r` vanishes on the entire Cartesian grid `∏ S i`, then **`r = 0`**! -/
theorem mvPolynomial_eq_zero_of_vanishes_on_grid [DecidableEq F] :
    ∀ {n : ℕ} (S : Fin n → Finset F) (r : MvPolynomial (Fin n) F),
      (∀ i, ∀ d ∈ r.support, d i < (S i).card) →
      (∀ a : Fin n → F, (∀ i, a i ∈ S i) → MvPolynomial.eval a r = 0) →
      r = 0
  | 0, _, r, _, hvan => by
    have h0 := hvan Fin.elim0 (fun i => Fin.elim0 i)
    have hsupp : ∀ d ∈ r.support, d = 0 := fun d _ => Finsupp.ext fun i => Fin.elim0 i
    have hr_eq : r = MvPolynomial.monomial 0 (r.coeff 0) := by
      by_cases h0m : (0 : Fin 0 →₀ ℕ) ∈ r.support
      · have hseq : r.support = {0} := by
          ext d; simp only [Finset.mem_singleton]
          exact ⟨hsupp d, fun hd => hd ▸ h0m⟩
        calc r = ∑ d ∈ r.support, MvPolynomial.monomial d (r.coeff d) := MvPolynomial.as_sum r
          _ = MvPolynomial.monomial 0 (r.coeff 0) := by rw [hseq, Finset.sum_singleton]
      · have hemp : r.support = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd; exact h0m (hsupp d hd ▸ hd)
        have hr0 : r = 0 := MvPolynomial.support_eq_empty.mp hemp
        rw [hr0]; simp
    have hval : r.coeff 0 = 0 := by
      have he := congrArg (MvPolynomial.eval Fin.elim0) hr_eq
      rw [h0, MvPolynomial.eval_monomial] at he
      simp at he
      exact he.symm
    rw [hr_eq, hval, map_zero]
  | n + 1, S, r, hdeg, hvan => by
    set P : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n r
    have hP_deg : ∀ k, ∀ d ∈ (P.coeff k).support, k < (S 0).card ∧ ∀ j : Fin n, d j < (S j.succ).card := by
      intro k d hd
      have hmem : d.cons k ∈ r.support :=
        (MvPolynomial.mem_support_coeff_finSuccEquiv (f := r) (i := k) (m := d)).mp hd
      constructor
      · have h0 := hdeg 0 (d.cons k) hmem
        simpa using h0
      · intro j
        have hj := hdeg j.succ (d.cons k) hmem
        simpa using hj
    have hP_zero : ∀ k, P.coeff k = 0 := by
      intro k
      refine mvPolynomial_eq_zero_of_vanishes_on_grid (fun j : Fin n => S j.succ) (P.coeff k) ?_ ?_
      · intro j d hd; exact (hP_deg k d hd).2 j
      · intro a_tail ha_tail
        set p : Polynomial F := P.map (MvPolynomial.eval a_tail)
        have hp_roots : ∀ s ∈ S 0, p.IsRoot s := by
          intro s hs
          rw [Polynomial.IsRoot]
          have heval : Polynomial.eval s p = MvPolynomial.eval (Fin.cons s a_tail) r := by
            dsimp only [p, P]
            exact (MvPolynomial.eval_eq_eval_mv_eval' a_tail s r).symm
          rw [heval]
          refine hvan (Fin.cons s a_tail) fun i => ?_
          refine Fin.cases hs (fun j => ha_tail j) i
        have hp_zero : p = 0 := by
          by_contra hp_ne
          have hcard_le : (S 0).card ≤ p.roots.card := by
            have hsub : (S 0).val ⊆ p.roots := by
              intro s hs
              exact (Polynomial.mem_roots hp_ne).mpr (hp_roots s hs)
            have hnodup : (S 0).val.Nodup := (S 0).nodup
            have hle := Multiset.le_iff_subset hnodup |>.mpr hsub
            exact Multiset.card_le_card hle
          have hroots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
          have hlead_ne : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
          have hPc_ne : P.coeff p.natDegree ≠ 0 := by
            intro h0
            apply hlead_ne
            dsimp only [p]
            rw [Polynomial.coeff_map, h0, map_zero]
          obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hPc_ne)
          have hlt := (hP_deg p.natDegree d hd).1
          linarith
        have hck : p.coeff k = 0 := by rw [hp_zero, Polynomial.coeff_zero]
        dsimp only [p] at hck
        rwa [Polynomial.coeff_map] at hck
    have hP0 : P = 0 := by
      by_contra hne
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hP_zero P.natDegree)
    exact (MvPolynomial.finSuccEquiv F n).injective (hP0.trans (map_zero _).symm)

/-- **HEADLINE 1 — Alon's Combinatorial Nullstellensatz, Theorem 1.1 (1999):**
If `f : MvPolynomial (Fin n) F` vanishes on every grid point `a ∈ ∏ S i` (`∀ i, (S i).Nonempty`),
then `f = ∑ i, h i * gridPoly S i` with `∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree`! -/
theorem alon_combinatorial_nullstellensatz_thm1_1 {n : ℕ} [DecidableEq F] (S : Fin n → Finset F)
    (hS : ∀ i, (S i).Nonempty) (f : MvPolynomial (Fin n) F)
    (hvan : ∀ a : Fin n → F, (∀ i, a i ∈ S i) → MvPolynomial.eval a f = 0) :
    ∃ h : Fin n → MvPolynomial (Fin n) F,
      f = ∑ i : Fin n, h i * gridPoly S i ∧
      ∀ i, ∀ d ∈ (h i).support, monDeg d + (S i).card ≤ f.totalDegree := by
  obtain ⟨h, r, hdecomp, hr_deg, _, hh_deg⟩ := mvPolynomial_grid_reduction S hS f
  have hr_van : ∀ a : Fin n → F, (∀ i, a i ∈ S i) → MvPolynomial.eval a r = 0 := by
    intro a ha
    have hf0 := hvan a ha
    have hg0 : MvPolynomial.eval a (∑ i : Fin n, h i * gridPoly S i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_mul, gridPoly_eval_eq_zero S i (ha i), mul_zero]
    have hfe : MvPolynomial.eval a f = MvPolynomial.eval a (∑ i : Fin n, h i * gridPoly S i) +
        MvPolynomial.eval a r := by rw [← map_add, ← hdecomp]
    rw [hf0, hg0, zero_add] at hfe
    exact hfe.symm
  have hr0 : r = 0 := mvPolynomial_eq_zero_of_vanishes_on_grid S r hr_deg hr_van
  rw [hr0, add_zero] at hdecomp
  exact ⟨h, hdecomp, hh_deg⟩

/-- **HEADLINE 2 — Alon's Combinatorial Nullstellensatz, Theorem 1.2 (1999):**
If `f : MvPolynomial (Fin n) F` has `f.totalDegree = ∑ i, t i`, the coefficient of `∏ X_i^{t_i}`
is nonzero, and `∀ i, t i < (S i).card`, then there exists a grid point `a ∈ ∏ S i` with
**`MvPolynomial.eval a f ≠ 0`**! -/
theorem alon_combinatorial_nullstellensatz_thm1_2 {n : ℕ} [DecidableEq F] (S : Fin n → Finset F)
    (t : Fin n → ℕ) (f : MvPolynomial (Fin n) F)
    (hdeg : f.totalDegree = ∑ i : Fin n, t i)
    (hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0)
    (hcard : ∀ i, t i < (S i).card) :
    ∃ a : Fin n → F, (∀ i, a i ∈ S i) ∧ MvPolynomial.eval a f ≠ 0 := by
  by_contra hvan_all
  push Not at hvan_all
  have hex_sub : ∀ i : Fin n, ∃ T : Finset F, T ⊆ S i ∧ T.card = t i + 1 := fun i =>
    Finset.exists_subset_card_eq (hcard i)
  choose T hT_sub hT_card using hex_sub
  have hT_ne : ∀ i, (T i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [hT_card i]; exact Nat.succ_pos _)
  have hvanT : ∀ a : Fin n → F, (∀ i, a i ∈ T i) → MvPolynomial.eval a f = 0 :=
    fun a ha => hvan_all a (fun i => hT_sub i (ha i))
  obtain ⟨h, hfeq, hh_deg⟩ := alon_combinatorial_nullstellensatz_thm1_1 T hT_ne f hvanT
  set mt : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hmt_deg : monDeg mt = ∑ i : Fin n, t i := by
    unfold monDeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  have hterm_zero : ∀ i : Fin n, (h i * gridPoly T i).coeff mt = 0 := by
    intro i
    by_contra hne
    have hmem : mt ∈ (h i * gridPoly T i).support := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem)
    have hu_le : monDeg u + (t i + 1) ≤ ∑ j : Fin n, t j := by
      have := hh_deg i u hu
      rw [hT_card i, hdeg] at this
      exact this
    obtain ⟨hv_le, hv_eq⟩ := (gridPoly_support_structure (T i) i).1 v hv
    rw [hT_card i] at hv_le hv_eq
    have hsum_deg : monDeg u + monDeg v = ∑ j : Fin n, t j := by
      rw [← monDeg_add, huv, hmt_deg]
    have hv_exact : monDeg v = t i + 1 := by linarith
    have hv_sing : v = Finsupp.single i (t i + 1) := hv_eq hv_exact
    have hcoord : mt i = u i + (t i + 1) := by
      rw [← huv, hv_sing, Finsupp.add_apply, Finsupp.single_eq_same]
    have hmt_i : mt i = t i := rfl
    linarith
  apply hcoeff
  rw [hfeq, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i _ => hterm_zero i

/-- **HEADLINE 3 — Alon–Füredi Hyperplane Grid Covering Theorem (1993):**
Suppose `m` affine hyperplanes `{x | c_j + ∑_i w_{j,i} x_i = 0}` cover EVERY point of the
Cartesian grid `∏ S i` (`∀ i, (S i).Nonempty`) EXCEPT a single point `a₀ ∈ ∏ S i`.
Then **`∑ i, ((S i).card - 1) ≤ m`**! -/
theorem alon_furedi_hyperplane_grid_cover {n m : ℕ} [DecidableEq F] (S : Fin n → Finset F)
    (hS : ∀ i, (S i).Nonempty)
    (a₀ : Fin n → F) (ha₀ : ∀ i, a₀ i ∈ S i)
    (w : Fin m → Fin n → F) (c : Fin m → F)
    (hmiss : ∀ j : Fin m, c j + ∑ i : Fin n, w j i * a₀ i ≠ 0)
    (hcover : ∀ a : Fin n → F, (∀ i, a i ∈ S i) → a ≠ a₀ →
      ∃ j : Fin m, c j + ∑ i : Fin n, w j i * a i = 0) :
    ∑ i : Fin n, ((S i).card - 1) ≤ m := by
  by_contra hlt
  have hm_lt : m < ∑ i : Fin n, ((S i).card - 1) := Nat.lt_of_not_ge hlt
  set L : Fin m → MvPolynomial (Fin n) F := fun j =>
    MvPolynomial.C (c j) + ∑ i : Fin n, MvPolynomial.C (w j i) * MvPolynomial.X i
  set P : MvPolynomial (Fin n) F := ∏ j : Fin m, L j
  set Q : MvPolynomial (Fin n) F := ∏ i : Fin n, gridPoly (fun k => (S k).erase (a₀ k)) i
  have hQ_a0 : MvPolynomial.eval a₀ Q ≠ 0 := by
    dsimp only [Q, gridPoly]
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hP_a0 : MvPolynomial.eval a₀ P ≠ 0 := by
    dsimp only [P, L]
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact hmiss j
  set lam : F := MvPolynomial.eval a₀ Q / MvPolynomial.eval a₀ P
  set f : MvPolynomial (Fin n) F := Q - MvPolynomial.C lam * P
  have hL_deg : ∀ j : Fin m, ∀ d ∈ (L j).support, monDeg d ≤ 1 := by
    intro j d hd
    dsimp only [L] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · have h0 : d = 0 := support_C_eq_zero h1
      subst h0; simp [monDeg_zero]
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hi)
      have hu0 : u = 0 := support_C_eq_zero hu
      have hv1 : v = Finsupp.single i 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
      subst hu0; subst hv1; rw [zero_add, monDeg_single]
  have hP_deg : ∀ d ∈ P.support, monDeg d ≤ m := by
    have hprod_deg : ∀ (J : Finset (Fin m)), ∀ d ∈ (∏ j ∈ J, L j).support, monDeg d ≤ J.card := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
        intro d hd
        have h0 : d = 0 := support_C_eq_zero (a := (1 : F)) (by simpa using hd)
        subst h0; simp [monDeg_zero]
      | insert j s hjs ih =>
        intro d hd
        rw [Finset.prod_insert hjs] at hd
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
        rw [monDeg_add, Finset.card_insert_of_notMem hjs]
        have := hL_deg j u hu
        have := ih v hv
        linarith
    intro d hd
    have := hprod_deg Finset.univ d hd
    simpa using this
  set t : Fin n → ℕ := fun i => (S i).card - 1
  set mt : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hmt_deg : monDeg mt = ∑ i : Fin n, t i := by
    unfold monDeg; rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
  have hQ_struct :
      (∀ d ∈ Q.support, monDeg d ≤ ∑ i : Fin n, t i) ∧
      Q.coeff mt = 1 := by
    have hprodQ : ∀ (I : Finset (Fin n)),
        let QI : MvPolynomial (Fin n) F := ∏ i ∈ I, gridPoly (fun k => (S k).erase (a₀ k)) i
        let mI : Fin n →₀ ℕ := ∑ i ∈ I, Finsupp.single i (t i)
        (∀ d ∈ QI.support, monDeg d ≤ ∑ i ∈ I, t i ∧ (monDeg d = ∑ i ∈ I, t i → d = mI)) ∧
        QI.coeff mI = 1 := by
      intro I
      induction I using Finset.induction_on with
      | empty =>
        dsimp only
        refine ⟨fun d hd => ?_, by simp⟩
        have h0 : d = 0 := support_C_eq_zero (a := (1 : F)) (by simpa using hd)
        subst h0; simp [monDeg_zero]
      | insert i s his ih =>
        dsimp only at ih ⊢
        obtain ⟨ih_s, ih_c⟩ := ih
        set g_i := gridPoly (fun k => (S k).erase (a₀ k)) i
        set Qs := ∏ k ∈ s, gridPoly (fun j => (S j).erase (a₀ j)) k
        set ms := ∑ k ∈ s, Finsupp.single k (t k)
        have hcard_er : ((S i).erase (a₀ i)).card = t i := Finset.card_erase_of_mem (ha₀ i)
        have hgi_s := (gridPoly_support_structure ((S i).erase (a₀ i)) i).1
        rw [hcard_er] at hgi_s
        have hgi_coeff : g_i.coeff (Finsupp.single i (t i)) = 1 := by
          have htail := (gridPoly_support_structure ((S i).erase (a₀ i)) i).2
          rw [hcard_er] at htail
          have hnot : Finsupp.single i (t i) ∉ (MvPolynomial.X i ^ t i - g_i).support := by
            intro hmem
            have hlt' := htail _ hmem
            rw [monDeg_single] at hlt'; linarith
          have h0 : (MvPolynomial.X i ^ t i - g_i).coeff (Finsupp.single i (t i)) = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          have hsub_c : (MvPolynomial.X i ^ t i - g_i).coeff (Finsupp.single i (t i)) =
              (MvPolynomial.X i ^ t i : MvPolynomial (Fin n) F).coeff (Finsupp.single i (t i)) -
                g_i.coeff (Finsupp.single i (t i)) := rfl
          rw [hsub_c, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at h0
          simp only [↓reduceIte] at h0
          exact (sub_eq_zero.mp h0).symm
        constructor
        · intro d hd
          rw [Finset.prod_insert his] at hd
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
          obtain ⟨hu_le, hu_eq⟩ := hgi_s u hu
          obtain ⟨hv_le, hv_eq⟩ := ih_s v hv
          rw [monDeg_add, Finset.sum_insert his]
          refine ⟨by linarith, fun heq => ?_⟩
          have hu1 : monDeg u = t i := by linarith
          have hv1 : monDeg v = ∑ k ∈ s, t k := by linarith
          rw [hu_eq hu1, hv_eq hv1, Finset.sum_insert his]
        · rw [Finset.prod_insert his, Finset.sum_insert his, MvPolynomial.coeff_mul]
          have hpair_uniq : ∀ x ∈ (Finset.antidiagonal (Finsupp.single i (t i) + ms)),
              x ≠ (Finsupp.single i (t i), ms) →
                g_i.coeff x.1 * Qs.coeff x.2 = 0 := by
            intro ⟨u, v⟩ huv hne
            by_contra hnz
            have hu : u ∈ g_i.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
            have hv : v ∈ Qs.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
            obtain ⟨hu_le, hu_eq⟩ := hgi_s u hu
            obtain ⟨hv_le, hv_eq⟩ := ih_s v hv
            have hadd : u + v = Finsupp.single i (t i) + ms := Finset.mem_antidiagonal.mp huv
            have hms_deg : monDeg ms = ∑ k ∈ s, t k := by
              have hgen : ∀ J : Finset (Fin n),
                  monDeg (∑ k ∈ J, Finsupp.single k (t k)) = ∑ k ∈ J, t k := by
                intro J
                induction J using Finset.induction_on with
                | empty => simp [monDeg_zero]
                | insert k r hkr ihr =>
                  rw [Finset.sum_insert hkr, Finset.sum_insert hkr, monDeg_add, monDeg_single, ihr]
              exact hgen s
            have htot : monDeg u + monDeg v = t i + ∑ k ∈ s, t k := by
              rw [← monDeg_add, hadd, monDeg_add, monDeg_single, hms_deg]
            have hu1 : monDeg u = t i := by linarith
            have hv1 : monDeg v = ∑ k ∈ s, t k := by linarith
            exact hne (Prod.ext (hu_eq hu1) (hv_eq hv1))
          rw [Finset.sum_eq_single (Finsupp.single i (t i), ms)
            (fun x hx hne => hpair_uniq x hx hne)
            (fun hnot => False.elim (hnot (Finset.mem_antidiagonal.mpr rfl)))]
          rw [hgi_coeff, ih_c, one_mul]
    obtain ⟨h1, h2⟩ := hprodQ Finset.univ
    have hm_eq : (∑ i : Fin n, Finsupp.single i (t i)) = mt := by
      ext j
      rw [Finset.sum_apply']
      simp [mt, Finsupp.single_apply]
    rw [hm_eq] at h2
    exact ⟨fun d hd => (h1 d hd).1, h2⟩
  have hCP_lt : ∀ d ∈ (MvPolynomial.C lam * P).support, monDeg d < ∑ i : Fin n, t i := by
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    have hu0 : u = 0 := support_C_eq_zero hu
    subst hu0; rw [zero_add]
    exact lt_of_le_of_lt (hP_deg v hv) hm_lt
  have hCP_coeff : (MvPolynomial.C lam * P).coeff mt = 0 := by
    by_contra hne
    have hlt' := hCP_lt mt (MvPolynomial.mem_support_iff.mpr hne)
    rw [hmt_deg] at hlt'; linarith
  have hf_coeff : f.coeff mt = 1 := by
    have hsub_c : f.coeff mt = Q.coeff mt - (MvPolynomial.C lam * P).coeff mt := rfl
    rw [hsub_c, hQ_struct.2, hCP_coeff, sub_zero]
  have hf_deg : f.totalDegree = ∑ i : Fin n, t i := by
    apply le_antisymm
    · refine totalDegree_le_of_support_monDeg fun d hd => ?_
      dsimp only [f] at hd
      rcases Finset.mem_union.mp (support_sub_subset hd) with h1 | h2
      · exact hQ_struct.1 d h1
      · exact (hCP_lt d h2).le
    · rw [← hmt_deg]
      exact monDeg_le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hf_coeff]; exact one_ne_zero))
  have hcard_t : ∀ i, t i < (S i).card := fun i =>
    Nat.sub_lt (Finset.card_pos.mpr (hS i)) Nat.zero_lt_one
  obtain ⟨a, ha, hfa_ne⟩ := alon_combinatorial_nullstellensatz_thm1_2 S t f hf_deg
    (by rw [hf_coeff]; exact one_ne_zero) hcard_t
  apply hfa_ne
  by_cases ha_eq : a = a₀
  · subst ha_eq
    dsimp only [f, lam]
    rw [map_sub, map_mul, MvPolynomial.eval_C, div_mul_cancel₀ _ hP_a0, sub_self]
  · obtain ⟨j, hj⟩ := hcover a ha ha_eq
    have hP_zero : MvPolynomial.eval a P = 0 := by
      dsimp only [P, L]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact hj
    have hQ_zero : MvPolynomial.eval a Q = 0 := by
      have hex_ne : ∃ i : Fin n, a i ≠ a₀ i := by
        by_contra hall; push Not at hall; exact ha_eq (funext hall)
      obtain ⟨i, hi⟩ := hex_ne
      dsimp only [Q]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact gridPoly_eval_eq_zero (fun k => (S k).erase (a₀ k)) i (Finset.mem_erase.mpr ⟨hi, ha i⟩)
    dsimp only [f]
    rw [map_sub, map_mul, hQ_zero, hP_zero, mul_zero, sub_zero]

end AlonNullstellensatz

end ExactFlickerTheorem.Research.PegBoardSprint35
