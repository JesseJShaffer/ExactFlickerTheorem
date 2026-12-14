import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.ProjectorsGapCellsAndTransportArchiveImport

open scoped BigOperators

/-!
# Package 6B Archive Import (Support): `F0208`/`F0325` Projectors, `F0296`/`F0320` Square-Divisor Signature, `F0324` Gap Cells, Brocard/Grimm & `S14` Transport

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero Real/Complex imports, zero forbidden tactics/overrides)
support library imported from `PartialResearchData/{OEIS Registry check, ForReview, TrackF-Research}`:
1. **`F0208` Quadratic `Ω`-Projector & `F0325` Liouville Four-Sector Balance (`2 * (PP - SS) = - ∑ (λ(L) + λ(U))`).**
2. **`F0296` / `F0320` Exact Square-Divisor Signature `S_□(n) = ∏ (v_p(n) / 2 + 1)`.**
3. **`F0324` Exact Square-Gated Composite Cell Cover `E_ℓ(p, H)` & Gap-Union Cover Equivalence.**
4. **Brocard / Oppermann Open-Shell Classifier, Grimm Large-Owner Injection & `S14` Slack-Adjusted Signed Transport.**
-/

-- ============================================================================
-- Section 3: `F0208` Quadratic `Ω`-Projector, `F0325` Liouville Balance & `F0296`/`F0320`
-- ============================================================================

/-- Completely additive prime-multiplicity count `Ω(n)`. -/
def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- Discrete Liouville sign `λ(n) = (-1)^{Ω(n)} ∈ {-1, +1}`. -/
def liouvilleSign (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ bigOmega n

/-- Exact characterization `Ω(n) = 1 ↔ n.Prime` (for `n ≥ 1`). -/
theorem bigOmega_eq_one_iff_prime {n : ℕ} (hn : n ≠ 0) :
    bigOmega n = 1 ↔ n.Prime := by
  unfold bigOmega
  constructor
  · intro hlen
    obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp hlen
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp_eq]; simp)
    have hprod : n = p := by
      have h := Nat.prod_primeFactorsList hn
      rw [hp_eq, List.prod_singleton] at h
      exact h.symm
    rwa [hprod]
  · intro hp
    rw [Nat.primeFactorsList_prime hp, List.length_singleton]

/-- **`F0208` Exact Quadratic `Ω`-Projector on Cube-Rough Pairs:**
    Whenever `Ω(L), Ω(U) ∈ {1, 2}`, `(Ω(L) + Ω(U) - 3) * (Ω(L) + Ω(U) - 4) = 2 * 1_{PP}`! -/
theorem f0208_quadratic_omega_projector {L U : ℕ}
    (hL : bigOmega L = 1 ∨ bigOmega L = 2) (hU : bigOmega U = 1 ∨ bigOmega U = 2) :
    (((bigOmega L + bigOmega U : ℕ) : ℤ) - 3) * (((bigOmega L + bigOmega U : ℕ) : ℤ) - 4) =
      if bigOmega L = 1 ∧ bigOmega U = 1 then 2 else 0 := by
  rcases hL with hL | hL <;> rcases hU with hU | hU <;> simp [hL, hU]

/-- **`F0325` Prime/Semiprime Liouville Four-Sector Balance:**
    On any finite collection `T` of cube-rough pairs (`Ω(L), Ω(U) ∈ {1, 2}`):
    `2 * (PP - SS) = - ∑_{(L,U) ∈ T} (λ(L) + λ(U))`! -/
theorem f0325_liouville_four_sector_balance {α : Type*} (T : Finset α) (L U : α → ℕ)
    (hrough : ∀ x ∈ T, (bigOmega (L x) = 1 ∨ bigOmega (L x) = 2) ∧
      (bigOmega (U x) = 1 ∨ bigOmega (U x) = 2)) :
    2 * (((T.filter fun x => bigOmega (L x) = 1 ∧ bigOmega (U x) = 1).card : ℤ) -
         ((T.filter fun x => bigOmega (L x) = 2 ∧ bigOmega (U x) = 2).card : ℤ)) =
      - ∑ x ∈ T, (liouvilleSign (L x) + liouvilleSign (U x)) := by
  have hpt : ∀ x ∈ T,
      2 * ((if bigOmega (L x) = 1 ∧ bigOmega (U x) = 1 then (1 : ℤ) else 0) -
           (if bigOmega (L x) = 2 ∧ bigOmega (U x) = 2 then (1 : ℤ) else 0)) =
      - (liouvilleSign (L x) + liouvilleSign (U x)) := by
    intro x hx
    obtain ⟨hL, hU⟩ := hrough x hx
    rcases hL with hL | hL <;> rcases hU with hU | hU <;>
      simp [liouvilleSign, hL, hU]
  have hsum := Finset.sum_congr rfl hpt
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      Finset.sum_neg_distrib] at hsum
  simpa using hsum

/-- **`F0296` / `F0320` Exact Square-Divisor Signature `S_□(n)`:**
    For every `n ≠ 0`, `#{d ∣ n : d^2 ∣ n} = ∏_{p ∈ n.primeFactors} (v_p(n) / 2 + 1)`! -/
theorem f0296_f0320_square_divisor_signature {n : ℕ} (hn : n ≠ 0) :
    ((Nat.divisors n).filter fun d => d ^ 2 ∣ n).card =
      ∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) := by
  set m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hm_ne : m ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac_m : ∀ p : ℕ, m.factorization p = n.factorization p / 2 := by
    intro p
    have hprod_eval : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
        (∏ q ∈ S, q ^ (n.factorization q / 2)).factorization p =
          ∑ q ∈ S, (n.factorization q / 2) * q.factorization p := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q T hqT ih =>
        have hq_pr : q.Prime := hS q (Finset.mem_insert_self q T)
        have hT_pr : ∀ r ∈ T, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
        have hq_ne : q ^ (n.factorization q / 2) ≠ 0 := pow_ne_zero _ hq_pr.ne_zero
        have hT_ne : (∏ r ∈ T, r ^ (n.factorization r / 2)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hT_pr r hr).ne_zero
        rw [Finset.prod_insert hqT, Finset.sum_insert hqT, Nat.factorization_mul hq_ne hT_ne,
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hT_pr]
    have hm_eval := hprod_eval n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)
    change m.factorization p = _ at hm_eval
    rw [hm_eval]
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · simp [(Nat.prime_of_mem_primeFactors hp).factorization_self]
      · intro q hq hne
        simp [(Nat.prime_of_mem_primeFactors hq).factorization, hne]
      · intro hnp; exact False.elim (hnp hp)
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne
        exact hp hp_mem
      rw [h0, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : q ≠ p := fun heq => hp (heq ▸ hq)
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, hne]
  have hset_eq : (Nat.divisors n).filter (fun d => d ^ 2 ∣ n) = Nat.divisors m := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro ⟨⟨_, _⟩, hd2⟩
      have hd_ne : d ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hd2; exact hn (zero_dvd_iff.mp hd2)
      refine ⟨(Nat.factorization_le_iff_dvd hd_ne hm_ne).mp ?_, hm_ne⟩
      intro p
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_ne) hn).mpr hd2 p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      have h1 : (2 * d.factorization p) / 2 ≤ n.factorization p / 2 := Nat.div_le_div_right hle
      rw [Nat.mul_div_cancel_left (d.factorization p) (by norm_num : 0 < 2)] at h1
      rw [hfac_m p]; exact h1
    · intro ⟨hdm, _⟩
      have hd_ne : d ≠ 0 := fun h0 => hm_ne (zero_dvd_iff.mp (h0 ▸ hdm))
      have hd2 : d ^ 2 ∣ n := by
        refine (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_ne) hn).mp fun p => ?_
        have hle := (Nat.factorization_le_iff_dvd hd_ne hm_ne).mpr hdm p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        rw [hfac_m p] at hle
        exact le_trans (Nat.mul_le_mul_left 2 hle) (Nat.mul_div_le (n.factorization p) 2)
      have hd_dvd : d ∣ n := dvd_trans (dvd_pow_self d (by norm_num)) hd2
      exact ⟨⟨hd_dvd, hn⟩, hd2⟩
  rw [hset_eq, Nat.card_divisors hm_ne]
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    have hpos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    rw [hfac_m p] at hpos
    have hn_pos : 0 < n.factorization p := by
      linarith [Nat.mul_div_le (n.factorization p) 2]
    exact Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hn_pos)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p _ => by rw [hfac_m p]
  · intro p _ hnpm
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hfac_m p] at h0; simp [h0]

-- ============================================================================
-- Section 4: `F0324` Square-Gated Gap Cell, Brocard/Grimm & `S14` Slack Transport
-- ============================================================================

/-- **`F0324` Square-Gated Composite Cell `E_ℓ(p, H)`** inside `(p, p + H]`. -/
def squareGatedCell (p H ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc (max (p + 1) (ℓ ^ 2)) (p + H)).filter fun m => ℓ ∣ m

/-- **`F0324` Exact Cardinality of `E_ℓ(p, H)`:**
    `|E_ℓ(p, H)| = (p + H) / ℓ - (max(p + 1, ℓ^2) - 1) / ℓ` (in `ℕ` truncated subtraction). -/
theorem f0324_square_gated_cell_card (p H : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (squareGatedCell p H ℓ).card = (p + H) / ℓ - (max (p + 1) (ℓ ^ 2) - 1) / ℓ := by
  set A := max (p + 1) (ℓ ^ 2)
  set B := p + H
  have hℓ_pos : 0 < ℓ := by linarith
  have hA1 : 1 ≤ A := le_trans (by linarith [Nat.zero_le p] : 1 ≤ p + 1) (le_max_left (p + 1) (ℓ ^ 2))
  have hA_sub : A - 1 + 1 = A := Nat.sub_add_cancel hA1
  unfold squareGatedCell
  have hbij : ((Finset.Icc A B).filter fun m => ℓ ∣ m).card =
      (Finset.Ioc ((A - 1) / ℓ) (B / ℓ)).card := by
    refine Finset.card_bij (fun m _ => m / ℓ) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmIcc, hmDvd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmIcc
      have hmul : ℓ * (m / ℓ) = m := Nat.mul_div_cancel' hmDvd
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩
      by_contra hle
      have hge : m / ℓ ≤ (A - 1) / ℓ := Nat.le_of_not_lt hle
      have : m ≤ ℓ * ((A - 1) / ℓ) := by rw [← hmul]; exact Nat.mul_le_mul_left ℓ hge
      have hle2 : ℓ * ((A - 1) / ℓ) ≤ A - 1 := Nat.mul_div_le (A - 1) ℓ
      linarith
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
      have hhi_m : ℓ * k ≤ B := by
        calc ℓ * k ≤ ℓ * (B / ℓ) := Nat.mul_le_mul_left ℓ hhi
          _ ≤ B := Nat.mul_div_le B ℓ
      have hlo_m : A ≤ ℓ * k := by
        have h1 : (A - 1) / ℓ + 1 ≤ k := hlo
        have h2 : A - 1 < ℓ * ((A - 1) / ℓ + 1) := by
          have := Nat.div_add_mod (A - 1) ℓ
          have := Nat.mod_lt (A - 1) hℓ_pos
          nlinarith
        have h2' : A - 1 + 1 ≤ ℓ * ((A - 1) / ℓ + 1) := h2
        rw [hA_sub] at h2'
        have h3 : ℓ * ((A - 1) / ℓ + 1) ≤ ℓ * k := Nat.mul_le_mul_left ℓ h1
        exact le_trans h2' h3
      exact ⟨ℓ * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo_m, hhi_m⟩, dvd_mul_right ℓ k⟩,
        Nat.mul_div_cancel_left k hℓ_pos⟩
  rw [hbij, Nat.card_Ioc]

/-- **`F0324` Gap-Union Cover Equivalence:**
    `|⋃_{2 ≤ ℓ ≤ √(p + H)} E_ℓ(p, H)| < H ↔ ∃ q prime, p < q ≤ p + H`! -/
theorem f0324_gap_union_cover_iff {p H : ℕ} (hp : 1 ≤ p) :
    ((Finset.Icc 2 (Nat.sqrt (p + H))).biUnion (squareGatedCell p H)).card < H ↔
      ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + H := by
  set U := (Finset.Icc 2 (Nat.sqrt (p + H))).biUnion (squareGatedCell p H)
  set I := Finset.Icc (p + 1) (p + H)
  have hsub : U ⊆ I := by
    intro m hm
    obtain ⟨ℓ, _, hmC⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmC).1
    exact Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) hlo, hhi⟩
  have hI_card : I.card = H := by
    unfold I; rw [Nat.card_Icc, Nat.add_right_comm p H 1, Nat.add_sub_cancel_left]
  have hcomp_iff : ∀ m ∈ I, m ∈ U ↔ ¬ m.Prime := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    have hm2 : 2 ≤ m := by linarith
    constructor
    · intro hmU hpr
      obtain ⟨ℓ, hℓI, hmC⟩ := Finset.mem_biUnion.mp hmU
      obtain ⟨hℓ2, _⟩ := Finset.mem_Icc.mp hℓI
      obtain ⟨hmC_Icc, hℓm⟩ := Finset.mem_filter.mp hmC
      have hℓ_sq : ℓ ^ 2 ≤ m := le_trans (le_max_right _ _) (Finset.mem_Icc.mp hmC_Icc).1
      rcases hpr.eq_one_or_self_of_dvd ℓ hℓm with h1 | heq
      · linarith
      · rw [heq] at hℓ_sq; nlinarith
    · intro hnp
      set ℓ := m.minFac
      have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by intro h; linarith)
      have hℓ_sq : ℓ ^ 2 ≤ m := Nat.minFac_sq_le_self (by linarith) hnp
      have hℓ_le : ℓ ≤ Nat.sqrt (p + H) := Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hℓ_sq hhi)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_pr.two_le, hℓ_le⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hlo hℓ_sq, hhi⟩, Nat.minFac_dvd m⟩
  constructor
  · intro hlt
    have hdiff_ne : (I \ U).Nonempty := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      exact Finset.card_pos.mp (by linarith)
    obtain ⟨q, hq⟩ := hdiff_ne
    obtain ⟨hqI, hqU⟩ := Finset.mem_sdiff.mp hq
    have hq_pr : q.Prime := by
      by_contra hnp; exact hqU ((hcomp_iff q hqI).mpr hnp)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hqI
    exact ⟨q, hq_pr, by linarith, hhi⟩
  · rintro ⟨q, hq_pr, hlo, hhi⟩
    have hqI : q ∈ I := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hlo, hhi⟩
    have hqU : q ∉ U := fun h => (hcomp_iff q hqI).mp h hq_pr
    have hssub : U ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hqU (heq ▸ hqI)⟩
    have := Finset.card_lt_card hssub
    linarith

/-- **Brocard / Oppermann Exact Open-Shell Classifier:**
    If `p₂` lower-bounds all primes `> p₁` and `p₁ < m < p₂^2` (`m ≥ 2`), then
    `m.Prime ↔ ∀ q prime ≤ p₁, ¬ q ∣ m`! -/
theorem brocard_open_shell_prime_iff_coprime {p₁ p₂ m : ℕ}
    (hnext : ∀ q : ℕ, q.Prime → p₁ < q → p₂ ≤ q)
    (hlo : p₁ < m) (hhi : m < p₂ ^ 2) (hm2 : 2 ≤ m) :
    m.Prime ↔ ∀ q : ℕ, q.Prime → q ≤ p₁ → ¬ q ∣ m := by
  constructor
  · intro hm q hq hqp hqm
    have heq : q = m := (Nat.prime_dvd_prime_iff_eq hq hm).mp hqm
    linarith
  · intro hclear
    by_contra hnp
    set q := m.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by intro h; linarith)
    have hq_sq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by linarith) hnp
    by_cases hle : q ≤ p₁
    · exact hclear q hq_pr hle (Nat.minFac_dvd m)
    · have hp2_le : p₂ ≤ q := hnext q hq_pr (Nat.lt_of_not_ge hle)
      have : p₂ ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp2_le 2
      linarith

/-- **Grimm Large-Owner Injection:**
    Any integer `p > k` divides at most one entry of any length-`k` consecutive block `[a, a + k)`. -/
theorem grimm_large_owner_unique_slot {a k p i j : ℕ}
    (hp : k < p) (hi : i < k) (hj : j < k) (hdi : p ∣ a + i) (hdj : p ∣ a + j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : p ∣ (a + j) - (a + i) := Nat.dvd_sub hdj hdi
    have hcancel : (a + j) - (a + i) + (a + i) = a + j := Nat.sub_add_cancel (by linarith)
    have hpos : 0 < (a + j) - (a + i) := by linarith
    have hle : p ≤ (a + j) - (a + i) := Nat.le_of_dvd hpos hsub
    linarith [Nat.zero_le i]
  · have hsub : p ∣ (a + i) - (a + j) := Nat.dvd_sub hdi hdj
    have hcancel : (a + i) - (a + j) + (a + j) = a + i := Nat.sub_add_cancel (by linarith)
    have hpos : 0 < (a + i) - (a + j) := by linarith
    have hle : p ≤ (a + i) - (a + j) := Nat.le_of_dvd hpos hsub
    linarith [Nat.zero_le j]

/-- **`S14` Exact Slack-Adjusted Signed Transport Conservation (Telescoping over `T` Steps):** -/
theorem s14_slack_adjusted_signed_transport_telescope
    (Z L G sig primeInd : ℕ → ℤ) (M₀ T : ℕ)
    (hstep : ∀ k < T,
      Z (M₀ + k + 1) + L (M₀ + k) + sig (M₀ + k + 1) =
        Z (M₀ + k) + G (M₀ + k) + primeInd (M₀ + k) + sig (M₀ + k)) :
    (Z (M₀ + T) + sig (M₀ + T)) - (Z M₀ + sig M₀) =
      ∑ k ∈ Finset.range T, (G (M₀ + k) + primeInd (M₀ + k) - L (M₀ + k)) := by
  induction T with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))]
    have hr := hstep r (Nat.lt_succ_self r)
    have hadd : M₀ + (r + 1) = M₀ + r + 1 := (Nat.add_assoc M₀ r 1).symm
    rw [hadd]; linarith



end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.ProjectorsGapCellsAndTransportArchiveImport
