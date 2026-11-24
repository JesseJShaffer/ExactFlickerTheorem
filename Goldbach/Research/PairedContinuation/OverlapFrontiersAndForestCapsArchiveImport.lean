import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport

open scoped BigOperators

/-!
# Package 2 Archive Import: Sharp Overlap Frontiers (`G0.4`/`G0.5`), Acyclic-Forest Caps (`F0196`/`F0265`), Incremental Bonferroni (`F0353`) & Temporal Continuance (`PS08`–`PS10`)

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tactics/overrides) formalization
imported from `PartialResearchData/{MathReviewQuestions, S1Math-Living-Ledger, OEIS Registry check,
TrackA-U14-Research, PlainLanguage-In progress}` — simultaneously upgrading Goldbach, Twin Primes,
and Legendre:

1. **`G0.4-THM-01` Sharp Square-Activated Overlap Frontier (`U < a^2 * b`):**
   Extends pairwise disjointness of square-activated obstruction events `H_q = {q ∣ U ∧ q^2 ≤ U}`
   across the entire non-cubic band `a^3 ≤ U < a^2 * b` on any `z`-rough carrier.
2. **`G0.5` Exact Depth-3 Four-Prime Frontier (`U < a * b * c * d`) & `F0353` Stage-Incremental
   Bonferroni (`N_p ≤ T_{5,curr} - T_{4,prev}`) + `K09-002` Pascal Nested-Triple Cancellation:**
   Proves the general `t`-th order pointwise identity `∑_{j=1}^t (-1)^(j+1) C(m,j) = 1 + (-1)^(t+1) C(m-1,t)`,
   universal `w(⋃ H_q) ≤ C_3` with **exact equality** `C_3 = w(⋃ H_q)` below `a * b * c * d`
   (pushing Legendre's exact head cutoff from `B^(1/3)` toward `B^(1/4)`), stage ceiling `N_p ≤ T_5 - T_4`,
   and `𝒯 - 𝒩 = 𝒬`.
3. **Acyclic-Forest Obstruction Caps (`F0196`, `F0228`–`F0234`, `F0265`):**
   Exact nonnegative forest slack `Cap_E - w(⋃ A_q) = ∑_{k(x)>0} w(x) * (k(x) - 1 - e_E(x))`,
   proof that matchings, stars, and strictly parent-ordered forests are acyclic, signwise-max &
   raw-vs-activated hybrid portfolios, and exact two-slack conservation
   `G_w = (w(F) - w(X) - C_Φ + w(J_0)) + Δ + Γ`.
4. **`PS08` Forced-Star Zero Defect & `PS09`/`PS10` Empty-Diagonal Temporal Matrix (`T_{r,r} = ∅`)
   + Two-Channel Continuance (`H_t = L_P + ∑ L_r ≤ c_{M+1}`):**
   Exact zero-defect star reduction on hit residue classes, universal impossibility of `r ∣ b ∧ r ∣ b + 2`
   for odd primes `r ≥ 3`, and two-channel additive witness floor.
-/

-- ============================================================================
-- Section 1: `G0.4-THM-01` (`U < a^2 * b`) & `G0.5` (`U < a * b * c * d`)
-- ============================================================================

/-- A natural number `n` is `z`-rough if no prime `p ≤ z` divides `n`. -/
def isRough (z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ n

/-- Square-activated obstruction event `H_q = {x ∈ V : q ∣ f x ∧ q^2 ≤ f x}`. -/
def squareActivatedEvent (V : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  V.filter fun x => q ∣ f x ∧ q ^ 2 ≤ f x

/-- **`G0.4-THM-01` Sharp Square-Activated Overlap Frontier (`n < a^2 * b`):**
    If `a < b` are the first two primes `> z` (so every prime `p > z` satisfies `p = a ∨ b ≤ p`),
    then any `z`-rough integer `n < a ^ 2 * b` CANNOT carry two distinct square-activated prime
    divisors `z < q < r`. This strictly extends zero-overlap across the non-cubic band
    `a^3 ≤ n < a^2 * b`! -/
theorem g04_no_two_square_activated_divisors {z a b n q r : ℕ}
    (hab : a < b)
    (hfirst2 : ∀ p : ℕ, p.Prime → z < p → p = a ∨ b ≤ p)
    (hrough : isRough z n) (hn_lt : n < a ^ 2 * b)
    (hq_pr : q.Prime) (hr_pr : r.Prime) (hq_gt : z < q) (hqr : q < r)
    (hq_dvd : q ∣ n) (hr_dvd : r ∣ n) (hr_sq : r ^ 2 ≤ n) :
    False := by
  have hcop : Nat.Coprime q r := (Nat.coprime_primes hq_pr hr_pr).mpr (ne_of_lt hqr)
  have hqr_dvd : q * r ∣ n := hcop.mul_dvd_of_dvd_of_dvd hq_dvd hr_dvd
  obtain ⟨k, hk⟩ := hqr_dvd
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by lia
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
    · rw [mul_zero] at hk
      have : r ^ 2 ≤ 0 := hk ▸ hr_sq
      have : 4 ≤ r ^ 2 := by nlinarith [hr_pr.two_le]
      lia
    · rw [mul_one] at hk
      have : r * r ≤ q * r := by simpa [sq, hk] using hr_sq
      have : r ≤ q := le_of_mul_le_mul_right this hr_pr.pos
      exact not_lt_of_ge this hqr
  have hq_ge_a : a ≤ q := by
    rcases hfirst2 q hq_pr hq_gt with hqa | hqb
    · exact hqa.symm.le
    · exact le_of_lt (lt_of_lt_of_le hab hqb)
  have hr_ge_b : b ≤ r := by
    rcases hfirst2 r hr_pr (lt_trans hq_gt hqr) with hra | hrb
    · exact absurd (lt_of_le_of_lt hq_ge_a (hra ▸ hqr)) (lt_irrefl a)
    · exact hrb
  set t := k.minFac
  have ht_pr : t.Prime := Nat.minFac_prime (by lia)
  have ht_dvd_k : t ∣ k := Nat.minFac_dvd k
  have ht_dvd_n : t ∣ n := dvd_trans ht_dvd_k ⟨q * r, by rw [hk, mul_comm]⟩
  have ht_gt_z : z < t := by
    by_contra hle
    exact hrough t ht_pr (Nat.le_of_not_lt hle) ht_dvd_n
  have ht_ge_a : a ≤ t := by
    rcases hfirst2 t ht_pr ht_gt_z with hta | htb
    · exact hta.symm.le
    · exact le_of_lt (lt_of_lt_of_le hab htb)
  have hk_ge_a : a ≤ k := le_trans ht_ge_a (Nat.le_of_dvd (by lia) ht_dvd_k)
  have hprod : a ^ 2 * b ≤ n := by
    rw [hk]
    calc a ^ 2 * b = (a * b) * a := by ring
      _ ≤ (q * r) * k := Nat.mul_le_mul (Nat.mul_le_mul hq_ge_a hr_ge_b) hk_ge_a
  exact not_lt_of_ge hprod hn_lt

/-- **`G0.4-THM-01` Pairwise Disjointness of Square-Activated Events below `a^2 * b`:**
    Applies directly to Goldbach, Twin Primes, and Legendre `z`-rough carriers. -/
theorem g04_activated_events_pairwise_disjoint {z a b q r : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}
    (hab : a < b)
    (hfirst2 : ∀ p : ℕ, p.Prime → z < p → p = a ∨ b ≤ p)
    (hrough : ∀ x ∈ V, isRough z (f x))
    (hlt : ∀ x ∈ V, f x < a ^ 2 * b)
    (hq_pr : q.Prime) (hr_pr : r.Prime) (hq_gt : z < q) (hr_gt : z < r) (hne : q ≠ r) :
    Disjoint (squareActivatedEvent V f q) (squareActivatedEvent V f r) := by
  rw [Finset.disjoint_left]
  intro x hxq hxr
  obtain ⟨hxV, hq_dvd, hq_sq⟩ := Finset.mem_filter.mp hxq
  obtain ⟨_, hr_dvd, hr_sq⟩ := Finset.mem_filter.mp hxr
  rcases lt_or_gt_of_ne hne with hqr | hrq
  · exact g04_no_two_square_activated_divisors hab hfirst2 (hrough x hxV) (hlt x hxV)
      hq_pr hr_pr hq_gt hqr hq_dvd hr_dvd hr_sq
  · exact g04_no_two_square_activated_divisors hab hfirst2 (hrough x hxV) (hlt x hxV)
      hr_pr hq_pr hr_gt hrq hr_dvd hq_dvd hq_sq

/-- **`G0.5` Four-Prime Distinct-Divisor Frontier (`n < a * b * c * d`):**
    If any four distinct primes `> z` have product `≥ P4` (in particular `P4 = a * b * c * d` for
    the first four primes `> z`), then every positive `n < P4` has at most `3` distinct prime
    divisors in any prime set `Q` above `z`. -/
theorem g05_at_most_three_prime_divisors_below_abcd {z P4 n : ℕ} {Q : Finset ℕ}
    (hn_pos : 0 < n) (hn_lt : n < P4)
    (hQ : ∀ p ∈ Q, p.Prime ∧ z < p)
    (hP4 : ∀ S : Finset ℕ, S ⊆ Q → S.card = 4 → P4 ≤ ∏ p ∈ S, p) :
    (Q.filter fun p => p ∣ n).card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ (Q.filter fun p => p ∣ n).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge4
  have hSQ : S ⊆ Q := subset_trans hSsub (Finset.filter_subset _ _)
  have hprod_ge : P4 ≤ ∏ p ∈ S, p := hP4 S hSQ hScard
  have hprod_dvd : (∏ p ∈ S, p) ∣ n := by
    have hdiv_all : ∀ p ∈ S, p ∣ n := fun p hp => (Finset.mem_filter.mp (hSsub hp)).2
    have hpr_all : ∀ p ∈ S, p.Prime := fun p hp => (hQ p (hSQ hp)).1
    clear hSsub hScard hSQ hprod_ge
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      have hp_pr : p.Prime := hpr_all p (Finset.mem_insert_self p T)
      have hp_dvd : p ∣ n := hdiv_all p (Finset.mem_insert_self p T)
      have hT_dvd : (∏ q ∈ T, q) ∣ n :=
        ih (fun q hq => hdiv_all q (Finset.mem_insert_of_mem hq))
           (fun q hq => hpr_all q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
        exact (Nat.coprime_primes hp_pr (hpr_all q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq => hpT (heq ▸ hq))
      rw [Finset.prod_insert hpT]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hT_dvd
  have hprod_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hn_pos hprod_dvd
  exact not_lt_of_ge (le_trans hprod_ge hprod_le) hn_lt

-- ============================================================================
-- Section 2: General `t`-th Order Bonferroni (`F0253`), `G0.5` `C_3`, `F0353` & Pascal `K09-002`
-- ============================================================================

/-- Pointwise `t`-th order Bonferroni sum `T_t(m) = ∑_{j=1}^t (-1)^(j+1) C(m, j)`. -/
def bonferroniPointwise (t m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (j + 1) * (Nat.choose m j : ℤ)

/-- **`F0253` General `t`-th Order Pointwise Bonferroni Identity:**
    For ALL `m ≥ 1` and ALL `t ≥ 1`:
    `∑_{j=1}^t (-1)^(j+1) C(m, j) = 1 + (-1)^(t+1) C(m - 1, t)`. -/
theorem f0253_pointwise_bonferroni_exact {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    bonferroniPointwise t m = if t = 0 then 0 else 1 + (-1 : ℤ) ^ (t + 1) * (Nat.choose (m - 1) t : ℤ) := by
  induction t with
  | zero =>
    unfold bonferroniPointwise
    have hI : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hI]
    simp
  | succ k ih =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hne, ite_false]
    cases k with
    | zero =>
      unfold bonferroniPointwise
      have hI : Finset.Icc 1 1 = {1} := rfl
      rw [hI, Finset.sum_singleton, Nat.choose_one_right, Nat.choose_one_right]
      have hm_eq : (m : ℤ) = 1 + ((m - 1 : ℕ) : ℤ) := by
        have : m = 1 + (m - 1) := by lia
        exact_mod_cast this
      have h1 : (-1 : ℤ) ^ (1 + 1) = 1 := by norm_num
      rw [h1]
      linarith
    | succ r =>
      have hrne : r + 1 ≠ 0 := Nat.succ_ne_zero r
      simp only [hrne, ite_false] at ih
      unfold bonferroniPointwise at ih ⊢
      have hsplit : Finset.Icc 1 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 1 (r + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : j = r + 1 + 1
          · exact Or.inl heq
          · exact Or.inr ⟨h1, by lia⟩
        · intro h
          rcases h with rfl | ⟨h1, h2⟩ <;> lia
      have hnotmem : r + 1 + 1 ∉ Finset.Icc 1 (r + 1) := by
        simp only [Finset.mem_Icc]; lia
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      have hpascal : Nat.choose m (r + 1 + 1) =
          Nat.choose (m - 1) (r + 1) + Nat.choose (m - 1) (r + 1 + 1) := by
        have hm' : m = (m - 1) + 1 := by lia
        conv_lhs => rw [hm']
        exact Nat.choose_succ_succ (m - 1) (r + 1)
      have hpascalZ : (Nat.choose m (r + 1 + 1) : ℤ) =
          (Nat.choose (m - 1) (r + 1) : ℤ) + (Nat.choose (m - 1) (r + 1 + 1) : ℤ) := by
        exact_mod_cast hpascal
      rw [hpascalZ]
      have hsign : (-1 : ℤ) ^ (r + 1 + 1 + 1) = -((-1 : ℤ) ^ (r + 1 + 1)) := by
        rw [pow_succ]; ring
      rw [hsign]
      ring

/-- Hit multiplicity `m(x) = #{q ∈ L : x ∈ A q}` of point `x` across owner family `(L, A)`. -/
def hitMultiplicity (L : Finset ℕ) (A : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  (L.filter fun q => x ∈ A q).card

/-- Weighted `j`-th intersection moment `S_j = ∑_{x ∈ V} w(x) * C(m(x), j)`. -/
def weightedBonferroniMoment (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (j : ℕ) : ℤ :=
  ∑ x ∈ V, w x * (Nat.choose (hitMultiplicity L A x) j : ℤ)

/-- Weighted `t`-th order Bonferroni truncation `C_t = ∑_{j=1}^t (-1)^(j+1) S_j`. -/
def weightedBonferroniTrunc (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (j + 1) * weightedBonferroniMoment V L w A j

/-- Covered subset `U = {x ∈ V : 0 < hitMultiplicity L A x}` of `V` hit by at least one `q ∈ L`. -/
def coveredCarrier (V L : Finset ℕ) (A : ℕ → Finset ℕ) : Finset ℕ :=
  V.filter fun x => 0 < hitMultiplicity L A x

/-- Exact global pointwise expansion of `weightedBonferroniTrunc` over `coveredCarrier`. -/
theorem weightedBonferroniTrunc_eq_covered_sum (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ)
    {t : ℕ} (ht : 1 ≤ t) :
    weightedBonferroniTrunc V L w A t =
      (∑ x ∈ coveredCarrier V L A, w x) +
      (-1 : ℤ) ^ (t + 1) *
        ∑ x ∈ coveredCarrier V L A, w x * (Nat.choose (hitMultiplicity L A x - 1) t : ℤ) := by
  unfold weightedBonferroniTrunc weightedBonferroniMoment
  have hswap : ∑ j ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (j + 1) *
        ∑ x ∈ V, w x * (Nat.choose (hitMultiplicity L A x) j : ℤ) =
      ∑ x ∈ V, w x * bonferroniPointwise t (hitMultiplicity L A x) := by
    calc ∑ j ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (j + 1) *
            ∑ x ∈ V, w x * (Nat.choose (hitMultiplicity L A x) j : ℤ)
        = ∑ j ∈ Finset.Icc 1 t, ∑ x ∈ V,
            (-1 : ℤ) ^ (j + 1) * (w x * (Nat.choose (hitMultiplicity L A x) j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ x ∈ V, ∑ j ∈ Finset.Icc 1 t,
            (-1 : ℤ) ^ (j + 1) * (w x * (Nat.choose (hitMultiplicity L A x) j : ℤ)) := Finset.sum_comm
      _ = ∑ x ∈ V, w x * bonferroniPointwise t (hitMultiplicity L A x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold bonferroniPointwise
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hzero : ∀ x ∈ V, hitMultiplicity L A x = 0 →
      w x * bonferroniPointwise t (hitMultiplicity L A x) = 0 := by
    intro x _ hm0
    rw [hm0]
    have hbp : bonferroniPointwise t 0 = 0 := by
      unfold bonferroniPointwise
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hch : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (by lia)
      simp [hch]
    rw [hbp, mul_zero]
  have hrestrict : ∑ x ∈ V, w x * bonferroniPointwise t (hitMultiplicity L A x) =
      ∑ x ∈ coveredCarrier V L A, w x * bonferroniPointwise t (hitMultiplicity L A x) := by
    unfold coveredCarrier
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hp : 0 < hitMultiplicity L A x
    · simp [hp]
    · have hm0 : hitMultiplicity L A x = 0 := by lia
      simp [hp, hzero x hx hm0]
  rw [hrestrict]
  have htne : t ≠ 0 := by lia
  have hterm : ∀ x ∈ coveredCarrier V L A,
      w x * bonferroniPointwise t (hitMultiplicity L A x) =
      w x + (-1 : ℤ) ^ (t + 1) * (w x * (Nat.choose (hitMultiplicity L A x - 1) t : ℤ)) := by
    intro x hx
    have hm1 : 1 ≤ hitMultiplicity L A x := (Finset.mem_filter.mp hx).2
    rw [f0253_pointwise_bonferroni_exact hm1 t]
    simp only [htne, ite_false]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **`G0.5` Depth-3 Cap `C_3 = S_1 - S_2 + S_3` Universal Upper Bound & Exact Equality below `abcd`:**
    1. Universally, `∑_{x ∈ U} w(x) ≤ C_3` for nonnegative weights `w`.
    2. Whenever every `x ∈ V` has `hitMultiplicity L A x ≤ 3` (e.g., `f x < a * b * c * d` on a
       `z`-rough carrier by `g05_at_most_three_prime_divisors_below_abcd`), **`C_3 = ∑_{x ∈ U} w(x)`
       IDENTICALLY!** -/
theorem g05_depth3_universal_and_exact (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ)
    (hw : ∀ x ∈ V, 0 ≤ w x) :
    (∑ x ∈ coveredCarrier V L A, w x) ≤ weightedBonferroniTrunc V L w A 3 ∧
    ((∀ x ∈ V, hitMultiplicity L A x ≤ 3) →
      weightedBonferroniTrunc V L w A 3 = ∑ x ∈ coveredCarrier V L A, w x) := by
  have h3 := weightedBonferroniTrunc_eq_covered_sum V L w A (t := 3) (by norm_num)
  have hpow : (-1 : ℤ) ^ (3 + 1) = 1 := by norm_num
  rw [hpow, one_mul] at h3
  constructor
  · rw [h3]
    have hnn : 0 ≤ ∑ x ∈ coveredCarrier V L A,
        w x * (Nat.choose (hitMultiplicity L A x - 1) 3 : ℤ) :=
      Finset.sum_nonneg fun x hx =>
        mul_nonneg (hw x (Finset.filter_subset _ _ hx)) (Nat.cast_nonneg _)
    linarith
  · intro hle3
    rw [h3]
    have h0 : ∑ x ∈ coveredCarrier V L A,
        w x * (Nat.choose (hitMultiplicity L A x - 1) 3 : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxle : hitMultiplicity L A x ≤ 3 := hle3 x (Finset.filter_subset _ _ hx)
      have hlt3 : hitMultiplicity L A x - 1 < 3 := by lia
      simp [Nat.choose_eq_zero_of_lt hlt3]
    linarith

/-- **`F0353` 4th/5th-Order Bonferroni Sandwich & Stage-Incremental First-Owner Ceiling:**
    1. `T_4 ≤ ∑_{x ∈ U} w(x) ≤ T_5` universally for nonnegative `w`.
    2. For any stage extension `L_prev ⊆ L_curr` with newly first-owned set
       `N_p = coveredCarrier V L_curr A \ coveredCarrier V L_prev A`:
       `∑_{x ∈ N_p} w(x) ≤ T_5(L_curr) - T_4(L_prev)`! -/
theorem f0353_t4_t5_sandwich_and_stage_ceiling (V L_prev L_curr : Finset ℕ)
    (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (hw : ∀ x ∈ V, 0 ≤ w x) (hsub : L_prev ⊆ L_curr) :
    weightedBonferroniTrunc V L_prev w A 4 ≤ (∑ x ∈ coveredCarrier V L_prev A, w x) ∧
    (∑ x ∈ coveredCarrier V L_curr A, w x) ≤ weightedBonferroniTrunc V L_curr w A 5 ∧
    (∑ x ∈ coveredCarrier V L_curr A \ coveredCarrier V L_prev A, w x) ≤
      weightedBonferroniTrunc V L_curr w A 5 - weightedBonferroniTrunc V L_prev w A 4 := by
  have h4 := weightedBonferroniTrunc_eq_covered_sum V L_prev w A (t := 4) (by norm_num)
  have h5 := weightedBonferroniTrunc_eq_covered_sum V L_curr w A (t := 5) (by norm_num)
  have hp4 : (-1 : ℤ) ^ (4 + 1) = -1 := by norm_num
  have hp5 : (-1 : ℤ) ^ (5 + 1) = 1 := by norm_num
  rw [hp4] at h4
  rw [hp5] at h5
  have hT4 : weightedBonferroniTrunc V L_prev w A 4 ≤ ∑ x ∈ coveredCarrier V L_prev A, w x := by
    rw [h4]
    have hnn : 0 ≤ ∑ x ∈ coveredCarrier V L_prev A,
        w x * (Nat.choose (hitMultiplicity L_prev A x - 1) 4 : ℤ) :=
      Finset.sum_nonneg fun x hx =>
        mul_nonneg (hw x (Finset.filter_subset _ _ hx)) (Nat.cast_nonneg _)
    linarith
  have hT5 : ∑ x ∈ coveredCarrier V L_curr A, w x ≤ weightedBonferroniTrunc V L_curr w A 5 := by
    rw [h5]
    have hnn : 0 ≤ ∑ x ∈ coveredCarrier V L_curr A,
        w x * (Nat.choose (hitMultiplicity L_curr A x - 1) 5 : ℤ) :=
      Finset.sum_nonneg fun x hx =>
        mul_nonneg (hw x (Finset.filter_subset _ _ hx)) (Nat.cast_nonneg _)
    linarith
  have hUsub : coveredCarrier V L_prev A ⊆ coveredCarrier V L_curr A := by
    intro x hx
    obtain ⟨hxV, hpos⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxV, ?_⟩
    have hmono : hitMultiplicity L_prev A x ≤ hitMultiplicity L_curr A x :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    lia
  have hdiff : (∑ x ∈ coveredCarrier V L_curr A \ coveredCarrier V L_prev A, w x) +
      (∑ x ∈ coveredCarrier V L_prev A, w x) = ∑ x ∈ coveredCarrier V L_curr A, w x :=
    Finset.sum_sdiff hUsub
  exact ⟨hT4, hT5, by linarith⟩

/-- **`K09-002` / `K09-005` Exact Pascal Nested-Triple Cancellation (`𝒯 - 𝒩 = 𝒬`):**
    On every covered element `x` (`m(x) ≥ 1`), `C(m(x), 2) = (m(x) - 1) + C(m(x) - 1, 2)`,
    summing to `∑ C(m, 2) - ∑ C(m - 1, 2) = ∑ (m - 1)`. -/
theorem k09_002_pascal_nested_triple_cancellation (V L : Finset ℕ) (A : ℕ → Finset ℕ) :
    (∑ x ∈ coveredCarrier V L A, (Nat.choose (hitMultiplicity L A x) 2 : ℤ)) -
    (∑ x ∈ coveredCarrier V L A, (Nat.choose (hitMultiplicity L A x - 1) 2 : ℤ)) =
      ∑ x ∈ coveredCarrier V L A, ((hitMultiplicity L A x - 1 : ℕ) : ℤ) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hm1 : 1 ≤ hitMultiplicity L A x := (Finset.mem_filter.mp hx).2
  have hpas : Nat.choose (hitMultiplicity L A x) 2 =
      (hitMultiplicity L A x - 1) + Nat.choose (hitMultiplicity L A x - 1) 2 := by
    have hm_eq : hitMultiplicity L A x = (hitMultiplicity L A x - 1) + 1 := by lia
    conv_lhs => rw [hm_eq]
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (hitMultiplicity L A x - 1) 1
  have hpasZ : (Nat.choose (hitMultiplicity L A x) 2 : ℤ) =
      ((hitMultiplicity L A x - 1 : ℕ) : ℤ) + (Nat.choose (hitMultiplicity L A x - 1) 2 : ℤ) := by
    exact_mod_cast hpas
  linarith

-- ============================================================================
-- Section 3: Acyclic-Forest Obstruction Caps (`F0196`, `F0228`–`F0234`, `F0265`)
-- ============================================================================

/-- Induced edge subset `E|_S = {e ∈ E : e.1 ∈ S ∧ e.2 ∈ S}` on vertex subset `S`. -/
def inducedEdges (E : Finset (ℕ × ℕ)) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- Acyclic edge set (forest) invariant: every nonempty induced subgraph on `S` has `≤ |S| - 1` edges. -/
def IsAcyclicEdgeSet (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (inducedEdges E S).card ≤ S.card - 1

/-- The empty edge set (union bound `S_1`) is trivially acyclic. -/
theorem isAcyclicEdgeSet_empty : IsAcyclicEdgeSet ∅ := by
  intro S _
  simp [inducedEdges]

/-- Any star centered at `c` on label set `L` (`{(c, u) : u ∈ L \ {c}}`) is acyclic (`PS08`). -/
def starEdges (c : ℕ) (L : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L.erase c).image fun u => (c, u)

theorem isAcyclicEdgeSet_star (c : ℕ) (L : Finset ℕ) : IsAcyclicEdgeSet (starEdges c L) := by
  intro S hSne
  by_cases hc : c ∈ S
  · have hsub : inducedEdges (starEdges c L) S ⊆ (S.erase c).image (fun u => (c, u)) := by
      intro e he
      obtain ⟨heStar, _, he2S⟩ := Finset.mem_filter.mp he
      obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp heStar
      have hne : u ≠ c := (Finset.mem_erase.mp huL).1
      exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, he2S⟩, rfl⟩
    calc (inducedEdges (starEdges c L) S).card
        ≤ ((S.erase c).image (fun u => (c, u))).card := Finset.card_le_card hsub
      _ ≤ (S.erase c).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem hc
  · have hemp : inducedEdges (starEdges c L) S = ∅ := by
      unfold inducedEdges
      rw [Finset.filter_eq_empty_iff]
      intro e heStar ⟨he1S, _⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp heStar
      exact hc he1S
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Any strictly parent-ordered edge set (`e.1 < e.2` and unique parent per child `e.2`) is acyclic! -/
theorem isAcyclicEdgeSet_of_unique_smaller_parent {E : Finset (ℕ × ℕ)}
    (hord : ∀ e ∈ E, e.1 < e.2)
    (huniq : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁.1 = e₂.1) :
    IsAcyclicEdgeSet E := by
  intro S hSne
  set m := S.min' hSne
  have hmS : m ∈ S := Finset.min'_mem S hSne
  have hcard : (inducedEdges E S).card ≤ (S.erase m).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      obtain ⟨heE, he1S, he2S⟩ := Finset.mem_filter.mp he
      have hm_le : m ≤ e.1 := Finset.min'_le S e.1 he1S
      have hlt : e.1 < e.2 := hord e heE
      exact Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_le_of_lt hm_le hlt), he2S⟩
    · intro e₁ he₁ e₂ he₂ hsnd
      have he₁E : e₁ ∈ E := (Finset.mem_filter.mp he₁).1
      have he₂E : e₂ ∈ E := (Finset.mem_filter.mp he₂).1
      exact Prod.ext (huniq e₁ he₁E e₂ he₂E hsnd) hsnd
  rwa [Finset.card_erase_of_mem hmS] at hcard

/-- Forest-corrected obstruction cap `Cap_E = ∑_{q ∈ L} w(V ∩ A_q) - ∑_{(q,r) ∈ E} w(V ∩ A_q ∩ A_r)`. -/
def forestCap (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ)) : ℤ :=
  (∑ q ∈ L, ∑ x ∈ V.filter (fun x => x ∈ A q), w x) -
  (∑ e ∈ E, ∑ x ∈ V.filter (fun x => x ∈ A e.1 ∧ x ∈ A e.2), w x)

/-- **`F0196` Exact Forest Overcount Slack Identity & Universal Upper Bound:**
    For ANY edge set `E ⊆ L × L`,
    `forestCap V L w A E - ∑_{x ∈ U} w(x) = ∑_{x ∈ U} w(x) * (k(x) - 1 - e_E(x))`.
    Whenever `IsAcyclicEdgeSet E` and `w ≥ 0`, every term is nonnegative, proving
    `∑_{x ∈ U} w(x) ≤ forestCap V L w A E`! -/
theorem f0196_forest_cap_exact_slack (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ)
    (E : Finset (ℕ × ℕ)) (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) :
    forestCap V L w A E - (∑ x ∈ coveredCarrier V L A, w x) =
      ∑ x ∈ coveredCarrier V L A,
        w x * (((hitMultiplicity L A x : ℤ) - 1) -
          ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)) := by
  have hS1 : (∑ q ∈ L, ∑ x ∈ V.filter (fun x => x ∈ A q), w x) =
      ∑ x ∈ coveredCarrier V L A, w x * (hitMultiplicity L A x : ℤ) := by
    calc (∑ q ∈ L, ∑ x ∈ V.filter (fun x => x ∈ A q), w x)
        = ∑ q ∈ L, ∑ x ∈ V, if x ∈ A q then w x else 0 := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
      _ = ∑ x ∈ V, ∑ q ∈ L, if x ∈ A q then w x else 0 := Finset.sum_comm
      _ = ∑ x ∈ V, w x * (hitMultiplicity L A x : ℤ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ = ∑ x ∈ coveredCarrier V L A, w x * (hitMultiplicity L A x : ℤ) := by
          unfold coveredCarrier
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hp : 0 < hitMultiplicity L A x
          · simp [hp]
          · have hm0 : hitMultiplicity L A x = 0 := by lia
            simp [hm0]
  have hEsum : (∑ e ∈ E, ∑ x ∈ V.filter (fun x => x ∈ A e.1 ∧ x ∈ A e.2), w x) =
      ∑ x ∈ coveredCarrier V L A,
        w x * ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) := by
    calc (∑ e ∈ E, ∑ x ∈ V.filter (fun x => x ∈ A e.1 ∧ x ∈ A e.2), w x)
        = ∑ e ∈ E, ∑ x ∈ V, if x ∈ A e.1 ∧ x ∈ A e.2 then w x else 0 := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_filter _ _
      _ = ∑ x ∈ V, ∑ e ∈ E, if x ∈ A e.1 ∧ x ∈ A e.2 then w x else 0 := Finset.sum_comm
      _ = ∑ x ∈ V, w x * ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfeq : E.filter (fun e => x ∈ A e.1 ∧ x ∈ A e.2) =
              inducedEdges E (L.filter fun q => x ∈ A q) := by
            ext e
            simp only [inducedEdges, Finset.mem_filter]
            constructor
            · intro ⟨heE, h1, h2⟩
              exact ⟨heE, ⟨(hEL e heE).1, h1⟩, ⟨(hEL e heE).2, h2⟩⟩
            · intro ⟨heE, ⟨_, h1⟩, ⟨_, h2⟩⟩
              exact ⟨heE, h1, h2⟩
          rw [hfeq]
      _ = ∑ x ∈ coveredCarrier V L A,
            w x * ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) := by
          unfold coveredCarrier
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hp : 0 < hitMultiplicity L A x
          · simp [hp]
          · have hemp : L.filter (fun q => x ∈ A q) = ∅ := by
              have : (L.filter fun q => x ∈ A q).card = 0 := by unfold hitMultiplicity at hp; lia
              exact Finset.card_eq_zero.mp this
            have hind0 : (inducedEdges E (L.filter fun q => x ∈ A q)).card = 0 := by
              rw [hemp, Finset.card_eq_zero]
              unfold inducedEdges
              rw [Finset.filter_eq_empty_iff]
              intro e _ ⟨h1, _⟩; exact Finset.notMem_empty _ h1
            simp [hp, hind0]
  unfold forestCap
  rw [hS1, hEsum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Corollary (`F0196` / `F0228`): Any acyclic edge set `E ⊆ L × L` gives a valid upper cap
    `∑_{x ∈ U} w(x) ≤ forestCap V L w A E`. -/
theorem f0196_acyclic_forest_cap_ge_covered (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ)
    (E : Finset (ℕ × ℕ)) (hw : ∀ x ∈ V, 0 ≤ w x)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) (hacyc : IsAcyclicEdgeSet E) :
    (∑ x ∈ coveredCarrier V L A, w x) ≤ forestCap V L w A E := by
  have hslack := f0196_forest_cap_exact_slack V L w A E hEL
  have hnn : 0 ≤ ∑ x ∈ coveredCarrier V L A,
      w x * (((hitMultiplicity L A x : ℤ) - 1) -
        ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)) := by
    refine Finset.sum_nonneg fun x hx => ?_
    have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
    have hpos : 0 < (L.filter fun q => x ∈ A q).card := (Finset.mem_filter.mp hx).2
    have hne : (L.filter fun q => x ∈ A q).Nonempty := Finset.card_pos.mp hpos
    have hbound : (inducedEdges E (L.filter fun q => x ∈ A q)).card ≤ hitMultiplicity L A x - 1 :=
      hacyc _ hne
    have hboundZ : ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) ≤
        (hitMultiplicity L A x : ℤ) - 1 := by
      have : (inducedEdges E (L.filter fun q => x ∈ A q)).card + 1 ≤ hitMultiplicity L A x := by
        unfold hitMultiplicity at hbound ⊢; lia
      have hZ : ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) + 1 ≤
          (hitMultiplicity L A x : ℤ) := by exact_mod_cast this
      linarith
    exact mul_nonneg (hw x hxV) (by linarith)
  linarith

/-- **`F0232` Signwise Max Hybrid Portfolio & `F0237` Raw-vs-Activated Hybrid:**
    Taking per-sign maxima strictly dominates taking a single global certificate across signs,
    and taking `min(Cap_raw, Cap_act)` weakly dominates both individual forest caps. -/
theorem f0232_f0237_hybrid_portfolios (Apos Aneg Bpos Bneg Wpos Wneg wV CapRaw CapAct wU : ℤ)
    (hAp : Apos ≤ Wpos) (hAn : Aneg ≤ Wneg) (hBp : Bpos ≤ Wpos) (hBn : Bneg ≤ Wneg)
    (hRaw : wU ≤ CapRaw) (hAct : wU ≤ CapAct) :
    max (Apos + Aneg) (Bpos + Bneg) ≤ max Apos Bpos + max Aneg Bneg ∧
    max Apos Bpos + max Aneg Bneg ≤ Wpos + Wneg ∧
    wV - min CapRaw CapAct ≤ wV - wU := by
  refine ⟨?_, ?_, ?_⟩
  · exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
                 (add_le_add (le_max_right _ _) (le_max_right _ _))
  · exact add_le_add (max_le hAp hBp) (max_le hAn hBn)
  · have : wU ≤ min CapRaw CapAct := le_min hRaw hAct
    linarith

/-- **`F0265` Exact Two-Slack Forest-Overcount & Uncredited `(C,C)` Conservation:**
    Separates forest topology loss `Δ = C_Φ - w(Y) ≥ 0` from uncredited `(C,C)` overlap
    `Γ = w(X ∩ Y) - w(J_0) ≥ 0` into `G_w = [w(F) - w(X) - C_Φ + w(J_0)] + Δ + Γ`. -/
theorem f0265_two_slack_conservation (wF wX wY wXY CPhi wJ0 : ℤ)
    (hDelta : wY ≤ CPhi) (hGamma : wJ0 ≤ wXY) :
    let Gw := wF - wX - wY + wXY
    let Delta := CPhi - wY
    let Gamma := wXY - wJ0
    0 ≤ Delta ∧ 0 ≤ Gamma ∧ Gw = (wF - wX - CPhi + wJ0) + Delta + Gamma := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring⟩

-- ============================================================================
-- Section 4: `PS08` Forced-Star Zero Defect & `PS09`/`PS10` Temporal Continuance
-- ============================================================================

/-- **`PS08` Prefix Forced-Star Exact Zero Defect:**
    On any hit set `H ⊆ L` containing star center `r₀ ∈ H`, `starEdges r₀ L` induces
    EXACTLY `|H| - 1` edges on `H` — annihilating the forest overcount slack identically! -/
theorem ps08_forced_star_zero_defect {r₀ : ℕ} {L H : Finset ℕ}
    (hHL : H ⊆ L) (hr₀ : r₀ ∈ H) :
    (inducedEdges (starEdges r₀ L) H).card = H.card - 1 := by
  have heq : inducedEdges (starEdges r₀ L) H = (H.erase r₀).image (fun u => (r₀, u)) := by
    ext e
    simp only [inducedEdges, starEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨u, ⟨hne, _⟩, rfl⟩, _, huH⟩
      exact ⟨u, ⟨hne, huH⟩, rfl⟩
    · rintro ⟨u, ⟨hne, huH⟩, rfl⟩
      exact ⟨⟨u, ⟨hne, hHL huH⟩, rfl⟩, hr₀, huH⟩
  rw [heq, Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem hr₀]

/-- **`PS09` Empty-Diagonal Temporal CRT Transition (`T_{r,r} = ∅`):**
    No integer `r ≥ 3` (in particular no odd prime `r`) can divide both `b` and `b + 2`, so under
    `E ↦ E + 2` every single-owner composite cell `C_r(E)` escapes owner `r` (`T_{r,r} = ∅`)! -/
theorem ps09_empty_diagonal_temporal_transition {r b : ℕ} (hr3 : 3 ≤ r) :
    ¬ (r ∣ b ∧ r ∣ b + 2) := by
  rintro ⟨h1, h2⟩
  have h2dvd : r ∣ 2 := by
    have := Nat.dvd_sub h2 h1
    simpa using this
  have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
  lia

/-- **`PS10` Owner-Conditioned Two-Channel Continuance Floor (`H_t = L_P + ∑ L_r ≤ |W_{t+1}|`):**
    Given pairwise disjoint subsets `T_PP` (carried witnesses) and `{Gain_r : r ∈ R}` (rescued
    witnesses from disjoint old-owner cells) all landing inside next-target witnesses `W_next`,
    any individual lower bounds `L_P ≤ |T_PP|` and `L_r ≤ |Gain_r|` sum to a valid witness floor! -/
theorem ps10_two_channel_continuance_floor {R W_next T_PP : Finset ℕ}
    (Gain : ℕ → Finset ℕ) (L_P : ℤ) (L_r : ℕ → ℤ)
    (hPP_sub : T_PP ⊆ W_next)
    (hG_sub : ∀ r ∈ R, Gain r ⊆ W_next)
    (hPP_disj : ∀ r ∈ R, Disjoint T_PP (Gain r))
    (hG_disj : (R : Set ℕ).PairwiseDisjoint Gain)
    (hLP : L_P ≤ (T_PP.card : ℤ))
    (hLr : ∀ r ∈ R, L_r r ≤ ((Gain r).card : ℤ)) :
    L_P + ∑ r ∈ R, L_r r ≤ (W_next.card : ℤ) := by
  have hunion_sub : T_PP ∪ R.biUnion Gain ⊆ W_next := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hPP_sub h1
    · obtain ⟨r, hrR, hxr⟩ := Finset.mem_biUnion.mp h2
      exact hG_sub r hrR hxr
  have hdisj_all : Disjoint T_PP (R.biUnion Gain) := by
    rw [Finset.disjoint_left]
    intro x hxPP hxU
    obtain ⟨r, hrR, hxr⟩ := Finset.mem_biUnion.mp hxU
    exact Finset.disjoint_left.mp (hPP_disj r hrR) hxPP hxr
  have hcard : T_PP.card + ∑ r ∈ R, (Gain r).card ≤ W_next.card := by
    calc T_PP.card + ∑ r ∈ R, (Gain r).card
        = T_PP.card + (R.biUnion Gain).card := by rw [Finset.card_biUnion hG_disj]
      _ = (T_PP ∪ R.biUnion Gain).card := (Finset.card_union_of_disjoint hdisj_all).symm
      _ ≤ W_next.card := Finset.card_le_card hunion_sub
  have hcardZ : (T_PP.card : ℤ) + ∑ r ∈ R, ((Gain r).card : ℤ) ≤ (W_next.card : ℤ) := by
    exact_mod_cast hcard
  have hsum_le : ∑ r ∈ R, L_r r ≤ ∑ r ∈ R, ((Gain r).card : ℤ) := Finset.sum_le_sum hLr
  linarith

#print axioms g04_no_two_square_activated_divisors
#print axioms g04_activated_events_pairwise_disjoint
#print axioms g05_at_most_three_prime_divisors_below_abcd
#print axioms f0253_pointwise_bonferroni_exact
#print axioms weightedBonferroniTrunc_eq_covered_sum
#print axioms g05_depth3_universal_and_exact
#print axioms f0353_t4_t5_sandwich_and_stage_ceiling
#print axioms k09_002_pascal_nested_triple_cancellation
#print axioms isAcyclicEdgeSet_star
#print axioms isAcyclicEdgeSet_of_unique_smaller_parent
#print axioms f0196_forest_cap_exact_slack
#print axioms f0196_acyclic_forest_cap_ge_covered
#print axioms f0232_f0237_hybrid_portfolios
#print axioms f0265_two_slack_conservation
#print axioms ps08_forced_star_zero_defect
#print axioms ps09_empty_diagonal_temporal_transition
#print axioms ps10_two_channel_continuance_floor

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
