module

public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open scoped BigOperators
@[expose] public section

/-! # `42-M1b` — Pillar 34 (`v3.17.0`) `kFlex` Rank-Adaptive Bilateral Selector & Same-Arm LPF Bridge
Pure discrete (`ℕ`/`ℤ`, zero `ℝ`/`ℂ` imports, zero non-constructive choice, `LAW-1`–`LAW-5` clean)
formalization of Run 45 `W3` (`45-BILAT`, `R45-LEAN-01`) and Saito `v30` bilateral receivers:
1. **Section 1:** Physical product-horizon arm rank ceiling (`product_horizon_rank_le_and_exact_selector`),
   per-source cofactor-adaptive rank contraction (`cofactor_adaptive_rank_contraction`), exact `{0, 1}`
   bilateral `kFlex` selector product & `Finset` survivor sum, and nonnegative `gb4` bilateral majorant;
2. **Section 2:** Concrete physical arm rank ceilings `(3, 4)` (`E = 518,400`) & `(4, 5)` (`E = 250M`),
   cubic 3-factor collapse (`cubic_three_factor_collapse`), square-cutoff semiprime single-hit
   (`square_cutoff_semiprime_single_hit`), cubic-rough `rawLowerHit = sameArmLPFSlice` coincidence,
   and duplicate-elimination lift onto `#168`'s `bankRelativeSurv` and `physicalPAPASet`;
3. **Section 3:** Clearly labeled **Receipt arithmetic** for Saito `v30` prefix-difference credit
   (`C(59, 251) = 183`), Run 45 `W3` + Saito `v30` matched & peak `0%`-Z1 bilateral floors, and
   structured guardrails `R45-GUARD-W3-01..04`;
4. **Section 4:** Master bundle `KFlexBilateralAndSameArmLPFBundle` & unconditional proof. -/

/-! ## Section 1: Physical Product-Horizon Arm Rank Ceiling & Cofactor-Adaptive Contraction -/

private theorem prime_not_dvd_prod_of_ne {p : ℕ} (hp : p.Prime) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ p) → ¬ (p ∣ ∏ q ∈ S, q) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.prod_empty]; exact hp.not_dvd_one
  | @insert a s ha ih =>
      intro hS hd; rw [Finset.prod_insert ha] at hd
      exact (hp.dvd_mul.mp hd).elim
        (fun hpa => (hS a (Finset.mem_insert_self a s)).2
          ((Nat.prime_dvd_prime_iff_eq hp (hS a (Finset.mem_insert_self a s)).1).mp hpa).symm)
        (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

private theorem prime_finset_prod_dvd {x : ℕ} :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ x) → (∏ p ∈ T, p) ∣ x := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; rw [Finset.prod_empty]; exact one_dvd x
  | @insert a s ha ih =>
      intro hPr hdvd; rw [Finset.prod_insert ha]
      have ha_pr : a.Prime := hPr a (Finset.mem_insert_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
      have hnd : ¬ (a ∣ ∏ p ∈ s, p) := prime_not_dvd_prod_of_ne ha_pr s fun p hp =>
        ⟨hs_pr p hp, fun heq => ha (by rw [← heq]; exact hp)⟩
      exact (ha_pr.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd
        (hdvd a (Finset.mem_insert_self a s))
        (ih hs_pr fun p hp => hdvd p (Finset.mem_insert_of_mem hp))

private theorem finset_exists_subset_card_eq {α : Type} [DecidableEq α] :
    ∀ (s : Finset α) {k : ℕ}, k ≤ s.card → ∃ t ⊆ s, t.card = k := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro k hk; rw [Finset.card_empty] at hk
      exact ⟨∅, fun _ hx => hx, by rw [Finset.card_empty]; exact (Nat.eq_zero_of_le_zero hk).symm⟩
  | @insert a s ha ih =>
      intro k hk; rw [Finset.card_insert_of_notMem ha] at hk
      rcases Nat.lt_or_ge k (s.card + 1) with hlt | hge
      · obtain ⟨t, hts, htc⟩ := ih (Nat.le_of_lt_succ hlt)
        exact ⟨t, fun _ hx => Finset.mem_insert_of_mem (hts hx), htc⟩
      · have heq : k = s.card + 1 := Nat.le_antisymm hk hge
        exact ⟨insert a s, fun _ hx => hx, by rw [Finset.card_insert_of_notMem ha, heq]⟩

/-- Physical product-horizon arm rank ceiling: if every `(d + 1)`-subset of prime bank `P_early`
    has product strictly exceeding `U`, then every `1 ≤ x ≤ U` has rank `r ≤ d` in `P_early`,
    making `bonfPoly d r` an exact `{0, 1}` indicator `[r = 0]` (even for odd `d`). -/
theorem product_horizon_rank_le_and_exact_selector
    (P_early : Finset ℕ) (hPr : ∀ p ∈ P_early, p.Prime)
    (d U x : ℕ) (hx1 : 1 ≤ x) (hxU : x ≤ U)
    (hHor : ∀ T ⊆ P_early, T.card = d + 1 → U < ∏ p ∈ T, p) :
    let r := (P_early.filter (fun p => p ∣ x)).card
    r ≤ d ∧ bonfPoly d r = if r = 0 then 1 else 0 := by
  dsimp only; set F := P_early.filter (fun p => p ∣ x)
  have hle : F.card ≤ d := by
    rcases Nat.lt_or_ge d F.card with hgt | hle
    · exfalso
      obtain ⟨T, hTF, hTcard⟩ := finset_exists_subset_card_eq F (Nat.succ_le_of_lt hgt)
      have hTP : T ⊆ P_early := fun _ hp => (Finset.mem_filter.mp (hTF hp)).1
      have hprod_dvd : (∏ p ∈ T, p) ∣ x :=
        prime_finset_prod_dvd T (fun p hp => hPr p (hTP hp)) (fun _ hp => (Finset.mem_filter.mp (hTF hp)).2)
      exact Nat.not_le_of_gt (hHor T hTP hTcard) (le_trans (Nat.le_of_dvd hx1 hprod_dvd) hxU)
    · exact hle
  exact ⟨hle, bonfPoly_eq_zero_ind_of_le hle⟩

/-- Per-source cofactor-adaptive rank contraction: for any late prime `q ∉ P_early` dividing `x`
    with `q * q ≤ x ≤ U`, the cofactor `x / q` lies in `[1, U / q]`, preserves the exact early
    prime-divisor set `P_early.filter (· ∣ x)`, and inherits any tighter product-horizon ceiling
    `d_q` determined by `U / q`. -/
theorem cofactor_adaptive_rank_contraction
    (P_early : Finset ℕ) (hPr : ∀ p ∈ P_early, p.Prime)
    (q U x : ℕ) (hq : q.Prime) (hq_not : q ∉ P_early)
    (hq2 : q * q ≤ x) (hxU : x ≤ U) (hqx : q ∣ x) :
    1 ≤ x / q ∧ x / q ≤ U / q ∧
    P_early.filter (fun p => p ∣ x) = P_early.filter (fun p => p ∣ (x / q)) ∧
    (∀ d_q : ℕ, (∀ T ⊆ P_early, T.card = d_q + 1 → U / q < ∏ p ∈ T, p) →
      (P_early.filter (fun p => p ∣ x)).card ≤ d_q ∧
      bonfPoly d_q (P_early.filter (fun p => p ∣ x)).card =
        if (P_early.filter (fun p => p ∣ x)).card = 0 then 1 else 0) := by
  have hmul : q * (x / q) = x := Nat.mul_div_cancel' hqx
  have h1 : 1 ≤ x / q :=
    le_trans hq.one_le (Nat.le_of_mul_le_mul_left (by rw [hmul]; exact hq2) hq.pos)
  have hleU : x / q ≤ U / q := Nat.div_le_div_right hxU
  have hfilt : P_early.filter (fun p => p ∣ x) = P_early.filter (fun p => p ∣ (x / q)) := by
    ext p; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hpP, hpx⟩; refine ⟨hpP, ?_⟩; rw [← hmul] at hpx
      exact ((hPr p hpP).dvd_mul.mp hpx).elim
        (fun hpq => False.elim (hq_not (by
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hPr p hpP) hq).mp hpq
          rw [← heq]; exact hpP))) id
    · rintro ⟨hpP, hp_cof⟩; exact ⟨hpP, by rw [← hmul]; exact dvd_mul_of_dvd_right hp_cof q⟩
  refine ⟨h1, hleU, hfilt, fun d_q hHor_q => ?_⟩
  have hres :=
    product_horizon_rank_le_and_exact_selector P_early hPr d_q (U / q) (x / q) h1 hleU hHor_q
  dsimp only at hres; rw [← hfilt] at hres; exact hres

/-- Exact `{0, 1}` bilateral `kFlex` selector product: whenever `r_L ≤ d_L` and `r_U ≤ d_U`,
    `bonfPoly d_L r_L * bonfPoly d_U r_U` equals `[r_L = 0 ∧ r_U = 0]` (even for odd `d_L` or `d_U`). -/
theorem bilateral_kFlex_exact_selector_product {d_L d_U r_L r_U : ℕ}
    (hL : r_L ≤ d_L) (hU : r_U ≤ d_U) :
    bonfPoly d_L r_L * bonfPoly d_U r_U = if r_L = 0 ∧ r_U = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos r_L with rfl | hLp
  · rcases Nat.eq_zero_or_pos r_U with rfl | hUp
    · rw [bonfPoly_zero_right, bonfPoly_zero_right]; simp only [and_self, ↓reduceIte, mul_one]
    · rw [bonfPoly_zero_right, bonfPoly_eq_zero_ind_of_le hU]
      simp only [Nat.ne_of_gt hUp, and_false, ↓reduceIte, mul_zero]
  · rw [bonfPoly_eq_zero_ind_of_le hL]; simp only [Nat.ne_of_gt hLp, false_and, ↓reduceIte, zero_mul]

/-- Nonnegativity of the exact bilateral `kFlex` selector product for any `r_L ≤ d_L`, `r_U ≤ d_U`. -/
theorem bilateral_kFlex_exact_selector_nonneg {d_L d_U r_L r_U : ℕ}
    (hL : r_L ≤ d_L) (hU : r_U ≤ d_U) :
    0 ≤ bonfPoly d_L r_L * bonfPoly d_U r_U := by
  rw [bilateral_kFlex_exact_selector_product hL hU]
  rcases Nat.eq_zero_or_pos r_L with rfl | hLp
  · rcases Nat.eq_zero_or_pos r_U with rfl | hUp
    · simp only [and_self, ↓reduceIte]; exact zero_le_one
    · simp only [Nat.ne_of_gt hUp, and_false, ↓reduceIte, le_rfl]
  · simp only [Nat.ne_of_gt hLp, false_and, ↓reduceIte, le_rfl]

/-- `Finset` exact `kFlex` survivor sum: under uniform rank ceilings `r_L x ≤ d_L` and `r_U x ≤ d_U`,
    summing `bonfPoly d_L (r_L x) * bonfPoly d_U (r_U x)` recovers the exact both-arm clear count. -/
theorem bilateral_kFlex_finset_sum_eq_card {α : Type} (S : Finset α)
    (d_L d_U : ℕ) (r_L r_U : α → ℕ)
    (hL : ∀ x ∈ S, r_L x ≤ d_L) (hU : ∀ x ∈ S, r_U x ≤ d_U) :
    (∑ x ∈ S, bonfPoly d_L (r_L x) * bonfPoly d_U (r_U x)) =
      ((S.filter (fun x => r_L x = 0 ∧ r_U x = 0)).card : ℤ) := by
  calc
    (∑ x ∈ S, bonfPoly d_L (r_L x) * bonfPoly d_U (r_U x))
        = ∑ x ∈ S, (if r_L x = 0 ∧ r_U x = 0 then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun x hx => bilateral_kFlex_exact_selector_product (hL x hx) (hU x hx)
    _ = ((S.filter (fun x => r_L x = 0 ∧ r_U x = 0)).card : ℤ) := by rw [Finset.sum_boole]

/-- Nonnegative degree-4 (`gb4`) bilateral majorant via `#168`, with exact clearing identity
    `576 * (bonfPoly 4 a * bonfPoly 4 b) = gb4Scaled a * gb4Scaled b`. -/
theorem bonfPoly_four_bilateral_majorant (a b : ℕ) :
    0 ≤ bonfPoly 4 a * bonfPoly 4 b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ bonfPoly 4 a * bonfPoly 4 b ∧
    576 * (bonfPoly 4 a * bonfPoly 4 b) = gb4Scaled a * gb4Scaled b := by
  have h := bonfPoly_even_bilateral_nonneg 2 2 a b
  have h4 : 2 * 2 = 4 := rfl; rw [h4] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [← twentyfour_mul_bonfPoly_four a, ← twentyfour_mul_bonfPoly_four b]; ring

/-! ## Section 2: Concrete Physical Arm Rank Ceilings, Semiprime Single-Hit & Same-Arm LPF Lift -/

/-- Concrete physical product-horizon arm rank ceilings `(d_L, d_U) = (3, 4)` on `E = 518,400`
    (`[30031, 150149]`, upper `[368251, 488369]`) and `(4, 5)` on `E = 250,000,000`
    (`[510511, 600599]`, upper `[249399401, 249489489]`). -/
def PhysicalArmRankCeilingsE518400AndE250M : Prop :=
  ((518400 : ℕ) - 30031 = 488369 ∧ (518400 : ℕ) - 150149 = 368251 ∧
    17 * 19 * 23 = (7429 : ℕ) ∧ (7429 : ℕ) ≤ 150149 ∧ (150149 : ℕ) < 17 * 19 * 23 * 29 ∧
    17 * 19 * 23 * 29 = (215441 : ℕ) ∧ (215441 : ℕ) ≤ 488369 ∧
    (488369 : ℕ) < 17 * 19 * 23 * 29 * 31) ∧
  ((250000000 : ℕ) - 510511 = 249489489 ∧ (250000000 : ℕ) - 600599 = 249399401 ∧
    19 * 23 * 29 * 31 = (392863 : ℕ) ∧ (392863 : ℕ) ≤ 600599 ∧
    (600599 : ℕ) < 19 * 23 * 29 * 31 * 37 ∧
    19 * 23 * 29 * 31 * 37 = (14535931 : ℕ) ∧ (14535931 : ℕ) ≤ 249489489 ∧
    (249489489 : ℕ) < 19 * 23 * 29 * 31 * 37 * 41)

theorem physical_arm_rank_ceilings_E518400_and_E250M : PhysicalArmRankCeilingsE518400AndE250M := by
  unfold PhysicalArmRankCeilingsE518400AndE250M; norm_num

/-- Cubic 3-factor collapse: any ordered triple `1 ≤ p ≤ q ≤ r` with `x = p * q * r` obeys
    `p * p * p ≤ x`, so `x < p * p * p` rules out 3-factor composites with LPF `p`. -/
theorem cubic_three_factor_collapse {p q r x : ℕ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hx : x = p * q * r) :
    p * p * p ≤ x := by
  rw [hx]
  exact Nat.le_of_mul_le_mul_left
    (Nat.mul_le_mul_left p (Nat.mul_le_mul (Nat.mul_le_mul_left p hpq) (le_trans hpq hqr))) hp1

/-- Square-cutoff semiprime single-hit theorem: if `p` is the least prime factor of `x` in the
    cubic-collapse regime `p * p ≤ x < p * p * p`, then `x / p` is prime with `p ≤ x / p`, and
    `p` is the unique prime `q` obeying `q ∣ x` and `q * q ≤ x`. -/
theorem square_cutoff_semiprime_single_hit {p x : ℕ}
    (hp : p.Prime) (hpx : p ∣ x) (hsq : p * p ≤ x) (hcub : x < p * p * p)
    (hlpf : ∀ q : ℕ, q.Prime → q < p → ¬ (q ∣ x)) :
    (x / p).Prime ∧ p ≤ x / p ∧ (∀ q : ℕ, q.Prime → q ∣ x → q * q ≤ x → q = p) := by
  have hmul : p * (x / p) = x := Nat.mul_div_cancel' hpx
  have hp_le_cof : p ≤ x / p := Nat.le_of_mul_le_mul_left (by rw [hmul]; exact hsq) hp.pos
  have hcof_lt : x / p < p * p := by
    rcases Nat.lt_or_ge (x / p) (p * p) with hlt | hge
    · exact hlt
    · exfalso
      have hge3 : p * p * p ≤ x := by
        calc p * p * p = p * (p * p) := Nat.mul_assoc p p p
          _ ≤ p * (x / p) := Nat.mul_le_mul_left p hge
          _ = x := hmul
      exact Nat.not_le_of_gt hcub hge3
  have hcof_pr : (x / p).Prime := by
    have hu2 : 2 ≤ x / p := le_trans hp.two_le hp_le_cof
    match Nat.decidablePrime (x / p) with
    | Decidable.isTrue hpr => exact hpr
    | Decidable.isFalse hnp =>
        exfalso
        have hr_pr : (x / p).minFac.Prime :=
          Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hu2))
        have hr_sq : (x / p).minFac * (x / p).minFac ≤ x / p := by
          have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hu2) hnp
          rwa [pow_two] at h
        have hr_dvd_x : (x / p).minFac ∣ x :=
          dvd_trans (Nat.minFac_dvd (x / p)) ⟨p, by rw [Nat.mul_comm, hmul]⟩
        rcases Nat.lt_or_ge (x / p).minFac p with hlt | hge
        · exact hlpf (x / p).minFac hr_pr hlt hr_dvd_x
        · exact Nat.not_le_of_gt hcof_lt (le_trans (Nat.mul_le_mul hge hge) hr_sq)
  refine ⟨hcof_pr, hp_le_cof, fun q hq hqx hqsq => ?_⟩
  rw [← hmul] at hqx
  exact (hq.dvd_mul.mp hqx).elim (fun hqp => (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
    (fun hqu => by
      have hq_eq : q = x / p := (Nat.prime_dvd_prime_iff_eq hq hcof_pr).mp hqu
      have hmul_q : q * p = x := by rw [Nat.mul_comm, hq_eq, hmul]
      have hq_le_p : q ≤ p := Nat.le_of_mul_le_mul_left (by rw [hmul_q]; exact hqsq) hq.pos
      have hp_le_q : p ≤ q := by rw [hq_eq]; exact hp_le_cof
      exact Nat.le_antisymm hq_le_p hp_le_q)

/-- In the `q_0`-rough cubic-collapse regime (`∀ x ∈ S, x < q_0^3` with all prime factors `≥ q_0`),
    `sameArmLPFSlice S P_late p` coincides identically with `rawLowerHit S p` (zero duplicate hits,
    as attained at `E = 518,400`, `q_A = 73`, `q_0 = 79`, `488369 < 79^3 = 493039`). -/
theorem rawLowerHit_eq_sameArmLPFSlice_of_cubic_rough
    (S P_late : Finset ℕ) (q_0 p : ℕ) (hp : p.Prime)
    (hP_pr : ∀ q ∈ P_late, q.Prime)
    (hrough : ∀ x ∈ S, ∀ r : ℕ, r.Prime → r ∣ x → q_0 ≤ r)
    (hcub : ∀ x ∈ S, x < q_0 * q_0 * q_0) :
    sameArmLPFSlice S P_late p = rawLowerHit S p := by
  ext x; simp only [sameArmLPFSlice, rawLowerHit, Finset.mem_filter]; constructor
  · rintro ⟨hxS, hpx, hsq, _⟩; exact ⟨hxS, hpx, hsq⟩
  · rintro ⟨hxS, hpx, hsq⟩; refine ⟨hxS, hpx, hsq, fun q hqP hqp hqx => ?_⟩
    have hq_pr : q.Prime := hP_pr q hqP
    have hcop : Nat.Coprime q p := hq_pr.coprime_iff_not_dvd.mpr fun hqp_dvd =>
      Nat.ne_of_lt hqp ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hqp_dvd)
    obtain ⟨k, hxk⟩ := hcop.mul_dvd_of_dvd_of_dvd hqx hpx
    have hk_ne0 : k ≠ 0 := fun hk0 => by
      rw [hk0, Nat.mul_zero] at hxk; rw [hxk] at hsq
      exact Nat.not_le_of_gt (Nat.mul_pos hp.pos hp.pos) hsq
    have hk_ne1 : k ≠ 1 := fun hk1 => by
      rw [hk1, Nat.mul_one] at hxk
      have hsq' : p * p ≤ p * q := by rw [Nat.mul_comm p q, ← hxk]; exact hsq
      exact Nat.not_le_of_gt hqp (Nat.le_of_mul_le_mul_left hsq' hp.pos)
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · exact False.elim (hk_ne0 h0)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
        · exact False.elim (hk_ne1 h1.symm)
        · exact Nat.succ_le_of_lt hgt1
    have hr_dvd_x : k.minFac ∣ x :=
      dvd_trans (Nat.minFac_dvd k) (by rw [hxk]; exact dvd_mul_left k (q * p))
    have hq0_le_k : q_0 ≤ k := le_trans (hrough x hxS k.minFac (Nat.minFac_prime hk_ne1) hr_dvd_x)
      (Nat.le_of_dvd (lt_of_lt_of_le (Nat.succ_pos 1) hk2) (Nat.minFac_dvd k))
    have hge : q_0 * q_0 * q_0 ≤ x := by
      rw [hxk]; exact Nat.mul_le_mul (Nat.mul_le_mul (hrough x hxS q hq_pr hqx) (hrough x hxS p hp hpx)) hq0_le_k
    exact Nat.not_le_of_gt (hcub x hxS) hge

/-- Same-arm LPF owner slicing eliminates duplicate hits via `#168`'s `sameArmLPFSlice_card_le_raw`
    and lifts the `#168` `bankRelativeSurv_owner_plus_credit_lower_bound` floor above the raw floor. -/
theorem sameArmLPF_eliminates_duplicates (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ)
    (credit : ℕ) (hcr : credit ≤ (lateCompL S P_late ∩ lateCompU S E P_late).card) :
    (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) ≤ ∑ p ∈ P_late, (rawLowerHit S p).card ∧
    (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) ≤ ∑ p ∈ P_late, (rawUpperHit S E p).card ∧
    S.card - ((∑ p ∈ P_late, (rawLowerHit S p).card) + (∑ p ∈ P_late, (rawUpperHit S E p).card)) ≤
      S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
        (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ∧
    S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤ (bankRelativeSurv S E P_late).card := by
  have hL : (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) ≤ ∑ p ∈ P_late, (rawLowerHit S p).card :=
    Finset.sum_le_sum fun p _ => sameArmLPFSlice_card_le_raw S P_late p
  have hU : (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) ≤ ∑ p ∈ P_late, (rawUpperHit S E p).card :=
    Finset.sum_le_sum fun p _ => upperArmLPFSlice_card_le_raw S E P_late p
  have hlift := le_trans (Nat.sub_le_sub_left (Nat.add_le_add hL hU) S.card)
    (Nat.sub_le_sub_right (Nat.le_add_right S.card credit) _)
  exact ⟨hL, hU, hlift, bankRelativeSurv_owner_plus_credit_lower_bound S E P_late credit hcr⟩

/-- Under `#168` physical bank completeness, the same-arm LPF owner + credit floor lower-bounds
    physical `PA–PA` prime-pair cardinality `(physicalPAPASet S E).card`. -/
theorem sameArmLPF_physical_PA_PA_lower_bound (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ)
    (hP2 : ∀ p ∈ P_late, 2 ≤ p) (hcomp : PhysicalCompleteBank S E P_late)
    (credit : ℕ) (hcr : credit ≤ (lateCompL S P_late ∩ lateCompU S E P_late).card) :
    S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤ (physicalPAPASet S E).card := by
  rw [← bankRelativeSurv_eq_physical_PA_PA_of_complete S E P_late hP2 hcomp]
  exact bankRelativeSurv_owner_plus_credit_lower_bound S E P_late credit hcr

/-! ## Section 3: Receipt Arithmetic (`R45-W3` + Saito `v30`) & Guardrails `R45-GUARD-W3-01..04` -/

/-- **Receipt arithmetic** (strictly distinct from the discharged physical theorems in Sections 1–2):
    Saito `v30` prefix-difference credit `C(59, 251) = 183` on `E = 250,000,000`, lifting `-141 → +42 ≤ 601`. -/
theorem saito_prefix_difference_credit_receipt_E250M :
    ((1460 : ℤ) - 2852 + 1575 = 183) ∧ ((-141 : ℤ) + 183 = 42) ∧ (42 ≤ (601 : ℤ)) := by
  norm_num

/-- **Receipt arithmetic** predicate collecting Run 45 `W3` and Saito `v30` matched & peak `0%`-Z1
    bilateral floors on `E = 518,400` (`W = 2925, R = 15840`) and `E = 250,000,000` (`W = 601, R = 5238`). -/
def Run45W3AndSaitoV30Bilateral0PctZ1Receipts : Prop :=
  ((7638 : ℤ) - 5825 = 1813 ∧ (7638 : ℤ) - 5867 = 1771 ∧ (5867 : ℤ) - 5825 = 42 ∧
    (1666 : ℤ) < 1771 ∧ (1771 : ℤ) < 1813 ∧ (1813 : ℤ) ≤ 2925 ∧
    (2285 : ℤ) ≤ 2292 ∧ (2292 : ℤ) ≤ 2925 ∧ (2925 : ℤ) - 2292 = 633 ∧
    (6157 : ℤ) - 3824 = 2333 ∧ (2333 : ℤ) ≤ 2925 ∧ (488369 : ℕ) < 79 * 79 * 79) ∧
  ((2324 : ℤ) - 2218 = 106 ∧ (0 : ℤ) < 106 ∧ (2618 : ℤ) - 2218 = 400 ∧
    (2324 : ℤ) - 2618 = -294 ∧ (0 : ℤ) < 63 ∧ (63 : ℤ) < 106 ∧ (106 : ℤ) ≤ 601 ∧
    (2011 : ℤ) - 1766 = 245 ∧ (1926 : ℤ) - 1647 = 279 ∧
    (331 : ℤ) ≤ 334 ∧ (334 : ℤ) ≤ 601 ∧ (601 : ℤ) - 334 = 267 ∧
    (1217 : ℤ) - 673 = 544 ∧ (1217 : ℤ) - 679 = 538 ∧ (538 : ℤ) < 544 ∧ (544 : ℤ) ≤ 601)

/-- **Receipt arithmetic** verification of `Run45W3AndSaitoV30Bilateral0PctZ1Receipts`. -/
theorem run45_w3_and_saito_v30_bilateral_0pct_z1_receipts :
    Run45W3AndSaitoV30Bilateral0PctZ1Receipts := by
  unfold Run45W3AndSaitoV30Bilateral0PctZ1Receipts; norm_num

/-- `R45-GUARD-W3-01`: exact `#168` conditional residual receiver plus `5/5`-scale **Receipt arithmetic**. -/
def GuardR45W301 : Prop :=
  (∀ {α : Type} [DecidableEq α] (S B O : Finset α), O ⊆ S →
    (S \ B).card - (O \ B).card = (S \ (B ∪ O)).card) ∧
  ((88 : ℕ) - 25 = 63 ∧ (63 : ℕ) - 27 = 36 ∧ (27 : ℕ) < 63 ∧ (0 : ℕ) < 36 ∧
    (480 : ℕ) - 36 = 444 ∧ (444 : ℕ) - 305 = 139 ∧ (305 : ℕ) < 444 ∧ (0 : ℕ) < 139 ∧
    (15840 : ℕ) - 1864 = 13976 ∧ (13976 : ℕ) - 11051 = 2925 ∧ (11051 : ℕ) < 13976 ∧ (0 : ℕ) < 2925 ∧
    (5760 : ℕ) - 340 = 5420 ∧ (5420 : ℕ) - 4573 = 847 ∧ (4573 : ℕ) < 5420 ∧ (0 : ℕ) < 847 ∧
    (5238 : ℕ) - 553 = 4685 ∧ (4685 : ℕ) - 4084 = 601 ∧ (4084 : ℕ) < 4685 ∧ (0 : ℕ) < 601)

theorem guard_R45_W3_01 : GuardR45W301 :=
  ⟨fun S B O hO => conditional_residual_card S B O hO, by norm_num⟩

/-- `R45-GUARD-W3-02`: nonnegative `gb4` bilateral majorant plus `gb4 + QF` **Receipt arithmetic**. -/
def GuardR45W302 : Prop :=
  (∀ a b : ℕ, 0 ≤ bonfPoly 4 a * bonfPoly 4 b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ bonfPoly 4 a * bonfPoly 4 b) ∧
  ((1733 : ℤ) - 1691 = 42 ∧ (1812 : ℤ) - 1770 = 42 ∧ (2285 : ℤ) ≤ 2925 ∧
    (63 : ℤ) - (-337 : ℤ) = 400 ∧ (106 : ℤ) - (-294 : ℤ) = 400 ∧
    (-389 : ℤ) < 0 ∧ (0 : ℤ) < 63 ∧ (331 : ℤ) ≤ 601)

theorem guard_R45_W3_02 : GuardR45W302 :=
  ⟨fun a b => ⟨(bonfPoly_four_bilateral_majorant a b).1, (bonfPoly_four_bilateral_majorant a b).2.1⟩,
   by norm_num⟩

/-- `R45-GUARD-W3-03`: exact bilateral `kFlex` selector under `(d_L, d_U)` plus **Receipt arithmetic**. -/
def GuardR45W303 : Prop :=
  (∀ d_L d_U r_L r_U : ℕ, r_L ≤ d_L → r_U ≤ d_U →
    bonfPoly d_L r_L * bonfPoly d_U r_U = if r_L = 0 ∧ r_U = 0 then 1 else 0) ∧
  ((150149 : ℕ) < 17 * 19 * 23 * 29 ∧ (488369 : ℕ) < 17 * 19 * 23 * 29 * 31 ∧
    (600599 : ℕ) < 19 * 23 * 29 * 31 * 37 ∧ (249489489 : ℕ) < 19 * 23 * 29 * 31 * 37 * 41 ∧
    (1666 : ℤ) < 1813 ∧ (1813 : ℤ) ≤ 2292 ∧ (2292 : ℤ) ≤ 2333 ∧ (2333 : ℤ) ≤ 2925 ∧
    (0 : ℤ) < 106 ∧ (106 : ℤ) ≤ 334 ∧ (334 : ℤ) ≤ 544 ∧ (544 : ℤ) ≤ 601)

theorem guard_R45_W3_03 : GuardR45W303 :=
  ⟨fun _ _ _ _ hL hU => bilateral_kFlex_exact_selector_product hL hU, by norm_num⟩

/-- `R45-GUARD-W3-04`: honest relaxation boundary — `#168` OMC overlap conservation plus
    head-only strip / `deg-1 R_pd` saturation & `|CC_{Q_B}|` **Receipt arithmetic**. -/
def GuardR45W304 : Prop :=
  (∀ (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ),
    (bankRelativeSurv S E P_late).card +
      (∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card) =
    S.card + (lateCompL S P_late ∩ lateCompU S E P_late).card) ∧
  ((15840 : ℕ) < 23013 ∧ (23013 : ℕ) + 463 = 23476 ∧
    (2925 : ℤ) - 1813 = 1112 ∧ (2925 : ℤ) - 2292 = 633 ∧
    (5238 : ℕ) < 9889 ∧ (9889 : ℕ) + 1084 = 10973 ∧
    (601 : ℤ) - (-141 : ℤ) = 742 ∧ (601 : ℤ) - 106 = 495 ∧
    (601 : ℤ) - 334 = 267 ∧ (601 : ℤ) - 544 = 57)

theorem guard_R45_W3_04 : GuardR45W304 :=
  ⟨bankRelativeSurv_omc_overlap_conservation, by norm_num⟩

/-- Structured certification binding all four `R45-GUARD-W3-01..04` guardrails. -/
theorem r45_guard_w3_01_to_04_certified :
    GuardR45W301 ∧ GuardR45W302 ∧ GuardR45W303 ∧ GuardR45W304 :=
  ⟨guard_R45_W3_01, guard_R45_W3_02, guard_R45_W3_03, guard_R45_W3_04⟩

/-! ## Section 4: Master Bundle `KFlexBilateralAndSameArmLPFBundle` -/

/-- Master pure-discrete `42-M1b` Pillar 34 bundle unifying Sections 1–3. -/
def KFlexBilateralAndSameArmLPFBundle : Prop :=
  (∀ (P_early : Finset ℕ), (∀ p ∈ P_early, p.Prime) → ∀ d U x : ℕ, 1 ≤ x → x ≤ U →
    (∀ T ⊆ P_early, T.card = d + 1 → U < ∏ p ∈ T, p) →
    (P_early.filter (fun p => p ∣ x)).card ≤ d ∧
    bonfPoly d (P_early.filter (fun p => p ∣ x)).card =
      if (P_early.filter (fun p => p ∣ x)).card = 0 then 1 else 0) ∧
  (∀ (P_early : Finset ℕ), (∀ p ∈ P_early, p.Prime) → ∀ q U x : ℕ,
    q.Prime → q ∉ P_early → q * q ≤ x → x ≤ U → q ∣ x →
    1 ≤ x / q ∧ x / q ≤ U / q ∧
    P_early.filter (fun p => p ∣ x) = P_early.filter (fun p => p ∣ (x / q)) ∧
    (∀ d_q : ℕ, (∀ T ⊆ P_early, T.card = d_q + 1 → U / q < ∏ p ∈ T, p) →
      (P_early.filter (fun p => p ∣ x)).card ≤ d_q ∧
      bonfPoly d_q (P_early.filter (fun p => p ∣ x)).card =
        if (P_early.filter (fun p => p ∣ x)).card = 0 then 1 else 0)) ∧
  (∀ d_L d_U r_L r_U : ℕ, r_L ≤ d_L → r_U ≤ d_U →
    bonfPoly d_L r_L * bonfPoly d_U r_U = (if r_L = 0 ∧ r_U = 0 then 1 else 0) ∧
    0 ≤ bonfPoly d_L r_L * bonfPoly d_U r_U) ∧
  (∀ {α : Type} (S : Finset α) (d_L d_U : ℕ) (r_L r_U : α → ℕ),
    (∀ x ∈ S, r_L x ≤ d_L) → (∀ x ∈ S, r_U x ≤ d_U) →
    (∑ x ∈ S, bonfPoly d_L (r_L x) * bonfPoly d_U (r_U x)) =
      ((S.filter (fun x => r_L x = 0 ∧ r_U x = 0)).card : ℤ)) ∧
  (∀ a b : ℕ, 0 ≤ bonfPoly 4 a * bonfPoly 4 b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ bonfPoly 4 a * bonfPoly 4 b ∧
    576 * (bonfPoly 4 a * bonfPoly 4 b) = gb4Scaled a * gb4Scaled b) ∧
  PhysicalArmRankCeilingsE518400AndE250M ∧
  (∀ p q r x : ℕ, 1 ≤ p → p ≤ q → q ≤ r → x = p * q * r → p * p * p ≤ x) ∧
  (∀ p x : ℕ, p.Prime → p ∣ x → p * p ≤ x → x < p * p * p →
    (∀ q : ℕ, q.Prime → q < p → ¬ (q ∣ x)) →
    (x / p).Prime ∧ p ≤ x / p ∧ (∀ q : ℕ, q.Prime → q ∣ x → q * q ≤ x → q = p)) ∧
  (∀ (S P_late : Finset ℕ) (q_0 p : ℕ), p.Prime → (∀ q ∈ P_late, q.Prime) →
    (∀ x ∈ S, ∀ r : ℕ, r.Prime → r ∣ x → q_0 ≤ r) → (∀ x ∈ S, x < q_0 * q_0 * q_0) →
    sameArmLPFSlice S P_late p = rawLowerHit S p) ∧
  (∀ (S : Finset ℕ) (E : ℕ) (P_late : Finset ℕ) (credit : ℕ),
    credit ≤ (lateCompL S P_late ∩ lateCompU S E P_late).card →
    S.card - ((∑ p ∈ P_late, (rawLowerHit S p).card) + (∑ p ∈ P_late, (rawUpperHit S E p).card)) ≤
      S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
        (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ∧
    S.card + credit - ((∑ p ∈ P_late, (sameArmLPFSlice S P_late p).card) +
      (∑ p ∈ P_late, (upperArmLPFSlice S E P_late p).card)) ≤ (bankRelativeSurv S E P_late).card) ∧
  (((1460 : ℤ) - 2852 + 1575 = 183) ∧ ((-141 : ℤ) + 183 = 42) ∧ (42 ≤ (601 : ℤ))) ∧
  Run45W3AndSaitoV30Bilateral0PctZ1Receipts ∧
  GuardR45W301 ∧ GuardR45W302 ∧ GuardR45W303 ∧ GuardR45W304

/-- Unconditional pure-discrete proof of `KFlexBilateralAndSameArmLPFBundle`. -/
theorem kFlexBilateralAndSameArmLPFBundle_holds : KFlexBilateralAndSameArmLPFBundle :=
  ⟨product_horizon_rank_le_and_exact_selector,
   cofactor_adaptive_rank_contraction,
   fun _ _ _ _ hL hU =>
     ⟨bilateral_kFlex_exact_selector_product hL hU, bilateral_kFlex_exact_selector_nonneg hL hU⟩,
   fun S d_L d_U r_L r_U hL hU => bilateral_kFlex_finset_sum_eq_card S d_L d_U r_L r_U hL hU,
   bonfPoly_four_bilateral_majorant,
   physical_arm_rank_ceilings_E518400_and_E250M,
   fun _ _ _ _ hp1 hpq hqr hx => cubic_three_factor_collapse hp1 hpq hqr hx,
   fun _ _ hp hpx hsq hcub hlpf => square_cutoff_semiprime_single_hit hp hpx hsq hcub hlpf,
   rawLowerHit_eq_sameArmLPFSlice_of_cubic_rough,
   fun S E P_late credit hcr =>
     ⟨(sameArmLPF_eliminates_duplicates S E P_late credit hcr).2.2.1,
      (sameArmLPF_eliminates_duplicates S E P_late credit hcr).2.2.2⟩,
   saito_prefix_difference_credit_receipt_E250M,
   run45_w3_and_saito_v30_bilateral_0pct_z1_receipts,
   guard_R45_W3_01, guard_R45_W3_02, guard_R45_W3_03, guard_R45_W3_04⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexRankAdaptiveBilateralAndSameArmLPFBridge
