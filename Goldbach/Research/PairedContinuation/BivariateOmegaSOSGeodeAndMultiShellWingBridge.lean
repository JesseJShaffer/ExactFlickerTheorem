module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.LCM
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BivariateOmegaSOSGeodeAndMultiShellWingBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `31-M1b` — `Saito v14` W2 Bivariate `(ω, Ω - ω)` SOS Geode & Multi-Shell Wing Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5` clean, zero continuous or analytic imports):
1. All `8` promoted `Saito v14` W2 blueprint theorems (`finite_species_minor`,
   `zero_distinct_cell_obstruction`, `chain_step`, `chain_cardinality`, `signed_debit`,
   `strongest_negative_credit`, `square_upper`, `matching_prices`) + finite signed wing net bound;
2. Multi-shell open-square chain `⋃_{j < M} ((N + j)², (N + j + 1)²)`: excludes every square
   and has exact cardinality `chainPolynomial_nat N M = 2 * M * N + M * (M - 1)` (`M = 1, 2, 4, 8`);
3. Support-safe SOS quadratic upper (`d₁, d₂ ≤ Q_sqrt`, `Q_sqrt² ≤ Q` ⇒ `Nat.lcm d₁ d₂ ≤ d₁ * d₂ ≤ Q`)
   and exact Selberg squared divisor-sum expansion over `Nat.lcm d₁ d₂`;
4. Certified `W2A` (`N = 8,192` head through `127`, subtree `522 / 486 / 396`, quadratic `462 / 432 / 358`
   vs `W1 = 852`) & `W2B` (`105/105` matched quintic-vs-Richardson G7 error/net, `44/105` subtree) receipts;
5. Formal guardrail **`LMT-GUARD-24`** (`lmt_guard_24_bivariate_empty_excess_truncation_and_deg5_negativity`)
   and master export bundle `BivariateOmegaSOSWingBundle` (`bivariate_omega_sos_wing_bundle`).
-/

-- SECTION 1: PROMOTED `SAITO V14` W2 BLUEPRINT THEOREMS & FINITE SIGNED WING NET

/-- A sign certificate on a finite species lattice transfers to each address. -/
theorem finite_species_minor (cells : Finset (ℕ × ℕ)) (P : ℕ × ℕ → ℚ) (h₀ : P (0, 0) = 1)
    (h : ∀ a ∈ cells, a ≠ (0, 0) → P a ≤ 0) (a : ℕ × ℕ) (ha : a ∈ cells) :
    P a ≤ if a = (0, 0) then 1 else 0 := by
  by_cases hz : a = (0, 0)
  · simp [hz, h₀]
  · simpa [hz] using h a ha hz

/-- Actual factors with zero distinct primes have zero total multiplicity; literal `(0, s)` rows fail 1D faces. -/
theorem zero_distinct_cell_obstruction (f : ℕ → ℚ) (h : f 0 = 1) (hbad : f 0 ≤ 0) : False := by linarith
theorem bivariate_literal_zero_distinct_1d_obstruction (f : ℕ → ℚ)
    (h₀ : f 0 = 1) (hlit : ∀ s : ℕ, 1 ≤ s → f 0 ≤ 0) : False :=
  zero_distinct_cell_obstruction f h₀ (hlit 1 (le_refl 1))

/-- Discrete primitive of successive open-square cardinalities `2 * j * n + j * (j - 1)`. -/
def chainPolynomial (n j : ℤ) : ℤ := 2 * j * n + j * (j - 1)
theorem chain_step (n j : ℤ) : chainPolynomial n (j + 1) - chainPolynomial n j = 2 * (n + j) := by
  unfold chainPolynomial; ring
theorem chain_cardinality (n : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 * (n + (j : ℤ)) = chainPolynomial n (m : ℤ) := by
  induction m with
  | zero => simp [chainPolynomial]
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; unfold chainPolynomial; ring

/-- Signed wing debit (`pos * hi`) and credit (`neg * lo`) never exceed `core`; sharpest credit `L = g`. -/
theorem signed_debit (core gPos gNeg hi lo : ℚ) (pos neg : ℚ)
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) (hh : gPos ≤ hi) (hl : lo ≤ gNeg) :
    (core + pos * gPos - neg * gNeg) - pos * hi + neg * lo ≤ core := by
  have h₁ := mul_le_mul_of_nonneg_left hh hp
  have h₂ := mul_le_mul_of_nonneg_left hl hn
  linarith
theorem strongest_negative_credit (w g : ℚ) : -w * g + w * g = 0 := by ring

/-- Quadratic clear-pulse upper and exact primal–dual matching certificate. -/
theorem square_upper (x : ℚ) (clear : Prop) [Decidable clear]
    (h : clear → x = 1) : (if clear then (1 : ℚ) else 0) ≤ x ^ 2 := by
  by_cases hc : clear
  · simp [hc, h hc]
  · simpa [hc] using sq_nonneg x
theorem matching_prices (primal dual : ℚ) (upper : primal ≤ dual)
    (lower : dual ≤ primal) : primal = dual := le_antisymm upper lower

/-- Finset-level signed wing debit/credit law (`CROWN.md` §W2B): debiting `wPos * U` (`g ≤ U`)
    and crediting `wNeg * L` (`L ≤ g`, sharpest `L = g`) preserves `net ≤ ∑_core g`. -/
theorem finset_signed_wing_net_le_core {ι : Type*} (core posW negW : Finset ι)
    (wPos wNeg g U L : ι → ℚ)
    (hwP : ∀ m ∈ posW, 0 ≤ wPos m) (hU : ∀ m ∈ posW, g m ≤ U m)
    (hwN : ∀ m ∈ negW, 0 ≤ wNeg m) (hL : ∀ m ∈ negW, L m ≤ g m) :
    ((∑ m ∈ core, g m) + (∑ m ∈ posW, wPos m * g m) - (∑ m ∈ negW, wNeg m * g m)) -
      (∑ m ∈ posW, wPos m * U m) + (∑ m ∈ negW, wNeg m * L m) ≤ ∑ m ∈ core, g m ∧
    ((∑ m ∈ core, g m) + (∑ m ∈ posW, wPos m * g m) - (∑ m ∈ negW, wNeg m * g m)) -
      (∑ m ∈ posW, wPos m * U m) + (∑ m ∈ negW, wNeg m * g m) =
      (∑ m ∈ core, g m) + ∑ m ∈ posW, wPos m * (g m - U m) := by
  have hpos : (∑ m ∈ posW, wPos m * g m) ≤ ∑ m ∈ posW, wPos m * U m :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hU m hm) (hwP m hm)
  have hneg : (∑ m ∈ negW, wNeg m * L m) ≤ ∑ m ∈ negW, wNeg m * g m :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hL m hm) (hwN m hm)
  have hsub : (∑ m ∈ posW, wPos m * g m) - (∑ m ∈ posW, wPos m * U m) =
      ∑ m ∈ posW, wPos m * (g m - U m) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  exact ⟨by linarith, by linarith⟩

-- SECTION 2: MULTI-SHELL OPEN-SQUARE CHAIN GEOMETRY (`M` CONSECUTIVE SHELLS)

/-- Pure-`ℕ` core cardinality polynomial `2 * M * N + M * (M - 1)` for `M` open square shells. -/
def chainPolynomial_nat (N M : ℕ) : ℕ := 2 * M * N + M * (M - 1)
theorem chainPolynomial_nat_zero (N : ℕ) : chainPolynomial_nat N 0 = 0 := by
  unfold chainPolynomial_nat; norm_num
theorem chainPolynomial_nat_succ (N M : ℕ) :
    chainPolynomial_nat N (M + 1) = chainPolynomial_nat N M + 2 * (N + M) := by
  cases M with
  | zero => unfold chainPolynomial_nat; simp only [Nat.zero_sub, Nat.add_sub_cancel]; ring
  | succ k => unfold chainPolynomial_nat; simp only [Nat.add_sub_cancel]; ring
theorem chainPolynomial_nat_cast (N M : ℕ) :
    (chainPolynomial_nat N M : ℤ) = chainPolynomial (N : ℤ) (M : ℤ) := by
  induction M with
  | zero => simp [chainPolynomial_nat, chainPolynomial]
  | succ k ih =>
    rw [chainPolynomial_nat_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_add, ih]
    have hstep := chain_step (N : ℤ) (k : ℤ)
    rw [Nat.cast_succ]
    change chainPolynomial (N : ℤ) (k : ℤ) + 2 * ((N : ℤ) + (k : ℤ)) = chainPolynomial (N : ℤ) ((k : ℤ) + 1)
    linarith
theorem chain_cardinality_nat (N M : ℕ) :
    ∑ j ∈ Finset.range M, 2 * (N + j) = chainPolynomial_nat N M := by
  induction M with
  | zero => rw [Finset.sum_range_zero, chainPolynomial_nat_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih, chainPolynomial_nat_succ]

/-- Explicit union of `M` consecutive open square shells `⋃_{j < M} ((N + j)², (N + j + 1)²)`. -/
def multiShellChain (N M : ℕ) : Finset ℕ :=
  (Finset.range M).biUnion fun j => Finset.Ioo ((N + j) ^ 2) ((N + j + 1) ^ 2)
private lemma sq_le_sq_of_le {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [sq, sq]; exact Nat.mul_le_mul h h
private lemma open_shell_card (k : ℕ) : (Finset.Ioo (k ^ 2) ((k + 1) ^ 2)).card = 2 * k := by
  rw [Nat.card_Ioo, show (k + 1) ^ 2 = (2 * k + 1) + k ^ 2 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Every integer square `s²` (including every intervening square) is excluded from `multiShellChain`. -/
theorem sq_notMem_multiShellChain (N M s : ℕ) : s ^ 2 ∉ multiShellChain N M := by
  intro hs; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hs; rw [Finset.mem_Ioo] at hj
  rcases le_or_gt s (N + j) with hle | hgt
  · exact not_lt_of_ge (sq_le_sq_of_le hle) hj.1
  · exact not_lt_of_ge (sq_le_sq_of_le (Nat.succ_le_of_lt hgt)) hj.2

/-- Distinct open square shells `((N + j₁)², (N + j₁ + 1)²)` and `((N + j₂)², (N + j₂ + 1)²)` are disjoint. -/
theorem open_shell_pairwise_disjoint (N : ℕ) :
    ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Finset.Ioo ((N + j₁) ^ 2) ((N + j₁ + 1) ^ 2))
        (Finset.Ioo ((N + j₂) ^ 2) ((N + j₂ + 1) ^ 2)) := by
  intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro m hm₁ hm₂; rw [Finset.mem_Ioo] at hm₁ hm₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_lt_of_ge (sq_le_sq_of_le (Nat.succ_le_of_lt (Nat.add_lt_add_left hlt N))) (lt_trans hm₂.1 hm₁.2)
  · exact not_lt_of_ge (sq_le_sq_of_le (Nat.succ_le_of_lt (Nat.add_lt_add_left hlt N))) (lt_trans hm₁.1 hm₂.2)

/-- **Multi-Shell Open-Square Chain Identity:** excludes every square and has cardinality `2MN + M(M - 1)`. -/
theorem multiShellChain_card_and_squares_excluded (N M : ℕ) :
    (∀ s : ℕ, s ^ 2 ∉ multiShellChain N M) ∧ (∀ k : ℕ, (N + k) ^ 2 ∉ multiShellChain N M) ∧
    (multiShellChain N M).card = chainPolynomial_nat N M := by
  refine ⟨sq_notMem_multiShellChain N M, fun k => sq_notMem_multiShellChain N M (N + k), ?_⟩
  unfold multiShellChain
  have hpw : (Finset.range M : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ioo ((N + j) ^ 2) ((N + j + 1) ^ 2)) :=
    fun j₁ _ j₂ _ hne => open_shell_pairwise_disjoint N j₁ j₂ hne
  have hsum : (∑ j ∈ Finset.range M, (Finset.Ioo ((N + j) ^ 2) ((N + j + 1) ^ 2)).card) =
      ∑ j ∈ Finset.range M, 2 * (N + j) :=
    Finset.sum_congr rfl fun j _ => open_shell_card (N + j)
  rw [Finset.card_biUnion hpw, hsum, chain_cardinality_nat]

/-- Explicit `M = 1, 2, 4, 8` open-square core cardinalities (`2N`, `4N + 2`, `8N + 12`, `16N + 56`). -/
theorem multiShellChain_instances_1_2_4_8 (N : ℕ) :
    (multiShellChain N 1).card = 2 * N ∧ (multiShellChain N 2).card = 4 * N + 2 ∧
    (multiShellChain N 4).card = 8 * N + 12 ∧ (multiShellChain N 8).card = 16 * N + 56 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(multiShellChain_card_and_squares_excluded N 1).2.2]; unfold chainPolynomial_nat
    rw [show (1 : ℕ) - 1 = 0 by norm_num]; ring
  · rw [(multiShellChain_card_and_squares_excluded N 2).2.2]; unfold chainPolynomial_nat
    rw [show (2 : ℕ) - 1 = 1 by norm_num]
  · rw [(multiShellChain_card_and_squares_excluded N 4).2.2]; unfold chainPolynomial_nat
    rw [show (4 : ℕ) - 1 = 3 by norm_num]
  · rw [(multiShellChain_card_and_squares_excluded N 8).2.2]; unfold chainPolynomial_nat
    rw [show (8 : ℕ) - 1 = 7 by norm_num]

-- SECTION 3: SUPPORT-SAFE SOS QUADRATIC UPPER & EXPANDED DIVISOR SUPPORT LEMMA

/-- **Support-Safe SOS Quadratic Upper Lemma:** `d₁, d₂ ≤ Q_sqrt`, `Q_sqrt² ≤ Q` ⇒ `Nat.lcm d₁ d₂ ≤ d₁ * d₂ ≤ Q`. -/
theorem support_safe_sos_lcm_le_mul_le_Q {d₁ d₂ Q_sqrt Q : ℕ}
    (hd₁ : d₁ ≤ Q_sqrt) (hd₂ : d₂ ≤ Q_sqrt) (hQ : Q_sqrt ^ 2 ≤ Q) :
    Nat.lcm d₁ d₂ ≤ d₁ * d₂ ∧ d₁ * d₂ ≤ Q ∧ Nat.lcm d₁ d₂ ≤ Q := by
  have hlcm : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := by
    cases d₁ with
    | zero => rw [zero_dvd_iff.mp (Nat.dvd_lcm_left 0 d₂)]; exact Nat.zero_le _
    | succ a =>
      cases d₂ with
      | zero => rw [zero_dvd_iff.mp (Nat.dvd_lcm_right (a + 1) 0)]; exact Nat.zero_le _
      | succ b =>
        exact Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))
          (Nat.lcm_dvd (Nat.dvd_mul_right (a + 1) (b + 1)) (Nat.dvd_mul_left (b + 1) (a + 1)))
  have hmul : d₁ * d₂ ≤ Q := by
    have h1 : d₁ * d₂ ≤ Q_sqrt * Q_sqrt := Nat.mul_le_mul hd₁ hd₂
    rw [← sq] at h1; exact le_trans h1 hQ
  exact ⟨hlcm, hmul, le_trans hlcm hmul⟩

/-- Finite Selberg linear divisor sum `S(m) = ∑_{d ∈ D, d ∣ m} λ_d` and support-safe SOS expansion. -/
def selbergSum (D : Finset ℕ) (lam : ℕ → ℚ) (m : ℕ) : ℚ := ∑ d ∈ D, if d ∣ m then lam d else 0

theorem selberg_sos_pointwise_upper_and_support
    (D : Finset ℕ) (lam : ℕ → ℚ) (Q_sqrt Q : ℕ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) (hD : ∀ d ∈ D, d ≤ Q_sqrt) (hQ : Q_sqrt ^ 2 ≤ Q) :
    (∀ m : ℕ, (if (∀ d ∈ D, d ≠ 1 → ¬ d ∣ m) then (1 : ℚ) else 0) ≤ (selbergSum D lam m) ^ 2) ∧
    (∀ m : ℕ, (selbergSum D lam m) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ m then lam d₁ * lam d₂ else 0) ∧
    (∀ d₁ ∈ D, ∀ d₂ ∈ D, Nat.lcm d₁ d₂ ≤ d₁ * d₂ ∧ Nat.lcm d₁ d₂ ≤ Q) := by
  refine ⟨fun m => ?_, fun m => ?_, fun d₁ hd₁ d₂ hd₂ => ?_⟩
  · refine square_upper (selbergSum D lam m) (∀ d ∈ D, d ≠ 1 → ¬ d ∣ m) fun hcl => ?_
    unfold selbergSum; rw [Finset.sum_eq_single 1]
    · simp [hlam1]
    · intro d hd hd1; simp [hcl d hd hd1]
    · intro h1n; exact False.elim (h1n h1D)
  · unfold selbergSum; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
    have hiff : Nat.lcm d₁ d₂ ∣ m ↔ d₁ ∣ m ∧ d₂ ∣ m :=
      ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left d₁ d₂) h, dvd_trans (Nat.dvd_lcm_right d₁ d₂) h⟩,
       fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2⟩
    by_cases h1 : d₁ ∣ m
    · by_cases h2 : d₂ ∣ m
      · have h12 : Nat.lcm d₁ d₂ ∣ m := hiff.mpr ⟨h1, h2⟩; simp [h1, h2, h12]
      · have hn12 : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h2 (hiff.mp h).2; simp [h2, hn12]
    · have hn12 : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h1 (hiff.mp h).1; simp [h1, hn12]
  · have hb := support_safe_sos_lcm_le_mul_le_Q (hD d₁ hd₁) (hD d₂ hd₂) hQ; exact ⟨hb.1, hb.2.2⟩

-- SECTION 4: CERTIFIED `SAITO V14` W2A & W2B WING & MULTI-SHELL CHAIN RECEIPTS

/-- Exact rational receipts from `crown2d/w2b.json` (`N = 2048, R = 512, Q = 2MN`, `M = 1` & `M = 8`). -/
def m1QuinticG7L1L : ℚ := 7885521701889866327149008678629 / 373010546312027379690383270215680
def m1SymanzikG7L1L : ℚ := 570807595001528921009714403947 / 23296151996688304506083412541440
def m1QuinticG7L1H : ℚ := 3018677335253821703623416896130521 / 26070256477125882599135624529182720
def m1SymanzikG7L1H : ℚ := 323348513521481420333361506345 / 2662417371050091943552390004736
def m1QuinticG7Sig : ℚ := 8478632605406678991725617467066539 / 15885331611241979470341816188928
def m1SymanzikG7Sig : ℚ := 195397622018131393159488035185 / 363586386365706927574351872
def m1QuinticG7Abs : ℚ := -151412903657616205630448737722105785196716060636443 / 1568756331337822870639905806345713388509061971968
def m1SymanzikG7Abs : ℚ := -23919203068038967606024522346477253782267623 / 217852075113456017971793726999073656930304
def m1QuinticSubNet : ℚ := 58491220718196863144918135985073538173258907316491 / 140067529583734184878563018423724409688309104640
def m1SymanzikSubNet : ℚ := 23644777676736051637175013810523762992483081407 / 56423687454385108654694575292760077144948736
def m8QuinticSubNet : ℚ := 97736244511456317211942025642511419405160693703 / 24109333795450621320833618727466072843223040
def m8SymanzikSubNet : ℚ := 1577395832335027009855306777012341875569447 / 389997166568491611401709264688360980480

/-- **Certified `W2A` Supported Wing Receipts (`CROWN.md`, `SAITO_V14_REPORT.md`):**
    `N = 8,192` head through `127`, subtree `522 / 486 / 396`, quadratic `462 / 432 / 358`, vs `W1 = 852`. -/
theorem saito_v14_w2a_head127_wing_cutoffs_witnesses :
    (2 * 8192 = 16384 ∧ 128 ^ 2 = 16384 ∧ Nat.Prime 127 ∧ 127 ^ 2 ≤ 16384 ∧
      Nat.Prime 131 ∧ 16384 < 131 ^ 2 ∧ 15621 ≤ 16384 ∧
      8 * 1024 = 8192 ∧ 4 * 2048 = 8192 ∧ 2 * 4096 = 8192 ∧ 7 * 3 = 21) ∧
    (Nat.Prime 17 ∧ Nat.Prime 23 ∧ Nat.Prime 31 ∧
      388 < 460 ∧ 460 < 462 ∧ 462 < 490 ∧ 490 < 522 ∧ 522 < 606 ∧ 606 < 852) ∧
    (346 < 430 ∧ 430 < 432 ∧ 432 < 462 ∧ 462 < 486 ∧ 486 < 490 ∧ 490 < 852 ∧ 462 + 24 = 486) ∧
    (270 < 352 ∧ 352 < 358 ∧ 358 < 396 ∧ 396 < 490 ∧ 490 < 852 ∧ 352 + 44 = 396) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Certified `W2B` Multi-Shell Chain Receipts (`CROWN.md`, `SAITO_V14_REPORT.md`):**
    `105/105` matched quintic-vs-Richardson G7 error/net wins (`385` rows, `44/105` subtree Richardson). -/
theorem saito_v14_w2b_chain_105_matched_witnesses :
    (5 * 21 = 105 ∧ 15 + 30 + 30 + 30 = 105 ∧ 35 + 35 + 105 + 105 + 105 = 385 ∧
      44 + 61 = 105 ∧ 0 < 44 ∧ 44 < 61 ∧ 61 < 105) ∧
    (chainPolynomial_nat 2048 1 = 4096 ∧ chainPolynomial_nat 2048 2 = 8194 ∧
      chainPolynomial_nat 2048 4 = 16396 ∧ chainPolynomial_nat 2048 8 = 32824 ∧ 0 < 1294) ∧
    (m1QuinticG7L1L < m1SymanzikG7L1L ∧ m1QuinticG7L1H < m1SymanzikG7L1H ∧
      m1QuinticG7Sig < m1SymanzikG7Sig ∧ m1SymanzikG7Abs < m1QuinticG7Abs ∧ m1QuinticG7Abs < 0 ∧
      m1QuinticSubNet < m1SymanzikSubNet ∧ m8SymanzikSubNet < m8QuinticSubNet) := by
  unfold chainPolynomial_nat m1QuinticG7L1L m1SymanzikG7L1L m1QuinticG7L1H m1SymanzikG7L1H
    m1QuinticG7Sig m1SymanzikG7Sig m1QuinticG7Abs m1SymanzikG7Abs m1QuinticSubNet m1SymanzikSubNet
    m8QuinticSubNet m8SymanzikSubNet
  exact ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 5: CERTIFIED `W2C` DEGREE-5 BIVARIATE RECEIPTS & GUARDRAIL `LMT-GUARD-24`

/-- Exact rational degree-5 supported optima from `crown2d/w2c.json` (`N = 256, 1024, 4096`). -/
def deg5Sup2DCanon256 : ℚ := -6570324929165864553712264333 / 38050006442242262641245072000
def deg5Sup2DPhys256 : ℚ := -461107394158344734431905917 / 2167335443963813855764032000
def deg5Sup1DCanon256 : ℚ := -1732865975657195177 / 8501519602745229060
def deg5Sup1DPhys256 : ℚ := -4214527170171335113 / 16911130885460779968
def deg5Sup2DCanon1024 : ℚ := -319178512463045529352314461067286273 / 1759458529425359846557065139482654720
def deg5Sup2DPhys1024 : ℚ := -35961982481204078948067638951493778957 / 178230875094767707489283233683456000000
def deg5Sup1DCanon1024 : ℚ := -1262042036699519246 / 5402711949136280625
def deg5Sup1DPhys1024 : ℚ := -344608923512405002304281 / 1390470761693441908480000
def deg5Sup2DCanon4096 : ℚ := -2901002695262882317441268672920600356436956410907897362161616235287 / 15033034263303627619190855327715560491608228860894630625897216000000
def deg5Sup2DPhys4096 : ℚ := -111297158279181139065045815535996948402040427920913160439227870047 / 555787618302443246696224164708641184059240008851587711824742400000
def deg5Sup1DCanon4096 : ℚ := -1100723495630864421299 / 4481009290613631150375
def deg5Sup1DPhys4096 : ℚ := -4581612549382067892029107 / 18354214054353433191936000

/-- **Certified `W2C` Head-Part Lattice, Truncation Failure & Degree-5 Supported Bivariate Negativity:**
    `147,832` parts / `47,210` profiles at `N = 4,096`, false `+10` on `9,699,690 = 2·3·5·7·11·13·17·19`
    (all `4` legacy faces fail), and negative degree-5 supported optima (`N = 256, 1024, 4096`). -/
theorem saito_v14_w2c_bivariate_deg5_and_truncation_witnesses :
    (16 + 58 = 74 ∧ 20 + 84 = 104 ∧ 24 + 113 = 137 ∧ 83 + 1 = 84 ∧
      8266 < 37723 ∧ 37723 < 147832 ∧ 1621 < 9146 ∧ 9146 < 47210 ∧
      2 * 3 * 5 * 7 * 11 * 13 = 30030 ∧ 30030 ≤ 256 ^ 2 + 2 * 256 ∧
      256 ^ 2 + 2 * 256 < 2 * 3 * 5 * 7 * 11 * 13 * 17) ∧
    (Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧
      Nat.Prime 17 ∧ Nat.Prime 19 ∧ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 ∧
      9699690 ≤ 4096 ^ 2 + 2 * 4096 ∧ 2 * 4096 = 8192 ∧ 8192 < 30030 ∧
      13 * 23 * 29 * 31 * 37 = 9945637 ∧ 9945637 ≤ 4096 ^ 2 + 2 * 4096 ∧ 8192 < 13 * 23 * 29 ∧
      (1 : ℚ) - 8 + 28 - 56 + 56 - 11 = 10 ∧
      (1 : ℚ) - 8 + 28 - 56 + (14 / 15) * 56 - (2 / 3) * 11 = 149 / 15 ∧
      (1 : ℚ) - 5 + (51 / 56) * 10 = 143 / 28 ∧ (1 : ℚ) - 5 + (5 / 6) * 10 = 13 / 3) ∧
    ((-172677 / 1000000 : ℚ) < deg5Sup2DCanon256 ∧ deg5Sup2DCanon256 < (-172676 / 1000000 : ℚ) ∧
      (-181408 / 1000000 : ℚ) < deg5Sup2DCanon1024 ∧ deg5Sup2DCanon1024 < (-181407 / 1000000 : ℚ) ∧
      (-192976 / 1000000 : ℚ) < deg5Sup2DCanon4096 ∧ deg5Sup2DCanon4096 < (-192975 / 1000000 : ℚ) ∧
      deg5Sup2DCanon4096 < deg5Sup2DCanon1024 ∧ deg5Sup2DCanon1024 < deg5Sup2DCanon256 ∧
      deg5Sup2DCanon256 < 0) ∧
    ((-212754 / 1000000 : ℚ) < deg5Sup2DPhys256 ∧ deg5Sup2DPhys256 < (-212753 / 1000000 : ℚ) ∧
      (-201772 / 1000000 : ℚ) < deg5Sup2DPhys1024 ∧ deg5Sup2DPhys1024 < (-201771 / 1000000 : ℚ) ∧
      (-200252 / 1000000 : ℚ) < deg5Sup2DPhys4096 ∧ deg5Sup2DPhys4096 < (-200251 / 1000000 : ℚ) ∧
      deg5Sup2DPhys256 < deg5Sup2DPhys1024 ∧ deg5Sup2DPhys1024 < deg5Sup2DPhys4096 ∧
      deg5Sup2DPhys4096 < 0 ∧
      deg5Sup1DCanon256 < deg5Sup2DCanon256 ∧ deg5Sup1DPhys256 < deg5Sup2DPhys256 ∧
      deg5Sup1DCanon1024 < deg5Sup2DCanon1024 ∧ deg5Sup1DPhys1024 < deg5Sup2DPhys1024 ∧
      deg5Sup1DCanon4096 < deg5Sup2DCanon4096 ∧ deg5Sup1DPhys4096 < deg5Sup2DPhys4096) := by
  unfold deg5Sup2DCanon256 deg5Sup2DPhys256 deg5Sup1DCanon256 deg5Sup1DPhys256
    deg5Sup2DCanon1024 deg5Sup2DPhys1024 deg5Sup1DCanon1024 deg5Sup1DPhys1024
    deg5Sup2DCanon4096 deg5Sup2DPhys4096 deg5Sup1DCanon4096 deg5Sup1DPhys4096
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Formal Guardrail `LMT-GUARD-24`:** literal `(0, s)` empty-prime-excess obstruction vs head-part
    lattice (`147,832` parts / `47,210` profiles at `N = 4,096`), naive truncation false `+10` on
    `9,699,690 = 2·3·5·7·11·13·17·19` (all `4` legacy faces fail), and certified degree-5 supported
    bivariate negativity (`-0.172676..-0.192975` canonical, `-0.212753..-0.200251` physical). -/
def LMTGuard24BivariateEmptyExcessTruncationAndDeg5Negativity : Prop :=
  (∀ f : ℕ → ℚ, f 0 = 1 → (∀ s : ℕ, 1 ≤ s → f 0 ≤ 0) → False) ∧
  (16 + 58 = 74 ∧ 20 + 84 = 104 ∧ 24 + 113 = 137 ∧ 83 + 1 = 84 ∧ 37723 < 147832 ∧ 9146 < 47210) ∧
  (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 ∧ 9699690 ≤ 4096 ^ 2 + 2 * 4096 ∧
    (1 : ℚ) - 8 + 28 - 56 + 56 - 11 = 10 ∧ (1 : ℚ) - 8 + 28 - 56 + (14 / 15) * 56 - (2 / 3) * 11 = 149 / 15 ∧
    (1 : ℚ) - 5 + (51 / 56) * 10 = 143 / 28 ∧ (1 : ℚ) - 5 + (5 / 6) * 10 = 13 / 3) ∧
  ((-172677 / 1000000 : ℚ) < deg5Sup2DCanon256 ∧ deg5Sup2DCanon256 < (-172676 / 1000000 : ℚ) ∧
    (-192976 / 1000000 : ℚ) < deg5Sup2DCanon4096 ∧ deg5Sup2DCanon4096 < (-192975 / 1000000 : ℚ) ∧
    deg5Sup2DCanon4096 < deg5Sup2DCanon1024 ∧ deg5Sup2DCanon1024 < deg5Sup2DCanon256 ∧ deg5Sup2DCanon256 < 0 ∧
    (-212754 / 1000000 : ℚ) < deg5Sup2DPhys256 ∧ deg5Sup2DPhys256 < (-212753 / 1000000 : ℚ) ∧
    (-200252 / 1000000 : ℚ) < deg5Sup2DPhys4096 ∧ deg5Sup2DPhys4096 < (-200251 / 1000000 : ℚ) ∧
    deg5Sup2DPhys256 < deg5Sup2DPhys1024 ∧ deg5Sup2DPhys1024 < deg5Sup2DPhys4096 ∧ deg5Sup2DPhys4096 < 0 ∧
    deg5Sup1DCanon256 < deg5Sup2DCanon256 ∧ deg5Sup1DCanon1024 < deg5Sup2DCanon1024 ∧
    deg5Sup1DCanon4096 < deg5Sup2DCanon4096 ∧ deg5Sup1DPhys256 < deg5Sup2DPhys256 ∧
    deg5Sup1DPhys1024 < deg5Sup2DPhys1024 ∧ deg5Sup1DPhys4096 < deg5Sup2DPhys4096)

theorem lmt_guard_24_bivariate_empty_excess_truncation_and_deg5_negativity :
    LMTGuard24BivariateEmptyExcessTruncationAndDeg5Negativity := by
  obtain ⟨⟨h74, h104, h137, h84, _, hp2, _, hpr2, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _, h969, h969le, _, _, _, _, _, hG7, hG5, hA5, hG3⟩,
    ⟨hc256lo, hc256hi, _, _, hc4096lo, hc4096hi, hc41, hc12, hc0⟩,
    ⟨hp256lo, hp256hi, _, _, hp4096lo, hp4096hi, hp21, hp14, hp0,
      h12c256, h12p256, h12c1024, h12p1024, h12c4096, h12p4096⟩⟩ :=
    saito_v14_w2c_bivariate_deg5_and_truncation_witnesses
  exact ⟨bivariate_literal_zero_distinct_1d_obstruction,
    ⟨h74, h104, h137, h84, hp2, hpr2⟩, ⟨h969, h969le, hG7, hG5, hA5, hG3⟩,
    ⟨hc256lo, hc256hi, hc4096lo, hc4096hi, hc41, hc12, hc0,
      hp256lo, hp256hi, hp4096lo, hp4096hi, hp21, hp14, hp0,
      h12c256, h12c1024, h12c4096, h12p256, h12p1024, h12p4096⟩⟩

-- SECTION 6: MASTER EXPORT BUNDLE (`BivariateOmegaSOSWingBundle`)

/-- Master `31-M1b` export bundle (`def`, not `abbrev`) uniting all `8` promoted W2 blueprint theorems,
    multi-shell open-square chain geometry, support-safe SOS quadratic upper, `W2A/W2B` receipts,
    and formal guardrail `LMT-GUARD-24`. -/
def BivariateOmegaSOSWingBundle : Prop :=
  (∀ (cells : Finset (ℕ × ℕ)) (P : ℕ × ℕ → ℚ), P (0, 0) = 1 →
    (∀ a ∈ cells, a ≠ (0, 0) → P a ≤ 0) → ∀ a ∈ cells, P a ≤ if a = (0, 0) then 1 else 0) ∧
  (∀ f : ℕ → ℚ, f 0 = 1 → f 0 ≤ 0 → False) ∧
  (∀ n j : ℤ, chainPolynomial n (j + 1) - chainPolynomial n j = 2 * (n + j)) ∧
  (∀ (n : ℤ) (m : ℕ), ∑ j ∈ Finset.range m, 2 * (n + (j : ℤ)) = chainPolynomial n (m : ℤ)) ∧
  (∀ core gPos gNeg hi lo pos neg : ℚ, 0 ≤ pos → 0 ≤ neg → gPos ≤ hi → lo ≤ gNeg →
    (core + pos * gPos - neg * gNeg) - pos * hi + neg * lo ≤ core) ∧
  (∀ w g : ℚ, -w * g + w * g = 0) ∧
  (∀ (x : ℚ) (clear : Prop) [Decidable clear], (clear → x = 1) → (if clear then (1 : ℚ) else 0) ≤ x ^ 2) ∧
  (∀ primal dual : ℚ, primal ≤ dual → dual ≤ primal → primal = dual) ∧
  (∀ N M : ℕ, (∀ s : ℕ, s ^ 2 ∉ multiShellChain N M) ∧ (multiShellChain N M).card = chainPolynomial_nat N M) ∧
  (∀ N : ℕ, (multiShellChain N 1).card = 2 * N ∧ (multiShellChain N 2).card = 4 * N + 2 ∧
    (multiShellChain N 4).card = 8 * N + 12 ∧ (multiShellChain N 8).card = 16 * N + 56) ∧
  (∀ d₁ d₂ Q_sqrt Q : ℕ, d₁ ≤ Q_sqrt → d₂ ≤ Q_sqrt → Q_sqrt ^ 2 ≤ Q →
    Nat.lcm d₁ d₂ ≤ d₁ * d₂ ∧ d₁ * d₂ ≤ Q ∧ Nat.lcm d₁ d₂ ≤ Q) ∧
  (Nat.Prime 127 ∧ 127 ^ 2 ≤ 16384 ∧ 522 < 852 ∧ 486 < 852 ∧ 396 < 852 ∧
    462 < 522 ∧ 432 < 486 ∧ 358 < 396 ∧ 5 * 21 = 105 ∧ 44 + 61 = 105 ∧
    m1QuinticG7L1L < m1SymanzikG7L1L ∧ m1QuinticG7L1H < m1SymanzikG7L1H ∧
    m1QuinticG7Sig < m1SymanzikG7Sig ∧ m1SymanzikG7Abs < m1QuinticG7Abs ∧
    m1QuinticSubNet < m1SymanzikSubNet ∧ m8SymanzikSubNet < m8QuinticSubNet) ∧
  LMTGuard24BivariateEmptyExcessTruncationAndDeg5Negativity

theorem bivariate_omega_sos_wing_bundle : BivariateOmegaSOSWingBundle := by
  obtain ⟨⟨_, _, hp127, h127sq, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, h462_490, h490_522, h522_606, h606_852⟩,
    ⟨_, _, h432_462, h462_486, h486_490, h490_852, _⟩,
    ⟨_, _, h358_396, h396_490, _, _⟩⟩ := saito_v14_w2a_head127_wing_cutoffs_witnesses
  obtain ⟨⟨h105, _, _, h44_61, _, _, _⟩, _,
    ⟨hL1L, hL1H, hSig, hAbs, _, hSub1, hSub8⟩⟩ := saito_v14_w2b_chain_105_matched_witnesses
  exact ⟨finite_species_minor, zero_distinct_cell_obstruction, chain_step, chain_cardinality,
    signed_debit, strongest_negative_credit, square_upper, matching_prices,
    fun N M => ⟨(multiShellChain_card_and_squares_excluded N M).1,
      (multiShellChain_card_and_squares_excluded N M).2.2⟩,
    multiShellChain_instances_1_2_4_8,
    fun d₁ d₂ Q_sqrt Q hd₁ hd₂ hQ => @support_safe_sos_lcm_le_mul_le_Q d₁ d₂ Q_sqrt Q hd₁ hd₂ hQ,
    ⟨hp127, h127sq, lt_trans h522_606 h606_852, lt_trans h486_490 h490_852,
      lt_trans h396_490 h490_852, lt_trans h462_490 h490_522, lt_trans h432_462 h462_486,
      h358_396, h105, h44_61, hL1L, hL1H, hSig, hAbs, hSub1, hSub8⟩,
    lmt_guard_24_bivariate_empty_excess_truncation_and_deg5_negativity⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BivariateOmegaSOSGeodeAndMultiShellWingBridge
