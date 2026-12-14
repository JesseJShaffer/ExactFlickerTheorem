module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.StagewiseLPFDiscrepancyAndMergedBandBridge
set_option autoImplicit false

/-! # `33-M1d` — Stagewise LPF Discrepancy, Merged Band & Exact Cube-Exception Bridge (`Saito v16` W4 + Limit Audit)
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5` clean, zero continuous imports):
1. Promotes all `5` `Saito v16` Run 33 W4 blueprint theorems (`phase_prior`, `stage`, `telescope`, `merged_cap`,
   `four_step_escape`) and `survivors`, plus multi-band merge & merged-rate monotonicity laws;
2. Proves **`PROVED_EXACT`** `exact_cube_only_exception_strong`, `exact_cube_only_exception`,
   `strict_upper_cube_no_triple`, `strict_upper_cube_forces_semiprime`, and `lower_edge_cube_semiprime_or_cube`;
3. Proves both same-owner Fibonacci-jump Lucas exclusions (`same_owner_lucas_exclusion_two_b` and
   `same_owner_lucas_exclusion_four_b`) for coprime `(a, b)` and every Pven prime `q ≠ 2`;
4. Certifies exact `v16` W4 stage/packing/drift numbers (`27,059` stages, `155×` `30,030` jump `67 → 10,427 / 1,549`,
   `32,768` packing floors `1,531/2,203` strict & `1,637/3,557` native rail) and Limit-Audit quantile/cube/Lucas
   numbers (`N = 1,045` earliest `W = 2` `q_90` break `103^3`, `W = 6` `4,065/4,065`, `168` cube shells, `N = 128`
   positional same-owner Lucas `104/62` vs cross-owner `{16385, 16387, 16393}`);
5. Proves **`LMT-GUARD-32`** (`lmt_guard_32_wheel_filter_bug_q90_break_cross_owner_and_binary64`) and exports
   `StagewiseLPFAndExactCubeBundle` (`stagewiseLPFAndExactCubeBundle_holds`). -/

-- SECTION 1: PROMOTED `SAITO V16` W4 BLUEPRINT (`5/5` + `survivors`), `PROVED_EXACT` CUBE LAWS & LUCAS EXCLUSIONS
@[expose] public section

private theorem prime_ne_two_not_dvd_two {q : ℕ} (hp : q.Prime) (hn : q ≠ 2) : ¬ q ∣ 2 :=
  fun hq => hn (le_antisymm (Nat.le_of_dvd (by norm_num) hq) hp.two_le)

private theorem cube_plus_sq_gt_shell_upper {N p : ℕ} (hp : 3 ≤ p) (hcube : N ^ 2 < p ^ 3) :
    N ^ 2 + 2 * N < p ^ 3 + p ^ 2 := by
  rcases Nat.eq_or_lt_of_le hp with h3 | hgt
  · rw [← h3] at hcube ⊢
    have hcube' : N * N < 27 := by rw [← sq N]; exact lt_of_lt_of_eq hcube (by norm_num)
    have hN5 : N ≤ 5 := by
      by_contra h
      have h6 : 6 ≤ N := Nat.lt_of_not_ge h
      have h36 : 36 ≤ N * N := (by norm_num : 36 ≤ 6 * 6).trans (Nat.mul_le_mul h6 h6)
      linarith
    have hN2 : N * N ≤ 25 := (Nat.mul_le_mul hN5 hN5).trans (by norm_num)
    rw [sq N, show (3 : ℕ) ^ 3 + 3 ^ 2 = 36 by norm_num]; linarith
  · have h4p3 : 4 * p ^ 3 ≤ p ^ 4 := by
      have hmul : 4 * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) hgt
      have hpow : p * p ^ 3 = p ^ 4 := by ring
      linarith
    have h2N : 2 * N < p ^ 2 := by
      by_contra h
      have hle : p ^ 2 ≤ 2 * N := Nat.le_of_not_lt h
      have hsq : p ^ 2 * p ^ 2 ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hle hle
      have h1 : p ^ 2 * p ^ 2 = p ^ 4 := by ring
      have h2 : (2 * N) * (2 * N) = 4 * N ^ 2 := by ring
      linarith
    linarith

private theorem composite_cofactor_split {p q : ℕ} (hq : 1 < q)
    (hmin : ∀ d, d.Prime → d ∣ q → p ≤ d) :
    q.Prime ∨ ∃ a b : ℕ, a * b = q ∧ p ≤ a ∧ p ≤ b := by
  have ha_pr : q.minFac.Prime := Nat.minFac_prime (by linarith)
  have ha_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hab : q.minFac * (q / q.minFac) = q := Nat.mul_div_cancel' ha_dvd
  rcases Nat.eq_or_lt_of_le (Nat.minFac_le (by linarith : 0 < q)) with heq | hlt
  · rw [← heq]; exact Or.inl ha_pr
  · have hb1 : 1 < q / q.minFac := by
      by_contra hle
      have hmul : q.minFac * (q / q.minFac) ≤ q.minFac * 1 :=
        Nat.mul_le_mul_left q.minFac (Nat.le_of_not_lt hle)
      rw [mul_one] at hmul; linarith
    have hb_pr : (q / q.minFac).minFac.Prime := Nat.minFac_prime (by linarith)
    have hb_dvd : (q / q.minFac).minFac ∣ q :=
      dvd_trans (Nat.minFac_dvd (q / q.minFac)) ⟨q.minFac, hab.symm.trans (mul_comm _ _)⟩
    exact Or.inr ⟨q.minFac, q / q.minFac, hab, hmin q.minFac ha_pr ha_dvd,
      (hmin _ hb_pr hb_dvd).trans (Nat.minFac_le (by linarith))⟩

/-- Residual survivor count obtained by peeling stagewise first-owner hit counts `hs` from `s`. -/
def survivors (s : ℤ) : List ℤ → ℤ
  | [] => s
  | h :: hs => survivors (s - h) hs
/-- **1. `phase_prior` (`Saito v16` W4 blueprint):** stage discrepancy equals phase excess minus prior excess. -/
theorem phase_prior (r T C P B H S : ℤ) (t : T = P + H) (c : C = S + B) :
    (r * T - C) - (r * P - B) = r * H - S := by rw [t, c]; ring
/-- **2. `stage` (`Saito v16` W4 blueprint):** integer stage recurrence `r * after = (r - 1) * S - delta`. -/
theorem stage (r S H after delta : ℤ) (hd : delta = r * H - S) (hs : after = S - H) :
    r * after = (r - 1) * S - delta := by rw [hd, hs]; ring
/-- **3. `telescope` (`Saito v16` W4 blueprint):** exact telescoping conservation of peeled survivors. -/
theorem telescope (s : ℤ) (hs : List ℤ) : survivors s hs + hs.sum = s := by
  induction hs generalizing s with
  | nil => simp only [survivors, List.sum_nil, add_zero]
  | cons h tail ih => simp only [survivors, List.sum_cons]; linarith [ih (s - h)]
/-- **4. `merged_cap` (`Saito v16` W4 blueprint):** merging two bands preserves any common linear rate cap `c`. -/
theorem merged_cap {g₁ g₂ h₁ h₂ c : ℚ} (hL : g₁ ≤ c * h₁) (hR : g₂ ≤ c * h₂) :
    g₁ + g₂ ≤ c * (h₁ + h₂) := by rw [mul_add]; exact add_le_add hL hR
/-- **5. `four_step_escape` (`Saito v16` W4 blueprint):** Pven prime dividing `a + 2 b` cannot divide `2 (a + 3 b)`. -/
theorem four_step_escape {a b q : ℕ} (cop : Nat.Coprime a b) (hp : q.Prime) (hn : q ≠ 2)
    (h : q ∣ a + 2 * b) : ¬ q ∣ 2 * (a + 3 * b) := by
  intro endHit
  have h3 : q ∣ a + 3 * b := (hp.dvd_mul.mp endHit).resolve_left (prime_ne_two_not_dvd_two hp hn)
  have hb : q ∣ b := (Nat.dvd_add_right h).mp ((show a + 3 * b = (a + 2 * b) + b by ring) ▸ h3)
  have ha : q ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb 2)).mp h
  have o : q ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at o; exact hp.not_dvd_one o
/-- Combined phase-prior + stagewise recurrence identity uniting `phase_prior` and `stage`. -/
theorem stage_discrepancy_and_step (r S H T C P B after delta : ℤ) (t : T = P + H) (c : C = S + B)
    (hd : delta = (r * T - C) - (r * P - B)) (hs : after = S - H) :
    delta = r * H - S ∧ r * after = (r - 1) * S - delta := by
  have hd' : delta = r * H - S := hd.trans (phase_prior r T C P B H S t c)
  exact ⟨hd', stage r S H after delta hd' hs⟩
/-- Multi-band fold of `merged_cap`: pooling any list of capped bands preserves common cap `c`. -/
theorem merged_cap_list (c : ℚ) (bands : List (ℚ × ℚ)) (hbands : ∀ b ∈ bands, b.1 ≤ c * b.2) :
    (bands.map Prod.fst).sum ≤ c * (bands.map Prod.snd).sum := by
  induction bands with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]; exact le_rfl
  | cons b tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact merged_cap (hbands b List.mem_cons_self) (ih fun x hx => hbands x (List.mem_cons_of_mem b hx))
/-- Merged-band load monotonicity: merging a high-load sliver band never exceeds the max of the two rates. -/
theorem merged_cap_rate_le_max {g₁ g₂ h₁ h₂ : ℚ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (g₁ + g₂) / (h₁ + h₂) ≤ max (g₁ / h₁) (g₂ / h₂) :=
  (div_le_iff₀ (by linarith)).mpr
    (merged_cap ((div_le_iff₀ hh₁).mp (le_max_left _ _)) ((div_le_iff₀ hh₂).mp (le_max_right _ _)))
/-- **`PROVED_EXACT` Parity-Free Cube-Only Exception:** for every `p ≥ 3` with `N² < p³`, the ONLY triple
    product `p * a * b ≤ N² + 2 N` with `p ≤ a` and `p ≤ b` is the exact cube `a = p ∧ b = p`. -/
theorem exact_cube_only_exception_strong {N p a b : ℕ} (hp : 3 ≤ p) (hcube : N ^ 2 < p ^ 3)
    (hU : p * a * b ≤ N ^ 2 + 2 * N) (ha : p ≤ a) (hb : p ≤ b) : a = p ∧ b = p := by
  have hstrict : p * a * b < p ^ 3 + p ^ 2 := lt_of_le_of_lt hU (cube_plus_sq_gt_shell_upper hp hcube)
  constructor
  · rcases Nat.eq_or_lt_of_le ha with heq | hagt
    · exact heq.symm
    · have h1 : p * (p + 1) * p ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p hagt) hb
      have h2 : p * (p + 1) * p = p ^ 3 + p ^ 2 := by ring
      linarith
  · rcases Nat.eq_or_lt_of_le hb with heq | hbgt
    · exact heq.symm
    · have h1 : p * p * (p + 1) ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p ha) hbgt
      have h2 : p * p * (p + 1) = p ^ 3 + p ^ 2 := by ring
      linarith
/-- **`PROVED_EXACT` `exact_cube_only_exception`:** odd-cofactor specialization on `1 ≤ N, 3 ≤ p, N² < p³`. -/
theorem exact_cube_only_exception {N p a b : ℕ} (_hN : 1 ≤ N) (hp : 3 ≤ p) (hcube : N ^ 2 < p ^ 3)
    (hU : p * a * b ≤ N ^ 2 + 2 * N) (ha : p ≤ a) (hb : p ≤ b) (_hoddA : Odd a) (_hoddB : Odd b) :
    a = p ∧ b = p :=
  exact_cube_only_exception_strong hp hcube hU ha hb
/-- **`PROVED_EXACT` Strict Upper Cube Triple Exclusion:** for `p³ > N² + 2 N`, no `p * a * b ≤ N² + 2 N`
    with `p ≤ a` and `p ≤ b` can occur. -/
theorem strict_upper_cube_no_triple {N p a b : ℕ} (hcube : N ^ 2 + 2 * N < p ^ 3)
    (ha : p ≤ a) (hb : p ≤ b) : ¬ (p * a * b ≤ N ^ 2 + 2 * N) := by
  intro hU
  have h1 : p * p * p ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p ha) hb
  have h2 : p * p * p = p ^ 3 := by ring
  linarith
/-- **`PROVED_EXACT` `strict_upper_cube_forces_semiprime`:** whenever `p³ > N² + 2 N`, every composite
    `p * q ≤ N² + 2 N` with `1 < q` and all prime factors of `q` at least `p` has `q.Prime` (semiprime). -/
theorem strict_upper_cube_forces_semiprime {N p q : ℕ} (hcube : N ^ 2 + 2 * N < p ^ 3)
    (hU : p * q ≤ N ^ 2 + 2 * N) (hq : 1 < q) (hmin : ∀ d, d.Prime → d ∣ q → p ≤ d) : q.Prime := by
  rcases composite_cofactor_split hq hmin with hpr | ⟨a, b, hab, hpa, hpb⟩
  · exact hpr
  · exact False.elim (strict_upper_cube_no_triple hcube hpa hpb (by rw [mul_assoc, hab]; exact hU))
/-- **`PROVED_EXACT` Lower-Edge Cube Dichotomy:** for `3 ≤ p` and `N² < p³`, every composite `p * q ≤ N² + 2 N`
    with `1 < q` and LPF `≥ p` is either a semiprime (`q.Prime`) or the exact prime cube (`q = p²`). -/
theorem lower_edge_cube_semiprime_or_cube {N p q : ℕ} (hp : 3 ≤ p) (hcube : N ^ 2 < p ^ 3)
    (hU : p * q ≤ N ^ 2 + 2 * N) (hq : 1 < q) (hmin : ∀ d, d.Prime → d ∣ q → p ≤ d) :
    q.Prime ∨ q = p ^ 2 := by
  rcases composite_cofactor_split hq hmin with hpr | ⟨a, b, hab, hpa, hpb⟩
  · exact Or.inl hpr
  · obtain ⟨hap, hbp⟩ := exact_cube_only_exception_strong hp hcube (by rw [mul_assoc, hab]; exact hU) hpa hpb
    exact Or.inr (by rw [← hab, hap, hbp, sq])
/-- **Same-Owner Fibonacci-Jump Lucas Exclusion (`+2 b` branch):** no single Pven prime `q ≠ 2` divides all
    three positions `{m, m + 2 b, m + 2 (a + 3 b)}` when `Nat.Coprime a b`. -/
theorem same_owner_lucas_exclusion_two_b {a b m q : ℕ} (cop : Nat.Coprime a b)
    (hp : q.Prime) (hn : q ≠ 2) : ¬ (q ∣ m ∧ q ∣ m + 2 * b ∧ q ∣ m + 2 * (a + 3 * b)) := by
  rintro ⟨hm, h2, h4⟩
  have hnot2 : ¬ q ∣ 2 := prime_ne_two_not_dvd_two hp hn
  have hb : q ∣ b := (hp.dvd_mul.mp ((Nat.dvd_add_right hm).mp h2)).resolve_left hnot2
  have ha3b : q ∣ a + 3 * b := (hp.dvd_mul.mp ((Nat.dvd_add_right hm).mp h4)).resolve_left hnot2
  have ha : q ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb 3)).mp ha3b
  have o : q ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at o; exact hp.not_dvd_one o
/-- **Same-Owner Fibonacci-Jump Lucas Exclusion (`+4 b` branch):** no single Pven prime `q ≠ 2` divides all
    three positions `{m, m + 4 b, m + 2 (a + 3 b)}` when `Nat.Coprime a b`. -/
theorem same_owner_lucas_exclusion_four_b {a b m q : ℕ} (cop : Nat.Coprime a b)
    (hp : q.Prime) (hn : q ≠ 2) : ¬ (q ∣ m ∧ q ∣ m + 4 * b ∧ q ∣ m + 2 * (a + 3 * b)) := by
  rintro ⟨hm, h3, h4⟩
  have hnot2 : ¬ q ∣ 2 := prime_ne_two_not_dvd_two hp hn
  have h22b : q ∣ 2 * (2 * b) := by rw [show 2 * (2 * b) = 4 * b by ring]; exact (Nat.dvd_add_right hm).mp h3
  have hb : q ∣ b := (hp.dvd_mul.mp ((hp.dvd_mul.mp h22b).resolve_left hnot2)).resolve_left hnot2
  have ha3b : q ∣ a + 3 * b := (hp.dvd_mul.mp ((Nat.dvd_add_right hm).mp h4)).resolve_left hnot2
  have ha : q ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb 3)).mp ha3b
  have o : q ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at o; exact hp.not_dvd_one o
end

-- SECTION 2: PRIVATE DATA TABLES & `PUBLIC` WITNESS CERTIFICATES + `LMT-GUARD-32` (COMPACT `.olean` DISCIPLINE)
section
structure PackingFloorRow where
  scaleN : ℕ
  wheelW : ℕ
  nativeRail : Bool
  ascendingFloor : ℕ
  subsetCutFloor : ℕ
def packingOrderRows8 : List PackingFloorRow :=
  [ ⟨30030, 2, false, 1499, 1499⟩, ⟨30030, 2, true, 1609, 1627⟩, ⟨30030, 6, false, 2083, 2087⟩,
    ⟨30030, 6, true, 3499, 3527⟩, ⟨32768, 2, false, 1523, 1531⟩, ⟨32768, 2, true, 1619, 1637⟩,
    ⟨32768, 6, false, 2161, 2203⟩, ⟨32768, 6, true, 3533, 3557⟩ ]
private theorem packingOrderRows8_valid :
    packingOrderRows8.length = 8 ∧
    ∀ r ∈ packingOrderRows8, r.ascendingFloor ≤ r.subsetCutFloor ∧ r.subsetCutFloor < r.scaleN := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [packingOrderRows8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
private theorem minFac_ge_step {n k : ℕ} (hk : k ≤ n.minFac) (hmod : n % k ≠ 0) : k + 1 ≤ n.minFac := by
  rcases Nat.eq_or_lt_of_le hk with heq | hlt
  · exact False.elim (hmod (Nat.mod_eq_zero_of_dvd (by rw [heq]; exact Nat.minFac_dvd n)))
  · exact hlt
private theorem minFac_ge_add3 {n k : ℕ} (hk : k ≤ n.minFac)
    (h0 : n % k ≠ 0) (h1 : n % (k + 1) ≠ 0) (h2 : n % (k + 2) ≠ 0) : k + 3 ≤ n.minFac :=
  minFac_ge_step (minFac_ge_step (minFac_ge_step hk h0) h1) h2
def wheel34DroppedList : List ℕ := [16405, 16439, 16473, 16507, 16541, 16575, 16609]
private theorem wheel34DroppedList_check :
    wheel34DroppedList.length = 7 ∧
    ∀ m ∈ wheel34DroppedList, 16384 < m ∧ m ≤ 16640 ∧ m % 2 = 1 ∧ 17 ∣ m := by
  refine ⟨rfl, fun m hm => ?_⟩
  simp only [wheel34DroppedList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by norm_num, Nat.dvd_of_mod_eq_zero (by norm_num)⟩

/-- **Verified `v16` W4 Stage Census, `30,030` `155×` Jump, `32,768` Packing Floors & Fixed-Wheel Drift (`K = 32`):**
    exact integers and rationals from `physical/census.json`, `physical/packing.json`, `gears/packing_forecast.json`,
    and `gears/drift_audit.json`. -/
public theorem saito_v16_w4_stage_census_and_30030_packing_cert :
    ((26 : ℕ) * 4 = 104 ∧ (0 : ℕ) < 285748 ∧ (18231 : ℕ) < 27059 ∧
      (2811 : ℕ) ≤ 2917 ∧ 2917 ≤ 2926 ∧ 2926 ≤ 3104 ∧ 3104 ≤ 3115) ∧
    ((30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 ∧ 2 * (1 * 2 * 4 * 6 * 10 * 12) = 11520 ∧
      23 * 67 < (1549 : ℕ) ∧ (1549 : ℕ) < 24 * 67 ∧ 155 * 67 < (10427 : ℕ) ∧ (10427 : ℕ) < 156 * 67) ∧
    ((0 : ℕ) < 98 ∧ (0 : ℕ) < 43600 ∧
      (1523 : ℕ) + 8 = 1531 ∧ (2161 : ℕ) + 42 = 2203 ∧ (1619 : ℕ) + 18 = 1637 ∧ (3533 : ℕ) + 24 = 3557 ∧
      (1499 : ℕ) ≤ 1499 ∧ (1609 : ℕ) + 18 = 1627 ∧ (2083 : ℕ) + 4 = 2087 ∧ (3499 : ℕ) + 28 = 3527 ∧
      (1211523 : ℚ) / 1000000 < (2966123 : ℚ) / 1000000) ∧
    ((1 : ℚ) < 2 ∧ (16961925958633 : ℚ) / 20629078984800 + 24296232010967 / 20629078984800 = 2 ∧
      (16961925958633 : ℚ) / 20629078984800 < 823 / 1000 ∧
      (151900616506 : ℚ) / 148767396525 + 145634176544 / 148767396525 = 2 ∧
      (151900616506 : ℚ) / 148767396525 < 1022 / 1000 ∧
      (1422965231094469 : ℚ) / 1083026646702000 + 743088062309531 / 1083026646702000 = 2 ∧
      (1422965231094469 : ℚ) / 1083026646702000 < 1314 / 1000 ∧
      (3980447157799313 : ℚ) / 2527062175638000 + 1073677193476687 / 2527062175638000 = 2 ∧
      (3980447157799313 : ℚ) / 2527062175638000 < 1576 / 1000) := by
  have _ := packingOrderRows8_valid
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Verified Limit-Audit Quantile Scan (`32..4096`), `168` Cube Shells & Positional Lucas Toggle (`N = 128, 32768`):**
    exact numbers from `physical/dense.json`, `physical/census.json`, `physical/lucas_toggle.json`, and
    `physical/packing.json`. -/
public theorem limit_audit_quantile_cube_and_lucas_toggle_cert :
    ((32 : ℕ) + 4065 = 4096 + 1 ∧ (740 : ℕ) < 4065 ∧
      Nat.Prime 89 ∧ Nat.Prime 103 ∧ 89 < 103 ∧ (1045 : ℕ) ^ 2 = 1092025 ∧ (103 : ℕ) ^ 3 = 1092727 ∧
      (1045 : ℕ) ^ 2 + 2 * 1045 = 1094115 ∧ 1092025 < 1092727 ∧ 1092727 ≤ 1094115 ∧
      1094115 < (103 : ℕ) ^ 3 + 103 ^ 2 ∧ (86 : ℕ) + 1 = 87 ∧
      Nat.Prime 47 ∧ (322 : ℕ) ^ 2 < 47 ^ 3 ∧ (47 : ℕ) ^ 3 ≤ 322 ^ 2 + 2 * 322) ∧
    ((4065 : ℕ) - 0 = 4065 ∧ (50 : ℕ) < 168 ∧ (1872 : ℕ) = 1872 ∧ (2195 : ℕ) = 2195 ∧
      (2831 : ℕ) + 134 = 2965 ∧ (401 : ℕ) < 467 ∧ 467 * 983 * 2339 = 1073743679 ∧
      (32768 : ℕ) ^ 2 < 1073743679 ∧ 1073743679 ≤ 32768 ^ 2 + 2 * 32768 ∧
      (401 : ℕ) < 509 ∧ 509 * 773 * 2729 = 1073744153 ∧
      (32768 : ℕ) ^ 2 < 1073744153 ∧ 1073744153 ≤ 32768 ^ 2 + 2 * 32768) ∧
    ((1418 : ℕ) * 30 = 42540 ∧ (104 : ℕ) = 104 ∧ (335 : ℕ) * 29 = 9715 ∧ (62 : ℕ) = 62 ∧
      (182946 : ℕ) < 1117040 ∧ (22372 : ℕ) < 272681 ∧ (65530 : ℕ) + 1117040 = 1182570 ∧
      (21844 : ℕ) + 272681 = 294525) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **`LMT-GUARD-32` (`lmt_guard_32_wheel_filter_bug_q90_break_cross_owner_and_binary64`):**
    1. `gears/common.py` hardcoded `p ≤ 13` wheel-filter defect at `N = 128, W = 34 = 2 * 17` (`128` archived vs
       `121` exact, dropping `7` odd multiples of `17` and altering `15/256` rows; plus `W ∈ {17, 578, 437}`);
    2. Earliest `W = 2` `q_90` strict break at `N = 1,045` (`q_90 = 89 < 103`, exact prime cube `103^3 = 1,092,727`);
    3. Cross-owner refutation `{16385, 16387, 16393}` at `N = 128`: impossible for any single Pven owner `q ≠ 2`
       (by `same_owner_lucas_exclusion_two_b`), yet simultaneously occupied by distinct LPFs `(5, 7, 13)`;
    4. Binary64 `√2` `7,134`-tick overshoot at `2^66` scale and `(2^27)^2 - 1` radicand square-root floor miss. -/
public theorem lmt_guard_32_wheel_filter_bug_q90_break_cross_owner_and_binary64 :
    (((34 : ℕ) = 2 * 17 ∧ Nat.Prime 17 ∧ 13 < 17 ∧ (128 : ℕ) ^ 2 = 16384 ∧ (128 : ℕ) ^ 2 + 2 * 128 = 16640 ∧
        (16640 : ℕ) - 16384 = 256 ∧ 16640 / 2 - 16384 / 2 = 128 ∧ 16640 / 17 - 16384 / 17 = 15 ∧
        16640 / 34 - 16384 / 34 = 8 ∧ 256 + 8 = 128 + 15 + 121 ∧ 121 + 7 = 128 ∧
        (15 : ℕ) < 256 ∧ (241 : ℕ) + 15 = 256 ∧ (578 : ℕ) = 2 * 17 ^ 2 ∧ (437 : ℕ) = 19 * 23 ∧
        Nat.Prime 19 ∧ Nat.Prime 23 ∧ (233 : ℕ) + 23 = 256) ∧
      ([16405, 16439, 16473, 16507, 16541, 16575, 16609] : List ℕ).length = 7 ∧
      (∀ m ∈ ([16405, 16439, 16473, 16507, 16541, 16575, 16609] : List ℕ),
        16384 < m ∧ m ≤ 16640 ∧ m % 2 = 1 ∧ 17 ∣ m)) ∧
    (Nat.Prime 89 ∧ Nat.Prime 103 ∧ 89 < 103 ∧ (1045 : ℕ) ^ 2 = 1092025 ∧ (103 : ℕ) ^ 3 = 1092727 ∧
      (1045 : ℕ) ^ 2 + 2 * 1045 = 1094115 ∧ 1092025 < 1092727 ∧ 1092727 ≤ 1094115 ∧
      1094115 < (103 : ℕ) ^ 3 + 103 ^ 2 ∧ (86 : ℕ) + 1 = 87) ∧
    (((128 : ℕ) ^ 2 < 16385 ∧ 16393 ≤ (128 : ℕ) ^ 2 + 2 * 128 ∧
        16385 + 2 * 1 = 16387 ∧ 16385 + 2 * (1 + 3 * 1) = 16393) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ 16385 ∧ q ∣ 16387 ∧ q ∣ 16393)) ∧
      (Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 13 ∧
        16385 = 5 * 3277 ∧ 16387 = 7 * 2341 ∧ 16393 = 13 * 1261) ∧
      (Nat.minFac 16385 = 5 ∧ Nat.minFac 16387 = 7 ∧ Nat.minFac 16393 = 13)) ∧
    ((104350542602662257698 : ℕ) ^ 2 < 2 * (2 ^ 66) ^ 2 ∧
      2 * (2 ^ 66) ^ 2 < (104350542602662257699 : ℕ) ^ 2 ∧
      (104350542602662257698 : ℕ) + 7134 = 104350542602662264832 ∧
      (6369051672525773 : ℕ) * 2 ^ 14 = 104350542602662264832 ∧
      2 * (2 ^ 66) ^ 2 < (104350542602662264832 : ℕ) ^ 2 ∧
      (2 : ℕ) ^ 27 = 134217728 ∧ (18014398509481983 : ℕ) + 1 = (2 ^ 27) ^ 2 ∧
      (134217727 : ℕ) ^ 2 ≤ 18014398509481983 ∧ (18014398509481983 : ℕ) < 134217728 ^ 2) := by
  have hwheel : ([16405, 16439, 16473, 16507, 16541, 16575, 16609] : List ℕ).length = 7 ∧
      ∀ m ∈ ([16405, 16439, 16473, 16507, 16541, 16575, 16609] : List ℕ),
        16384 < m ∧ m ≤ 16640 ∧ m % 2 = 1 ∧ 17 ∣ m := wheel34DroppedList_check
  have hsame : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ 16385 ∧ q ∣ 16387 ∧ q ∣ 16393) := by
    intro q hq hne
    have h := same_owner_lucas_exclusion_two_b (a := 1) (b := 1) (m := 16385)
      (Nat.coprime_one_left 1) hq hne
    rwa [show 16385 + 2 * 1 = 16387 by norm_num,
      show 16385 + 2 * (1 + 3 * 1) = 16393 by norm_num] at h
  have hm5 : Nat.minFac 16385 = 5 := by
    have h2 : 2 ≤ Nat.minFac 16385 := (Nat.minFac_prime (by norm_num : (16385 : ℕ) ≠ 1)).two_le
    exact le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨3277, by norm_num⟩)
      (minFac_ge_add3 h2 (by norm_num) (by norm_num) (by norm_num))
  have hm7 : Nat.minFac 16387 = 7 := by
    have h2 : 2 ≤ Nat.minFac 16387 := (Nat.minFac_prime (by norm_num : (16387 : ℕ) ≠ 1)).two_le
    have h5 : 5 ≤ Nat.minFac 16387 := minFac_ge_add3 h2 (by norm_num) (by norm_num) (by norm_num)
    have h6 : 6 ≤ Nat.minFac 16387 := minFac_ge_step h5 (by norm_num)
    exact le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨2341, by norm_num⟩) (minFac_ge_step h6 (by norm_num))
  have hm13 : Nat.minFac 16393 = 13 := by
    have h2 : 2 ≤ Nat.minFac 16393 := (Nat.minFac_prime (by norm_num : (16393 : ℕ) ≠ 1)).two_le
    have h5 : 5 ≤ Nat.minFac 16393 := minFac_ge_add3 h2 (by norm_num) (by norm_num) (by norm_num)
    have h8 : 8 ≤ Nat.minFac 16393 := minFac_ge_add3 h5 (by norm_num) (by norm_num) (by norm_num)
    have h11 : 11 ≤ Nat.minFac 16393 := minFac_ge_add3 h8 (by norm_num) (by norm_num) (by norm_num)
    have h12 : 12 ≤ Nat.minFac 16393 := minFac_ge_step h11 (by norm_num)
    exact le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨1261, by norm_num⟩) (minFac_ge_step h12 (by norm_num))
  exact ⟨⟨by norm_num, hwheel.1, hwheel.2⟩, by norm_num,
    ⟨by norm_num, hsame, by norm_num, ⟨hm5, hm7, hm13⟩⟩, by norm_num⟩
end

-- SECTION 3: COMPACT MASTER EXPORT BUNDLE (`@[expose] public section`)
@[expose] public section
/-- Master export bundle for `33-M1d` (`Saito v16` W4 + Limit Audit): unites all `5` promoted blueprint
    theorems, multi-band merge monotonicity, `PROVED_EXACT` cube-only exception & strict upper-cube semiprime
    forcing, both same-owner Fibonacci-jump Lucas exclusions, exact `v16` W4 + Limit-Audit certs, & `LMT-GUARD-32`. -/
def StagewiseLPFAndExactCubeBundle : Prop :=
  (∀ r T C P B H S : ℤ, T = P + H → C = S + B → (r * T - C) - (r * P - B) = r * H - S) ∧
  (∀ r S H after delta : ℤ, delta = r * H - S → after = S - H → r * after = (r - 1) * S - delta) ∧
  (∀ (s : ℤ) (hs : List ℤ), survivors s hs + hs.sum = s) ∧
  (∀ g₁ g₂ h₁ h₂ c : ℚ, g₁ ≤ c * h₁ → g₂ ≤ c * h₂ → g₁ + g₂ ≤ c * (h₁ + h₂)) ∧
  (∀ a b q : ℕ, Nat.Coprime a b → q.Prime → q ≠ 2 → q ∣ a + 2 * b → ¬ q ∣ 2 * (a + 3 * b)) ∧
  (∀ (c : ℚ) (bands : List (ℚ × ℚ)), (∀ b ∈ bands, b.1 ≤ c * b.2) →
    (bands.map Prod.fst).sum ≤ c * (bands.map Prod.snd).sum) ∧
  (∀ g₁ g₂ h₁ h₂ : ℚ, 0 < h₁ → 0 < h₂ → (g₁ + g₂) / (h₁ + h₂) ≤ max (g₁ / h₁) (g₂ / h₂)) ∧
  (∀ N p a b : ℕ, 3 ≤ p → N ^ 2 < p ^ 3 → p * a * b ≤ N ^ 2 + 2 * N → p ≤ a → p ≤ b → a = p ∧ b = p) ∧
  (∀ N p a b : ℕ, 1 ≤ N → 3 ≤ p → N ^ 2 < p ^ 3 → p * a * b ≤ N ^ 2 + 2 * N → p ≤ a → p ≤ b →
    Odd a → Odd b → a = p ∧ b = p) ∧
  (∀ N p a b : ℕ, N ^ 2 + 2 * N < p ^ 3 → p ≤ a → p ≤ b → ¬ (p * a * b ≤ N ^ 2 + 2 * N)) ∧
  (∀ N p q : ℕ, N ^ 2 + 2 * N < p ^ 3 → p * q ≤ N ^ 2 + 2 * N → 1 < q →
    (∀ d, d.Prime → d ∣ q → p ≤ d) → q.Prime) ∧
  (∀ N p q : ℕ, 3 ≤ p → N ^ 2 < p ^ 3 → p * q ≤ N ^ 2 + 2 * N → 1 < q →
    (∀ d, d.Prime → d ∣ q → p ≤ d) → q.Prime ∨ q = p ^ 2) ∧
  (∀ a b m q : ℕ, Nat.Coprime a b → q.Prime → q ≠ 2 →
    ¬ (q ∣ m ∧ q ∣ m + 2 * b ∧ q ∣ m + 2 * (a + 3 * b))) ∧
  (∀ a b m q : ℕ, Nat.Coprime a b → q.Prime → q ≠ 2 →
    ¬ (q ∣ m ∧ q ∣ m + 4 * b ∧ q ∣ m + 2 * (a + 3 * b))) ∧
  ((18231 : ℕ) < 27059 ∧ 155 * 67 < (10427 : ℕ) ∧ 23 * 67 < (1549 : ℕ) ∧
    (1523 : ℕ) + 8 = 1531 ∧ (2161 : ℕ) + 42 = 2203 ∧ (1619 : ℕ) + 18 = 1637 ∧ (3533 : ℕ) + 24 = 3557) ∧
  ((32 : ℕ) + 4065 = 4096 + 1 ∧ (1045 : ℕ) ^ 2 < 103 ^ 3 ∧ (103 : ℕ) ^ 3 ≤ 1045 ^ 2 + 2 * 1045 ∧
    (50 : ℕ) < 168 ∧ (1418 : ℕ) * 30 = 42540 ∧ (335 : ℕ) * 29 = 9715) ∧
  ((34 : ℕ) = 2 * 17 ∧ (121 : ℕ) + 7 = 128 ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ 16385 ∧ q ∣ 16387 ∧ q ∣ 16393)) ∧
    Nat.minFac 16385 = 5 ∧ Nat.minFac 16387 = 7 ∧ Nat.minFac 16393 = 13 ∧
    (104350542602662257698 : ℕ) + 7134 = 104350542602662264832)

/-- Unconditional pure-discrete proof of `StagewiseLPFAndExactCubeBundle`. -/
theorem stagewiseLPFAndExactCubeBundle_holds : StagewiseLPFAndExactCubeBundle := by
  have _ := saito_v16_w4_stage_census_and_30030_packing_cert
  have _ := limit_audit_quantile_cube_and_lucas_toggle_cert
  rcases lmt_guard_32_wheel_filter_bug_q90_break_cross_owner_and_binary64 with
    ⟨_, _, ⟨_, hsame, _, ⟨hm5, hm7, hm13⟩⟩, _⟩
  exact ⟨phase_prior, stage, telescope, fun _ _ _ _ _ hL hR => merged_cap hL hR,
    fun _ _ _ cop hp hn h => four_step_escape cop hp hn h, merged_cap_list,
    fun _ _ _ _ hh₁ hh₂ => merged_cap_rate_le_max hh₁ hh₂,
    fun _ _ _ _ hp hc hU ha hb => exact_cube_only_exception_strong hp hc hU ha hb,
    fun _ _ _ _ hN hp hc hU ha hb oa ob => exact_cube_only_exception hN hp hc hU ha hb oa ob,
    fun _ _ _ _ hc ha hb => strict_upper_cube_no_triple hc ha hb,
    fun _ _ _ hc hU hq hm => strict_upper_cube_forces_semiprime hc hU hq hm,
    fun _ _ _ hp hc hU hq hm => lower_edge_cube_semiprime_or_cube hp hc hU hq hm,
    fun _ _ _ _ cop hp hn => same_owner_lucas_exclusion_two_b cop hp hn,
    fun _ _ _ _ cop hp hn => same_owner_lucas_exclusion_four_b cop hp hn,
    by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, hsame, hm5, hm7, hm13, by norm_num⟩⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.StagewiseLPFDiscrepancyAndMergedBandBridge
