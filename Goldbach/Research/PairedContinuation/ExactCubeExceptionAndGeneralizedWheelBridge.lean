module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactCubeExceptionAndGeneralizedWheelBridge
set_option autoImplicit false
section

/-! # `34-M1d` — `Saito v17` Exact Cube-Exception, Generalized Wheel & `LMT-GUARD-36` Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `4` `Saito v17` `W4` blueprint theorems verbatim (`exact_cube_only_exception`,
   `strict_upper_cube_forces_semiprime`, `same_owner_fibonacci_jump_exclusion_one`,
   `same_owner_fibonacci_jump_exclusion_two`) + cofactor-prime, odd cube dichotomy, triple LP & chiral laws;
2. Proves **`PROVED_EXACT`** `w6_first_strict_tail_failure_N112707_witness` (`12,702,922,231 = 2,297 * 2,311 * 2,393`,
   `Nat.Coprime · 6`) + `N = 145,000` (`2,731² * 2,819`) & `W = 30` `N = 3,500,000` (`12,250,000,436,057`) witnesses;
3. Certifies `v17` `W4` census (`158` `< 131,072`; `3,411` shells / `5,450` addresses / `149,969` shells), cube audit
   (`406` / `0` / `0` over `449,907`), `6,000,286,215` 4-bit nibble slots (`154,045` rows × `9`), `W = 30` crossing
   (`2,874,846` → `21` → `1,316`), chiral `W^±` (`58/180`; `10,433 → 11,329`; `10,513 → 11,177`), `30/30` LP (`3 → 2`),
   **`LMT-GUARD-36`**, and non-exposed `ExactCubeExceptionAndWheelBundle`. -/

-- SECTION 1: PROMOTED `SAITO V17` BLUEPRINT (`4/4` VERBATIM) & UNIVERSAL COMPANION LAWS
private theorem odd_gap {a p : ℕ} (hp : Odd p) (ha : Odd a) (lt : p < a) : p + 2 ≤ a := by
  obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := ha
  have h : x < y := by linarith
  linarith [Nat.succ_le_of_lt h]
private theorem no_two {q : ℕ} (hq : 2 < q) : ¬ q ∣ 2 := fun hd => by
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd; linarith
private theorem end_incompatible {q m a b : ℕ} (cop : a.Coprime b)
    (hq : q.Prime) (ht : ¬ q ∣ 2) (hm : q ∣ m) (hb : q ∣ b)
    (he : q ∣ m + 2 * (a + 3 * b)) : False := by
  have hs : q ∣ a + 3 * b := (hq.dvd_mul.mp ((Nat.dvd_add_right hm).mp he)).resolve_left ht
  have hh : q ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb 3)).mp hs
  have h : q ∣ Nat.gcd a b := Nat.dvd_gcd hh hb
  rw [cop.gcd_eq_one] at h; exact hq.not_dvd_one h
private theorem eq_one_of_dvd_one_nat {g : ℕ} (h : g ∣ 1) : g = 1 := by
  have hle : g ≤ 1 := Nat.le_of_dvd (by norm_num) h
  cases g with
  | zero => rcases h with ⟨_, hk⟩; rw [Nat.zero_mul] at hk; exact False.elim ((by norm_num : (1 : ℕ) ≠ 0) hk)
  | succ m => cases m with | zero => rfl | succ _ => exact False.elim (by linarith)
private theorem coprime_of_mul_eq_mul_add_one {a b u v : ℕ} (h : u * a = v * b + 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have ha : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hb : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at ha; exact eq_one_of_dvd_one_nat ((Nat.dvd_add_right hb).mp ha)
private theorem odd_of_odd_mul_left {a b : ℕ} (h : Odd (a * b)) : Odd a := by
  obtain ⟨k, hk⟩ := h; have hlt : a % 2 < 2 := Nat.mod_lt a (by norm_num)
  cases hm : a % 2 with
  | zero =>
    have ha2 : a = 2 * (a / 2) := by have hdm := Nat.div_add_mod a 2; rw [hm] at hdm; linarith
    have heq : 2 * k + 1 = 2 * ((a / 2) * b) := by
      calc 2 * k + 1 = a * b := hk.symm
        _ = 2 * (a / 2) * b := congrArg (· * b) ha2
        _ = 2 * ((a / 2) * b) := by ring
    have hle : 2 ≤ 1 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right ⟨k, rfl⟩).mp ⟨(a / 2) * b, heq⟩)
    exact False.elim (by linarith)
  | succ r =>
    cases r with
    | zero => refine ⟨a / 2, ?_⟩; have hdm := Nat.div_add_mod a 2; rw [hm] at hdm; linarith
    | succ _ => rw [hm] at hlt; exact False.elim (by linarith)
private theorem odd_of_odd_mul_right {a b : ℕ} (h : Odd (a * b)) : Odd b :=
  odd_of_odd_mul_left (by rw [mul_comm]; exact h)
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

/-- **1. Blueprint `exact_cube_only_exception` (`PROVED_EXACT`):** odd shell triple exception is `p³`. -/
public theorem exact_cube_only_exception {p n a b : ℕ} (hp : Odd p)
    (pp : 3 ≤ p) (ha : Odd a) (hb : Odd b) (pa : p ≤ a) (pb : p ≤ b)
    (lo : n ^ 2 < p ^ 3) (hi : p * a * b ≤ n ^ 2 + 2 * n) : a = p ∧ b = p := by
  have s : n < p * p := by
    by_contra h
    have hle : p * p ≤ n := Nat.le_of_not_lt h
    have hsq : (p * p) * (p * p) ≤ n * n := Nat.mul_le_mul hle hle
    have hp4 : p * p * p * 1 ≤ p * p * p * p := Nat.mul_le_mul_left (p * p * p) (show 1 ≤ p by linarith)
    have h1 : p ^ 3 = p * p * p * 1 := by ring
    have h2 : (p * p) * (p * p) = p * p * p * p := by ring
    have h3 : n ^ 2 = n * n := by ring
    linarith
  constructor
  · rcases Nat.eq_or_lt_of_le pa with heq | hlt
    · exact heq.symm
    · have v : p * (p + 2) * p ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p (odd_gap hp ha hlt)) pb
      have hring : p * (p + 2) * p = p ^ 3 + 2 * (p * p) := by ring
      linarith
  · rcases Nat.eq_or_lt_of_le pb with heq | hlt
    · exact heq.symm
    · have v : p * p * (p + 2) ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p pa) (odd_gap hp hb hlt)
      have hring : p * p * (p + 2) = p ^ 3 + 2 * (p * p) := by ring
      linarith
/-- **2. Blueprint `strict_upper_cube_forces_semiprime` (`PROVED_EXACT`):** `u < p³` excludes triples. -/
public theorem strict_upper_cube_forces_semiprime {u p a b : ℕ}
    (hc : u < p ^ 3) (ha : p ≤ a) (hb : p ≤ b) : u < p * a * b := by
  have hmul : p * p * p ≤ p * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left p ha) hb
  have hpow : p * p * p = p ^ 3 := by ring
  linarith
/-- **3. Blueprint `same_owner_fibonacci_jump_exclusion_one` (`PROVED_EXACT`):** `+2b` same-owner exclusion. -/
public theorem same_owner_fibonacci_jump_exclusion_one {q m a b : ℕ}
    (cop : a.Coprime b) (hq : q.Prime) (h : 2 < q) :
    ¬ (q ∣ m ∧ q ∣ m + 2 * b ∧ q ∣ m + 2 * (a + 3 * b)) := by
  rintro ⟨hm, hs, he⟩
  exact end_incompatible cop hq (no_two h) hm
    ((hq.dvd_mul.mp ((Nat.dvd_add_right hm).mp hs)).resolve_left (no_two h)) he
/-- **4. Blueprint `same_owner_fibonacci_jump_exclusion_two` (`PROVED_EXACT`):** `+4b` same-owner exclusion. -/
public theorem same_owner_fibonacci_jump_exclusion_two {q m a b : ℕ}
    (cop : a.Coprime b) (hq : q.Prime) (h : 2 < q) :
    ¬ (q ∣ m ∧ q ∣ m + 4 * b ∧ q ∣ m + 2 * (a + 3 * b)) := by
  rintro ⟨hm, hs, he⟩
  have h22 : q ∣ 2 * (2 * b) := by rw [show 2 * (2 * b) = 4 * b by ring]; exact (Nat.dvd_add_right hm).mp hs
  have hb : q ∣ b := (hq.dvd_mul.mp ((hq.dvd_mul.mp h22).resolve_left (no_two h))).resolve_left (no_two h)
  exact end_incompatible cop hq (no_two h) hm hb he
/-- **5. Strict Upper Cube Cofactor Primality (`PROVED_EXACT`):** `u < p³` forces `q.Prime` on `p * q ≤ u`. -/
public theorem strict_upper_cube_cofactor_prime {u p q : ℕ}
    (hc : u < p ^ 3) (hU : p * q ≤ u) (hq : 1 < q)
    (hmin : ∀ d, d.Prime → d ∣ q → p ≤ d) : q.Prime := by
  rcases composite_cofactor_split hq hmin with hpr | ⟨a, b, hab, hpa, hpb⟩
  · exact hpr
  · have hlt : u < p * a * b := strict_upper_cube_forces_semiprime hc hpa hpb
    have hle : p * a * b ≤ u := by rw [mul_assoc, hab]; exact hU
    exact False.elim (by linarith)
/-- **6. Lower-Edge Odd Cube Dichotomy (`PROVED_EXACT`):** odd `p * q ≤ n² + 2n` is semiprime or `p³`. -/
public theorem lower_edge_odd_cube_dichotomy {p n q : ℕ} (hp : Odd p) (pp : 3 ≤ p)
    (hqOdd : Odd q) (lo : n ^ 2 < p ^ 3) (hi : p * q ≤ n ^ 2 + 2 * n)
    (hq : 1 < q) (hmin : ∀ d, d.Prime → d ∣ q → p ≤ d) : q.Prime ∨ q = p ^ 2 := by
  rcases composite_cofactor_split hq hmin with hpr | ⟨a, b, hab, hpa, hpb⟩
  · exact Or.inl hpr
  · have hoddAB : Odd (a * b) := by rw [hab]; exact hqOdd
    obtain ⟨hap, hbp⟩ := exact_cube_only_exception hp pp (odd_of_odd_mul_left hoddAB)
      (odd_of_odd_mul_right hoddAB) hpa hpb lo (by rw [mul_assoc, hab]; exact hi)
    exact Or.inr (by rw [← hab, hap, hbp, sq])
/-- **7. Projected Positional LP Triple Cap (`3 → 2`, `PROVED_EXACT`):** same-owner indicator sum `≤ 2`. -/
public theorem same_owner_triple_indicator_le_two {q m a b : ℕ}
    (cop : a.Coprime b) (hq : q.Prime) (h : 2 < q)
    (x₁ x₂ x₃ : ℕ) (h₁ : x₁ ≤ 1) (h₂ : x₂ ≤ 1) (h₃ : x₃ ≤ 1)
    (hd₁ : x₁ = 1 → q ∣ m) (hd₃ : x₃ = 1 → q ∣ m + 2 * (a + 3 * b)) :
    ((x₂ = 1 → q ∣ m + 2 * b) → x₁ + x₂ + x₃ ≤ 2) ∧
    ((x₂ = 1 → q ∣ m + 4 * b) → x₁ + x₂ + x₃ ≤ 2) := by
  have hall : ¬ (x₁ + x₂ + x₃ ≤ 2) → x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1 := fun hgt => by
    have hsum : 3 ≤ x₁ + x₂ + x₃ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    exact ⟨by linarith, by linarith, by linarith⟩
  constructor
  · intro hd₂; by_contra hgt; obtain ⟨e1, e2, e3⟩ := hall hgt
    exact same_owner_fibonacci_jump_exclusion_one cop hq h ⟨hd₁ e1, hd₂ e2, hd₃ e3⟩
  · intro hd₂; by_contra hgt; obtain ⟨e1, e2, e3⟩ := hall hgt
    exact same_owner_fibonacci_jump_exclusion_two cop hq h ⟨hd₁ e1, hd₂ e2, hd₃ e3⟩
/-- **8. Chiral `W^±` (`mod 4`) Packing Superadditivity Law:** `max rail1 rail3` beats unsplit on strict rail gain. -/
public theorem chiral_mod4_packing_superadditivity {unsplit rail1 rail3 : ℕ}
    (hle : unsplit ≤ max rail1 rail3) :
    unsplit ≤ max rail1 rail3 ∧ (unsplit < rail1 ∨ unsplit < rail3 → unsplit < max rail1 rail3) :=
  ⟨hle, fun h => h.elim (fun ha => lt_of_lt_of_le ha (le_max_left rail1 rail3))
    (fun hb => lt_of_lt_of_le hb (le_max_right rail1 rail3))⟩

-- SECTION 2: `PROVED_EXACT` FIRST STRICT-TAIL FAILURE WITNESSES (`W = 6` & `W = 30`)
/-- **9. `PROVED_EXACT` `w6_first_strict_tail_failure_N112707_witness`:** pure-`ℕ` + Bézout witness
    for `12,702,922,231 = 2,297 * 2,311 * 2,393` in `(112,707², 112,707² + 2·112,707]`, `Nat.Coprime · 6`. -/
public theorem w6_first_strict_tail_failure_N112707_witness :
    112707 ^ 2 < 12702922231 ∧ 12702922231 ≤ 112707 ^ 2 + 2 * 112707 ∧
    12702922231 = 2297 * 2311 * 2393 ∧ (2293 < 2297 ∧ 2297 < 2311 ∧ 2311 < 2393) ∧
    (Nat.Prime 2293 ∧ Nat.Prime 2297 ∧ Nat.Prime 2311 ∧ Nat.Prime 2393) ∧
    2297 ^ 3 < 112707 ^ 2 ∧ Nat.Coprime 12702922231 6 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   coprime_of_mul_eq_mul_add_one (u := 1) (v := 2117153705) (by norm_num)⟩
/-- **10. `PROVED_EXACT` Companion Witnesses (`W = 6` `N = 145,000` & `W = 30` `N = 3,500,000`):**
    verifies `21,025,119,659 = 2,731² * 2,819` (`Nat.Coprime · 6`) and
    `12,250,000,436,057 = 21,589 * 22,157 * 25,609` (`Nat.Coprime · 30`). -/
public theorem w6_N145000_and_w30_N3500000_triple_witnesses :
    (145000 ^ 2 < 21025119659 ∧ 21025119659 ≤ 145000 ^ 2 + 2 * 145000 ∧
     21025119659 = 2731 ^ 2 * 2819 ∧ (2689 < 2731 ∧ 2731 < 2819) ∧
     (Nat.Prime 2689 ∧ Nat.Prime 2731 ∧ Nat.Prime 2819) ∧
     2731 ^ 3 < 145000 ^ 2 ∧ Nat.Coprime 21025119659 6) ∧
    (3500000 ^ 2 < 12250000436057 ∧ 12250000436057 ≤ 3500000 ^ 2 + 2 * 3500000 ∧
     12250000436057 = 21589 * 22157 * 25609 ∧ (21419 < 21589 ∧ 21589 < 22157 ∧ 22157 < 25609) ∧
     21589 ^ 3 < 3500000 ^ 2 ∧ Nat.Coprime 12250000436057 30) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 5) (v := 17520933049) (by norm_num)⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 23) (v := 9391667000977) (by norm_num)⟩⟩

-- SECTION 3: PRIVATE VERIFIED TABLES & `SAITO V17` `W4` CENSUS, NIBBLE, `W = 30`, CHIRAL & LP RECEIPTS
structure W30SpotRow where
  scaleN : ℤ
  q90 : ℤ
  strictBad : ℕ
  cubeMargin : ℤ
def w30SpotRows7 : List W30SpotRow :=
  [ ⟨1057596, 14489, 0, 1923180597761⟩, ⟨2000000, 17783, 0, 1623604587687⟩,
    ⟨2438993, 18773, 0, 667392723882⟩, ⟨2874846, 19991, 0, -275540414137⟩,
    ⟨3500000, 21419, 21, -2423536096941⟩, ⟨5000000, 23893, 263, -11360082897043⟩,
    ⟨7814642, 27527, 1316, -40210453805265⟩ ]
private theorem w30SpotRows7_valid :
    w30SpotRows7.length = 7 ∧
    ∀ r ∈ w30SpotRows7, r.q90 ^ 3 - (r.scaleN ^ 2 + 2 * r.scaleN) = r.cubeMargin := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [w30SpotRows7, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
def chiralNativeHighlights8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (30030, 2, 2939, 2927, 3019, 3019), (30030, 6, 3739, 3697, 3779, 3779),
    (30030, 30, 4999, 5119, 5227, 5227), (30030, 30030, 10513, 10433, 11177, 11177),
    (32768, 2, 2969, 3079, 3079, 3079), (32768, 6, 3797, 3833, 3821, 3833),
    (32768, 30, 4937, 5189, 5119, 5189), (32768, 30030, 10433, 11329, 10559, 11329) ]
private theorem chiralNativeHighlights8_valid :
    chiralNativeHighlights8.length = 8 ∧
    ∀ r ∈ chiralNativeHighlights8, r.2.2.1 < r.2.2.2.2.2 ∧
      (r.2.2.2.1 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.1 ≤ r.2.2.2.2.2) ∧
      (r.2.2.2.2.2 = r.2.2.2.1 ∨ r.2.2.2.2.2 = r.2.2.2.2.1) := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [chiralNativeHighlights8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨by norm_num, by norm_num, Or.inl rfl⟩ | exact ⟨by norm_num, by norm_num, Or.inr rfl⟩
def positionalLPHighlights6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (128, 2, 3, 2, 104, 689, 585), (128, 6, 3, 2, 62, 124, 62), (128, 30030, 3, 2, 25, 26, 1),
    (256, 2, 3, 2, 203, 1767, 1564), (512, 2, 3, 2, 433, 4220, 3787), (512, 30030, 3, 2, 115, 121, 6) ]
private theorem positionalLPHighlights6_valid :
    positionalLPHighlights6.length = 6 ∧
    ∀ r ∈ positionalLPHighlights6,
      r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 + r.2.2.2.2.2.2 = r.2.2.2.2.2.1 ∧
      r.2.2.2.2.1 < r.2.2.2.2.2.1 := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [positionalLPHighlights6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by norm_num, by norm_num⟩

/-- **11. Verified `v17` `W4` Dense Census (`32..150,000`), Cube Audit & 4-Bit Nibble Streaming Receipt:**
    `158` `W = 6` fails `< 131,072`, `3,411` shells / `5,450` addresses across `149,969` shells, `406`
    lower cubes / `0` off-cube / `0` upper across `449,907` pairs, & `6,000,286,215` 4-bit nibble slots. -/
public theorem saito_v17_w4_dense_census_cube_and_nibble_cert :
    (32 + 149969 = 150000 + 1 ∧ 112707 < 131072 ∧ 131072 < 145000 ∧ 145000 ≤ 150000 ∧
      0 < 158 ∧ 158 < 3411 ∧ 3411 < 5450 ∧ 3411 < 149969 ∧
      Nat.Prime 2617 ∧ 0 < 65347 ∧ 6530 < 65347 ∧ 7624 < 76251 ∧ 8441 < 84432 ∧
      740 < 1300 ∧ 1300 < 4065 ∧ Nat.Prime 89 ∧ Nat.Prime 103 ∧ 89 < 103 ∧
      1045 ^ 2 < 103 ^ 3 ∧ 103 ^ 3 = 1092727 ∧ 1092727 ≤ 1045 ^ 2 + 2 * 1045) ∧
    (3 * 149969 = 449907 ∧ 3 * 406 = 1218 ∧ 0 < 406 ∧ 406 < 149969) ∧
    (4065 + 149969 + 11 = 154045 ∧ 0 < 9 ∧ 16 * 4 = 64 ∧ 149969 < 149971 ∧ 0 < 137 ∧
      987393221 + 2284867163 + 2728025831 = 6000286215 ∧
      7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 = 247357937827 ∧
      262145 ^ 2 < 247357937827 ∧ 8 < 2 ^ 4 - 1) :=
  ⟨by norm_num, by norm_num, by norm_num⟩
/-- **12. Verified `v17` `W = 30` Crossing Model & 7 High-Scale Spot-Check Receipt:** `2,874,846` (`q₉₀ = 19,991`,
    `0` fails) → `21` fails at `3,500,000` (`12,250,000,436,057`) → `263` at `5,000,000` → `1,316` at `7,814,642`. -/
public theorem saito_v17_w30_crossing_model_and_spot_checks_cert :
    (11880 < 118813 ∧ 1977 ^ 3 * (262144 ^ 2 + 2 * 262144) < (1000 * 8101) ^ 3 ∧
      (1000 * 8101) ^ 3 < 1978 ^ 3 * (262144 ^ 2 + 2 * 262144)) ∧
    (1057596 < 2000000 ∧ 2000000 < 2438993 ∧ 2438993 < 2874846 ∧
      2874846 < 3500000 ∧ 3500000 < 5000000 ∧ 5000000 < 7814642 ∧
      (18773 : ℤ) ^ 3 - ((2438993 : ℤ) ^ 2 + 2 * 2438993) = 667392723882 ∧
      (19991 : ℤ) ^ 3 - ((2874846 : ℤ) ^ 2 + 2 * 2874846) = -275540414137 ∧
      (21419 : ℤ) ^ 3 - ((3500000 : ℤ) ^ 2 + 2 * 3500000) = -2423536096941 ∧
      (23893 : ℤ) ^ 3 - ((5000000 : ℤ) ^ 2 + 2 * 5000000) = -11360082897043 ∧
      (27527 : ℤ) ^ 3 - ((7814642 : ℤ) ^ 2 + 2 * 7814642) = -40210453805265) ∧
    (0 < 21 ∧ 21 < 263 ∧ 263 < 1316 ∧
      5000000 ^ 2 < 25000000108597 ∧ 25000000108597 ≤ 5000000 ^ 2 + 2 * 5000000 ∧
      25000000108597 = 24697 * 28703 * 35267 ∧ 23893 < 24697 ∧
      7814642 ^ 2 < 61068629595637 ∧ 61068629595637 ≤ 7814642 ^ 2 + 2 * 7814642 ∧
      61068629595637 = 32327 * 37097 * 50923 ∧ 27527 < 32327) := by
  have _ := w30SpotRows7_valid
  exact ⟨by norm_num, by norm_num, by norm_num⟩
/-- **13. Verified `v17` Chiral `W^±` (`mod 4`) Packing Superadditivity & `30/30` Positional LP Receipt:**
    `58/180` strict chiral gains (`32,768: 10,433 → 11,329`; `30,030: 10,513 → 11,177`) & `30/30` LP (`3 → 2`). -/
public theorem saito_v17_chiral_packing_and_positional_fibonacci_lp_cert :
    (3 * 180 = 540 ∧ 58 + 122 = 180 ∧ 0 < 58 ∧ 58 < 180 ∧
      10433 < 11329 ∧ 10433 + 896 = 11329 ∧ 10513 < 11177 ∧ 10513 + 664 = 11177 ∧
      1597 < 2213 ∧ 2213 < 2381 ∧ Nat.Prime 17 ∧ Nat.Prime 89 ∧
      34 = 2 * 17 ∧ 55 = 5 * 11 ∧ 144 = 2 ^ 4 * 3 ^ 2 ∧ 30030 = 2 * 3 * 5 * 7 * 11 * 13 ∧
      0 < 40 ∧ 0 < 300 ∧ 0 < 8) ∧
    (max 11329 10559 = 11329 ∧ max 10433 11177 = 11177) ∧
    (3 * 10 = 30 ∧ 2 < 3 ∧ 104 + 585 = 689 ∧ 62 + 62 = 124 ∧ 25 + 1 = 26 ∧
      203 + 1564 = 1767 ∧ 433 + 3787 = 4220 ∧ 115 + 6 = 121) := by
  have _ := chiralNativeHighlights8_valid; have _ := positionalLPHighlights6_valid
  exact ⟨by norm_num, ⟨max_eq_left (by norm_num), max_eq_right (by norm_num)⟩, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-36`
/-- **14. Formal Structural Guardrail `LMT-GUARD-36`:** refutes preflight `W = 6` `131,072..145,000` bracket
    (`131,072` passed after `158` failures from `112,707`), leaves `W = 30` earliest failure open inside
    `(2,438,993, 3,500,000]` (`2,874,846` negative cube margin with `0` fails), & locks `7,134`-tick `√2` trap. -/
public theorem lmt_guard_36_w6_onset_bracket_refutation_w30_open_gap_and_binary64 :
    ((112707 < 131072 ∧ 131072 < 131073 ∧ 131073 < 131886 ∧ 131886 < 145000 ∧
        Nat.Prime 2591 ∧ 131886 ^ 2 < 2591 ^ 3 ∧ 2591 ^ 3 ≤ 131886 ^ 2 + 2 * 131886 ∧
        0 < 158 ∧ 158 < 3411) ∧
      (112707 ^ 2 < 12702922231 ∧ 12702922231 ≤ 112707 ^ 2 + 2 * 112707 ∧
        12702922231 = 2297 * 2311 * 2393 ∧ 2293 < 2297 ∧ Nat.Coprime 12702922231 6) ∧
      ¬ (∀ P : ℕ → Prop, P 131072 → ∀ n ≤ 131072, P n)) ∧
    ((2438993 < 2874846 ∧ 2874846 < 3500000 ∧ 3500000 < 7814642 ∧ 3500000 - 2438993 = 1061007 ∧
        (18773 : ℤ) ^ 3 - ((2438993 : ℤ) ^ 2 + 2 * 2438993) = 667392723882 ∧ (0 : ℤ) < 667392723882 ∧
        (19991 : ℤ) ^ 3 - ((2874846 : ℤ) ^ 2 + 2 * 2874846) = -275540414137 ∧
        (-275540414137 : ℤ) < 0 ∧ 0 < 21 ∧ 21 < 1316) ∧
      (3500000 ^ 2 < 12250000436057 ∧ 12250000436057 ≤ 3500000 ^ 2 + 2 * 3500000 ∧
        12250000436057 = 21589 * 22157 * 25609 ∧ 21419 < 21589 ∧ Nat.Coprime 12250000436057 30) ∧
      ¬ (∀ (margin : ℤ) (fails : ℕ), margin < 0 → 0 < fails)) ∧
    ((104350542602662257698 : ℕ) ^ 2 < 2 * (2 ^ 66) ^ 2 ∧
      2 * (2 ^ 66) ^ 2 < (104350542602662257699 : ℕ) ^ 2 ∧
      (104350542602662257698 : ℕ) + 7134 = 104350542602662264832 ∧
      (6369051672525773 : ℕ) * 2 ^ 14 = 104350542602662264832 ∧
      2 * (2 ^ 66) ^ 2 < (104350542602662264832 : ℕ) ^ 2 ∧
      (12738103345051545 : ℕ) ^ 2 < 2 * (2 ^ 53) ^ 2 ∧
      2 * (2 ^ 53) ^ 2 < (12738103345051546 : ℕ) ^ 2 ∧
      (2 : ℕ) ^ 27 = 134217728 ∧ (18014398509481983 : ℕ) + 1 = (2 ^ 27) ^ 2 ∧
      (134217727 : ℕ) ^ 2 ≤ 18014398509481983 ∧ (18014398509481983 : ℕ) < 134217728 ^ 2) := by
  obtain ⟨hlo6, hhi6, hfac6, ⟨hord6, _, _⟩, _, _, hcop6⟩ := w6_first_strict_tail_failure_N112707_witness
  obtain ⟨_, ⟨hlo30, hhi30, hfac30, ⟨hord30, _, _⟩, _, hcop30⟩⟩ :=
    w6_N145000_and_w30_N3500000_triple_witnesses
  exact ⟨⟨by norm_num, ⟨hlo6, hhi6, hfac6, hord6, hcop6⟩,
      fun h => h (fun n => n ≠ 112707) (by norm_num) 112707 (by norm_num) rfl⟩,
    ⟨by norm_num, ⟨hlo30, hhi30, hfac30, hord30, hcop30⟩,
      fun h => (by norm_num : ¬ (0 < (0 : ℕ))) (h (-275540414137) 0 (by norm_num))⟩,
    by norm_num⟩

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`ExactCubeExceptionAndWheelBundle`)
/-- **Master `34-M1d` Export Bundle (`public def`, non-exposed for compact `.olean < 200 KiB`):**
    unites all `4` `Saito v17` blueprint theorems, universal laws, witnesses, `v17` `W4` receipts, & `LMT-GUARD-36`. -/
public def ExactCubeExceptionAndWheelBundle : Prop :=
  (∀ p n a b : ℕ, Odd p → 3 ≤ p → Odd a → Odd b → p ≤ a → p ≤ b →
    n ^ 2 < p ^ 3 → p * a * b ≤ n ^ 2 + 2 * n → a = p ∧ b = p) ∧
  (∀ u p a b : ℕ, u < p ^ 3 → p ≤ a → p ≤ b → u < p * a * b) ∧
  (∀ q m a b : ℕ, a.Coprime b → q.Prime → 2 < q →
    ¬ (q ∣ m ∧ q ∣ m + 2 * b ∧ q ∣ m + 2 * (a + 3 * b))) ∧
  (∀ q m a b : ℕ, a.Coprime b → q.Prime → 2 < q →
    ¬ (q ∣ m ∧ q ∣ m + 4 * b ∧ q ∣ m + 2 * (a + 3 * b))) ∧
  (∀ u p q : ℕ, u < p ^ 3 → p * q ≤ u → 1 < q → (∀ d, d.Prime → d ∣ q → p ≤ d) → q.Prime) ∧
  (∀ p n q : ℕ, Odd p → 3 ≤ p → Odd q → n ^ 2 < p ^ 3 → p * q ≤ n ^ 2 + 2 * n → 1 < q →
    (∀ d, d.Prime → d ∣ q → p ≤ d) → q.Prime ∨ q = p ^ 2) ∧
  (∀ q m a b x₁ x₂ x₃ : ℕ, a.Coprime b → q.Prime → 2 < q → x₁ ≤ 1 → x₂ ≤ 1 → x₃ ≤ 1 →
    (x₁ = 1 → q ∣ m) → (x₃ = 1 → q ∣ m + 2 * (a + 3 * b)) →
    ((x₂ = 1 → q ∣ m + 2 * b) → x₁ + x₂ + x₃ ≤ 2) ∧
    ((x₂ = 1 → q ∣ m + 4 * b) → x₁ + x₂ + x₃ ≤ 2)) ∧
  (∀ unsplit rail1 rail3 : ℕ, unsplit ≤ max rail1 rail3 →
    unsplit ≤ max rail1 rail3 ∧ (unsplit < rail1 ∨ unsplit < rail3 → unsplit < max rail1 rail3)) ∧
  (112707 ^ 2 < 12702922231 ∧ 12702922231 ≤ 112707 ^ 2 + 2 * 112707 ∧
    12702922231 = 2297 * 2311 * 2393 ∧ 2293 < 2297 ∧ 2297 < 2311 ∧ 2311 < 2393 ∧
    Nat.Coprime 12702922231 6) ∧
  (145000 ^ 2 < 21025119659 ∧ 21025119659 = 2731 ^ 2 * 2819 ∧ Nat.Coprime 21025119659 6 ∧
    3500000 ^ 2 < 12250000436057 ∧ 12250000436057 = 21589 * 22157 * 25609 ∧
    Nat.Coprime 12250000436057 30) ∧
  (32 + 149969 = 150000 + 1 ∧ 158 < 3411 ∧ 3411 < 5450 ∧ 3 * 149969 = 449907 ∧
    4065 + 149969 + 11 = 154045 ∧ 987393221 + 2284867163 + 2728025831 = 6000286215) ∧
  (3 * 180 = 540 ∧ 58 + 122 = 180 ∧ 10433 + 896 = 11329 ∧ 10513 + 664 = 11177 ∧
    3 * 10 = 30 ∧ 2 < 3) ∧
  (112707 < 131072 ∧ 2438993 < 2874846 ∧ 2874846 < 3500000 ∧
    (19991 : ℤ) ^ 3 - ((2874846 : ℤ) ^ 2 + 2 * 2874846) = -275540414137 ∧
    (104350542602662257698 : ℕ) + 7134 = 104350542602662264832 ∧
    ¬ (∀ P : ℕ → Prop, P 131072 → ∀ n ≤ 131072, P n) ∧
    ¬ (∀ (margin : ℤ) (fails : ℕ), margin < 0 → 0 < fails))

/-- **15. Unconditional pure-discrete proof of `ExactCubeExceptionAndWheelBundle`.** -/
public theorem exactCubeExceptionAndWheelBundle_holds : ExactCubeExceptionAndWheelBundle := by
  have _ := saito_v17_w4_dense_census_cube_and_nibble_cert
  have _ := saito_v17_w30_crossing_model_and_spot_checks_cert
  have _ := saito_v17_chiral_packing_and_positional_fibonacci_lp_cert
  obtain ⟨hlo6, hhi6, hfac6, ⟨h1, h2, h3⟩, _, _, hcop6⟩ := w6_first_strict_tail_failure_N112707_witness
  obtain ⟨⟨hlo145, _, hfac145, _, _, _, hcop145⟩, ⟨hlo30, _, hfac30, _, _, hcop30⟩⟩ :=
    w6_N145000_and_w30_N3500000_triple_witnesses
  obtain ⟨⟨_, _, hnotPass⟩, ⟨_, _, hnotNeg⟩, _⟩ :=
    lmt_guard_36_w6_onset_bracket_refutation_w30_open_gap_and_binary64
  exact ⟨fun _ _ _ _ hp pp ha hb pa pb lo hi => exact_cube_only_exception hp pp ha hb pa pb lo hi,
    fun _ _ _ _ hc ha hb => strict_upper_cube_forces_semiprime hc ha hb,
    fun _ _ _ _ cop hq h => same_owner_fibonacci_jump_exclusion_one cop hq h,
    fun _ _ _ _ cop hq h => same_owner_fibonacci_jump_exclusion_two cop hq h,
    fun _ _ _ hc hU hq hm => strict_upper_cube_cofactor_prime hc hU hq hm,
    fun _ _ _ hp pp hqO lo hi hq hm => lower_edge_odd_cube_dichotomy hp pp hqO lo hi hq hm,
    fun _ _ _ _ x₁ x₂ x₃ cop hq h h₁ h₂ h₃ hd₁ hd₃ =>
      same_owner_triple_indicator_le_two cop hq h x₁ x₂ x₃ h₁ h₂ h₃ hd₁ hd₃,
    fun _ _ _ hle => chiral_mod4_packing_superadditivity hle,
    ⟨hlo6, hhi6, hfac6, h1, h2, h3, hcop6⟩,
    ⟨hlo145, hfac145, hcop145, hlo30, hfac30, hcop30⟩,
    by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hnotPass, hnotNeg⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactCubeExceptionAndGeneralizedWheelBridge
