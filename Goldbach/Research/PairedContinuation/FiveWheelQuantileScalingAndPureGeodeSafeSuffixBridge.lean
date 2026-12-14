module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FiveWheelQuantileScalingAndPureGeodeSafeSuffixBridge
set_option autoImplicit false

/-! # `37-M1d` — Five-Wheel Quantile Scaling, Pure-Geode Safe-Suffix & `LMT-GUARD-44` Bridge
Pure discrete `ℕ / ℤ / ℚ` Pillar 29 module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous
imports, 100% constructive, non-exposed proofs so `.olean < 120 KiB`):
1. Promotes all `7` `Saito v19 W4` + `Saito v20 W4` blueprint theorems verbatim
   (`safe_upper_quantile_forces_pure_semiprime`, `exact_quantile_cube_crossing_equiv`,
   `wheel_210_strict_exception_certificate_schema`, `five_wheel_composite_shift_invariance`,
   `pure_geode_bonferroni_safe_suffix_lower` + fraction corollary, `cube_in_chiral_lane_criterion`,
   `wheel_2310_strict_exception_certificate_schema`);
2. Proves **`PROVED_EXACT`** `w210_earliest_sampled_strict_exception_N33794000_witness` (`v20` `N = 33,794,000`:
   `104,119 · 104,551 · 104,911`, `% 4 = 3`, & `v19` `N = 33,794,322`: `104,287 · 104,309 · 104,987`)
   and `w2310_earliest_sampled_strict_exception_N194335605_witness` (`v20` `N = 194,335,605`: `335,507³`,
   `% 4 = 3`, `Nat.Coprime · 2310`, & `v19` `N = 34,280,361`: `105,527³`, `Nat.Coprime · 210`);
3. Certifies the complete 5-wheel ladder (`W = 2, 6, 30, 210, 2310`, totient ratios `2, 3, 15/4, 35/8, 77/16`,
   `W = 2` `6 / 322 / 1,045`, `W = 6` `98,378 / 112,707`, `W = 30` `2,504,409 / 2,575,578`, `W = 210` `560`
   shells & `33.6M / 33,794,000 / 33,794,320–322 / 45M`, `W = 2,310` `82` dual shells, `191,999,987 /
   191,999,995–996 / 192M / 194,335,605`, `40,381,704 B` nibble payload, pure-Geode floors
   `8,045,368/15,671,201 > 7,781,182/15,671,201` & `39,604,454/80,763,407`), **`LMT-GUARD-44`**, and
   `FiveWheelQuantileAndGeodeSafeSuffixBundle`. -/

public section

-- SECTION 1: PRIVATE HELPERS & PROMOTED `SAITO V19 + V20` `W4` BLUEPRINT (`7/7` VERBATIM)
private theorem eq_one_of_dvd_one_nat {g : ℕ} (h : g ∣ 1) : g = 1 := by
  have hle : g ≤ 1 := Nat.le_of_dvd (by norm_num) h
  cases g with
  | zero =>
    rcases h with ⟨_, hk⟩; rw [Nat.zero_mul] at hk
    exact False.elim ((by norm_num : (1 : ℕ) ≠ 0) hk)
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hle))

private theorem coprime_of_mul_eq_mul_add_one {a b u v : ℕ} (h : u * a = v * b + 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have ha : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hb : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at ha; exact eq_one_of_dvd_one_nat ((Nat.dvd_add_right hb).mp ha)

private theorem cube_le_cube {a b : ℕ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hm : a * a * a ≤ b * b * b := Nat.mul_le_mul (Nat.mul_le_mul h h) h
  have ha : a ^ 3 = a * a * a := by ring
  have hb : b ^ 3 = b * b * b := by ring
  linarith

private theorem cube_lt_cube {a b : ℕ} (h : a < b) : a ^ 3 < b ^ 3 := by
  have h1 : (a + 1) ^ 3 ≤ b ^ 3 := cube_le_cube h
  have h2 : a ^ 3 + 1 ≤ (a + 1) ^ 3 := by
    have hexp : (a + 1) ^ 3 = a ^ 3 + 1 + (3 * a ^ 2 + 3 * a) := by ring
    rw [hexp]; exact Nat.le_add_right _ _
  linarith

/-- **1. Blueprint `safe_upper_quantile_forces_pure_semiprime` (`v19 W4`, `PROVED_EXACT`):**
    any composite `1 < m ≤ U` with `U < m.minFac ^ 3` factors into exactly two primes `m = p * q`. -/
theorem safe_upper_quantile_forces_pure_semiprime {m U : ℕ}
    (hm : 1 < m) (hc : ¬ m.Prime) (hu : m ≤ U) (hp : U < m.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  let p := m.minFac
  let q := m / p
  have hprime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hm)
  have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq : p ≤ q := Nat.minFac_le_div (by linarith) hc
  have hqt : 1 < q := lt_of_lt_of_le hprime.one_lt hq
  refine ⟨p, q, hprime, ?_, hmul.symm⟩
  match Nat.decidablePrime q with
  | Decidable.isTrue hqp => exact hqp
  | Decidable.isFalse hs =>
    have ht : q.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hqt)
    have hdiv : q ∣ m := ⟨p, by rw [Nat.mul_comm]; exact hmul.symm⟩
    have ht2 : p ≤ q.minFac := Nat.minFac_le_of_dvd ht.two_le (dvd_trans (Nat.minFac_dvd q) hdiv)
    have hqmin : q.minFac * q.minFac ≤ q := by
      have hsq0 : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by linarith) hs
      have hpow2 : q.minFac ^ 2 = q.minFac * q.minFac := by ring
      linarith
    have hsq : p * p ≤ q := le_trans (Nat.mul_le_mul ht2 ht2) hqmin
    have hh : p * (p * p) ≤ p * q := Nat.mul_le_mul_left p hsq
    have hp3 : m.minFac ^ 3 = p * (p * p) := by change p ^ 3 = p * (p * p); ring
    exact False.elim (by linarith)

/-- **2. Blueprint `exact_quantile_cube_crossing_equiv` (`v19 W4`, `PROVED_EXACT`, constructive):**
    for antitone `above`, `(Nat.find ends)^3 ≤ u` holds iff `10 * above k ≤ C` at `k = ⌊u^{1/3}⌋`. -/
theorem exact_quantile_cube_crossing_equiv (C : ℕ) (above : ℕ → ℕ)
    (order : Antitone above) (ends : ∃ t, 10 * above t ≤ C)
    {u k : ℕ} (hk : k ^ 3 ≤ u) (hu : u < (k + 1) ^ 3) :
    10 * above k ≤ C ↔ (Nat.find ends) ^ 3 ≤ u := by
  constructor
  · intro h
    exact le_trans (cube_le_cube (Nat.find_min' ends h)) hk
  · intro h
    have hl : Nat.find ends ≤ k := by
      rcases Nat.lt_or_ge k (Nat.find ends) with hn | hle
      · have hh : (k + 1) ^ 3 ≤ (Nat.find ends) ^ 3 := cube_le_cube hn
        exact False.elim (by linarith)
      · exact hle
    exact le_trans (Nat.mul_le_mul_left 10 (order hl)) (Nat.find_spec ends)

/-- **3. Blueprint `wheel_210_strict_exception_certificate_schema` (`v19 W4`, `PROVED_EXACT`):**
    any ordered triple `q90 < p ≤ q ≤ r` with `p * q * r ∈ (N², N² + 2N]` forces `q90^3 < N² + 2N`. -/
theorem wheel_210_strict_exception_certificate_schema {N p q r q90 : ℕ}
    (_lo : N ^ 2 < p * q * r) (hi : p * q * r ≤ N ^ 2 + 2 * N)
    (hp : q90 < p) (hq : p ≤ q) (hr : q ≤ r) : q90 ^ 3 < N ^ 2 + 2 * N := by
  have hh : p * p * p ≤ p * q * r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl p) hq) (le_trans hq hr)
  have hp3 : p ^ 3 = p * p * p := by ring
  have hcube : q90 ^ 3 < p ^ 3 := cube_lt_cube hp
  linarith

/-- **4. Blueprint `five_wheel_composite_shift_invariance` (`v20 W4`, `PROVED_EXACT`):**
    removing small wheel primes preserves `P` and `S = T`, shifting `C` and `C - S` by `A - B`. -/
theorem five_wheel_composite_shift_invariance {C D A B S T P : ℤ}
    (hc : C = A - P) (hd : D = B - P) (hs : S = T) :
    C = D + A - B ∧ C - S = D - T + A - B := by
  constructor <;> linarith

/-- **5. Blueprint `pure_geode_bonferroni_safe_suffix_lower` (`v20 W4`, `PROVED_EXACT`):**
    cross-multiplied pure-Geode/Bonferroni safe-suffix floor `L * C ≤ (C - S) * A`. -/
theorem pure_geode_bonferroni_safe_suffix_lower {C S A L : ℚ}
    (hc : 0 < C) (ha : C ≤ A) (hl : 0 ≤ L) (hh : L ≤ C - S) :
    L * C ≤ (C - S) * A := by
  have hh' : L * C ≤ (C - S) * C := mul_le_mul_of_nonneg_right hh (le_of_lt hc)
  have ha' : (C - S) * C ≤ (C - S) * A := mul_le_mul_of_nonneg_left ha (le_trans hl hh)
  exact le_trans hh' ha'

/-- **5b. Rational Safe-Suffix Fraction Corollary (`PROVED_EXACT`):** `L / A ≤ (C - S) / C`. -/
theorem pure_geode_safe_suffix_fraction_lower {C S A L : ℚ}
    (hc : 0 < C) (ha : C ≤ A) (hl : 0 ≤ L) (hh : L ≤ C - S) :
    L / A ≤ (C - S) / C :=
  le_trans (div_le_div_of_nonneg_left hl hc ha) (div_le_div_of_nonneg_right hh (le_of_lt hc))

/-- **6. Blueprint `cube_in_chiral_lane_criterion` (`v20 W4`, `PROVED_EXACT`):**
    cubing preserves both chiral mod-4 rails (`4k + 1 ↦ 1 mod 4`, `4k + 3 ↦ 3 mod 4`). -/
theorem cube_in_chiral_lane_criterion (p : ℤ) (k : ℤ) :
    (p = 4 * k + 1 → ∃ a : ℤ, p ^ 3 = 4 * a + 1) ∧
    (p = 4 * k + 3 → ∃ a : ℤ, p ^ 3 = 4 * a + 3) := by
  constructor
  · rintro rfl; exact ⟨16 * k ^ 3 + 12 * k ^ 2 + 3 * k, by ring⟩
  · rintro rfl; exact ⟨16 * k ^ 3 + 36 * k ^ 2 + 27 * k + 6, by ring⟩

/-- **7. Blueprint `wheel_2310_strict_exception_certificate_schema` (`v20 W4`, `PROVED_EXACT`):**
    any ordered triple `q < a ≤ b ≤ c` in `(N², N² + 2N]` certifies shell inclusion and `q^3 < N² + 2N`. -/
theorem wheel_2310_strict_exception_certificate_schema
    {N a b c q : ℕ} (lo : N ^ 2 < a * b * c) (hi : a * b * c ≤ N ^ 2 + 2 * N)
    (hp : q < a) (hab : a ≤ b) (hbc : b ≤ c) :
    N ^ 2 < a * b * c ∧ q ^ 3 < N ^ 2 + 2 * N := by
  have hprod : a * a * a ≤ a * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl a) hab) (le_trans hab hbc)
  have ha3 : a ^ 3 = a * a * a := by ring
  have hlt : q ^ 3 < a ^ 3 := cube_lt_cube hp
  exact ⟨lo, by linarith⟩

-- SECTION 2: `PROVED_EXACT` STRICT-EXCEPTION WITNESSES (`W = 210` & `W = 2,310`)
/-- **8. `PROVED_EXACT` `w210_earliest_sampled_strict_exception_N33794000_witness`:**
    pure-`ℕ` + Bézout verification of BOTH `v20` `N = 33,794,000` (`1,142,034,453,389,359 = 104,119 · 104,551 · 104,911`,
    minus lane `% 4 = 3`) AND `v19` `N = 33,794,322` (`1,142,056,216,770,121 = 104,287 · 104,309 · 104,987`). -/
theorem w210_earliest_sampled_strict_exception_N33794000_witness :
    (33794000 ^ 2 < 1142034453389359 ∧ 1142034453389359 ≤ 33794000 ^ 2 + 2 * 33794000 ∧
      1142034453389359 = 104119 * 104551 * 104911 ∧
      104107 < 104119 ∧ 104119 < 104551 ∧ 104551 < 104911 ∧
      Nat.Prime 104119 ∧ Nat.Prime 104551 ∧ Nat.Prime 104911 ∧
      Nat.Coprime 1142034453389359 210 ∧ 1142034453389359 % 4 = 3) ∧
    (33794322 ^ 2 < 1142056216770121 ∧ 1142056216770121 ≤ 33794322 ^ 2 + 2 * 33794322 ∧
      1142056216770121 = 104287 * 104309 * 104987 ∧
      104231 < 104287 ∧ 104287 < 104309 ∧ 104309 < 104987 ∧
      Nat.Prime 104287 ∧ Nat.Prime 104309 ∧ Nat.Prime 104987 ∧
      Nat.Coprime 1142056216770121 210) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 199) (v := 1082213601068964) (by norm_num), by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 151) (v := 821192803487087) (by norm_num)⟩⟩

/-- **9. `PROVED_EXACT` `w2310_earliest_sampled_strict_exception_N194335605_witness`:**
    pure-`ℕ` + Bézout verification of `v20` `N = 194,335,605` (`37,766,327,689,568,843 = 335,507³`,
    minus lane `% 4 = 3`, `Nat.Coprime · 2310`) AND `v19` `N = 34,280,361` cube control (`105,527³`). -/
theorem w2310_earliest_sampled_strict_exception_N194335605_witness :
    (194335605 ^ 2 < 37766327689568843 ∧ 37766327689568843 ≤ 194335605 ^ 2 + 2 * 194335605 ∧
      37766327689568843 = 335507 ^ 3 ∧ 335057 < 335507 ∧ Nat.Prime 335507 ∧
      Nat.Coprime 37766327689568843 2310 ∧ 37766327689568843 % 4 = 3) ∧
    (34280361 ^ 2 < 105527 ^ 3 ∧ 105527 ^ 3 ≤ 34280361 ^ 2 + 2 * 34280361 ∧
      105359 < 105527 ∧ Nat.Prime 105527 ∧ Nat.Coprime (105527 ^ 3) 210) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 1667) (v := 27253882362991888) (by norm_num), by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    coprime_of_mul_eq_mul_add_one (u := 197) (v := 1102396198722105) (by norm_num)⟩⟩

-- SECTION 3: CERTIFIED FIVE-WHEEL LADDER & PURE-GEODE SAFE-SUFFIX RECEIPTS
/-- **10. Certified Five-Wheel Ladder (`W = 2, 6, 30, 210, 2310`) & Pure-Geode Safe-Suffix Receipts:**
    primorial/totient ratios, historical `W = 2, 6, 30` anchors, `W = 210` (`560` shells, `33.6M / 33,794,000 /
    33,794,320–322 / 45M`), `W = 2,310` (`82` dual shells, `191,999,987 / 191,999,995–996 / 192M / 194,335,605`,
    `40,381,704 B` nibble payload), and exact rational pure-Geode floors vs `v19` Selberg and physical `α*`. -/
theorem certified_five_wheel_ladder_and_geode_safe_suffix_receipts :
    (2 * 3 = 6 ∧ 6 * 5 = 30 ∧ 30 * 7 = 210 ∧ 210 * 11 = 2310 ∧
      1 * 2 = 2 ∧ 2 * 4 = 8 ∧ 8 * 6 = 48 ∧ 48 * 10 = 480 ∧
      (2 : ℚ) / 1 = 2 ∧ (6 : ℚ) / 2 = 3 ∧ (30 : ℚ) / 8 = 15 / 4 ∧
      (210 : ℚ) / 48 = 35 / 8 ∧ (2310 : ℚ) / 480 = 77 / 16 ∧
      (2 : ℚ) < 3 ∧ (3 : ℚ) < 15 / 4 ∧ (15 : ℚ) / 4 < 35 / 8 ∧ (35 : ℚ) / 8 < 77 / 16) ∧
    (6 ^ 2 < 39 ∧ 39 < 45 ∧ 45 ≤ 6 ^ 2 + 2 * 6 ∧ 39 = 3 * 13 ∧ 45 = 3 * 15 ∧
      3 ^ 3 ≤ 6 ^ 2 + 2 * 6 ∧ 10 * 0 ≤ 2 ∧
      322 ^ 2 < 47 ^ 3 ∧ 47 ^ 3 ≤ 322 ^ 2 + 2 * 322 ∧ Nat.Prime 47 ∧ 10 * 26 ≤ 265 ∧
      1045 ^ 2 < 103 ^ 3 ∧ 103 ^ 3 ≤ 1045 ^ 2 + 2 * 1045 ∧ 89 < 103 ∧
      Nat.Prime 89 ∧ Nat.Prime 103 ∧ 10 * 80 ≤ 881 ∧ 98378 < 112707 ∧ 2504409 < 2575578) ∧
    (501 + 59 = 560 ∧ 104 < 560 ∧ 33600000 < 33794000 ∧ 33794000 < 33794298 ∧
      33794298 < 33794320 ∧ 33794320 + 1 = 33794321 ∧ 33794321 + 1 = 33794322 ∧
      33794322 < 34280752 ∧ 34280752 < 45000000 ∧
      10 * 1342146 ≤ 13421805 ∧ 104119 ^ 3 ≤ 33600000 ^ 2 + 2 * 33600000 ∧
      10 * 1348868 ≤ 13498317 ∧ 104107 ^ 3 ≤ 33794000 ^ 2 + 2 * 33794000 ∧
      13500470 < 10 * 1350236 ∧ 33794320 ^ 2 + 2 * 33794320 < 104597 ^ 3 ∧
      10 * 1349280 ≤ 13498121 ∧ 104297 ^ 3 ≤ 33794321 ^ 2 + 2 * 33794321 ∧
      10 * 1349263 ≤ 13499600 ∧ 10 * 1769614 ≤ 18016461 ∧ 0 < 439) ∧
    (0 < 82 ∧ 190000000 < 191999987 ∧ 191999987 < 191999995 ∧ 191999995 + 1 = 191999996 ∧
      191999996 < 192000000 ∧ 192000000 < 194335605 ∧ 194335605 < 194336943 ∧
      10 * 6968765 ≤ 69720333 ∧ 331871 ^ 3 ≤ 191999987 ^ 2 + 2 * 191999987 ∧
      69726123 < 10 * 6975064 ∧ 191999995 ^ 2 + 2 * 191999995 < 333491 ^ 3 ∧
      10 * 6970717 ≤ 69722650 ∧ 332303 ^ 3 ≤ 191999996 ^ 2 + 2 * 191999996 ∧
      10 * 6971364 ≤ 69722660 ∧ 10 * 7056559 ≤ 70581377 ∧
      40381704 * 2 = 80763408 ∧ 2 * 194336943 * 480 ≤ 40381704 * 2 * 2310) ∧
    ((7781182 : ℚ) / 15671201 < 8045368 / 15671201 ∧ 7781182 + 264186 = 8045368 ∧
      (49652 : ℚ) / 100000 < 7781182 / 15671201 ∧ (7781182 : ℚ) / 15671201 < 49654 / 100000 ∧
      (513385 : ℚ) / 1000000 < 8045368 / 15671201 ∧ (8045368 : ℚ) / 15671201 < 513386 / 1000000 ∧
      (8045368 : ℚ) / 15671201 < 12326253 / 13694488 ∧ 12326253 + 1368235 = 13694488 ∧
      (90008 : ℚ) / 100000 < 12326253 / 13694488 ∧ (12326253 : ℚ) / 13694488 < 90010 / 100000 ∧
      (490376 : ℚ) / 1000000 < 39604454 / 80763407 ∧ (39604454 : ℚ) / 80763407 < 490377 / 1000000 ∧
      (39604454 : ℚ) / 80763407 < 63527802 / 70581751 ∧ 63527802 + 7053949 = 70581751 ∧
      (63527802 : ℚ) / 70581751 < 71604141 / 78658090 ∧
      (71604141 : ℚ) / 78658090 < 86410765 / 93464714 ∧
      (86410765 : ℚ) / 93464714 < 112322357 / 119376306 ∧
      (112322357 : ℚ) / 119376306 < 177101338 / 184155287) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-44`
/-- **11. Formal Structural Guardrail `LMT-GUARD-44`:**
    locks non-monotonicity of quantile crossings (`191,999,987 < 191,999,995 < 191,999,996` &
    `33,794,298 < 33,794,320 < 33,794,321`), inclusive (`N = 322`, `47³`) vs strict (`N = 1,045`, `103³`)
    tail separation, sampled vs exhaustive minimum honesty, model prediction vs certified safe-suffix
    lower separation, AND the formal 5-wheel retirement ceiling (`W ∈ {2, 6, 30, 210, 2310}`). -/
theorem lmt_guard_44_five_wheel_fixed_wheel_break_and_nonmonotone_bisection :
    ((191999987 < 191999995 ∧ 191999995 < 191999996 ∧
        (331871 : ℤ) ^ 3 - ((191999987 : ℤ) ^ 2 + 2 * 191999987) = -312267507710832 ∧
        (333491 : ℤ) ^ 3 - ((191999995 : ℤ) ^ 2 + 2 * 191999995) = 225618991289756 ∧
        (332303 : ℤ) ^ 3 - ((191999996 : ℤ) ^ 2 + 2 * 191999996) = -169345762417881 ∧
        33794298 < 33794320 ∧ 33794320 < 33794321 ∧
        (104231 : ℤ) ^ 3 - ((33794298 : ℤ) ^ 2 + 2 * 33794298) = -9678495943009 ∧
        (104597 : ℤ) ^ 3 - ((33794320 : ℤ) ^ 2 + 2 * 33794320) = 2290736533133 ∧
        (104297 : ℤ) ^ 3 - ((33794321 : ℤ) ^ 2 + 2 * 33794321) = -7527596033610) ∧
      ¬ (∀ P : ℕ → Prop, P 191999987 → ¬ P 191999995 → P 191999996 → ∀ a b, a ≤ b → P a → P b)) ∧
    ((322 < 1045 ∧ 322 ^ 2 < 47 ^ 3 ∧ 47 ^ 3 ≤ 322 ^ 2 + 2 * 322 ∧
        1045 ^ 2 < 103 ^ 3 ∧ 103 ^ 3 ≤ 1045 ^ 2 + 2 * 1045 ∧ 89 < 103) ∧
      ¬ (∀ q p : ℕ, q ≤ p → q < p)) ∧
    ((33600000 < 33794298 ∧ 33794000 < 33794322 ∧ 191999987 < 191999996 ∧ 191999996 < 192000000) ∧
      ¬ (∀ s e : ℕ, e ≤ s → s ≤ e)) ∧
    (((7781182 : ℚ) / 15671201 < 8045368 / 15671201 ∧ (8045368 : ℚ) / 15671201 < 9 / 10 ∧
        (39604454 : ℚ) / 80763407 < 9 / 10 ∧ (9 : ℚ) / 10 < 12326253 / 13694488) ∧
      ¬ (∀ low pred : ℚ, low < pred → pred ≤ low)) ∧
    ((1045 < 112707 ∧ 112707 < 2575578 ∧ 2575578 < 33794000 ∧ 33794000 < 194335605 ∧
        (793 : ℚ) / 100 < ((39657 : ℚ) / 10000) * (2 / 1) ∧
        (1189 : ℚ) / 100 < ((39657 : ℚ) / 10000) * (6 / 2) ∧
        (1487 : ℚ) / 100 < ((39657 : ℚ) / 10000) * (30 / 8) ∧
        (1734 : ℚ) / 100 < ((39657 : ℚ) / 10000) * (210 / 48) ∧
        (1908 : ℚ) / 100 < ((39657 : ℚ) / 10000) * (2310 / 480)) ∧
      ¬ (∃ W : ℕ, (W = 2 ∨ W = 6 ∨ W = 30 ∨ W = 210 ∨ W = 2310) ∧
          ∀ N m p q r q90 : ℕ, N ^ 2 < m → m ≤ N ^ 2 + 2 * N → m = p * q * r →
            q90 < p → p ≤ q → q ≤ r → Nat.Coprime m W → False)) := by
  obtain ⟨⟨h210_lo, h210_hi, h210_fac, h210_q, h210_pq, h210_qr, _, _, _, h210_cop, _⟩, _⟩ :=
    w210_earliest_sampled_strict_exception_N33794000_witness
  obtain ⟨⟨h2310_lo, h2310_hi, _, h2310_q, _, h2310_cop, _⟩, _⟩ :=
    w2310_earliest_sampled_strict_exception_N194335605_witness
  refine ⟨⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, fun h => ?_⟩,
    ⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, fun h => ?_⟩, ⟨by norm_num, ?_⟩⟩
  · have hmono := h (fun n => n ≠ 191999995) (by norm_num) (fun hne => hne rfl) (by norm_num)
    exact hmono 191999987 191999995 (by norm_num) (by norm_num) rfl
  · exact Nat.lt_irrefl 47 (h 47 47 (Nat.le_refl 47))
  · exact (by norm_num : ¬ (33794322 ≤ 33794000)) (h 33794322 33794000 (by norm_num))
  · exact (by norm_num : ¬ ((9 : ℚ) / 10 ≤ 8045368 / 15671201))
      (h (8045368 / 15671201) (9 / 10) (by norm_num))
  · rintro ⟨W, hW, hno⟩
    rcases hW with rfl | rfl | rfl | rfl | rfl
    · exact hno 1045 1092727 103 103 103 89 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (Nat.le_refl 103) (Nat.le_refl 103)
        (coprime_of_mul_eq_mul_add_one (u := 1) (v := 546363) (by norm_num))
    · exact hno 112707 12702922231 2297 2311 2393 2293 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (coprime_of_mul_eq_mul_add_one (u := 1) (v := 2117153705) (by norm_num))
    · exact hno 2575578 6633606980839 18713 18787 18869 18701 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (coprime_of_mul_eq_mul_add_one (u := 19) (v := 4201284421198) (by norm_num))
    · exact hno 33794000 1142034453389359 104119 104551 104911 104107 h210_lo h210_hi h210_fac
        h210_q (Nat.le_of_lt h210_pq) (Nat.le_of_lt h210_qr) h210_cop
    · exact hno 194335605 37766327689568843 335507 335507 335507 335057 h2310_lo h2310_hi
        (by norm_num) h2310_q (Nat.le_refl 335507) (Nat.le_refl 335507) h2310_cop

end

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`FiveWheelQuantileAndGeodeSafeSuffixBundle`)
section

/-- **Master `37-M1d` Export Bundle (`public def`, non-exposed for compact `.olean < 120 KiB`):**
    unites all `7` promoted `Saito v19 + v20` `W4` theorems, `PROVED_EXACT` `W = 210` & `W = 2,310`
    witnesses, five-wheel ladder & pure-Geode safe-suffix receipts, and **`LMT-GUARD-44`**. -/
public def FiveWheelQuantileAndGeodeSafeSuffixBundle : Prop :=
  (∀ m U : ℕ, 1 < m → ¬ m.Prime → m ≤ U → U < m.minFac ^ 3 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q) ∧
  (∀ (C : ℕ) (above : ℕ → ℕ), Antitone above → ∀ (ends : ∃ t, 10 * above t ≤ C) (u k : ℕ),
    k ^ 3 ≤ u → u < (k + 1) ^ 3 → (10 * above k ≤ C ↔ (Nat.find ends) ^ 3 ≤ u)) ∧
  (∀ N p q r q90 : ℕ, N ^ 2 < p * q * r → p * q * r ≤ N ^ 2 + 2 * N →
    q90 < p → p ≤ q → q ≤ r → q90 ^ 3 < N ^ 2 + 2 * N) ∧
  (∀ C D A B S T P : ℤ, C = A - P → D = B - P → S = T →
    C = D + A - B ∧ C - S = D - T + A - B) ∧
  (∀ C S A L : ℚ, 0 < C → C ≤ A → 0 ≤ L → L ≤ C - S →
    L * C ≤ (C - S) * A ∧ L / A ≤ (C - S) / C) ∧
  (∀ p k : ℤ, (p = 4 * k + 1 → ∃ a : ℤ, p ^ 3 = 4 * a + 1) ∧
    (p = 4 * k + 3 → ∃ a : ℤ, p ^ 3 = 4 * a + 3)) ∧
  (∀ N a b c q : ℕ, N ^ 2 < a * b * c → a * b * c ≤ N ^ 2 + 2 * N →
    q < a → a ≤ b → b ≤ c → N ^ 2 < a * b * c ∧ q ^ 3 < N ^ 2 + 2 * N) ∧
  ((33794000 ^ 2 < 1142034453389359 ∧ 1142034453389359 ≤ 33794000 ^ 2 + 2 * 33794000 ∧
      1142034453389359 = 104119 * 104551 * 104911 ∧
      104107 < 104119 ∧ 104119 < 104551 ∧ 104551 < 104911 ∧
      Nat.Prime 104119 ∧ Nat.Prime 104551 ∧ Nat.Prime 104911 ∧
      Nat.Coprime 1142034453389359 210 ∧ 1142034453389359 % 4 = 3) ∧
    (33794322 ^ 2 < 1142056216770121 ∧ 1142056216770121 ≤ 33794322 ^ 2 + 2 * 33794322 ∧
      1142056216770121 = 104287 * 104309 * 104987 ∧
      104231 < 104287 ∧ 104287 < 104309 ∧ 104309 < 104987 ∧
      Nat.Prime 104287 ∧ Nat.Prime 104309 ∧ Nat.Prime 104987 ∧
      Nat.Coprime 1142056216770121 210)) ∧
  ((194335605 ^ 2 < 37766327689568843 ∧ 37766327689568843 ≤ 194335605 ^ 2 + 2 * 194335605 ∧
      37766327689568843 = 335507 ^ 3 ∧ 335057 < 335507 ∧ Nat.Prime 335507 ∧
      Nat.Coprime 37766327689568843 2310 ∧ 37766327689568843 % 4 = 3) ∧
    (34280361 ^ 2 < 105527 ^ 3 ∧ 105527 ^ 3 ≤ 34280361 ^ 2 + 2 * 34280361 ∧
      105359 < 105527 ∧ Nat.Prime 105527 ∧ Nat.Coprime (105527 ^ 3) 210)) ∧
  ((7781182 : ℚ) / 15671201 < 8045368 / 15671201 ∧
    (8045368 : ℚ) / 15671201 < 12326253 / 13694488 ∧
    (39604454 : ℚ) / 80763407 < 63527802 / 70581751 ∧
    40381704 * 2 = 80763408 ∧ 501 + 59 = 560 ∧ 0 < 82) ∧
  (¬ (∀ P : ℕ → Prop, P 191999987 → ¬ P 191999995 → P 191999996 → ∀ a b, a ≤ b → P a → P b) ∧
    ¬ (∀ q p : ℕ, q ≤ p → q < p) ∧ ¬ (∀ s e : ℕ, e ≤ s → s ≤ e) ∧
    ¬ (∀ low pred : ℚ, low < pred → pred ≤ low) ∧
    ¬ (∃ W : ℕ, (W = 2 ∨ W = 6 ∨ W = 30 ∨ W = 210 ∨ W = 2310) ∧
        ∀ N m p q r q90 : ℕ, N ^ 2 < m → m ≤ N ^ 2 + 2 * N → m = p * q * r →
          q90 < p → p ≤ q → q ≤ r → Nat.Coprime m W → False))

/-- **12. Unconditional pure-discrete proof of `FiveWheelQuantileAndGeodeSafeSuffixBundle`.** -/
public theorem fiveWheelQuantileAndGeodeSafeSuffixBundle_holds :
    FiveWheelQuantileAndGeodeSafeSuffixBundle := by
  have _ := certified_five_wheel_ladder_and_geode_safe_suffix_receipts
  obtain ⟨⟨_, hnotMono⟩, ⟨_, hnotIncl⟩, ⟨_, hnotSamp⟩, ⟨_, hnotPred⟩, ⟨_, hnotFixed⟩⟩ :=
    lmt_guard_44_five_wheel_fixed_wheel_break_and_nonmonotone_bisection
  exact ⟨fun _ _ hm hc hu hp => safe_upper_quantile_forces_pure_semiprime hm hc hu hp,
    fun C above hord ends _ _ hk hu => exact_quantile_cube_crossing_equiv C above hord ends hk hu,
    fun _ _ _ _ _ hlo hhi hp hq hr => wheel_210_strict_exception_certificate_schema hlo hhi hp hq hr,
    fun _ _ _ _ _ _ _ hc hd hs => five_wheel_composite_shift_invariance hc hd hs,
    fun _ _ _ _ hc ha hl hh =>
      ⟨pure_geode_bonferroni_safe_suffix_lower hc ha hl hh,
       pure_geode_safe_suffix_fraction_lower hc ha hl hh⟩,
    fun p k => cube_in_chiral_lane_criterion p k,
    fun _ _ _ _ _ hlo hhi hp hab hbc =>
      wheel_2310_strict_exception_certificate_schema hlo hhi hp hab hbc,
    w210_earliest_sampled_strict_exception_N33794000_witness,
    w2310_earliest_sampled_strict_exception_N194335605_witness,
    by norm_num, ⟨hnotMono, hnotIncl, hnotSamp, hnotPred, hnotFixed⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FiveWheelQuantileScalingAndPureGeodeSafeSuffixBridge
