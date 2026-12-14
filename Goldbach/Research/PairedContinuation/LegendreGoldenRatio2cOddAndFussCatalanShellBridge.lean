module

public import Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreGoldenRatio2cOddAndFussCatalanShellBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
  (legendreShellHi fussCatalanTermQ fussCatalanRatioQ fussCatalan_cubic_contraction_rat)

/-!
# Legendre Golden-Ratio `(2c-odd)` Midpoint Injectivity & `17-M3` `rho_shell` Contraction Bridge

Pure discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero nonconstructive imports):
1. **Parity-Tight Golden-Ratio `(2c-odd)` Midpoint Injectivity (`V329-PROMO-LEG-01`):**
   exact threshold `5 * N^2 + 4 * N + 4 ≤ 4 * m^2`, automatic same-parity lock `h₀ % 2 = h₁ % 2`
   and odd-slot span `≤ 2 * N - 2`, midpoint and odd factor-pair injectivity, 100% universal
   coverage of `Pure_P2_mid` (`1 ≤ q ≤ N / 2`), sharp quadratic sufficiency (plus odd-`N` sharpness
   witness `N = 5, q = 3, u = 9`), and the same-parity transition-band lock (`≤ 1` odd integer
   universally in `(goldenQlo N, goldenQhi N]` for all `N ≥ 2`).
2. **`17-M3` AM-GM Tautology Theorem (`AUDIT-CATCH-T3-17M3-PARAM`) & Non-Tautological `rho_shell`:**
   exact polynomial identity `1 - (27/4) * (1 - u) * u^2 = (3 * u - 2)^2 * (3 * u + 1) / 4`,
   `u = 99/100` (`1%` prime-density) witness, canonical `fussCatalanRhoShell`, falsifiability
   witness `567/160 > 1`, `EFT-OFF` ceiling `27/16 > 1`, and verified `C_3` shell contraction
   `< 27/64 < 1` wired directly into `fussCatalan_cubic_contraction_rat`.
-/

-- Section 1: Pure-`ℕ` Golden-Ratio `(2c-odd)` Midpoint Injectivity & Transition-Band Lock

/-- Pure-`ℕ` parity-tight Golden-Ratio `(2c-odd)` midpoint threshold `5 * N^2 + 4 * N + 4 ≤ 4 * m^2`. -/
def goldenRatio2cOddThresh (N m : ℕ) : Prop := 5 * N ^ 2 + 4 * N + 4 ≤ 4 * m ^ 2
/-- Sharp lower crossover `q_lo(N)` guaranteeing `goldenRatio2cOddThresh N ((q + u) / 2)`. -/
def goldenQlo (N : ℕ) : ℕ :=
  if N % 2 = 0 then (Nat.sqrt (5 * N ^ 2) - N) / 2
  else (Nat.sqrt (5 * N ^ 2 + 2 * N + 5) - (N + 1)) / 2
/-- Sharp upper crossover `q_hi(N)` above which `goldenRatio2cOddThresh N ((q + u) / 2)` fails. -/
def goldenQhi (N : ℕ) : ℕ :=
  if N % 2 = 0 then (Nat.sqrt (5 * N ^ 2 + 8 * N - 4) - N) / 2
  else (Nat.sqrt (5 * N ^ 2 + 6 * N + 1) - (N - 1)) / 2

private theorem sq_mod_two (a : ℕ) : a ^ 2 % 2 = a % 2 := by
  rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
private theorem add_two_le_of_lt_of_mod_two_eq {a b : ℕ} (hab : a < b) (hmod : a % 2 = b % 2) :
    a + 2 ≤ b :=
  (eq_or_lt_of_le (Nat.succ_le_of_lt hab)).elim
    (fun heq => by
      have hm := congrArg (· % 2) (Nat.add_one a ▸ heq); rw [Nat.add_mod, ← hmod] at hm
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> (rw [h] at hm; norm_num at hm))
    Nat.succ_le_of_lt
private theorem le_of_sub_mod_two_eq_one {a b : ℕ} (hodd : (a - b) % 2 = 1) : b ≤ a := by
  by_contra hgt; rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hgt))] at hodd; norm_num at hodd
private theorem even_sub_of_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : a ≤ b) :
    (b - a) % 2 = 0 := by
  have hm := congrArg (· % 2) (Nat.add_sub_of_le hab); rw [Nat.add_mod, ha, hb] at hm
  exact (Nat.mod_two_eq_zero_or_one (b - a)).resolve_right fun h1 => by rw [h1] at hm; norm_num at hm
private theorem two_mul_half_of_odd_add {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    2 * ((a + b) / 2) = a + b := by
  have hsum : (a + b) % 2 = 0 := by rw [Nat.add_mod, ha, hb]
  have hdm := Nat.div_add_mod (a + b) 2; rw [hsum] at hdm; linarith
private theorem mul_le_sq_add_mul_of_sub_le {q u C : ℕ} (hqu : q ≤ u) (h : u - q ≤ C) :
    q * u ≤ q ^ 2 + C * q := by
  rw [← Nat.add_sub_of_le hqu, mul_add, ← sq]
  exact Nat.add_le_add_left (by rw [mul_comm C q]; exact Nat.mul_le_mul_left q h) _
private theorem sq_add_mul_le_mul_of_le_sub {q u C : ℕ} (hqu : q ≤ u) (h : C ≤ u - q) :
    q ^ 2 + C * q ≤ q * u := by
  rw [← Nat.add_sub_of_le hqu, mul_add, ← sq]
  exact Nat.add_le_add_left (by rw [mul_comm C q]; exact Nat.mul_le_mul_left q h) _
private theorem odd_shell_endpoints_bound {N x : ℕ}
    (hx_lo : N ^ 2 < x) (hx_hi : x ≤ legendreShellHi N) (hx_odd : x % 2 = 1) :
    (N % 2 = 0 → N ^ 2 + 1 ≤ x ∧ x + 1 ≤ N ^ 2 + 2 * N) ∧
    (N % 2 = 1 → N ^ 2 + 2 ≤ x ∧ x ≤ N ^ 2 + 2 * N) := by
  unfold legendreShellHi at hx_hi
  refine ⟨fun hNe => ⟨hx_lo, ?_⟩, fun hNo => ⟨?_, hx_hi⟩⟩
  · have htop : (N ^ 2 + 2 * N) % 2 = 0 := by rw [Nat.add_mod, sq_mod_two, hNe, Nat.mul_mod_right]
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hx_hi fun heq => by rw [heq, htop] at hx_odd; norm_num at hx_odd)
  · have hbot : (N ^ 2 + 1) % 2 = 0 := by rw [Nat.add_mod, sq_mod_two, hNo]
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hx_lo fun heq => by rw [← heq, hbot] at hx_odd; norm_num at hx_odd)
private theorem odd_shell_span_aux {N x₀ x₁ : ℕ}
    (h0_lo : N ^ 2 < x₀) (h0_hi : x₀ ≤ legendreShellHi N) (h0_odd : x₀ % 2 = 1)
    (h1_lo : N ^ 2 < x₁) (h1_hi : x₁ ≤ legendreShellHi N) (h1_odd : x₁ % 2 = 1) :
    x₀ + 2 ≤ x₁ + 2 * N ∧ x₀ - x₁ ≤ 2 * N - 2 := by
  have hN1 : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0; subst hN0
    unfold legendreShellHi at h0_hi; rw [Nat.le_zero.mp h0_hi] at h0_odd; norm_num at h0_odd
  have hadd : x₀ + 2 ≤ x₁ + 2 * N := (Nat.mod_two_eq_zero_or_one N).elim
    (fun hNe => by
      have := (odd_shell_endpoints_bound h0_lo h0_hi h0_odd).1 hNe
      have := (odd_shell_endpoints_bound h1_lo h1_hi h1_odd).1 hNe; linarith)
    (fun hNo => by
      have := (odd_shell_endpoints_bound h0_lo h0_hi h0_odd).2 hNo
      have := (odd_shell_endpoints_bound h1_lo h1_hi h1_odd).2 hNo; linarith)
  have h2N_eq : 2 * N - 2 + 2 = 2 * N := Nat.sub_add_cancel (by linarith)
  exact ⟨hadd, Nat.sub_le_of_le_add (by linarith)⟩

/-- **Automatic same-parity and odd-span law:** two odd hits `m^2 - h₀^2` and `m^2 - h₁^2` inside
    `(N^2, (N + 1)^2)` automatically satisfy `h₀ % 2 = h₁ % 2` and differ by at most `2 * N - 2`. -/
theorem odd_diff_sq_same_parity_and_span {N m h₀ h₁ : ℕ}
    (h0_lo : N ^ 2 < m ^ 2 - h₀ ^ 2) (h0_hi : m ^ 2 - h₀ ^ 2 ≤ legendreShellHi N)
    (h0_odd : (m ^ 2 - h₀ ^ 2) % 2 = 1)
    (h1_lo : N ^ 2 < m ^ 2 - h₁ ^ 2) (h1_hi : m ^ 2 - h₁ ^ 2 ≤ legendreShellHi N)
    (h1_odd : (m ^ 2 - h₁ ^ 2) % 2 = 1) :
    h₀ % 2 = h₁ % 2 ∧
    (m ^ 2 - h₀ ^ 2) - (m ^ 2 - h₁ ^ 2) ≤ 2 * N - 2 ∧
    (m ^ 2 - h₁ ^ 2) - (m ^ 2 - h₀ ^ 2) ≤ 2 * N - 2 := by
  have hm0 := congrArg (· % 2) (Nat.sub_add_cancel (le_of_sub_mod_two_eq_one h0_odd))
  have hm1 := congrArg (· % 2) (Nat.sub_add_cancel (le_of_sub_mod_two_eq_one h1_odd))
  rw [Nat.add_mod, h0_odd, sq_mod_two] at hm0; rw [Nat.add_mod, h1_odd, sq_mod_two] at hm1
  have hpar : h₀ % 2 = h₁ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one h₀ with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one h₁ with hb | hb <;> rw [ha] at hm0 <;> rw [hb] at hm1
    · rw [ha, hb]
    · norm_num at hm0 hm1; linarith
    · norm_num at hm0 hm1; linarith
    · rw [ha, hb]
  exact ⟨hpar, (odd_shell_span_aux h0_lo h0_hi h0_odd h1_lo h1_hi h1_odd).2,
    (odd_shell_span_aux h1_lo h1_hi h1_odd h0_lo h0_hi h0_odd).2⟩

/-- **5-Line Pure-`ℕ` Golden-Ratio `(2c-odd)` Midpoint Injectivity (`V329-PROMO-LEG-01`):**
    Under `5 * N^2 + 4 * N + 4 ≤ 4 * m^2`, at most one `h` places an odd integer `m^2 - h^2`
    strictly inside `(N^2, (N + 1)^2)` (valid for all `N : ℕ`). -/
theorem goldenRatio_2c_odd_midpoint_injectivity {N m h₀ h₁ : ℕ}
    (hm : goldenRatio2cOddThresh N m)
    (h0_lo : N ^ 2 < m ^ 2 - h₀ ^ 2) (h0_hi : m ^ 2 - h₀ ^ 2 ≤ legendreShellHi N)
    (h0_odd : (m ^ 2 - h₀ ^ 2) % 2 = 1)
    (h1_lo : N ^ 2 < m ^ 2 - h₁ ^ 2) (h1_hi : m ^ 2 - h₁ ^ 2 ≤ legendreShellHi N)
    (h1_odd : (m ^ 2 - h₁ ^ 2) % 2 = 1) : h₀ = h₁ := by
  have haux : ∀ a b : ℕ, a < b →
      N ^ 2 < m ^ 2 - a ^ 2 → m ^ 2 - a ^ 2 ≤ legendreShellHi N → (m ^ 2 - a ^ 2) % 2 = 1 →
      N ^ 2 < m ^ 2 - b ^ 2 → m ^ 2 - b ^ 2 ≤ legendreShellHi N → (m ^ 2 - b ^ 2) % 2 = 1 →
      False := fun a b hab ha_lo ha_hi ha_odd hb_lo hb_hi hb_odd => by
    have hpar := (odd_diff_sq_same_parity_and_span ha_lo ha_hi ha_odd hb_lo hb_hi hb_odd).1
    have hspan := (odd_shell_span_aux ha_lo ha_hi ha_odd hb_lo hb_hi hb_odd).1
    have hstep : a + 2 ≤ b := add_two_le_of_lt_of_mod_two_eq hab hpar
    have heqa := Nat.sub_add_cancel (le_of_sub_mod_two_eq_one ha_odd)
    have heqb := Nat.sub_add_cancel (le_of_sub_mod_two_eq_one hb_odd)
    have hN_le : N ≤ 2 * a + 2 := by
      rcases le_or_gt N 2 with hle2 | hgt2
      · linarith
      · set k := N - 2; have hk : k + 2 = N := Nat.sub_add_cancel (by linarith)
        have hid : k ^ 2 + 4 * (N ^ 2 + 2 * N) = 5 * N ^ 2 + 4 * N + 4 := by rw [← hk]; ring
        have h4a : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
        unfold goldenRatio2cOddThresh at hm; unfold legendreShellHi at ha_hi
        have hsq_le : k ^ 2 ≤ (2 * a) ^ 2 := by linarith
        have hlin : k ≤ 2 * a := by
          by_contra hlt; have hlt' := Nat.lt_of_not_ge hlt
          have : (2 * a) ^ 2 < k ^ 2 := by rw [sq, sq]; exact Nat.mul_lt_mul'' hlt' hlt'
          linarith
        linarith
    have hb2_ge : (a + 2) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hstep 2
    linarith [show (a + 2) ^ 2 = a ^ 2 + 4 * a + 4 by ring]
  exact (lt_trichotomy h₀ h₁).elim
    (fun hlt => False.elim (haux h₀ h₁ hlt h0_lo h0_hi h0_odd h1_lo h1_hi h1_odd))
    fun h => h.elim id fun hgt => False.elim (haux h₁ h₀ hgt h1_lo h1_hi h1_odd h0_lo h0_hi h0_odd)

private theorem odd_pair_to_diff_sq {m q u : ℕ}
    (hq_odd : q % 2 = 1) (hu_odd : u % 2 = 1) (hqu : q ≤ u) (hsum : q + u = 2 * m) :
    let h := (u - q) / 2
    q = m - h ∧ u = m + h ∧ q * u = m ^ 2 - h ^ 2 ∧ (q * u) % 2 = 1 := by
  dsimp only; set d := u - q; set h := d / 2
  have hadd : q + d = u := Nat.add_sub_of_le hqu
  have h2h : 2 * h = d := by
    have hdm : 2 * h + d % 2 = d := Nat.div_add_mod d 2
    rw [even_sub_of_odd hq_odd hu_odd hqu] at hdm; linarith
  have hqm : q + h = m := by linarith
  have hmul_eq : q * u = m ^ 2 - h ^ 2 :=
    (Nat.sub_eq_of_eq_add (calc m ^ 2 = (q + h) ^ 2 := by rw [hqm]
      _ = q * (q + 2 * h) + h ^ 2 := by ring
      _ = q * u + h ^ 2 := by rw [show q + 2 * h = u by linarith])).symm
  exact ⟨(Nat.sub_eq_of_eq_add hqm.symm).symm, by linarith, hmul_eq, by rw [Nat.mul_mod, hq_odd, hu_odd]⟩

/-- **Odd Factor-Pair Midpoint Injectivity under `(2c-odd)`:**
    Two ordered odd factorizations `q₁ ≤ u₁` and `q₂ ≤ u₂` in `(N^2, (N + 1)^2)` sharing midpoint
    `q₁ + u₁ = q₂ + u₂ = 2 * m` with `5 * N^2 + 4 * N + 4 ≤ 4 * m^2` satisfy `q₁ = q₂ ∧ u₁ = u₂`. -/
theorem goldenRatio_2c_odd_factor_pair_injective {N m q₁ u₁ q₂ u₂ : ℕ}
    (hm : goldenRatio2cOddThresh N m)
    (hq1_odd : q₁ % 2 = 1) (hu1_odd : u₁ % 2 = 1) (hq1u1 : q₁ ≤ u₁) (h1_sum : q₁ + u₁ = 2 * m)
    (h1_lo : N ^ 2 < q₁ * u₁) (h1_hi : q₁ * u₁ ≤ legendreShellHi N)
    (hq2_odd : q₂ % 2 = 1) (hu2_odd : u₂ % 2 = 1) (hq2u2 : q₂ ≤ u₂) (h2_sum : q₂ + u₂ = 2 * m)
    (h2_lo : N ^ 2 < q₂ * u₂) (h2_hi : q₂ * u₂ ≤ legendreShellHi N) :
    q₁ = q₂ ∧ u₁ = u₂ := by
  obtain ⟨hq1, hu1, hmul1, hodd1⟩ := odd_pair_to_diff_sq hq1_odd hu1_odd hq1u1 h1_sum
  obtain ⟨hq2, hu2, hmul2, hodd2⟩ := odd_pair_to_diff_sq hq2_odd hu2_odd hq2u2 h2_sum
  have hh := goldenRatio_2c_odd_midpoint_injectivity hm
    (hmul1 ▸ h1_lo) (hmul1 ▸ h1_hi) (hmul1 ▸ hodd1) (hmul2 ▸ h2_lo) (hmul2 ▸ h2_hi) (hmul2 ▸ hodd2)
  exact ⟨by rw [hq1, hq2, hh], by rw [hu1, hu2, hh]⟩

/-- **100% Universal Coverage of `Pure_P2_mid` (`1 ≤ q ≤ N / 2`) for ALL `N ≥ 2`:**
    Every odd factor pair `(q, u)` with `1 ≤ q ≤ N / 2` and `N^2 < q * u` satisfies the strict
    `(2c-odd)` golden-ratio threshold `5 * N^2 + 4 * N + 4 < 4 * m^2` with `2 * m = q + u`. -/
theorem goldenRatio_2c_odd_covers_all_pure_P2_mid {N q u : ℕ}
    (hq_pos : 1 ≤ q) (hq_mid : q ≤ N / 2)
    (hq_odd : q % 2 = 1) (hu_odd : u % 2 = 1) (hlo : N ^ 2 < q * u) :
    let m := (q + u) / 2
    2 * m = q + u ∧ goldenRatio2cOddThresh N m ∧ 5 * N ^ 2 + 4 * N + 4 < 4 * m ^ 2 := by
  dsimp only; set m := (q + u) / 2
  have h2m : 2 * m = q + u := two_mul_half_of_odd_add hq_odd hu_odd
  have h2q_le : 2 * q ≤ N := by have := Nat.mul_div_le N 2; linarith [Nat.mul_le_mul_left 2 hq_mid]
  have h4q2_le : 4 * q ^ 2 ≤ N ^ 2 := by
    have := Nat.pow_le_pow_left h2q_le 2; linarith [show (2 * q) ^ 2 = 4 * q ^ 2 by ring]
  have hz : (5 * (N : ℤ) ^ 2 + 4 * (N : ℤ) + 4) * (q : ℤ) ^ 2 <
      ((q : ℤ) ^ 2 + (N : ℤ) ^ 2 + 1) ^ 2 := by
    set d : ℤ := (N : ℤ) ^ 2 - 4 * (q : ℤ) ^ 2
    have hcast : (4 : ℤ) * (q : ℤ) ^ 2 ≤ (N : ℤ) ^ 2 := by exact_mod_cast h4q2_le
    have hd : 0 ≤ d := by dsimp only [d]; linarith
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N; have hN2 : (0 : ℤ) ≤ (N : ℤ) ^ 2 := sq_nonneg _
    have hsq1 : (0 : ℤ) ≤ d ^ 2 := sq_nonneg d; have hsq2 : (0 : ℤ) ≤ (5 * (N : ℤ) - 8) ^ 2 := sq_nonneg _
    have hmul_d : 0 ≤ 5 * (10 * (N : ℤ) ^ 2 + 16 * (N : ℤ) + 8) * d := mul_nonneg (by linarith) hd
    have hmul_N : 0 ≤ (N : ℤ) ^ 2 * ((5 * (N : ℤ) - 8) ^ 2 + 56) := mul_nonneg hN2 (by linarith)
    have hid : 80 * (((q : ℤ) ^ 2 + (N : ℤ) ^ 2 + 1) ^ 2 -
        (5 * (N : ℤ) ^ 2 + 4 * (N : ℤ) + 4) * (q : ℤ) ^ 2) =
        5 * d ^ 2 + 5 * (10 * (N : ℤ) ^ 2 + 16 * (N : ℤ) + 8) * d +
        (N : ℤ) ^ 2 * ((5 * (N : ℤ) - 8) ^ 2 + 56) + 80 := by dsimp only [d]; ring
    linarith
  have hnat_lt : (5 * N ^ 2 + 4 * N + 4) * q ^ 2 < (q ^ 2 + N ^ 2 + 1) ^ 2 := by exact_mod_cast hz
  have hsq_le : (q ^ 2 + N ^ 2 + 1) ^ 2 ≤ (q + u) ^ 2 * q ^ 2 :=
    calc (q ^ 2 + N ^ 2 + 1) ^ 2 ≤ ((q + u) * q) ^ 2 :=
          Nat.pow_le_pow_left (by linarith [show q ^ 2 + q * u = (q + u) * q by ring]) 2
      _ = (q + u) ^ 2 * q ^ 2 := by ring
  have hstrict : 5 * N ^ 2 + 4 * N + 4 < 4 * m ^ 2 := by
    have h4m2 : (q + u) ^ 2 = 4 * m ^ 2 := by rw [← h2m]; ring
    exact lt_of_mul_lt_mul_right (h4m2 ▸ lt_of_lt_of_le hnat_lt hsq_le) (Nat.zero_le (q ^ 2))
  exact ⟨h2m, le_of_lt hstrict, hstrict⟩

/-- **Sharp Golden-Ratio Quadratic Sufficiency (`∀ N : ℕ`):**
    Universally `q^2 + (N + 1) * q ≤ N^2 + 1` (and for even `N`, `q^2 + N * q ≤ N^2`) forces
    `5 * N^2 + 4 * N + 4 < 4 * m^2`. -/
theorem goldenRatio_2c_odd_sharp_quadratic_sufficiency {N q u : ℕ}
    (hq_pos : 1 ≤ q) (hq_odd : q % 2 = 1) (hu_odd : u % 2 = 1) (hlo : N ^ 2 < q * u)
    (hquad : q ^ 2 + (N + 1) * q ≤ N ^ 2 + 1 ∨ (N % 2 = 0 ∧ q ^ 2 + N * q ≤ N ^ 2)) :
    let m := (q + u) / 2
    2 * m = q + u ∧ goldenRatio2cOddThresh N m ∧ 5 * N ^ 2 + 4 * N + 4 < 4 * m ^ 2 := by
  dsimp only; set m := (q + u) / 2
  have h2m : 2 * m = q + u := two_mul_half_of_odd_add hq_odd hu_odd
  have hq2_le : q ^ 2 ≤ N ^ 2 := hquad.elim (fun h => by nlinarith) (fun h => Nat.le_of_add_right_le h.2)
  have hqu : q ≤ u := by
    by_contra hgt
    have : q * u ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left q (le_of_lt (Nat.lt_of_not_ge hgt))
    linarith
  set d := u - q; have hadd : q + d = u := Nat.add_sub_of_le hqu
  have hdiff_even : d % 2 = 0 := even_sub_of_odd hq_odd hu_odd hqu
  have hsq_id : (q + u) ^ 2 = d ^ 2 + 4 * (q * u) := by rw [← hadd]; ring
  have hstrict : 5 * N ^ 2 + 4 * N + 4 < (q + u) ^ 2 := by
    rcases Nat.mod_two_eq_zero_or_one N with hNe | hNo
    · have hqN : q ^ 2 + N * q ≤ N ^ 2 := hquad.elim (fun h => by nlinarith) (fun h => h.2)
      have hgtN : N < d := by
        by_contra hle; have := mul_le_sq_add_mul_of_sub_le hqu (Nat.le_of_not_gt hle); linarith
      have hsq_diff : (N + 2) ^ 2 ≤ d ^ 2 :=
        Nat.pow_le_pow_left (add_two_le_of_lt_of_mod_two_eq hgtN (by rw [hNe, hdiff_even])) 2
      linarith [show (N + 2) ^ 2 + 4 * (N ^ 2 + 1) = 5 * N ^ 2 + 4 * N + 8 by ring]
    · have hqN1 : q ^ 2 + (N + 1) * q ≤ N ^ 2 + 1 :=
        hquad.elim id fun h => by rw [hNo] at h; norm_num at h
      have hlo2 : N ^ 2 + 2 ≤ q * u :=
        add_two_le_of_lt_of_mod_two_eq hlo (by rw [sq_mod_two, hNo, Nat.mul_mod, hq_odd, hu_odd])
      have hgtN1 : N + 1 < d := by
        by_contra hle; have := mul_le_sq_add_mul_of_sub_le hqu (Nat.le_of_not_gt hle); linarith
      have hsq_diff : (N + 3) ^ 2 ≤ d ^ 2 :=
        Nat.pow_le_pow_left (add_two_le_of_lt_of_mod_two_eq hgtN1 (by rw [Nat.add_mod, hNo, hdiff_even])) 2
      linarith [show (N + 3) ^ 2 + 4 * (N ^ 2 + 2) = 5 * N ^ 2 + 6 * N + 17 by ring]
  have h4m2 : (q + u) ^ 2 = 4 * m ^ 2 := by rw [← h2m]; ring
  rw [h4m2] at hstrict; exact ⟨h2m, le_of_lt hstrict, hstrict⟩

/-- **Exact Odd-`N` Sharpness Witness (`N = 5, q = 3, u = 9`):**
    Shows `q^2 + N * q ≤ N^2` is tight for even `N` and strictly requires `q^2 + (N + 1) * q ≤ N^2 + 1`
    for odd `N` (`3^2 + 5 * 3 = 24 ≤ 25`, `3 * 9 = 27 ∈ (25, 35]`, yet `12^2 = 144 < 149`). -/
theorem goldenRatio_2c_odd_even_quadratic_sharp_counterexample_N5 :
    3 ^ 2 + 5 * 3 ≤ 5 ^ 2 ∧ 5 ^ 2 < 3 * 9 ∧ 3 * 9 ≤ legendreShellHi 5 ∧
    (3 + 9) ^ 2 < 5 * 5 ^ 2 + 4 * 5 + 4 := by
  unfold legendreShellHi; norm_num

private theorem le_half_sub_sqrt_iff {A B q : ℕ} (hBA : B ≤ Nat.sqrt A) :
    q ≤ (Nat.sqrt A - B) / 2 ↔ (2 * q + B) ^ 2 ≤ A := by
  constructor
  · intro hq
    have h2q : 2 * q ≤ Nat.sqrt A - B := by have := Nat.mul_div_le (Nat.sqrt A - B) 2; linarith [Nat.mul_le_mul_left 2 hq]
    have h2qB : 2 * q + B ≤ Nat.sqrt A := by have := Nat.sub_add_cancel hBA; linarith
    exact le_trans (Nat.pow_le_pow_left h2qB 2) (by rw [sq]; exact Nat.sqrt_le A)
  · intro hsq
    have hle_s : 2 * q + B ≤ Nat.sqrt A := Nat.le_sqrt.mpr (by rw [← sq]; exact hsq)
    have h2q : 2 * q ≤ Nat.sqrt A - B := by have := Nat.sub_add_cancel hBA; linarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)

/-- **Exact quadratic characterizations of `goldenQlo N` and `goldenQhi N` (`∀ N ≥ 2`):** -/
theorem goldenQlo_goldenQhi_quadratic_iff {N q : ℕ} (hN : 2 ≤ N) :
    (N % 2 = 0 → (q ≤ goldenQlo N ↔ q ^ 2 + N * q ≤ N ^ 2)) ∧
    (N % 2 = 1 → (q ≤ goldenQlo N ↔ q ^ 2 + (N + 1) * q ≤ N ^ 2 + 1)) ∧
    (N % 2 = 0 → (q ≤ goldenQhi N ↔ q ^ 2 + N * q ≤ N ^ 2 + 2 * N - 1)) ∧
    (N % 2 = 1 → (q ≤ goldenQhi N ↔ q ^ 2 + (N - 1) * q ≤ N ^ 2 + 2 * N)) := by
  have h1 : N ≤ Nat.sqrt (5 * N ^ 2) := Nat.le_sqrt.mpr (by nlinarith)
  have h2 : N + 1 ≤ Nat.sqrt (5 * N ^ 2 + 2 * N + 5) := Nat.le_sqrt.mpr (by nlinarith)
  have hs4 : 5 * N ^ 2 + 8 * N - 4 + 4 = 5 * N ^ 2 + 8 * N :=
    Nat.sub_add_cancel (Nat.le_add_left_of_le (by linarith : 4 ≤ 8 * N))
  have h3 : N ≤ Nat.sqrt (5 * N ^ 2 + 8 * N - 4) := Nat.le_sqrt.mpr (by nlinarith)
  have h4 : N - 1 ≤ Nat.sqrt (5 * N ^ 2 + 6 * N + 1) := Nat.le_sqrt.mpr (by have := Nat.sub_le N 1; nlinarith)
  refine ⟨fun hNe => ?_, fun hNo => ?_, fun hNe => ?_, fun hNo => ?_⟩
  · simp only [goldenQlo, hNe, ↓reduceIte]; rw [le_half_sub_sqrt_iff h1,
      show (2 * q + N) ^ 2 = 4 * (q ^ 2 + N * q) + N ^ 2 by ring]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [goldenQlo, hNo, Nat.one_ne_zero, ↓reduceIte]; rw [le_half_sub_sqrt_iff h2,
      show (2 * q + (N + 1)) ^ 2 = 4 * (q ^ 2 + (N + 1) * q) + N ^ 2 + 2 * N + 1 by ring]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [goldenQhi, hNe, ↓reduceIte]; rw [le_half_sub_sqrt_iff h3]
    have hs1 : N ^ 2 + 2 * N - 1 + 1 = N ^ 2 + 2 * N :=
      Nat.sub_add_cancel (Nat.le_add_left_of_le (by linarith : 1 ≤ 2 * N))
    rw [show (2 * q + N) ^ 2 = 4 * (q ^ 2 + N * q) + N ^ 2 by ring]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [goldenQhi, hNo, Nat.one_ne_zero, ↓reduceIte]; rw [le_half_sub_sqrt_iff h4]
    set k := N - 1; have hk : k + 1 = N := Nat.sub_add_cancel (by linarith)
    rw [show (2 * q + k) ^ 2 = 4 * (q ^ 2 + k * q) + k ^ 2 by ring,
      show 5 * N ^ 2 + 6 * N + 1 = 4 * (N ^ 2 + 2 * N) + k ^ 2 by rw [← hk]; ring]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Exact Same-Parity Threshold Guarantee (`q ≤ goldenQlo N`) & Failure (`q > goldenQhi N`):** -/
theorem goldenRatio_2c_odd_same_parity_threshold_bounds {N q u : ℕ} (hN : 2 ≤ N)
    (hq_pos : 1 ≤ q) (hq_odd : q % 2 = 1) (hu_odd : u % 2 = 1)
    (hlo : N ^ 2 < q * u) (hhi : q * u ≤ legendreShellHi N) :
    (q ≤ goldenQlo N → goldenRatio2cOddThresh N ((q + u) / 2)) ∧
    (goldenQhi N < q → q ≤ u → ¬ goldenRatio2cOddThresh N ((q + u) / 2)) := by
  have hiff := goldenQlo_goldenQhi_quadratic_iff (q := q) hN
  refine ⟨fun hle => ?_, fun hgt hqu => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one N with hNe | hNo
    · exact (goldenRatio_2c_odd_sharp_quadratic_sufficiency hq_pos hq_odd hu_odd hlo
        (Or.inr ⟨hNe, (hiff.1 hNe).mp hle⟩)).2.1
    · exact (goldenRatio_2c_odd_sharp_quadratic_sufficiency hq_pos hq_odd hu_odd hlo
        (Or.inl ((hiff.2.1 hNo).mp hle))).2.1
  · have h2m : 2 * ((q + u) / 2) = q + u := two_mul_half_of_odd_add hq_odd hu_odd
    set d := u - q; have hadd : q + d = u := Nat.add_sub_of_le hqu
    have hdiff_even : d % 2 = 0 := even_sub_of_odd hq_odd hu_odd hqu
    have hprod_odd : (q * u) % 2 = 1 := by rw [Nat.mul_mod, hq_odd, hu_odd]
    have hsq_id : 4 * ((q + u) / 2) ^ 2 = d ^ 2 + 4 * (q * u) :=
      calc 4 * ((q + u) / 2) ^ 2 = (2 * ((q + u) / 2)) ^ 2 := by ring
        _ = (q + u) ^ 2 := by rw [h2m]
        _ = d ^ 2 + 4 * (q * u) := by rw [← hadd]; ring
    unfold goldenRatio2cOddThresh
    rcases Nat.mod_two_eq_zero_or_one N with hNe | hNo
    · have hnot : N ^ 2 + 2 * N - 1 < q ^ 2 + N * q :=
        Nat.lt_of_not_ge fun h => not_le_of_gt hgt ((hiff.2.2.1 hNe).mpr h)
      have htop := (odd_shell_endpoints_bound hlo hhi hprod_odd).1 hNe
      have hs1 : N ^ 2 + 2 * N - 1 + 1 = N ^ 2 + 2 * N :=
        Nat.sub_add_cancel (Nat.le_add_left_of_le (by linarith : 1 ≤ 2 * N))
      have hltN : d < N := by
        by_contra hge; have := sq_add_mul_le_mul_of_le_sub hqu (Nat.le_of_not_lt hge); linarith
      set k := N - 2; have hk : k + 2 = N := Nat.sub_add_cancel hN
      have hle_k : d ≤ k := by have := add_two_le_of_lt_of_mod_two_eq hltN (by rw [hdiff_even, hNe]); linarith
      have hsq_diff : d ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle_k 2
      have hcalc : k ^ 2 + 4 * (N ^ 2 + 2 * N) = 5 * N ^ 2 + 4 * N + 4 := by rw [← hk]; ring
      linarith
    · have hN3 : 3 ≤ N := (eq_or_lt_of_le hN).elim (fun h => by rw [← h] at hNo; norm_num at hNo) id
      have hnot : N ^ 2 + 2 * N < q ^ 2 + (N - 1) * q :=
        Nat.lt_of_not_ge fun h => not_le_of_gt hgt ((hiff.2.2.2 hNo).mpr h)
      unfold legendreShellHi at hhi
      have hltN1 : d < N - 1 := by
        by_contra hge; have := sq_add_mul_le_mul_of_le_sub hqu (Nat.le_of_not_lt hge); linarith
      set k := N - 3; have hk : k + 3 = N := Nat.sub_add_cancel hN3
      have hk2 : k + 2 = N - 1 := by have := Nat.sub_add_cancel (by linarith : 1 ≤ N); linarith
      have hN1_even : (N - 1) % 2 = 0 := even_sub_of_odd (by norm_num) hNo (by linarith)
      have hle_k : d ≤ k := by have := add_two_le_of_lt_of_mod_two_eq hltN1 (by rw [hdiff_even, hN1_even]); linarith
      have hsq_diff : d ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle_k 2
      have hcalc : k ^ 2 + 4 * (N ^ 2 + 2 * N) = 5 * N ^ 2 + 2 * N + 9 := by rw [← hk]; ring
      linarith

/-- **Sharp Same-Parity Transition-Band Width Lock (`≤ 1` Odd Integer Universally `∀ N ≥ 2`):**
    Even `N`: width `≤ 1`; Odd `N`: width `≤ 2`; universally at most one odd integer lies in
    `(goldenQlo N, goldenQhi N]`. -/
theorem transition_band_at_most_one_odd_int {N : ℕ} (hN : 2 ≤ N) :
    goldenQlo N ≤ goldenQhi N ∧
    (N % 2 = 0 → goldenQhi N - goldenQlo N ≤ 1) ∧
    (N % 2 = 1 → goldenQhi N - goldenQlo N ≤ 2) ∧
    goldenQhi N - goldenQlo N ≤ 2 ∧
    ((Finset.Ioc (goldenQlo N) (goldenQhi N)).filter (fun q => q % 2 = 1)).card ≤ 1 ∧
    (∀ q₁ q₂ : ℕ, goldenQlo N < q₁ → q₁ ≤ goldenQhi N → q₁ % 2 = 1 →
      goldenQlo N < q₂ → q₂ ≤ goldenQhi N → q₂ % 2 = 1 → q₁ = q₂) := by
  have heven_bnd : N % 2 = 0 → goldenQlo N ≤ goldenQhi N ∧ goldenQhi N - goldenQlo N ≤ 1 := fun hNe => by
    simp only [goldenQlo, goldenQhi, hNe, ↓reduceIte]
    set s₀ := Nat.sqrt (5 * N ^ 2); set s₁ := Nat.sqrt (5 * N ^ 2 + 8 * N - 4)
    have h4 : 5 * N ^ 2 + 8 * N - 4 + 4 = 5 * N ^ 2 + 8 * N :=
      Nat.sub_add_cancel (Nat.le_add_left_of_le (by linarith : 4 ≤ 8 * N))
    have hs_le : s₀ ≤ s₁ := Nat.sqrt_le_sqrt (by linarith)
    have h2N_le : 2 * N ≤ s₀ := Nat.le_sqrt.mpr (by nlinarith)
    have hlt_sq : 5 * N ^ 2 < (s₀ + 1) ^ 2 := by rw [sq (s₀ + 1)]; exact Nat.lt_succ_sqrt _
    have hs1_lt : s₁ < s₀ + 3 := Nat.sqrt_lt'.mpr (by linarith [show (s₀ + 3) ^ 2 = (s₀ + 1) ^ 2 + 4 * s₀ + 8 by ring])
    have hsub_le : s₁ - N ≤ (s₀ - N) + 1 * 2 := by
      have := Nat.sub_add_cancel (show N ≤ s₀ by linarith); have := Nat.sub_add_cancel (show N ≤ s₁ by linarith); linarith
    have hdiv_le : (s₁ - N) / 2 ≤ (s₀ - N) / 2 + 1 :=
      calc (s₁ - N) / 2 ≤ ((s₀ - N) + 1 * 2) / 2 := Nat.div_le_div_right hsub_le
        _ = (s₀ - N) / 2 + 1 := Nat.add_mul_div_right (s₀ - N) 1 (by norm_num : 0 < 2)
    exact ⟨Nat.div_le_div_right (Nat.sub_le_sub_right hs_le N), Nat.sub_le_of_le_add (by linarith)⟩
  have hodd_bnd : N % 2 = 1 → goldenQlo N ≤ goldenQhi N ∧ goldenQhi N - goldenQlo N ≤ 2 := fun hNo => by
    simp only [goldenQlo, goldenQhi, hNo, Nat.one_ne_zero, ↓reduceIte]
    set s₀ := Nat.sqrt (5 * N ^ 2 + 2 * N + 5); set s₁ := Nat.sqrt (5 * N ^ 2 + 6 * N + 1)
    have hs_le : s₀ ≤ s₁ := Nat.sqrt_le_sqrt (by linarith)
    have h2N_le : 2 * N ≤ s₀ := Nat.le_sqrt.mpr (by nlinarith)
    have hlt_sq : 5 * N ^ 2 + 2 * N + 5 < (s₀ + 1) ^ 2 := by rw [sq (s₀ + 1)]; exact Nat.lt_succ_sqrt _
    have hs1_lt : s₁ < s₀ + 2 := Nat.sqrt_lt'.mpr (by linarith [show (s₀ + 2) ^ 2 = (s₀ + 1) ^ 2 + 2 * s₀ + 3 by ring])
    have hNm1 : N - 1 + 1 = N := Nat.sub_add_cancel (by linarith)
    have hlo_le : s₀ - (N + 1) ≤ s₁ - (N - 1) := by
      have := Nat.sub_add_cancel (show N + 1 ≤ s₀ by linarith); have := Nat.sub_add_cancel (show N - 1 ≤ s₁ by linarith); linarith
    have hsub_le : s₁ - (N - 1) ≤ (s₀ - (N + 1)) + 2 * 2 := by
      have := Nat.sub_add_cancel (show N + 1 ≤ s₀ by linarith); have := Nat.sub_add_cancel (show N - 1 ≤ s₁ by linarith); linarith
    have hdiv_le : (s₁ - (N - 1)) / 2 ≤ (s₀ - (N + 1)) / 2 + 2 :=
      calc (s₁ - (N - 1)) / 2 ≤ ((s₀ - (N + 1)) + 2 * 2) / 2 := Nat.div_le_div_right hsub_le
        _ = (s₀ - (N + 1)) / 2 + 2 := Nat.add_mul_div_right (s₀ - (N + 1)) 2 (by norm_num : 0 < 2)
    exact ⟨Nat.div_le_div_right hlo_le, Nat.sub_le_of_le_add (by linarith)⟩
  have hle_all : goldenQlo N ≤ goldenQhi N :=
    (Nat.mod_two_eq_zero_or_one N).elim (fun h => (heven_bnd h).1) (fun h => (hodd_bnd h).1)
  have hw2 : goldenQhi N - goldenQlo N ≤ 2 :=
    (Nat.mod_two_eq_zero_or_one N).elim (fun h => le_trans (heven_bnd h).2 (by norm_num)) (fun h => (hodd_bnd h).2)
  have huniq : ∀ q₁ q₂ : ℕ, goldenQlo N < q₁ → q₁ ≤ goldenQhi N → q₁ % 2 = 1 →
      goldenQlo N < q₂ → q₂ ≤ goldenQhi N → q₂ % 2 = 1 → q₁ = q₂ := fun q₁ q₂ h1l h1h h1o h2l h2h h2o => by
    have hhi_le : goldenQhi N ≤ goldenQlo N + 2 := by have := Nat.sub_add_cancel hle_all; linarith
    exact (lt_trichotomy q₁ q₂).elim
      (fun hlt => False.elim (by have := add_two_le_of_lt_of_mod_two_eq hlt (by rw [h1o, h2o]); linarith))
      fun h => h.elim id fun hgt => False.elim (by have := add_two_le_of_lt_of_mod_two_eq hgt (by rw [h2o, h1o]); linarith)
  have hcard : ((Finset.Ioc (goldenQlo N) (goldenQhi N)).filter (fun q => q % 2 = 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      obtain ⟨haI, hao⟩ := Finset.mem_filter.mp ha; obtain ⟨hbI, hbo⟩ := Finset.mem_filter.mp hb
      exact huniq a b (Finset.mem_Ioc.mp haI).1 (Finset.mem_Ioc.mp haI).2 hao
        (Finset.mem_Ioc.mp hbI).1 (Finset.mem_Ioc.mp hbI).2 hbo
  exact ⟨hle_all, fun h => (heven_bnd h).2, fun h => (hodd_bnd h).2, hw2, hcard, huniq⟩

-- Section 2: `17-M3` AM-GM Tautology & Non-Tautological `rho_shell` Receiver

/-- **`17-M3` Legacy 2-Argument AM-GM Tautology Theorem (`AUDIT-CATCH-T3-17M3-PARAM`):**
    Exact identity `1 - (27/4) * (1 - u) * u^2 = (3 * u - 2)^2 * (3 * u + 1) / 4`, proving
    `(27/4) * (1 - u) * u^2 ≤ 1` for all `u ≥ 0` (equality iff `u = 2/3`), with explicit `1%`
    prime-density falsification witness `u = 99/100`. -/
theorem fussCatalan_legacy_2arg_amgm_tautology (u : ℚ) :
    1 - (27 / 4 : ℚ) * (1 - u) * u ^ 2 = (3 * u - 2) ^ 2 * (3 * u + 1) / 4 ∧
    (0 ≤ u → (27 / 4 : ℚ) * (1 - u) * u ^ 2 ≤ 1) ∧
    (0 ≤ u → ((27 / 4 : ℚ) * (1 - u) * u ^ 2 = 1 ↔ u = 2 / 3)) ∧
    ((27 / 4 : ℚ) * (1 - 99 / 100) * (99 / 100) ^ 2 = 264627 / 4000000 ∧
      (264627 / 4000000 : ℚ) < 1) := by
  have hid : 1 - (27 / 4 : ℚ) * (1 - u) * u ^ 2 = (3 * u - 2) ^ 2 * (3 * u + 1) / 4 := by ring
  refine ⟨hid, fun hu => ?_, fun hu => ?_, by norm_num⟩
  · have : (0 : ℚ) ≤ (3 * u - 2) ^ 2 * (3 * u + 1) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith
  · exact ⟨fun heq => by
      have hlin0 : 3 * u - 2 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : (3 * u - 2) ^ 2 * (3 * u + 1) = 0)).resolve_right (by linarith))
      linarith, fun heq => by rw [heq]; norm_num⟩

/-- Canonical non-tautological `17-M3` shell-density contraction parameter
    `rho_shell(N, r, p2) = (27/4) * (p2 / r) * (r / (2 * N))^2`. -/
def fussCatalanRhoShell (N r p2 : ℚ) : ℚ := (27 / 4 : ℚ) * (p2 / r) * (r / (2 * N)) ^ 2

/-- **Non-Tautological `17-M3` `rho_shell` Falsifiability & `C_3` Shell Contraction Receiver:**
    Exact identity `(27/16) * (p2 * r) / N^2`, falsifiability witness `567/160 > 1`, raw odd
    `EFT-OFF` ceiling `27/16 > 1`, and verified `C_3` shell contraction `< 27/64 < 1` wired
    directly into `fussCatalan_cubic_contraction_rat`. -/
theorem fussCatalanRhoShell_falsifiable_and_contractive (N r p2 : ℚ) :
    (r ≠ 0 → N ≠ 0 → fussCatalanRhoShell N r p2 = (27 / 16 : ℚ) * (p2 * r) / N ^ 2) ∧
    (fussCatalanRhoShell 10 15 14 = 567 / 160 ∧ (1 : ℚ) < 567 / 160) ∧
    (N ≠ 0 → fussCatalanRhoShell N N N = 27 / 16 ∧ (1 : ℚ) < 27 / 16) ∧
    (0 < N → 0 < r → 0 ≤ p2 → p2 < r → r ≤ N / 2 →
      fussCatalanRhoShell N r p2 = fussCatalanRatioQ (r / (2 * N)) (p2 / r) ∧
      fussCatalanRhoShell N r p2 < 27 / 64 ∧ fussCatalanRhoShell N r p2 < 1 ∧
      0 < 1 - fussCatalanRhoShell N r p2 ∧
      ∀ m K : ℕ,
        (∑ k ∈ Finset.range K, |fussCatalanTermQ (r / (2 * N)) (p2 / r) (k + m)|) ≤
          |fussCatalanTermQ (r / (2 * N)) (p2 / r) m| / (1 - fussCatalanRhoShell N r p2)) := by
  have hid : ∀ {A B C : ℚ}, B ≠ 0 → A ≠ 0 →
      fussCatalanRhoShell A B C = (27 / 16 : ℚ) * (C * B) / A ^ 2 := fun {A B C} hB hA => by
    unfold fussCatalanRhoShell; rw [div_pow, mul_pow]
    have h4A2 : (2 : ℚ) ^ 2 * A ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hA)
    exact mul_right_cancel₀ (mul_ne_zero hB h4A2)
      (calc (27 / 4 : ℚ) * (C / B) * (B ^ 2 / (2 ^ 2 * A ^ 2)) * (B * (2 ^ 2 * A ^ 2))
          = (27 / 4 : ℚ) * ((C / B) * B) * ((B ^ 2 / (2 ^ 2 * A ^ 2)) * (2 ^ 2 * A ^ 2)) := by ring
        _ = (27 / 4 : ℚ) * C * B ^ 2 := by rw [div_mul_cancel₀ C hB, div_mul_cancel₀ _ h4A2]
        _ = 4 * B * ((27 / 16 : ℚ) * (C * B)) := by ring
        _ = 4 * B * (((27 / 16 : ℚ) * (C * B) / A ^ 2) * A ^ 2) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
        _ = ((27 / 16 : ℚ) * (C * B) / A ^ 2) * (B * (2 ^ 2 * A ^ 2)) := by ring)
  refine ⟨fun hr hN => hid hr hN, by unfold fussCatalanRhoShell; norm_num,
    fun hN => ⟨by rw [hid hN hN, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hN)], by norm_num⟩,
    fun hN hr hp2_nn hp2_lt hr_le => ?_⟩
  have hratio : fussCatalanRhoShell N r p2 = fussCatalanRatioQ (r / (2 * N)) (p2 / r) := by
    unfold fussCatalanRhoShell fussCatalanRatioQ; rw [abs_of_nonneg (div_nonneg hp2_nn (le_of_lt hr))]
  have hprod_lt : p2 * r < N ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_right hp2_lt hr
    have h2 := mul_le_mul hr_le hr_le (le_of_lt hr) (by linarith : (0 : ℚ) ≤ N / 2)
    linarith [show (N / 2) * (N / 2) = N ^ 2 / 4 by ring]
  have hlt_27_64 : fussCatalanRhoShell N r p2 < 27 / 64 := by
    rw [hid (ne_of_gt hr) (ne_of_gt hN), div_lt_iff₀ (pow_pos hN 2)]; nlinarith
  have hlt_one : fussCatalanRhoShell N r p2 < 1 := lt_trans hlt_27_64 (by norm_num)
  have hfc := fun m K => fussCatalan_cubic_contraction_rat (hratio ▸ hlt_one) m K
  exact ⟨hratio, hlt_27_64, hlt_one, by linarith, fun m K => by rw [hratio]; exact (hfc m K).2.2.1⟩

/-- **V4 Master Capstone Bundle (`V329-PROMO-LEG-01`):**
    Combines Golden-Ratio `(2c-odd)` midpoint injectivity, 100% `Pure_P2_mid` coverage,
    universal `≤ 1` odd-integer transition-band lock (`∀ N ≥ 2`), the `17-M3` AM-GM tautology
    theorem, and the non-tautological `fussCatalanRhoShell` contraction receiver. -/
theorem legendre_v329_goldenRatio_and_fussCatalan_bundle {N : ℕ} (hN : 2 ≤ N) (u Nq r p2 : ℚ) :
    (∀ m h₀ h₁ : ℕ, goldenRatio2cOddThresh N m →
      N ^ 2 < m ^ 2 - h₀ ^ 2 → m ^ 2 - h₀ ^ 2 ≤ legendreShellHi N → (m ^ 2 - h₀ ^ 2) % 2 = 1 →
      N ^ 2 < m ^ 2 - h₁ ^ 2 → m ^ 2 - h₁ ^ 2 ≤ legendreShellHi N → (m ^ 2 - h₁ ^ 2) % 2 = 1 →
      h₀ = h₁) ∧
    (∀ q u_cof : ℕ, 1 ≤ q → q ≤ N / 2 → q % 2 = 1 → u_cof % 2 = 1 → N ^ 2 < q * u_cof →
      goldenRatio2cOddThresh N ((q + u_cof) / 2)) ∧
    ((Finset.Ioc (goldenQlo N) (goldenQhi N)).filter (fun q => q % 2 = 1)).card ≤ 1 ∧
    (1 - (27 / 4 : ℚ) * (1 - u) * u ^ 2 = (3 * u - 2) ^ 2 * (3 * u + 1) / 4 ∧
      (0 ≤ u → (27 / 4 : ℚ) * (1 - u) * u ^ 2 ≤ 1)) ∧
    (fussCatalanRhoShell 10 15 14 = 567 / 160 ∧ (1 : ℚ) < 567 / 160) ∧
    (0 < Nq → 0 < r → 0 ≤ p2 → p2 < r → r ≤ Nq / 2 →
      fussCatalanRhoShell Nq r p2 < 27 / 64 ∧ 0 < 1 - fussCatalanRhoShell Nq r p2) := by
  have hband := transition_band_at_most_one_odd_int hN
  have hamgm := fussCatalan_legacy_2arg_amgm_tautology u
  have hrho := fussCatalanRhoShell_falsifiable_and_contractive Nq r p2
  exact ⟨fun m h₀ h₁ hm h0l h0h h0o h1l h1h h1o =>
      goldenRatio_2c_odd_midpoint_injectivity hm h0l h0h h0o h1l h1h h1o,
    fun q u_cof hqp hqm hqo huo hlo =>
      (goldenRatio_2c_odd_covers_all_pure_P2_mid hqp hqm hqo huo hlo).2.1,
    hband.2.2.2.2.1, ⟨hamgm.1, hamgm.2.1⟩, hrho.2.1,
    fun hNq hr hp2_nn hp2_lt hr_le =>
      let h := hrho.2.2.2 hNq hr hp2_nn hp2_lt hr_le
      ⟨h.2.1, h.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreGoldenRatio2cOddAndFussCatalanShellBridge
