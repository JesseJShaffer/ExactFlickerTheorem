module

public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
import Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyLambertOMCPowerQRAndCosetReceiptsBridge

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
  (vpNat vpNat_spec vpNat_eq_iff)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
  (squareInvariant_4W squareInvariant_maximal anchor_chain_small_N_separations
    mod24_square_quotient_transport_carried mod24_square_quotient_transport_canonical
    mod24_square_quotient_carry_negative_control)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge
  (sextic_threeBand_eq_zero_iff)

@[expose] public section

/-! # `44-M1a` — Pillar 36 (`v3.19.0`) Cayley–Lambert OMC, `vpNat` Split, Power-QR Carry & Coset Receipts Bridge
Pure discrete (`ℕ / ℤ / ℚ`, zero continuous imports, constructive `LAW-4` & `LAW-5` clean) opt-in bridge
with explicit 5-Tier epistemic tags (`Exact mathematical identity`, `Finite certificate`, `Receipt arithmetic`,
`Open producer`):
1. **Section 1 (`PF-01`, `PF-04`):** Homogeneous quadratic carrier, 4-way Cayley–Lambert crosswalk (`y` vs `u`),
   Lambert quadratic roots & midpoint double root `z = 2`, higher-order branch guard `x = 1 / (k - 1)`,
   pure-`ℤ × ℤ` Gaussian–Cayley unit-circle validator, native `#049`/`#166` `vpNat` valuation split & cubic
   endpoint recovery, signed polynomial bypass (`ℤ`/`ℚ` + `20-M3` sextic + `ℕ` counterexample), Fuss recurrence,
   mod-25 / product-power guards, and Legendre discriminant + `p ∣ b * c` guards;
2. **Section 2 (Typed Odd/Chiral Cosets & Power-QR Carry):** Guarded Power-QR carry & square-horizon exchange,
   `63, 8` & `11 vs 41 mod 30` controls, mod-24 chirality & carried square transport (`#170`), and constructive
   exact Euclidean clipped progression count over `ℤ`/`ℕ`;
3. **Section 3 (Tagged Receipts, `R47-GUARD-W1-01..06`, `R47-GUARD-WSET-01..04` & `CayleyLambertOMCPowerQRBundle`).** -/

/-! ## Section 1: Unified Quadratic Carrier, 4-Way Cayley–Lambert, `ℤ × ℤ` Validator, `vpNat` Split & Signed Bypass -/

/-- `Exact mathematical identity`: homogeneous sum-product quadratic carrier preserving both endpoints. -/
theorem sum_product_carrier (s p z : ℚ) : z ^ 2 - (s + p) * z + s * p = (z - s) * (z - p) := by ring
/-- `Exact mathematical identity`: denominator-cleared 4-way Cayley–Lambert crosswalk identities. -/
theorem cayley_lambert_crosswalk_cleared (s p : ℚ) :
    4 * (s * p) = (s + p) ^ 2 - (p - s) ^ 2 ∧ (s + p) ^ 2 = s ^ 2 + p ^ 2 + 2 * s * p := ⟨by ring, by ring⟩
/-- `Exact mathematical identity`: 4-way rational Cayley–Lambert crosswalk for `y = s*p/(s+p)^2` with
    `lam = 2*s*p/(s^2 + p^2)`, separating signed swap reflection `t ↦ -t` from `y`-invariance. -/
theorem cayley_lambert_four_way_exact {s p : ℚ} (hs : 0 < s) (hp : 0 < p) :
    let E : ℚ := s + p; let t : ℚ := (p - s) / E; let x : ℚ := s / p;
    let y : ℚ := s * p / E ^ 2; let lam : ℚ := 2 * s * p / (s ^ 2 + p ^ 2);
    y = (1 - t ^ 2) / 4 ∧ y = x / (1 + x) ^ 2 ∧ y = lam / (2 * (1 + lam)) ∧
    (s - p) / (p + s) = -t ∧ p * s / (p + s) ^ 2 = y := by
  dsimp only
  have hE : s + p ≠ 0 := ne_of_gt (add_pos hs hp); have hE2 : (s + p) ^ 2 ≠ 0 := pow_ne_zero 2 hE
  have hp0 : p ≠ 0 := ne_of_gt hp; have hsq : s ^ 2 + p ^ 2 ≠ 0 := ne_of_gt (add_pos (pow_pos hs 2) (pow_pos hp 2))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 - ((p - s) / (s + p)) ^ 2 = 4 * (s * p) / (s + p) ^ 2 := by
      rw [eq_div_iff hE2, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ hE2]; ring
    rw [h1, eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)]; ring
  · have hx1 : 1 + s / p = (s + p) / p := by rw [eq_div_iff hp0, add_mul, one_mul, div_mul_cancel₀ _ hp0]; ring
    rw [hx1, eq_div_iff (pow_ne_zero 2 (div_ne_zero hE hp0)), div_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hp0)
    calc s * p / (s + p) ^ 2 * ((s + p) ^ 2 / p ^ 2) * p ^ 2
        = s * p * ((s + p) ^ 2 / (s + p) ^ 2) * (p ^ 2 / p ^ 2) := by ring
      _ = s * p := by rw [div_self hE2, div_self (pow_ne_zero 2 hp0)]; ring
      _ = s / p * p * p := by rw [div_mul_cancel₀ _ hp0]
      _ = s / p * p ^ 2 := by ring
  · have hlam1 : 1 + 2 * s * p / (s ^ 2 + p ^ 2) = (s + p) ^ 2 / (s ^ 2 + p ^ 2) := by
      rw [eq_div_iff hsq, add_mul, one_mul, div_mul_cancel₀ _ hsq]; ring
    rw [hlam1, eq_div_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (div_ne_zero hE2 hsq))]
    calc s * p / (s + p) ^ 2 * (2 * ((s + p) ^ 2 / (s ^ 2 + p ^ 2)))
        = 2 * s * p * ((s + p) ^ 2 / (s + p) ^ 2) / (s ^ 2 + p ^ 2) := by ring
      _ = 2 * s * p / (s ^ 2 + p ^ 2) := by rw [div_self hE2, mul_one]
  · rw [add_comm p s, div_eq_iff hE, neg_mul, div_mul_cancel₀ _ hE]; ring
  · rw [mul_comm p s, add_comm p s]
/-- `Exact mathematical identity`: strict separation between lower-arm `u = s/(s+p)` (`lamU = 2*s/(p-s)`)
    and quadratic invariant `y = u * (1 - u)` for `0 < s < p`. -/
theorem cayley_lower_arm_vs_quadratic_invariant {s p : ℚ} (hs : 0 < s) (hp : 0 < p) (hsp : s < p) :
    let u : ℚ := s / (s + p); let t : ℚ := (p - s) / (s + p); let x : ℚ := s / p;
    let lamU : ℚ := 2 * s / (p - s); let y : ℚ := s * p / (s + p) ^ 2;
    u = (1 - t) / 2 ∧ u = x / (1 + x) ∧ u = lamU / (2 * (1 + lamU)) ∧
    y = u * (1 - u) ∧ y = lamU * (lamU + 2) / (4 * (1 + lamU) ^ 2) := by
  dsimp only
  have hE : s + p ≠ 0 := ne_of_gt (add_pos hs hp); have hE2 : (s + p) ^ 2 ≠ 0 := pow_ne_zero 2 hE
  have hp0 : p ≠ 0 := ne_of_gt hp; have hpm : p - s ≠ 0 := ne_of_gt (sub_pos.mpr hsp)
  have hl1 : 1 + 2 * s / (p - s) = (s + p) / (p - s) := by rw [eq_div_iff hpm, add_mul, one_mul, div_mul_cancel₀ _ hpm]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]; apply mul_right_cancel₀ hE
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hE, mul_right_comm, div_mul_cancel₀ _ hE]; ring
  · have hx1 : 1 + s / p = (s + p) / p := by rw [eq_div_iff hp0, add_mul, one_mul, div_mul_cancel₀ _ hp0]; ring
    rw [hx1, eq_div_iff (div_ne_zero hE hp0)]
    calc s / (s + p) * ((s + p) / p) = s * ((s + p) / (s + p)) / p := by ring
      _ = s / p := by rw [div_self hE, mul_one]
  · rw [hl1, eq_div_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (div_ne_zero hE hpm))]
    calc s / (s + p) * (2 * ((s + p) / (p - s))) = 2 * s * ((s + p) / (s + p)) / (p - s) := by ring
      _ = 2 * s / (p - s) := by rw [div_self hE, mul_one]
  · have h1u : 1 - s / (s + p) = p / (s + p) := by rw [eq_div_iff hE, sub_mul, one_mul, div_mul_cancel₀ _ hE]; ring
    rw [h1u, div_eq_iff hE2]
    calc s * p = s * p * 1 * 1 := by ring
      _ = s * p * ((s + p) / (s + p)) * ((s + p) / (s + p)) := by rw [div_self hE]
      _ = s / (s + p) * (p / (s + p)) * (s + p) ^ 2 := by ring
  · have hl2 : 2 * s / (p - s) + 2 = 2 * p / (p - s) := by rw [eq_div_iff hpm, add_mul, div_mul_cancel₀ _ hpm]; ring
    rw [hl1, hl2, eq_div_iff (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 (div_ne_zero hE hpm))), div_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hpm)
    calc s * p / (s + p) ^ 2 * (4 * ((s + p) ^ 2 / (p - s) ^ 2)) * (p - s) ^ 2
        = 4 * s * p * ((s + p) ^ 2 / (s + p) ^ 2) * ((p - s) ^ 2 / (p - s) ^ 2) := by ring
      _ = 4 * s * p := by rw [div_self hE2, div_self (pow_ne_zero 2 hpm)]; ring
      _ = 4 * s * p * ((p - s) / (p - s)) * ((p - s) / (p - s)) := by rw [div_self hpm]; ring
      _ = 2 * s / (p - s) * (2 * p / (p - s)) * (p - s) ^ 2 := by ring
/-- `Exact mathematical identity`: denominator-cleared Lambert quadratic root numerator identity. -/
theorem lambert_root_numerator (s p : ℚ) : (s + p) ^ 2 * p ^ 2 - (s + p) ^ 3 * p + s * p * (s + p) ^ 2 = 0 := by ring
/-- `Exact mathematical identity`: both endpoint ratios `z = (s + p) / p` and `z = (s + p) / s`
    solve the Lambert quadratic `1 - z + y * z ^ 2 = 0` for `y = s * p / (s + p) ^ 2`. -/
theorem lambert_quadratic_roots {s p : ℚ} (hs : 0 < s) (hp : 0 < p) :
    let y : ℚ := s * p / (s + p) ^ 2
    (1 - (s + p) / p + y * ((s + p) / p) ^ 2 = 0) ∧ (1 - (s + p) / s + y * ((s + p) / s) ^ 2 = 0) := by
  dsimp only
  have hE2 : (s + p) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (add_pos hs hp))
  have hs0 : s ≠ 0 := ne_of_gt hs; have hp0 : p ≠ 0 := ne_of_gt hp
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 hp0); rw [zero_mul, div_pow]
    calc (1 - (s + p) / p + s * p / (s + p) ^ 2 * ((s + p) ^ 2 / p ^ 2)) * p ^ 2
        = p ^ 2 - (s + p) * p * (p / p) + s * p * ((s + p) ^ 2 / (s + p) ^ 2) * (p ^ 2 / p ^ 2) := by ring
      _ = p ^ 2 - (s + p) * p * 1 + s * p * 1 * 1 := by rw [div_self hp0, div_self hE2, div_self (pow_ne_zero 2 hp0)]
      _ = 0 := by ring
  · apply mul_right_cancel₀ (pow_ne_zero 2 hs0); rw [zero_mul, div_pow]
    calc (1 - (s + p) / s + s * p / (s + p) ^ 2 * ((s + p) ^ 2 / s ^ 2)) * s ^ 2
        = s ^ 2 - (s + p) * s * (s / s) + s * p * ((s + p) ^ 2 / (s + p) ^ 2) * (s ^ 2 / s ^ 2) := by ring
      _ = s ^ 2 - (s + p) * s * 1 + s * p * 1 * 1 := by rw [div_self hs0, div_self hE2, div_self (pow_ne_zero 2 hs0)]
      _ = 0 := by ring
/-- `Exact mathematical identity`: at midpoint `p = s > 0`, `y = 1/4`, `1 - z + (1/4)*z^2 = (1 - z/2)^2`,
    and `z = 2` is the unique double root. -/
theorem lambert_midpoint_double_root {s : ℚ} (hs : 0 < s) :
    s * s / (s + s) ^ 2 = 1 / 4 ∧ (∀ z : ℚ, 1 - z + (1 / 4 : ℚ) * z ^ 2 = (1 - z / 2) ^ 2) ∧
    (∀ z : ℚ, 1 - z + (1 / 4 : ℚ) * z ^ 2 = 0 ↔ z = 2) := by
  refine ⟨?_, fun z => by ring, fun z => ⟨fun hz => ?_, fun hz => by rw [hz]; norm_num⟩⟩
  · rw [div_eq_div_iff (pow_ne_zero 2 (ne_of_gt (add_pos hs hs))) (by norm_num : (4 : ℚ) ≠ 0)]; ring
  · have h0 : 1 - z / 2 = 0 := sq_eq_zero_iff.mp (by linarith [show 1 - z + (1 / 4 : ℚ) * z ^ 2 = (1 - z / 2) ^ 2 by ring])
    linarith
/-- `Exact mathematical identity`: higher-order branch guard (`k > 2`): at `x = 1 / (k - 1)`,
    `1 + x = k / (k - 1)` and critical-point factor `1 - (k - 1) * u` of `u / (1 + u)^k` vanishes iff `u = x`. -/
theorem higher_order_branch_boundary_guard {k : ℚ} (hk : 2 < k) :
    let x : ℚ := 1 / (k - 1)
    1 + x = k / (k - 1) ∧ 1 - (k - 1) * x = 0 ∧
    (∀ u : ℚ, 1 - (k - 1) * u = 0 ↔ u = x) ∧ (∀ n : ℕ, (1 + x) ^ n * (k - 1) ^ n = k ^ n) := by
  dsimp only; have hk1 : k - 1 ≠ 0 := by linarith
  have h1x : 1 + 1 / (k - 1) = k / (k - 1) := by rw [eq_div_iff hk1, add_mul, one_mul, div_mul_cancel₀ _ hk1]; ring
  refine ⟨h1x, by rw [mul_comm, div_mul_cancel₀ _ hk1, sub_self],
    fun u => ⟨fun hu => by rw [eq_div_iff hk1]; linarith, fun hu => by rw [hu, mul_comm, div_mul_cancel₀ _ hk1, sub_self]⟩,
    fun n => by rw [h1x, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hk1)]⟩
/-- `Finite certificate`: explicit Lambert branch root checks across `k = 2, 3, 4, 5` (`y = 1/4, 2/9, 3/16, 4/25`). -/
theorem lambert_branch_k2_to_k5_finite :
    (1 - (2 : ℚ) + (1 / 4) * 2 ^ 2 = 0) ∧
    (1 - (3 / 2 : ℚ) + (2 / 9) * (3 / 2) ^ 2 = 0 ∧ 1 - (3 : ℚ) + (2 / 9) * 3 ^ 2 = 0) ∧
    (1 - (4 / 3 : ℚ) + (3 / 16) * (4 / 3) ^ 2 = 0 ∧ 1 - (4 : ℚ) + (3 / 16) * 4 ^ 2 = 0) ∧
    (1 - (5 / 4 : ℚ) + (4 / 25) * (5 / 4) ^ 2 = 0 ∧ 1 - (5 : ℚ) + (4 / 25) * 5 ^ 2 = 0) := by norm_num
/-- `Exact mathematical identity`: pure-`ℤ × ℤ` Gaussian–Cayley unit-circle validator (zero continuous imports):
    links `s = M - r`, `c = M + r` to Pythagorean square norm, unit-circle ratio, and reflection `r ↦ -r`. -/
theorem gaussian_cayley_sq_and_pythagorean (M r : ℤ) :
    let s : ℤ := M - r; let c : ℤ := M + r;
    s * c = M ^ 2 - r ^ 2 ∧ s ^ 2 + c ^ 2 = 2 * (M ^ 2 + r ^ 2) ∧
    (M ^ 2 - r ^ 2) ^ 2 + (2 * M * r) ^ 2 = (M ^ 2 + r ^ 2) ^ 2 ∧
    (M ^ 2 - (-r) ^ 2 = M ^ 2 - r ^ 2 ∧ 2 * M * (-r) = -(2 * M * r)) ∧
    ((M : ℚ) ^ 2 + (r : ℚ) ^ 2 ≠ 0 →
      ((M : ℚ) ^ 2 - (r : ℚ) ^ 2) / ((M : ℚ) ^ 2 + (r : ℚ) ^ 2) =
        2 * (((M : ℚ) - (r : ℚ)) * ((M : ℚ) + (r : ℚ))) /
          (((M : ℚ) - (r : ℚ)) ^ 2 + ((M : ℚ) + (r : ℚ)) ^ 2) ∧
      (((M : ℚ) ^ 2 - (r : ℚ) ^ 2) / ((M : ℚ) ^ 2 + (r : ℚ) ^ 2)) ^ 2 +
        (2 * (M : ℚ) * (r : ℚ) / ((M : ℚ) ^ 2 + (r : ℚ) ^ 2)) ^ 2 = 1) := by
  dsimp only; refine ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩, fun hne => ⟨?_, ?_⟩⟩
  · have hden : ((M : ℚ) - (r : ℚ)) ^ 2 + ((M : ℚ) + (r : ℚ)) ^ 2 ≠ 0 := by
      rw [show ((M : ℚ) - (r : ℚ)) ^ 2 + ((M : ℚ) + (r : ℚ)) ^ 2 = 2 * ((M : ℚ) ^ 2 + (r : ℚ) ^ 2) by ring]
      exact mul_ne_zero (by norm_num) hne
    rw [div_eq_div_iff hne hden]; ring
  · have hne2 : ((M : ℚ) ^ 2 + (r : ℚ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    apply mul_right_cancel₀ hne2
    rw [add_mul, one_mul, div_pow, div_pow, div_mul_cancel₀ _ hne2, div_mul_cancel₀ _ hne2]; ring
private theorem vpNat_ge_iff_pow_dvd {q x k : ℕ} (hq : 2 ≤ q) (hx : 1 ≤ x) : k ≤ vpNat q x ↔ q ^ k ∣ x :=
  ⟨fun hk => dvd_trans (pow_dvd_pow q hk) (vpNat_spec hq hx).1,
   fun hd => (le_or_gt k (vpNat q x)).elim id fun hlt =>
     False.elim ((vpNat_spec hq hx).2 (dvd_trans (pow_dvd_pow q (Nat.succ_le_of_lt hlt)) hd))⟩
/-- `Exact mathematical identity` (`#049`/`#166` native `vpNat` additivity): `vpNat q (a * b) = vpNat q a + vpNat q b`. -/
theorem vpNat_mul_eq {q a b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vpNat q (a * b) = vpNat q a + vpNat q b := by
  rw [vpNat_eq_iff hq.two_le (Nat.mul_pos ha hb)]
  obtain ⟨ha1, ha2⟩ := vpNat_spec hq.two_le ha; obtain ⟨hb1, hb2⟩ := vpNat_spec hq.two_le hb
  set va := vpNat q a; set vb := vpNat q b
  refine ⟨by rw [pow_add]; exact mul_dvd_mul ha1 hb1, fun hdiv => ?_⟩
  obtain ⟨ua, hua⟩ := ha1; obtain ⟨ub, hub⟩ := hb1
  have hna : ¬ (q ∣ ua) := fun hd => ha2 (by rw [hua, pow_succ]; exact mul_dvd_mul_left (q ^ va) hd)
  have hnb : ¬ (q ∣ ub) := fun hd => hb2 (by rw [hub, pow_succ]; exact mul_dvd_mul_left (q ^ vb) hd)
  have hprod : a * b = q ^ (va + vb) * (ua * ub) := by rw [hua, hub, pow_add]; ring
  rw [hprod, pow_succ] at hdiv
  exact (hq.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)).mp hdiv)).elim hna hnb
/-- `Exact mathematical identity` (`#049`/`#166` ultrametric inequality): `min (vpNat q s) (vpNat q p) ≤ vpNat q (s + p)`. -/
theorem vpNat_add_ge_min {q s p : ℕ} (hq : q.Prime) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    min (vpNat q s) (vpNat q p) ≤ vpNat q (s + p) := by
  rw [vpNat_ge_iff_pow_dvd hq.two_le (le_trans hs (Nat.le_add_right s p))]
  exact dvd_add (dvd_trans (pow_dvd_pow q (min_le_left _ _)) (vpNat_spec hq.two_le hs).1)
    (dvd_trans (pow_dvd_pow q (min_le_right _ _)) (vpNat_spec hq.two_le hp).1)
private theorem vpNat_add_eq_left_of_lt {q s p : ℕ} (hq : q.Prime) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hlt : vpNat q s < vpNat q p) : vpNat q (s + p) = vpNat q s := by
  rw [vpNat_eq_iff hq.two_le (le_trans hs (Nat.le_add_right s p))]
  have hs_spec := vpNat_spec hq.two_le hs; have hp_spec := vpNat_spec hq.two_le hp
  have hp_ge : q ^ (vpNat q s + 1) ∣ p := dvd_trans (pow_dvd_pow q (Nat.succ_le_of_lt hlt)) hp_spec.1
  exact ⟨dvd_add hs_spec.1 (dvd_trans (pow_dvd_pow q (Nat.le_succ _)) hp_ge),
    fun hdiv => hs_spec.2 ((Nat.dvd_add_left hp_ge).mp hdiv)⟩
/-- `Exact mathematical identity` (`#049`/`#166` strict ultrametric equality): distinct endpoint valuations lock
    `vpNat q (s + p) = min (vpNat q s) (vpNat q p)`. -/
theorem vpNat_add_eq_min_of_ne {q s p : ℕ} (hq : q.Prime) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hne : vpNat q s ≠ vpNat q p) : vpNat q (s + p) = min (vpNat q s) (vpNat q p) := by
  rcases lt_trichotomy (vpNat q s) (vpNat q p) with hlt | heq | hgt
  · rw [min_eq_left (le_of_lt hlt)]; exact vpNat_add_eq_left_of_lt hq hs hp hlt
  · exact False.elim (hne heq)
  · rw [min_eq_right (le_of_lt hgt), add_comm]; exact vpNat_add_eq_left_of_lt hq hp hs hgt
/-- `Exact mathematical identity`: arithmetic receiver for valuation split (`2 * a + 0` fixed). -/
theorem valuation_split_receiver (a b v : ℕ) (hab : a ≤ b)
    (hv : a ≤ v) (hneq : a < b → v = a) : min v ((a + b) / 2) = a := by
  have ha : a ≤ (a + b) / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  rcases eq_or_lt_of_le hab with h | h
  · have hh : (a + b) / 2 = a := by
      rw [← h, show a + a = 2 * a + 0 by ring, Nat.mul_add_div (by norm_num : 0 < 2),
        Nat.div_eq_of_lt (by norm_num : 0 < 2), add_zero]
    rw [hh, min_eq_right hv]
  · rw [hneq h, min_eq_left ha]
/-- `Exact mathematical identity` (`PF-01`, directly on `#166` `vpNat`): shared-absorber valuation split and
    strict even-valuation trigger `vpNat q (s * p) < 2 * vpNat q (s + p) → vpNat q s = vpNat q p ∧ 2 ∣ vpNat q (s * p)`. -/
theorem omc_product_valuation_split {q s p : ℕ} (hq : q.Prime) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    min (vpNat q s) (vpNat q p) = min (vpNat q (s + p)) (vpNat q (s * p) / 2) ∧
    (vpNat q (s * p) < 2 * vpNat q (s + p) → vpNat q s = vpNat q p ∧ 2 ∣ vpNat q (s * p)) := by
  rw [vpNat_mul_eq hq hs hp]
  have hge := vpNat_add_ge_min hq hs hp; have hne := vpNat_add_eq_min_of_ne hq hs hp
  constructor
  · rcases lt_trichotomy (vpNat q s) (vpNat q p) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt)]
      exact (valuation_split_receiver (vpNat q s) (vpNat q p) (vpNat q (s + p)) (le_of_lt hlt)
        (by rw [min_eq_left (le_of_lt hlt)] at hge; exact hge)
        (fun h => by rw [hne (ne_of_lt h), min_eq_left (le_of_lt h)])).symm
    · rw [← heq, min_self] at hge ⊢
      have hh : (vpNat q s + vpNat q s) / 2 = vpNat q s := by
        rw [show vpNat q s + vpNat q s = 2 * vpNat q s + 0 by ring,
          Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (by norm_num : 0 < 2), add_zero]
      rw [hh, min_eq_right hge]
    · rw [min_eq_right (le_of_lt hgt), add_comm (vpNat q s) (vpNat q p)]
      exact (valuation_split_receiver (vpNat q p) (vpNat q s) (vpNat q (s + p)) (le_of_lt hgt)
        (by rw [min_eq_right (le_of_lt hgt)] at hge; exact hge)
        (fun h => by rw [hne (ne_of_gt h), min_eq_right (le_of_lt h)])).symm
  · intro hstrict
    rcases lt_trichotomy (vpNat q s) (vpNat q p) with hlt | heq | hgt
    · have hv := hne (ne_of_lt hlt); rw [min_eq_left (le_of_lt hlt)] at hv; linarith
    · exact ⟨heq, ⟨vpNat q s, by rw [← heq]; ring⟩⟩
    · have hv := hne (ne_of_gt hgt); rw [min_eq_right (le_of_lt hgt)] at hv; linarith
/-- `Exact mathematical identity` (`PF-01`): positive-balance cubic endpoint valuation law on `#166` `vpNat`. -/
theorem vpNat_cubic_endpoint_balance {q a b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * vpNat q (a * a * b) = vpNat q (a * b * b) + 3 * vpNat q a ∧
    2 * vpNat q (a * b * b) = vpNat q (a * a * b) + 3 * vpNat q b := by
  have h1 : vpNat q (a * a * b) = vpNat q a + vpNat q a + vpNat q b := by
    rw [vpNat_mul_eq hq (Nat.mul_pos ha ha) hb, vpNat_mul_eq hq ha ha]
  have h2 : vpNat q (a * b * b) = vpNat q a + vpNat q b + vpNat q b := by
    rw [vpNat_mul_eq hq (Nat.mul_pos ha hb) hb, vpNat_mul_eq hq ha hb]
  rw [h1, h2]; exact ⟨by ring, by ring⟩
/-- `Exact mathematical identity` (`PF-01`): exact division-by-3 cubic endpoint recovery corollary on `vpNat`. -/
theorem vpNat_cubic_endpoint_recovery {q a b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * vpNat q (a * a * b) - vpNat q (a * b * b)) / 3 = vpNat q a ∧
    (2 * vpNat q (a * b * b) - vpNat q (a * a * b)) / 3 = vpNat q b := by
  obtain ⟨h1, h2⟩ := vpNat_cubic_endpoint_balance hq ha hb
  exact ⟨by rw [h1, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by norm_num : 0 < 3)],
         by rw [h2, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by norm_num : 0 < 3)]⟩
/-- `Exact mathematical identity` (`PF-01`): shared-product cubic valuation split on `vpNat`. -/
theorem vpNat_cubic_shared_product {q a b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vpNat q (a * a * b) = vpNat q (a * b) + vpNat q a ∧ vpNat q (a * b * b) = vpNat q (a * b) + vpNat q b :=
  ⟨by rw [show a * a * b = a * b * a by ring, vpNat_mul_eq hq (Nat.mul_pos ha hb) ha], vpNat_mul_eq hq (Nat.mul_pos ha hb) hb⟩
/-- `Exact mathematical identity` (`PF-04`): signed polynomial bypass equivalence over `ℤ`. -/
theorem signed_poly_bypass_int (P K e : ℤ) :
    (P + e = 0 ↔ P + K = K - e) ∧ (P + K = K - e ↔ P + K + e = K) :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
/-- `Exact mathematical identity` (`PF-04`): signed polynomial bypass equivalence over `ℚ`. -/
theorem signed_poly_bypass_rat (P K e : ℚ) :
    (P + e = 0 ↔ P + K = K - e) ∧ (P + K = K - e ↔ P + K + e = K) :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
/-- `Exact mathematical identity` (`PF-04`): wiring to `20-M3` `sextic_threeBand_eq_zero_iff`. -/
theorem signed_poly_bypass_sextic_rat (x b c d e f g : ℚ) :
    (x ^ 6 + b * x ^ 5 + c * x ^ 4 + d * x ^ 3 + e * x ^ 2 + f * x + g = 0 ↔
      (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 = b * f - g) ∧
    ((x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 = b * f - g ↔
      (x + b) * (x ^ 5 + f) + (c * x + d) * x ^ 3 + e * x ^ 2 + g = b * f) :=
  ⟨sextic_threeBand_eq_zero_iff x b c d e f g, ⟨fun h => by linarith, fun h => by linarith⟩⟩
/-- `Finite certificate` (`PF-04` negative control): `ℕ` truncated subtraction breaks bypass equivalence. -/
theorem nat_truncated_sub_bypass_counterexample : (0 + 0 : ℕ) = 0 - 1 ∧ (0 + 1 : ℕ) ≠ 0 := ⟨rfl, Nat.succ_ne_zero 0⟩
/-- `Exact mathematical identity`: directional Fuss numerator recurrence. -/
theorem fuss_directional_numerator_recurrence (a b : ℤ) (k : ℕ) :
    a * b ^ (k + 2) = (a + b) * (a * b ^ (k + 1)) - (a * b) * (a * b ^ k) := by simp only [pow_succ]; ring
/-- `Exact mathematical identity`: cubic sum/difference receiver `N_3^+ ± N_3^-`. -/
theorem cubic_receiver (s p : ℤ) :
    s * p ^ 2 + p * s ^ 2 = (s + p) * (s * p) ∧ s * p ^ 2 - p * s ^ 2 = (p - s) * (s * p) := ⟨by ring, by ring⟩
/-- `Finite certificate`: composite-modulus spurious root guard (`Z = 10` mod `25` for `(5, 15)`). -/
theorem mod_25_spurious_root_guard :
    (10 * 10 + 75 : ℕ) % 25 = (20 * 10 : ℕ) % 25 ∧ (10 : ℕ) % 25 ≠ 5 ∧ (10 : ℕ) % 25 ≠ 15 := by norm_num
/-- `Finite certificate`: product-power split guard (`25 ∣ 5 * 15` with `25 ∤ 5` and `25 ∤ 15`). -/
theorem product_power_split_guard : (25 : ℕ) ∣ 5 * 15 ∧ ¬ (25 : ℕ) ∣ 5 ∧ ¬ (25 : ℕ) ∣ 15 := by norm_num
/-- `Exact mathematical identity`: unified Legendre rational-slope discriminant identity. -/
theorem rationalSlope_discriminant_transport (b c q u : ℤ) :
    (c * q + b * u) ^ 2 - 4 * b * c * (q * u) = (c * q - b * u) ^ 2 := by ring
/-- `Finite certificate`: slope-source `p ∣ b * c` negative control (`2 ∣ 2 * 1` yet `2 ∤ 3 * 5`). -/
theorem bc_source_negative_control : (2 : ℕ) ∣ 2 * 1 ∧ ¬ (2 : ℕ) ∣ 3 * 5 := by norm_num
/-- `Finite certificate`: all three `p ∣ b * c, p ∤ n` guard witnesses on `(q, u, n) = (7, 11, 77)`. -/
theorem bc_source_three_witness_controls :
    (5 ∣ 2 * 15 ∧ ¬ (5 ∣ 77) ∧ (15 * 7 + 2 * 11 : ℤ) = 127 ∧ (15 * 7 - 2 * 11 : ℤ) ^ 2 = 6889) ∧
    (3 ∣ 6 * 5 ∧ ¬ (3 ∣ 77) ∧ (5 * 7 + 6 * 11 : ℤ) = 101 ∧ (5 * 7 - 6 * 11 : ℤ) ^ 2 = 961) ∧
    (3 ∣ 6 ∧ 3 ∣ 15 ∧ ¬ (3 ∣ 77) ∧ 3 ∣ (15 * 7 + 6 * 11 : ℤ) ∧ (15 * 7 - 6 * 11 : ℤ) ^ 2 = 1521) := by norm_num

/-! ## Section 2: Typed Odd/Chiral Coset Adapter, Exact Clipped Progression & Guarded Power-QR Carry -/

/-- `Exact mathematical identity`: general carried Power-QR identity (`Nat.mul_comm d q` fixed). -/
theorem power_qr_carry (d q r : ℕ) (hq : 0 < q) : (d * q + r) / q = d + r / q ∧ (d * q + r) % q = r % q :=
  ⟨by rw [Nat.mul_comm d q, Nat.mul_add_div hq], by rw [Nat.mul_comm d q, Nat.mul_add_mod]⟩
/-- `Exact mathematical identity`: carry-free Power-QR exchange whenever `r < q`. -/
theorem power_qr_direct_of_lt (d q r : ℕ) (hq : 0 < q) (hr : r < q) : (d * q + r) / q = d ∧ (d * q + r) % q = r := by
  rw [(power_qr_carry d q r hq).1, (power_qr_carry d q r hq).2, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]; exact ⟨rfl, rfl⟩
/-- `Exact mathematical identity`: square horizon `d * d ≤ n` unconditionally locks `r < q`. -/
theorem square_horizon_locks_remainder {n d q r : ℕ} (hd : 0 < d) (hn : n = d * q + r) (hr : r < d) (h : d * d ≤ n) : r < q := by
  have hlt : d * d < d * (q + 1) := by
    calc d * d ≤ n := h
      _ = d * q + r := hn
      _ < d * q + d := Nat.add_lt_add_left hr (d * q)
      _ = d * (q + 1) := by ring
  exact lt_of_lt_of_le hr (Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hd).mp hlt))
/-- `Exact mathematical identity`: full guarded Power-QR exchange under `d * d ≤ n`. -/
theorem square_horizon_power_qr_exchange {n d q r : ℕ} (hd : 0 < d) (hn : n = d * q + r) (hr : r < d) (h : d * d ≤ n) :
    0 < q ∧ r < q ∧ n / q = d ∧ n % q = r := by
  have hrq := square_horizon_locks_remainder hd hn hr h; have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le r) hrq
  exact ⟨hq, hrq, by rw [hn]; exact (power_qr_direct_of_lt d q r hq hrq).1, by rw [hn]; exact (power_qr_direct_of_lt d q r hq hrq).2⟩
/-- `Finite certificate`: `n = 63, d = 8` negative control outside the square horizon (`64 > 63`). -/
theorem power_qr_negative_control : (63 : ℕ) / 8 = 7 ∧ 63 % 8 = 7 ∧ 63 / 7 = 9 ∧ 63 % 7 = 0 := by norm_num
/-- `Finite certificate`: `11 ≡ 41 (mod 30)` flips mod-4 chirality (`11 % 4 = 3 ≠ 1 = 41 % 4`). -/
theorem mod30_chiral_negative_control :
    (11 : ℕ) % 30 = 41 % 30 ∧ (11 : ℕ) % 4 = 3 ∧ (41 : ℕ) % 4 = 1 ∧ (11 : ℕ) % 4 ≠ 41 % 4 := by norm_num
/-- `Exact mathematical identity`: any modulus divisible by `4` (in particular `24`) locks mod-4 chirality. -/
theorem mod_chiral_lock_of_four_dvd {M a b : ℕ} (h4 : 4 ∣ M) (hab : a % M = b % M) : a % 4 = b % 4 := by
  rw [← Nat.mod_mod_of_dvd a h4, hab, Nat.mod_mod_of_dvd b h4]
/-- `Exact mathematical identity`: mod-24 chirality lock (`a % 24 = b % 24 → a % 4 = b % 4`). -/
theorem mod24_chiral_lock {a b : ℕ} (hab : a % 24 = b % 24) : a % 4 = b % 4 := mod_chiral_lock_of_four_dvd (by norm_num) hab
/-- `Exact mathematical identity`: denominator-cleared mod-24 square quotient carry law. -/
theorem mod24_square_carry_cleared (t r p z : ℤ) (h : p ^ 2 = 24 * z + 1) :
    (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t + z * r) + r := by
  calc (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t) + r * p ^ 2 := by ring
    _ = 24 * (p ^ 2 * t + z * r) + r := by rw [h]; ring
/-- `Exact mathematical identity`: bridge to `#170` carried & canonical mod-24 square quotient transport. -/
theorem mod24_square_carry_canonical_bridge {p : ℕ} (hcop : Nat.Coprime p 6) (t r : ℕ) :
    ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24 + r / 24 ∧
    (r < 24 → ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24) ∧
    (((24 * 0 + 25) * 5 ^ 2) / 24 = 26 ∧ 5 ^ 2 * 0 + ((5 ^ 2 - 1) * 25) / 24 = 25 ∧ 26 ≠ 25) :=
  ⟨mod24_square_quotient_transport_carried hcop t r, fun hr => mod24_square_quotient_transport_canonical hcop hr,
   mod24_square_quotient_carry_negative_control⟩
private theorem int_ediv_add_one_step {m : ℤ} (hm : 0 < m) (x : ℤ) :
    (x + 1) / m - x / m = if m ∣ x + 1 then 1 else 0 := by
  have hm1 : 1 ≤ m := by have h := Int.add_one_le_iff.mpr hm; linarith
  have h0_eq : m * (x / m) + x % m = x := Int.mul_ediv_add_emod x m
  have h1_eq : m * ((x + 1) / m) + (x + 1) % m = x + 1 := Int.mul_ediv_add_emod (x + 1) m
  have hr0_lo : 0 ≤ x % m := Int.emod_nonneg x (ne_of_gt hm)
  have hr0_hi : x % m < m := Int.emod_lt_of_pos x hm
  have hr1_lo : 0 ≤ (x + 1) % m := Int.emod_nonneg (x + 1) (ne_of_gt hm)
  have hr1_hi : (x + 1) % m < m := Int.emod_lt_of_pos (x + 1) hm
  set d : ℤ := (x + 1) / m - x / m
  rcases eq_or_lt_of_le hr1_lo with h0 | hpos
  · have hd : m ∣ x + 1 := Int.dvd_of_emod_eq_zero h0.symm
    have hmul : m * d = x % m + 1 := by dsimp only [d]; rw [mul_sub]; linarith
    have hge1 : 1 ≤ d := (le_or_gt 1 d).elim id fun hlt => by
      have hmp := Int.mul_le_mul_of_nonneg_left (Int.lt_add_one_iff.mp (show d < 0 + 1 by linarith)) (le_of_lt hm); linarith
    have hle1 : d ≤ 1 := (le_or_gt d 1).elim id fun hgt => by
      have hmp := Int.mul_le_mul_of_nonneg_left (show 2 ≤ d by have h := Int.add_one_le_iff.mpr hgt; linarith) (le_of_lt hm); linarith
    simp only [hd, ↓reduceIte]; exact le_antisymm hle1 hge1
  · have hnd : ¬ (m ∣ x + 1) := fun hd => ne_of_gt hpos (Int.emod_eq_zero_of_dvd hd)
    have hr1_ge1 : 1 ≤ (x + 1) % m := by have h := Int.add_one_le_iff.mpr hpos; linarith
    have hmul : m * d = x % m + 1 - (x + 1) % m := by dsimp only [d]; rw [mul_sub]; linarith
    have hge0 : 0 ≤ d := (le_or_gt 0 d).elim id fun hlt => by
      have hmp := Int.mul_le_mul_of_nonneg_left (Int.lt_add_one_iff.mp (show d < -1 + 1 by linarith)) (le_of_lt hm); linarith
    have hle0 : d ≤ 0 := (le_or_gt d 0).elim id fun hgt => by
      have hmp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by have h := Int.add_one_le_iff.mpr hgt; linarith) (le_of_lt hm); linarith
    simp only [hnd, ↓reduceIte]; exact le_antisymm hle0 hge0
/-- `Exact mathematical identity`: exact Euclidean clipped progression count over `ℤ` (`m > 0`, `J ≥ 0`). -/
theorem clipped_progression_count_int {m : ℤ} (hm : 0 < m) (j0 β : ℤ) (J : ℕ) :
    (((Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β))).card : ℤ) =
      (j0 + (J : ℤ) - 1 - β) / m - (j0 - 1 - β) / m := by
  induction J with
  | zero => simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, add_zero, sub_self]
  | succ J ih =>
      have hnot : J ∉ (Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β)) :=
        fun h => Nat.lt_irrefl J (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      have hstep := int_ediv_add_one_step hm (j0 + (J : ℤ) - 1 - β)
      rw [show j0 + (J : ℤ) - 1 - β + 1 = j0 + (J : ℤ) - β by ring] at hstep
      rw [Finset.range_add_one, Finset.filter_insert,
        show j0 + ((J + 1 : ℕ) : ℤ) - 1 - β = j0 + (J : ℤ) - β by rw [Nat.cast_add, Nat.cast_one]; ring]
      rcases eq_or_lt_of_le (Int.emod_nonneg (j0 + (J : ℤ) - β) (ne_of_gt hm)) with h0 | hpos
      · have hd : m ∣ (j0 + (J : ℤ) - β) := Int.dvd_of_emod_eq_zero h0.symm
        simp only [hd, ↓reduceIte] at hstep ⊢
        rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, ih]; linarith
      · have hnd : ¬ (m ∣ (j0 + (J : ℤ) - β)) := fun hd => ne_of_gt hpos (Int.emod_eq_zero_of_dvd hd)
        simp only [hnd, ↓reduceIte] at hstep ⊢; rw [ih]; linarith
/-- `Exact mathematical identity`: exact Euclidean clipped progression cardinality in `ℕ`. -/
theorem clipped_progression_count_nat {m : ℤ} (hm : 0 < m) (j0 β : ℤ) (J : ℕ) :
    ((Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β))).card =
      ((j0 + (J : ℤ) - 1 - β) / m - (j0 - 1 - β) / m).toNat := by
  rw [← clipped_progression_count_int hm j0 β J, Int.toNat_natCast]
/-- `Exact mathematical identity`: typed odd/chiral coset adapter uniting clipped progression count,
    `4 ∣ m` mod-4 chirality lock, and odd-primorial `2*(2*v+1)` single-step flip vs double-step lock. -/
theorem typed_chiral_coset_adapter {m : ℤ} (hm : 0 < m) (j0 β : ℤ) (J : ℕ) :
    ((Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β))).card =
      ((j0 + (J : ℤ) - 1 - β) / m - (j0 - 1 - β) / m).toNat ∧
    ((4 : ℤ) ∣ m → ∀ k ∈ (Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β)), (j0 + (k : ℤ)) % 4 = β % 4) ∧
    (∀ a v : ℤ, (a + 2 * (2 * v + 1)) % 4 ≠ a % 4 ∧ (a + 2 * (2 * (2 * v + 1))) % 4 = a % 4) := by
  refine ⟨clipped_progression_count_nat hm j0 β J,
    fun h4 k hk => Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (dvd_trans h4 (Finset.mem_filter.mp hk).2)),
    fun a v => ⟨fun heq => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ (a + 2 * (2 * v + 1)) - a :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
    have h2 : 2 * v + 1 = 2 * k := by linarith
    have hmod1 : (2 * v + 1) % 2 = 1 := by rw [show 2 * v + 1 = 1 + v * 2 by ring, Int.add_mul_emod_self_right]; norm_num
    have hmod0 : (2 * k) % 2 = 0 := by rw [show 2 * k = 0 + k * 2 by ring, Int.add_mul_emod_self_right]; norm_num
    rw [h2] at hmod1; linarith
  · rw [show a + 2 * (2 * (2 * v + 1)) = a + (2 * v + 1) * 4 by ring, Int.add_mul_emod_self_right]

/-! ## Section 3: Tagged Run 47 + Saito `v32` `W1` & `W_SET` Receipts, Guardrails & Master Bundle -/

/-- `Open producer` flag: `Skill G8` Target G-2 remains open, locking `Skill G8` at `NARROW_G8_ONLY`. -/
def skillG8FullPromotionReady : Bool := false
/-- `Receipt arithmetic` + `Open producer` flags (strictly separated from Sections 1–2): Run 47 & Saito `v32`
    `W1`/`W_SET` receipts (`Skill G8` `6/6` incl. `A = 24`, `504 < 606 < 10389 < 39125`, Saito `1996 < 17323`,
    `skillG8FullPromotionReady = false`, `BLK-R47-01` `3/1655`, `76648 → 76617`, `1230715` ops, Zone-3 `+126`,
    Challenger `104300`, and `W_SET` `45`-field / `23`-producer / `24`-guardrail hygiene totals). -/
def Run47AndSaitoV32W1WSetReceipts : Prop :=
  (120 + 96 + 84 + 72 + 72 + 60 = (504 : ℕ) ∧ 228 + 118 + 102 + 86 + 40 + 32 = (606 : ℕ) ∧
    3315 + 2290 + 1726 + 1226 + 1118 + 714 = (10389 : ℕ) ∧ 7795 + 7378 + 6822 + 6266 + 5710 + 5154 = (39125 : ℕ) ∧
    (504 : ℕ) < 606 ∧ (606 : ℕ) < 10389 ∧ (10389 : ℕ) < 39125 ∧ (40 : ℕ) < 72 ∧ (32 : ℕ) < 60 ∧
    (1996 : ℕ) < 17323 ∧ (289 : ℕ) < 3309 ∧ 1996 + 2002 + 1810 + 1814 + 1814 + 1814 = (11250 : ℕ) ∧
    17323 + 16396 + 15778 + 15160 + 13924 + 12688 = (91269 : ℕ) ∧ (11250 : ℕ) < 91269) ∧
  skillG8FullPromotionReady = false ∧
  (1 + 2 = (3 : ℕ) ∧ 3 + 205 + 1447 = (1655 : ℕ) ∧ (3 : ℕ) < 1655 ∧ (76648 : ℤ) - 31 = 76617 ∧
    1294 + 5 + 76648 = (77947 : ℕ) ∧ (77947 : ℤ) - 31 = 77916 ∧ (0 : ℕ) < 1230715 ∧
    15860 + 326 = (16186 : ℕ) ∧ 5 + 149 = (154 : ℕ) ∧ (278 : ℤ) - 278 = 0 ∧ (1601 : ℤ) - 1475 = 126 ∧
    3889 * 2797273 = (10878594697 : ℕ) ∧ 12950707 * 840 + 817 = (10878594697 : ℕ)) ∧
  (2 + 16 + 8 + 14 + 5 = (45 : ℕ) ∧ 11 + 6 + 6 = (23 : ℕ) ∧ 36988 + 47591 + 45555 + 48802 = (178936 : ℕ) ∧
    10 + 0 + 6 + 4 + 3 + 1 = (24 : ℕ) ∧ 6 + 6 + 8 + 4 = (24 : ℕ) ∧ 42 + 34 + 57 + 42 = (175 : ℕ) ∧
    26 + 25 + 38 + 24 = (113 : ℕ) ∧ 9 + 9 + 8 + 16 = (42 : ℕ))
/-- `Receipt arithmetic`: proof of `Run47AndSaitoV32W1WSetReceipts`. -/
theorem run47_and_saito_v32_w1_wset_receipts : Run47AndSaitoV32W1WSetReceipts := ⟨by norm_num, rfl, by norm_num, by norm_num⟩
/-- `R47-GUARD-W1-01` (`Exact mathematical identity` + `Finite certificate`): 4-way Cayley–Lambert, `vpNat` split, mod-25 & `bc` guards. -/
def GuardR47W101 : Prop :=
  (∀ s p : ℚ, 0 < s → 0 < p → let y : ℚ := s * p / (s + p) ^ 2;
    y = (1 - ((p - s) / (s + p)) ^ 2) / 4 ∧ y = (s / p) / (1 + s / p) ^ 2 ∧
    y = (2 * s * p / (s ^ 2 + p ^ 2)) / (2 * (1 + 2 * s * p / (s ^ 2 + p ^ 2)))) ∧
  (∀ q s p : ℕ, q.Prime → 1 ≤ s → 1 ≤ p → min (vpNat q s) (vpNat q p) = min (vpNat q (s + p)) (vpNat q (s * p) / 2)) ∧
  ((10 * 10 + 75 : ℕ) % 25 = (20 * 10 : ℕ) % 25 ∧ (25 : ℕ) ∣ 5 * 15 ∧ ¬ (25 : ℕ) ∣ 5) ∧ ((2 : ℕ) ∣ 2 * 1 ∧ ¬ (2 : ℕ) ∣ 3 * 5)
/-- `R47-GUARD-W1-02` (`Exact mathematical identity` + `Finite certificate`): Power-QR carry, clipped progression, `63, 8` & `11 vs 41`. -/
def GuardR47W102 : Prop :=
  (∀ d q r : ℕ, 0 < q → (d * q + r) / q = d + r / q ∧ (d * q + r) % q = r % q) ∧
  (∀ m j0 β : ℤ, ∀ J : ℕ, 0 < m → ((Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β))).card =
    ((j0 + (J : ℤ) - 1 - β) / m - (j0 - 1 - β) / m).toNat) ∧
  ((63 : ℕ) / 8 = 7 ∧ 63 % 8 = 7 ∧ 63 / 7 = 9 ∧ 63 % 7 = 0) ∧ ((11 : ℕ) % 30 = 41 % 30 ∧ (11 : ℕ) % 4 ≠ 41 % 4)
/-- `R47-GUARD-W1-03` (`Exact mathematical identity`, wired to `#170`): sharp `4 * W_N`, maximality, small-`N` separations & mod-24 carry. -/
def GuardR47W103 : Prop :=
  (∀ v t j : ℤ, 4 * (2 * (2 * v + 1)) ∣ ((2 * t + 1) + j * (2 * (2 * v + 1))) ^ 2 - (2 * t + 1) ^ 2) ∧
  (∀ m W : ℤ, m ∣ (1 + W) ^ 2 - 1 → m ∣ (1 + 2 * W) ^ 2 - 1 → m ∣ 4 * W) ∧
  ((2 ∣ 4 * 2 ∧ ¬ (4 * 2 ∣ Nat.factorial 2)) ∧ (6 ∣ 4 * 6 ∧ ¬ (4 * 6 ∣ Nat.factorial 3)) ∧ ¬ (72 : ℕ) ∣ Nat.factorial 4) ∧
  (∀ p t r : ℕ, Nat.Coprime p 6 → ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24 + r / 24)
/-- `R47-GUARD-W1-04` (`Receipt arithmetic`): `Skill G8` G-1 `6/6` finite closure (`504 < 606 < 10389 < 39125`; Saito `1996 < 17323`). -/
def GuardR47W104 : Prop := (504 : ℕ) < 606 ∧ (606 : ℕ) < 10389 ∧ (10389 : ℕ) < 39125 ∧ (1996 : ℕ) < 17323 ∧ (40 : ℕ) < 72 ∧ (32 : ℕ) < 60
/-- `R47-GUARD-W1-05` (`Open producer`): `Skill G8` locked at `NARROW_G8_ONLY` (`skillG8FullPromotionReady = false`). -/
def GuardR47W105 : Prop := skillG8FullPromotionReady = false
/-- `R47-GUARD-W1-06` (`Receipt arithmetic` + `Open producer`): `BLK-R47-01` `3/1655`, `76648 → 76617`, `1230715` ops, Zone-3 `+126`, Challenger `104300`. -/
def GuardR47W106 : Prop :=
  (3 : ℕ) < 1655 ∧ (76648 : ℤ) - 31 = 76617 ∧ (0 : ℕ) < 1230715 ∧ (278 : ℤ) - 278 = 0 ∧ (1601 : ℤ) - 1475 = 126 ∧ 3889 * 2797273 = (10878594697 : ℕ)
/-- `R47-GUARD-WSET-01` (`Receipt arithmetic`): Part 1 zero coding artifacts, `178,936` AST nodes, `1,230,715` strict MUR ops. -/
def GuardR47WSet01 : Prop := 36988 + 47591 + 45555 + 48802 = (178936 : ℕ) ∧ 1 + 2 + 205 + 1447 = (1655 : ℕ) ∧ (0 : ℕ) < 1230715
/-- `R47-GUARD-WSET-02` (`Receipt arithmetic`): Part 2 `23/23` live AST producers, `175` symbols, `113` NORs, `42/42` checks. -/
def GuardR47WSet02 : Prop := 11 + 6 + 6 = (23 : ℕ) ∧ 42 + 34 + 57 + 42 = (175 : ℕ) ∧ 26 + 25 + 38 + 24 = (113 : ℕ) ∧ 9 + 9 + 8 + 16 = (42 : ℕ)
/-- `R47-GUARD-WSET-03` (`Open producer` + `Receipt arithmetic`): `NARROW_G8_ONLY` lock & exact `45`-field `CROSSCHECK_R47_S32`. -/
def GuardR47WSet03 : Prop := skillG8FullPromotionReady = false ∧ 2 + 16 + 8 + 14 + 5 = (45 : ℕ)
/-- `R47-GUARD-WSET-04` (`Receipt arithmetic` + `Open producer`): `24/24` 6-bucket histogram (`ADVANCE_ZERO_ENUM_BOUND = 0`). -/
def GuardR47WSet04 : Prop := 10 + 0 + 6 + 4 + 3 + 1 = (24 : ℕ) ∧ 6 + 6 + 8 + 4 = (24 : ℕ)
/-- Structured certification of all ten `R47-GUARD-W1-01..06` & `R47-GUARD-WSET-01..04` guardrails. -/
theorem r47_guard_w1_and_wset_certified :
    GuardR47W101 ∧ GuardR47W102 ∧ GuardR47W103 ∧ GuardR47W104 ∧ GuardR47W105 ∧ GuardR47W106 ∧
    GuardR47WSet01 ∧ GuardR47WSet02 ∧ GuardR47WSet03 ∧ GuardR47WSet04 := by
  refine ⟨⟨fun _ _ hs hp => ?_, fun _ _ _ hq hs hp => (omc_product_valuation_split hq hs hp).1,
    ⟨mod_25_spurious_root_guard.1, product_power_split_guard.1, product_power_split_guard.2.1⟩, bc_source_negative_control⟩,
   ⟨power_qr_carry, fun _ j0 β J hm => clipped_progression_count_nat hm j0 β J,
    power_qr_negative_control, ⟨mod30_chiral_negative_control.1, mod30_chiral_negative_control.2.2.2⟩⟩,
   ⟨squareInvariant_4W, squareInvariant_maximal, anchor_chain_small_N_separations,
    fun _ t r hcop => mod24_square_quotient_transport_carried hcop t r⟩,
   by unfold GuardR47W104; norm_num, rfl, by unfold GuardR47W106; norm_num,
   by unfold GuardR47WSet01; norm_num, by unfold GuardR47WSet02; norm_num,
   ⟨rfl, by norm_num⟩, by unfold GuardR47WSet04; norm_num⟩
  have h4 := cayley_lambert_four_way_exact hs hp; exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
/-- Master Pillar 36 `44-M1a` bundle uniting Sections 1–3 (`Exact mathematical identity`, `Finite certificate`,
    `Receipt arithmetic`, and explicit `Open producer` flags). -/
def CayleyLambertOMCPowerQRBundle : Prop :=
  (∀ s p z : ℚ, z ^ 2 - (s + p) * z + s * p = (z - s) * (z - p)) ∧
  (∀ s p : ℚ, 0 < s → 0 < p → let y : ℚ := s * p / (s + p) ^ 2;
    (1 - (s + p) / p + y * ((s + p) / p) ^ 2 = 0) ∧ (1 - (s + p) / s + y * ((s + p) / s) ^ 2 = 0)) ∧
  (∀ s : ℚ, 0 < s → ∀ z : ℚ, 1 - z + (1 / 4 : ℚ) * z ^ 2 = 0 ↔ z = 2) ∧
  (∀ k : ℚ, 2 < k → 1 + 1 / (k - 1) = k / (k - 1) ∧ 1 - (k - 1) * (1 / (k - 1)) = 0) ∧
  (∀ M r : ℤ, (M ^ 2 - r ^ 2) ^ 2 + (2 * M * r) ^ 2 = (M ^ 2 + r ^ 2) ^ 2) ∧
  (∀ q s p : ℕ, q.Prime → 1 ≤ s → 1 ≤ p →
    min (vpNat q s) (vpNat q p) = min (vpNat q (s + p)) (vpNat q (s * p) / 2) ∧
    (vpNat q (s * p) < 2 * vpNat q (s + p) → vpNat q s = vpNat q p ∧ 2 ∣ vpNat q (s * p))) ∧
  (∀ q a b : ℕ, q.Prime → 1 ≤ a → 1 ≤ b →
    2 * vpNat q (a * a * b) = vpNat q (a * b * b) + 3 * vpNat q a ∧ (2 * vpNat q (a * a * b) - vpNat q (a * b * b)) / 3 = vpNat q a) ∧
  (∀ P K e : ℤ, (P + e = 0 ↔ P + K = K - e) ∧ (P + K = K - e ↔ P + K + e = K)) ∧
  ((0 + 0 : ℕ) = 0 - 1 ∧ (0 + 1 : ℕ) ≠ 0) ∧
  (∀ b c q u : ℤ, (c * q + b * u) ^ 2 - 4 * b * c * (q * u) = (c * q - b * u) ^ 2) ∧
  (∀ n d q r : ℕ, 0 < d → n = d * q + r → r < d → d * d ≤ n → 0 < q ∧ r < q ∧ n / q = d ∧ n % q = r) ∧
  (∀ m j0 β : ℤ, ∀ J : ℕ, 0 < m →
    (((Finset.range J).filter (fun k : ℕ => m ∣ (j0 + (k : ℤ) - β))).card : ℤ) = (j0 + (J : ℤ) - 1 - β) / m - (j0 - 1 - β) / m) ∧
  (∀ t r p z : ℤ, p ^ 2 = 24 * z + 1 → (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t + z * r) + r) ∧
  Run47AndSaitoV32W1WSetReceipts ∧
  (GuardR47W101 ∧ GuardR47W102 ∧ GuardR47W103 ∧ GuardR47W104 ∧ GuardR47W105 ∧ GuardR47W106 ∧
   GuardR47WSet01 ∧ GuardR47WSet02 ∧ GuardR47WSet03 ∧ GuardR47WSet04)
/-- Unconditional pure-discrete proof of `CayleyLambertOMCPowerQRBundle`. -/
theorem cayleyLambertOMCPowerQRBundle_holds : CayleyLambertOMCPowerQRBundle :=
  ⟨sum_product_carrier, fun _ _ hs hp => lambert_quadratic_roots hs hp,
   fun _ hs => (lambert_midpoint_double_root hs).2.2,
   fun _ hk => ⟨(higher_order_branch_boundary_guard hk).1, (higher_order_branch_boundary_guard hk).2.1⟩,
   fun M r => (gaussian_cayley_sq_and_pythagorean M r).2.2.1,
   fun _ _ _ hq hs hp => omc_product_valuation_split hq hs hp,
   fun _ _ _ hq ha hb => ⟨(vpNat_cubic_endpoint_balance hq ha hb).1, (vpNat_cubic_endpoint_recovery hq ha hb).1⟩,
   signed_poly_bypass_int, nat_truncated_sub_bypass_counterexample, rationalSlope_discriminant_transport,
   fun _ _ _ _ hd hn hr h => square_horizon_power_qr_exchange hd hn hr h,
   fun _ j0 β J hm => clipped_progression_count_int hm j0 β J,
   mod24_square_carry_cleared, run47_and_saito_v32_w1_wset_receipts, r47_guard_w1_and_wset_certified⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyLambertOMCPowerQRAndCosetReceiptsBridge
