import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Peg Board #130 — Congruent Number `1` (and `2`, Squares, `2k^2`, FLT `n = 4`) via Fermat's Infinite Descent

*Upstream target:* `FormalConjectures/Wikipedia/CongruentNumber.lean`
(`not_congruentNumber_1`, unclaimed `textbook`, Fermat 1640).

## Main Results

Using a completely self-contained, pure-discrete `ℕ`/`ℤ`/`ℚ` formalization of primitive
Pythagorean triples and Fermat's infinite descent (zero real/complex analysis):

1. `primitive_pythagorean_nat`: Every primitive Pythagorean triple `(x, y, z)` in `ℕ` with
   `Even x` has the exact parametrization `x = 2mn, y + n^2 = m^2, z = m^2 + n^2` with
   `0 < n < m` and `Nat.Coprime m n`.
2. `no_pos_fourth_add_four_fourth_eq_sq`: `v^4 + 4 u^4 = C^2` has no positive `ℕ` solutions.
3. `no_pos_fourth_add_fourth_eq_sq`: `x^4 + y^4 = z^2` has no positive `ℕ` solutions.
4. `flt_four`: Fermat's Last Theorem for exponent `4` (`x^4 + y^4 ≠ z^4` in positive `ℕ`).
5. `no_pos_fourth_sub_fourth_eq_sq`: `y^4 + z^2 ≠ x^4` in positive `ℕ`.
6. **`not_congruentNumber_1`** (full upstream resolution): `¬ congruentNumber 1`.
7. **`not_congruentNumber_2`**: `¬ congruentNumber 2`.
8. **Infinite Non-Congruent Families**: `not_congruentNumber_sq` (`¬ congruentNumber (k^2)` for `k > 0`)
   and `not_congruentNumber_two_mul_sq` (`¬ congruentNumber (2 * k^2)` for `k > 0`) via
   `congruentNumber_mul_sq_iff`.
9. **Certified Witnesses**: `congruentNumber_5`, `congruentNumber_6`, `congruentNumber_7`,
   `congruentNumber_157_zagier`.

## Companion Status
- `not_congruentNumber_1` (plus `not_congruentNumber_2`, `flt_four`, and the infinite families
  `k^2` and `2k^2`) are **proved unconditionally** here.
- Tunnell's necessary condition (`Tunnell_odd`, `Tunnell_even`, modular forms) and the
  BSD-conditional Tunnell converse (`Tunnell_odd_converse`, `Tunnell_even_converse`) remain **OPEN**
  in the upstream file.
-/

namespace PegBoard130_CongruentNumberOneFermatDescent

/-! ### Exact Upstream Definition (`FormalConjectures/Wikipedia/CongruentNumber.lean`) -/

def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

/-! ### Elementary Arithmetic Helpers in `ℕ` -/

private lemma nat_pos_of_sq_pos {a : ℕ} (h : 0 < a ^ 2) : 0 < a :=
  Nat.pos_of_ne_zero (fun ha => by rw [ha] at h; norm_num at h)

private lemma nat_pos_of_sq_eq {a b : ℕ} (hb : 0 < b) (h : b = a ^ 2) : 0 < a :=
  nat_pos_of_sq_pos (h ▸ hb)

private lemma nat_eq_of_sq_eq_sq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b :=
  Nat.pow_left_injective (by norm_num : 2 ≠ 0) h

private lemma nat_gcd_factor_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ∃ g x' y' : ℕ, 0 < g ∧ 0 < x' ∧ 0 < y' ∧ Nat.Coprime x' y' ∧
      x = g * x' ∧ y = g * y' := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  refine ⟨Nat.gcd x y, x / Nat.gcd x y, y / Nat.gcd x y, hg,
    Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hg,
    Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hg,
    Nat.coprime_div_gcd_div_gcd hg,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm⟩

private lemma nat_dvd_of_sq_dvd_sq {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_dvd_iff, sq_eq_zero_iff] at h
    subst h; exact dvd_refl 0
  · by_cases hb : b = 0
    · subst hb; exact dvd_zero a
    · obtain ⟨g, a', b', hg, ha', _, hcop, haeq, hbeq⟩ :=
        nat_gcd_factor_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      have hdvd : a' ^ 2 ∣ b' ^ 2 := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hg)) ?_⟩
        calc g ^ 2 * b' ^ 2 = (g * b') ^ 2 := by ring
          _ = b ^ 2 := by rw [← hbeq]
          _ = a ^ 2 * k := hk
          _ = (g * a') ^ 2 * k := by rw [haeq]
          _ = g ^ 2 * (a' ^ 2 * k) := by ring
      have hcop2 : Nat.Coprime (a' ^ 2) (b' ^ 2) := (hcop.pow_left 2).pow_right 2
      have ha'2_one : a' ^ 2 = 1 :=
        Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
      have ha'_one : a' = 1 := nat_eq_of_sq_eq_sq (by simpa using ha'2_one)
      rw [haeq, ha'_one, mul_one, hbeq]
      exact dvd_mul_right g b'

private lemma nat_dvd_of_sq_dvd_two_mul_sq {a b : ℕ} (h : a ^ 2 ∣ 2 * b ^ 2) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_dvd_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, sq_eq_zero_iff] at h
    subst h; exact dvd_refl 0
  · by_cases hb : b = 0
    · subst hb; exact dvd_zero a
    · obtain ⟨g, a', b', hg, ha', _, hcop, haeq, hbeq⟩ :=
        nat_gcd_factor_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      have hdvd : a' ^ 2 ∣ 2 * b' ^ 2 := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hg)) ?_⟩
        calc g ^ 2 * (2 * b' ^ 2) = 2 * (g * b') ^ 2 := by ring
          _ = 2 * b ^ 2 := by rw [← hbeq]
          _ = a ^ 2 * k := hk
          _ = (g * a') ^ 2 * k := by rw [haeq]
          _ = g ^ 2 * (a' ^ 2 * k) := by ring
      have hcop2 : Nat.Coprime (a' ^ 2) (b' ^ 2) := (hcop.pow_left 2).pow_right 2
      have ha'2_le : a' ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) (hcop2.dvd_of_dvd_mul_right hdvd)
      have ha'_one : a' = 1 := by nlinarith only [ha', ha'2_le]
      rw [haeq, ha'_one, mul_one, hbeq]
      exact dvd_mul_right g b'

/-- If `Nat.Coprime a b` and `a * b = k^2`, then both `a` and `b` are perfect squares. -/
theorem nat_coprime_mul_eq_sq :
    ∀ n : ℕ, ∀ a b k : ℕ, a * b = n → Nat.Coprime a b → a * b = k ^ 2 →
      ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b k hnab hcop hsq
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by simpa using hcop
      subst hb1; exact ⟨0, 1, by norm_num, by norm_num⟩
    · by_cases ha1 : a = 1
      · subst ha1; rw [one_mul] at hsq
        exact ⟨1, k, by norm_num, hsq⟩
      · set p := a.minFac
        have hp : p.Prime := Nat.minFac_prime ha1
        have hpa : p ∣ a := Nat.minFac_dvd a
        have hpk : p ∣ k := hp.dvd_of_dvd_pow (by rw [← hsq]; exact dvd_mul_of_dvd_left hpa b)
        rcases hpk with ⟨k', hk'⟩
        have hp2_ab : p ^ 2 ∣ a * b := ⟨k' ^ 2, by rw [hsq, hk']; ring⟩
        have hcop_pb : Nat.Coprime p b := Nat.Coprime.coprime_dvd_left hpa hcop
        have hp2_a : p ^ 2 ∣ a := (hcop_pb.pow_left 2).dvd_of_dvd_mul_right hp2_ab
        rcases hp2_a with ⟨a', ha'⟩
        have ha'pos : 0 < a' := Nat.pos_of_ne_zero (fun h0 => ha0 (by rw [ha', h0, mul_zero]))
        have hbpos : 0 < b := by
          by_contra hb0
          have hb_eq : b = 0 := Nat.eq_zero_of_not_pos hb0
          subst hb_eq
          have ha_one : a = 1 := by simpa using hcop
          exact ha1 ha_one
        have hlt : a' * b < n := by
          rw [← hnab, ha']
          have hp2_gt : 1 < p ^ 2 := by nlinarith only [hp.two_le]
          have hmul_pos : 0 < a' * b := Nat.mul_pos ha'pos hbpos
          calc a' * b = 1 * (a' * b) := (one_mul _).symm
            _ < p ^ 2 * (a' * b) := Nat.mul_lt_mul_of_pos_right hp2_gt hmul_pos
            _ = p ^ 2 * a' * b := by ring
        have hcop' : Nat.Coprime a' b :=
          Nat.Coprime.coprime_dvd_left (by rw [ha']; exact dvd_mul_left a' (p ^ 2)) hcop
        have hsq' : a' * b = k' ^ 2 := by
          refine mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) ?_
          calc p ^ 2 * (a' * b) = (p ^ 2 * a') * b := by ring
            _ = a * b := by rw [← ha']
            _ = (p * k') ^ 2 := by rw [hsq, hk']
            _ = p ^ 2 * k' ^ 2 := by ring
        obtain ⟨u, v, hu, hv⟩ := ih (a' * b) hlt a' b k' rfl hcop' hsq'
        exact ⟨p * u, v, by rw [ha', hu]; ring, hv⟩

private lemma nat_sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · left
    have hdiv : n = 2 * (n / 2) := by linarith [Nat.div_add_mod n 2]
    rw [hdiv]
    have hexp : (2 * (n / 2)) ^ 2 = 4 * (n / 2) ^ 2 := by ring
    rw [hexp, Nat.mul_mod_right]
  · right
    have hdiv : n = 2 * (n / 2) + 1 := by linarith [Nat.div_add_mod n 2]
    rw [hdiv]
    have hexp : (2 * (n / 2) + 1) ^ 2 = 4 * ((n / 2) ^ 2 + n / 2) + 1 := by ring
    rw [hexp, Nat.mul_add_mod]

private lemma odd_sq_mod_four {n : ℕ} (hn : Odd n) : n ^ 2 % 4 = 1 := by
  rcases hn with ⟨k, rfl⟩
  have hexp : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  rw [hexp, Nat.mul_add_mod]

private lemma even_sq_mod_four {n : ℕ} (hn : Even n) : n ^ 2 % 4 = 0 := by
  rcases hn with ⟨k, rfl⟩
  have hexp : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  rw [hexp, Nat.mul_mod_right]

private lemma not_odd_odd_pyth {x y z : ℕ} (hx : Odd x) (hy : Odd y) :
    x ^ 2 + y ^ 2 ≠ z ^ 2 := by
  intro h
  have h1 : (x ^ 2 + y ^ 2) % 4 = 2 := by
    rw [Nat.add_mod, odd_sq_mod_four hx, odd_sq_mod_four hy]
  rw [h] at h1
  rcases nat_sq_mod_four z with h0 | h2 <;> linarith

private lemma coprime_two_of_odd {v : ℕ} (hv : Odd v) : Nat.Coprime 2 v := by
  refine Nat.prime_two.coprime_iff_not_dvd.mpr ?_
  intro h2
  rcases hv with ⟨q, rfl⟩
  rcases h2 with ⟨t, ht⟩
  have hmod := congrArg (· % 2) ht
  rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod
  norm_num at hmod

private lemma odd_of_coprime_even_left {x y : ℕ} (hcop : Nat.Coprime x y) (hx : Even x) :
    Odd y := by
  rcases Nat.even_or_odd y with hy | hy
  · exfalso
    have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp hy)
    rw [hcop.gcd_eq_one] at h2g
    exact absurd (Nat.le_of_dvd (by norm_num) h2g) (by norm_num)
  · exact hy

private lemma coprime_of_sq_coprime {a b : ℕ} (h : Nat.Coprime (a ^ 2) (b ^ 2)) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hg2 : (Nat.gcd a b) ^ 2 ∣ Nat.gcd (a ^ 2) (b ^ 2) :=
    Nat.dvd_gcd (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) 2)
  rw [h.gcd_eq_one] at hg2
  exact nat_eq_of_sq_eq_sq (by simpa using Nat.eq_one_of_dvd_one hg2)

/-! ### Primitive Pythagorean Triple Classification in `ℕ` -/

/-- **Primitive Pythagorean Classification in `ℕ`:**
If `x^2 + y^2 = z^2` with `0 < x, y`, `Nat.Coprime x y`, and `Even x`, then there exist
coprime `0 < n < m` with `x = 2mn`, `y + n^2 = m^2`, `z = m^2 + n^2`. -/
theorem primitive_pythagorean_nat {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hpyth : x ^ 2 + y ^ 2 = z ^ 2) (hcop : Nat.Coprime x y) (heven : Even x) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
      x = 2 * m * n ∧ y + n ^ 2 = m ^ 2 ∧ z = m ^ 2 + n ^ 2 := by
  have hyodd : Odd y := odd_of_coprime_even_left hcop heven
  have hzodd : Odd z := by
    rcases Nat.even_or_odd z with hz | hz
    · exfalso
      have h1 : (x ^ 2 + y ^ 2) % 4 = 1 := by
        rw [Nat.add_mod, even_sq_mod_four heven, odd_sq_mod_four hyodd]
      rw [hpyth, even_sq_mod_four hz] at h1
      norm_num at h1
    · exact hz
  have hy_lt_z : y < z := by nlinarith only [hx, hy, hpyth]
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp heven
  have hkpos : 0 < k := by linarith only [hx]
  have h2_sub : 2 ∣ z - y := by
    rcases hzodd with ⟨qz, rfl⟩
    rcases hyodd with ⟨qy, rfl⟩
    have hq : qy ≤ qz := by linarith only [hy_lt_z]
    refine ⟨qz - qy, ?_⟩
    have h1 : 2 * qy + 1 ≤ 2 * qz + 1 := by linarith only [hq]
    zify [h1, hq]; ring
  have h2_add : 2 ∣ z + y := by
    rcases hzodd with ⟨qz, rfl⟩
    rcases hyodd with ⟨qy, rfl⟩
    exact ⟨qz + qy + 1, by ring⟩
  rcases h2_sub with ⟨a, ha⟩
  rcases h2_add with ⟨b, hb⟩
  have hapos : 0 < a := by
    have : 0 < z - y := Nat.sub_pos_of_lt hy_lt_z
    linarith only [ha, this]
  have hal_b : a < b := by
    have h1 : y ≤ z := le_of_lt hy_lt_z
    have : z - y < z + y := by zify [h1]; linarith only [hy]
    linarith only [ha, hb, this]
  have hz_eq : z = a + b := by
    have h1 : y ≤ z := le_of_lt hy_lt_z
    have h2 : 2 * z = (z - y) + (z + y) := by zify [h1]; ring
    linarith only [ha, hb, h2]
  have hy_eq : y + a = b := by
    have h1 : y ≤ z := le_of_lt hy_lt_z
    have h2 : 2 * y + (z - y) = z + y := by zify [h1]; ring
    linarith only [ha, hb, h2]
  have hsq : a * b = k ^ 2 := by
    have h1 : y ≤ z := le_of_lt hy_lt_z
    have hdiff : (z - y) * (z + y) = (2 * k) ^ 2 := by
      zify [h1] at hpyth ⊢; nlinarith only [hpyth]
    rw [ha, hb] at hdiff
    linarith only [hdiff]
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd a b
    have hda : d ∣ a := Nat.gcd_dvd_left a b
    have hdb : d ∣ b := Nat.gcd_dvd_right a b
    have hdz : d ∣ z := by rw [hz_eq]; exact dvd_add hda hdb
    have hdy : d ∣ y := by
      rw [Nat.eq_sub_of_add_eq hy_eq]
      exact Nat.dvd_sub hdb hda
    have hdx2 : d ^ 2 ∣ (2 * k) ^ 2 := by
      have hsub : (2 * k) ^ 2 = z ^ 2 - y ^ 2 := by
        have h1 : y ^ 2 ≤ z ^ 2 := by nlinarith only [hy_lt_z]
        zify [h1] at hpyth ⊢; linarith only [hpyth]
      rw [hsub]
      exact Nat.dvd_sub (pow_dvd_pow_of_dvd hdz 2) (pow_dvd_pow_of_dvd hdy 2)
    have hdg : d ∣ Nat.gcd (2 * k) y := Nat.dvd_gcd (nat_dvd_of_sq_dvd_sq hdx2) hdy
    rw [hcop.gcd_eq_one] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  obtain ⟨n, m, rfl, rfl⟩ := nat_coprime_mul_eq_sq (a * b) a b k rfl hcop_ab hsq
  have hnpos : 0 < n := nat_pos_of_sq_pos hapos
  have hn_lt_m : n < m := by nlinarith only [hal_b]
  have hcop_mn : Nat.Coprime m n := (coprime_of_sq_coprime hcop_ab).symm
  have hk_eq : k = m * n := nat_eq_of_sq_eq_sq (by rw [← hsq]; ring)
  exact ⟨m, n, hnpos, hn_lt_m, hcop_mn, by rw [hk_eq]; ring, hy_eq, by rw [hz_eq]; ring⟩

/-! ### Fermat's Infinite Descent on `v^4 + 4 u^4 = C^2` and `x^4 + y^4 = z^2` -/

/-- **Core Fermat Descent (`v^4 + 4 u^4 = C^2`):**
There are no positive integers `u, v, C` with `v^4 + 4 u^4 = C^2`. -/
theorem no_pos_fourth_add_four_fourth_eq_sq :
    ∀ C : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → v ^ 4 + 4 * u ^ 4 ≠ C ^ 2 := by
  intro C
  induction C using Nat.strongRecOn with
  | ind C ih =>
    intro u v hu hv heq
    have hCpos : 0 < C := nat_pos_of_sq_pos (by rw [← heq]; positivity)
    by_cases hcop_uv : Nat.Coprime u v
    · rcases Nat.even_or_odd v with hveven | hvodd
      · obtain ⟨w, rfl⟩ := even_iff_two_dvd.mp hveven
        have hwpos : 0 < w := by linarith only [hv]
        have h4C2 : 2 ^ 2 ∣ C ^ 2 := ⟨u ^ 4 + 4 * w ^ 4, by rw [← heq]; ring⟩
        obtain ⟨C', rfl⟩ := nat_dvd_of_sq_dvd_sq h4C2
        have hC'lt : C' < 2 * C' := by linarith only [hCpos]
        exact ih C' hC'lt w u hwpos hu (by linarith only [heq])
      · have hcop_2uv : Nat.Coprime (2 * u ^ 2) (v ^ 2) :=
          ((coprime_two_of_odd hvodd).mul_left (hcop_uv.pow_left 2)).pow_right 2
        have hpyth1 : (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2 = C ^ 2 := by rw [← heq]; ring
        obtain ⟨m, n, hnpos, _, hcop_mn, h2u2, hv2, hCeq⟩ :=
          primitive_pythagorean_nat (by positivity) (by positivity) hpyth1 hcop_2uv
            (even_iff_two_dvd.mpr ⟨u ^ 2, by ring⟩)
        have hu2_mn : m * n = u ^ 2 := by linarith only [h2u2]
        obtain ⟨r, s, rfl, rfl⟩ := nat_coprime_mul_eq_sq (m * n) m n u rfl hcop_mn hu2_mn
        have hspos : 0 < s := nat_pos_of_sq_pos hnpos
        have hpyth2 : (s ^ 2) ^ 2 + v ^ 2 = (r ^ 2) ^ 2 := by linarith only [hv2]
        have hseven : Even s := by
          rcases Nat.even_or_odd s with hs | hs
          · exact hs
          · exact (not_odd_odd_pyth (Odd.pow hs) hvodd hpyth2).elim
        have hcop_s2v : Nat.Coprime (s ^ 2) v := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set d := Nat.gcd (s ^ 2) v
          have hds2 : d ∣ s ^ 2 := Nat.gcd_dvd_left _ _
          have hdr4 : d ^ 2 ∣ (r ^ 2) ^ 2 := by
            rw [← hpyth2]
            exact dvd_add (pow_dvd_pow_of_dvd hds2 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
          have hdg : d ∣ Nat.gcd (r ^ 2) (s ^ 2) := Nat.dvd_gcd (nat_dvd_of_sq_dvd_sq hdr4) hds2
          rw [hcop_mn.gcd_eq_one] at hdg
          exact Nat.eq_one_of_dvd_one hdg
        obtain ⟨a, b, hbpos, hb_lt_a, hcop_ab, hs2_eq, _, hr2_eq⟩ :=
          primitive_pythagorean_nat (by positivity) hv hpyth2 hcop_s2v
            (Even.pow_of_ne_zero hseven (by norm_num))
        obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hseven
        have htpos : 0 < t := by linarith only [hspos]
        have hab_sq : a * b = 2 * t ^ 2 := by
          have : 2 * (a * b) = 2 * (2 * t ^ 2) := by
            calc 2 * (a * b) = 2 * a * b := by ring
              _ = (2 * t) ^ 2 := hs2_eq.symm
              _ = 2 * (2 * t ^ 2) := by ring
          exact mul_left_cancel₀ (by norm_num) this
        have hr_lt_C : r < C := by
          have hr_le : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
          have hm_le : r ^ 2 ≤ (r ^ 2) ^ 2 := Nat.le_self_pow (by norm_num) (r ^ 2)
          have hs4 : 0 < ((2 * t) ^ 2) ^ 2 := by positivity
          linarith only [hr_le, hm_le, hs4, hCeq]
        have hapos : 0 < a := lt_trans hbpos hb_lt_a
        rcases Nat.prime_two.dvd_mul.mp ⟨t ^ 2, hab_sq⟩ with ⟨a', ha'⟩ | ⟨b', hb'⟩
        · have ha'pos : 0 < a' := Nat.pos_of_ne_zero (fun h0 => by rw [ha', h0, mul_zero] at hapos; norm_num at hapos)
          have hcop_a'b : Nat.Coprime a' b :=
            Nat.Coprime.coprime_dvd_left (by rw [ha']; exact dvd_mul_left a' 2) hcop_ab
          have ha'b : a' * b = t ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by rw [← mul_assoc, ← ha', hab_sq])
          obtain ⟨p, q, hp_eq, hq_eq⟩ := nat_coprime_mul_eq_sq (a' * b) a' b t rfl hcop_a'b ha'b
          have hdesc : q ^ 4 + 4 * p ^ 4 = r ^ 2 := by rw [hr2_eq, ha', hp_eq, hq_eq]; ring
          exact ih r hr_lt_C p q (nat_pos_of_sq_eq ha'pos hp_eq) (nat_pos_of_sq_eq hbpos hq_eq) hdesc
        · have hb'pos : 0 < b' := Nat.pos_of_ne_zero (fun h0 => by rw [hb', h0, mul_zero] at hbpos; norm_num at hbpos)
          have hcop_ab' : Nat.Coprime a b' :=
            Nat.Coprime.coprime_dvd_right (by rw [hb']; exact dvd_mul_left b' 2) hcop_ab
          have hab' : a * b' = t ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
            calc 2 * (a * b') = a * (2 * b') := by ring
              _ = a * b := by rw [← hb']
              _ = 2 * t ^ 2 := hab_sq)
          obtain ⟨q, p, hq_eq, hp_eq⟩ := nat_coprime_mul_eq_sq (a * b') a b' t rfl hcop_ab' hab'
          have hdesc : q ^ 4 + 4 * p ^ 4 = r ^ 2 := by rw [hr2_eq, hb', hp_eq, hq_eq]; ring
          exact ih r hr_lt_C p q (nat_pos_of_sq_eq hb'pos hp_eq) (nat_pos_of_sq_eq hapos hq_eq) hdesc
    · obtain ⟨g, u', v', hgpos, hu'pos, hv'pos, hcop', hueq, hveq⟩ := nat_gcd_factor_pos hu hv
      have hgne1 : g ≠ 1 := by
        intro h1; subst h1; simp only [one_mul] at hueq hveq; rw [hueq, hveq] at hcop_uv
        exact hcop_uv hcop'
      have hg_gt1 : 1 < g := lt_of_le_of_ne hgpos hgne1.symm
      have hg4 : (g ^ 2) ^ 2 ∣ C ^ 2 := ⟨v' ^ 4 + 4 * u' ^ 4, by rw [← heq, hueq, hveq]; ring⟩
      obtain ⟨C', hC'⟩ := nat_dvd_of_sq_dvd_sq hg4
      have hC'pos : 0 < C' := Nat.pos_of_ne_zero (fun h0 => by rw [hC', h0, mul_zero] at hCpos; norm_num at hCpos)
      have hC'lt : C' < C := by
        rw [hC']
        have hg2_gt1 : 1 < g ^ 2 := by nlinarith only [hg_gt1]
        calc C' = 1 * C' := (one_mul _).symm
          _ < g ^ 2 * C' := Nat.mul_lt_mul_of_pos_right hg2_gt1 hC'pos
      have heq' : v' ^ 4 + 4 * u' ^ 4 = C' ^ 2 := by
        refine mul_left_cancel₀ (pow_ne_zero 4 (ne_of_gt hgpos)) ?_
        calc g ^ 4 * (v' ^ 4 + 4 * u' ^ 4) = (g * v') ^ 4 + 4 * (g * u') ^ 4 := by ring
          _ = v ^ 4 + 4 * u ^ 4 := by rw [← hueq, ← hveq]
          _ = C ^ 2 := heq
          _ = (g ^ 2 * C') ^ 2 := by rw [hC']
          _ = g ^ 4 * C' ^ 2 := by ring
      exact ih C' hC'lt u' v' hu'pos hv'pos heq'

/-- **Fermat Descent (`x^4 + y^4 = z^2`):**
There are no positive integers `x, y, z` with `x^4 + y^4 = z^2`. -/
theorem no_pos_fourth_add_fourth_eq_sq :
    ∀ z : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro x y hx hy heq
    have hzpos : 0 < z := nat_pos_of_sq_pos (by rw [← heq]; positivity)
    by_cases hcop : Nat.Coprime x y
    · have h_even_left : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Even a →
          a ^ 4 + b ^ 4 = z ^ 2 → False := by
        intro a b ha hb hcab haeven habz
        have hpyth1 : (a ^ 2) ^ 2 + (b ^ 2) ^ 2 = z ^ 2 := by rw [← habz]; ring
        have hcop_sq : Nat.Coprime (a ^ 2) (b ^ 2) := (hcab.pow_left 2).pow_right 2
        obtain ⟨m, n, hnpos, _, hcop_mn, ha2, hb2, hzeq⟩ :=
          primitive_pythagorean_nat (by positivity) (by positivity) hpyth1 hcop_sq
            (Even.pow_of_ne_zero haeven (by norm_num))
        have hbodd : Odd b := odd_of_coprime_even_left hcab haeven
        have hneven : Even n := by
          rcases Nat.even_or_odd n with hn | hn
          · exact hn
          · exfalso
            have hsum : (b ^ 2 + n ^ 2) % 4 = 2 := by
              rw [Nat.add_mod, odd_sq_mod_four hbodd, odd_sq_mod_four hn]
            rw [hb2] at hsum
            rcases nat_sq_mod_four m with hm | hm <;> linarith only [hsum, hm]
        obtain ⟨n', rfl⟩ := even_iff_two_dvd.mp hneven
        have hn'pos : 0 < n' := by linarith only [hnpos]
        obtain ⟨a', rfl⟩ := even_iff_two_dvd.mp haeven
        have ha'pos : 0 < a' := by linarith only [ha]
        have hmn' : m * n' = a' ^ 2 := mul_left_cancel₀ (by norm_num : 4 ≠ 0) (by
          calc 4 * (m * n') = 2 * m * (2 * n') := by ring
            _ = (2 * a') ^ 2 := ha2.symm
            _ = 4 * a' ^ 2 := by ring)
        have hcop_mn' : Nat.Coprime m n' :=
          Nat.Coprime.coprime_dvd_right (dvd_mul_left n' 2) hcop_mn
        obtain ⟨r, s, rfl, rfl⟩ := nat_coprime_mul_eq_sq (m * n') m n' a' rfl hcop_mn' hmn'
        have hspos : 0 < s := nat_pos_of_sq_pos hn'pos
        have hpyth2 : (2 * s ^ 2) ^ 2 + b ^ 2 = (r ^ 2) ^ 2 := by linarith only [hb2]
        have hcop_2s2b : Nat.Coprime (2 * s ^ 2) b := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set d := Nat.gcd (2 * s ^ 2) b
          have hd1 : d ∣ 2 * s ^ 2 := Nat.gcd_dvd_left _ _
          have hdr4 : d ^ 2 ∣ (r ^ 2) ^ 2 := by
            rw [← hpyth2]
            exact dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
          have hdg : d ∣ Nat.gcd (r ^ 2) (2 * s ^ 2) := Nat.dvd_gcd (nat_dvd_of_sq_dvd_sq hdr4) hd1
          rw [hcop_mn.gcd_eq_one] at hdg
          exact Nat.eq_one_of_dvd_one hdg
        obtain ⟨p, q, hqpos, hq_lt_p, hcop_pq, h2s2, _, hr2⟩ :=
          primitive_pythagorean_nat (by positivity) hb hpyth2 hcop_2s2b
            (even_iff_two_dvd.mpr ⟨s ^ 2, by ring⟩)
        have hppos : 0 < p := lt_trans hqpos hq_lt_p
        have hpq : p * q = s ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
          calc 2 * (p * q) = 2 * p * q := by ring
            _ = 2 * s ^ 2 := h2s2.symm)
        obtain ⟨u, v, hu_eq, hv_eq⟩ := nat_coprime_mul_eq_sq (p * q) p q s rfl hcop_pq hpq
        have hr_lt_z : r < z := by
          have h1 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
          have h2 : r ^ 2 ≤ (r ^ 2) ^ 2 := Nat.le_self_pow (by norm_num) (r ^ 2)
          have h3 : 0 < (2 * s ^ 2) ^ 2 := by positivity
          linarith only [h1, h2, h3, hzeq]
        have hdesc : u ^ 4 + v ^ 4 = r ^ 2 := by rw [hr2, hu_eq, hv_eq]; ring
        exact ih r hr_lt_z u v (nat_pos_of_sq_eq hppos hu_eq) (nat_pos_of_sq_eq hqpos hv_eq) hdesc
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · exact h_even_left x y hx hy hcop hx_even heq
      · rcases Nat.even_or_odd y with hy_even | hy_odd
        · exact h_even_left y x hy hx hcop.symm hy_even (by linarith only [heq])
        · exact not_odd_odd_pyth (Odd.pow (n := 2) hx_odd) (Odd.pow (n := 2) hy_odd) (by rw [← heq]; ring)
    · obtain ⟨g, x', y', hgpos, hx'pos, hy'pos, hcop', hxg, hyg⟩ := nat_gcd_factor_pos hx hy
      have hgne1 : g ≠ 1 := by
        intro h1; subst h1; simp only [one_mul] at hxg hyg; rw [hxg, hyg] at hcop; exact hcop hcop'
      have hg_gt1 : 1 < g := lt_of_le_of_ne hgpos hgne1.symm
      have hg4 : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 + y' ^ 4, by rw [← heq, hxg, hyg]; ring⟩
      obtain ⟨z', hz'⟩ := nat_dvd_of_sq_dvd_sq hg4
      have hz'pos : 0 < z' := Nat.pos_of_ne_zero (fun h0 => by rw [hz', h0, mul_zero] at hzpos; norm_num at hzpos)
      have hz'lt : z' < z := by
        rw [hz']
        have hg2_gt1 : 1 < g ^ 2 := by nlinarith only [hg_gt1]
        calc z' = 1 * z' := (one_mul _).symm
          _ < g ^ 2 * z' := Nat.mul_lt_mul_of_pos_right hg2_gt1 hz'pos
      have heq' : x' ^ 4 + y' ^ 4 = z' ^ 2 := by
        refine mul_left_cancel₀ (pow_ne_zero 4 (ne_of_gt hgpos)) ?_
        calc g ^ 4 * (x' ^ 4 + y' ^ 4) = (g * x') ^ 4 + (g * y') ^ 4 := by ring
          _ = x ^ 4 + y ^ 4 := by rw [← hxg, ← hyg]
          _ = z ^ 2 := heq
          _ = (g ^ 2 * z') ^ 2 := by rw [hz']
          _ = g ^ 4 * z' ^ 2 := by ring
      exact ih z' hz'lt x' y' hx'pos hy'pos heq'

/-- **Fermat's Last Theorem for Exponent `4`:**
There are no positive integers `x, y, z` with `x^4 + y^4 = z^4`. -/
theorem flt_four {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro h
  exact no_pos_fourth_add_fourth_eq_sq (z ^ 2) x y hx hy (by rw [h]; ring)

/-- Helper: given `(s^2)^2 + w^2 = (r^2)^2` with `Even s`, `Coprime (s^2) w`, `0 < s, w`,
Fermat's descent yields a contradiction. -/
private lemma no_even_fourth_add_sq_eq_fourth {s w r : ℕ} (hs : 0 < s) (hw : 0 < w)
    (heven : Even s) (hcop : Nat.Coprime (s ^ 2) w) (h : (s ^ 2) ^ 2 + w ^ 2 = (r ^ 2) ^ 2) :
    False := by
  obtain ⟨a, b, hbpos, hb_lt_a, hcop_ab, hs2_eq, _, hr2_eq⟩ :=
    primitive_pythagorean_nat (by positivity) hw h hcop (Even.pow_of_ne_zero heven (by norm_num))
  have hapos : 0 < a := lt_trans hbpos hb_lt_a
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp heven
  have hab_sq : a * b = 2 * t ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
    calc 2 * (a * b) = 2 * a * b := by ring
      _ = (2 * t) ^ 2 := hs2_eq.symm
      _ = 2 * (2 * t ^ 2) := by ring)
  rcases Nat.prime_two.dvd_mul.mp ⟨t ^ 2, hab_sq⟩ with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · have ha'pos : 0 < a' := Nat.pos_of_ne_zero (fun h0 => by rw [ha', h0, mul_zero] at hapos; norm_num at hapos)
    have hcop_a'b : Nat.Coprime a' b :=
      Nat.Coprime.coprime_dvd_left (by rw [ha']; exact dvd_mul_left a' 2) hcop_ab
    have ha'b : a' * b = t ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by rw [← mul_assoc, ← ha', hab_sq])
    obtain ⟨p, q, hp_eq, hq_eq⟩ := nat_coprime_mul_eq_sq (a' * b) a' b t rfl hcop_a'b ha'b
    exact no_pos_fourth_add_four_fourth_eq_sq r p q (nat_pos_of_sq_eq ha'pos hp_eq)
      (nat_pos_of_sq_eq hbpos hq_eq) (by rw [hr2_eq, ha', hp_eq, hq_eq]; ring)
  · have hb'pos : 0 < b' := Nat.pos_of_ne_zero (fun h0 => by rw [hb', h0, mul_zero] at hbpos; norm_num at hbpos)
    have hcop_ab' : Nat.Coprime a b' :=
      Nat.Coprime.coprime_dvd_right (by rw [hb']; exact dvd_mul_left b' 2) hcop_ab
    have hab' : a * b' = t ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
      calc 2 * (a * b') = a * (2 * b') := by ring
        _ = a * b := by rw [← hb']
        _ = 2 * t ^ 2 := hab_sq)
    obtain ⟨q, p, hq_eq, hp_eq⟩ := nat_coprime_mul_eq_sq (a * b') a b' t rfl hcop_ab' hab'
    exact no_pos_fourth_add_four_fourth_eq_sq r p q (nat_pos_of_sq_eq hb'pos hp_eq)
      (nat_pos_of_sq_eq hapos hq_eq) (by rw [hr2_eq, hb', hp_eq, hq_eq]; ring)

/-- **Fermat's Right-Triangle Equation (`y^4 + z^2 ≠ x^4`):**
There are no positive integers `x, y, z` with `y^4 + z^2 = x^4`. -/
theorem no_pos_fourth_sub_fourth_eq_sq {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    y ^ 4 + z ^ 2 ≠ x ^ 4 := by
  intro h
  obtain ⟨g, x', y', hgpos, hx'pos, hy'pos, hcop, hxg, hyg⟩ := nat_gcd_factor_pos hx hy
  have hy4_le_x4 : y ^ 4 ≤ x ^ 4 := Nat.le_of_add_right_le (le_of_eq h)
  have hy'4_le_x'4 : y' ^ 4 ≤ x' ^ 4 := by
    have hmul : g ^ 4 * y' ^ 4 ≤ g ^ 4 * x' ^ 4 := by
      calc g ^ 4 * y' ^ 4 = (g * y') ^ 4 := by ring
        _ = y ^ 4 := by rw [← hyg]
        _ ≤ x ^ 4 := hy4_le_x4
        _ = (g * x') ^ 4 := by rw [hxg]
        _ = g ^ 4 * x' ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hg4_z2 : (g ^ 2) ^ 2 ∣ z ^ 2 := by
    refine ⟨x' ^ 4 - y' ^ 4, ?_⟩
    have hz2 : z ^ 2 = x ^ 4 - y ^ 4 := by zify [hy4_le_x4] at h ⊢; linarith only [h]
    rw [hz2, hxg, hyg]
    have hle_mul : (g * y') ^ 4 ≤ (g * x') ^ 4 := by rw [← hxg, ← hyg]; exact hy4_le_x4
    zify [hy'4_le_x'4, hle_mul]; ring
  obtain ⟨z', hz'⟩ := nat_dvd_of_sq_dvd_sq hg4_z2
  have hz'pos : 0 < z' := Nat.pos_of_ne_zero (fun h0 => by rw [hz', h0, mul_zero] at hz; norm_num at hz)
  have heq' : (y' ^ 2) ^ 2 + z' ^ 2 = (x' ^ 2) ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 4 (ne_of_gt hgpos)) ?_
    calc g ^ 4 * ((y' ^ 2) ^ 2 + z' ^ 2) = (g * y') ^ 4 + (g ^ 2 * z') ^ 2 := by ring
      _ = y ^ 4 + z ^ 2 := by rw [← hyg, ← hz']
      _ = x ^ 4 := h
      _ = (g * x') ^ 4 := by rw [hxg]
      _ = g ^ 4 * (x' ^ 2) ^ 2 := by ring
  have hcop_yz : Nat.Coprime (y' ^ 2) z' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (y' ^ 2) z'
    have hd1 : d ∣ y' ^ 2 := Nat.gcd_dvd_left _ _
    have hdx4 : d ^ 2 ∣ (x' ^ 2) ^ 2 := by
      rw [← heq']; exact dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
    have hdg : d ∣ Nat.gcd (x' ^ 2) (y' ^ 2) := Nat.dvd_gcd (nat_dvd_of_sq_dvd_sq hdx4) hd1
    rw [((hcop.pow_left 2).pow_right 2).gcd_eq_one] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  rcases Nat.even_or_odd y' with hy'even | hy'odd
  · exact no_even_fourth_add_sq_eq_fourth hy'pos hz'pos hy'even hcop_yz heq'
  · rcases Nat.even_or_odd x' with hx'even | hx'odd
    · have hmod : ((y' ^ 2) ^ 2 + z' ^ 2) % 4 = (1 + z' ^ 2 % 4) % 4 := by
        rw [Nat.add_mod, odd_sq_mod_four (Odd.pow hy'odd)]
      rw [heq', even_sq_mod_four (Even.pow_of_ne_zero hx'even (by norm_num))] at hmod
      rcases nat_sq_mod_four z' with h1 | h1 <;> rw [h1] at hmod <;> norm_num at hmod
    · have hz'even : Even z' := by
        rcases Nat.even_or_odd z' with hz'e | hz'o
        · exact hz'e
        · exact (not_odd_odd_pyth (Odd.pow hy'odd) hz'o heq').elim
      obtain ⟨m, n, hnpos, _, hcop_mn, _, hy2, hx2⟩ :=
        primitive_pythagorean_nat (z := x' ^ 2) hz'pos (by positivity)
          (by rw [add_comm]; exact heq') hcop_yz.symm hz'even
      have hmul_eq : (n ^ 2) ^ 2 + (x' * y') ^ 2 = (m ^ 2) ^ 2 := by
        have h1 : x' ^ 2 * y' ^ 2 + n ^ 4 = m ^ 4 := by
          have : y' ^ 2 * (m ^ 2 + n ^ 2) + n ^ 4 = m ^ 4 := by
            have hy2' : y' ^ 2 + n ^ 2 = m ^ 2 := hy2
            nlinarith only [hy2']
          rw [← hx2] at this
          linarith only [this]
        calc (n ^ 2) ^ 2 + (x' * y') ^ 2 = x' ^ 2 * y' ^ 2 + n ^ 4 := by ring
          _ = m ^ 4 := h1
          _ = (m ^ 2) ^ 2 := by ring
      have hneven : Even n := by
        rcases Nat.even_or_odd n with hn | hn
        · exact hn
        · exfalso
          exact not_odd_odd_pyth (Odd.pow hn) (hx'odd.mul hy'odd) hmul_eq
      have hcop_n2xy : Nat.Coprime (n ^ 2) (x' * y') := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd (n ^ 2) (x' * y')
        have hd1 : d ∣ n ^ 2 := Nat.gcd_dvd_left _ _
        have hdm4 : d ^ 2 ∣ (m ^ 2) ^ 2 := by
          rw [← hmul_eq]; exact dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
        have hdg : d ∣ Nat.gcd (m ^ 2) (n ^ 2) := Nat.dvd_gcd (nat_dvd_of_sq_dvd_sq hdm4) hd1
        rw [((hcop_mn.pow_left 2).pow_right 2).gcd_eq_one] at hdg
        exact Nat.eq_one_of_dvd_one hdg
      exact no_even_fourth_add_sq_eq_fourth hnpos (Nat.mul_pos hx'pos hy'pos) hneven hcop_n2xy hmul_eq

/-! ### Reduction from Rational Congruent Numbers to Positive Integer Triangles -/

/-- Any positive congruent number `n` yields a positive integer right triangle `(A, B, C)`
with `A^2 + B^2 = C^2` and `A * B = 2 * n * D^2` for some `D > 0`. -/
theorem congruentNumber_to_nat_triangle {n : ℕ} (hn : 0 < n) (h : congruentNumber n) :
    ∃ A B C D : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * n * D ^ 2 := by
  rcases h with ⟨a, b, c, hpyth, harea⟩
  let D : ℕ := a.den * b.den * c.den
  let A : ℕ := a.num.natAbs * b.den * c.den
  let B : ℕ := b.num.natAbs * a.den * c.den
  let C : ℕ := c.num.natAbs * a.den * b.den
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have hmul_den : ∀ q : ℚ, q * (q.den : ℚ) = (q.num : ℚ) := fun q =>
    calc q * (q.den : ℚ)
        = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
          congrArg (· * (q.den : ℚ)) (Rat.num_div_den q).symm
      _ = (q.num : ℚ) :=
          div_mul_cancel₀ _ (show (q.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (ne_of_gt q.den_pos))
  have haD : a * (D : ℚ) = (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by
    have hDcast : (D : ℚ) = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by simp [D]
    rw [hDcast]
    calc a * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ))
        = (a * (a.den : ℚ)) * (b.den : ℚ) * (c.den : ℚ) := by ring
      _ = (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by rw [hmul_den a]
  have hbD : b * (D : ℚ) = (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ) := by
    have hDcast : (D : ℚ) = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by simp [D]
    rw [hDcast]
    calc b * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ))
        = (b * (b.den : ℚ)) * (a.den : ℚ) * (c.den : ℚ) := by ring
      _ = (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ) := by rw [hmul_den b]
  have hcD : c * (D : ℚ) = (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
    have hDcast : (D : ℚ) = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by simp [D]
    rw [hDcast]
    calc c * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ))
        = (c * (c.den : ℚ)) * (a.den : ℚ) * (b.den : ℚ) := by ring
      _ = (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by rw [hmul_den c]
  have hsq_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℚ) ^ 2 = (z : ℚ) ^ 2 := fun z => by simp
  have hA2 : (A : ℚ) ^ 2 = (a * (D : ℚ)) ^ 2 := by
    rw [haD]; simp only [A, Nat.cast_mul]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq_abs]
  have hB2 : (B : ℚ) ^ 2 = (b * (D : ℚ)) ^ 2 := by
    rw [hbD]; simp only [B, Nat.cast_mul]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq_abs]
  have hC2 : (C : ℚ) ^ 2 = (c * (D : ℚ)) ^ 2 := by
    rw [hcD]; simp only [C, Nat.cast_mul]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq_abs]
  have hpyth_nat : A ^ 2 + B ^ 2 = C ^ 2 := by
    have hq : ((A ^ 2 + B ^ 2 : ℕ) : ℚ) = ((C ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [hA2, hB2, hC2]
      calc (a * (D : ℚ)) ^ 2 + (b * (D : ℚ)) ^ 2 = (a ^ 2 + b ^ 2) * (D : ℚ) ^ 2 := by ring
        _ = c ^ 2 * (D : ℚ) ^ 2 := by rw [hpyth]
        _ = (c * (D : ℚ)) ^ 2 := by ring
    exact Nat.cast_injective hq
  have hab_q : a * b = 2 * (n : ℚ) := by linarith only [harea]
  have hprod_int : (a.num * (b.den : ℤ) * (c.den : ℤ)) * (b.num * (a.den : ℤ) * (c.den : ℤ)) =
      (2 * (n : ℤ) * (D : ℤ) ^ 2) := by
    have hq : (((a.num * (b.den : ℤ) * (c.den : ℤ)) * (b.num * (a.den : ℤ) * (c.den : ℤ)) : ℤ) : ℚ) =
        (((2 * (n : ℤ) * (D : ℤ) ^ 2 : ℤ) : ℚ)) := by
      push_cast
      rw [← haD, ← hbD]
      calc (a * (D : ℚ)) * (b * (D : ℚ)) = (a * b) * (D : ℚ) ^ 2 := by ring
        _ = (2 * (n : ℚ)) * (D : ℚ) ^ 2 := by rw [hab_q]
        _ = 2 * (n : ℚ) * (D : ℚ) ^ 2 := by ring
    exact Int.cast_injective hq
  have hprod_nat : A * B = 2 * n * D ^ 2 := by
    have habs := congrArg Int.natAbs hprod_int
    have hlhs : ((a.num * (b.den : ℤ) * (c.den : ℤ)) *
        (b.num * (a.den : ℤ) * (c.den : ℤ))).natAbs = A * B := by
      simp [Int.natAbs_mul, A, B]
    have hrhs : (2 * (n : ℤ) * (D : ℤ) ^ 2).natAbs = 2 * n * D ^ 2 := by
      have : (2 * (n : ℤ) * (D : ℤ) ^ 2) = ((2 * n * D ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [hlhs, hrhs] at habs
    exact habs
  have hABpos : 0 < A * B := by rw [hprod_nat]; positivity
  have hApos : 0 < A := Nat.pos_of_mul_pos_right hABpos
  have hBpos : 0 < B := Nat.pos_of_mul_pos_left hABpos
  have hCpos : 0 < C := nat_pos_of_sq_pos (by rw [← hpyth_nat]; positivity)
  exact ⟨A, B, C, D, hApos, hBpos, hCpos, hDpos, hpyth_nat, hprod_nat⟩

/-! ### Main Resolution: `1` and `2` Are Not Congruent Numbers -/

/-- **Full Upstream Resolution (`FormalConjectures/Wikipedia/CongruentNumber.lean`):**
`1` is not a congruent number (Fermat 1640). -/
theorem not_congruentNumber_1 : ¬ congruentNumber 1 := by
  intro h
  obtain ⟨A, B, C, D, hA, hB, _, hD, hpyth, harea⟩ :=
    congruentNumber_to_nat_triangle (by norm_num) h
  rw [mul_one] at harea
  obtain ⟨g, A', B', hgpos, hA'pos, hB'pos, hcop, hA', hB'⟩ := nat_gcd_factor_pos hA hB
  have hg2_C2 : g ^ 2 ∣ C ^ 2 := ⟨A' ^ 2 + B' ^ 2, by rw [← hpyth, hA', hB']; ring⟩
  obtain ⟨C', hC'⟩ := nat_dvd_of_sq_dvd_sq hg2_C2
  have hg2_2D2 : g ^ 2 ∣ 2 * D ^ 2 := ⟨A' * B', by rw [← harea, hA', hB']; ring⟩
  obtain ⟨D', hD'⟩ := nat_dvd_of_sq_dvd_two_mul_sq hg2_2D2
  have hpyth' : A' ^ 2 + B' ^ 2 = C' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgpos)) (by
    calc g ^ 2 * (A' ^ 2 + B' ^ 2) = (g * A') ^ 2 + (g * B') ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [← hA', ← hB']
      _ = C ^ 2 := hpyth
      _ = (g * C') ^ 2 := by rw [hC']
      _ = g ^ 2 * C' ^ 2 := by ring)
  have harea' : A' * B' = 2 * D' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgpos)) (by
    calc g ^ 2 * (A' * B') = (g * A') * (g * B') := by ring
      _ = A * B := by rw [← hA', ← hB']
      _ = 2 * D ^ 2 := harea
      _ = 2 * (g * D') ^ 2 := by rw [hD']
      _ = g ^ 2 * (2 * D' ^ 2) := by ring)
  rcases Nat.prime_two.dvd_mul.mp ⟨D' ^ 2, harea'⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by rw [hk, h0, mul_zero] at hA'pos; norm_num at hA'pos)
    have hcop_kB : Nat.Coprime k B' :=
      Nat.Coprime.coprime_dvd_left (by rw [hk]; exact dvd_mul_left k 2) hcop
    have hkB : k * B' = D' ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by rw [← mul_assoc, ← hk, harea'])
    obtain ⟨u, v, hu_eq, hv_eq⟩ := nat_coprime_mul_eq_sq (k * B') k B' D' rfl hcop_kB hkB
    exact no_pos_fourth_add_four_fourth_eq_sq C' u v (nat_pos_of_sq_eq hkpos hu_eq)
      (nat_pos_of_sq_eq hB'pos hv_eq) (by rw [← hpyth', hk, hu_eq, hv_eq]; ring)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by rw [hk, h0, mul_zero] at hB'pos; norm_num at hB'pos)
    have hcop_Ak : Nat.Coprime A' k :=
      Nat.Coprime.coprime_dvd_right (by rw [hk]; exact dvd_mul_left k 2) hcop
    have hAk : A' * k = D' ^ 2 := mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
      calc 2 * (A' * k) = A' * (2 * k) := by ring
        _ = A' * B' := by rw [← hk]
        _ = 2 * D' ^ 2 := harea')
    obtain ⟨v, u, hv_eq, hu_eq⟩ := nat_coprime_mul_eq_sq (A' * k) A' k D' rfl hcop_Ak hAk
    exact no_pos_fourth_add_four_fourth_eq_sq C' u v (nat_pos_of_sq_eq hkpos hu_eq)
      (nat_pos_of_sq_eq hA'pos hv_eq) (by rw [← hpyth', hk, hu_eq, hv_eq]; ring)

/-- **Bonus Closure (`2` Is Not a Congruent Number):**
Reduces directly to `u^4 + v^4 = C'^2`. -/
theorem not_congruentNumber_2 : ¬ congruentNumber 2 := by
  intro h
  obtain ⟨A, B, C, D, hA, hB, _, _, hpyth, harea⟩ :=
    congruentNumber_to_nat_triangle (by norm_num) h
  obtain ⟨g, A', B', hgpos, hA'pos, hB'pos, hcop, hA', hB'⟩ := nat_gcd_factor_pos hA hB
  have hg2_C2 : g ^ 2 ∣ C ^ 2 := ⟨A' ^ 2 + B' ^ 2, by rw [← hpyth, hA', hB']; ring⟩
  obtain ⟨C', hC'⟩ := nat_dvd_of_sq_dvd_sq hg2_C2
  have hg2_sq : g ^ 2 ∣ (2 * D) ^ 2 := ⟨A' * B', by
    calc (2 * D) ^ 2 = 2 * 2 * D ^ 2 := by ring
      _ = A * B := harea.symm
      _ = (g * A') * (g * B') := by rw [hA', hB']
      _ = g ^ 2 * (A' * B') := by ring⟩
  obtain ⟨K, hK⟩ := nat_dvd_of_sq_dvd_sq hg2_sq
  have hpyth' : A' ^ 2 + B' ^ 2 = C' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgpos)) (by
    calc g ^ 2 * (A' ^ 2 + B' ^ 2) = (g * A') ^ 2 + (g * B') ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [← hA', ← hB']
      _ = C ^ 2 := hpyth
      _ = (g * C') ^ 2 := by rw [hC']
      _ = g ^ 2 * C' ^ 2 := by ring)
  have harea' : A' * B' = K ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgpos)) (by
    calc g ^ 2 * (A' * B') = (g * A') * (g * B') := by ring
      _ = A * B := by rw [← hA', ← hB']
      _ = 2 * 2 * D ^ 2 := harea
      _ = (2 * D) ^ 2 := by ring
      _ = (g * K) ^ 2 := by rw [hK]
      _ = g ^ 2 * K ^ 2 := by ring)
  obtain ⟨u, v, hu_eq, hv_eq⟩ := nat_coprime_mul_eq_sq (A' * B') A' B' K rfl hcop harea'
  exact no_pos_fourth_add_fourth_eq_sq C' u v (nat_pos_of_sq_eq hA'pos hu_eq)
    (nat_pos_of_sq_eq hB'pos hv_eq) (by rw [← hpyth', hu_eq, hv_eq]; ring)

/-! ### Square-Scaling Invariance & Infinite Non-Congruent Families -/

theorem congruentNumber_mul_sq_iff (n k : ℕ) (hk : 0 < k) :
    congruentNumber (n * k ^ 2) ↔ congruentNumber n := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  constructor
  · rintro ⟨a, b, c, hpyth, harea⟩
    refine ⟨a / k, b / k, c / k, ?_, ?_⟩
    · field_simp [hk_ne]; linarith only [hpyth]
    · push_cast at harea; field_simp [hk_ne] at harea ⊢; linarith only [harea]
  · rintro ⟨a, b, c, hpyth, harea⟩
    refine ⟨a * k, b * k, c * k, ?_, ?_⟩
    · calc (a * (k : ℚ)) ^ 2 + (b * (k : ℚ)) ^ 2 = (a ^ 2 + b ^ 2) * (k : ℚ) ^ 2 := by ring
        _ = c ^ 2 * (k : ℚ) ^ 2 := by rw [hpyth]
        _ = (c * (k : ℚ)) ^ 2 := by ring
    · push_cast
      calc (n : ℚ) * (k : ℚ) ^ 2 = ((2⁻¹ : ℚ) * a * b) * (k : ℚ) ^ 2 := by rw [harea]
        _ = (2⁻¹ : ℚ) * (a * (k : ℚ)) * (b * (k : ℚ)) := by ring

/-- No positive perfect square `k^2` is a congruent number. -/
theorem not_congruentNumber_sq {k : ℕ} (hk : 0 < k) :
    ¬ congruentNumber (k ^ 2) := by
  intro h
  exact not_congruentNumber_1 ((congruentNumber_mul_sq_iff 1 k hk).mp (by simpa using h))

/-- No number of the form `2 k^2` (`k > 0`) is a congruent number. -/
theorem not_congruentNumber_two_mul_sq {k : ℕ} (hk : 0 < k) :
    ¬ congruentNumber (2 * k ^ 2) := by
  intro h
  exact not_congruentNumber_2 ((congruentNumber_mul_sq_iff 2 k hk).mp h)

/-! ### Certified Positive Congruent Number Witnesses (`5, 6, 7, 157`) -/

theorem congruentNumber_5 : congruentNumber 5 := by
  refine ⟨3 / 2, 20 / 3, 41 / 6, ?_, ?_⟩ <;> norm_num

theorem congruentNumber_6 : congruentNumber 6 := by
  refine ⟨3, 4, 5, ?_, ?_⟩ <;> norm_num

theorem congruentNumber_7 : congruentNumber 7 := by
  refine ⟨35 / 12, 24 / 5, 337 / 60, ?_, ?_⟩ <;> norm_num

theorem congruentNumber_157_zagier : congruentNumber 157 := by
  refine ⟨411340519227716149383203 / 21666555693714761309610,
    6803298487826435051217540 / 411340519227716149383203,
    224403517704336969924557513090674863160948472041 /
      8912332268928859588025535178967163570016480830, ?_, ?_⟩ <;> norm_num

end PegBoard130_CongruentNumberOneFermatDescent
