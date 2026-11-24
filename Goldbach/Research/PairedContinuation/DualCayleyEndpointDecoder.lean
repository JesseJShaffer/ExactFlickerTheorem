import Goldbach.CayleyTrianglesPyelotomy
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DualCayleyEndpointDecoder

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.SecantParabola (secantProduct)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA FactorialCosetSteppingSurvivalGate
   binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)

/-!
# Dual Cayley Triangles & Unconditional Opposite-Leg Endpoint Decoder (`T01–T04`, `G01–G03`, `F01–F03`, `B03`)

Main-chain `LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`/`ℚ`, zero forbidden tokens/overrides)
formalization of `5UP_Dual_Cayley_Triangles_and_Boolean_Radius_Masks_2026-11-05_v1.md` & Step 23:
1. **4-Triangle Dual Coordinate Geometry (`T01–T03`, `G01–G02`):**
   Dual areas `𝒜_+ = r * (M + r)`, `𝒜_- = r * (M - r)`, exact parabola recovery
   `s^2 + 2·𝒜_- = W = p^2 - 2·𝒜_+`, quotient cells `qr(2M, p) = (1, s)`, constant interior
   circle power `Pow_O(F) = -M^2`, and cyclic Ptolemy `p^2 + s^2 = (2r)^2 + 2ps`.
2. **Rational Half-Angle Cayley Slopes & Lossless Reduced-Denominator Recovery (`T04`):**
   `t = r / M`, `w = r / p = t / (1 + t)`, `v = r / s = w / (1 - 2w)`, `s / p = 1 - 2w`,
   exact quotient-sector bounds `(k - 1)/(2k) ≤ w < k/(2(k + 1))`, and exact reduced
   denominators `w.den = (M + r) / gcd(M, r)`, `v.den = (M - r) / gcd(M, r)`.
3. **Unconditional Opposite-Leg Boolean Channel-5 Endpoint Decoder (`F01–F03`, `G03`):**
   Using mixed segment `J = M^2 + 4r^2 = W + 5r^2` and opposite midpoint legs `D_- = r^2 + s^2`,
   `D_+ = r^2 + p^2`, proves WITHOUT ANY PRIMITIVITY ASSUMPTION (including `5 ∣ M ∧ 5 ∣ r`):
   `5 ∣ p ↔ (5 ∣ J ∧ 5 ∣ D_-)` and `5 ∣ s ↔ (5 ∣ J ∧ 5 ∣ D_+)`,
   plus general mixed-norm GCD scaling `gcd(M^2 + d^2 r^2, W) = g^2 · gcd(d^2 + 1, W / g^2)`
   and Step-23 triangle nonresonance `H ≡ E^2 (mod t) ↔ t ∣ s`.
4. **Bilateral Boolean Radius-Mask Ledger (`B03`) & Direct Main-Chain Capstone Wiring:**
   Exact overlap-credit balance `|G| + |H^+| + |H^-| = |S| + |H^+ ∩ H^-|` wired directly into
   `FactorialCosetOMCRatchet.FactorialCosetSteppingSurvivalGate` at `(7!)^2` and `(6!)^2`.
-/

-- ============================================================================
-- Section 1: 4-Triangle Dual Coordinate Geometry, Areas, Circle Power & Ptolemy
-- ============================================================================

/-- Upper triangle `ABC / ABD` area `𝒜_+ = r * (M + r)` (`T03`). -/
def dualAreaUpper (M r : ℕ) : ℕ := r * (M + r)

/-- Lower triangle `ABH / ABF` area `𝒜_- = r * (M - r)` (`T03`). -/
def dualAreaLower (M r : ℕ) : ℕ := r * (M - r)

/-- **`T03` & `G02` Dual Areas, Parabola Recovery & Cyclic Ptolemy Identity:** -/
theorem dual_triangle_areas_parabola_and_ptolemy {M r : ℕ} (hr : r ≤ M) :
    (M - r) ^ 2 + 2 * dualAreaLower M r = secantProduct M r ∧
    secantProduct M r + 2 * dualAreaUpper M r = (M + r) ^ 2 ∧
    dualAreaUpper M r + dualAreaLower M r = 2 * M * r ∧
    dualAreaUpper M r - dualAreaLower M r = 2 * r ^ 2 ∧
    (M - r) ^ 2 + (M + r) ^ 2 = (2 * r) ^ 2 + 2 * secantProduct M r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold dualAreaUpper dualAreaLower secantProduct
  simp only [Nat.add_sub_cancel_left]
  refine ⟨by ring, by ring, by ring, ?_, by ring⟩
  have hdiff : r * (r + s + r) - r * s = 2 * r ^ 2 := by
    apply Nat.sub_eq_of_eq_add
    ring
  exact hdiff

/-- **`T01` Exact Quotient-Remainder Grid Cells on Modulus Row `p = M + r`:** -/
theorem dual_triangle_quotient_cells {M r : ℕ} (hr0 : 0 < r) (hrM : r < M) :
    M / (M + r) = 0 ∧
    M % (M + r) = M ∧
    (2 * M) / (M + r) = 1 ∧
    (2 * M) % (M + r) = M - r ∧
    2 * (M % (M + r)) = (M + r) + (2 * M) % (M + r) := by
  have h1 : M < M + r := by lia
  have hq0 : M / (M + r) = 0 := Nat.div_eq_of_lt h1
  have hr0' : M % (M + r) = M := Nat.mod_eq_of_lt h1
  have h2M : 2 * M = (M + r) * 1 + (M - r) := by lia
  have hs_lt : M - r < M + r := by lia
  have hq1 : (2 * M) / (M + r) = 1 := by
    rw [h2M, Nat.mul_add_div (by lia : 0 < M + r), Nat.div_eq_of_lt hs_lt, Nat.add_zero]
  have hrem : (2 * M) % (M + r) = M - r := by
    rw [h2M, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
  refine ⟨hq0, hr0', hq1, hrem, ?_⟩
  rw [hr0', hrem]
  lia

/-- **`G01` Constant Circle Power Around `O = (M, M)`:**
    Vertices `A = (p, 0)`, `B = (s, 0)`, `C = (2M, p)`, `H = (2M, s)` all lie on the circle of
    radius-squared `M^2 + r^2` centered at `O = (M, M)`, while interior chord midpoints
    `F = (M, s)` and `D = (M, p)` have constant signed power `-M^2` independent of `r`. -/
theorem cayley_circle_constant_power (M r : ℤ) :
    let p := M + r
    let s := M - r
    let radSq := M ^ 2 + r ^ 2
    (p - M) ^ 2 + (0 - M) ^ 2 = radSq ∧
    (s - M) ^ 2 + (0 - M) ^ 2 = radSq ∧
    (2 * M - M) ^ 2 + (p - M) ^ 2 = radSq ∧
    (2 * M - M) ^ 2 + (s - M) ^ 2 = radSq ∧
    ((M - M) ^ 2 + (s - M) ^ 2) - radSq = -(M ^ 2) ∧
    ((M - M) ^ 2 + (p - M) ^ 2) - radSq = -(M ^ 2) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

-- ============================================================================
-- Section 2: Rational Cayley Slopes, Quotient Sectors & Denominator Recovery
-- ============================================================================

/-- Even-target apex tangent `t = tan ∠BCA = r / M` (`T04`). -/
def cayleyT (M r : ℕ) : ℚ := (r : ℚ) / (M : ℚ)

/-- Upper midpoint half-angle slope `w = tan(∠BDA / 2) = r / (M + r)` (`T04`). -/
def cayleyW (M r : ℕ) : ℚ := (r : ℚ) / ((M + r : ℕ) : ℚ)

/-- Lower midpoint half-angle slope `v = tan(∠BFA / 2) = r / (M - r)` (`T04`). -/
def cayleyV (M r : ℕ) : ℚ := (r : ℚ) / ((M - r : ℕ) : ℚ)

/-- **`T04` Rational Cayley Slope Algebra & Quotient-Sector Lock:** -/
theorem cayley_rational_slope_and_sector_lock {M r : ℕ} (hr0 : 0 < r) (hrM : r < M) :
    let k := (M + r) / (M - r)
    cayleyW M r = cayleyT M r / (1 + cayleyT M r) ∧
    cayleyV M r = cayleyW M r / (1 - 2 * cayleyW M r) ∧
    ((M - r : ℕ) : ℚ) / ((M + r : ℕ) : ℚ) = (1 - cayleyT M r) / (1 + cayleyT M r) ∧
    ((M - r : ℕ) : ℚ) / ((M + r : ℕ) : ℚ) = 1 - 2 * cayleyW M r ∧
    ((k - 1 : ℕ) : ℚ) / (2 * (k : ℚ)) ≤ cayleyW M r ∧
    cayleyW M r < (k : ℚ) / (2 * ((k + 1 : ℕ) : ℚ)) := by
  dsimp only
  set k := (M + r) / (M - r)
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (lt_trans hr0 hrM)
  have hp_pos : (0 : ℚ) < ((M + r : ℕ) : ℚ) := by exact_mod_cast (show 0 < M + r by lia)
  have hs_pos : (0 : ℚ) < ((M - r : ℕ) : ℚ) := by exact_mod_cast (show 0 < M - r by lia)
  have hs_cast : ((M - r : ℕ) : ℚ) = (M : ℚ) - (r : ℚ) := by exact_mod_cast Nat.cast_sub hrM.le
  have hp_cast : ((M + r : ℕ) : ℚ) = (M : ℚ) + (r : ℚ) := by exact_mod_cast Nat.cast_add M r
  have h1t : (1 : ℚ) + cayleyT M r ≠ 0 := by
    unfold cayleyT
    have : (0 : ℚ) < (r : ℚ) / (M : ℚ) := div_pos (by exact_mod_cast hr0) hM_pos
    linarith
  have h1w : (1 : ℚ) - 2 * cayleyW M r = ((M - r : ℕ) : ℚ) / ((M + r : ℕ) : ℚ) := by
    unfold cayleyW
    rw [hs_cast, hp_cast]
    have hp_nz : (M : ℚ) + (r : ℚ) ≠ 0 := by linarith [hp_cast]
    field_simp [hp_nz]
    ring
  have h1w_nz : (1 : ℚ) - 2 * cayleyW M r ≠ 0 := by
    rw [h1w]
    exact ne_of_gt (div_pos hs_pos hp_pos)
  have hk1 : 1 ≤ k := by
    have : 1 * (M - r) ≤ M + r := by lia
    exact (Nat.le_div_iff_mul_le (by lia : 0 < M - r)).mpr this
  have hk_lo_nat : k * (M - r) ≤ M + r := Nat.div_mul_le_self (M + r) (M - r)
  have hk_hi_nat : M + r < (k + 1) * (M - r) := by
    have hrem : (M + r) % (M - r) < M - r := Nat.mod_lt (M + r) (by lia)
    have hdiv := Nat.div_add_mod (M + r) (M - r)
    rw [Nat.mul_comm (M - r)] at hdiv
    change k * (M - r) + (M + r) % (M - r) = M + r at hdiv
    nlinarith
  have hk_pos_q : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by lia)
  have hk1_pos_q : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast (Nat.succ_pos k)
  have hk_lo_q : (k : ℚ) * ((M - r : ℕ) : ℚ) ≤ ((M + r : ℕ) : ℚ) := by exact_mod_cast hk_lo_nat
  have hk_hi_q : ((M + r : ℕ) : ℚ) < ((k + 1 : ℕ) : ℚ) * ((M - r : ℕ) : ℚ) := by
    exact_mod_cast hk_hi_nat
  refine ⟨?_, ?_, ?_, h1w.symm, ?_, ?_⟩
  · unfold cayleyW cayleyT
    rw [hp_cast]
    have hM_nz : (M : ℚ) ≠ 0 := ne_of_gt hM_pos
    have hp_nz : (M : ℚ) + (r : ℚ) ≠ 0 := by linarith [hp_cast]
    field_simp [hM_nz, hp_nz, h1t]
  · unfold cayleyV
    rw [h1w]
    unfold cayleyW
    have hp_nz : ((M + r : ℕ) : ℚ) ≠ 0 := ne_of_gt hp_pos
    have hs_nz : ((M - r : ℕ) : ℚ) ≠ 0 := ne_of_gt hs_pos
    field_simp [hp_nz, hs_nz]
  · unfold cayleyT
    rw [hs_cast, hp_cast]
    have hM_nz : (M : ℚ) ≠ 0 := ne_of_gt hM_pos
    have hp_nz : (M : ℚ) + (r : ℚ) ≠ 0 := by linarith [hp_cast]
    field_simp [hM_nz, hp_nz, h1t]
  · unfold cayleyW
    rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (k : ℚ)) hp_pos]
    have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1]
      simp
    rw [hkm1]
    have h2r : (2 : ℚ) * (r : ℚ) = ((M + r : ℕ) : ℚ) - ((M - r : ℕ) : ℚ) := by
      rw [hp_cast, hs_cast]; ring
    nlinarith
  · unfold cayleyW
    rw [div_lt_div_iff₀ hp_pos (by linarith : (0 : ℚ) < 2 * ((k + 1 : ℕ) : ℚ))]
    have hk_succ : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by exact_mod_cast Nat.cast_add k 1
    have h2r : (2 : ℚ) * (r : ℚ) = ((M + r : ℕ) : ℚ) - ((M - r : ℕ) : ℚ) := by
      rw [hp_cast, hs_cast]; ring
    nlinarith

private theorem gcd_add_left_eq (a b : ℕ) : Nat.gcd (a + b) a = Nat.gcd b a := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right (a + b) a)).mp (Nat.gcd_dvd_left (a + b) a)
  · exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_right b a) (Nat.gcd_dvd_left b a)) (Nat.gcd_dvd_right b a)

private theorem gcd_mul_coprime_right {a b c : ℕ} (h : Nat.Coprime b c) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hcop : Nat.Coprime (Nat.gcd (a * b) c) b :=
      h.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) c)
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (a * b) c)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a c) b) (Nat.gcd_dvd_right a c)

private theorem rat_div_nat_den {a b : ℕ} (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)).den = b / Nat.gcd a b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  set a' := a / g
  set b' := b / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop' : Nat.Coprime a' b' := by
    have h1 := Nat.gcd_mul_left g a' b'
    rw [ha_eq, hb_eq] at h1
    have hg1 : g * Nat.gcd a' b' = g * 1 := by simpa [g] using h1.symm
    exact Nat.mul_left_cancel hg_pos hg1
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne') (Nat.cast_ne_zero.mpr hb.ne')).mp hq_eq
  have hcross_z : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_n : q.num.natAbs * b = a * q.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hcross' : q.num.natAbs * b' = a' * q.den := by
    apply Nat.mul_left_cancel hg_pos
    calc g * (q.num.natAbs * b') = q.num.natAbs * (g * b') := by ring
      _ = q.num.natAbs * b := by rw [hb_eq]
      _ = a * q.den := hcross_n
      _ = (g * a') * q.den := by rw [ha_eq]
      _ = g * (a' * q.den) := by ring
  have hd1 : q.den ∣ b' := by
    have hmul : q.den ∣ q.num.natAbs * b' := ⟨a', by rw [hcross', mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hmul
  have hd2 : b' ∣ q.den := by
    have hmul : b' ∣ a' * q.den := ⟨q.num.natAbs, by rw [← hcross', mul_comm]⟩
    exact hcop'.symm.dvd_of_dvd_mul_left hmul
  exact Nat.dvd_antisymm hd1 hd2

/-- **`T04` Lossless Reduced-Denominator Recovery (`den(w) = p/g`, `den(v) = s/g`):**
    On primitive placements (`g = 1`), the reduced denominators of `cayleyW M r` and `cayleyV M r`
    literally equal the exact physical endpoints `M + r` and `M - r`. -/
theorem cayley_reduced_denominators_recover_endpoints {M r : ℕ} (hrM : r < M) :
    let g := Nat.gcd M r
    Nat.gcd r (M + r) = g ∧
    Nat.gcd r (M - r) = g ∧
    (cayleyW M r).den = (M + r) / g ∧
    (cayleyV M r).den = (M - r) / g ∧
    (Nat.Coprime M r → (cayleyW M r).den = M + r ∧ (cayleyV M r).den = M - r) := by
  dsimp only
  have hgp : Nat.gcd r (M + r) = Nat.gcd M r := by
    rw [Nat.gcd_comm, Nat.add_comm, gcd_add_left_eq]
  have hgs : Nat.gcd r (M - r) = Nat.gcd M r := by
    have hM_eq : M = r + (M - r) := (Nat.add_sub_of_le hrM.le).symm
    conv_rhs => rw [hM_eq, gcd_add_left_eq]
    rw [Nat.gcd_comm]
  have hdw : (cayleyW M r).den = (M + r) / Nat.gcd M r := by
    unfold cayleyW
    rw [rat_div_nat_den (by lia : 0 < M + r), hgp]
  have hdv : (cayleyV M r).den = (M - r) / Nat.gcd M r := by
    unfold cayleyV
    rw [rat_div_nat_den (by lia : 0 < M - r), hgs]
  refine ⟨hgp, hgs, hdw, hdv, fun hcop => ?_⟩
  rw [hdw, hdv, hcop.gcd_eq_one, Nat.div_one, Nat.div_one]
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- Section 3: Unconditional Opposite-Leg Boolean Channel-5 Decoder (`F01–F03`, `G03`)
-- ============================================================================

/-- Mixed segment squared length `J = CF^2 = M^2 + 4r^2` (`G03`). -/
def mixedSegmentJ (M r : ℕ) : ℕ := M ^ 2 + 4 * r ^ 2

/-- Opposite midpoint lower-leg squared length `D_- = BF^2 = r^2 + (M - r)^2` (`F01`). -/
def oppositeLegLower (M r : ℕ) : ℕ := r ^ 2 + (M - r) ^ 2

/-- Opposite midpoint upper-leg squared length `D_+ = BD^2 = r^2 + (M + r)^2` (`F01`). -/
def oppositeLegUpper (M r : ℕ) : ℕ := r ^ 2 + (M + r) ^ 2

/-- General mixed-slope norm `N_d = M^2 + d^2 * r^2` (`G03`). -/
def generalMixedNorm (d M r : ℕ) : ℕ := M ^ 2 + d ^ 2 * r ^ 2

/-- **`F01` Opposite-Leg Residue & Mixed-Segment Identities:** -/
theorem opposite_leg_identities {M r : ℕ} (hr : r ≤ M) :
    mixedSegmentJ M r = secantProduct M r + 5 * r ^ 2 ∧
    oppositeLegLower M r % (M - r) = r ^ 2 % (M - r) ∧
    oppositeLegLower M r % (M + r) = (5 * r ^ 2) % (M + r) ∧
    oppositeLegUpper M r % (M + r) = r ^ 2 % (M + r) ∧
    oppositeLegUpper M r % (M - r) = (5 * r ^ 2) % (M - r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold mixedSegmentJ oppositeLegLower oppositeLegUpper secantProduct
  simp only [Nat.add_sub_cancel_left]
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · rw [show r ^ 2 + s ^ 2 = r ^ 2 + s * s by ring, Nat.add_mul_mod_self_left]
  · have h1 : r ^ 2 + s ^ 2 + (r + s + r) * (4 * r) = 5 * r ^ 2 + (r + s + r) * (r + s + r) := by
      ring
    have hmod := congrArg (· % (r + s + r)) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    exact hmod
  · rw [show r ^ 2 + (r + s + r) ^ 2 = r ^ 2 + (r + s + r) * (r + s + r) by ring,
      Nat.add_mul_mod_self_left]
  · rw [show r ^ 2 + (r + s + r) ^ 2 = 5 * r ^ 2 + s * (s + 4 * r) by ring,
      Nat.add_mul_mod_self_left]

/-- **`F02` Unconditional Opposite-Leg Boolean Channel-5 Endpoint Decoder:**
    Holds for EVERY `r ≤ M` with **zero primitivity input**, including the shared-channel case
    `5 ∣ M ∧ 5 ∣ r` where both endpoints are multiples of `5`. -/
theorem unconditional_channel5_endpoint_decoder {M r : ℕ} (hr : r ≤ M) :
    (5 ∣ (M + r) ↔ (5 ∣ mixedSegmentJ M r ∧ 5 ∣ oppositeLegLower M r)) ∧
    (5 ∣ (M - r) ↔ (5 ∣ mixedSegmentJ M r ∧ 5 ∣ oppositeLegUpper M r)) ∧
    ((5 ∣ (M + r) ∧ 5 ∣ (M - r)) ↔ (5 ∣ M ∧ 5 ∣ r)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hJ : mixedSegmentJ (r + s) r = s * (r + s + r) + 5 * r ^ 2 := by
    unfold mixedSegmentJ; ring
  have hJ_iff : 5 ∣ mixedSegmentJ (r + s) r ↔ (5 ∣ s ∨ 5 ∣ (r + s + r)) := by
    rw [hJ, Nat.dvd_add_left ⟨r ^ 2, rfl⟩, Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)]
  have hDm_p : oppositeLegLower (r + s) r + (r + s + r) * (4 * r) =
      5 * r ^ 2 + (r + s + r) * (r + s + r) := by
    unfold oppositeLegLower; simp only [Nat.add_sub_cancel_left]; ring
  have hDm_s : oppositeLegLower (r + s) r = r ^ 2 + s ^ 2 := by
    unfold oppositeLegLower; simp only [Nat.add_sub_cancel_left]
  have hDp_s : oppositeLegUpper (r + s) r = 5 * r ^ 2 + s * (s + 4 * r) := by
    unfold oppositeLegUpper; ring
  have hDp_p : oppositeLegUpper (r + s) r = r ^ 2 + (r + s + r) ^ 2 := by
    unfold oppositeLegUpper; ring
  have h5pr : Nat.Prime 5 := by norm_num
  have hup : 5 ∣ (r + s + r) ↔ (5 ∣ mixedSegmentJ (r + s) r ∧ 5 ∣ oppositeLegLower (r + s) r) := by
    constructor
    · intro hp
      refine ⟨hJ_iff.mpr (Or.inr hp), ?_⟩
      have h1 : 5 ∣ (oppositeLegLower (r + s) r + (r + s + r) * (4 * r)) := by
        rw [hDm_p]
        exact dvd_add ⟨r ^ 2, rfl⟩ (dvd_mul_of_dvd_left hp _)
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hp _)).mp h1
    · rintro ⟨hJd, hDmd⟩
      rcases hJ_iff.mp hJd with hs | hp
      · have h5r2 : 5 ∣ r ^ 2 := by
          rw [hDm_s] at hDmd
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hs s)).mp (by simpa [sq] using hDmd)
        have h5r : 5 ∣ r := h5pr.dvd_of_dvd_pow h5r2
        have hsum : r + s + r = s + 2 * r := by ring
        rw [hsum]
        exact dvd_add hs (dvd_mul_of_dvd_right h5r 2)
      · exact hp
  have hlo : 5 ∣ s ↔ (5 ∣ mixedSegmentJ (r + s) r ∧ 5 ∣ oppositeLegUpper (r + s) r) := by
    constructor
    · intro hs
      refine ⟨hJ_iff.mpr (Or.inl hs), ?_⟩
      rw [hDp_s]
      exact dvd_add ⟨r ^ 2, rfl⟩ (dvd_mul_of_dvd_left hs _)
    · rintro ⟨hJd, hDpd⟩
      rcases hJ_iff.mp hJd with hs | hp
      · exact hs
      · have h5r2 : 5 ∣ r ^ 2 := by
          rw [hDp_p] at hDpd
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hp _)).mp (by simpa [sq] using hDpd)
        have h5r : 5 ∣ r := h5pr.dvd_of_dvd_pow h5r2
        have heq : s + 2 * r = r + s + r := by ring
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h5r 2)).mp (heq.symm ▸ hp)
  have hboth : (5 ∣ (r + s + r) ∧ 5 ∣ s) ↔ (5 ∣ (r + s) ∧ 5 ∣ r) := by
    constructor
    · rintro ⟨hp, hs⟩
      have h2r : 5 ∣ 2 * r := by
        have : s + 2 * r = r + s + r := by ring
        exact (Nat.dvd_add_right hs).mp (this.symm ▸ hp)
      have h5r : 5 ∣ r := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 5 2) h2r)
      exact ⟨dvd_add h5r hs, h5r⟩
    · rintro ⟨hM5, h5r⟩
      have hs : 5 ∣ s := (Nat.dvd_add_right h5r).mp hM5
      exact ⟨by rw [show r + s + r = (r + s) + r by ring]; exact dvd_add hM5 h5r, hs⟩
  simpa only [Nat.add_sub_cancel_left] using And.intro hup (And.intro hlo hboth)

/-- **`G03` General Mixed-Norm GCD Scaling Law (`N_d = M^2 + d^2 r^2`):** -/
theorem generalMixedNorm_gcd_scaling {d M r : ℕ} (hr : r ≤ M) (hM : 0 < M) :
    let g := Nat.gcd M r
    let W := secantProduct M r
    generalMixedNorm d M r = W + (d ^ 2 + 1) * r ^ 2 ∧
    Nat.gcd (generalMixedNorm d M r) W = g ^ 2 * Nat.gcd (d ^ 2 + 1) (W / g ^ 2) := by
  dsimp only
  set g := Nat.gcd M r
  set W := secantProduct M r
  have hId : generalMixedNorm d M r = W + (d ^ 2 + 1) * r ^ 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    unfold generalMixedNorm W secantProduct
    simp only [Nat.add_sub_cancel_left]
    ring
  refine ⟨hId, ?_⟩
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hM
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left M r
  obtain ⟨r', hr'⟩ := Nat.gcd_dvd_right M r
  change M = g * m' at hm'
  change r = g * r' at hr'
  have hcop_mr : Nat.Coprime m' r' := by
    have h1 := Nat.gcd_mul_left g m' r'
    rw [← hm', ← hr'] at h1
    have hg1 : g * Nat.gcd m' r' = g * 1 := by simpa [g] using h1.symm
    exact Nat.mul_left_cancel hg_pos hg1
  have hr'_le : r' ≤ m' := by
    have : g * r' ≤ g * m' := by rw [← hr', ← hm']; exact hr
    exact le_of_mul_le_mul_left this hg_pos
  have hW_eq : W = g ^ 2 * ((m' - r') * (m' + r')) := by
    unfold W secantProduct
    have hsub : M - r = g * (m' - r') := by rw [hm', hr', Nat.mul_sub_left_distrib]
    have hadd : M + r = g * (m' + r') := by rw [hm', hr', Nat.mul_add]
    rw [hsub, hadd]; ring
  have hW_div : W / g ^ 2 = (m' - r') * (m' + r') := by
    rw [hW_eq, Nat.mul_div_right _ (Nat.pow_pos hg_pos)]
  have hN_eq : generalMixedNorm d M r = g ^ 2 * (((m' - r') * (m' + r')) + (d ^ 2 + 1) * r' ^ 2) := by
    rw [hId, hW_eq, hr']; ring
  have hcop_r'W : Nat.Coprime (r' ^ 2) ((m' - r') * (m' + r')) := by
    have h1 : Nat.Coprime r' (m' - r') := by
      unfold Nat.Coprime
      have hm_eq : m' = r' + (m' - r') := (Nat.add_sub_of_le hr'_le).symm
      have hcop_g : Nat.gcd m' r' = 1 := hcop_mr
      rw [hm_eq, gcd_add_left_eq] at hcop_g
      rw [Nat.gcd_comm]
      exact hcop_g
    have h2 : Nat.Coprime r' (m' + r') := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.add_comm, gcd_add_left_eq]
      exact hcop_mr
    exact (h1.mul_right h2).pow_left 2
  rw [hW_div, hN_eq, hW_eq, Nat.gcd_mul_left]
  congr 1
  rw [gcd_add_left_eq]
  exact gcd_mul_coprime_right hcop_r'W

/-- **Step 23 Triangle Geometric Nonresonance Identity (`H ≡ E^2 (mod t) ↔ t ∣ s`):**
    For any odd prime `t < M + r` (`r ≤ M`), setting `H = (M - r)^2 + (M + r)^2`,
    `E^2 = H + 2 * (M - r) * (M + r)` and `H % t = (2 * M)^2 % t ↔ t ∣ (M - r)`. -/
theorem triangle_nonresonance_iff_lower_strike {M r t : ℕ} (hr : r ≤ M)
    (ht_pr : t.Prime) (ht_odd : t % 2 = 1) (ht_lt : t < M + r)
    (hhi_pr : (M + r).Prime) :
    ((M - r) ^ 2 + (M + r) ^ 2) + 2 * secantProduct M r = (2 * M) ^ 2 ∧
    (((M - r) ^ 2 + (M + r) ^ 2) % t = ((2 * M) ^ 2) % t ↔ t ∣ (M - r)) := by
  have hEq : ((M - r) ^ 2 + (M + r) ^ 2) + 2 * secantProduct M r = (2 * M) ^ 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    unfold secantProduct
    simp only [Nat.add_sub_cancel_left]
    ring
  refine ⟨hEq, ?_⟩
  have ht_dvd_iff : (((M - r) ^ 2 + (M + r) ^ 2) % t = ((2 * M) ^ 2) % t) ↔
      t ∣ (2 * secantProduct M r) := by
    constructor
    · intro hmod
      have h1 : ((2 * M) ^ 2 - ((M - r) ^ 2 + (M + r) ^ 2)) = 2 * secantProduct M r := by lia
      rw [← h1]
      exact (Nat.modEq_iff_dvd' (by lia)).mp hmod
    · intro hdvd
      rw [← hEq, Nat.add_mod ((M - r) ^ 2 + (M + r) ^ 2) (2 * secantProduct M r),
        Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
  rw [ht_dvd_iff]
  have hcop2 : Nat.Coprime t 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2; have := Nat.mod_eq_zero_of_dvd h2; lia
  have hnot_hi : ¬ (t ∣ M + r) := fun hd => by
    rcases hhi_pr.eq_one_or_self_of_dvd t hd with h1 | heq
    · exact ht_pr.ne_one h1
    · lia
  constructor
  · intro h
    have hprod : t ∣ (M - r) * (M + r) := hcop2.dvd_of_dvd_mul_left h
    rcases ht_pr.dvd_mul.mp hprod with hl | hu
    · exact hl
    · exact False.elim (hnot_hi hu)
  · intro hl
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hl (M + r)) 2

-- ============================================================================
-- Section 4: Bilateral Boolean Radius-Mask Ledger (`B03`) & Main-Chain Wire
-- ============================================================================

/-- Channel-5 guarded proper upper-endpoint hit (`F03`). -/
def channel5UpperProperHit (M r : ℕ) : Prop :=
  5 ∣ mixedSegmentJ M r ∧ 5 ∣ oppositeLegLower M r ∧ 5 < M + r

/-- Channel-5 guarded proper lower-endpoint hit (`F03`). -/
def channel5LowerProperHit (M r : ℕ) : Prop :=
  5 ∣ mixedSegmentJ M r ∧ 5 ∣ oppositeLegUpper M r ∧ 5 < M - r

/-- **`F03` Channel-5 Guarded Proper Hits Agree Bit-for-Bit with Proper Divisibility:** -/
theorem channel5_proper_hits_iff_proper_dvd {M r : ℕ} (hr : r ≤ M) :
    (channel5UpperProperHit M r ↔ (5 ∣ (M + r) ∧ 5 < M + r)) ∧
    (channel5LowerProperHit M r ↔ (5 ∣ (M - r) ∧ 5 < M - r)) := by
  have hdec := unconditional_channel5_endpoint_decoder hr
  unfold channel5UpperProperHit channel5LowerProperHit
  exact ⟨by rw [← and_assoc, ← hdec.1], by rw [← and_assoc, ← hdec.2.1]⟩

/-- **`B03` Exact Bilateral Boolean Radius-Mask Ledger & Strict Margin Extraction:**
    On any finite radius carrier `S ⊆ [0, M - 3]`, splitting into upper composite hits `H_up`,
    lower composite hits `H_lo`, bilateral credit `H_up ∩ H_lo`, and prime-pair witnesses
    `G = S \ (H_up ∪ H_lo)`:
    1. `|G| + |H_up| + |H_lo| = |S| + |H_up ∩ H_lo|` (exact inclusion–exclusion conservation);
    2. `|H_up| + |H_lo| < |S| + |H_up ∩ H_lo|` forces `G.Nonempty`, `omcWitnessPA` membership,
       and `HasGoldbachPair (2 * M)`! -/
theorem bilateral_boolean_radius_ledger_and_goldbach {M : ℕ} (hM : 3 ≤ M) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ M - 3) :
    let H_up := S.filter (fun r => ¬ (M + r).Prime)
    let H_lo := S.filter (fun r => ¬ (M - r).Prime)
    let G := S \ (H_up ∪ H_lo)
    G.card + H_up.card + H_lo.card = S.card + (H_up ∩ H_lo).card ∧
    (H_up.card + H_lo.card < S.card + (H_up ∩ H_lo).card →
      G.Nonempty ∧
      (omcWitnessPA (2 * M) (Finset.Icc 3 M)).Nonempty ∧
      HasGoldbachPair (2 * M)) := by
  dsimp only
  set H_up := S.filter (fun r => ¬ (M + r).Prime)
  set H_lo := S.filter (fun r => ¬ (M - r).Prime)
  set G := S \ (H_up ∪ H_lo)
  have hsub : H_up ∪ H_lo ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsplit : G.card + (H_up ∪ H_lo).card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  have hui : (H_up ∪ H_lo).card + (H_up ∩ H_lo).card = H_up.card + H_lo.card :=
    Finset.card_union_add_card_inter H_up H_lo
  have hbal : G.card + H_up.card + H_lo.card = S.card + (H_up ∩ H_lo).card := by lia
  refine ⟨hbal, fun hstrict => ?_⟩
  have hGpos : 0 < G.card := by lia
  obtain ⟨r, hrG⟩ := Finset.card_pos.mp hGpos
  obtain ⟨hrS, hrNotU⟩ := Finset.mem_sdiff.mp hrG
  have hrhi := hS r hrS
  have hU_pr : (M + r).Prime := by
    by_contra hnp
    exact hrNotU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, hnp⟩))
  have hL_pr : (M - r).Prime := by
    by_contra hnp
    exact hrNotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, hnp⟩))
  have hsubE : 2 * M - (M - r) = M + r := by lia
  have homc : M - r ∈ omcWitnessPA (2 * M) (Finset.Icc 3 M) := by
    unfold omcWitnessPA
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, hL_pr, hsubE ▸ hU_pr⟩
  exact ⟨⟨r, hrG⟩, ⟨M - r, homc⟩, ⟨M - r, by lia, by lia, hL_pr, hsubE ▸ hU_pr⟩⟩

/-- Main-chain Bilateral Boolean Radius-Mask survival gate above `(N₀!)^2`. -/
def BilateralRadiusMaskSurvivalGate (N₀ : ℕ) : Prop :=
  ∀ M : ℕ, (factorialExec N₀) ^ 2 ≤ 2 * M →
    ∃ S : Finset ℕ, (∀ r ∈ S, r ≤ M - 3) ∧
      (S.filter (fun r => ¬ (M + r).Prime)).card +
      (S.filter (fun r => ¬ (M - r).Prime)).card <
      S.card + ((S.filter (fun r => ¬ (M + r).Prime)) ∩
                (S.filter (fun r => ¬ (M - r).Prime))).card

private theorem six_le_factorialExec {N₀ : ℕ} (hN : 3 ≤ N₀) : 6 ≤ factorialExec N₀ := by
  induction N₀, hN using Nat.le_induction with
  | base => norm_num [factorialExec]
  | succ k _ ih =>
    change 6 ≤ (k + 1) * factorialExec k
    exact le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

theorem factorialCosetStepping_of_bilateralRadiusMask {N₀ : ℕ} (hN : 3 ≤ N₀)
    (hB : BilateralRadiusMaskSurvivalGate N₀) :
    FactorialCosetSteppingSurvivalGate N₀ := by
  intro E hE hEven
  obtain ⟨M, rfl⟩ := hEven
  have hM3 : 3 ≤ M := by
    have hfac6 : 6 ≤ factorialExec N₀ := six_le_factorialExec hN
    nlinarith
  obtain ⟨S, hS, hstrict⟩ := hB M hE
  have homc := ((bilateral_boolean_radius_ledger_and_goldbach hM3 S hS).2 hstrict).2.1
  have hdiv : 2 * M / 2 = M := Nat.mul_div_right M (by norm_num)
  exact ⟨Finset.Icc 3 M, by rw [hdiv], homc⟩

/-- **Main-Chain Capstone (`(7!)^2 = 25,401,600`):** Discharging `BilateralRadiusMaskSurvivalGate 7`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_bilateral_radius_mask_above_fact7_sq
    (hB : BilateralRadiusMaskSurvivalGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
    (factorialCosetStepping_of_bilateralRadiusMask (by norm_num) hB)

/-- **Main-Chain Capstone (`(6!)^2 = 518,400`):** Discharging `BilateralRadiusMaskSurvivalGate 6`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_bilateral_radius_mask_above_fact6_sq
    (hB : BilateralRadiusMaskSurvivalGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (factorialCosetStepping_of_bilateralRadiusMask (by norm_num) hB)

#print axioms dual_triangle_areas_parabola_and_ptolemy
#print axioms dual_triangle_quotient_cells
#print axioms cayley_circle_constant_power
#print axioms cayley_rational_slope_and_sector_lock
#print axioms cayley_reduced_denominators_recover_endpoints
#print axioms opposite_leg_identities
#print axioms unconditional_channel5_endpoint_decoder
#print axioms generalMixedNorm_gcd_scaling
#print axioms triangle_nonresonance_iff_lower_strike
#print axioms channel5_proper_hits_iff_proper_dvd
#print axioms bilateral_boolean_radius_ledger_and_goldbach
#print axioms factorialCosetStepping_of_bilateralRadiusMask
#print axioms binary_goldbach_of_bilateral_radius_mask_above_fact7_sq
#print axioms binary_goldbach_of_bilateral_radius_mask_above_fact6_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DualCayleyEndpointDecoder
