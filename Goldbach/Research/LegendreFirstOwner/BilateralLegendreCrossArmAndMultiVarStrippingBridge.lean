import Goldbach.Research.ShiftedGammaPrimeRails.OperationalPowerLadderTShell
import Goldbach.Research.LegendreFirstOwner.LPFPairInventoryMomentRatioBridge
import Topologies.EuclideanFractionSignatures
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (FractionPair euclideanFractionSigExec ef02_euclidean_scaleGcd_eq_gcd)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness mkWaveShearQuotientWitness)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
  (chiLPF)
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
  (tetraSum sum_sq_eq_tetraSum_add_pred sq_twoSided_yTrim_trimmed_and_restore cube_twoSided_yTrim_tShell_and_restore)
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar (x2HalfSum)

/-!
# Bilateral Legendre Cross-Arm Shield, Multi-Variable Stripping Suite & Cayley Residual Locks (`v3.73.0`)

Pure discrete `ℕ` / `ℤ` / `ℚ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` overrides).

Promotes Option 1 of `v3.73.0` (Neon Path 05) from `V373_BilateralLegendreStrippingAndLosslessEFQAMLab`:
  1. **Distinct-Variable Operational Stripping Suite (`m, s, g, d_pyr, t`):**
     Eliminates variable overloading across linear `X`-slices (`m`), cubic `X²`-slices (`s`),
     L-gnomon square-shell stripping (`g`: `X(X - g)²`), consecutive tetrahedral square-pyramid
     peels (`d_pyr`: `Tet(X) + Tet(X - 1) = ∑ k²`), and symmetric two-sided odd-tile trims
     (`t`: `∑_{k=t}^{X-1-t} (2k+1) = X(X - 2t)`), directly locking `N(N-2)+1 = (N-1)²` alongside
     `OperationalPowerLadderTShell`.
  2. **All 3 Bilateral `#010/#013/#085/#150` Cayley Residual Locks & Cross-Arm Zero Crosstalk:**
     - `#150` `scaleGcd (r/N) = 1 ↔ Nat.Coprime r N`
     - Lock 1: Bilateral Goldbach mirror `x_- + x_+ = 2N²`, product `x_-·x_+ = N⁴ - r²`,
       and exact `#085` Cayley Pythagorean / unit-circle law `(N⁴-r²)² + (2N²r)² = (N⁴+r²)²`.
     - Lock 2: Counter-rotating `#013` Wave-Shear residual laws `d(u_+ + u_-) + (rem_+ + rem_-) = 2N²`
       and `d(u_+ - u_-) + (rem_+ - rem_-) = 2r`.
     - Lock 3: Full `#150` irreducibility on BOTH Cayley coordinates
       `Nat.Coprime (N⁴ - r²) (N⁴ + r²) ∧ Nat.Coprime (2N²r) (N⁴ + r²)` AND exact bilateral
       cross-arm zero crosstalk `chiLPF (N² - r) q * chiLPF (N² + r) q = 0`!
  3. **Forbidden Lower-Side Squares, Composite Defect, Bilateral Conservation & 2-Ray Bonferroni.**
-/

-- ============================================================================
-- Section 1: Distinct-Variable Operational Stripping Suite (`m, s, g, d_pyr, t`)
-- ============================================================================

/-- **Linear `X`-Slice Strip (`m ≤ X`):** peeling `m` copies of `X` from `X²` yields `X(X - m)`. -/
theorem strip_linear_X_slice {X m : ℕ} (hm : m ≤ X) :
    X ^ 2 - m * X = X * (X - m) ∧ X * (X - m) + m * X = X ^ 2 := by
  have h1 : X * (X - m) + m * X = X ^ 2 := by
    have hadd : (X - m) + m = X := Nat.sub_add_cancel hm
    calc X * (X - m) + m * X = X * ((X - m) + m) := by ring
      _ = X * X := by rw [hadd]
      _ = X ^ 2 := by ring
  exact ⟨Nat.sub_eq_of_eq_add h1.symm, h1⟩

/-- **Cubic Flat `X²`-Slice Strip (`s ≤ X`):** peeling `s` flat `X²` slices from `X³` yields `X²(X - s)`. -/
theorem strip_cubic_Xsq_slice {X s : ℕ} (hs : s ≤ X) :
    X ^ 3 - s * X ^ 2 = X ^ 2 * (X - s) ∧ X ^ 2 * (X - s) + s * X ^ 2 = X ^ 3 := by
  have h1 : X ^ 2 * (X - s) + s * X ^ 2 = X ^ 3 := by
    have hadd : (X - s) + s = X := Nat.sub_add_cancel hs
    calc X ^ 2 * (X - s) + s * X ^ 2 = X ^ 2 * ((X - s) + s) := by ring
      _ = X ^ 2 * X := by rw [hadd]
      _ = X ^ 3 := by ring
  exact ⟨Nat.sub_eq_of_eq_add h1.symm, h1⟩

/-- Standard odd-tile sum identity `∑_{k=0}^{n-1} (2k + 1) = n²`. -/
theorem sum_oddTiles_eq_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **L-Gnomon Square-Shell Strip (`g ≤ X`):** peeling `g` L-shaped shells of depth `X` off `X³`
yields `X(X - g)²` with exact remainder `Xg(2X - g)`. -/
theorem strip_gnomon_X_mul_sub_sq {X g : ℕ} (hg : g ≤ X) :
    X * (∑ k ∈ Finset.range (X - g), (2 * k + 1)) = X * (X - g) ^ 2 ∧
    X * (X - g) ^ 2 + X * g * (2 * X - g) = X ^ 3 := by
  refine ⟨by rw [sum_oddTiles_eq_sq], ?_⟩
  have hsub : (X - g) + g = X := Nat.sub_add_cancel hg
  have h2 : (2 * X - g) + g = 2 * X := Nat.sub_add_cancel (by linarith)
  have hZ : ((X : ℤ) * ((X - g : ℕ) : ℤ) ^ 2) + (X : ℤ) * (g : ℤ) * ((2 * X - g : ℕ) : ℤ) = (X : ℤ) ^ 3 := by
    have hsZ : ((X - g : ℕ) : ℤ) = (X : ℤ) - (g : ℤ) := Nat.cast_sub hg
    have h2Z : ((2 * X - g : ℕ) : ℤ) = 2 * (X : ℤ) - (g : ℤ) := by
      rw [Nat.cast_sub (show g ≤ 2 * X by linarith)]; push_cast; ring
    rw [hsZ, h2Z]; ring
  exact_mod_cast hZ

/-- **Tetrahedral Square-Pyramid Peel (`d_pyr ≤ X`, wired directly to `OperationalPowerLadderTShell.tetraSum`):**
removing `d_pyr` layers from `tetraSum X + tetraSum (X - 1)` strips the top `d_pyr` consecutive squares
`∑_{k = X - d_pyr + 1}^X k²` cleanly without subtraction. -/
theorem strip_tetrahedral_squarePyramid_peel (X d_pyr : ℕ) :
    (tetraSum (X - d_pyr) + tetraSum (X - d_pyr - 1)) +
      (∑ k ∈ Finset.Ico (X - d_pyr + 1) (X + 1), k ^ 2) =
    tetraSum X + tetraSum (X - 1) := by
  rw [← sum_sq_eq_tetraSum_add_pred (X - d_pyr), ← sum_sq_eq_tetraSum_add_pred X,
      ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact Finset.sum_Ico_consecutive (fun k => k ^ 2) (Nat.zero_le _) (by
    have := Nat.sub_le X d_pyr; linarith)

/-- **Two-Sided Odd-Tile Trim (`2 * t ≤ X`) & Bilateral Legendre Endpoint Identity:**
`∑_{k=t}^{X-1-t} (2k + 1) = X(X - 2t)`, directly unifying `N(N - 2) + 1 = (N - 1)²` and
`N(N + 2) + 1 = (N + 1)²` with `OperationalPowerLadderTShell`'s two-sided trims. -/
theorem twoSided_oddTile_trim_eq_mul_sub_two_mul {X t : ℕ} (ht : 2 * t ≤ X) :
    (∑ k ∈ Finset.Ico t (X - t), (2 * k + 1)) = X * (X - 2 * t) ∧
    (∑ k ∈ Finset.Ico t (X - t), (2 * k + 1)) + t ^ 2 = (X - t) ^ 2 := by
  have hle : t ≤ X - t := Nat.le_sub_of_add_le (by linarith)
  have hsplit : (∑ k ∈ Finset.range t, (2 * k + 1)) +
      (∑ k ∈ Finset.Ico t (X - t), (2 * k + 1)) =
      ∑ k ∈ Finset.range (X - t), (2 * k + 1) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (fun k => 2 * k + 1) (Nat.zero_le t) hle
  rw [sum_oddTiles_eq_sq t, sum_oddTiles_eq_sq (X - t)] at hsplit
  have hmul : X * (X - 2 * t) + t ^ 2 = (X - t) ^ 2 := by
    have hZ : (X : ℤ) * ((X - 2 * t : ℕ) : ℤ) + (t : ℤ) ^ 2 = ((X - t : ℕ) : ℤ) ^ 2 := by
      rw [Nat.cast_sub ht, Nat.cast_sub (show t ≤ X by linarith)]
      push_cast; ring
    exact_mod_cast hZ
  have hsum : ∑ k ∈ Finset.Ico t (X - t), (2 * k + 1) = X * (X - 2 * t) := by linarith
  exact ⟨hsum, by linarith⟩

/-- **Bilateral Legendre Endpoints (`N ≥ 2`):** `N(N - 2) + 1 = (N - 1)²` and `N(N + 2) + 1 = (N + 1)²`. -/
theorem bilateral_legendre_endpoint_identities {N : ℕ} (hN : 2 ≤ N) :
    N * (N - 2) + 1 = (N - 1) ^ 2 ∧ N * (N + 2) + 1 = (N + 1) ^ 2 := by
  have hodd := (twoSided_oddTile_trim_eq_mul_sub_two_mul (X := N) (t := 1) (by linarith)).2
  have hsum := (twoSided_oddTile_trim_eq_mul_sub_two_mul (X := N) (t := 1) (by linarith)).1
  rw [hsum] at hodd
  exact ⟨by simpa using hodd, by ring⟩

/-- **Unified Two-Sided Trim Bridge to `OperationalPowerLadderTShell` (`2 * t ≤ X`):**
Connects even-index `2 * ∑_{k=t}^{X-t} k = X * (X + 1 - 2t)` and cube `T`-shells cleanly. -/
theorem twoSided_evenIndex_and_cube_tShell_unified {X t : ℕ} (ht : 2 * t ≤ X) :
    2 * (∑ k ∈ Finset.Icc t (X - t), k) = X * (X + 1 - 2 * t) ∧
    (∑ m ∈ Finset.Ico t (X - t), (6 * x2HalfSum (m + 1) + 1)) + t ^ 3 = (X - t) ^ 3 := by
  have h2 := (sq_twoSided_yTrim_trimmed_and_restore (L₀ := 0) (U₀ := X) (y := t) (by linarith)).1
  have h3 := (cube_twoSided_yTrim_tShell_and_restore (L₀ := 0) (U₀ := X) (y := t) (by linarith)).1
  simp only [zero_add] at h2 h3
  have hmul : X * (X + 1 - 2 * t) + t ^ 2 = (X - t) ^ 2 + X := by
    have hZ : (X : ℤ) * ((X + 1 - 2 * t : ℕ) : ℤ) + (t : ℤ) ^ 2 = ((X - t : ℕ) : ℤ) ^ 2 + (X : ℤ) := by
      rw [Nat.cast_sub (show 2 * t ≤ X + 1 by linarith), Nat.cast_sub (show t ≤ X by linarith)]
      push_cast; ring
    exact_mod_cast hZ
  exact ⟨by linarith, h3⟩

-- ============================================================================
-- Section 2: `#150` Irreducibility & All 3 Bilateral Cayley Residual Locks
-- ============================================================================

/-- **Exact `#150` `scaleGcd = 1` Irreducibility Bridge:** for `y = r / N` (`0 < N`),
`(euclideanFractionSigExec ⟨r, N, hN⟩).scaleGcd = 1 ↔ Nat.Coprime r N`. -/
theorem ef_scaleGcd_eq_one_iff_coprime {r N : ℕ} (hN : 0 < N) :
    (euclideanFractionSigExec ⟨(r : ℤ), N, hN⟩).scaleGcd = 1 ↔ Nat.Coprime r N := by
  rw [ef02_euclidean_scaleGcd_eq_gcd]
  simp [Int.gcd, Nat.Coprime]

/-- **Cayley Residual Lock 1 — Bilateral Mirror, Difference of Squares & `#085` Unit Circle:**
For every `r ≤ N²`, `(N² - r) + (N² + r) = 2N²`, `(N² - r)(N² + r) = N⁴ - r²`,
`(N⁴ - r²)² + (2N²r)² = (N⁴ + r²)²`, and in `ℚ` the Cayley pair lies identically on `x² + y² = 1`. -/
theorem bilateral_cayley_lock1_pythagorean_and_mirror {N r : ℕ} (hr : r ≤ N ^ 2) :
    (N ^ 2 - r) + (N ^ 2 + r) = 2 * N ^ 2 ∧
    (N ^ 2 - r) * (N ^ 2 + r) = N ^ 4 - r ^ 2 ∧
    (N ^ 4 - r ^ 2) ^ 2 + (2 * N ^ 2 * r) ^ 2 = (N ^ 4 + r ^ 2) ^ 2 ∧
    (0 < N →
      (((N : ℚ) ^ 4 - (r : ℚ) ^ 2) / ((N : ℚ) ^ 4 + (r : ℚ) ^ 2)) ^ 2 +
      ((2 * (N : ℚ) ^ 2 * (r : ℚ)) / ((N : ℚ) ^ 4 + (r : ℚ) ^ 2)) ^ 2 = 1) := by
  have hr4 : r ^ 2 ≤ N ^ 4 := by
    have := Nat.mul_le_mul hr hr
    simpa [pow_two, show N ^ 4 = N ^ 2 * N ^ 2 by ring] using this
  have hsum : (N ^ 2 - r) + (N ^ 2 + r) = 2 * N ^ 2 := by
    have := Nat.sub_add_cancel hr; linarith
  have hprod : (N ^ 2 - r) * (N ^ 2 + r) = N ^ 4 - r ^ 2 := by
    have hZ : (((N ^ 2 - r : ℕ) : ℤ) * ((N ^ 2 + r : ℕ) : ℤ)) = ((N ^ 4 - r ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hr, Nat.cast_sub hr4]; push_cast; ring
    exact_mod_cast hZ
  have hpyth : (N ^ 4 - r ^ 2) ^ 2 + (2 * N ^ 2 * r) ^ 2 = (N ^ 4 + r ^ 2) ^ 2 := by
    have hZ : (((N ^ 4 - r ^ 2 : ℕ) : ℤ)) ^ 2 + (2 * (N : ℤ) ^ 2 * (r : ℤ)) ^ 2 = ((N : ℤ) ^ 4 + (r : ℤ) ^ 2) ^ 2 := by
      rw [Nat.cast_sub hr4]; push_cast; ring
    exact_mod_cast hZ
  refine ⟨hsum, hprod, hpyth, fun hN => ?_⟩
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hden : (N : ℚ) ^ 4 + (r : ℚ) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Cayley Residual Lock 2 — Counter-Rotating `#013` Wave-Shear Residual Coupling:**
On `GridCoord N` (`1 ≤ N`) and any probe `d ≥ 1`, the `#013` `WaveShearQuotientWitness` pair
`(W_lo, W_hi)` for `(N² - r, N² + r)` obeys the exact counter-rotating sum & difference shear laws. -/
theorem bilateral_cayley_lock2_waveShear_counterRotating {N d r : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hr : r ≤ N ^ 2) :
    ∃ (W_lo W_hi : WaveShearQuotientWitness),
      W_lo.A = N ∧ W_lo.d = d ∧ W_lo.cardinal = N ^ 2 - r ∧
      W_hi.A = N ∧ W_hi.d = d ∧ W_hi.cardinal = N ^ 2 + r ∧
      d * (W_hi.u_cof + W_lo.u_cof) + (W_hi.rem + W_lo.rem) = 2 * N ^ 2 ∧
      (d : ℤ) * ((W_hi.u_cof : ℤ) - (W_lo.u_cof : ℤ)) +
        ((W_hi.rem : ℤ) - (W_lo.rem : ℤ)) = 2 * (r : ℤ) := by
  obtain ⟨W_lo, hA1, hd1, hc1, _⟩ := mkWaveShearQuotientWitness N hN d hd (N ^ 2 - r)
  obtain ⟨W_hi, hA2, hd2, hc2, _⟩ := mkWaveShearQuotientWitness N hN d hd (N ^ 2 + r)
  have heq1 : d * W_lo.u_cof + W_lo.rem = N ^ 2 - r := by
    rw [← hd1, ← W_lo.h_grid_eq]; exact hc1
  have heq2 : d * W_hi.u_cof + W_hi.rem = N ^ 2 + r := by
    rw [← hd2, ← W_hi.h_grid_eq]; exact hc2
  have hadd : (N ^ 2 - r) + (N ^ 2 + r) = 2 * N ^ 2 :=
    (bilateral_cayley_lock1_pythagorean_and_mirror hr).1
  have hsum : d * (W_hi.u_cof + W_lo.u_cof) + (W_hi.rem + W_lo.rem) = 2 * N ^ 2 := by
    linarith [show d * (W_hi.u_cof + W_lo.u_cof) = d * W_hi.u_cof + d * W_lo.u_cof by ring]
  have hdiff : (d : ℤ) * ((W_hi.u_cof : ℤ) - (W_lo.u_cof : ℤ)) +
      ((W_hi.rem : ℤ) - (W_lo.rem : ℤ)) = 2 * (r : ℤ) := by
    have h1Z : (d : ℤ) * (W_lo.u_cof : ℤ) + (W_lo.rem : ℤ) = (N : ℤ) ^ 2 - (r : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) heq1
      rw [Nat.cast_sub hr] at this; push_cast at this; exact this
    have h2Z : (d : ℤ) * (W_hi.u_cof : ℤ) + (W_hi.rem : ℤ) = (N : ℤ) ^ 2 + (r : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) heq2
      push_cast at this; exact this
    linarith
  exact ⟨W_lo, W_hi, hA1, hd1, hc1, hA2, hd2, hc2, hsum, hdiff⟩

/-- **Exact Bilateral Coprimality From `#150` `scaleGcd = 1` & Odd Parity:**
No prime can divide both `N² - r` and `N² + r` whenever `scaleGcd(r/N) = 1` and `Odd (N² - r)`. -/
theorem bilateral_coprime_of_ef_scaleGcd_one_and_odd {N r : ℕ}
    (hN : 0 < N) (hr : r ≤ N ^ 2)
    (hg : (euclideanFractionSigExec ⟨(r : ℤ), N, hN⟩).scaleGcd = 1)
    (hodd : Odd (N ^ 2 - r)) :
    Nat.Coprime (N ^ 2 - r) (N ^ 2 + r) := by
  have hcop_rN : Nat.Coprime r N := (ef_scaleGcd_eq_one_iff_coprime hN).mp hg
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd (N ^ 2 - r) (N ^ 2 + r)
  have hg_ge2 : 2 ≤ g := by
    have hg0 : g ≠ 0 := fun h0 => by
      have hhi0 : N ^ 2 + r = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      have hNsq : 0 < N ^ 2 := pow_pos hN 2
      linarith
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hg0) with h1 | hlt
    · exact absurd h1.symm hne
    · exact hlt
  set p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpm : p ∣ N ^ 2 - r := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpp : p ∣ N ^ 2 + r := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpm
    rcases hodd with ⟨k, hk⟩
    rcases hpm with ⟨m, hm⟩
    have heq : 2 * k + 1 = 2 * m := hk.symm.trans hm
    have hmod := congrArg (· % 2) heq
    simp at hmod
  have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
    hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hsum_dvd : p ∣ 2 * N ^ 2 := by
    have hadd : (N ^ 2 - r) + (N ^ 2 + r) = 2 * N ^ 2 :=
      (bilateral_cayley_lock1_pythagorean_and_mirror hr).1
    rw [← hadd]; exact dvd_add hpm hpp
  have hp_N2 : p ∣ N ^ 2 := (hcop2p.symm).dvd_of_dvd_mul_left hsum_dvd
  have hp_N : p ∣ N := hp.dvd_of_dvd_pow hp_N2
  have hp_2r : p ∣ 2 * r := by
    have hsub : (N ^ 2 + r) - (N ^ 2 - r) = 2 * r := by
      have h1 : 2 * r + (N ^ 2 - r) = N ^ 2 + r := by
        have := Nat.sub_add_cancel hr; linarith
      exact Nat.sub_eq_of_eq_add h1.symm
    rw [← hsub]; exact Nat.dvd_sub hpp hpm
  have hp_r : p ∣ r := (hcop2p.symm).dvd_of_dvd_mul_left hp_2r
  have hp_1 : p ∣ 1 := by
    rw [← hcop_rN.gcd_eq_one]
    exact Nat.dvd_gcd hp_r hp_N
  exact hp.not_dvd_one hp_1

/-- **Bilateral Legendre / Oppermann Cross-Arm `#052` Zero-Crosstalk Shield:**
For every odd irreducible `#150` target `y = ±r/N`, no prime owner `q` can own BOTH `N² - r` and `N² + r`! -/
theorem bilateral_legendre_crossArm_tdm_lpf_zero_crosstalk {N r q : ℕ}
    (hN : 0 < N) (hr : r ≤ N ^ 2)
    (hg : (euclideanFractionSigExec ⟨(r : ℤ), N, hN⟩).scaleGcd = 1)
    (hodd : Odd (N ^ 2 - r)) :
    chiLPF (N ^ 2 - r) q * chiLPF (N ^ 2 + r) q = 0 := by
  have hcop := bilateral_coprime_of_ef_scaleGcd_one_and_odd hN hr hg hodd
  unfold chiLPF
  by_cases h1 : 2 ≤ N ^ 2 - r ∧ (N ^ 2 - r).minFac = q
  · by_cases h2 : 2 ≤ N ^ 2 + r ∧ (N ^ 2 + r).minFac = q
    · exfalso
      have hq_pr : q.Prime := by
        rw [← h1.2]; exact Nat.minFac_prime (by linarith [h1.1])
      have hqm : q ∣ N ^ 2 - r := h1.2 ▸ Nat.minFac_dvd (N ^ 2 - r)
      have hqp : q ∣ N ^ 2 + r := h2.2 ▸ Nat.minFac_dvd (N ^ 2 + r)
      have hq1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hqp
      exact hq_pr.not_dvd_one hq1
    · simp [h1, h2]
  · simp [h1]

/-- **Cayley Residual Lock 3 — Full `#150` `scaleGcd = 1` Irreducibility on BOTH Cayley Coordinates:**
Whenever `scaleGcd(r/N) = 1` and `Odd (N² - r)`, BOTH `cos θ = (N⁴ - r²)/(N⁴ + r²)` and
`sin θ = (2N²r)/(N⁴ + r²)` are automatically in lowest terms (ZERO `#150` scale collapse!). -/
theorem bilateral_cayley_lock3_cos_sin_irreducible {N r : ℕ}
    (hN : 0 < N) (hr : r ≤ N ^ 2)
    (hg : (euclideanFractionSigExec ⟨(r : ℤ), N, hN⟩).scaleGcd = 1)
    (hodd : Odd (N ^ 2 - r)) :
    Nat.Coprime (N ^ 4 - r ^ 2) (N ^ 4 + r ^ 2) ∧
    Nat.Coprime (2 * N ^ 2 * r) (N ^ 4 + r ^ 2) := by
  have hcop_rN : Nat.Coprime r N := (ef_scaleGcd_eq_one_iff_coprime hN).mp hg
  have hr4 : r ^ 2 ≤ N ^ 4 := by
    have := Nat.mul_le_mul hr hr
    simpa [pow_two, show N ^ 4 = N ^ 2 * N ^ 2 by ring] using this
  have hodd_sum : Odd (N ^ 4 + r ^ 2) := by
    have hpar : Odd (N ^ 2 + r) := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨k + r, ?_⟩
      have := Nat.sub_add_cancel hr; linarith
    have hprod_odd : Odd ((N ^ 2 - r) * (N ^ 2 + r)) := hodd.mul hpar
    rw [(bilateral_cayley_lock1_pythagorean_and_mirror hr).2.1] at hprod_odd
    rcases hprod_odd with ⟨k, hk⟩
    refine ⟨k + r ^ 2, ?_⟩
    have := Nat.sub_add_cancel hr4; linarith
  have hno_prime_div : ∀ p : ℕ, p.Prime → p ∣ N ^ 4 + r ^ 2 → p ≠ 2 ∧ (p ∣ N ↔ p ∣ r) := by
    intro p hp hpd
    have hne2 : p ≠ 2 := by
      intro h2; rw [h2] at hpd
      rcases hodd_sum with ⟨k, hk⟩; rcases hpd with ⟨m, hm⟩
      have hmod := congrArg (· % 2) (hk.symm.trans hm); simp at hmod
    refine ⟨hne2, ⟨fun hpN => ?_, fun hpr => ?_⟩⟩
    · have hpN4 : p ∣ N ^ 4 := dvd_pow hpN (by norm_num)
      have hpr2 : p ∣ r ^ 2 := (Nat.dvd_add_right hpN4).mp hpd
      exact hp.dvd_of_dvd_pow hpr2
    · have hpr2 : p ∣ r ^ 2 := dvd_pow hpr (by norm_num)
      have hpN4 : p ∣ N ^ 4 := (Nat.dvd_add_left hpr2).mp hpd
      exact hp.dvd_of_dvd_pow hpN4
  have hsum_pos : 0 < N ^ 4 + r ^ 2 := Nat.add_pos_left (pow_pos hN 4) (r ^ 2)
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (N ^ 4 - r ^ 2) (N ^ 4 + r ^ 2)
    have hg_ge2 : 2 ≤ g := by
      have hg0 : g ≠ 0 := fun h0 => Nat.ne_of_gt hsum_pos (Nat.gcd_eq_zero_iff.mp h0).2
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hg0) with h1 | hlt
      · exact absurd h1.symm hne
      · exact hlt
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp1 : p ∣ N ^ 4 - r ^ 2 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ N ^ 4 + r ^ 2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    obtain ⟨hne2, hiff⟩ := hno_prime_div p hp hp2
    have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have hsum2 : (N ^ 4 - r ^ 2) + (N ^ 4 + r ^ 2) = 2 * N ^ 4 := by
      have := Nat.sub_add_cancel hr4; linarith
    have hpN4 : p ∣ N ^ 4 := (hcop2p.symm).dvd_of_dvd_mul_left (hsum2 ▸ dvd_add hp1 hp2)
    have hpN : p ∣ N := hp.dvd_of_dvd_pow hpN4
    have hpr : p ∣ r := hiff.mp hpN
    exact hp.not_dvd_one (hcop_rN.gcd_eq_one ▸ Nat.dvd_gcd hpr hpN)
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (2 * N ^ 2 * r) (N ^ 4 + r ^ 2)
    have hg_ge2 : 2 ≤ g := by
      have hg0 : g ≠ 0 := fun h0 => Nat.ne_of_gt hsum_pos (Nat.gcd_eq_zero_iff.mp h0).2
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hg0) with h1 | hlt
      · exact absurd h1.symm hne
      · exact hlt
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp1 : p ∣ 2 * N ^ 2 * r := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ N ^ 4 + r ^ 2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    obtain ⟨hne2, hiff⟩ := hno_prime_div p hp hp2
    have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have hpNr : p ∣ N ^ 2 * r := (hcop2p.symm).dvd_of_dvd_mul_left (by simpa [mul_assoc] using hp1)
    rcases hp.dvd_mul.mp hpNr with hpN2 | hpr
    · have hpN : p ∣ N := hp.dvd_of_dvd_pow hpN2
      exact hp.not_dvd_one (hcop_rN.gcd_eq_one ▸ Nat.dvd_gcd (hiff.mp hpN) hpN)
    · have hpN : p ∣ N := hiff.mpr hpr
      exact hp.not_dvd_one (hcop_rN.gcd_eq_one ▸ Nat.dvd_gcd hpr hpN)

/-- **Forbidden Lower-Side Squares & Exact Composite Defect Law:**
Any lower square offset `r = k²` (`1 ≤ k`, `k + 2 ≤ N`) forces `N² - k² = (N - k)(N + k)` composite;
and any composite `(N - a)(N + b)` satisfies `((N : ℤ) - a)((N : ℤ) + b) = N² - ((a - b)N + ab)`. -/
theorem bilateral_forbidden_lower_sq_and_composite_defect {N k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ N) :
    N ^ 2 - k ^ 2 = (N - k) * (N + k) ∧ ¬ (N ^ 2 - k ^ 2).Prime ∧
    ∀ a b : ℤ, ((N : ℤ) - a) * ((N : ℤ) + b) = (N : ℤ) ^ 2 - ((a - b) * (N : ℤ) + a * b) := by
  have hkN : k ≤ N := by linarith
  have hfac : N ^ 2 - k ^ 2 = (N - k) * (N + k) := by
    have hZ : ((N ^ 2 - k ^ 2 : ℕ) : ℤ) = ((N - k : ℕ) : ℤ) * ((N + k : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hkN 2), Nat.cast_sub hkN]; push_cast; ring
    exact_mod_cast hZ
  have hnotp : ¬ (N ^ 2 - k ^ 2).Prime := by
    rw [hfac]
    have hgt1 : 2 ≤ N - k := Nat.le_sub_of_add_le (by linarith)
    exact Nat.not_prime_mul (by linarith) (by linarith)
  exact ⟨hfac, hnotp, fun a b => by ring⟩

-- ============================================================================
-- Section 3: Bilateral Conservation Receivers & 2-Ray Bonferroni Lag Bridge
-- ============================================================================

/-- Pointwise Level-1 score `2 - 2^(ω(x)-1) - Q_pow(x)` for a single `b`-rough integer `x ≥ 2`. -/
def armLinScoreNat (x : ℕ) : ℤ :=
  if 2 ≤ x then
    2 - (2 ^ (x.primeFactors.card - 1) : ℤ) -
      (if x.primeFactors.card = 1 ∧ ¬ x.Prime then 1 else 0)
  else 0

/-- **Universal Single-Arm & Bilateral Pointwise Soundness (`0` Composite Overpays):**
  1. Single-arm: `armLinScoreNat x ≤ if x.Prime then 1 else 0` (exact `= 1 - 2·I(ω=3)` when `ω ≤ 3`!).
  2. Bilateral Either-Arm: `armLinScoreNat xm + armLinScoreNat xp ≤ I(xm.Prime) + I(xp.Prime)`.
  3. Simultaneous Goldbach `2N²` Join: `armLinScoreNat xm + armLinScoreNat xp - 1 ≤ I(xm.Prime ∧ xp.Prime)`. -/
theorem bilateral_level1_pointwise_soundness (xm xp : ℕ) :
    (armLinScoreNat xm ≤ if xm.Prime then 1 else 0) ∧
    (armLinScoreNat xm + armLinScoreNat xp ≤
      (if xm.Prime then (1 : ℤ) else 0) + (if xp.Prime then 1 else 0)) ∧
    (armLinScoreNat xm + armLinScoreNat xp - 1 ≤
      if xm.Prime ∧ xp.Prime then (1 : ℤ) else 0) := by
  have hsingle : ∀ x : ℕ, armLinScoreNat x ≤ if x.Prime then 1 else 0 := by
    intro x
    unfold armLinScoreNat
    by_cases hx : 2 ≤ x
    · simp only [hx, ↓reduceIte]
      by_cases hp : x.Prime
      · simp only [hp, not_true_eq_false, and_false, ↓reduceIte, hp.primeFactors,
          Finset.card_singleton, Nat.sub_self, pow_zero, sub_zero]
        norm_num
      · simp only [hp, ↓reduceIte]
        by_cases h1 : x.primeFactors.card = 1
        · simp only [h1, not_false_eq_true, and_self, ↓reduceIte, Nat.sub_self, pow_zero]
          norm_num
        · simp only [h1, false_and, ↓reduceIte, sub_zero]
          have hpos : 0 < x.primeFactors.card := Finset.card_pos.mpr
            ⟨x.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd x, by linarith⟩⟩
          have hge2 : 2 ≤ x.primeFactors.card := by
            rcases Nat.eq_or_lt_of_le hpos with h | hlt
            · exact absurd h.symm h1
            · exact hlt
          have hpow2 : 2 ≤ 2 ^ (x.primeFactors.card - 1) := by
            have hsub : 1 ≤ x.primeFactors.card - 1 := Nat.le_sub_of_add_le (by linarith)
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ (x.primeFactors.card - 1) := Nat.pow_le_pow_right (by norm_num) hsub
          have hpowZ : (2 : ℤ) ≤ (2 ^ (x.primeFactors.card - 1) : ℤ) := by exact_mod_cast hpow2
          linarith
    · simp only [hx, ↓reduceIte]
      have hnp : ¬ x.Prime := fun hp => hx hp.two_le
      simp [hnp]
  have hm := hsingle xm
  have hp := hsingle xp
  refine ⟨hm, by linarith, ?_⟩
  by_cases h1 : xm.Prime <;> by_cases h2 : xp.Prime <;> simp [h1, h2] at hm hp ⊢ <;> linarith

/-- **Exact Fourth-Root Arm Conservation (`ω(x) ≤ 3`):**
For every `x ≥ 2` with `x.primeFactors.card ≤ 3`, `armLinScoreNat x = I(x.Prime) - 2 · I(ω(x) = 3)`! -/
theorem armLinScoreNat_fourth_root_exact {x : ℕ} (hx : 2 ≤ x) (hw : x.primeFactors.card ≤ 3) :
    armLinScoreNat x = (if x.Prime then (1 : ℤ) else 0) -
      2 * (if x.primeFactors.card = 3 then (1 : ℤ) else 0) := by
  have hpos : 1 ≤ x.primeFactors.card := Finset.card_pos.mpr
    ⟨x.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd x, by linarith⟩⟩
  unfold armLinScoreNat
  simp only [hx, ↓reduceIte]
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
  · have h1' : x.primeFactors.card = 1 := h1.symm
    rw [h1']
    by_cases hp : x.Prime <;> simp [hp]
  · rcases Nat.eq_or_lt_of_le hgt1 with h2 | hgt2
    · have h2' : x.primeFactors.card = 2 := h2.symm
      have hnp : ¬ x.Prime := fun hp => by rw [hp.primeFactors, Finset.card_singleton] at h2'; linarith
      rw [h2']; simp [hnp]
    · have h3 : x.primeFactors.card = 3 := le_antisymm hw hgt2
      have hnp : ¬ x.Prime := fun hp => by rw [hp.primeFactors, Finset.card_singleton] at h3; linarith
      rw [h3]; simp [hnp]

/-- **Bilateral Prime-Strike Subset on Odd Offsets `U` Around `N²`:**
`r ∈ U` is struck by `q` iff `q ∣ (N² - r)` or `q ∣ (N² + r)`. -/
def bilateralStrikeSet (U : Finset ℕ) (N q : ℕ) : Finset ℕ :=
  U.filter fun r => q ∣ (N ^ 2 - r) ∨ q ∣ (N ^ 2 + r)

/-- **Bilateral 2-Ray Bonferroni Upper Bound & `v3.71-GUARD-LEG-01` Saturation Bypass:**
Applies `LPFPairInventoryMomentRatioBridge.twoRay_bonferroni_card_sdiff_biUnion_le` to bilateral
offsets `U` around `N²` using ONLY single primes `qs i` and pairwise intersections `(qs i, qs j)`. -/
theorem bilateral_twoRay_bonferroni_le {k : ℕ} (U : Finset ℕ) (N : ℕ) (qs : Fin k → ℕ) :
    ((U \ Finset.univ.biUnion (fun i => bilateralStrikeSet U N (qs i))).card : ℤ) ≤
      (U.card : ℤ) -
      (∑ i : Fin k, ((U ∩ bilateralStrikeSet U N (qs i)).card : ℤ)) +
      (∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
        ((U ∩ bilateralStrikeSet U N (qs pq.1) ∩ bilateralStrikeSet U N (qs pq.2)).card : ℤ)) :=
  twoRay_bonferroni_card_sdiff_biUnion_le U (fun i => bilateralStrikeSet U N (qs i))

/-- **Bilateral Saturation Witness (`v3.71-GUARD-LEG-01`):** on any short lag progression `L_prog < W`
with `L_prog ≤ surv`, the phase-blind periodic bound collapses to `L_prog` identically. -/
theorem bilateral_phase_blind_saturation {L_prog W surv : ℕ}
    (hlt : L_prog < W) (hle : L_prog ≤ surv) :
    (L_prog / W) * surv + min (L_prog % W) surv = L_prog :=
  guard_leg371_phase_blind_product_saturation hlt hle

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
