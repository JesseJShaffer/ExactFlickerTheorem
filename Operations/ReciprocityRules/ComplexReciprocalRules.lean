module

public import Operations.ReciprocityRules.ReciprocityRules
public import Topologies.ComplexExtensionTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules

open ExactFlickerTheorem.Topologies.ComplexExtensionTopology

@[expose] public section

theorem conj_complexGridEmbed_normSq (t_wave r_slot : ℕ) :
    Complex.normSq (Topologies.ComplexExtensionTopology.complexGridEmbed t_wave r_slot) =
      (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2 := by
  have h := Topologies.ComplexExtensionTopology.complexGridEmbed_re_im t_wave r_slot
  rw [Complex.normSq_apply, h.1, h.2]
  ring

-- ============================================================================
-- MÖBIUS UNIT-CIRCLE INVERSION, k-ROOT TOWER & HILBERT-90 GRID BRIDGE (#085)
-- ============================================================================

/-- Möbius reciprocal involution `w(s) = (1 - s) / s`: maps `s ↔ 1 - s` to `w ↔ w⁻¹`
    and the Riemann critical line `Re(s) = 1/2` to the unit circle `|w| = 1`. -/
noncomputable def mobiusUnitInversion (s : ℂ) : ℂ :=
  (1 - s) / s

/-- Inverse Möbius map `s(w) = 1 / (1 + w)`. -/
noncomputable def mobiusUnitInversionInv (w : ℂ) : ℂ :=
  1 / (1 + w)

/-- Li / Astra unit-disk coordinate `u(s) = 1 - 1 / s = -mobiusUnitInversion s`,
    mapping `Re(s) > 1/2` to the open unit disk `|u| < 1` and `s = 1` to `u = 0`. -/
noncomputable def mobiusUnitDiskU (s : ℂ) : ℂ :=
  1 - 1 / s

/-- Hilbert-90 unit-circle quotient `h₉₀(t, r) = conj(t + i r) / (t + i r)` on `#015`'s 5iBER grid. -/
noncomputable def hilbert90GridUnit (t_wave r_slot : ℕ) : ℂ :=
  starRingEnd ℂ (complexGridEmbed t_wave r_slot) / complexGridEmbed t_wave r_slot

/-- Universal `k`-root tower lift `w_k(t, r) = (k - 1) + k · h₉₀(t, r)` onto circle `|w - (k - 1)| = k`. -/
noncomputable def kRootTowerGridLift (k t_wave r_slot : ℕ) : ℂ :=
  ((k : ℂ) - 1) + (k : ℂ) * hilbert90GridUnit t_wave r_slot

/-- **Layer 1 (`#085`):** Exact Möbius inversion and functional reflection `w(s) · w(1 - s) = 1`. -/
theorem mobiusUnitInversion_inv_and_reflection {s w : ℂ} :
    (s ≠ 0 → mobiusUnitInversionInv (mobiusUnitInversion s) = s) ∧
    (1 + w ≠ 0 → mobiusUnitInversion (mobiusUnitInversionInv w) = w) ∧
    (s ≠ 0 → s ≠ 1 → mobiusUnitInversion s * mobiusUnitInversion (1 - s) = 1) := by
  refine ⟨fun hs => ?_, fun hw => ?_, fun hs hs1 => ?_⟩
  · unfold mobiusUnitInversionInv mobiusUnitInversion
    field_simp [hs]; ring
  · unfold mobiusUnitInversion mobiusUnitInversionInv
    field_simp [hw]; ring
  · unfold mobiusUnitInversion
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp [hs, h1s]; ring

/-- **Layer 1b (`#085` → Stage 10 Absorber Bridge):**
    Exact coordinate match `u(s) = -w(s)`, absorber parabola `s(1 - s) = -u / (1 - u)^2`,
    and `1/4 - A(u) = ((1 + u) / (2(1 - u)))^2`. -/
theorem mobiusUnitDiskU_neg_and_absorber_eq {s u : ℂ} :
    (s ≠ 0 → mobiusUnitDiskU s = -mobiusUnitInversion s) ∧
    (u ≠ 1 → (1 / (1 - u)) * (1 - 1 / (1 - u)) = -u / (1 - u) ^ 2) ∧
    (u ≠ 1 → (1 / 4 : ℂ) - (-u / (1 - u) ^ 2) = ((1 + u) / (2 * (1 - u))) ^ 2) := by
  refine ⟨fun hs => ?_, fun hu => ?_, fun hu => ?_⟩
  · unfold mobiusUnitDiskU mobiusUnitInversion
    field_simp [hs]; ring
  · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    field_simp [h1u]; ring
  · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    field_simp [h1u]; ring

/-- **Layer 2a (`#085`):** Exact universal `k`-root circle norm-squared defect identity:
    `normSq(w(s) - (k - 1)) - k^2 = (1 - 2 k Re(s)) / normSq(s)` for every `k : ℝ` and `s ≠ 0`. -/
theorem mobiusUnitInversion_kRoot_normSq_sub (k : ℝ) {s : ℂ} (hs : s ≠ 0) :
    Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) - k ^ 2 =
      (1 - 2 * k * s.re) / Complex.normSq s := by
  have hsub : mobiusUnitInversion s - ((k : ℂ) - 1) = (1 - (k : ℂ) * s) / s := by
    unfold mobiusUnitInversion; field_simp [hs]; ring
  have hns_pos : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  rw [hsub, map_div₀]
  have hnum : Complex.normSq (1 - (k : ℂ) * s) =
      1 - 2 * k * s.re + k ^ 2 * Complex.normSq s := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  rw [hnum]
  field_simp [hns_pos]
  ring

/-- **Layer 2b (`#085`):** Exact `k`-root circle equivalence and universal Hilbert-90 collapse
    `(w(s) - (k - 1)) / k = conj(s) / s` on `Re(s) = 1 / (2 k)`. -/
theorem mobiusUnitInversion_kRoot_circle_iff_and_hilbert90 {k : ℝ} {s : ℂ}
    (hk : k ≠ 0) (hs : s ≠ 0) :
    (Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) = k ^ 2 ↔ s.re = 1 / (2 * k)) ∧
    (s.re = 1 / (2 * k) →
      (mobiusUnitInversion s - ((k : ℂ) - 1)) / (k : ℂ) = starRingEnd ℂ s / s) := by
  have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have hdef := mobiusUnitInversion_kRoot_normSq_sub k hs
  constructor
  · constructor
    · intro heq
      have h0 : (1 - 2 * k * s.re) / Complex.normSq s = 0 := by linarith
      have hnum0 : 1 - 2 * k * s.re = 0 := (div_eq_zero_iff.mp h0).resolve_right hns_pos.ne'
      have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
      field_simp [h2k]; linarith
    · intro hre
      have hnum0 : 1 - 2 * k * s.re = 0 := by rw [hre]; field_simp [hk]; ring
      rw [hnum0, zero_div] at hdef
      linarith
  · intro hre
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hconj : 1 - (k : ℂ) * s = (k : ℂ) * starRingEnd ℂ s := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
        rw [hre]; field_simp [hk]; ring
      · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, add_zero, zero_sub]
        ring
    have hsub : mobiusUnitInversion s - ((k : ℂ) - 1) = (1 - (k : ℂ) * s) / s := by
      unfold mobiusUnitInversion; field_simp [hs]; ring
    rw [hsub, hconj]
    field_simp [hkc, hs]

/-- **Layer 2c (`#085`):** Specialization `k = 1` — Riemann Critical Line `Re(s) = 1/2`
    is the unit circle `normSq(w) = normSq(u) = 1`, and `Re(s) > 1/2` is the open unit disk `< 1`. -/
theorem mobiusUnitInversion_criticalLine_iff_unitCircle {s : ℂ} (hs : s ≠ 0) :
    (Complex.normSq (mobiusUnitInversion s) = 1 ↔ s.re = 1 / 2) ∧
    (1 / 2 < s.re ↔ Complex.normSq (mobiusUnitInversion s) < 1) ∧
    (Complex.normSq (mobiusUnitDiskU s) = 1 ↔ s.re = 1 / 2) ∧
    (1 / 2 < s.re ↔ Complex.normSq (mobiusUnitDiskU s) < 1) := by
  have hdef := mobiusUnitInversion_kRoot_normSq_sub 1 hs
  simp only [Complex.ofReal_one, sub_self, sub_zero, one_pow, mul_one] at hdef
  have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have hu_ns : Complex.normSq (mobiusUnitDiskU s) = Complex.normSq (mobiusUnitInversion s) := by
    rw [(@mobiusUnitDiskU_neg_and_absorber_eq s 0).1 hs, Complex.normSq_neg]
  have hcrit : Complex.normSq (mobiusUnitInversion s) = 1 ↔ s.re = 1 / 2 := by
    have h := (mobiusUnitInversion_kRoot_circle_iff_and_hilbert90 one_ne_zero hs).1
    simpa only [Complex.ofReal_one, sub_self, sub_zero, one_pow, mul_one] using h
  have hdisk : 1 / 2 < s.re ↔ Complex.normSq (mobiusUnitInversion s) < 1 := by
    constructor
    · intro hgt
      have hneg : (1 - 2 * s.re) / Complex.normSq s < 0 :=
        div_neg_of_neg_of_pos (by linarith) hns_pos
      linarith
    · intro hlt
      have hneg : (1 - 2 * s.re) / Complex.normSq s < 0 := by linarith
      have hnum : 1 - 2 * s.re < 0 := (div_neg_iff.mp hneg).resolve_left (fun h => by linarith) |>.1
      linarith
  exact ⟨hcrit, hdisk, by rwa [hu_ns], by rwa [hu_ns]⟩

/-- **Layer 2d (`#085`):** Exact Critical Strip Crescent Image under `w(s) = (1 - s) / s`:
    `0 < Re(s) ↔ -1 < Re(w(s))` and `Re(s) < 1 ↔ 1/4 < normSq(w(s) + 1/2)`. -/
theorem mobiusUnitInversion_criticalStrip_crescent {s : ℂ} (hs : s ≠ 0) :
    (0 < s.re ↔ -1 < (mobiusUnitInversion s).re) ∧
    (s.re < 1 ↔ (1 / 4 : ℝ) < Complex.normSq (mobiusUnitInversion s + 1 / 2)) := by
  have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have hre_w : (mobiusUnitInversion s).re = s.re / Complex.normSq s - 1 := by
    have hsplit : mobiusUnitInversion s = 1 / s - 1 := by
      unfold mobiusUnitInversion; field_simp [hs]
    rw [hsplit, Complex.sub_re, Complex.one_re, one_div, Complex.inv_re]
  have hright : Complex.normSq (mobiusUnitInversion s + 1 / 2) - 1 / 4 =
      (1 - s.re) / Complex.normSq s := by
    have hrew : mobiusUnitInversion s + 1 / 2 = mobiusUnitInversion s - (((1 / 2 : ℝ) : ℂ) - 1) := by
      push_cast; ring
    have hdef := mobiusUnitInversion_kRoot_normSq_sub (1 / 2 : ℝ) hs
    rw [hrew]
    simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      show 2 * (1 / 2 : ℝ) * s.re = s.re by ring] using hdef
  constructor
  · rw [hre_w]
    constructor
    · intro hpos; have := div_pos hpos hns_pos; linarith
    · intro hgt
      have hpos : 0 < s.re / Complex.normSq s := by linarith
      exact (div_pos_iff.mp hpos).resolve_right (fun h => by linarith) |>.1
  · constructor
    · intro hlt
      have hpos : 0 < (1 - s.re) / Complex.normSq s := div_pos (by linarith) hns_pos
      linarith
    · intro hgt
      have hpos : 0 < (1 - s.re) / Complex.normSq s := by linarith
      have hnum : 0 < 1 - s.re := (div_pos_iff.mp hpos).resolve_right (fun h => by linarith) |>.1
      linarith

/-- **Layer 3a (`#085`):** Exact Hilbert-90 unit-circle lock and Secant–Ptolemy real/imaginary parts
    on `#015`'s `complexGridEmbed t_wave r_slot`. -/
theorem hilbert90GridUnit_normSq_and_secant_re_im {t_wave r_slot : ℕ} (ht : 1 ≤ t_wave) :
    Complex.normSq (hilbert90GridUnit t_wave r_slot) = 1 ∧
    (hilbert90GridUnit t_wave r_slot).re =
      ((t_wave : ℝ) ^ 2 - (r_slot : ℝ) ^ 2) / ((t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2) ∧
    (hilbert90GridUnit t_wave r_slot).im =
      -(2 * (t_wave : ℝ) * (r_slot : ℝ)) / ((t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2) := by
  set z := complexGridEmbed t_wave r_slot
  have hns : Complex.normSq z = (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2 :=
    conj_complexGridEmbed_normSq t_wave r_slot
  have ht_pos : (0 : ℝ) < (t_wave : ℝ) := by exact_mod_cast ht
  have hns_pos : 0 < Complex.normSq z := by rw [hns]; positivity
  have hz_ne : z ≠ 0 := Complex.normSq_pos.mp hns_pos
  have hre_im := complexGridEmbed_re_im t_wave r_slot
  refine ⟨?_, ?_, ?_⟩
  · unfold hilbert90GridUnit
    rw [map_div₀, Complex.normSq_conj, div_self hns_pos.ne']
  · unfold hilbert90GridUnit
    rw [Complex.div_re, Complex.conj_re, Complex.conj_im, hre_im.1, hre_im.2, hns]
    ring
  · unfold hilbert90GridUnit
    rw [Complex.div_im, Complex.conj_re, Complex.conj_im, hre_im.1, hre_im.2, hns]
    ring

/-- **Layer 3b (`#085`):** Exact `k`-Root Tower Grid Lift maps every 5iBER grid point `(t, r)`
    onto circle `|w - (k - 1)| = k` and lands via `s(w) = 1 / (1 + w)` directly on the
    `k`-th even-root vertical line `Re(s) = 1 / (2 k)` (the Riemann Critical Line at `k = 1`). -/
theorem kRootTowerGridLift_maps_to_evenRoot_line {k t_wave r_slot : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t_wave) :
    Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
    mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
      (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ))) := by
  have hh90 := hilbert90GridUnit_normSq_and_secant_re_im (r_slot := r_slot) ht
  have hsub : kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1) =
      (k : ℂ) * hilbert90GridUnit t_wave r_slot := by
    unfold kRootTowerGridLift; ring
  constructor
  · rw [hsub, map_mul, Complex.normSq_natCast, hh90.1, mul_one, sq]
  · set z := complexGridEmbed t_wave r_slot
    have ht_pos : (0 : ℝ) < (t_wave : ℝ) := by exact_mod_cast ht
    have hns_pos : 0 < Complex.normSq z := by
      rw [conj_complexGridEmbed_normSq]; positivity
    have hz_ne : z ≠ 0 := Complex.normSq_pos.mp hns_pos
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have ht_ne : (t_wave : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hsum_z : z + starRingEnd ℂ z = 2 * (t_wave : ℂ) := by
      have hz_re := (complexGridEmbed_re_im t_wave r_slot).1
      apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat,
          Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
        change (complexGridEmbed t_wave r_slot).re + (complexGridEmbed t_wave r_slot).re = 2 * (t_wave : ℝ)
        rw [hz_re]; ring
      · simp only [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.re_ofNat,
          Complex.natCast_im, Complex.im_ofNat, Complex.natCast_re, mul_zero, zero_mul,
          add_zero, add_neg_cancel]
    have h1w : 1 + kRootTowerGridLift k t_wave r_slot =
        (k : ℂ) * (2 * (t_wave : ℂ)) / z := by
      unfold kRootTowerGridLift hilbert90GridUnit
      have hrew : (1 : ℂ) + (((k : ℂ) - 1) + (k : ℂ) * (starRingEnd ℂ z / z)) =
          (k : ℂ) * (z + starRingEnd ℂ z) / z := by field_simp [hz_ne]; ring
      rw [hrew, hsum_z]
    unfold mobiusUnitInversionInv
    rw [h1w]
    have hz_def : z = (t_wave : ℂ) + Complex.I * (r_slot : ℂ) := rfl
    rw [hz_def]
    field_simp [hk_ne, ht_ne]

-- ============================================================================
-- `!0`-ANCHORED COMPLEX CIRCLE SWITCH & SIGNED HILBERT-90 GRID SWITCH (G7c)
-- ============================================================================

/-- `!0`-Totalized Negative-Square Circle Inversion `J_R(z) = -R^2 / z`:
    - At `z = 0` (`!0` origin), evaluates cleanly to `0` (`div_zero`), acting as a global involution.
    - Switches positive interior LPF factors `+d` (`0 < d ≤ R`) ↔ negative exterior GPF cofactors `-R^2 / d`.
    - Fixes the imaginary Negative-Square Absorber poles `z = ± i * R` (`z^2 = -R^2`). -/
noncomputable def bangZeroCircleSwitch (R : ℝ) (z : ℂ) : ℂ :=
  -((R : ℂ) ^ 2) / z

/-- Exact `!0` origin lock `J_R(0) = 0`. -/
theorem bangZeroCircleSwitch_zero (R : ℝ) :
    bangZeroCircleSwitch R 0 = 0 := by
  unfold bangZeroCircleSwitch
  exact div_zero _

/-- **Exact Global Involution Theorem (valid everywhere on `ℂ`, including `z = 0` at `!0`!):** -/
theorem bangZeroCircleSwitch_involutive {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    bangZeroCircleSwitch R (bangZeroCircleSwitch R z) = z := by
  unfold bangZeroCircleSwitch
  by_cases hz : z = 0
  · subst hz
    simp
  · have hR1 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    field_simp [hz, hR1]

/-- **Factor-Pair Positive ↔ Negative Ray Switch across Circle `|z| = √N`:**
    For `N = d * q` (`d, q > 0`), `bangZeroCircleSwitch (√N)` maps `+d ↦ -q` and `-q ↦ +d`. -/
theorem bangZeroCircleSwitch_swaps_lpf_and_neg_gpf {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    let R := Real.sqrt ((d * q : ℕ) : ℝ)
    bangZeroCircleSwitch R (d : ℂ) = -((q : ℕ) : ℂ) ∧
    bangZeroCircleSwitch R (-((q : ℕ) : ℂ)) = (d : ℂ) := by
  dsimp only
  set R := Real.sqrt ((d * q : ℕ) : ℝ)
  unfold bangZeroCircleSwitch
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hq_c : ((q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hR_sq : ((R : ℂ) ^ 2) = (d : ℂ) * (q : ℂ) := by
    have h_nn : (0 : ℝ) ≤ ((d * q : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_re : R ^ 2 = ((d * q : ℕ) : ℝ) := Real.sq_sqrt h_nn
    have h_c : ((R ^ 2 : ℝ) : ℂ) = (((d * q : ℕ) : ℝ) : ℂ) := congrArg Complex.ofReal h_re
    simpa [Complex.ofReal_pow, Nat.cast_mul] using h_c
  rw [hR_sq]
  constructor
  · field_simp [hd_c]
  · field_simp [hq_c]

/-- **P-ven Owner ↔ Negated-Cofactor Switch under `!0` Complex Circle Inversion (`G7b`):**
    For any composite `n ∈ V_d^{comp, +}` with first-owner `d = n.minFac` and cofactor `u = n / d`
    (`d * u = n`, `0 < d ≤ √n ≤ u`), `bangZeroCircleSwitch (√n)` maps `+d ↦ -u` and `-u ↦ +d`. -/
theorem bangZeroCircleSwitch_pven_owner_to_neg_cofactor {n d u : ℕ}
    (hd : 0 < d) (hu : 0 < u) (h_fac : d * u = n) :
    let R := Real.sqrt (n : ℝ)
    bangZeroCircleSwitch R (d : ℂ) = -((u : ℕ) : ℂ) ∧
    bangZeroCircleSwitch R (-((u : ℕ) : ℂ)) = (d : ℂ) := by
  rw [← h_fac]
  exact bangZeroCircleSwitch_swaps_lpf_and_neg_gpf hd hu

/-- **Fixed-Point Theorem:** Non-zero fixed points of `bangZeroCircleSwitch R` are exclusively
    the Negative-Square Absorber poles `z^2 = -R^2` (`z = ± i * R` on the circle `|z| = |R|`). -/
theorem bangZeroCircleSwitch_fixed_iff_neg_sq_absorber {R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    bangZeroCircleSwitch R z = z ↔ z ^ 2 = -((R : ℂ) ^ 2) := by
  unfold bangZeroCircleSwitch
  constructor
  · intro h
    have hmul := congrArg (fun w => w * z) h
    rw [div_mul_cancel₀ _ hz] at hmul
    linear_combination -hmul
  · intro h
    rw [div_eq_iff hz]
    linear_combination -h

/-- **Unit-Circle Action (`R = 1`):** `J_1` swaps `+1 ↔ -1` and fixes the imaginary absorber poles `±i`. -/
theorem bangZeroCircleSwitch_unit_poles :
    bangZeroCircleSwitch 1 1 = -1 ∧
    bangZeroCircleSwitch 1 (-1) = 1 ∧
    bangZeroCircleSwitch 1 Complex.I = Complex.I ∧
    bangZeroCircleSwitch 1 (-Complex.I) = -Complex.I := by
  unfold bangZeroCircleSwitch
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]; norm_num
  · rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]; simp [Complex.I_mul_I]

/-- **Signed 4-Quadrant Hilbert-90 Grid Circle Switch (`(t, r) ∈ ℤ × ℤ`):**
    Extends `#085`'s `hilbert90GridUnit` across all 4 quadrants using `#015`'s `signedComplexGridEmbed`:
    - Maps `!0` origin `(0, 0) ↦ 0` (`!0` absorber).
    - Maps real wave axis `(t, 0)` (`t ≠ 0`) to `+1` and `!0` slot axis `(0, r)` (`r ≠ 0`) to `-1`.
    - Flips `(t, -r)` via unit-circle reciprocal inversion `h₉₀(t, -r) = (h₉₀(t, r))⁻¹`. -/
noncomputable def signedHilbert90GridSwitch (t r : ℤ) : ℂ :=
  starRingEnd ℂ (signedComplexGridEmbed t r) / signedComplexGridEmbed t r

theorem signedHilbert90GridSwitch_compat_nat (t r : ℕ) :
    signedHilbert90GridSwitch (t : ℤ) (r : ℤ) = hilbert90GridUnit t r := by
  unfold signedHilbert90GridSwitch hilbert90GridUnit
  rw [signedComplexGridEmbed_coe_nat]

theorem signedHilbert90GridSwitch_bangZero_axes_and_inv (t r : ℤ) :
    signedHilbert90GridSwitch 0 0 = 0 ∧
    (t ≠ 0 → signedHilbert90GridSwitch t 0 = 1) ∧
    (r ≠ 0 → signedHilbert90GridSwitch 0 r = -1) ∧
    ((t ≠ 0 ∨ r ≠ 0) → Complex.normSq (signedHilbert90GridSwitch t r) = 1) ∧
    signedHilbert90GridSwitch t (-r) = starRingEnd ℂ (signedHilbert90GridSwitch t r) ∧
    signedHilbert90GridSwitch t (-r) = (signedHilbert90GridSwitch t r)⁻¹ := by
  have hconj_neg : signedComplexGridEmbed t (-r) = starRingEnd ℂ (signedComplexGridEmbed t r) := by
    unfold signedComplexGridEmbed
    simp [Complex.conj_I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold signedHilbert90GridSwitch signedComplexGridEmbed; simp
  · intro ht
    unfold signedHilbert90GridSwitch signedComplexGridEmbed
    have htC : (t : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ht
    simp [htC]
  · intro hr
    unfold signedHilbert90GridSwitch signedComplexGridEmbed
    have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hIr : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hrC
    simp only [Int.cast_zero, zero_add, map_mul, Complex.conj_I, map_intCast]
    rw [div_eq_iff hIr]; ring
  · intro hne
    have hns : Complex.normSq (signedComplexGridEmbed t r) = (t : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
      have h := signedComplexGridEmbed_re_im t r
      rw [Complex.normSq_apply, h.1, h.2]; ring
    have hns_pos : 0 < Complex.normSq (signedComplexGridEmbed t r) := by
      rw [hns]
      rcases hne with ht | hr
      · have htR : (t : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ht
        nlinarith [sq_pos_of_ne_zero htR, sq_nonneg (r : ℝ)]
      · have hrR : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
        nlinarith [sq_pos_of_ne_zero hrR, sq_nonneg (t : ℝ)]
    unfold signedHilbert90GridSwitch
    rw [map_div₀, Complex.normSq_conj, div_self hns_pos.ne']
  · unfold signedHilbert90GridSwitch
    rw [hconj_neg, map_div₀, RingHomCompTriple.comp_apply]
  · unfold signedHilbert90GridSwitch
    rw [hconj_neg, inv_div]
    simp

end

#print axioms conj_complexGridEmbed_normSq
#print axioms mobiusUnitInversion_inv_and_reflection
#print axioms mobiusUnitDiskU_neg_and_absorber_eq
#print axioms mobiusUnitInversion_kRoot_normSq_sub
#print axioms mobiusUnitInversion_kRoot_circle_iff_and_hilbert90
#print axioms mobiusUnitInversion_criticalLine_iff_unitCircle
#print axioms mobiusUnitInversion_criticalStrip_crescent
#print axioms hilbert90GridUnit_normSq_and_secant_re_im
#print axioms kRootTowerGridLift_maps_to_evenRoot_line
#print axioms bangZeroCircleSwitch_zero
#print axioms bangZeroCircleSwitch_involutive
#print axioms bangZeroCircleSwitch_swaps_lpf_and_neg_gpf
#print axioms bangZeroCircleSwitch_pven_owner_to_neg_cofactor
#print axioms bangZeroCircleSwitch_fixed_iff_neg_sq_absorber
#print axioms bangZeroCircleSwitch_unit_poles
#print axioms signedHilbert90GridSwitch_compat_nat
#print axioms signedHilbert90GridSwitch_bangZero_axes_and_inv

end ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
