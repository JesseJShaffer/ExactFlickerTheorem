module

public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge

@[expose] public section

open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_spec)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
/-! # 2D Gaussian `FPSK` Row-Clock Carrier, `wOrth` Row-Shear & Swap Rejection (`LAW-4` Pure Discrete) -/
-- SECTION 1: 2D `FPSKRowClock` CARRIER & `wOrth` ROW-SHEAR LIFT
structure FPSKRowClock where
  row_step : ℕ
  period : ℕ
  slope : ℕ
  deriving DecidableEq, Repr

/-- Constructive `!0`-totalized `FPSKRowClock` from `d : GaussInt` via Bezout row-reduction. -/
def mkFPSKRowClock (d : GaussInt) : FPSKRowClock :=
  if d = 0 then ⟨0, 0, 0⟩
  else
    let g : ℕ := Int.gcd d.re d.im; let gZ : ℤ := (g : ℤ)
    let u : ℤ := d.re / gZ; let v : ℤ := d.im / gZ
    let q : ℕ := (u * u + v * v).toNat; let qZ : ℤ := (q : ℤ)
    ⟨g, g * q, ((u * Int.gcdA v qZ) % qZ).toNat⟩

/-- Row-gated 2D `wOrth` evaluator matching `FPSKRowClock.w_orth_at` (`-1` on inactive rows). -/
def fpskWOrth2D (clk : FPSKRowClock) (x y : ℕ) : ℤ :=
  if clk.row_step ∣ y then wOrth clk.period x (clk.slope * y) else -1

theorem mkFPSKRowClock_bangZero : mkFPSKRowClock 0 = ⟨0, 0, 0⟩ := by
  unfold mkFPSKRowClock; simp

private lemma nat_mod_eq_iff_dvd_sub {q a b : ℕ} (hq : 0 < q) :
    (q : ℤ) ∣ (a : ℤ) - (b : ℤ) ↔ a % q = b % q := by
  have ha := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod a q)
  have hb := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod b q); push_cast at ha hb
  have hdiff : (a : ℤ) - (b : ℤ) = (q : ℤ) * ((a / q : ℤ) - (b / q : ℤ)) + ((a % q : ℤ) - (b % q : ℤ)) := by linarith
  have hmod : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) ↔ (q : ℤ) ∣ (a % q : ℤ) - (b % q : ℤ) := by
    rw [hdiff]; exact ⟨fun ⟨k, hk⟩ => ⟨k - ((a / q : ℤ) - (b / q : ℤ)), by linarith⟩, fun ⟨k, hk⟩ => ⟨(a / q : ℤ) - (b / q : ℤ) + k, by linarith⟩⟩
  rw [hmod, ← Int.natCast_mod, ← Int.natCast_mod]
  have ha0 : (0 : ℤ) ≤ ((a % q : ℕ) : ℤ) := Int.natCast_nonneg _; have haq : ((a % q : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt a hq)
  have hb0 : (0 : ℤ) ≤ ((b % q : ℕ) : ℤ) := Int.natCast_nonneg _; have hbq : ((b % q : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt b hq)
  refine ⟨fun ⟨k, hk⟩ => Int.ofNat_inj.mp (by
      have hk0 : k = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Int.add_one_le_of_lt hlt; nlinarith
        · have := Int.add_one_le_of_lt hgt; nlinarith
      linarith [hk0 ▸ hk]),
    fun heq => by rw [heq, sub_self]; exact dvd_zero _⟩

private lemma mkFPSKRowClock_core {d : GaussInt} (hd : d ≠ 0) :
    let clk := mkFPSKRowClock d; let gZ : ℤ := (clk.row_step : ℤ); let u : ℤ := d.re / gZ; let v : ℤ := d.im / gZ
    let q : ℕ := clk.period / clk.row_step
    0 < clk.row_step ∧ 0 < clk.period ∧ clk.row_step ∣ clk.period ∧ 0 < q ∧ clk.slope < q ∧
    ((clk.period : ℤ) * gZ = gaussNormSq d) ∧ (gZ ∣ d.re ∧ gZ ∣ d.im ∧ gZ * u = d.re ∧ gZ * v = d.im ∧ Int.gcd u v = 1) ∧
    (d ∣ ⟨(clk.period : ℤ), 0⟩) ∧ (d ∣ ⟨(clk.slope : ℤ) * gZ, gZ⟩) ∧ (∀ m : ℕ, (m : ℤ) ∣ d.re → (m : ℤ) ∣ d.im → m ∣ clk.row_step) := by
  set g : ℕ := Int.gcd d.re d.im
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (by by_contra hnot; simp only [not_or, not_not] at hnot; exact hd (GaussInt.ext hnot.1 hnot.2))
  set gZ : ℤ := (g : ℤ); have hgZ_pos : 0 < gZ := Int.natCast_pos.mpr hg_pos
  have hu_eq : gZ * (d.re / gZ) = d.re := by have h := Int.mul_ediv_add_emod d.re gZ; rw [Int.emod_eq_zero_of_dvd (Int.gcd_dvd_left d.re d.im), add_zero] at h; exact h
  have hv_eq : gZ * (d.im / gZ) = d.im := by have h := Int.mul_ediv_add_emod d.im gZ; rw [Int.emod_eq_zero_of_dvd (Int.gcd_dvd_right d.re d.im), add_zero] at h; exact h
  set u : ℤ := d.re / gZ; set v : ℤ := d.im / gZ
  have hnorm_d : gaussNormSq d = gZ * gZ * (u * u + v * v) := by unfold gaussNormSq; rw [← hu_eq, ← hv_eq]; ring
  have hns_pos : 0 < gaussNormSq d := (gaussNormSq_pos_iff d).mpr hd; have huv_pos : 0 < u * u + v * v := by nlinarith
  set q : ℕ := (u * u + v * v).toNat; have hq_cast : (q : ℤ) = u * u + v * v := Int.toNat_of_nonneg huv_pos.le
  have hq_pos : 0 < q := Nat.cast_lt.mp (by rw [hq_cast]; exact huv_pos); set qZ : ℤ := (q : ℤ); have hqZ_pos : 0 < qZ := Int.natCast_pos.mpr hq_pos
  have hcop_uv : u * Int.gcdA d.re d.im + v * Int.gcdB d.re d.im = 1 := mul_left_cancel₀ (ne_of_gt hgZ_pos) (by
    calc gZ * (u * Int.gcdA d.re d.im + v * Int.gcdB d.re d.im) = (gZ * u) * Int.gcdA d.re d.im + (gZ * v) * Int.gcdB d.re d.im := by ring
      _ = gZ * 1 := by rw [hu_eq, hv_eq, ← Int.gcd_eq_gcd_ab d.re d.im, mul_one])
  set c_vq : ℕ := Int.gcd v qZ; have hc_dvd_v : (c_vq : ℤ) ∣ v := Int.gcd_dvd_left v qZ; have hc_dvd_q : (c_vq : ℤ) ∣ qZ := Int.gcd_dvd_right v qZ
  have hc_dvd_u2 : (c_vq : ℤ) ∣ u * u := by rcases hc_dvd_v with ⟨k1, hk1⟩; rcases hc_dvd_q with ⟨k2, hk2⟩; exact ⟨k2 - (c_vq : ℤ) * k1 * k1, by linear_combination (hq_cast.symm.trans hk2) - (v + (c_vq : ℤ) * k1) * hk1⟩
  have hc_dvd_1 : (c_vq : ℤ) ∣ 1 := by
    rcases hc_dvd_v with ⟨k1, hk1⟩; rcases hc_dvd_u2 with ⟨k3, hk3⟩; set A0 := Int.gcdA d.re d.im; set B0 := Int.gcdB d.re d.im
    have hsq1 : (u * A0 + v * B0) * (u * A0 + v * B0) = 1 := by rw [hcop_uv]; norm_num
    exact ⟨k3 * (A0 * A0) + k1 * (2 * u * A0 * B0 + v * B0 * B0), by linear_combination -hsq1 + (A0 * A0) * hk3 + (2 * u * A0 * B0 + v * B0 * B0) * hk1⟩
  have hc_eq1 : c_vq = 1 := le_antisymm (Int.ofNat_le.mp (Int.le_of_dvd one_pos hc_dvd_1)) (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hc_dvd_1; norm_num at hc_dvd_1)
  have hbez_vq : v * Int.gcdA v qZ + qZ * Int.gcdB v qZ = 1 := by have h := Int.gcd_eq_gcd_ab v qZ; change (c_vq : ℤ) = _ at h; rw [hc_eq1, Nat.cast_one] at h; exact h.symm
  set sZ : ℤ := (u * Int.gcdA v qZ) % qZ; have hs_cast : (sZ.toNat : ℤ) = sZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqZ_pos))
  have hs_lt : sZ.toNat < q := Int.ofNat_lt.mp (by rw [hs_cast]; exact Int.emod_lt_of_pos _ hqZ_pos)
  have hdiv_s : qZ ∣ u - sZ * v := by have hdm := Int.mul_ediv_add_emod (u * Int.gcdA v qZ) qZ; exact ⟨u * Int.gcdB v qZ + ((u * Int.gcdA v qZ) / qZ) * v, by linear_combination -u * hbez_vq - v * hdm⟩
  have hdiv_su : qZ ∣ sZ * u + v := by
    rcases hdiv_s with ⟨b0, hb0⟩; rcases (⟨sZ + v * b0, by linear_combination sZ * hq_cast.symm + v * hb0⟩ : qZ ∣ u * (sZ * u + v)) with ⟨ku, hku⟩
    rcases (⟨1 - u * b0, by linear_combination hq_cast.symm - u * hb0⟩ : qZ ∣ v * (sZ * u + v)) with ⟨kv, hkv⟩
    exact ⟨Int.gcdA d.re d.im * ku + Int.gcdB d.re d.im * kv, by calc sZ * u + v = (u * Int.gcdA d.re d.im + v * Int.gcdB d.re d.im) * (sZ * u + v) := by rw [hcop_uv, one_mul]
      _ = qZ * (Int.gcdA d.re d.im * ku + Int.gcdB d.re d.im * kv) := by linear_combination Int.gcdA d.re d.im * hku + Int.gcdB d.re d.im * hkv⟩
  have hd_per : d ∣ ⟨((g * q : ℕ) : ℤ), 0⟩ := ⟨⟨u, -v⟩, GaussInt.ext
    (by change _ = d.re * u - d.im * -v; have hmul : (⟨((g * q : ℕ) : ℤ), 0⟩ : GaussInt).re = gZ * qZ := by simp [Nat.cast_mul]; rfl
        rw [hmul, hq_cast, ← hu_eq, ← hv_eq]; ring)
    (by simp only [gauss_mul_im]; rw [← hu_eq, ← hv_eq]; ring)⟩
  have hd_hit : d ∣ ⟨(sZ.toNat : ℤ) * gZ, gZ⟩ := by
    rcases hdiv_su with ⟨a0, ha0⟩; rcases hdiv_s with ⟨b0, hb0⟩; refine ⟨⟨a0, b0⟩, ?_⟩
    have hre : u * a0 - v * b0 = sZ := mul_left_cancel₀ (ne_of_gt hqZ_pos) (by linear_combination -u * ha0 + v * hb0 - sZ * hq_cast)
    have him : u * b0 + v * a0 = 1 := mul_left_cancel₀ (ne_of_gt hqZ_pos) (by linear_combination -u * hb0 - v * ha0 - hq_cast)
    exact GaussInt.ext (by simp only [gauss_mul_re, ← hu_eq, ← hv_eq, hs_cast]; linear_combination -gZ * hre)
      (by simp only [gauss_mul_im, ← hu_eq, ← hv_eq]; linear_combination -gZ * him)
  have hgcd_uv : Int.gcd u v = 1 := by
    set cuv := Int.gcd u v; have hc1 : (cuv : ℤ) ∣ 1 := hcop_uv ▸ dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left u v) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right u v) _)
    exact le_antisymm (Int.ofNat_le.mp (Int.le_of_dvd one_pos hc1)) (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hc1; norm_num at hc1)
  have hclk : mkFPSKRowClock d = ⟨g, g * q, sZ.toNat⟩ := by unfold mkFPSKRowClock; rw [ite_eq_right hd]
  rw [hclk]; dsimp only; have hdiv_g : (g * q) / g = q := Nat.mul_div_cancel_left q hg_pos
  exact ⟨hg_pos, Nat.mul_pos hg_pos hq_pos, ⟨q, rfl⟩, by rw [hdiv_g]; exact hq_pos, by rw [hdiv_g]; exact hs_lt,
    by push_cast; rw [hnorm_d, ← hq_cast]; ring, ⟨Int.gcd_dvd_left d.re d.im, Int.gcd_dvd_right d.re d.im, hu_eq, hv_eq, hgcd_uv⟩,
    hd_per, hd_hit, fun m hm1 hm2 => Int.ofNat_dvd.mp (by rw [Int.gcd_eq_gcd_ab d.re d.im]; exact dvd_add (dvd_mul_of_dvd_left hm1 _) (dvd_mul_of_dvd_left hm2 _))⟩

/-- Fundamental `FPSKRowClock` parameter identity `period * row_step = gaussNormSq d`,
    minimal horizontal period on `y = 0`, and row-`row_step` phase hit. -/
theorem fpskRowClock_spec {d : GaussInt} (hd : d ≠ 0) :
    let clk := mkFPSKRowClock d
    0 < clk.row_step ∧ 0 < clk.period ∧ clk.row_step ∣ clk.period ∧ clk.slope < clk.period / clk.row_step ∧
    ((clk.period : ℤ) * (clk.row_step : ℤ) = gaussNormSq d) ∧ ((clk.row_step : ℤ) ∣ d.re ∧ (clk.row_step : ℤ) ∣ d.im) ∧
    bPulseGauss d ⟨(clk.period : ℤ), 0⟩ = 1 ∧ (∀ x : ℕ, 0 < x → x < clk.period → bPulseGauss d ⟨(x : ℤ), 0⟩ = 0) ∧
    bPulseGauss d ⟨(clk.slope : ℤ) * (clk.row_step : ℤ), (clk.row_step : ℤ)⟩ = 1 := by
  have hc := mkFPSKRowClock_core hd; dsimp only at hc ⊢; set clk := mkFPSKRowClock d
  obtain ⟨hg_pos, hp_pos, hdiv, _, hsl, hnorm, ⟨hgre, hgim, hu, hv, hgcd⟩, hper, hhit, _⟩ := hc
  have hd_axis : ∀ m : ℤ, d ∣ ⟨m, 0⟩ → (clk.period : ℤ) ∣ m := fun m ⟨k, hk⟩ => by
    have hgZ_pos : (0 : ℤ) < (clk.row_step : ℤ) := Int.natCast_pos.mpr hg_pos
    have hre := congrArg GaussInt.re hk; have him := congrArg GaussInt.im hk; simp only [gauss_mul_re, gauss_mul_im] at hre him
    set gZ := (clk.row_step : ℤ); set u := d.re / gZ; set v := d.im / gZ
    have hqm : u * k.im + v * k.re = 0 := mul_left_cancel₀ (ne_of_gt hgZ_pos) (by calc gZ * (u * k.im + v * k.re) = (gZ * u) * k.im + (gZ * v) * k.re := by ring
      _ = gZ * 0 := by rw [hu, hv, ← him, mul_zero])
    have hcop : u * Int.gcdA u v + v * Int.gcdB u v = 1 := by have h := Int.gcd_eq_gcd_ab u v; rw [hgcd, Nat.cast_one] at h; exact h.symm
    set t := Int.gcdA u v * k.re - Int.gcdB u v * k.im
    have hkr : k.re = u * t := by dsimp only [t]; linear_combination -k.re * hcop + Int.gcdB u v * hqm
    have hki : k.im = -v * t := by dsimp only [t]; linear_combination -k.im * hcop + Int.gcdA u v * hqm
    have hper_eq : (clk.period : ℤ) = gZ * (u * u + v * v) := mul_left_cancel₀ (ne_of_gt hgZ_pos) (by
      calc gZ * (clk.period : ℤ) = (clk.period : ℤ) * (clk.row_step : ℤ) := mul_comm _ _
        _ = gaussNormSq d := hnorm
        _ = gZ * (gZ * (u * u + v * v)) := by unfold gaussNormSq; rw [← hu, ← hv]; ring)
    exact ⟨t, by rw [hper_eq, hre, ← hu, ← hv, hkr, hki]; ring⟩
  refine ⟨hg_pos, hp_pos, hdiv, hsl, hnorm, ⟨hgre, hgim⟩, (bPulseGauss_eq_one_iff_dvd hd).mpr hper, fun x hx0 hxlt => ?_, (bPulseGauss_eq_one_iff_dvd hd).mpr hhit⟩
  rw [bPulseGauss_eq_zero_iff_not_dvd hd]; intro hdvd; linarith [Nat.le_of_dvd hx0 (Int.ofNat_dvd.mp (hd_axis (x : ℤ) hdvd))]

/-- Exact 2D `bPulseGauss` characterization via `FPSKRowClock` (`0` on inactive rows,
    `(period : ℤ) ∣ x - slope * y` on active rows, and horizontal period invariance). -/
theorem fpskRowClock_bPulseGauss_iff {d : GaussInt} (hd : d ≠ 0) (x y : ℤ) :
    let clk := mkFPSKRowClock d
    (¬ ((clk.row_step : ℤ) ∣ y) → bPulseGauss d ⟨x, y⟩ = 0) ∧
    ((clk.row_step : ℤ) ∣ y → (bPulseGauss d ⟨x, y⟩ = 1 ↔ (clk.period : ℤ) ∣ x - (clk.slope : ℤ) * y)) ∧
    (∀ s : ℤ, bPulseGauss d ⟨x + s * (clk.period : ℤ), y⟩ = bPulseGauss d ⟨x, y⟩) := by
  have hc := mkFPSKRowClock_core hd; have hspec := fpskRowClock_spec hd; dsimp only at hc hspec ⊢; set clk := mkFPSKRowClock d
  obtain ⟨_, hp_pos, _, _, _, _, ⟨hgre, hgim, _, _, _⟩, hper, hhit, _⟩ := hc; have hmin_per := hspec.2.2.2.2.2.2.2.1
  have hd_axis_iff : ∀ m : ℤ, d ∣ ⟨m, 0⟩ ↔ (clk.period : ℤ) ∣ m := fun m => ⟨fun ⟨k, hk⟩ => by
    set r := m % (clk.period : ℤ); have hpZ : (0 : ℤ) < (clk.period : ℤ) := Int.natCast_pos.mpr hp_pos
    have hr0 : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hpZ); have hr_lt : r < (clk.period : ℤ) := Int.emod_lt_of_pos m hpZ
    have hdm := Int.mul_ediv_add_emod m (clk.period : ℤ)
    have hd_r : d ∣ ⟨r, 0⟩ := by
      rcases hper with ⟨kp, hkp⟩; refine ⟨k - kp * ⟨m / (clk.period : ℤ), 0⟩, ?_⟩
      have hsub : (⟨r, 0⟩ : GaussInt) = ⟨m, 0⟩ - ⟨(clk.period : ℤ), 0⟩ * ⟨m / (clk.period : ℤ), 0⟩ := GaussInt.ext
        (by simp only [gauss_sub_re, gauss_mul_re, mul_zero, sub_zero]; dsimp only [r]; linarith)
        (by simp only [gauss_sub_im, gauss_mul_im, mul_zero, zero_mul, sub_zero, add_zero])
      rw [hsub, hk, hkp]; ring
    rcases eq_or_lt_of_le hr0 with h0 | hr_pos
    · exact Int.dvd_of_emod_eq_zero h0.symm
    · exfalso; have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have h0_bp := hmin_per r.toNat (Int.ofNat_lt.mp (hr_cast ▸ hr_pos)) (Int.ofNat_lt.mp (hr_cast ▸ hr_lt))
      rw [hr_cast, (bPulseGauss_eq_one_iff_dvd hd).mpr hd_r] at h0_bp; norm_num at h0_bp,
    fun ⟨t, htm⟩ => dvd_trans hper ⟨⟨t, 0⟩, by ext <;> simp [htm]⟩⟩
  refine ⟨fun hnd => ?_, fun hact => ?_, fun s => ?_⟩
  · rw [bPulseGauss_eq_zero_iff_not_dvd hd]; rintro ⟨k, hk⟩; have him : y = d.re * k.im + d.im * k.re := congrArg GaussInt.im hk
    rcases hgre with ⟨ur, hur⟩; rcases hgim with ⟨ui, hui⟩; exact hnd ⟨ur * k.im + ui * k.re, by rw [him, hur, hui]; ring⟩
  · rcases hact with ⟨y', rfl⟩; rw [bPulseGauss_eq_one_iff_dvd hd, ← hd_axis_iff]
    have hshift : (⟨x, (clk.row_step : ℤ) * y'⟩ : GaussInt) - ⟨y', 0⟩ * ⟨(clk.slope : ℤ) * (clk.row_step : ℤ), (clk.row_step : ℤ)⟩ = ⟨x - (clk.slope : ℤ) * ((clk.row_step : ℤ) * y'), 0⟩ := by ext <;> simp only [gauss_sub_re, gauss_sub_im, gauss_mul_re, gauss_mul_im, zero_mul, sub_zero, add_zero] <;> ring
    exact ⟨fun hdx => by rw [← hshift]; exact dvd_sub hdx (dvd_mul_of_dvd_right hhit _), fun hd0 => by
      have hsum : (⟨x, (clk.row_step : ℤ) * y'⟩ : GaussInt) = ⟨x - (clk.slope : ℤ) * ((clk.row_step : ℤ) * y'), 0⟩ + ⟨y', 0⟩ * ⟨(clk.slope : ℤ) * (clk.row_step : ℤ), (clk.row_step : ℤ)⟩ := eq_add_of_sub_eq hshift
      rw [hsum]; exact dvd_add hd0 (dvd_mul_of_dvd_right hhit _)⟩
  · have heq : (⟨x + s * (clk.period : ℤ), y⟩ : GaussInt) = ⟨x, y⟩ + ⟨s, 0⟩ * ⟨(clk.period : ℤ), 0⟩ := by ext <;> simp only [gauss_add_re, gauss_add_im, gauss_mul_re, gauss_mul_im, zero_mul, sub_zero, add_zero]; ring
    have hd_iff : d ∣ ⟨x + s * (clk.period : ℤ), y⟩ ↔ d ∣ ⟨x, y⟩ := by rw [heq]; exact ⟨fun h => by simpa using dvd_sub h (dvd_mul_of_dvd_right hper ⟨s, 0⟩), fun h => dvd_add h (dvd_mul_of_dvd_right hper ⟨s, 0⟩)⟩
    rcases bPulseGauss_eq_zero_or_one hd (α := ⟨x, y⟩) with h0 | h1
    · rw [h0, bPulseGauss_eq_zero_iff_not_dvd hd, hd_iff]; exact (bPulseGauss_eq_zero_iff_not_dvd hd).mp h0
    · rw [h1, bPulseGauss_eq_one_iff_dvd hd, hd_iff]; exact (bPulseGauss_eq_one_iff_dvd hd).mp h1

/-- **2D `wOrth` Row-Shear Lift (`#053` × `#07`):** on any active row (`clk.row_step ∣ y`),
    `wOrth clk.period x (clk.slope * y) = (clk.period : ℤ) * bPulseGauss d ⟨x, y⟩ - 1`,
    paired with 2D horizontal period invariance from `tdm_fdm_shear_covariance`. -/
theorem fpskRowClock_wOrth_row_shear {d : GaussInt} (hd : d ≠ 0) (x y s : ℕ) :
    let clk := mkFPSKRowClock d
    (clk.row_step ∣ y → wOrth clk.period x (clk.slope * y) = (clk.period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1) ∧
    (¬ (clk.row_step ∣ y) → bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ = 0 ∧ fpskWOrth2D clk x y = -1) ∧
    fpskWOrth2D clk x y = (clk.period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1 ∧
    ((x + s * clk.period) / clk.period = x / clk.period + s ∧ (x + s * clk.period) % clk.period = x % clk.period ∧
     wOrth clk.period (x + s * clk.period) (clk.slope * y) = wOrth clk.period x (clk.slope * y) ∧
     fpskWOrth2D clk (x + s * clk.period) y = fpskWOrth2D clk x y ∧
     bPulseGauss d ⟨((x + s * clk.period : ℕ) : ℤ), (y : ℤ)⟩ = bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩) := by
  have hp_pos : 0 < (mkFPSKRowClock d).period := (fpskRowClock_spec hd).2.1
  have hbp := fpskRowClock_bPulseGauss_iff hd (x : ℤ) (y : ℤ); set clk := mkFPSKRowClock d
  have hact : clk.row_step ∣ y → wOrth clk.period x (clk.slope * y) = (clk.period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1 := fun hy => by
    have hiff : bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ = 1 ↔ x % clk.period = (clk.slope * y) % clk.period := by
      rw [hbp.2.1 (Int.ofNat_dvd.mpr hy), ← nat_mod_eq_iff_dvd_sub hp_pos]; push_cast; rfl
    unfold wOrth; by_cases hmod : x % clk.period = (clk.slope * y) % clk.period
    · rw [ite_eq_left hmod, hiff.mpr hmod]; ring
    · rw [ite_eq_right hmod]; rcases bPulseGauss_eq_zero_or_one hd (α := ⟨(x : ℤ), (y : ℤ)⟩) with h0 | h1
      · rw [h0]; ring
      · exact False.elim (hmod (hiff.mp h1))
  have hinact : ¬ (clk.row_step ∣ y) → bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ = 0 ∧ fpskWOrth2D clk x y = -1 := fun hny =>
    ⟨hbp.1 (fun h => hny (Int.ofNat_dvd.mp h)), by unfold fpskWOrth2D; exact ite_eq_right hny⟩
  have h2d : fpskWOrth2D clk x y = (clk.period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1 := by
    by_cases hy : clk.row_step ∣ y
    · unfold fpskWOrth2D; rw [ite_eq_left hy]; exact hact hy
    · obtain ⟨h0, hw⟩ := hinact hy; rw [hw, h0]; ring
  have hcov := tdm_fdm_shear_covariance (q := clk.period) (X := x) (s := s) (r0 := clk.slope * y) hp_pos
  exact ⟨hact, hinact, h2d, hcov.1, hcov.2.1, hcov.2.2, by unfold fpskWOrth2D; rw [hcov.2.2], by push_cast; exact hbp.2.2 (s : ℤ)⟩

-- SECTION 2: SPLIT-PRIME CONJUGATE MIRROR LAW & NORM-5 HENSEL LADDERS
private lemma mkFPSKRowClock_eq_of_spec {d : GaussInt} (hd : d ≠ 0) {c : FPSKRowClock}
    (hc_pos : 0 < c.row_step ∧ 0 < c.period) (hc_div : c.row_step ∣ c.period) (hc_norm : (c.period : ℤ) * (c.row_step : ℤ) = gaussNormSq d)
    (hc_g : (c.row_step : ℤ) ∣ d.re ∧ (c.row_step : ℤ) ∣ d.im ∧ ∀ m : ℕ, (m : ℤ) ∣ d.re → (m : ℤ) ∣ d.im → m ∣ c.row_step)
    (hc_s : c.slope < c.period / c.row_step) (hc_hit : d ∣ ⟨(c.slope : ℤ) * (c.row_step : ℤ), (c.row_step : ℤ)⟩) : mkFPSKRowClock d = c := by
  have hs := fpskRowClock_spec hd; have hcore := mkFPSKRowClock_core hd; dsimp only at hs hcore; set mk := mkFPSKRowClock d
  have hg_eq : mk.row_step = c.row_step := Nat.le_antisymm (Nat.le_of_dvd hc_pos.1 (hc_g.2.2 mk.row_step hs.2.2.2.2.2.1.1 hs.2.2.2.2.2.1.2)) (Nat.le_of_dvd hs.1 (hcore.2.2.2.2.2.2.2.2.2 c.row_step hc_g.1 hc_g.2.1))
  have hp_eq : mk.period = c.period := Int.ofNat_inj.mp (mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hc_pos.1))
    (calc (mk.period : ℤ) * (c.row_step : ℤ) = (mk.period : ℤ) * (mk.row_step : ℤ) := by rw [hg_eq]
      _ = gaussNormSq d := hs.2.2.2.2.1
      _ = (c.period : ℤ) * (c.row_step : ℤ) := hc_norm.symm))
  have hbp := (fpskRowClock_bPulseGauss_iff hd ((c.slope : ℤ) * (c.row_step : ℤ)) (c.row_step : ℤ)).2.1
  have hdvd_per : (mk.period : ℤ) ∣ ((c.slope : ℤ) - (mk.slope : ℤ)) * (c.row_step : ℤ) := by
    have h1 := (hbp (hg_eq ▸ dvd_refl _)).mp ((bPulseGauss_eq_one_iff_dvd hd).mpr hc_hit)
    change (mk.period : ℤ) ∣ (c.slope : ℤ) * (c.row_step : ℤ) - (mk.slope : ℤ) * (c.row_step : ℤ) at h1
    rwa [show (c.slope : ℤ) * (c.row_step : ℤ) - (mk.slope : ℤ) * (c.row_step : ℤ) = ((c.slope : ℤ) - (mk.slope : ℤ)) * (c.row_step : ℤ) by ring] at h1
  have hq_eq : c.period / c.row_step * c.row_step = c.period := Nat.div_mul_cancel hc_div
  have hdvd_q : ((c.period / c.row_step : ℕ) : ℤ) ∣ (c.slope : ℤ) - (mk.slope : ℤ) := by
    rcases hdvd_per with ⟨t, ht⟩; refine ⟨t, mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hc_pos.1)) ?_⟩
    calc ((c.slope : ℤ) - (mk.slope : ℤ)) * (c.row_step : ℤ) = (mk.period : ℤ) * t := ht
      _ = ((c.period / c.row_step * c.row_step : ℕ) : ℤ) * t := by rw [hq_eq, hp_eq]
      _ = (((c.period / c.row_step : ℕ) : ℤ) * t) * (c.row_step : ℤ) := by push_cast; ring
  have hsl_mk : mk.slope < c.period / c.row_step := by rw [← hg_eq, ← hp_eq]; exact hs.2.2.2.1
  have hsl_eq : mk.slope = c.slope := by symm; have hmod := (nat_mod_eq_iff_dvd_sub (Nat.lt_of_le_of_lt (Nat.zero_le _) hc_s)).mp hdvd_q; rwa [Nat.mod_eq_of_lt hc_s, Nat.mod_eq_of_lt hsl_mk] at hmod
  have hmk_eta : mk = ⟨mk.row_step, mk.period, mk.slope⟩ := rfl
  rw [hmk_eta, hg_eq, hp_eq, hsl_eq]

/-- `FPSKRowClock` is invariant under multiplication by any Gaussian unit `u ∈ {±1, ±i}`. -/
theorem mkFPSKRowClock_unit_mul {u d : GaussInt} (hu : gaussNormSq u = 1) (hd : d ≠ 0) :
    mkFPSKRowClock (u * d) = mkFPSKRowClock d := by
  have hud : u * d ≠ 0 := mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) hd
  have hs := fpskRowClock_spec hd; have hcore := mkFPSKRowClock_core hd; dsimp only at hs hcore; set c := mkFPSKRowClock d
  have huc : gaussConj u * u = 1 := by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> ext <;> simp [gaussConj, gaussI]
  have hd_eq : d = gaussConj u * (u * d) := by rw [← mul_assoc, huc, one_mul]
  refine mkFPSKRowClock_eq_of_spec hud ⟨hs.1, hs.2.1⟩ hs.2.2.1 (by rw [gaussNormSq_mul, hu, one_mul]; exact hs.2.2.2.2.1) ⟨?_, ?_, fun m hm1 hm2 => ?_⟩ hs.2.2.2.1 ?_
  · rcases hcore.2.2.2.2.2.2.1.1 with ⟨kr, hkr⟩; rcases hcore.2.2.2.2.2.2.1.2.1 with ⟨ki, hki⟩; exact ⟨u.re * kr - u.im * ki, by simp only [gauss_mul_re]; rw [hkr, hki]; ring⟩
  · rcases hcore.2.2.2.2.2.2.1.1 with ⟨kr, hkr⟩; rcases hcore.2.2.2.2.2.2.1.2.1 with ⟨ki, hki⟩; exact ⟨u.re * ki + u.im * kr, by simp only [gauss_mul_im]; rw [hkr, hki]; ring⟩
  · rcases hm1 with ⟨k1, hk1⟩; rcases hm2 with ⟨k2, hk2⟩
    exact hcore.2.2.2.2.2.2.2.2.2 m
      ⟨(gaussConj u).re * k1 - (gaussConj u).im * k2, by have h := congrArg GaussInt.re hd_eq; simp only [gauss_mul_re, hk1, hk2] at h; rw [h]; ring⟩
      ⟨(gaussConj u).re * k2 + (gaussConj u).im * k1, by have h := congrArg GaussInt.im hd_eq; simp only [gauss_mul_im, hk1, hk2] at h; rw [h]; ring⟩
  · rcases hcore.2.2.2.2.2.2.2.2.1 with ⟨k, hk⟩; exact ⟨gaussConj u * k, by rw [hk]; calc d * k = (u * d) * (gaussConj u * k) := by rw [← mul_assoc, mul_comm (u * d) (gaussConj u), ← mul_assoc, huc, one_mul]⟩

private lemma gaussConj_pow (z : GaussInt) (e : ℕ) : gaussConj (z ^ e) = gaussConj z ^ e := by
  induction e with | zero => ext <;> simp [gaussConj] | succ k ih => rw [pow_succ, gaussConj_mul, ih, pow_succ]

private lemma gaussNormSq_pow (z : GaussInt) (e : ℕ) : gaussNormSq (z ^ e) = gaussNormSq z ^ e := by
  induction e with | zero => simp [gaussNormSq] | succ k ih => rw [pow_succ, gaussNormSq_mul, ih, pow_succ]

private lemma gaussPrimaryPrime_dvd_pow_iff {δ π : GaussInt} (hδ : isGaussPrimaryPrime δ) : ∀ e : ℕ, δ ∣ π ^ e → δ ∣ π := by
  intro e hd; induction e with
  | zero => exfalso; rcases hd with ⟨k, hk⟩; have h := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at h; have h1 : gaussNormSq (π ^ 0) = 1 := (by simp [gaussNormSq]); rw [h1] at h; linarith [hδ.2.1, Int.le_of_dvd one_pos ⟨gaussNormSq k, h⟩]
  | succ k ih => rw [pow_succ] at hd; exact (gaussPrimaryPrime_dvd_mul hδ hd).elim ih id

/-- **Conjugate Mirror Law:** for `d ≠ 0` with `1 < period / row_step`, `slope(d) + slope(conj d) = period / row_step`. -/
theorem fpskRowClock_conj_mirror {d : GaussInt} (hd : d ≠ 0) (hq : 1 < (mkFPSKRowClock d).period / (mkFPSKRowClock d).row_step) :
    let clk := mkFPSKRowClock d; let clkc := mkFPSKRowClock (gaussConj d)
    clkc.row_step = clk.row_step ∧ clkc.period = clk.period ∧ clk.slope + clkc.slope = clk.period / clk.row_step := by
  have hs := fpskRowClock_spec hd; have hcore := mkFPSKRowClock_core hd; dsimp only at hs hcore
  set clk := mkFPSKRowClock d; set q := clk.period / clk.row_step; have hq_mul : q * clk.row_step = clk.period := Nat.div_mul_cancel hs.2.2.1
  have hs_pos : 1 ≤ clk.slope := by
    by_contra h0; have hsz : clk.slope = 0 := Nat.eq_zero_of_not_pos h0
    rcases (show d ∣ ⟨0, (clk.row_step : ℤ)⟩ by have h := hcore.2.2.2.2.2.2.2.2.1; rwa [hsz, Nat.cast_zero, zero_mul] at h) with ⟨k, hk⟩
    have hns : (clk.period : ℤ) * (clk.row_step : ℤ) * gaussNormSq k = (clk.row_step : ℤ) * (clk.row_step : ℤ) := by
      have h := congrArg gaussNormSq hk; rw [gaussNormSq_mul, ← hs.2.2.2.2.1] at h; have h2 : gaussNormSq ⟨0, (clk.row_step : ℤ)⟩ = (clk.row_step : ℤ) * (clk.row_step : ℤ) := by unfold gaussNormSq; ring
      rw [h2] at h; exact h.symm
    have hk1 : 1 ≤ gaussNormSq k := (gaussNormSq_pos_iff k).mpr fun hk0 => by rw [hk0, mul_zero] at hk; have him := congrArg GaussInt.im hk; simp at him; linarith [hs.1]
    have hle : (clk.period : ℤ) ≤ (clk.row_step : ℤ) := Int.le_of_mul_le_mul_right (by nlinarith [Int.natCast_nonneg clk.period]) (Int.natCast_pos.mpr hs.1)
    have hq1 : q * clk.row_step ≤ 1 * clk.row_step := by rw [hq_mul, one_mul]; exact_mod_cast hle
    linarith [Nat.le_of_mul_le_mul_right hq1 hs.1]
  have hcd_ne : gaussConj d ≠ 0 := fun h0 => hd (by have h := congrArg gaussConj h0; rw [gaussConj_involutive] at h; exact h.trans (by ext <;> simp [gaussConj]))
  have hc_hit : gaussConj d ∣ ⟨((q - clk.slope : ℕ) : ℤ) * (clk.row_step : ℤ), (clk.row_step : ℤ)⟩ := by
    obtain ⟨kp, hkp⟩ := hcore.2.2.2.2.2.2.2.1; obtain ⟨kh, hkh⟩ := hcore.2.2.2.2.2.2.2.2.1
    have h1 := congrArg gaussConj hkp; rw [gaussConj_mul] at h1; have h2 := congrArg gaussConj hkh; rw [gaussConj_mul] at h2
    refine ⟨gaussConj kp - gaussConj kh, ?_⟩; rw [mul_sub, ← h1, ← h2, Int.ofNat_sub hs.2.2.2.1.le]
    have hq_mulZ : (q : ℤ) * (clk.row_step : ℤ) = (clk.period : ℤ) := by exact_mod_cast hq_mul
    ext <;> simp only [gauss_sub_re, gauss_sub_im, gaussConj] <;> linarith
  have hcmk : mkFPSKRowClock (gaussConj d) = ⟨clk.row_step, clk.period, q - clk.slope⟩ :=
    mkFPSKRowClock_eq_of_spec hcd_ne ⟨hs.1, hs.2.1⟩ hs.2.2.1 (by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using hs.2.2.2.2.1)
      ⟨hcore.2.2.2.2.2.2.1.1, Int.dvd_neg.mpr hcore.2.2.2.2.2.2.1.2.1, fun m hm1 hm2 => hcore.2.2.2.2.2.2.2.2.2 m hm1 (Int.dvd_neg.mp hm2)⟩ (Nat.sub_lt (lt_trans (by norm_num) hq) hs_pos) hc_hit
  rw [hcmk]; exact ⟨rfl, rfl, Nat.add_sub_of_le hs.2.2.2.1.le⟩

/-- **Split-Prime Conjugate Mirror Law:** for split primary prime `π` (`5 ≤ N(π)`, `0 < π.im`) and `1 ≤ e`, `row_step(π^e) = 1`, `period(π^e) = N(π)^e`, and `slope(π^e) + slope(conj(π)^e) = N(π)^e`. -/
theorem splitPrime_pow_fpsk_mirror_law {π : GaussInt} (hπ : isGaussPrimaryPrime π) (h5 : 5 ≤ gaussNormSq π) (him : 0 < π.im) {e : ℕ} (he : 1 ≤ e) :
    let π' := gaussPrimaryPart (gaussConj π)
    (mkFPSKRowClock (π ^ e)).row_step = 1 ∧ ((mkFPSKRowClock (π ^ e)).period : ℤ) = gaussNormSq π ^ e ∧
    ((mkFPSKRowClock (π ^ e)).slope : ℤ) + ((mkFPSKRowClock (gaussConj π ^ e)).slope : ℤ) = gaussNormSq π ^ e ∧
    ((mkFPSKRowClock (π ^ e)).slope : ℤ) + ((mkFPSKRowClock (π' ^ e)).slope : ℤ) = gaussNormSq π ^ e := by
  have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith); have hpe_ne : π ^ e ≠ 0 := pow_ne_zero e hπ_ne
  have hnd_conj : ¬ (π ∣ gaussConj π) := by
    rintro ⟨u, hu⟩; have hu1 : gaussNormSq u = 1 := (mul_left_cancel₀ (by linarith : gaussNormSq π ≠ 0) (by
      rw [mul_one]; calc gaussNormSq π = gaussNormSq (gaussConj π) := by unfold gaussNormSq gaussConj; ring
        _ = gaussNormSq (π * u) := congrArg gaussNormSq hu
        _ = gaussNormSq π * gaussNormSq u := gaussNormSq_mul π u)).symm
    rcases (gaussNormSq_eq_one_iff u).mp hu1 with rfl | rfl | rfl | rfl
    · have hi := congrArg GaussInt.im hu; simp [gaussConj] at hi; linarith
    · have hr := congrArg GaussInt.re hu; simp [gaussConj] at hr; linarith [hπ.1.1]
    · have hr := congrArg GaussInt.re hu; simp [gaussConj, gaussI] at hr; linarith [hπ.1.1]
    · have hr := congrArg GaussInt.re hu; simp [gaussConj, gaussI] at hr
      have heq := hπ.2.2 ⟨1, 1⟩ ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num) ⟨⟨π.re, 0⟩, by ext <;> simp [hr]⟩
      rw [← heq] at h5; unfold gaussNormSq at h5; norm_num at h5
  have hgcd1 : Int.gcd (π ^ e).re (π ^ e).im = 1 := by
    set g := Int.gcd (π ^ e).re (π ^ e).im
    have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (by by_contra hnot; simp only [not_or, not_not] at hnot; exact hpe_ne (GaussInt.ext hnot.1 hnot.2))
    by_contra hne1; have hg2 : 2 ≤ g := Nat.succ_le_of_lt (lt_of_le_of_ne hg_pos (Ne.symm hne1))
    have hdg : (⟨(g : ℤ), 0⟩ : GaussInt) ∣ π ^ e := by
      rcases Int.gcd_dvd_left (π ^ e).re (π ^ e).im with ⟨kr, hkr⟩; rcases Int.gcd_dvd_right (π ^ e).re (π ^ e).im with ⟨ki, hki⟩
      exact ⟨⟨kr, ki⟩, GaussInt.ext (by simp only [gauss_mul_re, zero_mul, sub_zero]; exact hkr) (by simp only [gauss_mul_im, zero_mul, add_zero]; exact hki)⟩
    obtain ⟨δ, hδ, hδg, _⟩ := exists_gaussPrimaryPrime_dvd (by unfold gaussNormSq; nlinarith [hg2] : 2 ≤ gaussNormSq ⟨(g : ℤ), 0⟩)
    obtain ⟨γ, hγ⟩ := (hπ.2.2 δ hδ.1 hδ.2.1 (gaussPrimaryPrime_dvd_pow_iff hδ e (dvd_trans hδg hdg))) ▸ hδg
    have hγc : (⟨(g : ℤ), 0⟩ : GaussInt) = gaussConj π * gaussConj γ := by have h := congrArg gaussConj hγ; rw [gaussConj_mul] at h; simpa [gaussConj] using h
    obtain ⟨k, hk⟩ := (gaussPrimaryPrime_dvd_mul hπ ⟨γ, hγc.symm.trans hγ⟩).resolve_left hnd_conj
    have hγ_eq : γ = gaussConj π * gaussConj k := by have h := congrArg gaussConj hk; rw [gaussConj_involutive, gaussConj_mul] at h; exact h
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
    obtain ⟨m, hm⟩ := dvd_trans (⟨gaussConj k, by rw [hγ, hγ_eq]; ring⟩ : π * gaussConj π ∣ ⟨(g : ℤ), 0⟩) hdg
    have hc_dvd : gaussConj π ∣ π ^ e' := ⟨m, mul_left_cancel₀ hπ_ne (calc π * π ^ e' = π ^ (e' + 1) := (pow_succ' π e').symm
      _ = (π * gaussConj π) * m := hm
      _ = π * (gaussConj π * m) := mul_assoc _ _ _)⟩
    have hc2 : 2 ≤ gaussNormSq (gaussConj π) := by rw [show gaussNormSq (gaussConj π) = gaussNormSq π by unfold gaussNormSq gaussConj; ring]; linarith
    obtain ⟨δ₂, hδ₂, hδ₂c, _⟩ := exists_gaussPrimaryPrime_dvd hc2
    exact hnd_conj ((hπ.2.2 δ₂ hδ₂.1 hδ₂.2.1 (gaussPrimaryPrime_dvd_pow_iff hδ₂ e' (dvd_trans hδ₂c hc_dvd))) ▸ hδ₂c)
  have hrow1 : (mkFPSKRowClock (π ^ e)).row_step = 1 := by unfold mkFPSKRowClock; rw [ite_eq_right hpe_ne]; exact hgcd1
  have hper_eq : ((mkFPSKRowClock (π ^ e)).period : ℤ) = gaussNormSq π ^ e := by have h := (fpskRowClock_spec hpe_ne).2.2.2.2.1; rw [hrow1, Nat.cast_one, mul_one, gaussNormSq_pow] at h; exact h
  have hq_gt1 : 1 < (mkFPSKRowClock (π ^ e)).period / (mkFPSKRowClock (π ^ e)).row_step := by
    rw [hrow1, Nat.div_one]; obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
    have h1 : (1 : ℤ) ≤ gaussNormSq π ^ e' := one_le_pow₀ (by linarith)
    have h5e : (5 : ℤ) ≤ gaussNormSq π ^ (e' + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast (by linarith : (1 : ℤ) < (mkFPSKRowClock (π ^ (e' + 1))).period)
  have hmir := fpskRowClock_conj_mirror hpe_ne hq_gt1; dsimp only at hmir; rw [hrow1, Nat.div_one, gaussConj_pow] at hmir
  have hmirZ : ((mkFPSKRowClock (π ^ e)).slope : ℤ) + ((mkFPSKRowClock (gaussConj π ^ e)).slope : ℤ) = gaussNormSq π ^ e := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hmir.2.2; push_cast at h; rw [h, hper_eq]
  have hc_ne : gaussConj π ≠ 0 := fun h0 => hπ_ne (by have := congrArg gaussConj h0; rw [gaussConj_involutive] at this; exact this.trans (by ext <;> simp [gaussConj]))
  have hdec := gaussPrimaryDecompose hc_ne
  have hclk_eq : mkFPSKRowClock (gaussConj π ^ e) = mkFPSKRowClock (gaussPrimaryPart (gaussConj π) ^ e) := by
    rw [show (gaussConj π) ^ e = (gaussPrimaryUnit (gaussConj π) ^ e) * (gaussPrimaryPart (gaussConj π) ^ e) by conv_lhs => rw [← hdec.2.2]; exact mul_pow _ _ e]
    exact mkFPSKRowClock_unit_mul (by rw [gaussNormSq_pow, hdec.1, one_pow]) (pow_ne_zero e fun h0 => by have := hdec.2.1.1; rw [h0] at this; simp at this)
  exact ⟨hrow1, hper_eq, hmirZ, by rw [← hclk_eq]; exact hmirZ⟩

private lemma mkFPSKRowClock_of_rowStep_one {d : GaussInt} {p s : ℕ} (hp : 0 < p) (hnorm : (p : ℤ) = gaussNormSq d) (hs : s < p) (hhit : d ∣ ⟨(s : ℤ), 1⟩) : mkFPSKRowClock d = ⟨1, p, s⟩ := by
  have hd : d ≠ 0 := (gaussNormSq_pos_iff d).mp (by rw [← hnorm]; exact_mod_cast hp)
  obtain ⟨⟨x, y⟩, hxy⟩ := hhit; have him : d.re * y + d.im * x = 1 := (congrArg GaussInt.im hxy).symm
  refine mkFPSKRowClock_eq_of_spec hd ⟨by norm_num, hp⟩ (one_dvd p) (by rw [Nat.cast_one, mul_one]; exact hnorm)
    ⟨one_dvd _, one_dvd _, fun m hm1 hm2 => Int.ofNat_dvd.mp (by change (m : ℤ) ∣ 1; rw [← him]; exact dvd_add (dvd_mul_of_dvd_left hm1 y) (dvd_mul_of_dvd_left hm2 x))⟩ (by rw [Nat.div_one]; exact hs) ⟨⟨x, y⟩, by simpa using hxy⟩

private lemma norm5_row1_clocks :
    mkFPSKRowClock (⟨1, 2⟩ ^ 1) = ⟨1, 5, 3⟩ ∧ mkFPSKRowClock (⟨1, 2⟩ ^ 2) = ⟨1, 25, 18⟩ ∧
    mkFPSKRowClock (⟨1, 2⟩ ^ 3) = ⟨1, 125, 68⟩ ∧ mkFPSKRowClock (⟨1, 2⟩ ^ 4) = ⟨1, 625, 443⟩ ∧
    mkFPSKRowClock (⟨1, 2⟩ ^ 5) = ⟨1, 3125, 1068⟩ ∧ mkFPSKRowClock (⟨2, 1⟩ ^ 1) = ⟨1, 5, 2⟩ ∧
    mkFPSKRowClock (⟨2, 1⟩ ^ 2) = ⟨1, 25, 7⟩ ∧ mkFPSKRowClock (⟨2, 1⟩ ^ 3) = ⟨1, 125, 57⟩ ∧
    mkFPSKRowClock (⟨2, 1⟩ ^ 4) = ⟨1, 625, 182⟩ ∧ mkFPSKRowClock (⟨2, 1⟩ ^ 5) = ⟨1, 3125, 2057⟩ := by
  have hclk : ∀ (π : GaussInt) (e p s : ℕ) (k : GaussInt), gaussNormSq π = 5 → 0 < p → (p : ℤ) = 5 ^ e → s < p → π ^ e * k = ⟨(s : ℤ), 1⟩ →
      mkFPSKRowClock (π ^ e) = ⟨1, p, s⟩ := fun π e p s k h5 hp hpe hs hmul => mkFPSKRowClock_of_rowStep_one hp (by rw [gaussNormSq_pow, h5, hpe]) hs ⟨k, hmul.symm⟩
  have h12 : gaussNormSq ⟨1, 2⟩ = 5 := by unfold gaussNormSq; norm_num
  have h21 : gaussNormSq ⟨2, 1⟩ = 5 := by unfold gaussNormSq; norm_num
  have ha2 : (⟨1, 2⟩ : GaussInt) ^ 2 = ⟨-3, 4⟩ := (by rw [pow_two]; exact GaussInt.ext (by norm_num) (by norm_num)); have ha3 : (⟨1, 2⟩ : GaussInt) ^ 3 = ⟨-11, -2⟩ := (by rw [pow_succ, ha2]; exact GaussInt.ext (by norm_num) (by norm_num))
  have ha4 : (⟨1, 2⟩ : GaussInt) ^ 4 = ⟨-7, -24⟩ := (by rw [pow_succ, ha3]; exact GaussInt.ext (by norm_num) (by norm_num)); have ha5 : (⟨1, 2⟩ : GaussInt) ^ 5 = ⟨41, -38⟩ := (by rw [pow_succ, ha4]; exact GaussInt.ext (by norm_num) (by norm_num))
  have hb2 : (⟨2, 1⟩ : GaussInt) ^ 2 = ⟨3, 4⟩ := (by rw [pow_two]; exact GaussInt.ext (by norm_num) (by norm_num)); have hb3 : (⟨2, 1⟩ : GaussInt) ^ 3 = ⟨2, 11⟩ := (by rw [pow_succ, hb2]; exact GaussInt.ext (by norm_num) (by norm_num))
  have hb4 : (⟨2, 1⟩ : GaussInt) ^ 4 = ⟨-7, 24⟩ := (by rw [pow_succ, hb3]; exact GaussInt.ext (by norm_num) (by norm_num)); have hb5 : (⟨2, 1⟩ : GaussInt) ^ 5 = ⟨-38, 41⟩ := (by rw [pow_succ, hb4]; exact GaussInt.ext (by norm_num) (by norm_num))
  refine ⟨hclk _ 1 5 3 ⟨1, -1⟩ h12 (by norm_num) (by norm_num) (by norm_num) (by rw [pow_one]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 2 25 18 ⟨-2, -3⟩ h12 (by norm_num) (by norm_num) (by norm_num) (by rw [ha2]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 3 125 68 ⟨-6, 1⟩ h12 (by norm_num) (by norm_num) (by norm_num) (by rw [ha3]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 4 625 443 ⟨-5, 17⟩ h12 (by norm_num) (by norm_num) (by norm_num) (by rw [ha4]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 5 3125 1068 ⟨14, 13⟩ h12 (by norm_num) (by norm_num) (by norm_num) (by rw [ha5]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 1 5 2 ⟨1, 0⟩ h21 (by norm_num) (by norm_num) (by norm_num) (by rw [pow_one]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 2 25 7 ⟨1, -1⟩ h21 (by norm_num) (by norm_num) (by norm_num) (by rw [hb2]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 3 125 57 ⟨1, -5⟩ h21 (by norm_num) (by norm_num) (by norm_num) (by rw [hb3]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 4 625 182 ⟨-2, -7⟩ h21 (by norm_num) (by norm_num) (by norm_num) (by rw [hb4]; exact GaussInt.ext (by norm_num) (by norm_num)), hclk _ 5 3125 2057 ⟨-25, -27⟩ h21 (by norm_num) (by norm_num) (by norm_num) (by rw [hb5]; exact GaussInt.ext (by norm_num) (by norm_num))⟩

/-- **Certified Norm-5 Hensel Row-1 Phase Ladders (`e = 1..5`):**
    `⟨1, 2⟩ ↦ [3, 18, 68, 443, 1068]` and `⟨2, 1⟩ ↦ [2, 7, 57, 182, 2057]` with mirror sum `5^e`. -/
theorem norm5_hensel_row1_ladders :
    ([(1 : ℕ), 2, 3, 4, 5].map (fun e => (mkFPSKRowClock ((⟨1, 2⟩ : GaussInt) ^ e)).slope) = [3, 18, 68, 443, 1068]) ∧
    ([(1 : ℕ), 2, 3, 4, 5].map (fun e => (mkFPSKRowClock ((⟨2, 1⟩ : GaussInt) ^ e)).slope) = [2, 7, 57, 182, 2057]) ∧
    ([(1 : ℕ), 2, 3, 4, 5].map (fun e => (mkFPSKRowClock ((⟨1, 2⟩ : GaussInt) ^ e)).slope + (mkFPSKRowClock ((⟨2, 1⟩ : GaussInt) ^ e)).slope) =
      [5, 25, 125, 625, 3125]) := by
  have hc := norm5_row1_clocks; simp only [List.map_cons, List.map_nil]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2]; norm_num

-- SECTION 3: TRIG-FREE `fpskDecodeShell` & `#026` COMPOSITE SPECIES SIGNATURE
/-- Trig-free integer per-channel `FPSK` shell decoder `(e * a, e * b, e), e^2 ↦ ((a, b), e)`. -/
def fpskDecodeShell (dir : ℤ × ℤ × ℕ) (squaredRadius : ℕ) : GaussInt × ℕ :=
  (if dir.2.2 = 0 then 0 else ⟨dir.1 / (dir.2.2 : ℤ), dir.2.1 / (dir.2.2 : ℤ)⟩, isqrtExec squaredRadius)
theorem fpskDecodeShell_roundTrip (π : GaussInt) {e : ℕ} (he : 1 ≤ e) :
    fpskDecodeShell ((e : ℤ) * π.re, (e : ℤ) * π.im, e) (e * e) = (π, e) := by
  have he0 : e ≠ 0 := Nat.ne_of_gt he; have heZ : (e : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr he0
  have hsq : isqrtExec (e * e) = e := by
    obtain ⟨hlo, hhi⟩ := isqrtExec_spec (e * e)
    exact le_antisymm (by by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have h2 := Nat.mul_le_mul h1 h1; linarith)
      (by by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have h2 := Nat.mul_le_mul h1 h1; linarith)
  unfold fpskDecodeShell; rw [ite_eq_right he0, hsq]; dsimp only
  have hdiv : ∀ z : ℤ, ((e : ℤ) * z) / (e : ℤ) = z := fun z => by
    have h := Int.mul_ediv_add_emod ((e : ℤ) * z) (e : ℤ); rw [Int.emod_eq_zero_of_dvd ⟨z, rfl⟩, add_zero] at h; exact mul_left_cancel₀ heZ h
  exact Prod.ext (GaussInt.ext (hdiv π.re) (hdiv π.im)) rfl
structure FPSKSpeciesSignature where
  linWeight : ℕ
  sqWeight : ℕ
  cbWeight : ℕ
  sharedNeg : Bool
  deriving DecidableEq, Repr
def fpskSpeciesSignatureOf (fs : List (GaussInt × ℕ)) : FPSKSpeciesSignature :=
  let I := gaussIndexedRSC5Of fs
  { linWeight := I.k, sqWeight := 2 * I.B, cbWeight := 3 * I.ell, sharedNeg := Nat.ble 1 I.s }
/-- Exact `#026` conservation `k + 2 * B + 3 * ℓ = gaussBigOmega` on `FPSKSpeciesSignature`. -/
theorem fpskSpeciesSignatureOf_conservation (fs : List (GaussInt × ℕ)) :
    (fpskSpeciesSignatureOf fs).linWeight + (fpskSpeciesSignatureOf fs).sqWeight + (fpskSpeciesSignatureOf fs).cbWeight = gaussBigOmegaOf fs := by
  dsimp only [fpskSpeciesSignatureOf, gaussIndexedRSC5Of]
  induction fs with
  | nil => simp [gaussBigOmegaOf]
  | cons pe rest ih => have hrec := (local_primeEx_reconstruct_and_exclusivity pe.2).1; unfold gaussBigOmegaOf at ih ⊢; simp only [List.map_cons, List.sum_cons] at ih ⊢; linarith
def fpskSpeciesOrthogonal (s₁ s₂ : FPSKSpeciesSignature) : Prop :=
  s₁.linWeight * s₂.linWeight = 0 ∧ s₁.sqWeight * s₂.sqWeight = 0 ∧ s₁.cbWeight * s₂.cbWeight = 0
def fpskSameWeightArcNumerator (k B2 ell3 : ℕ) (neg₁ neg₂ : Bool) : ℤ :=
  (k : ℤ) + (if neg₁ = neg₂ then (B2 : ℤ) else -(B2 : ℤ)) + (ell3 : ℤ)
private lemma gaussPrime11 : isGaussPrimaryPrime ⟨1, 1⟩ := by
  rw [gaussPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num)]; intro δ _ hδ2 hsq _; unfold gaussNormSq at hδ2 hsq; norm_num at hsq; nlinarith

private lemma norm25_and_arc_factorizations :
    IsGaussPrimaryFactorization ⟨5, 0⟩ [(⟨1, 2⟩, 1), (⟨2, 1⟩, 1)] ∧ IsGaussPrimaryFactorization ⟨3, 4⟩ [(⟨2, 1⟩, 2)] ∧
    IsGaussPrimaryFactorization ⟨2, 14⟩ [(⟨1, 1⟩, 3), (⟨1, 2⟩, 2)] ∧ IsGaussPrimaryFactorization ⟨4, 4⟩ [(⟨1, 1⟩, 5)] := by
  have hp11 := gaussPrime11; have hp12 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.1
  have hp21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.1; have hlt12_21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.2.1
  have hlt11_12 : gaussLexLT ⟨1, 1⟩ ⟨1, 2⟩ := Or.inl (by unfold gaussNormSq; norm_num)
  have hnil : ∀ (a : GaussInt × ℕ), List.Pairwise (fun x y => gaussLexLT x.1 y.1) [a] := fun a => List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩
  have hpair : ∀ {a b : GaussInt × ℕ}, gaussLexLT a.1 b.1 → List.Pairwise (fun x y => gaussLexLT x.1 y.1) [a, b] := fun h => List.pairwise_cons.mpr ⟨fun pe hm => by rw [List.mem_singleton.mp hm]; exact h, hnil _⟩
  refine ⟨⟨hpair hlt12_21, fun pe h => (List.mem_cons.mp h).elim (by rintro rfl; exact ⟨hp12, le_rfl⟩) (fun h1 => by rw [List.mem_singleton.mp h1]; exact ⟨hp21, le_rfl⟩), ⟨-gaussI, by simp [gaussNormSq, gaussI], by unfold gaussSigProd; ext <;> simp [gaussI]⟩⟩,
    ⟨hnil _, fun pe h => by rw [List.mem_singleton.mp h]; exact ⟨hp21, by norm_num⟩, ⟨1, by simp [gaussNormSq], by unfold gaussSigProd; ext <;> simp [pow_two]⟩⟩,
    ⟨hpair hlt11_12, fun pe h => (List.mem_cons.mp h).elim (by rintro rfl; exact ⟨hp11, by norm_num⟩) (fun h1 => by rw [List.mem_singleton.mp h1]; exact ⟨hp12, by norm_num⟩), ⟨-1, by simp [gaussNormSq], by unfold gaussSigProd; ext <;> simp [pow_succ]⟩⟩,
    ⟨hnil _, fun pe h => by rw [List.mem_singleton.mp h]; exact ⟨hp11, by norm_num⟩, ⟨-1, by simp [gaussNormSq], by unfold gaussSigProd; ext <;> simp [pow_succ]⟩⟩⟩

/-- **Composite `180°` Species Separation:** orthogonal `⟨5, 0⟩` (`P_B`) vs `⟨3, 4⟩` (`SQ_A`),
    and opposite shared-sign `⟨2, 14⟩` (`SQ_C`, `s = 0`) vs `⟨4, 4⟩` (`SQ_A_C_A`, `s = 1 > 0`). -/
theorem fpsk_composite_species_separation :
    let fs50 := gaussFactorList ⟨5, 0⟩; let fs34 := gaussFactorList ⟨3, 4⟩
    let fs214 := gaussFactorList ⟨2, 14⟩; let fs44 := gaussFactorList ⟨4, 4⟩
    (fpskSpeciesSignatureOf fs50 = ⟨2, 0, 0, false⟩ ∧ fpskSpeciesSignatureOf fs34 = ⟨0, 2, 0, false⟩ ∧
     fpskSpeciesOrthogonal (fpskSpeciesSignatureOf fs50) (fpskSpeciesSignatureOf fs34) ∧
     gaussExactSpeciesOf fs50 = .P_B ∧ gaussExactSpeciesOf fs34 = .SQ_A) ∧
    (fpskSpeciesSignatureOf fs214 = ⟨0, 2, 3, false⟩ ∧ fpskSpeciesSignatureOf fs44 = ⟨0, 2, 3, true⟩ ∧
     (gaussIndexedRSC5Of fs214).s = 0 ∧ 0 < (gaussIndexedRSC5Of fs44).s ∧
     gaussExactSpeciesOf fs214 = .SQ_C ∧ gaussExactSpeciesOf fs44 = .SQ_A_C_A ∧
     gaussPseudoSpeciesOf fs214 = .PS_SQ_C ∧ gaussPseudoSpeciesOf fs44 = .PS_SQ_C ∧
     fpskSameWeightArcNumerator 0 2 3 false false = 5 ∧ fpskSameWeightArcNumerator 0 2 3 false true = 1) := by
  have hf := norm25_and_arc_factorizations
  dsimp only; rw [gaussFactorList_eq_of_fac hf.1, gaussFactorList_eq_of_fac hf.2.1, gaussFactorList_eq_of_fac hf.2.2.1, gaussFactorList_eq_of_fac hf.2.2.2]
  exact ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl, Nat.zero_lt_one, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

-- ============================================================================
-- SECTION 4: DUAL SWAP REJECTION GATES (`V4-GUARD-6`, `V4-GUARD-9`) & SUMMARY
-- ============================================================================

private lemma bPulseGauss_zero_of_clock_not_dvd {d : GaussInt} (hd : d ≠ 0) {p s : ℕ}
    (hclk : mkFPSKRowClock d = ⟨1, p, s⟩) (x y : ℤ) (hnd : (x - (s : ℤ) * y) % (p : ℤ) ≠ 0) : bPulseGauss d ⟨x, y⟩ = 0 :=
  (bPulseGauss_eq_zero_or_one hd (α := ⟨x, y⟩)).resolve_right fun h1 =>
    hnd (Int.emod_eq_zero_of_dvd (by have h := ((fpskRowClock_bPulseGauss_iff hd x y).2.1 (by rw [hclk]; exact one_dvd _)).mp h1; rwa [hclk] at h))

private lemma bPulseGauss_clock_row_mod {d : GaussInt} (hd : d ≠ 0) {p s : ℕ} (hclk : mkFPSKRowClock d = ⟨1, p, s⟩)
    (hp : 0 < p) (x y : ℕ) : bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ = 1 ↔ x % p = (s * y) % p := by
  have h := (fpskRowClock_bPulseGauss_iff hd (x : ℤ) (y : ℤ)).2.1; rw [hclk] at h; dsimp only at h
  rw [h (one_dvd _), ← nat_mod_eq_iff_dvd_sub hp]; push_cast; rfl

/-- **`V4-GUARD-6` (Norm-25 `⟨5, 0⟩ ↔ ⟨3, 4⟩` Swap Rejection Gate):**
    Invisible to `(gaussNormSq, gaussBigOmega % 4)`, yet rejected by physical reconstruction,
    composite `FPSK` species signature, and per-channel `FPSK` row clocks. -/
theorem v4_guard_6_norm25_swap_rejection :
    let fs50 := gaussFactorList ⟨5, 0⟩; let fs34 := gaussFactorList ⟨3, 4⟩
    let clk12 := mkFPSKRowClock ⟨1, 2⟩; let clk21sq := mkFPSKRowClock (⟨2, 1⟩ ^ 2)
    (gaussNormSq ⟨5, 0⟩ = 25 ∧ gaussNormSq ⟨3, 4⟩ = 25 ∧ gaussBigOmega ⟨5, 0⟩ = 2 ∧ gaussBigOmega ⟨3, 4⟩ = 2 ∧
     gaussBigOmega ⟨5, 0⟩ % 4 = gaussBigOmega ⟨3, 4⟩ % 4 ∧ gaussQuarterTurnRotor ⟨5, 0⟩ = -1 ∧ gaussQuarterTurnRotor ⟨3, 4⟩ = -1) ∧
    (gaussPrimaryPart (gaussSigProd fs50) = ⟨5, 0⟩ ∧ gaussPrimaryPart (gaussSigProd fs34) = ⟨3, 4⟩ ∧
     gaussPrimaryPart (gaussSigProd fs50) ≠ ⟨3, 4⟩ ∧ gaussPrimaryPart (gaussSigProd fs34) ≠ ⟨5, 0⟩) ∧
    (fpskSpeciesSignatureOf fs50 ≠ fpskSpeciesSignatureOf fs34 ∧ gaussPseudoSpeciesOf fs50 = .PS_PB ∧ gaussPseudoSpeciesOf fs34 = .PS_SQ) ∧
    (bPulseGauss ⟨1, 2⟩ ⟨5, 0⟩ = 1 ∧ bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨3, 4⟩ = 1 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨5, 0⟩ = 0 ∧
     wOrth clk12.period 5 (clk12.slope * 0) = 4 ∧ wOrth clk12.period 3 (clk12.slope * 4) = -1 ∧
     wOrth clk21sq.period 3 (clk21sq.slope * 4) = 24 ∧ wOrth clk21sq.period 5 (clk21sq.slope * 0) = -1) := by
  have hf := norm25_and_arc_factorizations; have hfl50 := gaussFactorList_eq_of_fac hf.1; have hfl34 := gaussFactorList_eq_of_fac hf.2.1
  have hbo50 : gaussBigOmega ⟨5, 0⟩ = 2 := by unfold gaussBigOmega; rw [hfl50]; simp [gaussBigOmegaOf]
  have hbo34 : gaussBigOmega ⟨3, 4⟩ = 2 := by unfold gaussBigOmega; rw [hfl34]; simp [gaussBigOmegaOf]
  have hsp50 : gaussSigProd [(⟨1, 2⟩, 1), (⟨2, 1⟩, 1)] = ⟨0, 5⟩ := by unfold gaussSigProd; ext <;> simp
  have hsp34 : gaussSigProd [(⟨2, 1⟩, 2)] = ⟨3, 4⟩ := by unfold gaussSigProd; ext <;> simp [pow_two]
  have hpp50 : gaussPrimaryPart ⟨0, 5⟩ = ⟨5, 0⟩ := by unfold gaussPrimaryPart gaussPrimaryUnit; rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; ext <;> simp [gaussConj, gaussI]
  have hpp34 : gaussPrimaryPart ⟨3, 4⟩ = ⟨3, 4⟩ := by unfold gaussPrimaryPart gaussPrimaryUnit; rw [ite_eq_left (by norm_num)]; ext <;> simp [gaussConj]
  have hc := norm5_row1_clocks; have hc12 : mkFPSKRowClock ⟨1, 2⟩ = ⟨1, 5, 3⟩ := by simpa [pow_one] using hc.1
  have hne12 : (⟨1, 2⟩ : GaussInt) ≠ 0 := fun h0 => by have h := congrArg GaussInt.re h0; norm_num at h
  have hne21sq : (⟨2, 1⟩ : GaussInt) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 => by have h := congrArg GaussInt.re h0; norm_num at h
  have hsep := fpsk_composite_species_separation; dsimp only
  have hb1 : bPulseGauss ⟨1, 2⟩ ⟨5, 0⟩ = 1 := (bPulseGauss_eq_one_iff_dvd hne12).mpr ⟨⟨1, -2⟩, by ext <;> norm_num⟩
  have hb2 : bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 := bPulseGauss_zero_of_clock_not_dvd hne12 hc12 3 4 (by norm_num)
  have hb3 : bPulseGauss (⟨2, 1⟩ ^ 2) ⟨3, 4⟩ = 1 := (bPulseGauss_eq_one_iff_dvd hne21sq).mpr ⟨1, by rw [pow_two]; ext <;> norm_num⟩
  have hb4 : bPulseGauss (⟨2, 1⟩ ^ 2) ⟨5, 0⟩ = 0 := bPulseGauss_zero_of_clock_not_dvd hne21sq hc.2.2.2.2.2.2.1 5 0 (by norm_num)
  have hw := fun {d : GaussInt} (hd : d ≠ 0) {p s : ℕ} (hclk : mkFPSKRowClock d = ⟨1, p, s⟩) (x y : ℕ) =>
    (fpskRowClock_wOrth_row_shear hd x y 0).1 (by rw [hclk]; exact one_dvd _)
  refine ⟨⟨by unfold gaussNormSq; norm_num, by unfold gaussNormSq; norm_num, hbo50, hbo34, by rw [hbo50, hbo34],
      by unfold gaussQuarterTurnRotor; rw [hbo50]; ext <;> simp [gaussI, pow_two], by unfold gaussQuarterTurnRotor; rw [hbo34]; ext <;> simp [gaussI, pow_two]⟩, ?_, ?_, ?_⟩
  · rw [hfl50, hfl34, hsp50, hsp34, hpp50, hpp34]
    exact ⟨rfl, rfl, fun h => by have hr := congrArg GaussInt.re h; norm_num at hr, fun h => by have hr := congrArg GaussInt.re h; norm_num at hr⟩
  · refine ⟨by rw [hsep.1.1, hsep.1.2.1]; intro h; have hl := congrArg FPSKSpeciesSignature.linWeight h; norm_num at hl, ?_, ?_⟩
    · rw [hfl50]; rfl
    · rw [hfl34]; rfl
  · refine ⟨hb1, hb2, hb3, hb4, ?_, ?_, ?_, ?_⟩
    · rw [hw hne12 hc12 5 0, hc12]; norm_num; rw [hb1]; norm_num
    · rw [hw hne12 hc12 3 4, hc12]; norm_num; rw [hb2]
    · rw [hw hne21sq hc.2.2.2.2.2.2.1 3 4, hc.2.2.2.2.2.2.1]; norm_num; rw [hb3]; norm_num
    · rw [hw hne21sq hc.2.2.2.2.2.2.1 5 0, hc.2.2.2.2.2.2.1]; norm_num; rw [hb4]

private lemma nat_lt25_mod5_cases {x r : ℕ} (hx : x < 25) (hr : r < 5) :
    x % 5 = r ↔ x = r ∨ x = r + 5 ∨ x = r + 10 ∨ x = r + 15 ∨ x = r + 20 := by
  refine ⟨fun hmod => ?_, ?_⟩
  · have hdm := Nat.div_add_mod x 5
    rcases Nat.lt_or_ge (x / 5) 1 with h0 | h1; · left; have : x / 5 = 0 := Nat.lt_one_iff.mp h0; linarith
    rcases Nat.lt_or_ge (x / 5) 2 with h1' | h2; · right; left; have : x / 5 = 1 := le_antisymm (Nat.lt_succ_iff.mp h1') h1; linarith
    rcases Nat.lt_or_ge (x / 5) 3 with h2' | h3; · right; right; left; have : x / 5 = 2 := le_antisymm (Nat.lt_succ_iff.mp h2') h2; linarith
    rcases Nat.lt_or_ge (x / 5) 4 with h3' | h4; · right; right; right; left; have : x / 5 = 3 := le_antisymm (Nat.lt_succ_iff.mp h3') h3; linarith
    have h4' : x / 5 ≤ 4 := Nat.lt_succ_iff.mp (by by_contra hge; have := Nat.not_lt.mp hge; nlinarith [Nat.zero_le (x % 5)])
    right; right; right; right; have : x / 5 = 4 := le_antisymm h4' h4; linarith
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Nat.mod_eq_of_lt hr
    all_goals first | rw [show r + 5 = r + 5 * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] | rw [show r + 10 = r + 5 * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] | rw [show r + 15 = r + 5 * 3 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] | rw [show r + 20 = r + 5 * 4 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- **`V4-GUARD-9` (`⟨1, 2⟩ ↔ ⟨2, 1⟩` Conjugate Split-Source Swap Gate):**
    Invisible on real axis `y = 0` (`{0, 5, 10, 15, 20}`), yet separated cleanly on row `y = 1`
    (`x ≡ 3 (mod 5)` vs `x ≡ 2 (mod 5)`) and at depth `2` (`mod 25`: `18` vs `7`). -/
theorem v4_guard_9_conjugate_split_swap_rejection :
    (∀ x : ℤ, bPulseGauss ⟨1, 2⟩ ⟨x, 0⟩ = bPulseGauss ⟨2, 1⟩ ⟨x, 0⟩) ∧
    (∀ x : ℕ, x < 25 →
      ((bPulseGauss ⟨1, 2⟩ ⟨(x : ℤ), 0⟩ = 1 ↔ x ∈ ([0, 5, 10, 15, 20] : List ℕ)) ∧
       (bPulseGauss ⟨2, 1⟩ ⟨(x : ℤ), 0⟩ = 1 ↔ x ∈ ([0, 5, 10, 15, 20] : List ℕ)) ∧
       (bPulseGauss ⟨1, 2⟩ ⟨(x : ℤ), 1⟩ = 1 ↔ x ∈ ([3, 8, 13, 18, 23] : List ℕ)) ∧
       (bPulseGauss ⟨2, 1⟩ ⟨(x : ℤ), 1⟩ = 1 ↔ x ∈ ([2, 7, 12, 17, 22] : List ℕ)))) ∧
    (mkFPSKRowClock ⟨1, 2⟩).slope = 3 ∧ (mkFPSKRowClock ⟨2, 1⟩).slope = 2 ∧
    (mkFPSKRowClock (⟨1, 2⟩ ^ 2)).slope = 18 ∧ (mkFPSKRowClock (⟨2, 1⟩ ^ 2)).slope = 7 ∧
    (bPulseGauss ⟨1, 2⟩ ⟨3, 1⟩ = 1 ∧ bPulseGauss ⟨2, 1⟩ ⟨3, 1⟩ = 0 ∧ bPulseGauss ⟨1, 2⟩ ⟨2, 1⟩ = 0 ∧ bPulseGauss ⟨2, 1⟩ ⟨2, 1⟩ = 1 ∧
     bPulseGauss (⟨1, 2⟩ ^ 2) ⟨18, 1⟩ = 1 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨18, 1⟩ = 0 ∧
     bPulseGauss (⟨1, 2⟩ ^ 2) ⟨7, 1⟩ = 0 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨7, 1⟩ = 1) := by
  have hne12 : (⟨1, 2⟩ : GaussInt) ≠ 0 := fun h0 => by have h := congrArg GaussInt.re h0; norm_num at h
  have hne21 : (⟨2, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have h := congrArg GaussInt.re h0; norm_num at h
  have hne12sq : (⟨1, 2⟩ : GaussInt) ^ 2 ≠ 0 := pow_ne_zero 2 hne12; have hne21sq : (⟨2, 1⟩ : GaussInt) ^ 2 ≠ 0 := pow_ne_zero 2 hne21
  have hc := norm5_row1_clocks; have h12_1 : mkFPSKRowClock ⟨1, 2⟩ = ⟨1, 5, 3⟩ := by simpa [pow_one] using hc.1
  have hc21 : mkFPSKRowClock ⟨2, 1⟩ = ⟨1, 5, 2⟩ := by simpa [pow_one] using hc.2.2.2.2.2.1
  have haxis : ∀ x : ℤ, bPulseGauss ⟨1, 2⟩ ⟨x, 0⟩ = bPulseGauss ⟨2, 1⟩ ⟨x, 0⟩ := fun x => by
    have h1 := (fpskRowClock_bPulseGauss_iff hne12 x 0).2.1; have h2 := (fpskRowClock_bPulseGauss_iff hne21 x 0).2.1
    rw [h12_1] at h1; rw [hc21] at h2
    have hiff : bPulseGauss ⟨1, 2⟩ ⟨x, 0⟩ = 1 ↔ bPulseGauss ⟨2, 1⟩ ⟨x, 0⟩ = 1 := by rw [h1 (dvd_zero _), h2 (dvd_zero _)]; simp
    rcases bPulseGauss_eq_zero_or_one hne12 (α := ⟨x, 0⟩) with ha0 | ha1
    · rcases bPulseGauss_eq_zero_or_one hne21 (α := ⟨x, 0⟩) with hb0 | hb1
      · exact ha0.trans hb0.symm
      · exact absurd (hiff.mpr hb1) (by rw [ha0]; norm_num)
    · exact ha1.trans (hiff.mp ha1).symm
  refine ⟨haxis, fun x hx => ?_, by rw [h12_1], by rw [hc21], by rw [hc.2.1], by rw [hc.2.2.2.2.2.2.1], ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨(bPulseGauss_clock_row_mod hne12 h12_1 (by norm_num) x 0).trans (by norm_num; exact nat_lt25_mod5_cases hx (by norm_num)),
      (bPulseGauss_clock_row_mod hne21 hc21 (by norm_num) x 0).trans (by norm_num; exact nat_lt25_mod5_cases hx (by norm_num)),
      (bPulseGauss_clock_row_mod hne12 h12_1 (by norm_num) x 1).trans (by norm_num; exact nat_lt25_mod5_cases hx (by norm_num)),
      (bPulseGauss_clock_row_mod hne21 hc21 (by norm_num) x 1).trans (by norm_num; exact nat_lt25_mod5_cases hx (by norm_num))⟩
  · exact ⟨(bPulseGauss_eq_one_iff_dvd hne12).mpr ⟨⟨1, -1⟩, by ext <;> norm_num⟩, bPulseGauss_zero_of_clock_not_dvd hne21 hc21 3 1 (by norm_num),
      bPulseGauss_zero_of_clock_not_dvd hne12 h12_1 2 1 (by norm_num), (bPulseGauss_eq_one_iff_dvd hne21).mpr ⟨1, by ext <;> norm_num⟩,
      (bPulseGauss_eq_one_iff_dvd hne12sq).mpr ⟨⟨-2, -3⟩, by rw [pow_two]; ext <;> norm_num⟩, bPulseGauss_zero_of_clock_not_dvd hne21sq hc.2.2.2.2.2.2.1 18 1 (by norm_num),
      bPulseGauss_zero_of_clock_not_dvd hne12sq hc.2.1 7 1 (by norm_num), (bPulseGauss_eq_one_iff_dvd hne21sq).mpr ⟨⟨1, -1⟩, by rw [pow_two]; ext <;> norm_num⟩⟩

/-- **Summary Hub Theorem (`#13`):** 2D `FPSK` row-clock carrier, `#053` `wOrth` row-shear lift,
    split-prime conjugate mirror law, trig-free `fpskDecodeShell`, `#026` composite species separation,
    and dual swap rejection gates (`V4-GUARD-6`, `V4-GUARD-9`). -/
theorem gaussian_fpsk_phase_keying_summary :
    (∀ d : GaussInt, d ≠ 0 → (mkFPSKRowClock d).period * (mkFPSKRowClock d).row_step = (gaussNormSq d).toNat ∧
      ∀ x y s : ℕ, ((mkFPSKRowClock d).row_step ∣ y → wOrth (mkFPSKRowClock d).period x ((mkFPSKRowClock d).slope * y) =
          ((mkFPSKRowClock d).period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1) ∧
        wOrth (mkFPSKRowClock d).period (x + s * (mkFPSKRowClock d).period) ((mkFPSKRowClock d).slope * y) =
          wOrth (mkFPSKRowClock d).period x ((mkFPSKRowClock d).slope * y)) ∧
    (∀ π : GaussInt, isGaussPrimaryPrime π → 5 ≤ gaussNormSq π → 0 < π.im → ∀ e : ℕ, 1 ≤ e →
      ((mkFPSKRowClock (π ^ e)).slope : ℤ) + ((mkFPSKRowClock (gaussConj π ^ e)).slope : ℤ) = gaussNormSq π ^ e) ∧
    (∀ π : GaussInt, ∀ e : ℕ, 1 ≤ e → fpskDecodeShell ((e : ℤ) * π.re, (e : ℤ) * π.im, e) (e * e) = (π, e)) ∧
    (fpskSpeciesOrthogonal (fpskSpeciesSignatureOf (gaussFactorList ⟨5, 0⟩)) (fpskSpeciesSignatureOf (gaussFactorList ⟨3, 4⟩)) ∧
     fpskSameWeightArcNumerator 0 2 3 false true = 1) ∧
    (bPulseGauss ⟨1, 2⟩ ⟨5, 0⟩ = 1 ∧ bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨3, 4⟩ = 1 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨5, 0⟩ = 0) ∧
    (bPulseGauss ⟨1, 2⟩ ⟨3, 1⟩ = 1 ∧ bPulseGauss ⟨2, 1⟩ ⟨3, 1⟩ = 0 ∧ bPulseGauss ⟨1, 2⟩ ⟨2, 1⟩ = 0 ∧ bPulseGauss ⟨2, 1⟩ ⟨2, 1⟩ = 1) := by
  refine ⟨fun d hd => ⟨by have hnorm := (fpskRowClock_spec hd).2.2.2.2.1; rw [← hnorm, ← Nat.cast_mul, Int.toNat_natCast],
      fun x y s => ⟨(fpskRowClock_wOrth_row_shear hd x y s).1, (fpskRowClock_wOrth_row_shear hd x y s).2.2.2.2.2.1⟩⟩,
    fun π hπ h5 him e he => (splitPrime_pow_fpsk_mirror_law hπ h5 him he).2.2.1, fun π e he => fpskDecodeShell_roundTrip π he,
    ⟨fpsk_composite_species_separation.1.2.2.1, fpsk_composite_species_separation.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨v4_guard_6_norm25_swap_rejection.2.2.2.1, v4_guard_6_norm25_swap_rejection.2.2.2.2.1,
     v4_guard_6_norm25_swap_rejection.2.2.2.2.2.1, v4_guard_6_norm25_swap_rejection.2.2.2.2.2.2.1⟩,
    ⟨v4_guard_9_conjugate_split_swap_rejection.2.2.2.2.2.2.1, v4_guard_9_conjugate_split_swap_rejection.2.2.2.2.2.2.2.1,
     v4_guard_9_conjugate_split_swap_rejection.2.2.2.2.2.2.2.2.1, v4_guard_9_conjugate_split_swap_rejection.2.2.2.2.2.2.2.2.2.1⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge
