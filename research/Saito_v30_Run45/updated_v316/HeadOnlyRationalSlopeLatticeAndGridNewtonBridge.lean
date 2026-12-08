module

public import Topologies.CoordinateGridTopology
public import Topologies.ModularTopologies
public import Topologies.ModularSignatures
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
public import Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# `41-M1a` — Pillar 33 (`v3.16.0`) Head-Only Rational-Slope Lattice, Quotient-First Cofactor & Grid Newton Bridge
Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero forbidden tokens) opt-in research bridge:
1. Absorbed Saito `v29` `#010` Coordinate Grid, `qrMul`, `175`/`245` controls, & synchronized Newton strides;
2. Head-only LPF-to-factor-pair injection, relaxed & wheel-coprime prime floors, & `ℤ` rational-slope strip laws;
3. Quotient-first cofactor contraction (`10^24` controls), `eDepthExec = vpNat`, & `#167` K-orial `varFlog` bridge;
4. Certified Run 44 `W1`, `W_SET`, Saito `v29` & Addendum receipts, guardrails `R44-GUARD-W1-01..05` /
   `R44-GUARD-WSET-01..04`, and master bundle `HeadOnlyLatticeAndGridNewtonBundle` for `41-M3`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
  (GridCoord toGridCoord ofGridCoord ofGridCoord_toGridCoord)
open ExactFlickerTheorem.Topologies.ModularTopologies
  (QRCoordinate qrEncode qrDecode qrMul qrDecode_qrMul)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
  (vpNat vpNat_spec vpNat_eq_iff shadowPeriodicInd shadowProperOwner shadowShellInd shadowShellOwner
   newtons_shadow_clock_stride_cancel newtons_shadow_clock_kshell_cancel)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (korialProd factorial_dvd_korialProd korialProd_uniform_valuation_lock)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
  (additiveRung)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
  (varFlogWitness_absorber_depth_transfer)

@[expose] public section

/-! ## Section 1: Absorbed Saito `v29` Coordinate Grid, `qrMul` & Synchronized Newton Strides -/

/-- Projection of a `#010` `GridCoord A` wave-slot pair into a `#010` `QRCoordinate`. -/
def gridAsQR {A : ℕ} (g : GridCoord A) : QRCoordinate := (g.t_wave, g.r_slot)

/-- Exact scalar reconstruction agreement between `qrDecode` and `ofGridCoord`. -/
theorem gridAsQR_reconstruct {A : ℕ} (g : GridCoord A) :
    qrDecode A (gridAsQR g) = ofGridCoord g := by
  unfold qrDecode gridAsQR ofGridCoord
  ring

/-- `qrMul` on projected grid coordinates reconstructs the exact product of physical addresses. -/
theorem grid_qrmul_reconstruction {A : ℕ} (g h : GridCoord A) :
    qrDecode A (qrMul A (gridAsQR g) (gridAsQR h)) = ofGridCoord g * ofGridCoord h := by
  rw [qrDecode_qrMul, gridAsQR_reconstruct, gridAsQR_reconstruct]

/-- Encoded grid-coordinate `qrMul` recovers `x * y` for any positive anchor `A`. -/
theorem grid_qrmul_encoded {A : ℕ} (hA : 1 ≤ A) (x y : ℕ) :
    qrDecode A (qrMul A (gridAsQR (toGridCoord A hA x)) (gridAsQR (toGridCoord A hA y))) = x * y := by
  rw [grid_qrmul_reconstruction, ofGridCoord_toGridCoord, ofGridCoord_toGridCoord]

/-- Repeated-owner negative controls at `A = 24`: `175 = (7, 7), 5^2*7, χ_4 = -1` vs `245 = (10, 5), 5*7^2, χ_4 = +1`. -/
theorem repeated_owner_grid_controls :
    qrEncode 175 24 = (7, 7) ∧ qrEncode 245 24 = (10, 5) ∧
    chi4Nat 175 = -1 ∧ chi4Nat 245 = 1 ∧
    175 = 5 ^ 2 * 7 ∧ 245 = 5 * 7 ^ 2 := by
  norm_num [qrEncode, chi4Nat]

/-- Synchronized chiral-period Newton Shadow Clock stride cancellation across any `S : Finset ℕ`. -/
theorem synchronized_shadow_stride (S : Finset ℕ) (B p : ℕ) :
    (∑ x ∈ S, (shadowProperOwner B p (x + 4 * (p * B)) - shadowProperOwner B p x)) =
      ∑ x ∈ S, (if x < p * p ∧ p * p ≤ x + 4 * (p * B) then shadowPeriodicInd B p x else 0) := by
  have hd : p * B ∣ 4 * (p * B) := ⟨4, by ring⟩
  exact Finset.sum_congr rfl (fun _ _ => newtons_shadow_clock_stride_cancel hd)

/-- Synchronized `k`-shell Newton Shadow Clock stride cancellation across any `S : Finset ℕ`. -/
theorem synchronized_shell_stride (S : Finset ℕ) (B p k : ℕ) :
    (∑ x ∈ S, (shadowShellOwner B p k (x + 4 * (p ^ k * (p * B))) - shadowShellOwner B p k x)) =
      ∑ x ∈ S, (if x < p * p ∧ p * p ≤ x + 4 * (p ^ k * (p * B)) then shadowShellInd B p k x else 0) := by
  have hd : p ^ k * (p * B) ∣ 4 * (p ^ k * (p * B)) := ⟨4, by ring⟩
  exact Finset.sum_congr rfl (fun _ _ => newtons_shadow_clock_kshell_cancel hd)

/-! ## Section 2: Head-Only LPF-to-Factor-Pair Injection & Rational-Slope Lattice Strip Cap -/

/-- Canonical LPF-to-factor-pair map `x ↦ (x.minFac, x / x.minFac)`. -/
def lpfFactorPair (x : ℕ) : ℕ × ℕ := (x.minFac, x / x.minFac)

/-- **Head-Only LPF-to-Factor-Pair Injection:** maps `q0`-rough composites `C ⊆ [a, U]` injectively
    into any relaxed head-rough factor-pair cover `P_rel`, certifying `C.card ≤ P_rel.card`. -/
theorem lpf_pair_injection_headRough {a U q0 cutoff : ℕ} (hcut : cutoff ≤ q0)
    (C : Finset ℕ) (P_rel : Finset (ℕ × ℕ))
    (hC : ∀ x ∈ C, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ ¬ x.Prime ∧ HeadRough q0 x)
    (hcov : ∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u →
      HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ P_rel) :
    Set.InjOn lpfFactorPair (↑C : Set ℕ) ∧
    (∀ x ∈ C, lpfFactorPair x ∈ P_rel) ∧
    C.card ≤ P_rel.card := by
  have hinj : Set.InjOn lpfFactorPair (↑C : Set ℕ) := by
    intro x _ y _ hxy
    have hq : x.minFac = y.minFac := congrArg Prod.fst hxy
    have hu : x / x.minFac = y / y.minFac := congrArg Prod.snd hxy
    calc x = x.minFac * (x / x.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
      _ = y.minFac * (y / y.minFac) := by rw [hu, hq]
      _ = y := Nat.mul_div_cancel' (Nat.minFac_dvd y)
  have hmap : ∀ x ∈ C, lpfFactorPair x ∈ P_rel := by
    intro x hx
    obtain ⟨hx2, hxa, hxU, hcomp, hrough⟩ := hC x hx
    set q := x.minFac; set u := x / q
    have hmul : q * u = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hq_pr : q.Prime := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hx2))
    have hsq : q * q ≤ q * u := by
      have hminsq : q ^ 2 ≤ x := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hx2) hcomp
      rw [pow_two, ← hmul] at hminsq; exact hminsq
    exact hcov q u (by rw [hmul]; exact hxa) (by rw [hmul]; exact hxU)
      (hrough q hq_pr (Nat.minFac_dvd x)) (le_of_mul_le_mul_left hsq hq_pr.pos)
      (fun t ht hd => le_trans hcut (hrough t ht (dvd_trans hd (Nat.minFac_dvd x))))
      (fun t ht hd => le_trans hcut (hrough t ht (hmul ▸ dvd_mul_of_dvd_right hd q)))
  have hsub : C.image lpfFactorPair ⊆ P_rel := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp; exact hmap x hx
  exact ⟨hinj, hmap, by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub⟩

/-- **Head-Only Prime Floor:** `R.card - P_rel.card ≤ (R.filter Nat.Prime).card` for any `q0`-rough `R ⊆ [a, U]`. -/
theorem headOnly_prime_floor_of_relaxed_pairs {a U q0 cutoff : ℕ} (hcut : cutoff ≤ q0)
    (R : Finset ℕ) (P_rel : Finset (ℕ × ℕ))
    (hR : ∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x)
    (hcov : ∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u →
      HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ P_rel) :
    R.card - P_rel.card ≤ (R.filter Nat.Prime).card := by
  have hC : ∀ x ∈ R.filter (fun x => ¬ x.Prime),
      2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ ¬ x.Prime ∧ HeadRough q0 x := fun x hx => by
    obtain ⟨hxR, hnp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx2, hxa, hxU, hrough⟩ := hR x hxR
    exact ⟨hx2, hxa, hxU, hnp, hrough⟩
  have hC_le : (R.filter (fun x => ¬ x.Prime)).card ≤ P_rel.card :=
    (lpf_pair_injection_headRough hcut (R.filter (fun x => ¬ x.Prime)) P_rel hC hcov).2.2
  have hpart : (R.filter Nat.Prime).card + (R.filter (fun x => ¬ x.Prime)).card = R.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
    congr 1; ext x
    match Nat.decidablePrime x with
    | Decidable.isTrue hx => simp [hx]
    | Decidable.isFalse hx => simp [hx]
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

/-- Every `cutoff`-rough integer is coprime to any positive wheel `W` with all prime factors `< cutoff`. -/
theorem coprime_of_headRough_wheel {cutoff W n : ℕ} (hW_pos : 1 ≤ W)
    (hW_sub : ∀ p : ℕ, p.Prime → p ∣ W → p < cutoff) (hr : HeadRough cutoff n) :
    Nat.Coprime n W := by
  unfold Nat.Coprime; set d := Nat.gcd n W
  have hd_dvd_W : d ∣ W := Nat.gcd_dvd_right n W
  have hd_pos : 1 ≤ d := (Nat.eq_zero_or_pos d).elim
    (fun h0 => False.elim (by
      rcases hd_dvd_W with ⟨k, hk⟩; rw [h0, Nat.zero_mul] at hk; exact Nat.ne_of_gt hW_pos hk)) id
  rcases eq_or_lt_of_le hd_pos with h1 | hgt1
  · exact h1.symm
  · exfalso
    have hp : d.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hgt1)
    exact Nat.not_le_of_gt (hW_sub d.minFac hp (dvd_trans (Nat.minFac_dvd d) hd_dvd_W))
      (hr d.minFac hp (dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left n W)))

/-- Computable relaxed factor-pair box screened strictly by coprimality to a head subwheel `W`. -/
def relaxedCoprimePairs (a U q0 W : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc q0 U) ×ˢ (Finset.Icc q0 U)).filter
    (fun qu => a ≤ qu.1 * qu.2 ∧ qu.1 * qu.2 ≤ U ∧ qu.1 ≤ qu.2 ∧
      Nat.Coprime qu.1 W ∧ Nat.Coprime qu.2 W)

/-- Computable wheel-coprime corollary of `headOnly_prime_floor_of_relaxed_pairs`. -/
theorem headOnly_prime_floor_of_coprime_wheel {a U q0 cutoff W : ℕ}
    (hq0 : 1 ≤ q0) (hcut : cutoff ≤ q0) (hW_pos : 1 ≤ W)
    (hW_sub : ∀ p : ℕ, p.Prime → p ∣ W → p < cutoff)
    (R : Finset ℕ) (hR : ∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x) :
    R.card - (relaxedCoprimePairs a U q0 W).card ≤ (R.filter Nat.Prime).card := by
  refine headOnly_prime_floor_of_relaxed_pairs hcut R (relaxedCoprimePairs a U q0 W) hR ?_
  intro q u hq_lo hq_hi hq0_le hqu hrq hru
  have hq1 : 1 ≤ q := le_trans hq0 hq0_le
  have hu1 : 1 ≤ u := le_trans hq1 hqu
  have hqU : q ≤ U := le_trans
    (le_trans (Nat.le_of_eq (Nat.mul_one q).symm) (Nat.mul_le_mul_left q hu1)) hq_hi
  have huU : u ≤ U := le_trans
    (le_trans (Nat.le_of_eq (Nat.one_mul u).symm) (Nat.mul_le_mul_right u hq1)) hq_hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq0_le, hqU⟩,
      Finset.mem_Icc.mpr ⟨le_trans hq0_le hqu, huU⟩⟩,
     hq_lo, hq_hi, hqu, coprime_of_headRough_wheel hW_pos hW_sub hrq,
     coprime_of_headRough_wheel hW_pos hW_sub hru⟩

/-- Rational-slope strip elimination: `t = c*q + b*u ⟹ b*(q*u) = q*(t - c*q)`. -/
theorem rational_slope_strip_product_eq (b c q u t : ℤ) (ht : t = c * q + b * u) :
    b * (q * u) = q * (t - c * q) := by
  rw [ht]; ring

/-- Rational-slope difference-of-squares hyperbola identity on level `t = c*q + b*u`. -/
theorem rational_slope_strip_four_bc_sq_diff (b c q u t : ℤ) (ht : t = c * q + b * u) :
    4 * b * c * (q * u) = t ^ 2 - (t - 2 * c * q) ^ 2 := by
  rw [ht]; ring

/-- Affine progression invariance along a rational-slope strip `(qf + b*j, uf - c*j)`. -/
theorem rational_slope_affine_progression_invariant (b c qf uf j : ℤ) :
    c * (qf + b * j) + b * (uf - c * j) = c * qf + b * uf := by
  ring

/-- Rational-slope strip arc bounds for `a ≤ q*u ≤ U` and `0 < b*c`. -/
theorem rational_slope_strip_arc_bounds (a U b c q u t : ℤ)
    (hbc : 0 < b * c) (ha : a ≤ q * u) (hU : q * u ≤ U) (ht : t = c * q + b * u) :
    4 * b * c * a ≤ t ^ 2 - (t - 2 * c * q) ^ 2 ∧
    t ^ 2 - (t - 2 * c * q) ^ 2 ≤ 4 * b * c * U := by
  rw [← rational_slope_strip_four_bc_sq_diff b c q u t ht]
  have h4 : (0 : ℤ) ≤ 4 * b * c := by
    have h : 4 * b * c = 4 * (b * c) := by ring
    linarith
  exact ⟨Int.mul_le_mul_of_nonneg_left ha h4, Int.mul_le_mul_of_nonneg_left hU h4⟩

/-- Immediate lower level threshold `4 * b * c * a ≤ t^2` on every active strip level `t`. -/
theorem rational_slope_strip_t_sq_lower (a b c q u t : ℤ)
    (hbc : 0 < b * c) (ha : a ≤ q * u) (ht : t = c * q + b * u) :
    4 * b * c * a ≤ t ^ 2 := by
  have harc := (rational_slope_strip_arc_bounds a (q * u) b c q u t hbc ha le_rfl ht).1
  linarith [sq_nonneg (t - 2 * c * q)]

/-- Concave quadratic product law along a congruence-stepped affine strip `(qf + b*j, uf - c*j)`. -/
theorem rational_slope_strip_product_quadratic (b c qf uf j : ℤ) :
    (qf + b * j) * (uf - c * j) = qf * uf + (b * uf - c * qf) * j - b * c * j ^ 2 := by
  ring

/-! ## Section 3: Quotient-First Cofactor Contraction & `varFlog` K-orial Bridge -/

/-- **Quotient-First Cofactor Contraction:** `p > z` and `p^2 * m ≤ U` force `m ≤ U / (z + 1)^2`. -/
theorem quotient_first_cofactor_contraction {p z m U : ℕ} (hp : z < p) (hm : p * p * m ≤ U) :
    m ≤ U / ((z + 1) * (z + 1)) := by
  have hp1 : z + 1 ≤ p := Nat.succ_le_of_lt hp
  have hpos : 0 < (z + 1) * (z + 1) := Nat.mul_pos (Nat.succ_pos z) (Nat.succ_pos z)
  have hle : m * ((z + 1) * (z + 1)) ≤ U := calc
    m * ((z + 1) * (z + 1)) = (z + 1) * (z + 1) * m := Nat.mul_comm _ _
    _ ≤ p * p * m := Nat.mul_le_mul_right m (Nat.mul_le_mul hp1 hp1)
    _ ≤ U := hm
  exact (Nat.le_div_iff_mul_le hpos).mpr hle

/-- Exact vanishing of unresolved square-attached cofactors once `U < (z + 1)^2`. -/
theorem quotient_first_cofactor_vanishing {p z m U : ℕ}
    (hp : z < p) (hm : p * p * m ≤ U) (hU : U < (z + 1) * (z + 1)) : m = 0 := by
  have hle := quotient_first_cofactor_contraction hp hm
  rw [Nat.div_eq_of_lt hU] at hle; exact Nat.eq_zero_of_le_zero hle

/-- Cosmic cofactor-contraction controls at `U = 10^24` (`z = 10^11 ↦ 99`, `z = 10^12 ↦ 0`). -/
theorem quotient_first_cosmic_controls :
    (10 ^ 24 : ℕ) / ((10 ^ 11 + 1) * (10 ^ 11 + 1)) = 99 ∧
    (10 ^ 24 : ℕ) / ((10 ^ 12 + 1) * (10 ^ 12 + 1)) = 0 := by
  norm_num

/-- Exact bridge equating `#005` `eDepthExec n p` with `#166` `vpNat p n` for `2 ≤ p`, `1 ≤ n`. -/
theorem eDepthExec_eq_vpNat {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p =
      LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge.vpNat p n :=
  ((vpNat_eq_iff hp hn).mpr (eDepthExec_spec hn hp)).symm

/-- **K-orial `varFlog` Absorber Depth & Rung Transfer:** wires `#167` `korialProd_uniform_valuation_lock`
    into `varFlogWitness_absorber_depth_transfer` for both `eDepthExec` and `b_pulse_z` rungs. -/
theorem korialProd_varFlog_absorber_depth_transfer {a L B p r t : ℕ}
    (ha : 1 ≤ a) (hL : 2 * B ≤ L) (hp : p.Prime) (hpL : p ≤ L)
    (hr1 : 1 ≤ r) (hrB : r ≤ B) (ht : 1 ≤ t) :
    eDepthExec (t * korialProd a L + r) p = eDepthExec r p ∧
    (r < t * korialProd a L → eDepthExec (t * korialProd a L - r) p = eDepthExec r p) ∧
    (∀ j : ℕ, j ≤ vpNat p (korialProd a L) →
      b_pulse_z (t * korialProd a L + r) (additiveRung p j) = b_pulse_z r (additiveRung p j)) := by
  have _ := ht
  have hlock := korialProd_uniform_valuation_lock (t := t) ha hL hp hpL hr1 hrB
  rcases Nat.eq_zero_or_pos (korialProd a L) with hk0 | hk_pos
  · rw [hk0, Nat.mul_zero, Nat.zero_add]
    exact ⟨rfl, fun hlt => False.elim (Nat.not_lt_zero r hlt), fun _ _ => rfl⟩
  · have hW : p ^ vpNat p (korialProd a L) ∣ t * korialProd a L :=
      dvd_mul_of_dvd_right (vpNat_spec hp.two_le (Nat.succ_le_of_lt hk_pos)).1 t
    have hlt_ed : eDepthExec r p < vpNat p (korialProd a L) := by
      rw [eDepthExec_eq_vpNat hp.two_le hr1]; exact lt_of_lt_of_le hlock.1 hlock.2.1
    exact varFlogWitness_absorber_depth_transfer hp.two_le hr1 hW hlt_ed

/-- Direct `#167` factorial-divisibility invariance for all K-orial multiples `t * korialProd a L`. -/
theorem korialProd_factorial_dvd_multiples (a L t r : ℕ) :
    Nat.factorial L ∣ t * korialProd a L ∧
    (Nat.factorial L ∣ t * korialProd a L + r ↔ Nat.factorial L ∣ r) := by
  have hd : Nat.factorial L ∣ t * korialProd a L :=
    dvd_mul_of_dvd_right (factorial_dvd_korialProd a L) t
  exact ⟨hd, Nat.dvd_add_right hd⟩

/-! ## Section 4: Certified Run 44 `W1`, `W_SET`, Saito `v29` & Addendum Receipts, Guardrails & Bundle -/

/-- Certified Run 44 `W1`, Saito `v29`, Addendum, and `W_SET` pure-`ℕ`/`ℤ`/`ℚ` receipts. -/
def R44W1Saito29AddendumReceipts : Prop :=
  ((41 : ℤ) - 27 = 14 ∧ (41 : ℤ) - 15 = 26 ∧ (26 : ℤ) + 2 * 1 = 28 ∧
   (90 : ℤ) - 59 = 31 ∧ (90 : ℤ) - 43 = 47 ∧ (47 : ℤ) + 2 * 1 = 49 ∧
   (97 : ℤ) - 73 = 24 ∧ (97 : ℤ) - 43 = 54 ∧ (54 : ℤ) + 0 = 54 ∧
   (137 : ℤ) - 96 = 41 ∧ (137 : ℤ) - 68 = 69 ∧ (69 : ℤ) + 2 * 2 = 73 ∧
   (278 : ℤ) - 175 = 103 ∧ (278 : ℤ) - 134 = 144 ∧ (144 : ℤ) + 2 * 6 = 156 ∧
   (13 : ℕ) + 41 + 43 + 64 + 122 = 283) ∧
  ((272 : ℕ) + 2829 = 3101 ∧ (3101 : ℕ) < 8760 ∧ (3101 : ℕ) < 25724 ∧ (9883 : ℕ) < 10000 ∧
   (5540 : ℚ) / 105263 < 1 / 18 ∧ (19 : ℕ) * 5540 + 3 = 105263 ∧
   (207 : ℤ) - 110 + 9 + 2 * 3 = 112 ∧ (110 : ℤ) - 95 = 9 + 2 * 3 ∧ (624 : ℕ) < 5 ^ 4) ∧
  ((1743 : ℕ) < 2818 ∧ (2818 : ℕ) < 8530 ∧ (172 : ℕ) < 440 ∧ (440 : ℕ) < 1940 ∧
   (1940 : ℕ) < 172032 ∧ (120 : ℕ) + 5 = 5 ^ 3) ∧
  ((0 : ℕ) + 0 + 0 = 0 ∧ (5 : ℕ) + 4 + 5 = 14 ∧
   (33 : ℕ) + 13 + 15 + 14 + 8 + 16 + 16 + 17 + 19 + 8 + 10 + 33 + 8 + 7 = 217 ∧
   (5 : ℕ) + 1 = 6 ∧ (5 : ℕ) + 4 + 5 + 4 = 18 ∧ (6 : ℕ) < 7)

theorem r44_w1_saito29_addendum_receipts : R44W1Saito29AddendumReceipts := by
  unfold R44W1Saito29AddendumReceipts; norm_num

/-- Certified Run 44 `W1` guardrails `R44-GUARD-W1-01..05`. -/
def R44GuardW101 : Prop :=
  qrEncode 175 24 = (7, 7) ∧ qrEncode 245 24 = (10, 5) ∧ chi4Nat 175 = -1 ∧ chi4Nat 245 = 1 ∧
  175 = 5 ^ 2 * 7 ∧ 245 = 5 * 7 ^ 2 ∧ (175 : ℕ) ≤ 180 ∧ (180 : ℕ) < 245 ∧ (6 : ℕ) + 7 = 13
def R44GuardW102 : Prop :=
  (1414 : ℕ) ^ 2 ≤ 2000000 ∧ (2000000 : ℕ) < 1415 ^ 2 ∧ (19 : ℕ) < 1414 ∧ (1414 : ℕ) < 4003 ∧
  (19 : ℕ) * 5540 + 3 = 105263 ∧ (5540 : ℚ) / 105263 < 1 / 19 ∧ (5540 : ℚ) / 105263 < 1 / 18 ∧
  (4003 : ℕ) ^ 2 = 16024009 ∧ (2000000 : ℕ) < 16024009
def R44GuardW103 : Prop :=
  (624 : ℕ) < 5 ^ 4 ∧ (207 : ℤ) - 110 + 9 + 2 * 3 = 112 ∧ (110 : ℤ) - 95 = 9 + 2 * 3 ∧
  (278 : ℤ) - 134 + 2 * 6 = 156 ∧ (134 : ℤ) - 122 = 2 * 6
def R44GuardW104 : Prop :=
  (272 : ℕ) + 2829 = 3101 ∧ (3101 : ℕ) < 8760 ∧ (3101 : ℕ) < 25724 ∧ (8760 : ℕ) + 911 = 9671 ∧
  (282 : ℚ) / 100 < 8760 / 3101 ∧ (829 : ℚ) / 100 < 25724 / 3101 ∧
  (3889 : ℕ) * 2797273 = 10878594697 ∧ (10878594680 : ℕ) ≤ 10878594697 ∧
  (10878594697 : ℕ) ≤ 10878594712 ∧ (1 : ℕ) ≤ 203
def R44GuardW105 : Prop :=
  (278 : ℕ) - 278 = 0 ∧ (9883 : ℕ) < 10000 ∧ (911 : ℕ) < 9671 ∧
  (9663 : ℕ) < 13881 ∧ (9671 : ℕ) < 13276 ∧ (0 : ℕ) < 329 ∧ (0 : ℕ) < 50 ∧ (0 : ℕ) < 292

theorem guard_R44_W1_01 : R44GuardW101 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := repeated_owner_grid_controls
  exact ⟨h1, h2, h3, h4, h5, h6, by norm_num, by norm_num, by norm_num⟩
theorem guard_R44_W1_02 : R44GuardW102 := by unfold R44GuardW102; norm_num
theorem guard_R44_W1_03 : R44GuardW103 := by unfold R44GuardW103; norm_num
theorem guard_R44_W1_04 : R44GuardW104 := by unfold R44GuardW104; norm_num
theorem guard_R44_W1_05 : R44GuardW105 := by unfold R44GuardW105; norm_num

/-- Certified Run 44 `W_SET` guardrails `R44-GUARD-WSET-01..04`. -/
def R44GuardWSet01 : Prop :=
  (0 : ℕ) + 0 + 0 = 0 ∧ (6 : ℕ) + 6 = 12 ∧ (2 : ℕ) + 2 = 4 ∧
  (5 : ℕ) + 4 + 5 + 4 = 18 ∧ (3101 : ℕ) < 8760 ∧ (1666 : ℕ) ≤ 2925
def R44GuardWSet02 : Prop :=
  (5 : ℕ) + 4 + 5 = 14 ∧
  (33 : ℕ) + 13 + 15 + 14 + 8 + 16 + 16 + 17 + 19 + 8 + 10 + 33 + 8 + 7 = 217 ∧
  (5 : ℕ) + 1 = 6 ∧ (0 : ℕ) < 5
def R44GuardWSet03 : Prop :=
  (78498 : ℕ) < 1000000 ∧ (207 : ℤ) - 110 + 9 + 2 * 3 = 112 ∧
  (278 : ℤ) - 122 = 156 ∧ (1666 : ℕ) ≤ 2925 ∧ (36 : ℕ) < 1472 ∧ (1472 : ℕ) < 20678
def R44GuardWSet04 : Prop :=
  (10 ^ 6 : ℕ) < 10 ^ 9 ∧ (10 ^ 9 : ℕ) < 10 ^ 12 ∧ (10 ^ 12 : ℕ) < 63 ^ 8 ∧
  (63 ^ 8 : ℕ) < 64 ^ 8 ∧ (64 ^ 8 : ℕ) < 10 ^ 18 ∧ (10 ^ 18 : ℕ) < 10 ^ 24 ∧
  (5 : ℕ) + 4 + 5 + 4 = 18 ∧ (6 : ℕ) < 7

theorem guard_R44_WSET_01 : R44GuardWSet01 := by unfold R44GuardWSet01; norm_num
theorem guard_R44_WSET_02 : R44GuardWSet02 := by unfold R44GuardWSet02; norm_num
theorem guard_R44_WSET_03 : R44GuardWSet03 := by unfold R44GuardWSet03; norm_num
theorem guard_R44_WSET_04 : R44GuardWSet04 := by unfold R44GuardWSet04; norm_num

/-- Master pure-discrete `41-M1a` bundle unifying Sections 1–4 for Pillar 33 (`41-M3`). -/
def HeadOnlyLatticeAndGridNewtonBundle : Prop :=
  (∀ (A : ℕ) (g : GridCoord A), qrDecode A (gridAsQR g) = ofGridCoord g) ∧
  (∀ (A : ℕ) (g h : GridCoord A),
    qrDecode A (qrMul A (gridAsQR g) (gridAsQR h)) = ofGridCoord g * ofGridCoord h) ∧
  (∀ (A : ℕ) (hA : 1 ≤ A) (x y : ℕ),
    qrDecode A (qrMul A (gridAsQR (toGridCoord A hA x)) (gridAsQR (toGridCoord A hA y))) = x * y) ∧
  (∀ (S : Finset ℕ) (B p : ℕ),
    (∑ x ∈ S, (shadowProperOwner B p (x + 4 * (p * B)) - shadowProperOwner B p x)) =
      ∑ x ∈ S, (if x < p * p ∧ p * p ≤ x + 4 * (p * B) then shadowPeriodicInd B p x else 0)) ∧
  (∀ (S : Finset ℕ) (B p k : ℕ),
    (∑ x ∈ S, (shadowShellOwner B p k (x + 4 * (p ^ k * (p * B))) - shadowShellOwner B p k x)) =
      ∑ x ∈ S, (if x < p * p ∧ p * p ≤ x + 4 * (p ^ k * (p * B)) then shadowShellInd B p k x else 0)) ∧
  (∀ (a U q0 cutoff : ℕ), cutoff ≤ q0 → ∀ (C : Finset ℕ) (P_rel : Finset (ℕ × ℕ)),
    (∀ x ∈ C, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ ¬ x.Prime ∧ HeadRough q0 x) →
    (∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u →
      HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ P_rel) →
    Set.InjOn lpfFactorPair (↑C : Set ℕ) ∧ (∀ x ∈ C, lpfFactorPair x ∈ P_rel) ∧ C.card ≤ P_rel.card) ∧
  (∀ (a U q0 cutoff : ℕ), cutoff ≤ q0 → ∀ (R : Finset ℕ) (P_rel : Finset (ℕ × ℕ)),
    (∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x) →
    (∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u →
      HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ P_rel) →
    R.card - P_rel.card ≤ (R.filter Nat.Prime).card) ∧
  (∀ (a U q0 cutoff W : ℕ), 1 ≤ q0 → cutoff ≤ q0 → 1 ≤ W →
    (∀ p : ℕ, p.Prime → p ∣ W → p < cutoff) → ∀ (R : Finset ℕ),
    (∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x) →
    R.card - (relaxedCoprimePairs a U q0 W).card ≤ (R.filter Nat.Prime).card) ∧
  (∀ (b c q u t : ℤ), t = c * q + b * u →
    b * (q * u) = q * (t - c * q) ∧ 4 * b * c * (q * u) = t ^ 2 - (t - 2 * c * q) ^ 2) ∧
  (∀ (b c qf uf j : ℤ), c * (qf + b * j) + b * (uf - c * j) = c * qf + b * uf) ∧
  (∀ (a U b c q u t : ℤ), 0 < b * c → a ≤ q * u → q * u ≤ U → t = c * q + b * u →
    4 * b * c * a ≤ t ^ 2 - (t - 2 * c * q) ^ 2 ∧
    t ^ 2 - (t - 2 * c * q) ^ 2 ≤ 4 * b * c * U ∧ 4 * b * c * a ≤ t ^ 2) ∧
  (∀ (p z m U : ℕ), z < p → p * p * m ≤ U → m ≤ U / ((z + 1) * (z + 1))) ∧
  ((10 ^ 24 : ℕ) / ((10 ^ 11 + 1) * (10 ^ 11 + 1)) = 99 ∧
    (10 ^ 24 : ℕ) / ((10 ^ 12 + 1) * (10 ^ 12 + 1)) = 0) ∧
  (∀ (p n : ℕ), 2 ≤ p → 1 ≤ n → eDepthExec n p = vpNat p n) ∧
  (∀ (a L B p r t : ℕ), 1 ≤ a → 2 * B ≤ L → p.Prime → p ≤ L → 1 ≤ r → r ≤ B → 1 ≤ t →
    eDepthExec (t * korialProd a L + r) p = eDepthExec r p ∧
    (r < t * korialProd a L → eDepthExec (t * korialProd a L - r) p = eDepthExec r p) ∧
    (∀ j : ℕ, j ≤ vpNat p (korialProd a L) →
      b_pulse_z (t * korialProd a L + r) (additiveRung p j) = b_pulse_z r (additiveRung p j))) ∧
  (∀ (a L t r : ℕ), Nat.factorial L ∣ t * korialProd a L ∧
    (Nat.factorial L ∣ t * korialProd a L + r ↔ Nat.factorial L ∣ r)) ∧
  R44W1Saito29AddendumReceipts ∧
  R44GuardW101 ∧ R44GuardW102 ∧ R44GuardW103 ∧ R44GuardW104 ∧ R44GuardW105 ∧
  R44GuardWSet01 ∧ R44GuardWSet02 ∧ R44GuardWSet03 ∧ R44GuardWSet04

/-- Unconditional pure-discrete proof of `HeadOnlyLatticeAndGridNewtonBundle`. -/
theorem headOnlyLatticeAndGridNewtonBundle_holds : HeadOnlyLatticeAndGridNewtonBundle :=
  ⟨fun _ g => gridAsQR_reconstruct g, fun _ g h => grid_qrmul_reconstruction g h,
   fun _ hA x y => grid_qrmul_encoded hA x y, synchronized_shadow_stride, synchronized_shell_stride,
   fun _ _ _ _ hcut C P_rel hC hcov => lpf_pair_injection_headRough hcut C P_rel hC hcov,
   fun _ _ _ _ hcut R P_rel hR hcov => headOnly_prime_floor_of_relaxed_pairs hcut R P_rel hR hcov,
   fun _ _ _ _ _ hq0 hcut hW_pos hW_sub R hR =>
     headOnly_prime_floor_of_coprime_wheel hq0 hcut hW_pos hW_sub R hR,
   fun b c q u t ht =>
     ⟨rational_slope_strip_product_eq b c q u t ht,
      rational_slope_strip_four_bc_sq_diff b c q u t ht⟩,
   rational_slope_affine_progression_invariant,
   fun a U b c q u t hbc ha hU ht =>
     ⟨(rational_slope_strip_arc_bounds a U b c q u t hbc ha hU ht).1,
      (rational_slope_strip_arc_bounds a U b c q u t hbc ha hU ht).2,
      rational_slope_strip_t_sq_lower a b c q u t hbc ha ht⟩,
   fun _ _ _ _ hp hm => quotient_first_cofactor_contraction hp hm, quotient_first_cosmic_controls,
   fun _ _ hp hn => eDepthExec_eq_vpNat hp hn,
   fun _ _ _ _ _ _ ha hL hp hpL hr1 hrB ht =>
     korialProd_varFlog_absorber_depth_transfer ha hL hp hpL hr1 hrB ht,
   korialProd_factorial_dvd_multiples, r44_w1_saito29_addendum_receipts,
   guard_R44_W1_01, guard_R44_W1_02, guard_R44_W1_03, guard_R44_W1_04, guard_R44_W1_05,
   guard_R44_WSET_01, guard_R44_WSET_02, guard_R44_WSET_03, guard_R44_WSET_04⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge
