module

public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Topologies.SignedCoordinateGridTopology
public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
open ExactFlickerTheorem.Topologies.PrimeModularSignatures (mod12UnitRailsFinset)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge

/-!
# 2D Imaginary Coordinate Grids, Wave-Shear Witness & HNF Lattice Bridge (`LAW-4` Pure Discrete)

Pure-discrete algebraic bridge (`0` `ℝ`/`ℂ` imports) extending `#010` (`GridCoord`), `#013`
(`WaveShearQuotientWitness`), and `SignedGridCoord` onto `ℤ[i]`, `ℤ[ω]`, rational axis boxes,
and non-UFD Hermite Normal Form (`IdealHNF`) lattice tiles:
1. **`GaussGridCoord` (`ℤ[i]`):** Voronoi wave-slot grid (`2 N(r) ≤ N(A)`, `!0`-totalized) and
   exact segment transport `(j, t) ↦ (j + h, t - h * γ)`.
2. **`GaussWaveShearQuotientWitness`:** `GUARD-44` coordinate-complete Gaussian witness,
   `gauss_zeroFiberHit_iff_dvd`, Wave-0 coprime slot freeze, and exact quotient-carry identity.
3. **`EisenGridCoord` (`ℤ[ω]`):** hexagonal Voronoi grid (`3 N(r) ≤ N(A)`, `!0`-totalized),
   segment transport, Wave-0 slot freeze, and Mod-12 `(χ₋₄, χ₋₃)` 6-rail compatibility.
4. **Rational-Anchor & HNF Tile Bridges:** `GaussAxisBoxCoord N` Voronoi-to-box shift, exact real-axis
   (`im = 0`) agreement with `GridCoord N` and `SignedGridCoord N`, `hnfQuotientTile`, and
   constructive `!0`-safe `hnfLatticeReduce`.
-/

-- ============================================================================
-- SECTION 1: GAUSSIAN COORDINATE GRID (`GaussGridCoord`) & WAVE TRANSPORT
-- ============================================================================

/-- `!0`-totalized 2D Gaussian Voronoi coordinate grid `(t_wave, r_slot)` over anchor `A : GaussInt`. -/
structure GaussGridCoord (A : GaussInt) where
  t_wave : GaussInt
  r_slot : GaussInt
  h_valid : (A = 0 ∧ t_wave = 0 ∧ r_slot = 0) ∨
    (A ≠ 0 ∧ 2 * gaussNormSq r_slot ≤ gaussNormSq A)
  deriving DecidableEq, Repr

/-- Totalized encoder from `α : GaussInt` into `GaussGridCoord A` (`!0` absorbs `A = 0`). -/
def toGaussGridCoord (A α : GaussInt) : GaussGridCoord A :=
  if hA : A = 0 then
    ⟨0, 0, Or.inl ⟨hA, rfl, rfl⟩⟩
  else
    let sig := gaussQRSignature α A
    ⟨sig.quotient, sig.remainder, Or.inr ⟨hA, gaussQRSignature_normSq_bound α A⟩⟩

/-- Exact Gaussian reconstruction `A * t_wave + r_slot`. -/
def ofGaussGridCoord {A : GaussInt} (c : GaussGridCoord A) : GaussInt :=
  A * c.t_wave + c.r_slot

theorem toGaussGridCoord_zero_anchor (α : GaussInt) :
    toGaussGridCoord 0 α = ⟨0, 0, Or.inl ⟨rfl, rfl, rfl⟩⟩ := by
  unfold toGaussGridCoord
  split_ifs with h0
  · rfl
  · exact False.elim (h0 rfl)

theorem ofGaussGridCoord_toGaussGridCoord {A : GaussInt} (hA : A ≠ 0) (α : GaussInt) :
    ofGaussGridCoord (toGaussGridCoord A α) = α := by
  unfold ofGaussGridCoord toGaussGridCoord
  split_ifs with h0
  · exact False.elim (hA h0)
  · dsimp only
    rw [mul_comm A _]
    exact gaussQRSignature_reconstruct hA

/-- 2D Gaussian segment coordinate transport `(j, t) ↦ (j + h, t - h * γ)`. -/
def transportGaussWaveCosetPair (γ j t h : GaussInt) : GaussInt × GaussInt :=
  (j + h, t - h * γ)

theorem transportGaussWaveCosetPair_invariant (γ j t h : GaussInt) :
    let p := transportGaussWaveCosetPair γ j t h
    γ * p.1 + p.2 = γ * j + t := by
  unfold transportGaussWaveCosetPair
  dsimp only
  ring

theorem transportGaussWaveCosetPair_grid_invariant (W γ j t h u : GaussInt) :
    let p := transportGaussWaveCosetPair γ j t h
    p.1 * (γ * W) + p.2 * W + u = j * (γ * W) + t * W + u := by
  unfold transportGaussWaveCosetPair
  dsimp only
  ring

-- ============================================================================
-- SECTION 2: GAUSSIAN WAVE-SHEAR QUOTIENT WITNESS & CARRY IDENTITY
-- ============================================================================

/-- `GUARD-44` coordinate-complete Gaussian Wave-Shear Quotient Witness binding
    `(A, t_wave, r_slot)` and `(δ, u_cof, rem)` via `A * t_wave + r_slot = δ * u_cof + rem`. -/
structure GaussWaveShearQuotientWitness where
  A : GaussInt
  t_wave : GaussInt
  r_slot : GaussInt
  δ : GaussInt
  u_cof : GaussInt
  rem : GaussInt
  hA : A ≠ 0
  hδ : δ ≠ 0
  hr_bound : 2 * gaussNormSq r_slot ≤ gaussNormSq A
  hrem_bound : 2 * gaussNormSq rem ≤ gaussNormSq δ
  h_grid_eq : A * t_wave + r_slot = δ * u_cof + rem
  deriving DecidableEq, Repr

def GaussWaveShearQuotientWitness.cardinal (W : GaussWaveShearQuotientWitness) : GaussInt :=
  W.A * W.t_wave + W.r_slot

def GaussWaveShearQuotientWitness.isZeroFiberHit (W : GaussWaveShearQuotientWitness) : Prop :=
  W.rem = 0 ∧ W.cardinal = W.δ * W.u_cof

theorem mkGaussWaveShearQuotientWitness (A : GaussInt) (hA : A ≠ 0)
    (δ : GaussInt) (hδ : δ ≠ 0) (α : GaussInt) :
    ∃ W : GaussWaveShearQuotientWitness,
      W.A = A ∧ W.δ = δ ∧ W.cardinal = α ∧
      W.t_wave = (toGaussGridCoord A α).t_wave ∧
      W.r_slot = (toGaussGridCoord A α).r_slot ∧
      W.u_cof = (gaussQRSignature α δ).quotient ∧
      W.rem = (gaussQRSignature α δ).remainder := by
  set c := toGaussGridCoord A α
  set sig := gaussQRSignature α δ
  have hc_bd : 2 * gaussNormSq c.r_slot ≤ gaussNormSq A := by
    rcases c.h_valid with ⟨h0, _⟩ | ⟨_, hbd⟩
    · exact False.elim (hA h0)
    · exact hbd
  have hrec_A : A * c.t_wave + c.r_slot = α := ofGaussGridCoord_toGaussGridCoord hA α
  have hrec_δ : δ * sig.quotient + sig.remainder = α := by
    rw [mul_comm δ _]
    exact gaussQRSignature_reconstruct hδ
  refine ⟨{
    A := A
    t_wave := c.t_wave
    r_slot := c.r_slot
    δ := δ
    u_cof := sig.quotient
    rem := sig.remainder
    hA := hA
    hδ := hδ
    hr_bound := hc_bd
    hrem_bound := gaussQRSignature_normSq_bound α δ
    h_grid_eq := hrec_A.trans hrec_δ.symm
  }, rfl, rfl, hrec_A, rfl, rfl, rfl, rfl⟩

theorem gauss_zeroFiberHit_iff_dvd (W : GaussWaveShearQuotientWitness) :
    W.isZeroFiberHit ↔ W.δ ∣ W.cardinal := by
  unfold GaussWaveShearQuotientWitness.isZeroFiberHit GaussWaveShearQuotientWitness.cardinal
  constructor
  · rintro ⟨_, hcard⟩
    exact ⟨W.u_cof, hcard⟩
  · rintro ⟨k, hk⟩
    have hrem_eq : W.rem = W.δ * (k - W.u_cof) := by
      have hg : W.A * W.t_wave + W.r_slot = W.δ * W.u_cof + W.rem := W.h_grid_eq
      calc W.rem = (W.δ * W.u_cof + W.rem) - W.δ * W.u_cof := by ring
        _ = (W.A * W.t_wave + W.r_slot) - W.δ * W.u_cof := by rw [hg]
        _ = W.δ * k - W.δ * W.u_cof := by rw [hk]
        _ = W.δ * (k - W.u_cof) := by ring
    have hk0 : k - W.u_cof = 0 := by
      by_contra hne
      have hk1 : 1 ≤ gaussNormSq (k - W.u_cof) := (gaussNormSq_pos_iff _).mpr hne
      have hδ_pos : 0 < gaussNormSq W.δ := (gaussNormSq_pos_iff W.δ).mpr W.hδ
      have hns : gaussNormSq W.rem = gaussNormSq W.δ * gaussNormSq (k - W.u_cof) := by
        rw [hrem_eq, gaussNormSq_mul]
      have hle : gaussNormSq W.δ ≤ gaussNormSq W.rem := by
        rw [hns]
        exact le_mul_of_one_le_right hδ_pos.le hk1
      linarith [W.hrem_bound]
    have hr0 : W.rem = 0 := by rw [hrem_eq, hk0, mul_zero]
    refine ⟨hr0, ?_⟩
    rw [W.h_grid_eq, hr0, add_zero]

theorem gauss_wave0_coprime_slot_freeze {A t r π : GaussInt} (hπA : π ∣ A) :
    π ∣ A * t + r ↔ π ∣ r := by
  rcases hπA with ⟨q, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - q * t, ?_⟩
    calc r = (π * q) * t + r - π * (q * t) := by ring
      _ = π * k - π * (q * t) := by rw [hk]
      _ = π * (k - q * t) := by ring
  · rintro ⟨k, hk⟩
    exact ⟨q * t + k, by rw [hk]; ring⟩

theorem gaussQRSignature_add_mul {A q x : GaussInt} (hA : A ≠ 0) :
    gaussQRSignature (A * q + x) A =
      ⟨q + (gaussQRSignature x A).quotient, (gaussQRSignature x A).remainder⟩ := by
  unfold gaussQRSignature
  rw [ite_eq_right hA, ite_eq_right hA]
  dsimp only
  set D : ℤ := gaussNormSq A
  have hD : 0 < D := (gaussNormSq_pos_iff A).mpr hA
  have h2D_ne : 2 * D ≠ 0 := by linarith
  have hmul_conj : A * gaussConj A = ⟨D, 0⟩ := by
    ext
    · simp only [gauss_mul_re, gaussConj, D, gaussNormSq]; ring
    · simp only [gauss_mul_im, gaussConj]; ring
  have hp_eq : (A * q + x) * gaussConj A = q * ⟨D, 0⟩ + x * gaussConj A := by
    calc (A * q + x) * gaussConj A = q * (A * gaussConj A) + x * gaussConj A := by ring
      _ = q * ⟨D, 0⟩ + x * gaussConj A := by rw [hmul_conj]
  have hre : ((A * q + x) * gaussConj A).re = (x * gaussConj A).re + q.re * D := by
    rw [hp_eq]; simp only [gauss_add_re, gauss_mul_re, mul_zero, sub_zero]; ring
  have him : ((A * q + x) * gaussConj A).im = (x * gaussConj A).im + q.im * D := by
    rw [hp_eq]; simp only [gauss_add_im, gauss_mul_im, mul_zero, zero_add]; ring
  have hr_re : roundHalfOpenZ ((A * q + x) * gaussConj A).re D =
      q.re + roundHalfOpenZ (x * gaussConj A).re D := by
    unfold roundHalfOpenZ
    rw [hre]
    have hexp : 2 * ((x * gaussConj A).re + q.re * D) + D =
        (2 * (x * gaussConj A).re + D) + q.re * (2 * D) := by ring
    rw [hexp, Int.add_mul_ediv_right _ _ h2D_ne, add_comm]
  have hr_im : roundHalfOpenZ ((A * q + x) * gaussConj A).im D =
      q.im + roundHalfOpenZ (x * gaussConj A).im D := by
    unfold roundHalfOpenZ
    rw [him]
    have hexp : 2 * ((x * gaussConj A).im + q.im * D) + D =
        (2 * (x * gaussConj A).im + D) + q.im * (2 * D) := by ring
    rw [hexp, Int.add_mul_ediv_right _ _ h2D_ne, add_comm]
  have hq_eq : (⟨roundHalfOpenZ ((A * q + x) * gaussConj A).re D,
        roundHalfOpenZ ((A * q + x) * gaussConj A).im D⟩ : GaussInt) =
      q + ⟨roundHalfOpenZ (x * gaussConj A).re D,
        roundHalfOpenZ (x * gaussConj A).im D⟩ := by
    ext
    · exact hr_re
    · exact hr_im
  rw [hq_eq]
  congr 1
  ring

private lemma toGaussGridCoord_of_ne {A α : GaussInt} (hA : A ≠ 0) :
    (toGaussGridCoord A α).t_wave = (gaussQRSignature α A).quotient ∧
    (toGaussGridCoord A α).r_slot = (gaussQRSignature α A).remainder := by
  unfold toGaussGridCoord
  split_ifs with h0
  · exact False.elim (hA h0)
  · exact ⟨rfl, rfl⟩

theorem gaussWaveShear_quotient_carry_identity {A : GaussInt} (hA : A ≠ 0)
    (t_α r_α t_β r_β : GaussInt) :
    let α := A * t_α + r_α
    let β := A * t_β + r_β
    let c := toGaussGridCoord A (α * β)
    let c_rem := toGaussGridCoord A (r_α * r_β)
    c.t_wave = (A * t_α * t_β + t_α * r_β + r_α * t_β) + c_rem.t_wave ∧
    c.r_slot = c_rem.r_slot ∧
    α * β = A * ((A * t_α * t_β + t_α * r_β + r_α * t_β) + c_rem.t_wave) + c_rem.r_slot := by
  dsimp only
  have hexp : (A * t_α + r_α) * (A * t_β + r_β) =
      A * (A * t_α * t_β + t_α * r_β + r_α * t_β) + r_α * r_β := by ring
  have hsig := gaussQRSignature_add_mul hA (q := A * t_α * t_β + t_α * r_β + r_α * t_β) (x := r_α * r_β)
  have hc1 := toGaussGridCoord_of_ne hA (α := (A * t_α + r_α) * (A * t_β + r_β))
  have hc2 := toGaussGridCoord_of_ne hA (α := r_α * r_β)
  have ht : (toGaussGridCoord A ((A * t_α + r_α) * (A * t_β + r_β))).t_wave =
      (A * t_α * t_β + t_α * r_β + r_α * t_β) + (toGaussGridCoord A (r_α * r_β)).t_wave := by
    rw [hc1.1, hc2.1, hexp, hsig]
  have hr : (toGaussGridCoord A ((A * t_α + r_α) * (A * t_β + r_β))).r_slot =
      (toGaussGridCoord A (r_α * r_β)).r_slot := by
    rw [hc1.2, hc2.2, hexp, hsig]
  refine ⟨ht, hr, ?_⟩
  have hrec := ofGaussGridCoord_toGaussGridCoord hA ((A * t_α + r_α) * (A * t_β + r_β))
  unfold ofGaussGridCoord at hrec
  rw [ht, hr] at hrec
  exact hrec.symm

-- ============================================================================
-- SECTION 3: EISENSTEIN COORDINATE GRID (`EisenGridCoord`) & MOD-12 SPLIT
-- ============================================================================

/-- `!0`-totalized 2D Eisenstein hexagonal Voronoi grid (`3 N(r) ≤ N(A)`). -/
structure EisenGridCoord (A : EisenInt) where
  t_wave : EisenInt
  r_slot : EisenInt
  h_valid : (A = 0 ∧ t_wave = 0 ∧ r_slot = 0) ∨
    (A ≠ 0 ∧ 3 * eisenNormSq r_slot ≤ eisenNormSq A)
  deriving DecidableEq, Repr

def toEisenGridCoord (A α : EisenInt) : EisenGridCoord A :=
  if hA : A = 0 then
    ⟨0, 0, Or.inl ⟨hA, rfl, rfl⟩⟩
  else
    let sig := eisenQRSignature α A
    ⟨sig.quotient, sig.remainder, Or.inr ⟨hA, eisenQRSignature_normSq_bound α A⟩⟩

def ofEisenGridCoord {A : EisenInt} (c : EisenGridCoord A) : EisenInt :=
  A * c.t_wave + c.r_slot

theorem toEisenGridCoord_zero_anchor (α : EisenInt) :
    toEisenGridCoord 0 α = ⟨0, 0, Or.inl ⟨rfl, rfl, rfl⟩⟩ := by
  unfold toEisenGridCoord
  split_ifs with h0
  · rfl
  · exact False.elim (h0 rfl)

theorem ofEisenGridCoord_toEisenGridCoord {A : EisenInt} (hA : A ≠ 0) (α : EisenInt) :
    ofEisenGridCoord (toEisenGridCoord A α) = α := by
  unfold ofEisenGridCoord toEisenGridCoord
  split_ifs with h0
  · exact False.elim (hA h0)
  · dsimp only
    rw [mul_comm A _]
    exact eisenQRSignature_reconstruct hA

def transportEisenWaveCosetPair (γ j t h : EisenInt) : EisenInt × EisenInt :=
  (j + h, t - h * γ)

theorem transportEisenWaveCosetPair_invariant (γ j t h : EisenInt) :
    let p := transportEisenWaveCosetPair γ j t h
    γ * p.1 + p.2 = γ * j + t := by
  unfold transportEisenWaveCosetPair
  dsimp only
  ring

theorem eisen_wave0_coprime_slot_freeze {A t r π : EisenInt} (hπA : π ∣ A) :
    π ∣ A * t + r ↔ π ∣ r := by
  rcases hπA with ⟨q, rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - q * t, ?_⟩
    calc r = (π * q) * t + r - π * (q * t) := by ring
      _ = π * k - π * (q * t) := by rw [hk]
      _ = π * (k - q * t) := by ring
  · rintro ⟨k, hk⟩
    exact ⟨q * t + k, by rw [hk]; ring⟩

/-- Compatibility between `EisenGridCoord`, `GaussGridCoord` ramification norms, and `#012`
    `mod12UnitRailsFinset` separation via `(chi4Int, chi3Int)`. -/
theorem eisenGrid_mod12JointCharSplit_compat :
    (chi4Int 1, chi3Int 1) = (1, 1) ∧
    (chi4Int 5, chi3Int 5) = (1, -1) ∧
    (chi4Int 7, chi3Int 7) = (-1, 1) ∧
    (chi4Int 11, chi3Int 11) = (-1, -1) ∧
    (∀ a ∈ mod12UnitRailsFinset, ∀ b ∈ mod12UnitRailsFinset,
      (chi4Int (a : ℤ), chi3Int (a : ℤ)) = (chi4Int (b : ℤ), chi3Int (b : ℤ)) → a = b) ∧
    gaussNormSq (⟨1, 1⟩ : GaussInt) = 2 ∧
    eisenNormSq (1 - eisenOmega) = 3 := by
  refine ⟨mod12JointCharSplit.1, mod12JointCharSplit.2.1, mod12JointCharSplit.2.2.1,
    mod12JointCharSplit.2.2.2.1, mod12JointCharSplit.2.2.2.2, ?_, ?_⟩
  · unfold gaussNormSq; norm_num
  · unfold eisenNormSq eisenOmega; norm_num

-- ============================================================================
-- SECTION 4: RATIONAL-ANCHOR AXIS BOX (`GaussAxisBoxCoord`) & HNF LATTICE BRIDGE
-- ============================================================================

/-- Non-negative Cartesian axis-box coordinate `(q, r)` over rational anchor `⟨N, 0⟩` (`0 ≤ r.re, r.im < N`). -/
structure GaussAxisBoxCoord (N : ℕ) where
  q : GaussInt
  r : GaussInt
  h_valid : (N = 0 ∧ q = 0 ∧ r = 0) ∨
    (1 ≤ N ∧ 0 ≤ r.re ∧ r.re < (N : ℤ) ∧ 0 ≤ r.im ∧ r.im < (N : ℤ))
  deriving DecidableEq, Repr

def toGaussAxisBoxCoord (N : ℕ) (α : GaussInt) : GaussAxisBoxCoord N :=
  if hN : N = 0 then
    ⟨0, 0, Or.inl ⟨hN, rfl, rfl⟩⟩
  else
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN1
    ⟨⟨α.re / (N : ℤ), α.im / (N : ℤ)⟩,
     ⟨α.re % (N : ℤ), α.im % (N : ℤ)⟩,
     Or.inr ⟨hN1,
       Int.emod_nonneg _ (ne_of_gt hNz), Int.emod_lt_of_pos _ hNz,
       Int.emod_nonneg _ (ne_of_gt hNz), Int.emod_lt_of_pos _ hNz⟩⟩

def ofGaussAxisBoxCoord (N : ℕ) (c : GaussAxisBoxCoord N) : GaussInt :=
  ⟨(N : ℤ), 0⟩ * c.q + c.r

theorem ofGaussAxisBoxCoord_toGaussAxisBoxCoord {N : ℕ} (hN : 1 ≤ N) (α : GaussInt) :
    ofGaussAxisBoxCoord N (toGaussAxisBoxCoord N α) = α := by
  have hN0 : N ≠ 0 := by linarith
  unfold ofGaussAxisBoxCoord toGaussAxisBoxCoord
  split_ifs with h0
  · exact False.elim (hN0 h0)
  · ext
    · simp only [gauss_add_re, gauss_mul_re, zero_mul, sub_zero]
      exact Int.mul_ediv_add_emod α.re (N : ℤ)
    · simp only [gauss_add_im, gauss_mul_im, zero_mul, add_zero]
      exact Int.mul_ediv_add_emod α.im (N : ℤ)

private lemma roundHalfOpenZ_natAnchor_shift {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    roundHalfOpenZ (u * (N : ℤ)) ((N : ℤ) * (N : ℤ)) =
      u / (N : ℤ) + (if 2 * (u % (N : ℤ)) < (N : ℤ) then 0 else 1) := by
  set Nz : ℤ := (N : ℤ)
  have hNz : 0 < Nz := Int.natCast_pos.mpr hN
  set q : ℤ := u / Nz
  set r : ℤ := u % Nz
  have hr0 : 0 ≤ r := Int.emod_nonneg u (ne_of_gt hNz)
  have hrN : r < Nz := Int.emod_lt_of_pos u hNz
  have hdm : Nz * q + r = u := Int.mul_ediv_add_emod u Nz
  set D : ℤ := Nz * Nz
  have hD : 0 < D := mul_pos hNz hNz
  have h2D_ne : 2 * D ≠ 0 := by linarith
  have hexp : 2 * (u * Nz) + D = (2 * r + Nz) * Nz + q * (2 * D) := by
    rw [← hdm]; dsimp only [D]; ring
  unfold roundHalfOpenZ
  rw [hexp, Int.add_mul_ediv_right _ _ h2D_ne]
  by_cases hlt : 2 * r < Nz
  · rw [ite_eq_left hlt, add_zero]
    have h0 : 0 ≤ (2 * r + Nz) * Nz := by nlinarith
    have hlt2 : (2 * r + Nz) * Nz < 2 * D := by dsimp only [D]; nlinarith
    rw [Int.ediv_eq_zero_of_lt h0 hlt2, zero_add]
  · rw [ite_eq_right hlt]
    have hge : 2 * D ≤ (2 * r + Nz) * Nz := by dsimp only [D]; nlinarith
    have hlt4 : (2 * r + Nz) * Nz < 2 * (2 * D) := by dsimp only [D]; nlinarith
    have hsplit : (2 * r + Nz) * Nz = ((2 * r + Nz) * Nz - 2 * D) + 1 * (2 * D) := by ring
    rw [hsplit, Int.add_mul_ediv_right _ _ h2D_ne,
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add, add_comm]

/-- Exact Voronoi-to-AxisBox shift over rational anchor `⟨N, 0⟩` (`1 ≤ N`). -/
theorem toGaussGridCoord_natAnchor_eq_axisBox_shift {N : ℕ} (hN : 1 ≤ N) (α : GaussInt) :
    let v := toGaussGridCoord ⟨(N : ℤ), 0⟩ α
    let b := toGaussAxisBoxCoord N α
    let sx : ℤ := if 2 * b.r.re < (N : ℤ) then 0 else 1
    let sy : ℤ := if 2 * b.r.im < (N : ℤ) then 0 else 1
    v.t_wave = b.q + ⟨sx, sy⟩ ∧
    v.r_slot = b.r - ⟨sx * (N : ℤ), sy * (N : ℤ)⟩ := by
  dsimp only
  have hN0 : N ≠ 0 := by linarith
  have hA0 : (⟨(N : ℤ), 0⟩ : GaussInt) ≠ 0 := by
    intro h0
    have hre := congrArg GaussInt.re h0
    change (N : ℤ) = 0 at hre
    have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    linarith
  set A : GaussInt := ⟨(N : ℤ), 0⟩
  have hns : gaussNormSq A = (N : ℤ) * (N : ℤ) := by unfold gaussNormSq A; ring
  have hconj : α * gaussConj A = ⟨α.re * (N : ℤ), α.im * (N : ℤ)⟩ := by
    ext <;> simp [A, gaussConj]
  have hv_def : (toGaussGridCoord A α).t_wave =
      ⟨roundHalfOpenZ (α.re * (N : ℤ)) ((N : ℤ) * (N : ℤ)),
       roundHalfOpenZ (α.im * (N : ℤ)) ((N : ℤ) * (N : ℤ))⟩ := by
    rw [(toGaussGridCoord_of_ne hA0).1]
    unfold gaussQRSignature
    rw [ite_eq_right hA0]
    dsimp only
    rw [hns, hconj]
  have hb_q : (toGaussAxisBoxCoord N α).q = ⟨α.re / (N : ℤ), α.im / (N : ℤ)⟩ := by
    unfold toGaussAxisBoxCoord; split_ifs with h0; exact absurd h0 hN0; rfl
  have hb_r : (toGaussAxisBoxCoord N α).r = ⟨α.re % (N : ℤ), α.im % (N : ℤ)⟩ := by
    unfold toGaussAxisBoxCoord; split_ifs with h0; exact absurd h0 hN0; rfl
  have hq : (toGaussGridCoord A α).t_wave = (toGaussAxisBoxCoord N α).q +
      ⟨if 2 * (toGaussAxisBoxCoord N α).r.re < (N : ℤ) then 0 else 1,
       if 2 * (toGaussAxisBoxCoord N α).r.im < (N : ℤ) then 0 else 1⟩ := by
    rw [hv_def, hb_q, hb_r]
    ext
    · exact roundHalfOpenZ_natAnchor_shift hN α.re
    · exact roundHalfOpenZ_natAnchor_shift hN α.im
  refine ⟨hq, ?_⟩
  have hrec_v : A * (toGaussGridCoord A α).t_wave + (toGaussGridCoord A α).r_slot = α :=
    ofGaussGridCoord_toGaussGridCoord hA0 α
  have hrec_b : A * (toGaussAxisBoxCoord N α).q + (toGaussAxisBoxCoord N α).r = α :=
    ofGaussAxisBoxCoord_toGaussAxisBoxCoord hN α
  rw [hq] at hrec_v
  have hsame : (toGaussGridCoord A α).r_slot = (toGaussAxisBoxCoord N α).r -
      A * ⟨if 2 * (toGaussAxisBoxCoord N α).r.re < (N : ℤ) then 0 else 1,
           if 2 * (toGaussAxisBoxCoord N α).r.im < (N : ℤ) then 0 else 1⟩ := by
    have hsum : A * ((toGaussAxisBoxCoord N α).q +
          ⟨if 2 * (toGaussAxisBoxCoord N α).r.re < (N : ℤ) then 0 else 1,
           if 2 * (toGaussAxisBoxCoord N α).r.im < (N : ℤ) then 0 else 1⟩) +
        (toGaussGridCoord A α).r_slot =
        A * (toGaussAxisBoxCoord N α).q + (toGaussAxisBoxCoord N α).r :=
      hrec_v.trans hrec_b.symm
    linear_combination hsum
  rw [hsame]
  congr 1
  ext
  · simp only [A, gauss_mul_re, zero_mul, sub_zero, mul_comm]
  · simp only [A, gauss_mul_im, zero_mul, add_zero, mul_comm]

/-- Exact real-axis (`im = 0`) agreement with `#010` `GridCoord N` (`n : ℕ`) and `SignedGridCoord N` (`x : ℤ`). -/
theorem gaussAxisBoxCoord_realAxis_compat {N : ℕ} (hN : 1 ≤ N) (x : ℤ) (n : ℕ) :
    let bx := toGaussAxisBoxCoord N ⟨x, 0⟩
    let sx := toSignedGridCoord N x
    let bn := toGaussAxisBoxCoord N ⟨(n : ℤ), 0⟩
    let gn := toGridCoord N hN n
    (bx.q = ⟨sx.t_wave, 0⟩ ∧ bx.r = ⟨(sx.r_slot : ℤ), 0⟩) ∧
    (bn.q = ⟨(gn.t_wave : ℤ), 0⟩ ∧ bn.r = ⟨(gn.r_slot : ℤ), 0⟩) := by
  have hN0 : N ≠ 0 := by linarith
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have h0_div : (0 : ℤ) / (N : ℤ) = 0 := Int.zero_ediv _
  have h0_mod : (0 : ℤ) % (N : ℤ) = 0 := Int.zero_emod _
  have h_int : ∀ y : ℤ,
      (toGaussAxisBoxCoord N ⟨y, 0⟩).q = ⟨(toSignedGridCoord N y).t_wave, 0⟩ ∧
      (toGaussAxisBoxCoord N ⟨y, 0⟩).r = ⟨((toSignedGridCoord N y).r_slot : ℤ), 0⟩ := fun y => by
    unfold toGaussAxisBoxCoord toSignedGridCoord
    split_ifs with h0
    · exact absurd h0 hN0
    · have hnn : 0 ≤ y % (N : ℤ) := Int.emod_nonneg y (ne_of_gt hNz)
      exact ⟨by ext <;> simp [h0_div], by ext <;> simp [Int.toNat_of_nonneg hnn, h0_mod]⟩
  dsimp only
  have hcompat := toSignedGridCoord_nonneg_compat hN n
  have hn_box := h_int (n : ℤ)
  exact ⟨h_int x, ⟨by rw [hn_box.1, hcompat.1], by rw [hn_box.2, hcompat.2]⟩⟩

/-- Canonical quotient fundamental tile `[0, I.a) × [0, I.c)` for a non-UFD `IdealHNF D`. -/
def hnfQuotientTile {D : ℕ} (I : IdealHNF D) : Finset (ℕ × ℕ) :=
  Finset.range I.a ×ˢ Finset.range I.c

theorem hnfQuotientTile_card {D : ℕ} (I : IdealHNF D) :
    (hnfQuotientTile I).card = idealNorm I := by
  unfold hnfQuotientTile idealNorm
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- Constructive `!0`-safe HNF lattice reduction decomposing `(x, y) : ℤ × ℤ` as
    `q_y * (I.b, I.c) + q_x * (I.a, 0) + (rx, ry)` returning `(q_x, q_y, rx, ry)`. -/
def hnfLatticeReduce {D : ℕ} (I : IdealHNF D) (x y : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if I.a = 0 ∨ I.c = 0 then (0, 0, 0, 0)
  else
    let q_y := y / (I.c : ℤ)
    let ry := y % (I.c : ℤ)
    let x' := x - q_y * (I.b : ℤ)
    let q_x := x' / (I.a : ℤ)
    let rx := x' % (I.a : ℤ)
    (q_x, q_y, rx, ry)

theorem hnfLatticeReduce_spec {D : ℕ} (I : IdealHNF D) (ha : 0 < I.a) (hc : 0 < I.c) (x y : ℤ) :
    let res := hnfLatticeReduce I x y
    let q_x := res.1
    let q_y := res.2.1
    let rx := res.2.2.1
    let ry := res.2.2.2
    q_y * (I.b : ℤ) + q_x * (I.a : ℤ) + rx = x ∧
    q_y * (I.c : ℤ) + ry = y ∧
    0 ≤ rx ∧ rx < (I.a : ℤ) ∧
    0 ≤ ry ∧ ry < (I.c : ℤ) ∧
    (rx.toNat, ry.toNat) ∈ hnfQuotientTile I := by
  have hnot : ¬ (I.a = 0 ∨ I.c = 0) := by rintro (h | h) <;> linarith
  have haZ : (0 : ℤ) < (I.a : ℤ) := Int.natCast_pos.mpr ha
  have hcZ : (0 : ℤ) < (I.c : ℤ) := Int.natCast_pos.mpr hc
  unfold hnfLatticeReduce
  rw [ite_eq_right hnot]
  dsimp only
  set q_y := y / (I.c : ℤ)
  set ry := y % (I.c : ℤ)
  set x' := x - q_y * (I.b : ℤ)
  set q_x := x' / (I.a : ℤ)
  set rx := x' % (I.a : ℤ)
  have hdx : (I.a : ℤ) * q_x + rx = x' := Int.mul_ediv_add_emod x' (I.a : ℤ)
  have hdy : (I.c : ℤ) * q_y + ry = y := Int.mul_ediv_add_emod y (I.c : ℤ)
  have hrx0 : 0 ≤ rx := Int.emod_nonneg _ (ne_of_gt haZ)
  have hrx_lt : rx < (I.a : ℤ) := Int.emod_lt_of_pos _ haZ
  have hry0 : 0 ≤ ry := Int.emod_nonneg _ (ne_of_gt hcZ)
  have hry_lt : ry < (I.c : ℤ) := Int.emod_lt_of_pos _ hcZ
  refine ⟨by dsimp only [x'] at hdx; linarith, by linarith, hrx0, hrx_lt, hry0, hry_lt, ?_⟩
  unfold hnfQuotientTile
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact_mod_cast (Int.toNat_of_nonneg hrx0 ▸ hrx_lt)
  · exact_mod_cast (Int.toNat_of_nonneg hry0 ▸ hry_lt)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
