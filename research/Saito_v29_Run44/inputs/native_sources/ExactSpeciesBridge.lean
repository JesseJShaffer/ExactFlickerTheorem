module

public import FlickerWaveform.PrimeFlicker_Definitions
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import ExactSpecies.Catalan.AdditionalCatalan

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge

@[expose] public section

/-- **Taxonomy-Aligned WaveSet Pulse Registers (`IdeasConvoContinued.pdf` p. 9 §1 & p. 20 `verify_pulse_reconstruction`):**
    Computes `(ρ_p, J_p, J_{p,0}, κ_p, s_p, α_p)` directly from `wavesetDepthPulse A p e t r` up to `E_max`! -/
def wavesetPulseRegisterTuple (A p E_max t r : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let D := fun e => PrimeFlicker_Definitions.wavesetDepthPulse A p e t r
  let rho := D 1 - D 2
  let J_tot := D 2 - D 3 + D 4
  let kappa := ∑ b ∈ Finset.Icc 1 E_max, (D (2 * b + 1) - D (2 * b + 2))
  let s := kappa - D 3 + D 4
  let J_0 := J_tot - s
  let alpha := (∑ b ∈ Finset.Icc 1 E_max, D (2 * b)) - kappa
  (rho, J_tot, J_0, kappa, s, alpha)

/-- **Corrected 5-Marker Pointwise WaveSet Flicker Monomial `Φ^{corr}_{A;t,r}(u, v_0, w, h, a)` (`IdeasConvoContinued.pdf` p. 9 §1):** -/
noncomputable def wavesetFlicker5MarkerPoly (A t r : ℕ) : MvPolynomial (Fin 5) ℤ :=
  let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
  (MvPolynomial.X 0) ^ I.k *
  (MvPolynomial.X 1) ^ I.j0 *
  (MvPolynomial.X 2) ^ I.ell *
  (MvPolynomial.X 3) ^ I.s *
  (MvPolynomial.X 4) ^ I.B

noncomputable def fiveMarkerDeg (k j0 ell s B : ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 5 =>
    match i.1 with
    | 0 => k
    | 1 => j0
    | 2 => ell
    | 3 => s
    | _ => B)

/-- Conditional indexed Flicker indicator `F^{corr}_{k, j_0, ℓ, s; B}(A, W, t, r) = b_W(r) * [u^k v_0^{j_0} w^ℓ h^s a^B] Φ^{corr}_{A;t,r}`. -/
noncomputable def conditionalIndexedFlickerSelector
    (A W t r k j0 ell s B : ℕ) : ℤ :=
  (PrefixCoset_Definition.bFilterW W r : ℤ) *
    (wavesetFlicker5MarkerPoly A t r).coeff (fiveMarkerDeg k j0 ell s B)

/-- **6-Marker Local-Species + Amplitude WaveSet Generator `Ψ_{A;t,r}(u_P, u_{SQA}, u_{SQB}, u_{CA}, u_{SQACA}, u_{SQBCA}, a)` (p. 9 §1):** -/
noncomputable def wavesetLocalSpecies7MarkerPoly (A t r : ℕ) : MvPolynomial (Fin 7) ℤ :=
  let X := A * t + r
  let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X
  ∏ p ∈ S,
    let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p
    (MvPolynomial.X 0) ^ (if e == 1 then 1 else 0) *
    (MvPolynomial.X 1) ^ (if e == 2 then 1 else 0) *
    (MvPolynomial.X 2) ^ (if 4 ≤ e ∧ e % 2 == 0 then 1 else 0) *
    (MvPolynomial.X 3) ^ (if e == 3 then 1 else 0) *
    (MvPolynomial.X 4) ^ (if e == 5 then 1 else 0) *
    (MvPolynomial.X 5) ^ (if 7 ≤ e ∧ e % 2 == 1 then 1 else 0) *
    (MvPolynomial.X 6) ^ (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e)

/-- **Page 10 Table: Complete 13-Row Per-Species Pseudo-Model A (`D̃_{τ, A}(r)`) & Pseudo-Model B (`D̃_{τ, B}(r)`) Formula Bundles:** -/
def mkPseudoModelASpeciesFormulas {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle R :=
  ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas S
    (fun p => r * z p)
    (fun p => if 1 ≤ B_max then r * (z p) ^ 2 else 0)
    (fun p => ∑ b ∈ Finset.Icc 2 B_max, r ^ b * (z p) ^ (2 * b))
    (fun p => r ^ 2 * (z p) ^ 3)
    (fun p => if 1 ≤ B_max then r ^ 3 * (z p) ^ 5 else 0)
    (fun p => ∑ b ∈ Finset.Icc 2 B_max, r ^ (b + 2) * (z p) ^ (2 * b + 3))

def mkPseudoModelBSpeciesFormulas {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.GlobalExactSpeciesFormulaBundle R :=
  let base := ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas S
    (fun p => r * z p)
    (fun p => if 1 ≤ B_max then (z p) ^ 2 else 0)
    (fun p => ∑ b ∈ Finset.Icc 2 B_max, (z p) ^ (2 * b))
    (fun p => r * (z p) ^ 3)
    (fun p => if 1 ≤ B_max then r * (z p) ^ 5 else 0)
    (fun p => ∑ b ∈ Finset.Icc 2 B_max, r * (z p) ^ (2 * b + 3))
  { H_P := base.H_P, H_Q := base.H_Q, H_C := base.H_C, H_PQ := base.H_PQ
    H_PC := base.H_PC, H_QC := base.H_QC, H_PQC := base.H_PQC
    D_PA := base.D_PA, D_PB := base.D_PB, D_SQA := r * base.D_SQA, D_SQB := r * base.D_SQB
    D_SQSQ := r * base.D_SQSQ, D_CA := r * base.D_CA, D_SQACA := r * base.D_SQACA
    D_SQBCA := r * base.D_SQBCA, D_CC := r * base.D_CC, D_PSQ := r * base.D_PSQ
    D_PC := r * base.D_PC, D_SQC := r * base.D_SQC, D_PSQC := r * base.D_PSQC
    D_PP_distinct := base.D_PP_distinct, D_SP_semiprime := base.D_PP_distinct + r * base.D_SQA }

/-- Exact 14-species count on affine progression `{A * t + r | t ∈ [t_0, t_0 + J)}`. -/
def affineExactSpeciesQuota
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (A t_0 J r : ℕ) : ℕ :=
  ((Finset.Ico t_0 (t_0 + J)).filter
    (fun t => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp)).card

/-- Full odd-corridor reflected species count `#{x ∈ [3, 2M - 3] odd | exactSpeciesOf (2M - x) = sp}`. -/
def oddReflectedGoldbachSpeciesQuota
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (M : ℕ) : ℕ :=
  (((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).filter
    (fun x => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - x) = sp)).card

/-- **Corrected Prime-Conditioned Reflected Obstruction Bucket `B_τ^{odd}(E)` (`IdeasConvoContinued.pdf` p. 1 & p. 12):** -/
def primeConditionedReflectedBucket
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (M : ℕ) : Finset ℕ :=
  ((Finset.Icc 3 M).filter Nat.Prime).filter
    (fun p => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - p) = sp)

/-- **Corrected Mirrored MUR Goldbach Flicker Polynomial `M_E(z; u, v_0, w, h, a)` (`IdeasConvoContinued.pdf` p. 12):** -/
noncomputable def mirroredGoldbachFlickerPoly (A M : ℕ) :
    Polynomial (MvPolynomial (Fin 5) ℤ) :=
  ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
    Polynomial.monomial p (wavesetFlicker5MarkerPoly A ((2 * M - p) / A) ((2 * M - p) % A))

/-- **Positive Catalan Goldbach Pair Mass `K(E)` on Odd Primes `3 ≤ p ≤ M` (`IdeasConvoContinued.pdf` p. 12):** -/
def catalanGoldbachPairMassK (M : ℕ) : ℚ :=
  ∑ p ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun p => Nat.Prime (2 * M - p)),
    1 / (((p : ℚ) ^ 2) * (((2 * M - p : ℕ) : ℚ) ^ 2))

/-- **Bilateral Odd-MUR Phase-Rail Multiplicity `ν_{q, e}^{odd}(E)` (`IdeasConvoContinued.pdf` p. 1 & p. 12 & `F38`):** -/
def bilateralOddMURPhaseCount (E q e : ℕ) : ℕ :=
  if q % 2 == 0 then 0
  else if e ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q then 1 else 2

/-- **Two-Sided `13 × 13` Mirrored Species-Pair Tensor `T_E(σ, τ)` (`F41` & `IdeasConvoContinued.pdf` p. 27):** -/
def mirroredSpeciesPairTensor
    (M : ℕ) (D_radii : Finset ℕ)
    (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
  (D_radii.filter (fun d =>
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - d) = spL ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + d) = spU)).card

private theorem pulse_registers_eq_local_primeEx {A p E_max t r : ℕ}
    (hp : Nat.Prime p) (hpos : 1 ≤ A * t + r) (hE : A * t + r ≤ 2 ^ E_max) :
    let v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p
    let reg := wavesetPulseRegisterTuple A p E_max t r
    reg.1 = (ExactSpecies.PrimeEX.PrimeExDefinitions.linExp v : ℤ) ∧
    reg.2.2.1 = ((ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd v -
                  ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd v : ℕ) : ℤ) ∧
    reg.2.2.2.1 = (ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp v : ℤ) ∧
    reg.2.2.2.2.1 = (ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd v : ℤ) ∧
    reg.2.2.2.2.2 = (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp v : ℤ) := by
  dsimp only
  set X := A * t + r
  set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p
  have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hpos hp.two_le
  have hv_le_E : v ≤ E_max := by
    by_contra hgt
    have hpow1 : 2 ^ (E_max + 1) ≤ p ^ v :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))
        (Nat.pow_le_pow_left hp.two_le v)
    have hpow2 : p ^ v ≤ X := Nat.le_of_dvd hpos hspec.1
    have hpow3 : 2 ^ E_max < 2 ^ (E_max + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self E_max)
    linarith
  have hD_fun : (fun e => PrimeFlicker_Definitions.wavesetDepthPulse A p e t r) =
      (fun k => if k ≤ v then (1 : ℤ) else 0) := by
    ext e
    rw [PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator hp.pos]
    have hdvd_iff : p ^ e ∣ A * t + r ↔ e ≤ v :=
      ⟨fun hd => by
          by_contra hgt
          exact hspec.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd),
       fun hle => dvd_trans (pow_dvd_pow p hle) hspec.1⟩
    by_cases hle : e ≤ v
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hdvd_iff.mpr hle) h),
        ite_eq_left_iff.mpr (fun h => absurd hle h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hdvd_iff.mp h) hle),
        ite_eq_right_iff.mpr (fun h => absurd h hle)]
  have hcc5 := ExactSpecies.PrimeEX.PrimeExDefinitions.cc5_pulse_registers_eq_natMin_registers
    (e := v) (E_max := E_max) (by linarith)
  simp only [ExactSpecies.PrimeEX.PrimeExDefinitions.pulseLinReg,
    ExactSpecies.PrimeEX.PrimeExDefinitions.pulseSqIndReg,
    ExactSpecies.PrimeEX.PrimeExDefinitions.pulseSharedReg,
    ExactSpecies.PrimeEX.PrimeExDefinitions.pulseSqAmpReg,
    ExactSpecies.PrimeEX.PrimeExDefinitions.pulseCbReg] at hcc5
  have hsh_le : ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd v ≤
      ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd v := by
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
    calc
      _ ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd v * 1 :=
        Nat.mul_le_mul_left _
          (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity v).2.2.1
      _ = _ := mul_one _
  unfold wavesetPulseRegisterTuple
  rw [hD_fun]
  dsimp only
  rw [hcc5.1, hcc5.2.1, hcc5.2.2.2.1, hcc5.2.2.2.2, hcc5.2.2.1, ← Nat.cast_sub hsh_le]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sourcewise sum of `wavesetPulseRegisterTuple` reconstructs `(k, j, j_0, ℓ, s, B)` of `A * t + r` identically (p. 9 & p. 20). -/
theorem wavesetPulseRegisters_reconstruct_indexedRSC5
    {A t r E_max : ℕ} (_hA : 1 ≤ A) (hpos : 2 ≤ A * t + r) (hE : A * t + r ≤ 2 ^ E_max) :
    let X := A * t + r
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).1) = (I.k : ℤ) ∧
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.1) = (I.j0 : ℤ) ∧
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.1) = (I.ell : ℤ) ∧
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.2.1) = (I.s : ℤ) ∧
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (wavesetPulseRegisterTuple A p E_max t r).2.2.2.2.2) = (I.B : ℤ) := by
  dsimp only
  set X := A * t + r
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X
  set P_all := (Finset.Icc 2 X).filter Nat.Prime
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X
  have hpos1 : 1 ≤ X := by linarith
  have hsub : S ⊆ P_all := by
    intro p hpS
    obtain ⟨hp_pr, hpdvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hpos1).mp hpS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, Nat.le_of_dvd hpos1 hpdvd⟩, hp_pr⟩
  have hv0_outside : ∀ p ∈ P_all, p ∉ S →
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = 0 := by
    intro p hp_all hnotS
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_all).2
    obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hpos1 hp_pr.two_le
    by_contra hne0
    have hpdvd : p ∣ X := dvd_trans (dvd_pow_self p hne0) hd
    exact hnotS ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hpos1).mpr
      ⟨hp_pr, hpdvd⟩)
  have hsum_eq : ∀ (g : ℕ → ℕ), g 0 = 0 →
      (∑ p ∈ P_all, (g (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) : ℤ)) =
        ∑ p ∈ S, (g (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) : ℤ) := by
    intro g hg0
    exact (Finset.sum_subset hsub fun p hp_all hnotS => by
      rw [hv0_outside p hp_all hnotS, hg0, Nat.cast_zero]).symm
  have h_loc := fun p (hp_all : p ∈ P_all) =>
    pulse_registers_eq_local_primeEx (A := A) (p := p) (E_max := E_max) (t := t) (r := r)
      (Finset.mem_filter.mp hp_all).2 hpos1 hE
  have hj0_sum :
      (∑ p ∈ S, (ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) -
        ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p))) = I.j0 := by
    have hle_pt : ∀ e : ℕ, ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e ≤
        ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e := by
      intro e
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
      have hcb1 := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).2.2.1
      calc
        ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e * ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e
            ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e * 1 := Nat.mul_le_mul_left _ hcb1
        _ = ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e := mul_one _
    have h_add :
        (∑ p ∈ S, (ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) -
          ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p))) + I.s = I.j := by
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (hle_pt _)
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at h_add ⊢
    exact Nat.eq_sub_of_add_eq h_add
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun p hp => (h_loc p hp).1, hsum_eq _ rfl, ← Nat.cast_sum]; rfl
  · rw [Finset.sum_congr rfl fun p hp => (h_loc p hp).2.1,
      hsum_eq (fun e => ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e -
        ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e) rfl, ← Nat.cast_sum, hj0_sum]
  · rw [Finset.sum_congr rfl fun p hp => (h_loc p hp).2.2.1, hsum_eq _ rfl, ← Nat.cast_sum]; rfl
  · rw [Finset.sum_congr rfl fun p hp => (h_loc p hp).2.2.2.1, hsum_eq _ rfl, ← Nat.cast_sum]; rfl
  · rw [Finset.sum_congr rfl fun p hp => (h_loc p hp).2.2.2.2, hsum_eq _ rfl, ← Nat.cast_sum]; rfl

/-- Page 9 §1 Specialization Theorem: `Ψ_{A;t,r}((u, v_0, v_0, w, w*h, w*h), a) = Φ^{corr}_{A;t,r}(u, v_0, w, h, a)`. -/
theorem wavesetLocalSpecies7Marker_specializes_to_5Marker (A t r : ℕ) :
    let map7to5 : Fin 7 → MvPolynomial (Fin 5) ℤ
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1
      | ⟨2, _⟩ => MvPolynomial.X 1
      | ⟨3, _⟩ => MvPolynomial.X 2
      | ⟨4, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 3
      | ⟨5, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 3
      | ⟨6, _⟩ => MvPolynomial.X 4
    MvPolynomial.aeval map7to5 (wavesetLocalSpecies7MarkerPoly A t r) =
      wavesetFlicker5MarkerPoly A t r := by
  intro map7to5
  unfold wavesetLocalSpecies7MarkerPoly wavesetFlicker5MarkerPoly
  set X := A * t + r
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X
  rw [map_prod]
  have hfactor : ∀ e : ℕ,
      MvPolynomial.aeval map7to5
        ((MvPolynomial.X 0 : MvPolynomial (Fin 7) ℤ) ^ (if e == 1 then 1 else 0) *
         (MvPolynomial.X 1) ^ (if e == 2 then 1 else 0) *
         (MvPolynomial.X 2) ^ (if 4 ≤ e ∧ e % 2 == 0 then 1 else 0) *
         (MvPolynomial.X 3) ^ (if e == 3 then 1 else 0) *
         (MvPolynomial.X 4) ^ (if e == 5 then 1 else 0) *
         (MvPolynomial.X 5) ^ (if 7 ≤ e ∧ e % 2 == 1 then 1 else 0) *
         (MvPolynomial.X 6) ^ (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e)) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e *
      (MvPolynomial.X 1) ^ (ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e -
        ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e) *
      (MvPolynomial.X 2) ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e *
      (MvPolynomial.X 3) ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e *
      (MvPolynomial.X 4) ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e := by
    intro e
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, map7to5, mul_pow]
    have hexps :
        (if e == 1 then 1 else 0) = ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e ∧
        (if e == 2 then 1 else 0) + (if 4 ≤ e ∧ e % 2 == 0 then 1 else 0) =
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e -
            ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e ∧
        (if e == 3 then 1 else 0) + (if e == 5 then 1 else 0) +
          (if 7 ≤ e ∧ e % 2 == 1 then 1 else 0) =
            ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e ∧
        (if e == 5 then 1 else 0) + (if 7 ≤ e ∧ e % 2 == 1 then 1 else 0) =
          ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e := by
      rcases lt_or_ge e 7 with hlt7 | hge7
      · simp only [ExactSpecies.PrimeEX.PrimeExDefinitions.linExp,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd,
          ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp,
          Topologies.Domains.NaturalNumbers.natMin]
        interval_cases e <;> norm_num
      · rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
        · have hdiv : 3 ≤ e / 2 := by linarith [Nat.div_add_mod e 2]
          have hcb : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e = 0 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
            rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, h0, min_eq_left (Nat.zero_le _)]
          have hlin : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e = 0 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.linExp; rw [h0, hcb]
          have hsq : ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e = e / 2 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp; rw [hcb, Nat.sub_zero]
          have hsqi : ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e = 1 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, hsq, min_eq_left (by linarith)]
          have hsh : ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e = 0 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd; rw [hsqi, hcb, mul_zero]
          rw [hlin, hsqi, hsh, hcb, beq_false_of_ne (by linarith : e ≠ 1),
            beq_false_of_ne (by linarith : e ≠ 2), beq_false_of_ne (by linarith : e ≠ 3),
            beq_false_of_ne (by linarith : e ≠ 5), h0]
          simp [show 4 ≤ e by linarith]
        · have hdiv : 3 ≤ e / 2 := by linarith [Nat.div_add_mod e 2]
          have hcb : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e = 1 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
            rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, h1, min_eq_left (by linarith)]
          have hlin : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e = 0 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.linExp; rw [h1, hcb, Nat.sub_self]
          have hsq_ge : 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp; rw [hcb]
            linarith [Nat.sub_add_cancel (by linarith : 1 ≤ e / 2)]
          have hsqi : ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e = 1 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, min_eq_left hsq_ge]
          have hsh : ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e = 1 := by
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd; rw [hsqi, hcb, mul_one]
          rw [hlin, hsqi, hsh, hcb, beq_false_of_ne (by linarith : e ≠ 1),
            beq_false_of_ne (by linarith : e ≠ 2), beq_false_of_ne (by linarith : e ≠ 3),
            beq_false_of_ne (by linarith : e ≠ 5), h1]
          simp [hge7]
    obtain ⟨he1, he2, he3, he4⟩ := hexps
    rw [← he1, ← he2, ← he3, ← he4]; simp only [pow_add]; ring
  rw [Finset.prod_congr rfl fun p _ => hfactor _]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hj0_sum : (∑ p ∈ S, (ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) -
    ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p))) =
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X).j0 := by
    unfold ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of; dsimp only
    refine Nat.eq_sub_of_add_eq ((Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun p _ =>
      Nat.sub_add_cancel ?_))
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
    simpa using Nat.mul_le_mul_left _ (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.2.1
  rw [hj0_sum]; rfl

/-- **`F22` (`√X` Quotient-Shear Horizon Realization, `IdeasConvoContinued.pdf` p. 29):** -/
theorem f22_sqrt_quotient_shear_closes_flicker {X : ℕ} (hX : 2 ≤ X) :
    let Q := Topologies.Domains.NaturalNumbers.isqrtExec X
    let P_le := (Finset.Icc 2 Q).filter Nat.Prime
    let q_shear := X / (∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p)
    q_shear = 1 ∨
    (Q < q_shear ∧ Nat.Prime q_shear ∧
     ∀ p : ℕ, Nat.Prime p → p ∣ X → p ≤ Q ∨ p = q_shear) := by
  dsimp only
  set Q := Topologies.Domains.NaturalNumbers.isqrtExec X
  set P_le := (Finset.Icc 2 Q).filter Nat.Prime
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X
  have hX1 : 1 ≤ X := by linarith
  have hX_prod : (∏ p ∈ S, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) = X := by
    have hrt := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hX1
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
      ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC at hrt
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hrt
    exact (Finset.prod_congr rfl fun p _ => ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p _).symm.trans hrt
  set S_lo := S.filter (fun p => p ≤ Q)
  set S_hi := S.filter (fun p => Q < p)
  have hPle_prod : (∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) =
      ∏ p ∈ S_lo, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p := by
    refine (Finset.prod_subset (fun p hp => ?_) (fun p hpP hnotSlo => ?_)).symm
    · obtain ⟨hpS, hpQ⟩ := Finset.mem_filter.mp hp
      have hp_pr := ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mp hpS).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hpQ⟩, hp_pr⟩
    · have hp_pr := (Finset.mem_filter.mp hpP).2
      have hnotS : p ∉ S := fun hpS => hnotSlo (Finset.mem_filter.mpr ⟨hpS, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2⟩)
      obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hX1 hp_pr.two_le
      have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = 0 := by
        by_contra hne0; exact hnotS ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mpr
          ⟨hp_pr, dvd_trans (dvd_pow_self p hne0) hd⟩)
      rw [he0, pow_zero]
  have hS_split : (∏ p ∈ S_lo, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) *
      (∏ p ∈ S_hi, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) = X := by
    have huni : S_lo ∪ S_hi = S := by
      ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hp => (le_or_gt p Q).elim (fun h1 => Or.inl ⟨hp, h1⟩) (fun h2 => Or.inr ⟨hp, h2⟩)⟩
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1 h2), huni, hX_prod]
  have hlo_pos : 0 < ∏ p ∈ S_lo, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p :=
    Finset.prod_pos fun p hp => pow_pos
      (((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mp (Finset.mem_filter.mp hp).1).1).pos _
  have hq_eq : X / (∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) =
      ∏ p ∈ S_hi, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p := by
    conv_lhs => lhs; rw [← hS_split]
    rw [hPle_prod, Nat.mul_div_cancel_left _ hlo_pos]
  rw [hq_eq]
  by_cases hhi_emp : S_hi = ∅
  · rw [hhi_emp, Finset.prod_empty]; exact Or.inl rfl
  · obtain ⟨q, hq_hi⟩ := Finset.nonempty_iff_ne_empty.mpr hhi_emp
    obtain ⟨hqS, hQq⟩ := Finset.mem_filter.mp hq_hi
    obtain ⟨hq_pr, hqX⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mp hqS
    have hQ_sq_gt : X < (Q + 1) * (Q + 1) := (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).2
    have hq_ge_Q1 : Q + 1 ≤ q := Nat.succ_le_of_lt hQq
    have hShi_sing : S_hi = {q} := by
      ext r; rw [Finset.mem_singleton]
      refine ⟨fun hr_hi => ?_, by rintro rfl; exact hq_hi⟩
      by_contra hrq
      obtain ⟨hrS, hQr⟩ := Finset.mem_filter.mp hr_hi
      obtain ⟨hr_pr, hrX⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mp hrS
      linarith [Nat.le_of_dvd hX1 (((Nat.coprime_primes hr_pr hq_pr).mpr hrq).mul_dvd_of_dvd_of_dvd hrX hqX),
        Nat.mul_le_mul (Nat.succ_le_of_lt hQr) hq_ge_Q1]
    obtain ⟨hd, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hX1 hq_pr.two_le
    have heq_1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X q = 1 := by
      apply le_antisymm
      · by_contra hgt1
        have hsq : q * q ∣ X := by simpa [sq] using dvd_trans (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))) hd
        linarith [Nat.le_of_dvd hX1 hsq, Nat.mul_le_mul hq_ge_Q1 hq_ge_Q1]
      · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hqX
    rw [hShi_sing, Finset.prod_singleton, heq_1, pow_one]
    exact Or.inr ⟨hQq, hq_pr, fun p hp_pr hpX => (le_or_gt p Q).imp id fun hgt =>
      Finset.mem_singleton.mp (hShi_sing ▸ Finset.mem_filter.mpr
        ⟨(Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mpr ⟨hp_pr, hpX⟩, hgt⟩)⟩

theorem affine_bigOmega_mass_eq_sum_shiftedClockCount
    {A t_0 J r X_hi : ℕ} (_hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r)
    (h_bound : A * (t_0 + J) + r ≤ X_hi) :
    (∑ t ∈ Finset.Ico t_0 (t_0 + J),
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
      I.k + 2 * I.B + 3 * I.ell) =
    ∑ p ∈ (Finset.Icc 2 X_hi).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 1 X_hi,
        PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ e) t_0 J (r : ℤ) := by
  set P_all := (Finset.Icc 2 X_hi).filter Nat.Prime
  set E_all := Finset.Icc 1 X_hi
  have h_lhs :
      (∑ t ∈ Finset.Ico t_0 (t_0 + J),
        let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (A * t + r)
        I.k + 2 * I.B + 3 * I.ell) =
      ∑ t ∈ Finset.Ico t_0 (t_0 + J),
        ∑ p ∈ P_all, ∑ e ∈ E_all,
          if p ^ e ∣ A * t + r then 1 else 0 := by
    refine Finset.sum_congr rfl fun t ht_mem => ?_
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp ht_mem
    set X := A * t + r
    have hX_pos : 1 ≤ X := le_trans hr_pos (Nat.add_le_add_right (Nat.mul_le_mul_left A ht_lo) r)
    have hX_le : X ≤ X_hi := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left A (le_of_lt ht_hi)) r) h_bound
    have h_om := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hX_pos).2.2.2.2.2.2
    dsimp only at h_om ⊢
    rw [h_om]
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    set S := Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X
    have hS_sub : S ⊆ P_all := by
      intro p hpS
      obtain ⟨hp_pr, hpd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX_pos).mp hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, le_trans (Nat.le_of_dvd hX_pos hpd) hX_le⟩, hp_pr⟩
    have hp_sum :
        (∑ p ∈ S, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p) =
          ∑ p ∈ P_all, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p := by
      apply Finset.sum_subset hS_sub
      intro p hpP hnotS
      have hp_pr := (Finset.mem_filter.mp hpP).2
      obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hX_pos hp_pr.two_le
      by_contra hne0
      exact hnotS ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX_pos).mpr
        ⟨hp_pr, dvd_trans (dvd_pow_self p hne0) hd⟩)
    rw [hp_sum]
    refine Finset.sum_congr rfl fun p hpP => ?_
    have hp_pr := (Finset.mem_filter.mp hpP).2
    set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p
    have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hX_pos hp_pr.two_le
    have hv_le_Xhi : v ≤ X_hi := by
      have hv_lt_2v : v < 2 ^ v := Nat.lt_two_pow_self
      have h2v_le : 2 ^ v ≤ X := le_trans (Nat.pow_le_pow_left hp_pr.two_le v) (Nat.le_of_dvd hX_pos hspec.1)
      linarith
    rw [← Finset.sum_filter]
    have hfilt_e : E_all.filter (fun e => p ^ e ∣ X) = Finset.Icc 1 v := by
      ext e
      simp only [E_all, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨he1, _⟩, hdvd⟩
        refine ⟨he1, ?_⟩
        by_contra hgt
        exact hspec.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hdvd)
      · rintro ⟨he1, hev⟩
        exact ⟨⟨he1, le_trans hev hv_le_Xhi⟩, dvd_trans (pow_dvd_pow p hev) hspec.1⟩
    rw [hfilt_e, Finset.sum_const, Nat.card_Icc]
    simp
  rw [h_lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hpP => ?_
  have hp_pr := (Finset.mem_filter.mp hpP).2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) (pow_pos hp_pr.pos e)).2,
      ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

private theorem classify5Tuple_unit_and_PA
    (J : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple) :
    (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple J = .UNIT →
      J.k = 0 ∧ J.j = 0 ∧ J.ell = 0) ∧
    (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple J = .P_A →
      J.k = 1 ∧ J.j = 0 ∧ J.ell = 0) := by
  rcases J with ⟨k, j, j0, ell, c0, s, B⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; split_ifs at h
    rename_i hu; exact ⟨hu.1.1, hu.1.2, hu.2⟩
  · intro h; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; split_ifs at h
    rename_i _ hje hk1; exact ⟨hk1, hje.1, hje.2⟩

theorem exactSpeciesOf_ne_unit_of_ge_two {n : ℕ} (hn2 : 2 ≤ n) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .UNIT := by
  intro hunit
  have hn1 : 1 ≤ n := by linarith
  have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at h_om
  obtain ⟨hk0, hj0, hell0⟩ := (classify5Tuple_unit_and_PA _).1 hunit
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_in : n.minFac ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hm_pr, Nat.minFac_dvd n⟩
  have hsmall_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n :=
    Finset.card_pos.mpr ⟨n.minFac, hm_in⟩
  have hj0_0 : (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).j0 = 0 := by
    rw [h_om.2.2.1, hj0, Nat.zero_sub]
  linarith [h_om.2.2.2.2.1]

theorem mem_thirteen_species_of_ne_unit
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (hne : sp ≠ .UNIT) :
    sp ∈ ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
           .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
             List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset := by
  rw [List.mem_toFinset]
  cases sp <;> simp_all

theorem exactSpeciesOf_eq_PA_iff_prime {n : ℕ} (hn2 : 2 ≤ n) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔ Nat.Prime n := by
  have hn1 : 1 ≤ n := by linarith
  have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at h_om
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have hrk := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare hn2
  change ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ↔
    Nat.Prime n ∨ (I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0) at hrk
  constructor
  · intro hpa
    have hk1_j0_l0 : I.k = 1 ∧ I.j = 0 ∧ I.ell = 0 := (classify5Tuple_unit_and_PA I).2 hpa
    have hB0 : I.B = 0 := by
      have hj_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 0 := hk1_j0_l0.2.1
      have hall := Finset.sum_eq_zero_iff.mp hj_sum
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
      refine Finset.sum_eq_zero fun p hpS => ?_
      have hsi := hall p hpS
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin at hsi
      by_contra hpos
      rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hpos), Nat.sub_zero] at hsi; norm_num at hsi
    have hrk1 : ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 := by
      unfold ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB
        Topologies.Domains.NaturalNumbers.natMin
      simp [hk1_j0_l0.1, hB0, hk1_j0_l0.2.2]
    rcases hrk.mp hrk1 with hp | ⟨hk0, _, _⟩
    · exact hp
    · linarith [hk1_j0_l0.1]
  · intro hp
    have h_not_ch2 : ¬ (I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0) := by
      have h1 := (NumberLine_ObstructionDensity_Bisection.modelB_rank_one_dichotomy_and_cube_split hn2).1
      intro hch2
      have hrk1 : ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 := hrk.mpr (Or.inl hp)
      rcases h1.mp hrk1 with ⟨_, hnot_ps⟩ | ⟨hnp, _⟩
      · exact hnot_ps ⟨hn2, hch2⟩
      · exact hnp hp
    have hrk1 : ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 := hrk.mpr (Or.inl hp)
    unfold ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB
      Topologies.Domains.NaturalNumbers.natMin at hrk1
    have hell0 : I.ell = 0 := by
      by_contra hne0
      have hpos : 1 ≤ I.B + I.ell := by linarith [Nat.pos_of_ne_zero hne0]
      rw [Nat.sub_eq_zero_of_le hpos, Nat.sub_zero] at hrk1
      linarith [Nat.pos_of_ne_zero hne0]
    have hB0 : I.B = 0 := by
      by_contra hne0
      have hpos : 1 ≤ I.B + I.ell := by linarith [Nat.pos_of_ne_zero hne0]
      rw [Nat.sub_eq_zero_of_le hpos, Nat.sub_zero] at hrk1
      have hk0 : I.k = 0 := by linarith
      have hj_pos : 1 ≤ I.j := by
        dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hne0 ⊢
        obtain ⟨q, hqS, hsqE⟩ := Finset.sum_pos_iff.mp (Nat.pos_of_ne_zero hne0)
        apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        refine ⟨q, hqS, ?_⟩
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
        rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hsqE), Nat.sub_zero]; norm_num
      have hs0 : I.s = 0 := by linarith [h_om.2.1]
      have hj0_eq : I.j0 = I.j := by rw [h_om.2.2.1, hs0, Nat.sub_zero]
      exact h_not_ch2 ⟨hk0, hell0, hj0_eq ▸ hj_pos⟩
    have hk1 : I.k = 1 := by simp [hB0, hell0] at hrk1; exact hrk1
    have hj0 : I.j = 0 := by
      have hB_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 0 := hB0
      have hall := Finset.sum_eq_zero_iff.mp hB_sum
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
      refine Finset.sum_eq_zero fun q hqS => ?_
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
      rw [hall q hqS]; simp
    change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .P_A
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    rw [hk1, hj0, hell0]
    rfl

theorem oddReflectedGoldbachSpeciesQuota_partition {M : ℕ} (hM : 3 ≤ M) :
    ((Finset.Icc 3 (2 * M - 3)).filter (fun x => x % 2 = 1)).card =
      ∑ sp ∈ ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
               .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
                 List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset,
        oddReflectedGoldbachSpeciesQuota sp M := by
  unfold oddReflectedGoldbachSpeciesQuota
  refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
  have hx_hi : x ≤ 2 * M - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  exact mem_thirteen_species_of_ne_unit _ (exactSpeciesOf_ne_unit_of_ge_two
    (by linarith [Nat.sub_add_cancel (by linarith : 3 ≤ 2 * M), Nat.sub_add_cancel (hx_hi.trans (Nat.sub_le (2 * M) 3))]))

theorem oddReflectedGoldbach_PA_eq_odd_primes_in_corridor {M : ℕ} (hM : 3 ≤ M) :
    oddReflectedGoldbachSpeciesQuota .P_A M =
      ((Finset.Icc 3 (2 * M - 3)).filter Nat.Prime).card := by
  unfold oddReflectedGoldbachSpeciesQuota
  apply Finset.card_bij (fun x _ => 2 * M - x)
  · intro x hx
    obtain ⟨hx_odd_mem, hx_pa⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx3, hx_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx_odd_mem).1
    have h2M_sub3 : 3 ≤ 2 * M - x := by
      linarith [Nat.sub_add_cancel (by linarith : 3 ≤ 2 * M), Nat.sub_add_cancel (hx_hi.trans (Nat.sub_le (2 * M) 3))]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2M_sub3, Nat.sub_le_sub_left hx3 (2 * M)⟩,
      (exactSpeciesOf_eq_PA_iff_prime (by linarith)).mp hx_pa⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    linarith [Nat.sub_add_cancel (((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).2).trans (Nat.sub_le (2 * M) 3)),
      Nat.sub_add_cancel (((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).2).trans (Nat.sub_le (2 * M) 3))]
  · intro p hp
    obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
    have hp_le2M : p ≤ 2 * M := hp_hi.trans (Nat.sub_le (2 * M) 3)
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by linarith)
    have hsub_ge3 : 3 ≤ 2 * M - p := by
      linarith [Nat.sub_add_cancel (by linarith : 3 ≤ 2 * M), Nat.sub_add_cancel hp_le2M]
    have hsub_odd : (2 * M - p) % 2 = 1 := by
      have hm0 : ((2 * M - p) + p) % 2 = 0 := by rw [Nat.sub_add_cancel hp_le2M, Nat.mul_mod_right]
      rw [Nat.add_mod, hp_odd] at hm0
      rcases Nat.mod_two_eq_zero_or_one (2 * M - p) with h0 | h1
      · rw [h0] at hm0; norm_num at hm0
      · exact h1
    have h_inv : 2 * M - (2 * M - p) = p := Nat.sub_sub_self hp_le2M
    refine ⟨2 * M - p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsub_ge3, Nat.sub_le_sub_left hp3 (2 * M)⟩, hsub_odd⟩, ?_⟩, h_inv⟩
    rw [h_inv]; exact (exactSpeciesOf_eq_PA_iff_prime (by linarith)).mpr hp_pr

/-- **Page 12 Mirrored MUR Goldbach Quota & Catalan Positivity Equivalence (`E = 2M ≥ 6`, i.e. `M ≥ 3`):** -/
theorem mirrored_goldbach_reflected_quota_and_catalan_iff {M : ℕ} (_hM : 3 ≤ M) :
    let N_odd := (primeConditionedReflectedBucket .P_A M).card
    let pi_odd_M := ((Finset.Icc 3 M).filter Nat.Prime).card
    let S_comp : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
      [.P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
    N_odd + (∑ sp ∈ S_comp.toFinset, (primeConditionedReflectedBucket sp M).card) = pi_odd_M ∧
    (0 < catalanGoldbachPairMassK M ↔ 0 < N_odd) := by
  dsimp only
  set P_M := (Finset.Icc 3 M).filter Nat.Prime
  set S_comp : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    [.P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
  have hPA_not : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14.P_A ∉ S_comp.toFinset := by
    rw [List.mem_toFinset]; simp [S_comp]
  have hS13_eq : insert .P_A S_comp.toFinset =
      ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
        .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
          List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset := by ext sp; simp [S_comp]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_insert (f := fun sp => (primeConditionedReflectedBucket sp M).card) hPA_not, hS13_eq]
    symm; unfold primeConditionedReflectedBucket
    refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
    obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact mem_thirteen_species_of_ne_unit _ (exactSpeciesOf_ne_unit_of_ge_two
      (by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)]))
  · have h_bucket_eq : primeConditionedReflectedBucket .P_A M = P_M.filter (fun p => Nat.Prime (2 * M - p)) := by
      ext p; unfold primeConditionedReflectedBucket; simp only [P_M, Finset.mem_filter, Finset.mem_Icc]
      exact and_congr_right fun ⟨⟨hp3, hpM⟩, _⟩ => exactSpeciesOf_eq_PA_iff_prime
        (by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)])
    unfold catalanGoldbachPairMassK; rw [h_bucket_eq]
    set W_set := P_M.filter (fun p => Nat.Prime (2 * M - p))
    refine ⟨fun hpos_K => by by_contra h0; rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0), Finset.sum_empty] at hpos_K; exact lt_irrefl 0 hpos_K,
      fun hpos_card => Finset.sum_pos (fun p hpW => ?_) (Finset.card_pos.mp hpos_card)⟩
    obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpW).1).1
    exact div_pos one_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < p by linarith)) 2)
      (pow_pos (by exact_mod_cast (show 0 < 2 * M - p by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)])) 2))

private theorem min_val_of_lt {L U p : ℕ} (hL1 : 1 ≤ L) (hU1 : 1 ≤ U) (hp : Nat.Prime p)
    (hlt : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p <
           Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec U p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (L + U) p =
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p := by
  set a := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p
  obtain ⟨hL_dvd, hL_not⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hL1 hp.two_le
  obtain ⟨hU_dvd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hU1 hp.two_le
  obtain ⟨hLU_dvd, hLU_not⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith : 1 ≤ L + U) hp.two_le
  have hpa_LU : p ^ a ∣ L + U := dvd_add hL_dvd (dvd_trans (pow_dvd_pow p (le_of_lt hlt)) hU_dvd)
  have hnot_pa1_LU : ¬ (p ^ (a + 1) ∣ L + U) := fun hd =>
    hL_not ((Nat.dvd_add_left (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hU_dvd)).mp hd)
  exact le_antisymm (by by_contra hgt; exact hnot_pa1_LU (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hLU_dvd))
    (by by_contra hlt_a; exact hLU_not (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt_a))) hpa_LU))

/-- `F39`: Exact bilateral valuation lock on `L + U = 2M` (`a ≠ b → min(a, b) = v_p(2M)`, `a = b → a ≤ v_p(2M)`). -/
theorem f39_bilateral_mur_valuation_lock {M L p : ℕ}
    (hL1 : 1 ≤ L) (hLE : L < 2 * M) (hp : Nat.Prime p) :
    let a := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p
    let b := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * M - L) p
    let h := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * M) p
    (a ≠ b → Topologies.Domains.NaturalNumbers.natMin a b = h) ∧
    (a = b → a ≤ h) := by
  dsimp only
  set U := 2 * M - L
  have hU1 : 1 ≤ U := Nat.sub_pos_of_lt hLE
  have hsum : L + U = 2 * M := Nat.add_sub_of_le (le_of_lt hLE)
  set a := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p
  set b := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec U p
  set h := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (2 * M) p
  refine ⟨?_, ?_⟩
  · intro hne
    unfold Topologies.Domains.NaturalNumbers.natMin
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [Nat.sub_eq_zero_of_le (le_of_lt hab), Nat.sub_zero]
      have heq := min_val_of_lt hL1 hU1 hp hab
      rw [hsum] at heq
      exact heq.symm
    · rw [Nat.sub_sub_self (le_of_lt hba)]
      have heq := min_val_of_lt hU1 hL1 hp hba
      rw [add_comm U L, hsum] at heq
      exact heq.symm
  · intro heq
    obtain ⟨hL_dvd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hL1 hp.two_le
    obtain ⟨hU_dvd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hU1 hp.two_le
    obtain ⟨_, h2M_not⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith : 1 ≤ 2 * M) hp.two_le
    have hpa_2M : p ^ a ∣ 2 * M := hsum ▸ dvd_add hL_dvd (heq ▸ hU_dvd)
    by_contra hgt
    exact h2M_not (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hpa_2M)

/-- **Page 10 Table 14-Term Partition Law (`CHG-R4-02`):**
    Pseudo-Model A sums to `B_A.H_PQC`, while Pseudo-Model B (`P-A, P-B` unscaled, `11` non-`P` species scaled by `r`)
    sums to `r * B_B.H_PQC + (1 - r) * B_B.H_P` (matching `#028` `CC-3`). -/
theorem pseudoModelAB_speciesFormulas_partition {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (r : R) (B_max : ℕ) :
    let B_A := mkPseudoModelASpeciesFormulas S z r B_max
    let B_B := mkPseudoModelBSpeciesFormulas S z r B_max
    1 + B_A.D_PA + B_A.D_PB + B_A.D_SQA + B_A.D_SQB + B_A.D_SQSQ
      + B_A.D_CA + B_A.D_SQACA + B_A.D_SQBCA + B_A.D_CC
      + B_A.D_PSQ + B_A.D_PC + B_A.D_SQC + B_A.D_PSQC = B_A.H_PQC ∧
    1 + B_B.D_PA + B_B.D_PB + B_B.D_SQA + B_B.D_SQB + B_B.D_SQSQ
      + B_B.D_CA + B_B.D_SQACA + B_B.D_SQBCA + B_B.D_CC
      + B_B.D_PSQ + B_B.D_PC + B_B.D_SQC + B_B.D_PSQC =
      r * B_B.H_PQC + (1 - r) * B_B.H_P := by
  unfold mkPseudoModelASpeciesFormulas mkPseudoModelBSpeciesFormulas
    ExactSpecies.ExactSpecies_canonicalDefinitions.mkGlobalExactSpeciesFormulas
  dsimp only
  exact ⟨by ring, by ring⟩

/-- **Page 12 Forward `M_E` Evaluation & `P_A` Selector Bridge (`CHG-R4-02`, valid for all `A M : ℕ`):** -/
theorem mirroredGoldbachFlickerPoly_eval_one_PA_and_total (A M : ℕ) :
    ((mirroredGoldbachFlickerPoly A M).eval 1).coeff (fiveMarkerDeg 1 0 0 0 0) =
      ((primeConditionedReflectedBucket .P_A M).card : ℤ) ∧
    MvPolynomial.eval (fun _ => (1 : ℤ)) ((mirroredGoldbachFlickerPoly A M).eval 1) =
      (((Finset.Icc 3 M).filter Nat.Prime).card : ℤ) := by
  have heval1 : (mirroredGoldbachFlickerPoly A M).eval 1 =
      ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
        wavesetFlicker5MarkerPoly A ((2 * M - p) / A) ((2 * M - p) % A) := by
    unfold mirroredGoldbachFlickerPoly
    change Polynomial.evalRingHom 1 (∑ _ ∈ _, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by simp [Polynomial.eval_monomial]
  rw [heval1]
  refine ⟨?_, ?_⟩
  · have hdeg_eq : ∀ k j0 ell s B : ℕ,
        ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ k *
         (MvPolynomial.X 1) ^ j0 * (MvPolynomial.X 2) ^ ell *
         (MvPolynomial.X 3) ^ s * (MvPolynomial.X 4) ^ B) =
        MvPolynomial.monomial (fiveMarkerDeg k j0 ell s B) 1 := by
      intro k j0 ell s B
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ)); ext i
      fin_cases i <;> simp [fiveMarkerDeg]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
        (wavesetFlicker5MarkerPoly A ((2 * M - p) / A) ((2 * M - p) % A)).coeff (fiveMarkerDeg 1 0 0 0 0) =
          if ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - p) = .P_A then 1 else 0 := by
      intro p hp
      obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp hp_icc
      unfold wavesetFlicker5MarkerPoly
      rw [Nat.div_add_mod (2 * M - p) A, hdeg_eq, MvPolynomial.coeff_monomial]
      set X := 2 * M - p
      have hX1 : 1 ≤ X := by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)]
      set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X
      have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hX1
      dsimp only at h_om
      have hdeg_iff : fiveMarkerDeg 1 0 0 0 0 = fiveMarkerDeg I.k I.j0 I.ell I.s I.B ↔
          ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X = .P_A := by
        constructor
        · intro h
          have hk1 : I.k = 1 := by symm; simpa [fiveMarkerDeg] using congrArg (fun f => f 0) h
          have hj0_0 : I.j0 = 0 := by symm; simpa [fiveMarkerDeg] using congrArg (fun f => f 1) h
          have hell0 : I.ell = 0 := by symm; simpa [fiveMarkerDeg] using congrArg (fun f => f 2) h
          have hs0 : I.s = 0 := by symm; simpa [fiveMarkerDeg] using congrArg (fun f => f 3) h
          have hj0 : I.j = 0 := by linarith [h_om.2.2.1, Nat.sub_add_cancel h_om.1]
          change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .P_A
          unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
          rw [hk1, hj0, hell0]; rfl
        · intro hpa
          obtain ⟨hk1, hj0, hell0⟩ := (classify5Tuple_unit_and_PA I).2 hpa
          have hs0 : I.s = 0 := by linarith [h_om.1]
          have hj0_0 : I.j0 = 0 := by rw [h_om.2.2.1, hj0, Nat.zero_sub]
          have hB0 : I.B = 0 := by
            have hall := Finset.sum_eq_zero_iff.mp (show ∑ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset X,
              ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
                (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X q) = 0 from hj0)
            dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
            refine Finset.sum_eq_zero fun q hqS => ?_
            have hsi := hall q hqS
            unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin at hsi
            by_contra hpos
            rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hpos), Nat.sub_zero] at hsi; norm_num at hsi
          rw [hk1, hj0_0, hell0, hs0, hB0]
      exact if_congr (eq_comm.trans hdeg_iff) rfl rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    unfold primeConditionedReflectedBucket
    simp
  · rw [map_sum]
    have h1 : ∀ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
        MvPolynomial.eval (fun _ => (1 : ℤ))
          (wavesetFlicker5MarkerPoly A ((2 * M - p) / A) ((2 * M - p) % A)) = (1 : ℤ) :=
      fun _ _ => by unfold wavesetFlicker5MarkerPoly; simp
    rw [Finset.sum_congr rfl h1]
    simp

end

end ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
