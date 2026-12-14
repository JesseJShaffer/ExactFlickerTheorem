module

public import FlickerWaveform.PrimeWavePulseFlickerBridge
public import FlickerWaveform.ExactSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.ExactFlicker

@[expose] public section

/-- **WaveSet Placement Monomial `W_A(n; q, x) = w(n) * q^{⌊n/A⌋} * x^{n mod A}` (`IdeasConvoContinued.pdf` p. 11 §3):**
    Represented as `Polynomial (Polynomial ℚ)` where outer `X` is `q` (wave index `t = ⌊n/A⌋`) and inner `X` is `x` (slot `r = n mod A`). -/
noncomputable def wavesetPlacementMonomial (A n : ℕ) (w : ℕ → ℚ) :
    Polynomial (Polynomial ℚ) :=
  Polynomial.monomial (n / A) (Polynomial.monomial (n % A) (w n))

/-- **Representation 1 — WaveSet Pulse-Grid Positional Flicker Series `F_τ^{Wave, Grid}(q, x; A, W, U)` (p. 11 §3.1, over `2 ≤ n ≤ U`, `t = 0..⌊U/A⌋`):** -/
noncomputable def pulseGridFlickerPoly
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (w : ℕ → ℚ) (A W U : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ t ∈ Finset.range (U / A + 1),
    ∑ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
      let n := A * t + r
      if 2 ≤ n ∧ n ≤ U ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp then
        wavesetPlacementMonomial A n w
      else 0

/-- Coprime GPF-shell precursor `m_{shell}(n) = n / gpf(n)^{v_{gpf}(n)}` (`GPF(m_{shell}) < GPF(n)`) vs.
    one-step GPF cofactor `m_{one}(n) = n / gpf(n)` (`GPF(m_{one}) ≤ GPF(n)`), resolving the Page 7/11/12 `$m$` overload! -/
def gpfMaxPrime (n : ℕ) : ℕ :=
  if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
  else 1

def gpfCofactorOne (n : ℕ) : ℕ := n / gpfMaxPrime n

def gpfShellPrecursor (n : ℕ) : ℕ :=
  let p := gpfMaxPrime n
  n / (p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)

/-- **Representation 2 — Disjoint GPF / Quotient-Zone Source Positional Flicker Series `F_τ^{Wave, QZ}(q, x; A, W, U)` (p. 11 §3.2, over `2 ≤ n ≤ U`, `Coprime n W`):** -/
noncomputable def quotientZoneFlickerPoly
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (w : ℕ → ℚ) (A W U : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ p ∈ (Finset.Icc 2 U).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W)),
    ∑ m_sh ∈ (Finset.Icc 1 (U / p)).filter (fun m => Nat.Coprime m W ∧ (m = 1 ∨ gpfMaxPrime m < p)),
      ∑ e ∈ Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec (U / m_sh) p),
        let n := m_sh * (p ^ e)
        if n ≤ U ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp then
          wavesetPlacementMonomial A n w
        else 0

/-- **Standardized 3-Tier Odd-Carrier Gap Polynomials (`IdeasConvoContinued.pdf` p. 11 §4):** -/
noncomputable def oddCarrierStepPolyG (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (y - x) +
      oddCarrierStepPolyG w_ep (y :: xs)

noncomputable def oddCarrierIntGapPolyH (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (y - x - 1) +
      oddCarrierIntGapPolyH w_ep (y :: xs)

noncomputable def oddCarrierInteriorPolyZ (w_ep : ℕ → ℚ) : List ℕ → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ ((y - x) / 2 - 1) +
      oddCarrierInteriorPolyZ w_ep (y :: xs)

/-- **Parent-Prime-to-Composite TDM Genealogical Generators (`IdeasConvoContinued.pdf` p. 12 top!):** -/
noncomputable def tdmParentLPFToSpeciesPoly
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (w : ℕ → ℚ) (I : Finset ℕ) : Polynomial ℚ :=
  ∑ n ∈ I.filter (fun n => 2 ≤ n ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp),
    Polynomial.monomial (n - n.minFac) (w n)

noncomputable def tdmParentGPFToSpeciesPoly
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (w : ℕ → ℚ) (I : Finset ℕ) : Polynomial ℚ :=
  ∑ n ∈ I.filter (fun n => 2 ≤ n ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp),
    Polynomial.monomial (n - gpfMaxPrime n) (w n)

/-- **`Step253b` Three Distinct Genealogical TDM Distances (`ResearchConvoBisections.pdf` pp. 33, 46, 74 — Artifact 4 Fix):** -/
def offsetFromLPF (n : ℕ) : ℕ := n - n.minFac
def offsetFromGPF (n : ℕ) : ℕ := (gpfCofactorOne n - 1) * gpfMaxPrime n
def powerStepOffset (n : ℕ) : ℕ := n - n / n.minFac

/-- **Wave-to-Wave Flicker Species Turnover Matrix `K_{σ, τ}(A, W, t)` & `Turn(A, W, t)` (`F47`–`F48`):** -/
def waveSpeciesTurnoverEntry
    (A W t : ℕ)
    (spCurr spNext : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : ℕ :=
  ((Finset.range A).filter (fun r =>
    r.gcd W = 1 ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = spCurr ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r) = spNext)).card

def waveTotalSpeciesSwitching (A W t : ℕ) : ℕ :=
  ((Finset.range A).filter (fun r =>
    r.gcd W = 1 ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) ≠
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r))).card

/-- **Master Exact Flicker Window Ledger (`ExactFlickerCertificate`):** -/
structure ExactFlickerCertificate (A t_0 J r : ℕ) where
  windowCard : ℕ
  primePAQuota : ℕ
  pseudoSquareQuota : ℕ
  chain3CubeQuota : ℕ
  lpfResidualQuota : ℕ
  compositeOtherQuota : ℕ
  unitQuota : ℕ
  h_card_eq : windowCard = J
  h_other_split : chain3CubeQuota + lpfResidualQuota = compositeOtherQuota
  h_conservation : unitQuota + primePAQuota + pseudoSquareQuota + compositeOtherQuota = windowCard
  h_unit_eq : unitQuota = ExactSpeciesBridge.affineExactSpeciesQuota .UNIT A t_0 J r
  h_primePA_eq : primePAQuota = ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r
  h_pseudoSq_eq : pseudoSquareQuota =
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_SQ A t_0 J r
  h_chain3_eq : chain3CubeQuota =
    ExactSpeciesBridge.affineExactSpeciesQuota .C_A A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A_C_A A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B_C_A A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .C_C A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .P_C A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .SQ_C A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .P_SQ_C A t_0 J r
  h_lpfRes_eq : lpfResidualQuota =
    ExactSpeciesBridge.affineExactSpeciesQuota .P_B A t_0 J r +
    ExactSpeciesBridge.affineExactSpeciesQuota .P_SQ A t_0 J r
  h_other_eq : compositeOtherQuota =
    ∑ sp ∈ ({.P_B, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C} :
      Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14),
      ExactSpeciesBridge.affineExactSpeciesQuota sp A t_0 J r

private theorem gpfMaxPrime_spec {n : ℕ} (hn2 : 2 ≤ n) :
    Nat.Prime (gpfMaxPrime n) ∧ gpfMaxPrime n ∣ n ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ gpfMaxPrime n := by
  have hn1 : 1 ≤ n := by linarith
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_in : n.minFac ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hm_pr, Nat.minFac_dvd n⟩
  have hne : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty := ⟨n.minFac, hm_in⟩
  have hgpf : gpfMaxPrime n = (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' hne := by
    unfold gpfMaxPrime; split_ifs; rfl
  rw [hgpf]
  obtain ⟨hp_pr, hp_dvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp
      (Finset.max'_mem _ hne)
  refine ⟨hp_pr, hp_dvd, fun q hq_pr hq_dvd => Finset.le_max' _ q ?_⟩
  exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hq_pr, hq_dvd⟩

private theorem minFac_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he1 : 1 ≤ e) :
    (p ^ e).minFac = p := by
  have hpos : 2 ≤ p ^ e := le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos he1)
  have hm_pr : Nat.Prime (p ^ e).minFac := Nat.minFac_prime (by linarith)
  exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp (hm_pr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ e)))

/-- **`Step253b` Three Genealogical TDM Distance Laws & Stage-`s` Rough Floor Bounds (`ResearchConvoBisections.pdf` p. 74):** -/
theorem three_genealogical_tdm_distances_identities {s n p e : ℕ}
    (hs1 : 1 ≤ s) (h2 : 2 ≤ n) :
    let q_next := NumberLine_ObstructionDensity_Bisection.stageNextPrime s
    offsetFromGPF n = n - gpfMaxPrime n ∧
    (¬ Nat.Prime n → Nat.Coprime n (NumberLine_ObstructionDensity_Bisection.stagePrimorial s) →
      q_next * (q_next - 1) ≤ offsetFromLPF n) ∧
    (Nat.Prime p → 2 ≤ e → powerStepOffset (p ^ e) = p ^ (e - 1) * (p - 1)) ∧
    (Nat.Prime p → q_next ≤ p → q_next ^ 2 * (q_next - 1) ≤ powerStepOffset (p ^ 3)) := by
  dsimp only
  have hpow_step : ∀ {q k : ℕ}, Nat.Prime q → 2 ≤ k → powerStepOffset (q ^ k) = q ^ (k - 1) * (q - 1) := by
    intro q k hq hk2
    unfold powerStepOffset
    rw [minFac_prime_pow hq (by linarith)]
    have hk_eq : q ^ k = q ^ (k - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel (by linarith : 1 ≤ k), pow_succ]
    rw [hk_eq, Nat.mul_div_cancel _ hq.pos, Nat.mul_sub_left_distrib, mul_one]
  refine ⟨?_, ?_, fun hp he => hpow_step hp he, ?_⟩
  · obtain ⟨_, hg_dvd, _⟩ := gpfMaxPrime_spec h2
    unfold offsetFromGPF gpfCofactorOne
    rw [Nat.sub_mul, one_mul, Nat.div_mul_cancel hg_dvd]
  · intro hnp hcop
    have hqm := NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1
      hs1 hcop (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd n)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hnp
    unfold offsetFromLPF
    calc
      NumberLine_ObstructionDensity_Bisection.stageNextPrime s *
          (NumberLine_ObstructionDensity_Bisection.stageNextPrime s - 1)
          ≤ n.minFac * (n.minFac - 1) := Nat.mul_le_mul hqm (Nat.sub_le_sub_right hqm 1)
      _ = n.minFac * n.minFac - n.minFac := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ ≤ n - n.minFac := Nat.sub_le_sub_right hm_sq n.minFac
  · intro hp hqp
    rw [hpow_step hp (by norm_num : 2 ≤ 3)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hqp 2) (Nat.sub_le_sub_right hqp 1)

/-- **Guarded WaveSet Catalan Sign-Transport Law (`IdeasConvoContinued.pdf` p. 11 §3, with caught `2 ∣ A` guard):**
    For any **even** anchor `A` (`hA_even : A % 2 = 0`), `χ_4(At + r) = (-1)^{t * [A % 4 == 2]} * χ_4(r)`. -/
theorem waveset_chi4_sign_transport {A t r : ℕ} (hA_even : A % 2 = 0) :
    Topologies.ModularSignatures.chi4Nat (A * t + r) =
      (if A % 4 == 2 then (-1 : ℤ) ^ t else 1) * Topologies.ModularSignatures.chi4Nat r := by
  have hA_mod4 : A % 4 = 0 ∨ A % 4 = 2 := by
    have hlt4 : A % 4 < 4 := Nat.mod_lt A (by norm_num)
    have hdm4 := Nat.div_add_mod A 4
    have hrem2 : (A % 4) % 2 = 0 := by
      have : (4 * (A / 4) + A % 4) % 2 = 0 := by rw [hdm4]; exact hA_even
      rw [show 4 * (A / 4) + A % 4 = A % 4 + (2 * (A / 4)) * 2 by ring,
        Nat.add_mul_mod_self_right] at this
      exact this
    rcases hr_eq : A % 4 with _ | _ | _ | _ | u
    · exact Or.inl rfl
    · rw [hr_eq] at hrem2; norm_num at hrem2
    · exact Or.inr rfl
    · rw [hr_eq] at hrem2; norm_num at hrem2
    · rw [hr_eq] at hlt4; linarith
  have hpar : (A * t + r) % 2 = r % 2 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hA_even
    rw [hk, show 2 * k * t + r = r + (k * t) * 2 by ring, Nat.add_mul_mod_self_right]
  rcases hA_mod4 with h0 | h2
  · have hb : (A % 4 == 2) = false := by rw [h0]; rfl
    simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have h4 : (A * t + r) % 4 = r % 4 := by
      rw [hk, show 4 * k * t + r = r + (k * t) * 4 by ring, Nat.add_mul_mod_self_right]
    unfold Topologies.ModularSignatures.chi4Nat
    rw [hpar, h4]
  · have hb : (A % 4 == 2) = true := by rw [h2]; rfl
    simp only [hb, ↓reduceIte]
    induction t with
    | zero => simp
    | succ m ih =>
      have hstep_par : (A * (m + 1) + r) % 2 = (A * m + r) % 2 := by
        rw [show A * (m + 1) + r = A + (A * m + r) by ring, Nat.add_mod, hA_even, zero_add, Nat.mod_mod]
      have hstep_chi : Topologies.ModularSignatures.chi4Nat (A * (m + 1) + r) =
          -Topologies.ModularSignatures.chi4Nat (A * m + r) := by
        set y := A * m + r
        unfold Topologies.ModularSignatures.chi4Nat
        rw [hstep_par]
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · simp [hy0]
        · have hy_odd : (y % 2 == 0) = false := by rw [hy1]; rfl
          have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by
            have hlt : y % 4 < 4 := Nat.mod_lt y (by norm_num)
            have hdm := Nat.div_add_mod y 4
            have hmod2 : (y % 4) % 2 = 1 := by
              have : (4 * (y / 4) + y % 4) % 2 = 1 := by rw [hdm]; exact hy1
              rw [show 4 * (y / 4) + y % 4 = y % 4 + (2 * (y / 4)) * 2 by ring,
                Nat.add_mul_mod_self_right] at this
              exact this
            rcases h_eq : y % 4 with _ | _ | _ | _ | u
            · rw [h_eq] at hmod2; norm_num at hmod2
            · exact Or.inl rfl
            · rw [h_eq] at hmod2; norm_num at hmod2
            · exact Or.inr rfl
            · rw [h_eq] at hlt; linarith
          have hadd4 : (A * (m + 1) + r) % 4 = (2 + y % 4) % 4 := by
            change (A * (m + 1) + r) % 4 = (2 + (A * m + r) % 4) % 4
            rw [show A * (m + 1) + r = A + (A * m + r) by ring, Nat.add_mod, h2]
          rw [hy_odd, hadd4]
          rcases hy4 with h1 | h3
          · rw [h1]; norm_num
          · rw [h3]; norm_num
      rw [hstep_chi, ih (hstep_par.symm.trans hpar), pow_succ]
      ring

private theorem eMaxAux_upper_local {x fuel m : ℕ} (hx : 2 ≤ x) (hm : 1 ≤ m) (hfuel : m ≤ fuel) :
    m < x ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel m + 1) := by
  induction fuel generalizing m with
  | zero => linarith
  | succ fuel ih =>
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux
    by_cases hxm : x ≤ m
    · simp only [hx, hxm, and_self, ↓reduceIte]
      have hdm : x * (m / x) + m % x = m := Nat.div_add_mod m x
      have hrem_le : m % x + 1 ≤ x := Nat.succ_le_of_lt (Nat.mod_lt m (by linarith))
      have hq1 : 1 ≤ m / x := Nat.div_pos hxm (by linarith)
      have hq_fuel : m / x ≤ fuel := by
        have h2q : 2 * (m / x) ≤ x * (m / x) := Nat.mul_le_mul_right (m / x) hx
        linarith [Nat.mul_div_le m x]
      have hhi := ih hq1 hq_fuel
      have hp2 :
          x ^ (1 + Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) + 1) =
            x * x ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) + 1) := by ring
      rw [hp2]
      have hmul_le := Nat.mul_le_mul_left x (Nat.succ_le_of_lt hhi)
      exact Nat.lt_of_succ_le (by linarith)
    · simp only [hxm, and_false, ↓reduceIte, zero_add, pow_one]
      exact Nat.lt_of_not_ge hxm

private theorem eDepthExec_pow_self {p e : ℕ} (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e) p = e := by
  obtain ⟨hd, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
      (pow_pos hp.pos e) hp.two_le
  apply le_antisymm
  · by_contra hgt
    have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hdvd : p ^ (e + 1) ∣ p ^ e := dvd_trans (pow_dvd_pow p hle) hd
    have hlt : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
    linarith [Nat.le_of_dvd (pow_pos hp.pos e) hdvd]
  · by_contra hlt
    exact hnot (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)))

/-- **Master Dual Positional WaveSet Flicker Equivalence (`IdeasConvoContinued.pdf` p. 11 §3.1 = §3.2):**
    WaveSet Pulse-Grid Form (`pulseGridFlickerPoly`) equals Disjoint GPF / Quotient-Zone Form (`quotientZoneFlickerPoly`)
    identically in `Polynomial (Polynomial ℚ)` for every species `sp ≠ .UNIT`! -/
theorem pulseGridFlickerPoly_eq_quotientZoneFlickerPoly
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (_hsp : sp ≠ .UNIT) (w : ℕ → ℚ) {A W U : ℕ} (hA : 1 ≤ A) (_hW : 1 ≤ W) (hdvd : W ∣ A) :
    pulseGridFlickerPoly sp w A W U = quotientZoneFlickerPoly sp w A W U := by
  set S_target := (Finset.Icc 2 U).filter
    (fun n => Nat.Coprime n W ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)
  have hcop_modA : ∀ t r : ℕ, Nat.Coprime (A * t + r) W ↔ Nat.Coprime r W := by
    intro t r
    obtain ⟨k, rfl⟩ := hdvd
    rw [show W * k * t + r = r + (k * t) * W by ring]
    exact PrefixCoset_Definition.coprime_add_mul_self r (k * t) W
  have hlhs : pulseGridFlickerPoly sp w A W U = ∑ n ∈ S_target, wavesetPlacementMonomial A n w := by
    unfold pulseGridFlickerPoly
    rw [Finset.sum_sigma']
    set G := ((Finset.range (U / A + 1)).sigma
      (fun _ => (Finset.range A).filter (fun r => Nat.Coprime r W))).filter
      (fun tr => 2 ≤ A * tr.1 + tr.2 ∧ A * tr.1 + tr.2 ≤ U ∧
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * tr.1 + tr.2) = sp)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun tr _ => A * tr.1 + tr.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro tr htr
      obtain ⟨htr_sig, hn2, hnU, hsp_n⟩ := Finset.mem_filter.mp htr
      obtain ⟨_, hr_mem⟩ := Finset.mem_sigma.mp htr_sig
      have hr_cop := (Finset.mem_filter.mp hr_mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnU⟩, (hcop_modA tr.1 tr.2).mpr hr_cop, hsp_n⟩
    · intro tr₁ h₁ tr₂ h₂ heq
      have hr₁ : tr₁.2 < A := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h₁).1).2).1
      have hr₂ : tr₂.2 < A := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h₂).1).2).1
      have hdiv₁ : (A * tr₁.1 + tr₁.2) / A = tr₁.1 := by
        rw [Nat.add_comm, mul_comm A tr₁.1, Nat.add_mul_div_right _ _ hA,
          Nat.div_eq_zero_iff.mpr (Or.inr hr₁), zero_add]
      have hdiv₂ : (A * tr₂.1 + tr₂.2) / A = tr₂.1 := by
        rw [Nat.add_comm, mul_comm A tr₂.1, Nat.add_mul_div_right _ _ hA,
          Nat.div_eq_zero_iff.mpr (Or.inr hr₂), zero_add]
      have ht_eq : tr₁.1 = tr₂.1 := by rw [← hdiv₁, heq, hdiv₂]
      cases tr₁; cases tr₂
      dsimp only at ht_eq heq
      subst ht_eq
      exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel heq))
    · intro n hn
      obtain ⟨hn_icc, hn_cop, hsp_n⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn2, hnU⟩ := Finset.mem_Icc.mp hn_icc
      have hdm : A * (n / A) + n % A = n := Nat.div_add_mod n A
      refine ⟨⟨n / A, n % A⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩, hdm⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnU))
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hA), ?_⟩
        exact (hcop_modA (n / A) (n % A)).mp (hdm.symm ▸ hn_cop)
      · rw [hdm]; exact ⟨hn2, hnU, hsp_n⟩
  have hrhs : quotientZoneFlickerPoly sp w A W U = ∑ n ∈ S_target, wavesetPlacementMonomial A n w := by
    unfold quotientZoneFlickerPoly
    rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter]
    set P_set := (Finset.Icc 2 U).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W))
    set M_set := fun p : ℕ => (Finset.Icc 1 (U / p)).filter (fun m => Nat.Coprime m W ∧ (m = 1 ∨ gpfMaxPrime m < p))
    set E_set := fun pm : Sigma (fun _ : ℕ => ℕ) =>
      Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec (U / pm.2) pm.1)
    set Q := ((P_set.sigma M_set).sigma E_set).filter
      (fun pme => pme.1.2 * (pme.1.1 ^ pme.2) ≤ U ∧
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (pme.1.2 * (pme.1.1 ^ pme.2)) = sp)
    have h_recov : ∀ pme ∈ Q,
        let p := pme.1.1; let m := pme.1.2; let e := pme.2; let n := m * (p ^ e)
        2 ≤ n ∧ gpfMaxPrime n = p ∧
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = e ∧
        gpfShellPrecursor n = m := by
      intro pme hpme
      dsimp only
      obtain ⟨hpme_sig, _, _⟩ := Finset.mem_filter.mp hpme
      obtain ⟨hpm_sig, he_mem⟩ := Finset.mem_sigma.mp hpme_sig
      obtain ⟨hp_mem, hm_mem⟩ := Finset.mem_sigma.mp hpm_sig
      obtain ⟨_, hp_pr, _⟩ := Finset.mem_filter.mp hp_mem
      obtain ⟨hm_icc, _, hm_gpf⟩ := Finset.mem_filter.mp hm_mem
      have hm1 : 1 ≤ pme.1.2 := (Finset.mem_Icc.mp hm_icc).1
      have he1 : 1 ≤ pme.2 := (Finset.mem_Icc.mp he_mem).1
      set p := pme.1.1; set m := pme.1.2; set e := pme.2; set n := m * (p ^ e)
      have hn2 : 2 ≤ n := by
        calc
          2 ≤ 1 * p ^ 1 := by simp [hp_pr.two_le]
          _ ≤ m * p ^ e := Nat.mul_le_mul hm1 (Nat.pow_le_pow_right hp_pr.pos he1)
      have hp_not_m : ¬ (p ∣ m) := by
        intro hpm
        rcases hm_gpf with hm_eq1 | hlt_gpf
        · rw [hm_eq1] at hpm; exact hp_pr.not_dvd_one hpm
        · have hm2 : 2 ≤ m := le_trans hp_pr.two_le (Nat.le_of_dvd hm1 hpm)
          exact not_le_of_gt hlt_gpf ((gpfMaxPrime_spec hm2).2.2 p hp_pr hpm)
      have hgpf_eq : gpfMaxPrime n = p := by
        obtain ⟨hg_pr, hg_dvd, hg_max⟩ := gpfMaxPrime_spec hn2
        apply le_antisymm
        · rcases hg_pr.dvd_mul.mp hg_dvd with hgm | hgp
          · rcases hm_gpf with hm_eq1 | hlt_gpf
            · rw [hm_eq1] at hgm; exact absurd hgm hg_pr.not_dvd_one
            · have hm2 : 2 ≤ m := le_trans hg_pr.two_le (Nat.le_of_dvd hm1 hgm)
              exact le_of_lt (lt_of_le_of_lt ((gpfMaxPrime_spec hm2).2.2 _ hg_pr hgm) hlt_gpf)
          · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hg_pr hp_pr).mp (hg_pr.dvd_of_dvd_pow hgp))
        · exact hg_max p hp_pr (dvd_mul_of_dvd_right (dvd_pow_self p (by linarith)) m)
      have he_m0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p = 0 := by
        obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp_pr.two_le
        by_contra hne0
        exact hp_not_m (dvd_trans (dvd_pow_self p hne0) hd)
      have he_n : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = e := by
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hm1 (pow_pos hp_pr.pos e) hp_pr,
          he_m0, zero_add, eDepthExec_pow_self hp_pr]
      have hm_eq : gpfShellPrecursor n = m := by
        unfold gpfShellPrecursor
        rw [hgpf_eq]
        dsimp only
        rw [he_n, Nat.mul_div_cancel _ (pow_pos hp_pr.pos e)]
      exact ⟨hn2, hgpf_eq, he_n, hm_eq⟩
    refine Finset.sum_bij (fun pme _ => pme.1.2 * (pme.1.1 ^ pme.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro pme hpme
      obtain ⟨hn2, _, _, _⟩ := h_recov pme hpme
      obtain ⟨hpme_sig, hnU, hsp_n⟩ := Finset.mem_filter.mp hpme
      obtain ⟨hpm_sig, _⟩ := Finset.mem_sigma.mp hpme_sig
      obtain ⟨hp_mem, hm_mem⟩ := Finset.mem_sigma.mp hpm_sig
      obtain ⟨_, hp_pr, hp_ndvdW⟩ := Finset.mem_filter.mp hp_mem
      have hm_cop := (Finset.mem_filter.mp hm_mem).2.1
      have hp_cop : Nat.Coprime pme.1.1 W := hp_pr.coprime_iff_not_dvd.mpr hp_ndvdW
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnU⟩,
        Nat.Coprime.mul_left hm_cop (hp_cop.pow_left pme.2), hsp_n⟩
    · intro a ha b hb heq
      obtain ⟨_, hap, hae, ham⟩ := h_recov a ha
      obtain ⟨_, hbp, hbe, hbm⟩ := h_recov b hb
      have hp_eq : a.1.1 = b.1.1 := by rw [← hap, heq, hbp]
      have hm_eq : a.1.2 = b.1.2 := by rw [← ham, heq, hbm]
      have he_eq : a.2 = b.2 := by rw [← hae, heq, hp_eq, hbe]
      rcases a with ⟨⟨ap, am⟩, ae⟩
      rcases b with ⟨⟨bp, bm⟩, be⟩
      dsimp only at hp_eq hm_eq he_eq
      subst hp_eq; subst hm_eq; subst he_eq
      rfl
    · intro n hn
      obtain ⟨hn_icc, hn_cop, hsp_n⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn2, hnU⟩ := Finset.mem_Icc.mp hn_icc
      have hn1 : 1 ≤ n := by linarith
      obtain ⟨hp_pr, hp_dvd, hp_max⟩ := gpfMaxPrime_spec hn2
      set p := gpfMaxPrime n
      set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
      set m := gpfShellPrecursor n
      obtain ⟨hpe_dvd, hpe_not⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp_pr.two_le
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 0 :=
          Nat.eq_zero_of_not_pos h0
        rw [he0, zero_add, pow_one] at hpe_not
        exact hpe_not hp_dvd
      have hprod : m * p ^ e = n := Nat.div_mul_cancel hpe_dvd
      have hm1 : 1 ≤ m := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hprod; linarith
      have hp_le_U : p ≤ U := le_trans (Nat.le_of_dvd hn1 hp_dvd) hnU
      have hp_ndvdW : ¬ (p ∣ W) := fun hdW =>
        hp_pr.not_dvd_one (hn_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hdW)
      have hm_le_Up : m ≤ U / p := by
        rw [Nat.le_div_iff_mul_le hp_pr.pos]
        calc
          m * p = m * p ^ 1 := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp_pr.pos he1)
          _ ≤ U := hprod ▸ hnU
      have hm_cop : Nat.Coprime m W :=
        Nat.coprime_of_dvd' fun c _ hcm hcW =>
          hn_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hcm ⟨p ^ e, by rw [← hprod, mul_comm]⟩) hcW
      have hm_gpf : m = 1 ∨ gpfMaxPrime m < p := by
        rcases eq_or_lt_of_le hm1 with h_eq1 | hm_gt1
        · exact Or.inl h_eq1.symm
        · right
          obtain ⟨hq_pr, hq_m, _⟩ := gpfMaxPrime_spec (Nat.succ_le_of_lt hm_gt1)
          have hq_n : gpfMaxPrime m ∣ n := dvd_trans hq_m ⟨p ^ e, by rw [← hprod, mul_comm]⟩
          have hq_le : gpfMaxPrime m ≤ p := hp_max _ hq_pr hq_n
          have hq_ne : gpfMaxPrime m ≠ p := fun heq => by
            have hbad : p ^ e * p ∣ p ^ e * m := mul_dvd_mul_left (p ^ e) (heq ▸ hq_m)
            rw [mul_comm (p ^ e) m, hprod, ← pow_succ] at hbad
            exact hpe_not hbad
          exact lt_of_le_of_ne hq_le hq_ne
      have hpe_le_Um : p ^ e ≤ U / m :=
        (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm, hprod]; exact hnU)
      have hUm_pos : 1 ≤ U / m := le_trans (pow_pos hp_pr.pos e) hpe_le_Um
      have he_le_emax : e ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec (U / m) p := by
        have hhi := eMaxAux_upper_local hp_pr.two_le hUm_pos le_rfl
        have hlt_pow : p ^ e < p ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec (U / m) p + 1) :=
          lt_of_le_of_lt hpe_le_Um hhi
        by_contra hgt
        have hle := Nat.pow_le_pow_right hp_pr.pos (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
        exact not_le_of_gt hlt_pow hle
      refine ⟨⟨⟨p, m⟩, e⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, hprod⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_U⟩, hp_pr, hp_ndvdW⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le_Up⟩, hm_cop, hm_gpf⟩
      · exact Finset.mem_Icc.mpr ⟨he1, he_le_emax⟩
      · rw [hprod]; exact ⟨hnU, hsp_n⟩
  rw [hlhs, hrhs]

/-- **Standardized Odd-Lattice Gap Bridge (`IdeasConvoContinued.pdf` p. 11 §4):**
    For any strictly increasing list `bs` of odd integers, `G_{F,I}(y) = y * H^ℤ_{F,I}(y) = y^2 * Z^{odd}_{F,I}(y^2)`. -/
theorem oddCarrier_gap_three_tier_identities (w_ep : ℕ → ℚ) {bs : List ℕ}
    (h_inc : List.IsChain (· < ·) bs) (h_odd : ∀ b ∈ bs, b % 2 = 1) :
    oddCarrierStepPolyG w_ep bs = Polynomial.X * oddCarrierIntGapPolyH w_ep bs ∧
    oddCarrierStepPolyG w_ep bs =
      (Polynomial.X : Polynomial ℚ) ^ 2 *
        (oddCarrierInteriorPolyZ w_ep bs).comp ((Polynomial.X : Polynomial ℚ) ^ 2) := by
  match bs with
  | [] => simp [oddCarrierStepPolyG, oddCarrierIntGapPolyH, oddCarrierInteriorPolyZ]
  | [_] => simp [oddCarrierStepPolyG, oddCarrierIntGapPolyH, oddCarrierInteriorPolyZ]
  | x :: y :: xs =>
    obtain ⟨hxy, h_tail_inc⟩ := List.isChain_cons_cons.mp h_inc
    have hx_odd : x % 2 = 1 := h_odd x List.mem_cons_self
    have hy_odd : y % 2 = 1 := h_odd y (List.mem_cons_of_mem x List.mem_cons_self)
    have h_tail_odd : ∀ b ∈ y :: xs, b % 2 = 1 := fun b hb => h_odd b (List.mem_cons_of_mem x hb)
    obtain ⟨ih1, ih2⟩ := oddCarrier_gap_three_tier_identities w_ep h_tail_inc h_tail_odd
    have hx_eq : 2 * (x / 2) + 1 = x := by have := Nat.div_add_mod x 2; linarith
    have hy_eq : 2 * (y / 2) + 1 = y := by have := Nat.div_add_mod y 2; linarith
    have hdiv_lt : x / 2 < y / 2 := by linarith
    set k := y / 2 - x / 2
    have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hdiv_lt
    have hdiff : y - x = 2 * k := by
      have : x + 2 * k = y := by linarith [Nat.sub_add_cancel (le_of_lt hdiv_lt)]
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hdiv2 : (y - x) / 2 = k := by rw [hdiff, Nat.mul_div_right k (by norm_num)]
    have hsub1 : (y - x - 1) + 1 = y - x := Nat.sub_add_cancel (by linarith)
    have hpow_step1 : (Polynomial.X : Polynomial ℚ) ^ (y - x) =
        Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ (y - x - 1) := by
      conv_lhs => rw [← hsub1, pow_succ']
    have hpow_step2 : (Polynomial.X : Polynomial ℚ) ^ (y - x) =
        (Polynomial.X : Polynomial ℚ) ^ 2 * ((Polynomial.X : Polynomial ℚ) ^ 2) ^ (k - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      linarith [Nat.sub_add_cancel hk1]
    simp only [oddCarrierStepPolyG, oddCarrierIntGapPolyH, oddCarrierInteriorPolyZ]
    refine ⟨?_, ?_⟩
    · rw [ih1, hpow_step1]; ring
    · rw [ih2, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, hdiv2, hpow_step2]
      ring

/-- **Parent-Prime-to-Composite TDM Propagation Lower Bound & GPF Cofactor Identity (`IdeasConvoContinued.pdf` p. 12 top):** -/
theorem tdm_parent_to_composite_offset_laws {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    n.minFac * (n.minFac - 1) ≤ n - n.minFac ∧
    n - gpfMaxPrime n = (gpfCofactorOne n - 1) * gpfMaxPrime n := by
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hnp
  obtain ⟨_, hg_dvd, _⟩ := gpfMaxPrime_spec hn
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_sub_left_distrib, mul_one]
    exact Nat.sub_le_sub_right hm_sq n.minFac
  · unfold gpfCofactorOne
    rw [Nat.sub_mul, one_mul, Nat.div_mul_cancel hg_dvd]

/-- `F47`–`F48`: Wave-to-wave turnover marginal & diagonal-plus-switching conservation on `t ≥ 1, W ∣ A`. -/
theorem waveSpeciesTurnover_marginals_and_sum {A W t : ℕ}
    (hA : 2 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) (ht : 1 ≤ t) :
    let S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
      [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
    (∑ sp₁ ∈ S13.toFinset, ∑ sp₂ ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp₁ sp₂) =
      PrefixCoset_Definition.conditionalAnchorCapacity A W ∧
    (∑ sp ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp sp) + waveTotalSpeciesSwitching A W t =
      PrefixCoset_Definition.conditionalAnchorCapacity A W := by
  dsimp only
  set S13 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    [.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
  set U_AW := (Finset.range A).filter (fun r => r.gcd W = 1)
  have hcard_U : U_AW.card = PrefixCoset_Definition.conditionalAnchorCapacity A W := by
    rw [← PrefixCoset_Definition.sum_bFilterW_eq_conditionalAnchorCapacity hW hdvd]
    unfold PrefixCoset_Definition.bFilterW
    have h_eq : (∑ r ∈ Finset.range A, if r.gcd W == 1 then (1 : ℕ) else 0) =
        ∑ r ∈ Finset.range A, if r.gcd W = 1 then 1 else 0 :=
      Finset.sum_congr rfl fun r _ => by by_cases hc : r.gcd W = 1 <;> simp [hc]
    rw [h_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← hcard_U]
  refine ⟨?_, ?_⟩
  · symm
    calc
      U_AW.card = ∑ sp₁ ∈ S13.toFinset,
          (U_AW.filter (fun r => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp₁)).card := by
        apply Finset.card_eq_sum_card_fiberwise; intro r _
        exact ExactSpeciesBridge.mem_thirteen_species_of_ne_unit _
          (ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two (by nlinarith [Nat.le_mul_of_pos_right A ht]))
      _ = ∑ sp₁ ∈ S13.toFinset, ∑ sp₂ ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp₁ sp₂ := by
        refine Finset.sum_congr rfl fun sp₁ _ => ?_
        calc
          _ = ∑ sp₂ ∈ S13.toFinset,
                ((U_AW.filter (fun r => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp₁)).filter
                  (fun r => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r) = sp₂)).card := by
            apply Finset.card_eq_sum_card_fiberwise; intro r _
            exact ExactSpeciesBridge.mem_thirteen_species_of_ne_unit _
              (ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two (by nlinarith))
          _ = _ := Finset.sum_congr rfl fun sp₂ _ => by
            unfold waveSpeciesTurnoverEntry; congr 1; ext r; simp [U_AW, and_assoc]
  · set sameP : ℕ → Prop := fun r =>
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * (t + 1) + r)
    have hpart : (U_AW.filter sameP).card + (U_AW.filter (fun r => ¬ sameP r)).card = U_AW.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    have hdiag : (U_AW.filter sameP).card = ∑ sp ∈ S13.toFinset, waveSpeciesTurnoverEntry A W t sp sp := by
      calc
        (U_AW.filter sameP).card = ∑ sp ∈ S13.toFinset,
            ((U_AW.filter sameP).filter (fun r =>
              ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp)).card := by
          apply Finset.card_eq_sum_card_fiberwise; intro r _
          exact ExactSpeciesBridge.mem_thirteen_species_of_ne_unit _
            (ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two (by nlinarith [Nat.le_mul_of_pos_right A ht]))
        _ = _ := Finset.sum_congr rfl fun sp _ => by
          unfold waveSpeciesTurnoverEntry; congr 1; ext r
          simp only [U_AW, sameP, Finset.mem_filter]
          exact ⟨fun ⟨⟨⟨hr, hg⟩, heq⟩, h1⟩ => ⟨hr, hg, h1, heq ▸ h1⟩,
            fun ⟨hr, hg, h1, h2⟩ => ⟨⟨⟨hr, hg⟩, h1.trans h2.symm⟩, h1⟩⟩
    have hsw : (U_AW.filter (fun r => ¬ sameP r)).card = waveTotalSpeciesSwitching A W t := by
      unfold waveTotalSpeciesSwitching; congr 1; ext r; simp [U_AW, sameP, and_assoc]
    rw [← hdiag, ← hsw, hpart]

/-- **`Step35` Bridge F (`F01`–`F03` — Adjacent-Wave Flicker Net Drift, Symmetric-Difference Turnover & OMC Slot Conservation):** -/
theorem wave_adjacent_flicker_net_drift_and_turnover {α : Type*} [DecidableEq α]
    (U_A K_X K_next : Finset α) (hX : K_X ⊆ U_A) (hNext : K_next ⊆ U_A) :
    K_next.card + (K_X \ K_next).card = K_X.card + (K_next \ K_X).card ∧
    (symmDiff K_X K_next).card = (K_next \ K_X).card + (K_X \ K_next).card ∧
    K_X.card + (U_A \ K_X).card = U_A.card ∧
    K_next.card + (U_A \ K_next).card = K_X.card + (U_A \ K_X).card := by
  have hu1 : K_next ∪ (K_X \ K_next) = K_X ∪ K_next := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim Or.inr (fun h' => Or.inl h'.1),
      fun h => (em (x ∈ K_next)).elim Or.inl (fun hn => Or.inr ⟨h.resolve_right hn, hn⟩)⟩
  have hu2 : K_X ∪ (K_next \ K_X) = K_X ∪ K_next := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.1),
      fun h => (em (x ∈ K_X)).elim Or.inl (fun hn => Or.inr ⟨h.resolve_left hn, hn⟩)⟩
  have hd1 : Disjoint K_next (K_X \ K_next) := Finset.disjoint_sdiff
  have hd2 : Disjoint K_X (K_next \ K_X) := Finset.disjoint_sdiff
  have hnet : K_next.card + (K_X \ K_next).card = K_X.card + (K_next \ K_X).card := by
    rw [← Finset.card_union_of_disjoint hd1, hu1, ← hu2, Finset.card_union_of_disjoint hd2]
  have hsymm : (symmDiff K_X K_next).card = (K_next \ K_X).card + (K_X \ K_next).card := by
    rw [Finset.symmDiff_def]
    have hdisj : Disjoint (K_X \ K_next) (K_next \ K_X) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [Finset.card_union_of_disjoint hdisj, add_comm]
  have h_sub_card : ∀ {K : Finset α}, K ⊆ U_A → K.card + (U_A \ K).card = U_A.card := by
    intro K hK
    have huK : K ∪ (U_A \ K) = U_A := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun hx => hK hx) And.left,
        fun hx => (em (x ∈ K)).elim Or.inl (fun hn => Or.inr ⟨hx, hn⟩)⟩
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, huK]
  have hcX : K_X.card + (U_A \ K_X).card = U_A.card := h_sub_card hX
  have hcN : K_next.card + (U_A \ K_next).card = U_A.card := h_sub_card hNext
  exact ⟨hnet, hsymm, hcX, hcN.trans hcX.symm⟩

theorem exactFlicker_master_conservation {A t_0 J r : ℕ} (_hA : 1 ≤ A) (_hr_pos : 1 ≤ A * t_0 + r) :
    ∃ C : ExactFlickerCertificate A t_0 J r,
      C.primePAQuota = ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r ∧
      C.pseudoSquareQuota =
        ExactSpeciesBridge.affineExactSpeciesQuota .SQ_A A t_0 J r +
        ExactSpeciesBridge.affineExactSpeciesQuota .SQ_B A t_0 J r +
        ExactSpeciesBridge.affineExactSpeciesQuota .SQ_SQ A t_0 J r := by
  let q := fun sp => ExactSpeciesBridge.affineExactSpeciesQuota sp A t_0 J r
  let S_other : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    {.P_B, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}
  let S_all : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
    insert .UNIT (insert .P_A (insert .SQ_A (insert .SQ_B (insert .SQ_SQ S_other))))
  have hcard_Ico : (Finset.Ico t_0 (t_0 + J)).card = J := by simp
  have hsum_all : ∑ sp ∈ S_all, q sp = (Finset.Ico t_0 (t_0 + J)).card := by
    dsimp only [q, ExactSpeciesBridge.affineExactSpeciesQuota]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro t _
    dsimp only
    rw [Finset.mem_coe]
    generalize ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = sp0
    cases sp0 <;> simp [S_all, S_other]
  have h1 : .UNIT ∉ insert .P_A (insert .SQ_A (insert .SQ_B (insert .SQ_SQ S_other))) := by simp [S_other]
  have h2 : .P_A ∉ insert .SQ_A (insert .SQ_B (insert .SQ_SQ S_other)) := by simp [S_other]
  have h3 : .SQ_A ∉ insert .SQ_B (insert .SQ_SQ S_other) := by simp [S_other]
  have h4 : .SQ_B ∉ insert .SQ_SQ S_other := by simp [S_other]
  have h5 : .SQ_SQ ∉ S_other := by simp [S_other]
  dsimp only [S_all] at hsum_all
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5] at hsum_all
  have h_other_expand :
      ∑ sp ∈ S_other, q sp =
        q .P_B + (q .C_A + (q .SQ_A_C_A + (q .SQ_B_C_A +
          (q .C_C + (q .P_SQ + (q .P_C + (q .SQ_C + q .P_SQ_C))))))) := by
    dsimp only [S_other]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  refine ⟨{
    windowCard := (Finset.Ico t_0 (t_0 + J)).card
    primePAQuota := q .P_A
    pseudoSquareQuota := q .SQ_A + q .SQ_B + q .SQ_SQ
    chain3CubeQuota :=
      q .C_A + q .SQ_A_C_A + q .SQ_B_C_A + q .C_C + q .P_C + q .SQ_C + q .P_SQ_C
    lpfResidualQuota := q .P_B + q .P_SQ
    compositeOtherQuota := ∑ sp ∈ S_other, q sp
    unitQuota := q .UNIT
    h_card_eq := hcard_Ico
    h_other_split := by linarith [h_other_expand]
    h_conservation := by linarith
    h_unit_eq := rfl
    h_primePA_eq := rfl
    h_pseudoSq_eq := rfl
    h_chain3_eq := rfl
    h_lpfRes_eq := rfl
    h_other_eq := rfl
  }, rfl, rfl⟩

theorem exactFlicker_square_horizon_pure_PA
    (S : WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    {A t_0 J r : ℕ} (_hA : 2 ≤ A)
    (h_dvd_all : ∀ p : ℕ, Nat.Prime p → p ≤ S.p_curr → p ∣ A)
    (h_cop : Nat.Coprime r A)
    (h_in_seg : ∀ t ∈ Finset.Ico t_0 (t_0 + J), A * t + r ∈ WaveSegmentDefinition.squareHorizonSegment S) :
    ExactSpeciesBridge.affineExactSpeciesQuota .P_A A t_0 J r = J := by
  unfold ExactSpeciesBridge.affineExactSpeciesQuota
  have hfilt : (Finset.Ico t_0 (t_0 + J)).filter
      (fun t => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (A * t + r) = .P_A) =
      Finset.Ico t_0 (t_0 + J) := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    have hseg := h_in_seg t ht
    have hlo : S.p_curr * S.p_curr ≤ A * t + r := (Finset.mem_Ico.mp hseg).1
    have hn2 : 2 ≤ A * t + r := by nlinarith [S.h_curr_prime.two_le]
    rw [ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2]
    by_contra hnp
    have hm_le := WaveSegmentDefinition.composite_in_squareHorizonSegment_minFac_le_p_curr
      S hseg hn2 hnp
    have hm_pr : Nat.Prime (A * t + r).minFac := Nat.minFac_prime (by linarith)
    have hdvd_A : (A * t + r).minFac ∣ A := h_dvd_all _ hm_pr hm_le
    have hdvd_r : (A * t + r).minFac ∣ r :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hdvd_A t)).mp (Nat.minFac_dvd (A * t + r))
    exact hm_pr.not_dvd_one (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_r hdvd_A)
  rw [hfilt]
  simp

end

end ExactFlickerTheorem.FlickerWaveform.ExactFlicker
