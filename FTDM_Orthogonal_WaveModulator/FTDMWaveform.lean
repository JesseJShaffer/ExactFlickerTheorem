module

public import FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform

@[expose] public section

/-- **Progressive 3-Regime Lighthouse + OFM Channel Classification (`Step253a`, `ResearchConvoBisections.pdf` pp. 5–7, 73–74):**
    Distinguishes a progressive Lighthouse `W_s` coupled to Quotient Wave Shears from a static CRT anchor:
    - `LowerLocked`: `p ∣ W_s` (`H_{p,1} = -1`, `H_{p,e} = 0` for `e ≥ 2` on `Coprime X W_s`),
    - `HardMiddlePulse`: `¬ (p ∣ W_s) ∧ p ≤ isqrtExec X_hi` (nested `p^e` phase clocks peel `p^{v_p(X)}`),
    - `UpperQuotientShear`: `isqrtExec X_hi < p` (`p = Q_shear(X)` fires `H_{p,1} = p - 1` linearly at `m = 1` or `m = X / p`). -/
inductive OFMLighthouseRegime where
  | LowerLocked        : OFMLighthouseRegime
  | HardMiddlePulse    : OFMLighthouseRegime
  | UpperQuotientShear : OFMLighthouseRegime
  deriving DecidableEq, Repr

def classifyOFMChannelRegime (W_s X_hi p : ℕ) : OFMLighthouseRegime :=
  if p ∣ W_s then .LowerLocked
  else if p ≤ Topologies.Domains.NaturalNumbers.isqrtExec X_hi then .HardMiddlePulse
  else .UpperQuotientShear

theorem not_both_PA_and_PS_SQ (n : ℕ)
    (hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A)
    (hps : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) : False := by
  unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
    ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at hpa
  unfold ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
    ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at hps
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  by_cases hk0 : I.k = 0 <;> by_cases hj0 : I.j = 0 <;> by_cases hl0 : I.ell = 0
  · simp [hk0, hj0, hl0] at hps
  · simp [hk0, hj0, hl0] at hps
  · simp [hk0, hj0, hl0] at hpa; split_ifs at hpa
  · simp [hk0, hj0, hl0] at hps
  · by_cases hk1 : I.k = 1 <;> simp [hk0, hj0, hl0, hk1] at hps
  · simp [hk0, hj0, hl0] at hps
  · simp [hk0, hj0, hl0] at hps
  · simp [hk0, hj0, hl0] at hps

/-- **Master FTDMDeconstruction (`M_E` / Window Spectral-Species Ledger):**
    Separates any localized window `W : Finset ℕ` into Exact `P_A` primes, Chain-2 `PS_SQ` PseudoSquares,
    Chain-3 `C` (`ell ≥ 1`) absorbers, LPF-residual (`ell = 0`) composites, and LPF-disjoint `lpfChannelFiber` channels. -/
structure FTDMWindowDeconstruction (W : Finset ℕ) where
  primesPA : Finset ℕ
  chain2PseudoSq : Finset ℕ
  chain3CubeAbsorbers : Finset ℕ
  lpfResidualComposites : Finset ℕ
  otherComposites : Finset ℕ
  units : Finset ℕ
  lpfChannelFiber : ℕ → Finset ℕ
  h_units : units = W.filter (· ≤ 1)
  h_primesPA : primesPA =
    W.filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A)
  h_chain2PseudoSq : chain2PseudoSq =
    W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
  h_chain3Cube : chain3CubeAbsorbers =
    W.filter (fun n =>
      2 ≤ n ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
      1 ≤ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell)
  h_lpfResidual : lpfResidualComposites =
    W.filter (fun n =>
      2 ≤ n ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
      (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0)
  h_other_eq : otherComposites = chain3CubeAbsorbers ∪ lpfResidualComposites
  h_disj_chain3_res : Disjoint chain3CubeAbsorbers lpfResidualComposites
  h_lpfFiber : ∀ q, lpfChannelFiber q =
    (chain2PseudoSq ∪ otherComposites).filter (fun n => n.minFac = q)
  h_union : units ∪ ((primesPA ∪ chain2PseudoSq) ∪ otherComposites) = W
  h_card : units.card + primesPA.card + chain2PseudoSq.card + otherComposites.card = W.card

def buildFTDMWindowDeconstruction (W : Finset ℕ) : FTDMWindowDeconstruction W :=
  let units := W.filter (· ≤ 1)
  let primesPA := W.filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A)
  let chain2PseudoSq := W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
  let chain3CubeAbsorbers := W.filter (fun n =>
    2 ≤ n ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
    1 ≤ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell)
  let lpfResidualComposites := W.filter (fun n =>
    2 ≤ n ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0)
  let otherComposites := W.filter (fun n =>
    2 ≤ n ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ)
  let lpfChannelFiber : ℕ → Finset ℕ := fun q =>
    (chain2PseudoSq ∪ otherComposites).filter (fun n => n.minFac = q)
  have h_other_eq : otherComposites = chain3CubeAbsorbers ∪ lpfResidualComposites := by
    ext n
    simp only [otherComposites, chain3CubeAbsorbers, lpfResidualComposites,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hnW, h2, hpa, hps⟩
      by_cases h0 : (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0
      · exact Or.inr ⟨hnW, h2, hpa, hps, h0⟩
      · exact Or.inl ⟨hnW, h2, hpa, hps, Nat.pos_of_ne_zero h0⟩
    · rintro (⟨hnW, h2, hpa, hps, _⟩ | ⟨hnW, h2, hpa, hps, _⟩) <;> exact ⟨hnW, h2, hpa, hps⟩
  have h_disj_chain3_res : Disjoint chain3CubeAbsorbers lpfResidualComposites := by
    refine Finset.disjoint_left.mpr fun n h3 hr => ?_
    have hge1 := (Finset.mem_filter.mp h3).2.2.2.2
    have heq0 := (Finset.mem_filter.mp hr).2.2.2.2
    linarith
  have hdisj_pc : Disjoint primesPA chain2PseudoSq :=
    Finset.disjoint_left.mpr fun n hp hc =>
      not_both_PA_and_PS_SQ n (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hc).2.2
  have hdisj_other : Disjoint (primesPA ∪ chain2PseudoSq) otherComposites := by
    refine Finset.disjoint_left.mpr fun n hpc ho => ?_
    obtain ⟨_, _, hne_pa, hne_ps⟩ := Finset.mem_filter.mp ho
    rcases Finset.mem_union.mp hpc with hp | hc
    · exact hne_pa (Finset.mem_filter.mp hp).2
    · exact hne_ps (Finset.mem_filter.mp hc).2.2
  have hdisj_u : Disjoint units ((primesPA ∪ chain2PseudoSq) ∪ otherComposites) := by
    refine Finset.disjoint_left.mpr fun n hu hrest => ?_
    have hn1 : n ≤ 1 := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_union.mp hrest with hpc | ho
    · rcases Finset.mem_union.mp hpc with hp | hc
      · have hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A :=
          (Finset.mem_filter.mp hp).2
        rcases n with _ | _ | k
        · have h0 : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 0 = .UNIT := rfl
          rw [h0] at hpa; cases hpa
        · have h1 : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 1 = .UNIT := rfl
          rw [h1] at hpa; cases hpa
        · linarith
      · have h2 := (Finset.mem_filter.mp hc).2.1; linarith
    · have h2 := (Finset.mem_filter.mp ho).2.1; linarith
  have h_union : units ∪ ((primesPA ∪ chain2PseudoSq) ∪ otherComposites) = W := by
    ext n
    simp only [units, primesPA, chain2PseudoSq, otherComposites, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hn, _⟩ | ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩)) <;> exact hn
    · intro hn
      by_cases h1 : n ≤ 1
      · exact Or.inl ⟨hn, h1⟩
      · have h2 : 2 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge h1)
        by_cases hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A
        · exact Or.inr (Or.inl (Or.inl ⟨hn, hpa⟩))
        · by_cases hps : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ
          · exact Or.inr (Or.inl (Or.inr ⟨hn, h2, hps⟩))
          · exact Or.inr (Or.inr ⟨hn, h2, hpa, hps⟩)
  have h_card : units.card + primesPA.card + chain2PseudoSq.card + otherComposites.card = W.card := by
    have hcard : (units ∪ ((primesPA ∪ chain2PseudoSq) ∪ otherComposites)).card = W.card :=
      congrArg Finset.card h_union
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_other,
      Finset.card_union_of_disjoint hdisj_pc] at hcard
    linarith
  { primesPA := primesPA
    chain2PseudoSq := chain2PseudoSq
    chain3CubeAbsorbers := chain3CubeAbsorbers
    lpfResidualComposites := lpfResidualComposites
    otherComposites := otherComposites
    units := units
    lpfChannelFiber := lpfChannelFiber
    h_units := rfl
    h_primesPA := rfl
    h_chain2PseudoSq := rfl
    h_chain3Cube := rfl
    h_lpfResidual := rfl
    h_other_eq := h_other_eq
    h_disj_chain3_res := h_disj_chain3_res
    h_lpfFiber := fun _ => rfl
    h_union := h_union
    h_card := h_card }

theorem ftdmWindowDeconstruction_exact_partition (W : Finset ℕ) (h_pos : ∀ n ∈ W, 1 ≤ n) :
    let D := buildFTDMWindowDeconstruction W
    D.units = W.filter (· = 1) ∧
    D.primesPA = W.filter Nat.Prime ∧
    D.chain2PseudoSq = W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) ∧
    Disjoint D.primesPA D.chain2PseudoSq ∧
    Disjoint (D.primesPA ∪ D.chain2PseudoSq) D.otherComposites ∧
    D.units.card + D.primesPA.card + D.chain2PseudoSq.card + D.otherComposites.card = W.card := by
  set D := buildFTDMWindowDeconstruction W
  have hunits : D.units = W.filter (· = 1) := by
    refine Finset.filter_congr fun n hn => ?_
    have h1 := h_pos n hn
    exact ⟨fun h => le_antisymm h h1, fun h => h ▸ le_rfl⟩
  have hprimes : D.primesPA = W.filter Nat.Prime := by
    refine Finset.filter_congr fun n hn => ?_
    rcases eq_or_lt_of_le (h_pos n hn) with rfl | hn_gt1
    · have hu : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 1 = .UNIT := rfl
      rw [hu]; simp [Nat.not_prime_one]
    · exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn_gt1
  have hdisj_pc : Disjoint D.primesPA D.chain2PseudoSq :=
    Finset.disjoint_left.mpr fun n hp hc =>
      not_both_PA_and_PS_SQ n (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hc).2.2
  have hdisj_other : Disjoint (D.primesPA ∪ D.chain2PseudoSq) D.otherComposites := by
    refine Finset.disjoint_left.mpr fun n hpc ho => ?_
    obtain ⟨_, _, hne_pa, hne_ps⟩ := Finset.mem_filter.mp ho
    rcases Finset.mem_union.mp hpc with hp | hc
    · exact hne_pa (Finset.mem_filter.mp hp).2
    · exact hne_ps (Finset.mem_filter.mp hc).2.2
  have hdisj_u : Disjoint D.units ((D.primesPA ∪ D.chain2PseudoSq) ∪ D.otherComposites) := by
    refine Finset.disjoint_left.mpr fun n hu hrest => ?_
    rw [hunits] at hu
    have hn_eq1 : n = 1 := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_union.mp hrest with hpc | ho
    · rcases Finset.mem_union.mp hpc with hp | hc
      · rw [hprimes] at hp
        exact Nat.not_prime_one (hn_eq1 ▸ (Finset.mem_filter.mp hp).2)
      · have h2 := (Finset.mem_filter.mp hc).2.1; linarith
    · have h2 := (Finset.mem_filter.mp ho).2.1; linarith
  have hunion : D.units ∪ ((D.primesPA ∪ D.chain2PseudoSq) ∪ D.otherComposites) = W := by
    ext n
    simp only [D, buildFTDMWindowDeconstruction, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hn, _⟩ | ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩)) <;> exact hn
    · intro hn
      by_cases h1 : n ≤ 1
      · exact Or.inl ⟨hn, h1⟩
      · have h2 : 2 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge h1)
        by_cases hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A
        · exact Or.inr (Or.inl (Or.inl ⟨hn, hpa⟩))
        · by_cases hps : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ
          · exact Or.inr (Or.inl (Or.inr ⟨hn, h2, hps⟩))
          · exact Or.inr (Or.inr ⟨hn, h2, hpa, hps⟩)
  refine ⟨hunits, hprimes, rfl, hdisj_pc, hdisj_other, ?_⟩
  have hcard : (D.units ∪ ((D.primesPA ∪ D.chain2PseudoSq) ∪ D.otherComposites)).card = W.card :=
    congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_other,
    Finset.card_union_of_disjoint hdisj_pc] at hcard
  linarith

/-- **`Step253a.ofm_three_regime_species_bridge` (`ResearchConvoBisections.pdf` pp. 5–7, 73–74):**
    On any coordinate `2 ≤ X ≤ X_hi` coprime to Lighthouse `W_s`:
    1. `LowerLocked` (`p ∣ W_s`): `depthBand p 0 (X : ℤ) = -1` and `∀ k ≥ 1, depthBand p k (X : ℤ) = 0`,
    2. `UpperQuotientShear` (`isqrtExec X_hi < p`, `Nat.Prime p`, `p ∣ X`): `eDepthExec X p = 1`,
       `depthBand p 0 (X : ℤ) = (p : ℤ) - 1`, `depthBand p 1 (X : ℤ) = -1`, `∀ k ≥ 2, depthBand p k (X : ℤ) = 0`,
       `Nat.Coprime (X / p) W_s`, `X / p = 1 ↔ Nat.Prime X` (`PRIME_SOURCE` `.P_A`), and `X / p < p`! -/
theorem ofm_three_regime_lighthouse_species_bridge
    {W_s X_hi X p k : ℕ} (hX2 : 2 ≤ X) (hXhi : X ≤ X_hi) (h_cop : Nat.Coprime X W_s) (hp : Nat.Prime p) :
    (p ∣ W_s →
      BurauGapRepresentation.depthBand p 0 (X : ℤ) = -1 ∧
      (1 ≤ k → BurauGapRepresentation.depthBand p k (X : ℤ) = 0)) ∧
    (Topologies.Domains.NaturalNumbers.isqrtExec X_hi < p → p ∣ X →
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = 1 ∧
      BurauGapRepresentation.depthBand p 0 (X : ℤ) = (p : ℤ) - 1 ∧
      BurauGapRepresentation.depthBand p 1 (X : ℤ) = -1 ∧
      (2 ≤ k → BurauGapRepresentation.depthBand p k (X : ℤ) = 0) ∧
      Nat.Coprime (X / p) W_s ∧
      (X / p = 1 ↔ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X = .P_A) ∧
      X / p < p) := by
  have dp_nat : ∀ e : ℕ, BurauGapRepresentation.depthPulse p e (X : ℤ) =
      if p ^ e ∣ X then 1 else 0 := fun e => by
    simp only [BurauGapRepresentation.depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast]
  refine ⟨?_, ?_⟩
  · intro hpW
    have hndX : ¬ (p ∣ X) := fun hpX =>
      hp.not_dvd_one (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hpX hpW)
    have hnd_pow : ∀ e : ℕ, 1 ≤ e → ¬ (p ^ e ∣ X) := fun e he hd => by
      have hp1 : p ∣ p ^ e := by simpa only [pow_one] using pow_dvd_pow p he
      exact hndX (hp1.trans hd)
    refine ⟨?_, ?_⟩
    · unfold BurauGapRepresentation.depthBand
      rw [dp_nat 1, dp_nat 0]
      simp [hndX]
    · intro hk1
      unfold BurauGapRepresentation.depthBand
      rw [dp_nat (k + 1), dp_nat k]
      simp [hnd_pow (k + 1) (by linarith), hnd_pow k hk1]
  · intro hgt_sqrt hpX
    have hp_ge_succ : Topologies.Domains.NaturalNumbers.isqrtExec X_hi + 1 ≤ p :=
      Nat.succ_le_of_lt hgt_sqrt
    have hX_lt_sq : X < p * p :=
      lt_of_le_of_lt hXhi (lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec X_hi).2
        (Nat.mul_le_mul hp_ge_succ hp_ge_succ))
    have hnot_sq : ¬ (p ^ 2 ∣ X) := fun hd =>
      not_lt_of_ge (Nat.le_of_dvd (by linarith) (by simpa only [sq] using hd)) hX_lt_sq
    have hnot_pow2 : ∀ e : ℕ, 2 ≤ e → ¬ (p ^ e ∣ X) := fun e he hd =>
      hnot_sq ((pow_dvd_pow p he).trans hd)
    have he1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = 1 := by
      obtain ⟨hd0, hnot0⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith : 1 ≤ X) hp.two_le
      apply le_antisymm
      · by_contra hgt1
        exact hnot_pow2 _ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)) hd0
      · by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot0
        exact hnot0 hpX
    have hmul_qp : p * (X / p) = X := Nat.mul_div_cancel' hpX
    have hcop_q : Nat.Coprime (X / p) W_s :=
      h_cop.coprime_dvd_left ⟨p, by rw [mul_comm, hmul_qp]⟩
    have hqp_lt_p : X / p < p := by
      by_contra hge
      exact not_lt_of_ge ((Nat.mul_le_mul_left p (Nat.le_of_not_lt hge)).trans hmul_qp.le) hX_lt_sq
    have hqp_iff : X / p = 1 ↔
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X = .P_A := by
      rw [FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hX2]
      constructor
      · intro h1
        rw [h1, mul_one] at hmul_qp
        exact hmul_qp ▸ hp
      · intro hpX_pr
        have hXp : p = X := (hpX_pr.eq_one_or_self_of_dvd p hpX).resolve_left hp.ne_one
        rw [← hXp, Nat.div_self hp.pos]
    refine ⟨he1, ?_, ?_, ?_, hcop_q, hqp_iff, hqp_lt_p⟩
    · unfold BurauGapRepresentation.depthBand
      rw [dp_nat 1, dp_nat 0, pow_one]
      simp [hpX]
    · unfold BurauGapRepresentation.depthBand
      rw [dp_nat 2, dp_nat 1, pow_one]
      simp [hpX, hnot_sq]
    · intro hk2
      unfold BurauGapRepresentation.depthBand
      rw [dp_nat (k + 1), dp_nat k]
      simp [hnot_pow2 (k + 1) (by linarith), hnot_pow2 k hk2]

/-- **LPF-Disjoint Fiber Conservation (`#059`):**
    Every LPF channel fiber `D.lpfChannelFiber q` is pairwise disjoint across `q₁ ≠ q₂`,
    and the composite count in `W` equals both
    `D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card`
    and the fiberwise sum over `(D.chain2PseudoSq ∪ D.otherComposites).image Nat.minFac`. -/
theorem ftdmWindowDeconstruction_lpfFiber_disjoint_and_sum
    {W : Finset ℕ} (D : FTDMWindowDeconstruction W) :
    (∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (D.lpfChannelFiber q₁) (D.lpfChannelFiber q₂)) ∧
    (W.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)).card =
      D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card ∧
    ∑ q ∈ (D.chain2PseudoSq ∪ D.otherComposites).image Nat.minFac,
      (D.lpfChannelFiber q).card =
        D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card := by
  have hcomp_eq : W.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n) =
      D.chain2PseudoSq ∪ D.otherComposites := by
    rw [D.h_chain2PseudoSq, D.h_other_eq, D.h_chain3Cube, D.h_lpfResidual]
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hnW, hn2, hnp⟩
      have hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A := fun h =>
        hnp ((FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).mp h)
      by_cases hps : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ
      · exact Or.inl ⟨hnW, hn2, hps⟩
      · by_cases h0 : (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0
        · exact Or.inr (Or.inr ⟨hnW, hn2, hpa, hps, h0⟩)
        · exact Or.inr (Or.inl ⟨hnW, hn2, hpa, hps, Nat.pos_of_ne_zero h0⟩)
    · rintro (⟨hnW, hn2, hps⟩ | (⟨hnW, hn2, hpa, _, _⟩ | ⟨hnW, hn2, hpa, _, _⟩))
      · refine ⟨hnW, hn2, fun hp => ?_⟩
        exact not_both_PA_and_PS_SQ n
          ((FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).mpr hp) hps
      · exact ⟨hnW, hn2, fun hp =>
          hpa ((FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).mpr hp)⟩
      · exact ⟨hnW, hn2, fun hp =>
          hpa ((FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).mpr hp)⟩
  have hdisj_c2_other : Disjoint D.chain2PseudoSq D.otherComposites := by
    rw [D.h_chain2PseudoSq, D.h_other_eq, D.h_chain3Cube, D.h_lpfResidual]
    refine Finset.disjoint_left.mpr fun n hc2 ho => ?_
    have hps := (Finset.mem_filter.mp hc2).2.2
    rcases Finset.mem_union.mp ho with h3 | hr
    · exact (Finset.mem_filter.mp h3).2.2.2.1 hps
    · exact (Finset.mem_filter.mp hr).2.2.2.1 hps
  have hother_card : D.otherComposites.card =
      D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card := by
    rw [D.h_other_eq, Finset.card_union_of_disjoint D.h_disj_chain3_res]
  have hsum_card :
      (D.chain2PseudoSq ∪ D.otherComposites).card =
        D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card := by
    rw [Finset.card_union_of_disjoint hdisj_c2_other, hother_card, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ hne
    rw [D.h_lpfFiber q₁, D.h_lpfFiber q₂]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  · rw [hcomp_eq, hsum_card]
  · simp_rw [D.h_lpfFiber]
    rw [← Finset.card_eq_sum_card_fiberwise
      (fun _ hn => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn))]
    exact hsum_card

/-- **Native Omega v4.0 Rotor Compatibility (`#146` + `#059`):**
    On `D.primesPA`, the quarter-turn rotor equals `gaussI` and aligns with `triadicIndexedRotor I.k I.B I.ell`;
    on `D.chain2PseudoSq`, `bigOmega5UP n` is even so `(omegaQuarterTurnRotor (bigOmega5UP n)).im = 0`. -/
theorem ftdmWindowDeconstruction_nativeOmegaV4_rotor_compat
    {W : Finset ℕ} (D : FTDMWindowDeconstruction W) {n : ℕ} :
    (n ∈ D.primesPA →
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) =
        Topologies.Domains.SignedIntegerDomains.gaussI ∧
      ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) =
        ExactSpecies.NativeOmegaV4_QuarterTurnRotor.triadicIndexedRotor I.k I.B I.ell ∧
      ExactSpecies.NativeOmegaV4_QuarterTurnRotor.triadicIndexedRotor I.k I.B I.ell =
        Topologies.Domains.SignedIntegerDomains.gaussI) ∧
    (n ∈ D.chain2PseudoSq →
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).im = 0) := by
  refine ⟨fun hnPA => ?_, fun hnPSQ => ?_⟩
  · rw [D.h_primesPA] at hnPA
    have hpa : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A :=
      (Finset.mem_filter.mp hnPA).2
    have hn1 : 1 ≤ n := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
      · have h0_eq : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 0 = .UNIT := rfl
        rw [← h0, h0_eq] at hpa
        cases hpa
      · exact Nat.succ_le_of_lt hpos
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    have hI : I.k = 1 ∧ I.j = 0 ∧ I.ell = 0 := by
      have hpa' := hpa
      unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at hpa'
      change (if I.k == 0 && I.j == 0 && I.ell == 0 then _ else _) = ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14.P_A at hpa'
      simp only [Bool.and_eq_true, beq_iff_eq] at hpa'
      split_ifs at hpa'
      rename_i _ hje hk1
      exact ⟨hk1, hje.1, hje.2⟩
    have hB0 : I.B = 0 := by
      have hj_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 0 := hI.2.1
      have hall := Finset.sum_eq_zero_iff.mp hj_sum
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
      refine Finset.sum_eq_zero fun p hpS => ?_
      have hsi := hall p hpS
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
        Topologies.Domains.NaturalNumbers.natMin at hsi
      by_contra hpos
      rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hpos), Nat.sub_zero] at hsi
      norm_num at hsi
    have hcons := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
    have hbo1 : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n = 1 := by
      change Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 1
      rw [← hcons]
      dsimp only [I] at hI hB0 ⊢
      rw [hI.1, hB0, hI.2.2]
    have hrot : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) =
        Topologies.Domains.SignedIntegerDomains.gaussI := by
      rw [hbo1]
      unfold ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
      exact pow_one _
    have htri := ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor_eq_triadicIndexedRotor hn1
    exact ⟨hrot, htri, htri.symm.trans hrot⟩
  · rw [D.h_chain2PseudoSq] at hnPSQ
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hnPSQ).2.1
    have hn1 : 1 ≤ n := by linarith
    have hps : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ :=
      (Finset.mem_filter.mp hnPSQ).2.2
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    have hk_ell : I.k = 0 ∧ I.ell = 0 := by
      have hps' := hps
      unfold ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
        ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at hps'
      change (if I.k == 0 && I.j == 0 && I.ell == 0 then _ else _) = ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9.PS_SQ at hps'
      simp only [Bool.and_eq_true, beq_iff_eq] at hps'
      split_ifs at hps'
      rename_i _ _ hke
      exact hke
    have hcons := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
    have hbo_even : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n % 2 = 0 := by
      have hbo : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n = 2 * I.B := by
        change Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2 * I.B
        rw [← hcons]
        dsimp only [I] at hk_ell ⊢
        rw [hk_ell.1, hk_ell.2]
        ring
      rw [hbo, Nat.mul_mod_right]
    exact (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor_sq_eq_liouville_and_mod4
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).2.2.2.2.2.1 hbo_even

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
