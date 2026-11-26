module

public import FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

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

/-- **Master FTDMDeconstruction (`M_E` / Window Spectral-Species Ledger):**
    Separates any localized window `W : Finset ℕ` into Exact `P_A` primes, Chain-2 `PS_SQ` PseudoSquares,
    Chain-3 `C` absorbers, and LPF-disjoint composite `chiLPF` channels. -/
structure FTDMWindowDeconstruction (W : Finset ℕ) where
  primesPA : Finset ℕ
  chain2PseudoSq : Finset ℕ
  otherComposites : Finset ℕ
  units : Finset ℕ

def buildFTDMWindowDeconstruction (W : Finset ℕ) : FTDMWindowDeconstruction W :=
  { units := W.filter (· ≤ 1)
    primesPA := W.filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A)
    chain2PseudoSq := W.filter (fun n => 2 ≤ n ∧ ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
    otherComposites := W.filter (fun n =>
      2 ≤ n ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .P_A ∧
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ) }

private theorem not_both_PA_and_PS_SQ (n : ℕ)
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

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
