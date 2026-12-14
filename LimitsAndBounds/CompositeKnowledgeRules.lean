module

public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
public import PrimePulseGenerator.PrimeKnowledgeRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules

@[expose] public section

/-- Proper composite predicate `2 ≤ n ∧ ¬ Nat.Prime n` (equivalently `4 ≤ n ∧ ∃ d u, 2 ≤ d ∧ d ≤ u ∧ d * u = n`). -/
def IsProperComposite (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)

instance instDecidablePredIsProperComposite : DecidablePred IsProperComposite :=
  fun n => inferInstanceAs (Decidable (2 ≤ n ∧ ¬ Nat.Prime n))

/-- Constructive integer floor base-`b` logarithm `⌊log_b H⌋` (`0` for `b < 2 ∨ H = 0`), reusing `eMaxExec H b`. -/
def ilogBaseExec (b H : ℕ) : ℕ :=
  Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec H b

/-- Exact quotient band `B_q(n) = {m ∈ [1, n] | n / (q + 1) < m ∧ m ≤ n / q}` (`FullModularQuotientBands`, `S02` §5.1). -/
def quotientBandFinset (n q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n / (q + 1) < m ∧ m ≤ n / q)

/-- Reflected QR signature `(Q_U, r_U)` of `E - L` modulo `d` with explicit borrow (`S02.14`). -/
def reflectedQRWithBorrow (d Q s A r : ℕ) : ℕ × ℕ :=
  if r ≤ s then (Q - A, s - r) else (Q - A - 1, s + d - r)

/-- Height-scoped projection of `#064`'s `FTDMLocalWindowSet`, retaining `(waveQuot, waveSlot)` quotients and RSC samples (`PREF-1/2/4`). -/
def scopeWindowByHeight {A lo hi : ℕ}
    (L : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A lo hi) (H : ℕ) :
    Finset (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A) :=
  (L.carrier.filter (· ≤ H)).image L.sampleAt

/-- Composable height-scoped `ScopedFTDMCarrier` filter (`v1.5.5` FTDM Carrier Continuity Lock, zero decidability tactic). -/
def scopeCarrierByHeight {A : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) (H : ℕ) :
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A :=
  S.filterBy (fun s => Nat.ble s.n H)

theorem not_prime_of_proper_product (a b : ℕ) {n : ℕ}
    (h_eq : (a + 2) * (b + 2) = n) : IsProperComposite n := by
  have hn4 : 4 ≤ n := by nlinarith
  refine ⟨by linarith, ?_⟩
  intro hp
  have hp_nat : Nat.Prime n := hp
  have hdvd : (a + 2) ∣ n := ⟨b + 2, h_eq.symm⟩
  rcases hp_nat.eq_one_or_self_of_dvd (a + 2) hdvd with h1 | hself
  · linarith
  · nlinarith

theorem isProperComposite_iff_balanced_factor_pair {n : ℕ} :
    IsProperComposite n ↔ ∃ d u : ℕ, 2 ≤ d ∧ d ≤ u ∧ d * u = n := by
  constructor
  · rintro ⟨hn2, hnp⟩
    have hnp_nat : ¬ Nat.Prime n := hnp
    set d := n.minFac
    set u := n / d
    have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
    have hmul : d * u = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    obtain ⟨_, hd_le_sqrt⟩ :=
      Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hn2 hnp_nat
    have hsq : d * d ≤ d * u := by
      rw [hmul]
      exact (Nat.mul_le_mul hd_le_sqrt hd_le_sqrt).trans
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
    have hd_le_u : d ≤ u := le_of_mul_le_mul_left hsq hd_pr.pos
    exact ⟨d, u, hd_pr.two_le, hd_le_u, hmul⟩
  · rintro ⟨d, u, hd2, hdu, hmul⟩
    have hn4 : 4 ≤ n := by nlinarith
    refine ⟨by linarith, ?_⟩
    intro hp
    have hp_nat : Nat.Prime n := hp
    rcases hp_nat.eq_one_or_self_of_dvd d ⟨u, hmul.symm⟩ with h1 | hself
    · linarith
    · nlinarith

theorem composite_four_le {n : ℕ} (hc : IsProperComposite n) : 4 ≤ n := by
  obtain ⟨d, u, hd2, hdu, hmul⟩ := isProperComposite_iff_balanced_factor_pair.mp hc
  nlinarith

theorem prod_primePower_eq_self {n : ℕ} (hn1 : 1 ≤ n) :
    (∏ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q) = n := by
  have hosc := FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope.oscilloscopeTraceAt_complete_eq_n hn1
  dsimp only [FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope.oscilloscopeTraceAt] at hosc
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hosc
  conv_rhs => rw [← hosc]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact (ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow q
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q)).symm

private theorem le_ilogBaseExec_of_pow_le {b H k : ℕ}
    (hb2 : 2 ≤ b) (hH2 : 2 ≤ H) (hpow : b ^ k ≤ H) :
    k ≤ ilogBaseExec b H := by
  unfold ilogBaseExec
  have hpex := Topologies.Domains.ExactExponentDomains_PrimeEx.pex_sixField_reconstruct_compositeBase_and_ownerExpFiber
    (N := H) (x := b) (d := 2) (by linarith) hb2 le_rfl hH2
  have hhi : H < b ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec H b + 1) :=
    hpex.2.2.2.2.2.2.2.1
  by_contra hgt
  have hle : Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec H b + 1 ≤ k :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hb_le : b ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec H b + 1) ≤ b ^ k :=
    Nat.pow_le_pow_right (by linarith) hle
  exact (Nat.not_lt_of_ge (hb_le.trans hpow)) hhi

/-- **Height, Valuation & Multiplicative-Depth Ceilings (`2026-10-11` §5.3 & `uniform_floor_pow_le_carrier`):** -/
theorem valuation_pow_le_and_bigOmega_height_ceilings {n H b p : ℕ}
    (hn2 : 2 ≤ n) (hnH : n ≤ H) (hp2 : 2 ≤ p) :
    let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
    ((∀ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, b ≤ q) → b ^ Ω ≤ n) ∧
    2 ^ Ω ≤ H ∧ Ω ≤ ilogBaseExec 2 H ∧
    (n % 2 = 1 → 3 ^ Ω ≤ H ∧ Ω ≤ ilogBaseExec 3 H) ∧
    p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ H ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ ilogBaseExec p H := by
  have hn1 : 1 ≤ n := by linarith
  have hH2 : 2 ≤ H := hn2.trans hnH
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  set Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
  have hfloor : ∀ c : ℕ, (∀ q ∈ S, c ≤ q) → c ^ Ω ≤ n := by
    intro c hc
    have hpow_sum : c ^ Ω = ∏ q ∈ S, c ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q := by
      dsimp only [Ω, Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega, S,
        ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset]
      exact (Finset.prod_pow_eq_pow_sum S (fun q => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q) c).symm
    rw [hpow_sum]
    conv_rhs => rw [← prod_primePower_eq_self hn1]
    exact Finset.prod_le_prod fun q hq => Nat.pow_le_pow_left (hc q hq) _
  have h2_pow : 2 ^ Ω ≤ H := by
    refine (hfloor 2 fun q hq => ?_).trans hnH
    exact (((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq).1).two_le
  have hpe_le : p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ H :=
    (Nat.le_of_dvd hn1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp2).1).trans hnH
  refine ⟨hfloor b, h2_pow, le_ilogBaseExec_of_pow_le le_rfl hH2 h2_pow, ?_,
    hpe_le, le_ilogBaseExec_of_pow_le hp2 hH2 hpe_le⟩
  intro hodd
  have h3_pow : 3 ^ Ω ≤ H := by
    refine (hfloor 3 fun q hq => ?_).trans hnH
    obtain ⟨hq_pr, hq_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq
    have hq2 : 2 ≤ q := hq_pr.two_le
    have hne2 : q ≠ 2 := by
      intro hq_eq
      rw [hq_eq] at hq_dvd
      have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
      linarith
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hq2 hne2.symm)
  exact ⟨h3_pow, le_ilogBaseExec_of_pow_le (by norm_num) hH2 h3_pow⟩

/-- **`S02.13` Quotient-Band Membership, Cardinality & `≤ √n` Reciprocity (`FullModularQuotientBands`):** -/
theorem quotientBand_card_and_sqrt_reciprocity {n m q : ℕ} (_hn2 : 2 ≤ n) :
    (1 ≤ q → 1 ≤ m → m ≤ n → (n / m = q ↔ m ∈ quotientBandFinset n q)) ∧
    (1 ≤ q → (quotientBandFinset n q).card = n / q - n / (q + 1)) ∧
    (2 ≤ m → m ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
      n / (n / m) = m ∧ n % (n / m) = n % m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq1 hm1 hmn
    unfold quotientBandFinset
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hdiv
      refine ⟨⟨hm1, hmn⟩, ?_, ?_⟩
      · by_contra hle
        have hm_le : m ≤ n / (q + 1) := Nat.le_of_not_gt hle
        have hmul : m * (q + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mp hm_le
        have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
        have hrem : n % m < m := Nat.mod_lt n hm1
        rw [hdiv] at hdm
        nlinarith
      · exact (Nat.le_div_iff_mul_le hq1).mpr (by
          rw [← hdiv]
          exact Nat.mul_div_le n m)
    · rintro ⟨_, hgt, hle⟩
      have hmul_lo : m * q ≤ n := (Nat.le_div_iff_mul_le hq1).mp hle
      have hnot_le : ¬ (m ≤ n / (q + 1)) := Nat.not_le_of_gt hgt
      have hnot_mul : ¬ (m * (q + 1) ≤ n) := fun hm => hnot_le ((Nat.le_div_iff_mul_le (Nat.succ_pos q)).mpr hm)
      have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have hrem : n % m < m := Nat.mod_lt n hm1
      apply le_antisymm
      · by_contra hq_lt
        have hq1_le : q + 1 ≤ n / m := Nat.succ_le_of_lt (Nat.lt_of_not_ge hq_lt)
        exact hnot_mul ((Nat.mul_le_mul_left m hq1_le).trans (Nat.mul_div_le n m))
      · by_contra hdiv_lt
        have hdiv1 : n / m + 1 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hdiv_lt)
        have hmul_hi : m * (n / m + 1) ≤ m * q := Nat.mul_le_mul_left m hdiv1
        nlinarith
  · intro hq1
    have heq : quotientBandFinset n q = Finset.Ioc (n / (q + 1)) (n / q) := by
      ext x
      unfold quotientBandFinset
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · exact fun h => h.2
      · rintro ⟨hgt, hle⟩
        have hx1 : 1 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hgt)
        have hxn : x ≤ n := hle.trans (Nat.div_le_self n q)
        exact ⟨⟨hx1, hxn⟩, hgt, hle⟩
    rw [heq, Nat.card_Ioc]
  · intro hm2 hm_sqrt
    have hsq : m * m ≤ n :=
      (Nat.mul_le_mul hm_sqrt hm_sqrt).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
    set d := n / m
    set r := n % m
    have hdm : m * d + r = n := Nat.div_add_mod n m
    have hr_m : r < m := Nat.mod_lt n (by linarith)
    have hm_le_d : m ≤ d := by
      by_contra hd_lt
      have hd1 : d + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_not_ge hd_lt)
      have hmul : m * (d + 1) ≤ m * m := Nat.mul_le_mul_left m hd1
      nlinarith
    have hr_d : r < d := lt_of_lt_of_le hr_m hm_le_d
    have hd_pos : 0 < d := by linarith
    have hn_eq : r + m * d = n := by linarith
    refine ⟨?_, ?_⟩
    · rw [← hn_eq, Nat.add_mul_div_right r m hd_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hr_d), zero_add]
    · rw [← hn_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_d]

/-- **`S02.14` Exact Reflected QR Signature Borrow Identity (`UnitModularSignatureComplementBridge`):** -/
theorem signature_complement_qr_with_borrow {E L d : ℕ}
    (hd : 0 < d) (hLE : L ≤ E) :
    (E - L) / d = (reflectedQRWithBorrow d (E / d) (E % d) (L / d) (L % d)).1 ∧
    (E - L) % d = (reflectedQRWithBorrow d (E / d) (E % d) (L / d) (L % d)).2 := by
  set Q := E / d
  set s := E % d
  set A := L / d
  set r := L % d
  have hE : d * Q + s = E := Nat.div_add_mod E d
  have hL : d * A + r = L := Nat.div_add_mod L d
  have hs_lt : s < d := Nat.mod_lt E hd
  have hr_lt : r < d := Nat.mod_lt L hd
  unfold reflectedQRWithBorrow
  by_cases hrs : r ≤ s
  · simp only [hrs, ↓reduceIte]
    have hAQ : A ≤ Q := by
      by_contra hgt
      have hQ1 : Q + 1 ≤ A := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hmul : d * (Q + 1) ≤ d * A := Nat.mul_le_mul_left d hQ1
      nlinarith
    have hdiff : E - L = (s - r) + (Q - A) * d := by
      apply Nat.sub_eq_of_eq_add
      have hsub1 : (Q - A) * d + A * d = Q * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hAQ]
      have hsub2 : (s - r) + r = s := Nat.sub_add_cancel hrs
      nlinarith
    have hsr_lt : s - r < d := lt_of_le_of_lt (Nat.sub_le s r) hs_lt
    rw [hdiff, Nat.add_mul_div_right _ _ hd, Nat.div_eq_zero_iff.mpr (Or.inr hsr_lt),
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsr_lt]
    exact ⟨rfl, rfl⟩
  · simp only [hrs, ↓reduceIte]
    have hsr : s < r := Nat.lt_of_not_ge hrs
    have hA1Q : A + 1 ≤ Q := by
      by_contra hgt
      have hQA : Q ≤ A := by linarith
      have hmul : d * Q ≤ d * A := Nat.mul_le_mul_left d hQA
      nlinarith
    have hdiff : E - L = (s + d - r) + (Q - A - 1) * d := by
      apply Nat.sub_eq_of_eq_add
      have hQA1 : (Q - A - 1) + 1 + A = Q := by
        have h1 : 1 ≤ Q - A := Nat.le_sub_of_add_le' hA1Q
        rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel (by linarith : A ≤ Q)]
      have hsd : (s + d - r) + r = s + d := Nat.sub_add_cancel (by linarith)
      symm
      calc
        (s + d - r) + (Q - A - 1) * d + L
            = ((s + d - r) + r) + ((Q - A - 1) * d + d * A) := by linarith
        _ = s + ((Q - A - 1) + 1 + A) * d := by rw [hsd]; ring
        _ = E := by rw [hQA1]; linarith
    have hsdr_lt : s + d - r < d := by
      have h1 : s + d < r + d := Nat.add_lt_add_right hsr d
      exact Nat.sub_lt_left_of_lt_add (by linarith) (by linarith)
    rw [hdiff, Nat.add_mul_div_right _ _ hd, Nat.div_eq_zero_iff.mpr (Or.inr hsdr_lt),
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsdr_lt]
    exact ⟨rfl, rfl⟩

/-- **`v1.5.5` Carrier Continuity: Valuation & Multiplicative-Depth Bounds Directly on `scopeCarrierByHeight S H`:** -/
theorem scopeCarrierByHeight_valuation_and_depth_bounds {A H : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) :
    let S_H := scopeCarrierByHeight S H
    ∀ n ∈ S_H.carrier,
      let s := S_H.sampleAt n
      s.n ≤ H ∧
      s.lpfDivisor ^ s.bigOmega ≤ s.n ∧
      2 ^ s.bigOmega ≤ H ∧
      (s.n % 2 = 1 → 3 ^ s.bigOmega ≤ H) := by
  dsimp only
  intro n hn
  have hcon := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.scopedFTDMCarrier_filterBy_and_gap_conservation
    S (fun s => Nat.ble s.n H)
  have hn_filt : n ∈ S.carrier.filter (fun m => Nat.ble (S.sampleAt m).n H) := hcon.1 ▸ hn
  obtain ⟨hnS, hble⟩ := Finset.mem_filter.mp hn_filt
  have hn2 : 2 ≤ n := S.h_pos n hnS
  have hn1 : 1 ≤ n := by linarith
  have hsample_eq : (scopeCarrierByHeight S H).sampleAt =
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A :=
    (scopeCarrierByHeight S H).h_sample
  have hS_sample : S.sampleAt =
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A := S.h_sample
  rw [hS_sample] at hble
  have hnH : n ≤ H := Nat.ble_eq.mp hble
  have hdec := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := 1) (n := n) le_rfl hn2
  have hsn : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n).n = n := rfl
  have hslpf : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n).lpfDivisor = n.minFac :=
    (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1
  have hsom : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n).bigOmega =
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := hdec.2.2.2.2.2.2.2.1.1
  have hceil := valuation_pow_le_and_bigOmega_height_ceilings (b := n.minFac) (p := 2) hn2 hnH le_rfl
  have hmin_le : ∀ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, n.minFac ≤ q := by
    intro q hq
    obtain ⟨hq_pr, hq_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq
    exact Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
  rw [hsample_eq, hsn, hslpf, hsom]
  exact ⟨hnH, hceil.1 hmin_le, hceil.2.1, fun hodd => (hceil.2.2.2.1 hodd).1⟩

end

end ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules
