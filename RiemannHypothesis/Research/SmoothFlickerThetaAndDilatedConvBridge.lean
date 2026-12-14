module

public import RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators Real
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (isKPowerFree kFreePart kRootPart allK_powerAbsorber_unique_factorization)
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
  (indexedRSC5_j_eq_zero_iff_B_eq_zero isGroup1SQA isGroup1PseudoSquare isGroup2PureP2
   isGroup2EvenOmegaPB isGroup2AllEvenOmegaComp isGroup2MixedEvenOmega
   wavesetFlicker_walshHadamard_and_evenOmega_partition)
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge
  (smoothWaveSetGroupSum eDepthExec_eq_factorization bigOmega_mul rsc_linExp_cbExp_zero_iff_even
   isGroup1PseudoSquare_iff_exists_sq_ge_two isSquarefree_iff_rsc_B_ell_zero)

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

/-!
# SmoothFlicker Infinite-Scale Square-Dilated Convolution, Model-B `r = -1` & Newton–Girard `P-2`

Builds directly on `SmoothFlickerPSJacobiThetaBridge`:
1. **Species Witness Equivalences:** `isGroup1SQA_iff_exists_prime_sq` (`n = p^2`) and
   `isGroup2PureP2_iff_exists_two_primes` (`n = p * q`, `p < q`).
2. **Infinite-Scale Square-Dilated Convolution & Model-B `r = -1` (`smoothFlicker_evenOmega_squareDilated_convolution_and_modelB`):**
   3-way even-`Ω` partition, `S_{MixedEvenΩ}(X; φ) = ∑'_{T ≥ 2, gcd(T,W)=1} S_{EvenΩ-PB}(X/T²; φ)`,
   and Model-B `r = ±1` squarefree isolation.
3. **Smooth Newton–Girard `P-2` Identity (`smoothFlicker_newtonGirard_P2_identity`):**
   `(∑_{p ∤ W} f(p))² - ∑_{n ∈ SQ-A, gcd(n,W)=1} f(n) = 2 ∑_{n ∈ P-2, gcd(n,W)=1} f(n)`.
-/

lemma isGroup1SQA_iff_exists_prime_sq {n : ℕ} (hn : 2 ≤ n) :
    isGroup1SQA n ↔ ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 := by
  have hn1 : 1 ≤ n := by linarith
  have hΩ := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
  have hsqa_iff : isGroup1SQA n ↔
      (indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).j = 1 ∧ (indexedRSC5Of n).B = 1 ∧
        (indexedRSC5Of n).ell = 0 := by
    unfold isGroup1SQA ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    set I := indexedRSC5Of n
    constructor
    · intro h
      by_cases ha : (I.k == 0 && I.j == 0 && I.ell == 0) = true
      · simp [ha] at h
      · by_cases hb : (I.j == 0 && I.ell == 0) = true
        · by_cases hk1 : (I.k == 1) = true <;> simp [ha, hb, hk1] at h
        · by_cases hc : (I.k == 0 && I.ell == 0) = true
          · by_cases hj1 : (I.j == 1) = true
            · by_cases hB1 : (I.B == 1) = true
              · simp only [Bool.and_eq_true, beq_iff_eq] at hc hj1 hB1; exact ⟨hc.1, hj1, hB1, hc.2⟩
              · simp [ha, hb, hc, hj1, hB1] at h
            · simp [ha, hb, hc, hj1] at h
          · simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨hk0, hj1, hB1, hl0⟩; simp [hk0, hj1, hB1, hl0]
  rw [hsqa_iff]
  constructor
  · rintro ⟨hk0, hj1, hB1, hl0⟩
    have hps : isGroup1PseudoSquare n := by
      unfold isGroup1PseudoSquare ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
        ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
      simp [hk0, hj1, hl0]
    obtain ⟨T, hT2, rfl⟩ := (isGroup1PseudoSquare_iff_exists_sq_ge_two hn).mp hps
    have hT1 : 1 ≤ T := by linarith
    have hΩ2 : bigOmega (T ^ 2) = 2 := by rw [← hΩ, hk0, hB1, hl0]
    have hT_big : bigOmega T = 1 := by
      have : bigOmega (T ^ 2) = 2 * bigOmega T := by rw [sq, bigOmega_mul hT1 hT1, two_mul]
      linarith
    have hmin_pr : Nat.Prime T.minFac := Nat.minFac_prime (by linarith)
    have hfac := Nat.minFac_dvd T
    have hTeq : T = T.minFac := by
      by_contra hne
      have hdiv_ge2 : 2 ≤ T / T.minFac := by
        have hpos : 1 ≤ T / T.minFac := Nat.div_pos (Nat.le_of_dvd hT1 hfac) hmin_pr.pos
        have hne1 : T / T.minFac ≠ 1 := fun h1 => hne (by have := Nat.div_mul_cancel hfac; rw [h1, one_mul] at this; exact this.symm)
        exact Nat.lt_of_le_of_ne hpos hne1.symm
      have hsplit : bigOmega T = bigOmega T.minFac + bigOmega (T / T.minFac) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hfac]
        exact bigOmega_mul hmin_pr.one_le (by linarith)
      have hge1a : 1 ≤ bigOmega T.minFac := by
        have hm := (mem_primeDivisorSupport_iff hmin_pr.one_le).mpr ⟨hmin_pr, dvd_refl _⟩
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (eDepthExec T.minFac x)) hm
        have he1 : eDepthExec T.minFac T.minFac = 1 := by
          rw [eDepthExec_eq_factorization hmin_pr.one_le hmin_pr, hmin_pr.factorization_self]
        unfold bigOmega; linarith
      have hge1b : 1 ≤ bigOmega (T / T.minFac) := by
        set r := (T / T.minFac).minFac
        have hr := Nat.minFac_prime (show T / T.minFac ≠ 1 by linarith)
        have hrd := Nat.minFac_dvd (T / T.minFac)
        have hm := (mem_primeDivisorSupport_iff (by linarith : 1 ≤ T / T.minFac)).mpr ⟨hr, hrd⟩
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (eDepthExec (T / T.minFac) x)) hm
        have he1 : 1 ≤ eDepthExec (T / T.minFac) r := by
          rw [eDepthExec_eq_factorization (by linarith) hr]
          exact hr.factorization_pos_of_dvd (by linarith) hrd
        unfold bigOmega; linarith
      linarith
    exact ⟨T, hTeq ▸ hmin_pr, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hsupp : primeSupportFinset (p ^ 2) = {p} := by
      ext q; change q ∈ primeDivisorSupport (p ^ 2) ↔ q ∈ ({p} : Finset ℕ)
      rw [mem_primeDivisorSupport_iff hn1, Finset.mem_singleton]
      exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd),
        fun hq => ⟨hq ▸ hp, hq ▸ dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)⟩⟩
    have he2 : eDepthExec (p ^ 2) p = 2 := by
      rw [eDepthExec_eq_factorization hn1 hp, Nat.factorization_pow, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    have hl0 : linExp 2 = 0 := rfl; have hs1 : sqExp 2 = 1 := rfl
    have hc0 : cbExp 2 = 0 := rfl; have hi1 : sqInd 2 = 1 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [indexedRSC5Of]; rw [hsupp]; simp [he2, hl0, hs1, hc0, hi1]

lemma isGroup2PureP2_iff_exists_two_primes {n : ℕ} (hn : 2 ≤ n) :
    isGroup2PureP2 n ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ n = p * q := by
  have hn1 : 1 ≤ n := by linarith
  constructor
  · rintro ⟨_, hk2, hj0, hl0⟩
    have hsf := (isSquarefree_iff_rsc_B_ell_zero hn1).mpr
      (by rw [(indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hj0, hl0])
    have he1 : ∀ r ∈ primeSupportFinset n, eDepthExec n r = 1 := fun r hr => by
      have ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn1).mp hr
      have ⟨hd, hnd⟩ := eDepthExec_spec hn1 hpr.two_le
      have hpos : 1 ≤ eDepthExec n r := by
        by_contra h0; have he0 : eDepthExec n r = 0 := by linarith
        rw [he0, zero_add, pow_one] at hnd; exact hnd hdvd
      have hle1 : eDepthExec n r ≤ 1 := by
        by_contra hgt; exact hsf.2 r hpr ((pow_dvd_pow r (by linarith : 2 ≤ eDepthExec n r)).trans hd)
      linarith
    have hcard : (primeSupportFinset n).card = 2 := by
      have hk_sum : (∑ r ∈ primeSupportFinset n, linExp (eDepthExec n r)) = 2 := hk2
      have h1 : ∀ r ∈ primeSupportFinset n, linExp (eDepthExec n r) = 1 := fun r hr => by rw [he1 r hr]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hk_sum; exact hk_sum
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have ha_mem : a ∈ primeSupportFinset n := by rw [hset]; simp
    have hb_mem : b ∈ primeSupportFinset n := by rw [hset]; simp
    have ha_pr := ((mem_primeDivisorSupport_iff hn1).mp ha_mem).1
    have hb_pr := ((mem_primeDivisorSupport_iff hn1).mp hb_mem).1
    have hprod : n = a * b := Nat.eq_of_factorization_eq (Nat.ne_of_gt hn1) (mul_ne_zero ha_pr.ne_zero hb_pr.ne_zero) fun q => by
      rw [Nat.factorization_mul ha_pr.ne_zero hb_pr.ne_zero, Finsupp.add_apply]
      by_cases hqa : q = a
      · subst hqa
        rw [← eDepthExec_eq_factorization hn1 ha_pr, he1 q ha_mem, ha_pr.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd fun h => hab ((Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp h)]
      · by_cases hqb : q = b
        · subst hqb
          rw [← eDepthExec_eq_factorization hn1 hb_pr, he1 q hb_mem, hb_pr.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd fun h => hab ((Nat.prime_dvd_prime_iff_eq hb_pr ha_pr).mp h).symm]
        · have hnot : q ∉ primeSupportFinset n := by rw [hset, Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨hqa, hqb⟩
          by_cases hqp : Nat.Prime q
          · have hndvd : ¬ q ∣ n := fun hd => hnot ((mem_primeDivisorSupport_iff hn1).mpr ⟨hqp, hd⟩)
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd,
              Nat.factorization_eq_zero_of_not_dvd fun h => hqa ((Nat.prime_dvd_prime_iff_eq hqp ha_pr).mp h),
              Nat.factorization_eq_zero_of_not_dvd fun h => hqb ((Nat.prime_dvd_prime_iff_eq hqp hb_pr).mp h)]
          · rw [Nat.factorization_eq_zero_of_not_prime _ hqp,
              Nat.factorization_eq_zero_of_not_prime _ hqp,
              Nat.factorization_eq_zero_of_not_prime _ hqp]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, ha_pr, hb_pr, hlt, hprod⟩
    · exact ⟨b, a, hb_pr, ha_pr, hgt, hprod.trans (mul_comm a b)⟩
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    have hne : p ≠ q := hpq.ne
    have hsupp : primeSupportFinset (p * q) = {p, q} := by
      ext r; change r ∈ primeDivisorSupport (p * q) ↔ r ∈ ({p, q} : Finset ℕ)
      rw [mem_primeDivisorSupport_iff hn1, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hd⟩
        rcases hr.dvd_mul.mp hd with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
      · rintro (rfl | rfl)
        · exact ⟨hp, dvd_mul_right _ _⟩
        · exact ⟨hq, dvd_mul_left _ _⟩
    have hep : eDepthExec (p * q) p = 1 := by
      rw [eDepthExec_eq_factorization hn1 hp, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)]
    have heq : eDepthExec (p * q) q = 1 := by
      rw [eDepthExec_eq_factorization hn1 hq, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm]
    refine ⟨hn1, ?_, ?_, ?_⟩ <;> · dsimp only [indexedRSC5Of]; rw [hsupp, Finset.sum_pair hne, hep, heq]; rfl

/-- Model-B rank-weighted even-`Ω` smooth sum at scale `X`. -/
noncomputable def smoothModelBEvenOmegaSum (W : ℕ) (X : ℝ) (φ : ℝ → ℂ) (r : ℂ) : ℂ :=
  ∑' n : ℕ,
    if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n then
      r ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 then 0 else 1) * φ ((n : ℝ) / X)
    else 0

private lemma isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB {n : ℕ} :
    (isGroup2AllEvenOmegaComp n ∧ (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0) ↔
      isGroup2EvenOmegaPB n := by
  constructor
  · rintro ⟨⟨hn2, hev⟩, hBl0⟩
    have hn1 : 1 ≤ n := by linarith
    have hB0 : (indexedRSC5Of n).B = 0 := (Nat.add_eq_zero_iff.mp hBl0).1
    have hl0 : (indexedRSC5Of n).ell = 0 := (Nat.add_eq_zero_iff.mp hBl0).2
    have hj0 : (indexedRSC5Of n).j = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mpr hB0
    have hΩ := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
    have hk_ne0 : (indexedRSC5Of n).k ≠ 0 := fun hk0 =>
      FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two hn2 (by
        unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
          ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
        simp [hk0, hj0, hl0])
    have hk_ne1 : (indexedRSC5Of n).k ≠ 1 := fun hk1 => by
      have hΩ1 : bigOmega n = 1 := by rw [← hΩ, hk1, hB0, hl0]
      rw [hΩ1] at hev; exact Nat.one_ne_zero hev
    refine ⟨?_, hev⟩
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    simp [hk_ne0, hk_ne1, hj0, hl0]
  · intro hPB
    have hE : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_B := hPB.1
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at hE
    set I := indexedRSC5Of n
    have hj_ell : I.j = 0 ∧ I.ell = 0 := by
      by_cases h1 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
      · simp [h1] at hE
      · by_cases h2 : (I.j == 0 && I.ell == 0) = true
        · simpa [Bool.and_eq_true, beq_iff_eq] using h2
        · exfalso; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hE; split_ifs at hE
    have hB0 : I.B = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hj_ell.1
    have hn2 : 2 ≤ n := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by linarith : n ≤ 1) with rfl | rfl
      · have hk0 : I.k = 0 := by
          change (∑ p ∈ primeDivisorSupport 0, linExp (eDepthExec 0 p)) = 0
          have he : primeDivisorSupport 0 = ∅ := by
            ext q; unfold primeDivisorSupport Topologies.Domains.PvenDomains.detectionZeroSupport; simp
          rw [he, Finset.sum_empty]
        simp [I, hk0, hj_ell.1, hj_ell.2] at hE
      · have hk0 : I.k = 0 := by
          change (∑ p ∈ primeDivisorSupport 1, linExp (eDepthExec 1 p)) = 0
          have he : primeDivisorSupport 1 = ∅ := by
            ext q; unfold primeDivisorSupport; simp
          rw [he, Finset.sum_empty]
        simp [I, hk0, hj_ell.1, hj_ell.2] at hE
    exact ⟨⟨hn2, hPB.2⟩, by rw [hB0, hj_ell.2]⟩

private lemma isGroup2EvenOmegaPB_iff_squarefree_ge_two {m : ℕ} (hm : 2 ≤ m) :
    isGroup2EvenOmegaPB m ↔ isKPowerFree 2 m ∧ bigOmega m % 2 = 0 :=
  ⟨fun hPB => let h := isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB.mpr hPB
     ⟨(isSquarefree_iff_rsc_B_ell_zero (by linarith)).mpr h.2, h.1.2⟩,
   fun ⟨hsf, hev⟩ => isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB.mp
     ⟨⟨hm, hev⟩, (isSquarefree_iff_rsc_B_ell_zero (by linarith)).mp hsf⟩⟩

private lemma squareDilated_pair_inj_on_squarefree {T₁ m₁ T₂ m₂ : ℕ}
    (hT1 : 1 ≤ T₁) (hT2 : 1 ≤ T₂) (hm1 : isKPowerFree 2 m₁) (hm2 : isKPowerFree 2 m₂)
    (heq : T₁ ^ 2 * m₁ = T₂ ^ 2 * m₂) :
    T₁ = T₂ ∧ m₁ = m₂ := by
  have hm1_ne : m₁ ≠ 0 := Nat.ne_of_gt hm1.1
  have hm2_ne : m₂ ≠ 0 := Nat.ne_of_gt hm2.1
  have hT1_ne : T₁ ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hT1)
  have hT2_ne : T₂ ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hT2)
  have hT_eq : T₁ = T₂ := Nat.eq_of_factorization_eq (Nat.ne_of_gt hT1) (Nat.ne_of_gt hT2) fun q => by
    by_cases hq : Nat.Prime q
    · have hfac := congrArg (fun x => Nat.factorization x q) heq
      rw [Nat.factorization_mul hT1_ne hm1_ne, Nat.factorization_mul hT2_ne hm2_ne,
        Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
      have hm1_le1 : m₁.factorization q ≤ 1 := by
        by_contra hlt; exact hm1.2 q hq ((hq.pow_dvd_iff_le_factorization hm1_ne).mpr (by linarith))
      have hm2_le1 : m₂.factorization q ≤ 1 := by
        by_contra hlt; exact hm2.2 q hq ((hq.pow_dvd_iff_le_factorization hm2_ne).mpr (by linarith))
      linarith
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]
  subst hT_eq
  exact ⟨rfl, Nat.mul_left_cancel (pow_pos hT1 2) heq⟩

/-- **Infinite-Scale Smooth Square-Dilated Convolution, Model-B `r = -1` Cancellation &
    3-Way Even-`Ω` Partition (`SmoothFlicker.pdf`):** -/
theorem smoothFlicker_evenOmega_squareDilated_convolution_and_modelB
    {W : ℕ} (_hW : 1 ≤ W) (X : ℝ) {φ : ℝ → ℂ}
    (hsum : Summable fun n : ℕ => ‖φ ((n : ℝ) / X)‖) :
    smoothWaveSetGroupSum W isGroup2AllEvenOmegaComp X φ =
      smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ +
        smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ ∧
    smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ =
      ∑' T : ℕ, (if 2 ≤ T ∧ Nat.Coprime T W then
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB (X / ((T : ℝ) ^ 2)) φ else 0) ∧
    smoothWaveSetGroupSum W isGroup2AllEvenOmegaComp X φ =
      smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ +
        ∑' T : ℕ, (if 2 ≤ T ∧ Nat.Coprime T W then
          smoothWaveSetGroupSum W isGroup2EvenOmegaPB (X / ((T : ℝ) ^ 2)) φ else 0) ∧
    smoothModelBEvenOmegaSum W X φ 1 + smoothModelBEvenOmegaSum W X φ (-1) =
      (2 : ℂ) * smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ ∧
    smoothModelBEvenOmegaSum W X φ 1 - smoothModelBEvenOmegaSum W X φ (-1) =
      (2 : ℂ) * (smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ) := by
  have hs_ps : Summable fun n : ℕ => if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1PseudoSquare n then φ ((n : ℝ) / X) else 0 :=
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  have hs_pb : Summable fun n : ℕ => if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2EvenOmegaPB n then φ ((n : ℝ) / X) else 0 :=
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  have hs_mix : Summable fun n : ℕ => if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2MixedEvenOmega n then φ ((n : ℝ) / X) else 0 :=
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  have hpart1 : smoothWaveSetGroupSum W isGroup2AllEvenOmegaComp X φ =
      smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ +
        smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ := by
    unfold smoothWaveSetGroupSum
    rw [← hs_ps.tsum_add hs_pb, ← (hs_ps.add hs_pb).tsum_add hs_mix]
    refine tsum_congr fun n => ?_
    by_cases h2W : 2 ≤ n ∧ Nat.Coprime n W
    · have hpart := (wavesetFlicker_walshHadamard_and_evenOmega_partition (A := 1) (t := n) (r := 0)
        (by simpa using h2W.1)).2.2.2.2.2
      simp only [one_mul, add_zero] at hpart
      have hc : (if isGroup2AllEvenOmegaComp n then (1 : ℂ) else 0) =
          (if isGroup1PseudoSquare n then (1 : ℂ) else 0) +
          (if isGroup2EvenOmegaPB n then (1 : ℂ) else 0) +
          (if isGroup2MixedEvenOmega n then (1 : ℂ) else 0) := by exact_mod_cast hpart
      have h_ite : ∀ (Q : Prop) [Decidable Q],
          (if 2 ≤ n ∧ Nat.Coprime n W ∧ Q then φ ((n : ℝ) / X) else 0) =
            (if Q then (1 : ℂ) else 0) * φ ((n : ℝ) / X) := fun Q _ => by
        by_cases hQ : Q <;> simp [h2W.1, h2W.2, hQ]
      rw [h_ite (isGroup2AllEvenOmegaComp n), h_ite (isGroup1PseudoSquare n),
        h_ite (isGroup2EvenOmegaPB n), h_ite (isGroup2MixedEvenOmega n)]
      linear_combination (φ ((n : ℝ) / X)) * hc
    · have hzero : ∀ (Q : Prop) [Decidable Q],
          (if 2 ≤ n ∧ Nat.Coprime n W ∧ Q then φ ((n : ℝ) / X) else 0) = 0 := fun Q _ =>
        ite_false_of fun hQ => h2W ⟨hQ.1, hQ.2.1⟩
      rw [hzero _, hzero _, hzero _, hzero _]; ring
  let F : ℕ × ℕ → ℂ := fun p =>
    if 2 ≤ p.1 ∧ Nat.Coprime p.1 W ∧ 2 ≤ p.2 ∧ Nat.Coprime p.2 W ∧ isGroup2EvenOmegaPB p.2 then
      φ (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X) else 0
  have hF_inj : ∀ p₁ p₂ : ℕ × ℕ, F p₁ ≠ 0 → F p₂ ≠ 0 → p₁.1 ^ 2 * p₁.2 = p₂.1 ^ 2 * p₂.2 → p₁ = p₂ := by
    intro p₁ p₂ hp1 hp2 heq
    have h1 : 2 ≤ p₁.1 ∧ Nat.Coprime p₁.1 W ∧ 2 ≤ p₁.2 ∧ Nat.Coprime p₁.2 W ∧ isGroup2EvenOmegaPB p₁.2 := by
      by_contra hc; exact hp1 (by simp [F, hc])
    have h2 : 2 ≤ p₂.1 ∧ Nat.Coprime p₂.1 W ∧ 2 ≤ p₂.2 ∧ Nat.Coprime p₂.2 W ∧ isGroup2EvenOmegaPB p₂.2 := by
      by_contra hc; exact hp2 (by simp [F, hc])
    have hp := squareDilated_pair_inj_on_squarefree (by linarith : 1 ≤ p₁.1) (by linarith : 1 ≤ p₂.1)
      ((isGroup2EvenOmegaPB_iff_squarefree_ge_two h1.2.2.1).mp h1.2.2.2.2).1
      ((isGroup2EvenOmegaPB_iff_squarefree_ge_two h2.2.2.1).mp h2.2.2.2.2).1 heq
    exact Prod.ext hp.1 hp.2
  have hF_sum : Summable F := by
    have hnorm : Summable fun p : ℕ × ℕ => ‖F p‖ := by
      have hsub : Summable fun p : {p : ℕ × ℕ // F p ≠ 0} => ‖F p.1‖ :=
        (hsum.comp_injective fun a b hab => Subtype.ext (hF_inj a.1 b.1 a.2 b.2 hab)).of_norm_bounded fun p => by
          dsimp only [Function.comp_apply, F]
          split_ifs <;> simp
      have hind := (summable_subtype_iff_indicator (s := {p : ℕ × ℕ | F p ≠ 0}) (f := fun p => ‖F p‖)).mp hsub
      refine hind.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
      by_cases hp0 : F p = 0 <;> simp [hp0, Set.indicator_of_mem]
    exact hnorm.of_norm
  have hMix_eq_F : smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ = ∑' p : ℕ × ℕ, F p := by
    unfold smoothWaveSetGroupSum
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => p.1.1 ^ 2 * p.1.2)
      (fun p₁ p₂ heq => Subtype.ext (hF_inj p₁.1 p₂.1 (Function.mem_support.mp p₁.2) (Function.mem_support.mp p₂.2) heq))
      (fun n hn_supp => by
        have hn0 := Function.mem_support.mp hn_supp
        have hn : 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2MixedEvenOmega n := by
          by_contra hc; exact hn0 (ite_false_of hc)
        have hn1 : 1 ≤ n := by linarith
        have huf := allK_powerAbsorber_unique_factorization (by norm_num : 1 ≤ 2) hn1
        set T := kRootPart 2 n; set m := kFreePart 2 n
        have hmul : T ^ 2 * m = n := (mul_comm (T ^ 2) m).trans huf.1
        have hcopT : Nat.Coprime T W := hn.2.1.coprime_dvd_left ((dvd_pow_self T (by norm_num)).trans (hmul ▸ dvd_mul_right _ _))
        have hcopm : Nat.Coprime m W := hn.2.1.coprime_dvd_left (hmul ▸ dvd_mul_left m (T ^ 2))
        have hT2 : 2 ≤ T := by
          by_contra hlt; have hT1 : T = 1 := by have := huf.2.2.1; linarith
          rw [hT1, one_pow, one_mul] at hmul
          have hB0 := (isSquarefree_iff_rsc_B_ell_zero hn1).mp (hmul ▸ huf.2.1)
          have := hn.2.2.2.1; linarith
        have hm2 : 2 ≤ m := by
          by_contra hlt; have hm1 : m = 1 := by have := huf.2.1.1; linarith
          rw [hm1, mul_one] at hmul
          have hps := (isGroup1PseudoSquare_iff_exists_sq_ge_two hn.1).mpr ⟨T, hT2, hmul.symm⟩
          have hpart := (wavesetFlicker_walshHadamard_and_evenOmega_partition (A := 1) (t := n) (r := 0)
            (by simpa using hn.1)).2.2.2.2.2
          simp only [one_mul, add_zero, hps, hn.2.2, ↓reduceIte] at hpart
          split_ifs at hpart <;> norm_num at hpart
        have hev_m : bigOmega m % 2 = 0 := by
          have hbig : bigOmega n = 2 * bigOmega T + bigOmega m := by
            conv_lhs => rw [← hmul]
            rw [bigOmega_mul (by nlinarith [huf.2.2.1] : 1 ≤ T ^ 2) huf.2.1.1, sq, bigOmega_mul huf.2.2.1 huf.2.2.1, two_mul]
          have hne := hn.2.2.2.2.2
          rw [hbig, Nat.mul_add_mod] at hne
          exact hne
        have hmPB := (isGroup2EvenOmegaPB_iff_squarefree_ge_two hm2).mpr ⟨huf.2.1, hev_m⟩
        have hp_supp : (T, m) ∈ Function.support F := Function.mem_support.mpr (by
          dsimp only [F]
          rw [ite_true_of ⟨hT2, hcopT, hm2, hcopm, hmPB⟩, hmul]
          intro hφ0; apply hn0; rw [ite_true_of hn]; exact hφ0)
        exact ⟨⟨(T, m), hp_supp⟩, hmul⟩)
      (fun ⟨p, hp⟩ => by
        have hp0 := Function.mem_support.mp hp
        have hc : 2 ≤ p.1 ∧ Nat.Coprime p.1 W ∧ 2 ≤ p.2 ∧ Nat.Coprime p.2 W ∧ isGroup2EvenOmegaPB p.2 := by
          by_contra hc; exact hp0 (ite_false_of hc)
        set T := p.1; set m := p.2; set n := T ^ 2 * m
        have hPBm := (isGroup2EvenOmegaPB_iff_squarefree_ge_two hc.2.2.1).mp hc.2.2.2.2
        have hT1 : 1 ≤ T := by linarith
        have hm1 : 1 ≤ m := by linarith
        have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 * 2) (Nat.mul_le_mul (by nlinarith) hc.2.2.1)
        have hn1 : 1 ≤ n := by linarith
        have hBl_pos : 1 ≤ (indexedRSC5Of n).B + (indexedRSC5Of n).ell := by
          by_contra h0; have heq0 : (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 := by linarith
          exact ((isSquarefree_iff_rsc_B_ell_zero hn1).mpr heq0).2 T.minFac (Nat.minFac_prime (by linarith))
            ((pow_dvd_pow_of_dvd (Nat.minFac_dvd T) 2).trans (dvd_mul_right _ m))
        have hkl_pos : 1 ≤ (indexedRSC5Of n).k + (indexedRSC5Of n).ell := by
          have hpr := Nat.minFac_prime (by linarith : m ≠ 1)
          have hdv := Nat.minFac_dvd m
          have hm_f1 : m.factorization m.minFac = 1 := by
            have := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hm1) hdv
            have hle1 : m.factorization m.minFac ≤ 1 := by
              by_contra hgt; exact hPBm.1.2 m.minFac hpr ((hpr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm1)).mpr (by linarith))
            linarith
          have hmem : m.minFac ∈ primeSupportFinset n :=
            (mem_primeDivisorSupport_iff hn1).mpr ⟨hpr, hdv.trans (dvd_mul_left m (T ^ 2))⟩
          have he_odd : eDepthExec n m.minFac % 2 = 1 := by
            rw [eDepthExec_eq_factorization hn1 hpr, Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hT1)) (Nat.ne_of_gt hm1),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hm_f1]
            rw [Nat.mul_add_mod]
          by_contra h0; have hk0 : (indexedRSC5Of n).k = 0 := by linarith
          have hl0 : (indexedRSC5Of n).ell = 0 := by linarith
          unfold indexedRSC5Of at hk0 hl0
          dsimp only at hk0 hl0
          have hzero := (rsc_linExp_cbExp_zero_iff_even _).mp
            ⟨Finset.sum_eq_zero_iff.mp hk0 _ hmem, Finset.sum_eq_zero_iff.mp hl0 _ hmem⟩
          rw [he_odd] at hzero
          exact one_ne_zero hzero
        have hev_n : bigOmega n % 2 = 0 := by
          rw [show n = T ^ 2 * m from rfl, bigOmega_mul (by nlinarith : 1 ≤ T ^ 2) hm1, sq, bigOmega_mul hT1 hT1,
            ← two_mul, Nat.mul_add_mod]
          exact hPBm.2
        have hmix : isGroup2MixedEvenOmega n := ⟨hn2, hBl_pos, hkl_pos, hev_n⟩
        have hcopn : Nat.Coprime n W := (hc.2.1.pow_left 2).mul_left hc.2.2.2.1
        dsimp only [F]
        rw [ite_true_of (show 2 ≤ p.1 ^ 2 * p.2 ∧ Nat.Coprime (p.1 ^ 2 * p.2) W ∧
            isGroup2MixedEvenOmega (p.1 ^ 2 * p.2) from ⟨hn2, hcopn, hmix⟩), ite_true_of hc])
  have hpart2 : smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ =
      ∑' T : ℕ, (if 2 ≤ T ∧ Nat.Coprime T W then
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB (X / ((T : ℝ) ^ 2)) φ else 0) := by
    rw [hMix_eq_F, hF_sum.tsum_prod]
    refine tsum_congr fun T => ?_
    by_cases hT : 2 ≤ T ∧ Nat.Coprime T W
    · rw [ite_true_of hT]
      unfold smoothWaveSetGroupSum
      refine tsum_congr fun m => ?_
      by_cases hm : 2 ≤ m ∧ Nat.Coprime m W ∧ isGroup2EvenOmegaPB m
      · have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (by linarith : T ≠ 0)
        have harg : (((T ^ 2 * m : ℕ) : ℝ) / X) = (m : ℝ) / (X / ((T : ℝ) ^ 2)) := by push_cast; field_simp [hT0]
        dsimp only [F]
        rw [ite_true_of ⟨hT.1, hT.2, hm.1, hm.2.1, hm.2.2⟩, ite_true_of hm, harg]
      · dsimp only [F]
        rw [ite_false_of (fun hF => hm ⟨hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩), ite_false_of hm]
    · have hzero : ∀ m : ℕ, F (T, m) = 0 := fun m => by
        dsimp only [F]; exact ite_false_of fun hF => hT ⟨hF.1, hF.2.1⟩
      rw [tsum_congr hzero, tsum_zero, ite_false_of hT]
  have hpart3 : smoothWaveSetGroupSum W isGroup2AllEvenOmegaComp X φ =
      smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ +
        ∑' T : ℕ, (if 2 ≤ T ∧ Nat.Coprime T W then
          smoothWaveSetGroupSum W isGroup2EvenOmegaPB (X / ((T : ℝ) ^ 2)) φ else 0) := by
    rw [hpart1, hpart2]
  have hs_mB1 : Summable fun n : ℕ => if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n then
      (1 : ℂ) ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 then 0 else 1) * φ ((n : ℝ) / X) else 0 :=
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  have hs_mBneg : Summable fun n : ℕ => if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n then
      (-1 : ℂ) ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 then 0 else 1) * φ ((n : ℝ) / X) else 0 :=
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  have hpart4 : smoothModelBEvenOmegaSum W X φ 1 + smoothModelBEvenOmegaSum W X φ (-1) =
      (2 : ℂ) * smoothWaveSetGroupSum W isGroup2EvenOmegaPB X φ := by
    unfold smoothModelBEvenOmegaSum smoothWaveSetGroupSum
    rw [← hs_mB1.tsum_add hs_mBneg, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases h2W : 2 ≤ n ∧ Nat.Coprime n W
    · by_cases hAll : isGroup2AllEvenOmegaComp n
      · by_cases hBl0 : (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0
        · have hPB := isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB.mp ⟨hAll, hBl0⟩
          rw [ite_true_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) ⟨h2W.1, h2W.2, hAll⟩,
            ite_true_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) ⟨h2W.1, h2W.2, hAll⟩,
            ite_true_of hBl0,
            ite_true_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2EvenOmegaPB n) ⟨h2W.1, h2W.2, hPB⟩]
          ring
        · have hnotPB : ¬ isGroup2EvenOmegaPB n := fun hPB =>
            hBl0 (isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB.mpr hPB).2
          rw [ite_true_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) ⟨h2W.1, h2W.2, hAll⟩,
            ite_true_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) ⟨h2W.1, h2W.2, hAll⟩,
            ite_false_of hBl0,
            ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2EvenOmegaPB n) (fun h => hnotPB h.2.2)]
          ring
      · have hnotPB : ¬ isGroup2EvenOmegaPB n := fun hPB =>
          hAll (isGroup2AllEvenOmegaComp_and_B_ell_zero_iff_evenPB.mpr hPB).1
        rw [ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) (fun h => hAll h.2.2),
          ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) (fun h => hAll h.2.2),
          ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2EvenOmegaPB n) (fun h => hnotPB h.2.2)]
        ring
    · rw [ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) (fun h => h2W ⟨h.1, h.2.1⟩),
        ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2AllEvenOmegaComp n) (fun h => h2W ⟨h.1, h.2.1⟩),
        ite_false_of (P := 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2EvenOmegaPB n) (fun h => h2W ⟨h.1, h.2.1⟩)]
      ring
  have hmodB_1 : smoothModelBEvenOmegaSum W X φ 1 = smoothWaveSetGroupSum W isGroup2AllEvenOmegaComp X φ := by
    unfold smoothModelBEvenOmegaSum smoothWaveSetGroupSum; refine tsum_congr fun n => ?_; split_ifs <;> simp
  have hpart5 : smoothModelBEvenOmegaSum W X φ 1 - smoothModelBEvenOmegaSum W X φ (-1) =
      (2 : ℂ) * (smoothWaveSetGroupSum W isGroup1PseudoSquare X φ +
        smoothWaveSetGroupSum W isGroup2MixedEvenOmega X φ) := by
    linear_combination hmodB_1 * 2 - hpart4 + hpart1 * 2
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- **Smooth Newton–Girard `P-2` Identity (`SmoothFlicker.pdf`):** -/
theorem smoothFlicker_newtonGirard_P2_identity
    (W : ℕ) {f : ℕ → ℂ} (hmul : ∀ a b : ℕ, f (a * b) = f a * f b)
    (hsum : Summable fun p : ℕ => ‖if Nat.Prime p ∧ Nat.Coprime p W then f p else 0‖) :
    (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then f p else 0) ^ 2 -
      (∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1SQA n then f n else 0) =
    (2 : ℂ) * ∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2PureP2 n then f n else 0 := by
  let g : ℕ → ℂ := fun p => if Nat.Prime p ∧ Nat.Coprime p W then f p else 0
  have hprod_sum : Summable fun x : ℕ × ℕ => g x.1 * g x.2 := summable_mul_of_summable_norm hsum hsum
  have hsq : (∑' p : ℕ, g p) ^ 2 = ∑' x : ℕ × ℕ, g x.1 * g x.2 := by
    rw [sq, tsum_mul_tsum_of_summable_norm hsum hsum]
  let gDiag : ℕ × ℕ → ℂ := fun x => if x.1 = x.2 then g x.1 * g x.2 else 0
  let gLt : ℕ × ℕ → ℂ := fun x => if x.1 < x.2 then g x.1 * g x.2 else 0
  let gGt : ℕ × ℕ → ℂ := fun x => if x.2 < x.1 then g x.1 * g x.2 else 0
  have hsD : Summable gDiag := hprod_sum.norm.of_norm_bounded fun x => by
    dsimp only [gDiag]; split_ifs
    · rw [norm_mul]
    · rw [norm_zero]; positivity
  have hsL : Summable gLt := hprod_sum.norm.of_norm_bounded fun x => by
    dsimp only [gLt]; split_ifs
    · rw [norm_mul]
    · rw [norm_zero]; positivity
  have hsG : Summable gGt := hprod_sum.norm.of_norm_bounded fun x => by
    dsimp only [gGt]; split_ifs
    · rw [norm_mul]
    · rw [norm_zero]; positivity
  have hsplit : (∑' x : ℕ × ℕ, g x.1 * g x.2) =
      (∑' x : ℕ × ℕ, gDiag x) + (∑' x : ℕ × ℕ, gLt x) + (∑' x : ℕ × ℕ, gGt x) := by
    rw [← hsD.tsum_add hsL, ← (hsD.add hsL).tsum_add hsG]
    refine tsum_congr fun x => ?_
    dsimp only [gDiag, gLt, gGt]
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · simp only [h, h.ne, not_lt.mpr h.le, ↓reduceIte, zero_add, add_zero]
    · simp only [h, lt_irrefl, ↓reduceIte, add_zero]
    · simp only [h, h.ne', not_lt.mpr h.le, ↓reduceIte, zero_add]
  have hG_eq_L : (∑' x : ℕ × ℕ, gGt x) = ∑' x : ℕ × ℕ, gLt x :=
    tsum_eq_tsum_of_ne_zero_bij (fun x => (x.1.2, x.1.1))
      (fun x₁ x₂ h => Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      (fun y hy => by
        have hy0 := Function.mem_support.mp hy
        have hlt : y.2 < y.1 := by by_contra h; exact hy0 (by simp [gGt, h])
        exact ⟨⟨(y.2, y.1), Function.mem_support.mpr fun hL => hy0 (by
          dsimp only [gLt] at hL; simp only [hlt, ↓reduceIte] at hL; rw [mul_comm] at hL; simp [gGt, hlt, hL])⟩, rfl⟩)
      (fun ⟨x, hx⟩ => by
        have hx0 := Function.mem_support.mp hx
        have hlt : x.1 < x.2 := by by_contra h; exact hx0 (by simp [gLt, h])
        simp [gGt, gLt, hlt, mul_comm])
  have hDiag_eq : (∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1SQA n then f n else 0) =
      ∑' x : ℕ × ℕ, gDiag x :=
    tsum_eq_tsum_of_ne_zero_bij (fun x => x.1.1 ^ 2)
      (fun x₁ x₂ h => by
        have hx1 := Function.mem_support.mp x₁.2; have hx2 := Function.mem_support.mp x₂.2
        have heq1 : x₁.1.1 = x₁.1.2 := by by_contra hc; exact hx1 (by simp [gDiag, hc])
        have heq2 : x₂.1.1 = x₂.1.2 := by by_contra hc; exact hx2 (by simp [gDiag, hc])
        have hp1 : x₁.1.1 = x₂.1.1 := by
          have : ((x₁.1.1 ^ 2 : ℕ) : ℝ) = ((x₂.1.1 ^ 2 : ℕ) : ℝ) := congrArg Nat.cast h
          nlinarith [sq_nonneg (x₁.1.1 : ℝ), sq_nonneg (x₂.1.1 : ℝ)]
        exact Subtype.ext (Prod.ext hp1 (by rw [← heq1, ← heq2, hp1])))
      (fun n hn => by
        have hn0 := Function.mem_support.mp hn
        have hc : 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1SQA n := by
          by_contra h; exact hn0 (ite_false_of h)
        obtain ⟨p, hp, hnp2⟩ := (isGroup1SQA_iff_exists_prime_sq hc.1).mp hc.2.2
        have hcopp : Nat.Coprime p W := (hnp2 ▸ hc.2.1).coprime_dvd_left (dvd_pow_self p (by norm_num))
        exact ⟨⟨(p, p), Function.mem_support.mpr (by
          dsimp only [gDiag, g]
          rw [ite_true_of rfl, ite_true_of ⟨hp, hcopp⟩, ← hmul, ← sq, ← hnp2]
          intro hf0; apply hn0; rw [ite_true_of hc]; exact hf0)⟩, hnp2.symm⟩)
      (fun ⟨x, hx⟩ => by
        have hx0 := Function.mem_support.mp hx
        have heqx : x.1 = x.2 := by by_contra hc; exact hx0 (by simp [gDiag, hc])
        have hpr : Nat.Prime x.1 ∧ Nat.Coprime x.1 W := by by_contra hc; exact hx0 (by simp [gDiag, g, hc])
        have h2sq : 2 ≤ x.1 ^ 2 := by nlinarith [hpr.1.two_le]
        have hcopsq : Nat.Coprime (x.1 ^ 2) W := hpr.2.pow_left 2
        have hsqa := (isGroup1SQA_iff_exists_prime_sq h2sq).mpr ⟨x.1, hpr.1, rfl⟩
        dsimp only [gDiag, g]
        rw [ite_true_of ⟨h2sq, hcopsq, hsqa⟩, ite_true_of heqx, ite_true_of hpr, ← heqx, ite_true_of hpr, sq, hmul])
  have hLt_eq : (∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2PureP2 n then f n else 0) =
      ∑' x : ℕ × ℕ, gLt x :=
    tsum_eq_tsum_of_ne_zero_bij (fun x => x.1.1 * x.1.2)
      (fun x₁ x₂ heq => by
        dsimp only at heq
        have hx1 := Function.mem_support.mp x₁.2; have hx2 := Function.mem_support.mp x₂.2
        have hlt1 : x₁.1.1 < x₁.1.2 := by by_contra hc; exact hx1 (by simp [gLt, hc])
        have hlt2 : x₂.1.1 < x₂.1.2 := by by_contra hc; exact hx2 (by simp [gLt, hc])
        have hp1 : Nat.Prime x₁.1.1 ∧ Nat.Prime x₁.1.2 := ⟨by by_contra hc; exact hx1 (by simp [gLt, g, hc]), by by_contra hc; exact hx1 (by simp [gLt, g, hc])⟩
        have hp2 : Nat.Prime x₂.1.1 ∧ Nat.Prime x₂.1.2 := ⟨by by_contra hc; exact hx2 (by simp [gLt, g, hc]), by by_contra hc; exact hx2 (by simp [gLt, g, hc])⟩
        have hmin1 : x₁.1.1 = x₂.1.1 := by
          rcases hp1.1.dvd_mul.mp (heq ▸ dvd_mul_right x₁.1.1 x₁.1.2) with h1 | h2
          · exact (Nat.prime_dvd_prime_iff_eq hp1.1 hp2.1).mp h1
          · have e12 := (Nat.prime_dvd_prime_iff_eq hp1.1 hp2.2).mp h2
            rcases hp2.1.dvd_mul.mp (heq.symm ▸ dvd_mul_right x₂.1.1 x₂.1.2) with h3 | h4
            · exact ((Nat.prime_dvd_prime_iff_eq hp2.1 hp1.1).mp h3).symm
            · have e22 := (Nat.prime_dvd_prime_iff_eq hp2.1 hp1.2).mp h4
              rw [e22, ← e12] at hlt2
              exact False.elim (Nat.lt_asymm hlt1 hlt2)
        have h2eq : x₁.1.2 = x₂.1.2 := Nat.mul_left_cancel hp1.1.pos (by rw [← hmin1] at heq; exact heq)
        exact Subtype.ext (Prod.ext hmin1 h2eq))
      (fun n hn => by
        have hn0 := Function.mem_support.mp hn
        have hc : 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup2PureP2 n := by
          by_contra h; exact hn0 (ite_false_of h)
        obtain ⟨p, q, hp, hq, hpq, hnpq⟩ := (isGroup2PureP2_iff_exists_two_primes hc.1).mp hc.2.2
        have hcp : Nat.Coprime p W := (hnpq ▸ hc.2.1).coprime_dvd_left (dvd_mul_right p q)
        have hcq : Nat.Coprime q W := (hnpq ▸ hc.2.1).coprime_dvd_left (dvd_mul_left q p)
        exact ⟨⟨(p, q), Function.mem_support.mpr (by
          dsimp only [gLt, g]
          rw [ite_true_of hpq, ite_true_of ⟨hp, hcp⟩, ite_true_of ⟨hq, hcq⟩, ← hmul, ← hnpq]
          intro hf0; apply hn0; rw [ite_true_of hc]; exact hf0)⟩, hnpq.symm⟩)
      (fun ⟨x, hx⟩ => by
        have hx0 := Function.mem_support.mp hx
        have hlt : x.1 < x.2 := by by_contra hc; exact hx0 (by simp [gLt, hc])
        have hp1 : Nat.Prime x.1 ∧ Nat.Coprime x.1 W := by by_contra hc; exact hx0 (by simp [gLt, g, hc])
        have hp2 : Nat.Prime x.2 ∧ Nat.Coprime x.2 W := by by_contra hc; exact hx0 (by simp [gLt, g, hc])
        have h2pq : 2 ≤ x.1 * x.2 := by nlinarith [hp1.1.two_le, hp2.1.two_le]
        have hcop : Nat.Coprime (x.1 * x.2) W := hp1.2.mul_left hp2.2
        have hp2s := (isGroup2PureP2_iff_exists_two_primes h2pq).mpr ⟨x.1, x.2, hp1.1, hp2.1, hlt, rfl⟩
        dsimp only [gLt, g]
        rw [ite_true_of ⟨h2pq, hcop, hp2s⟩, ite_true_of hlt, ite_true_of hp1, ite_true_of hp2, hmul])
  rw [hsq, hsplit, hG_eq_L, hDiag_eq, hLt_eq]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge
