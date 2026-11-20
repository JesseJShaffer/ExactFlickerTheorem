module

public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PseudoGPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.UniversalExactSpeciesDensities

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin isqrtExec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega smallOmega eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd sharedInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of IsPurePk indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (mem_primeSupportFinset_iff bigOmega_eq_sum smallOmega_eq_card bigOmega_two_factor_unique isPurePk_two_iff)
open ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules
  (eDepthExec_pow_prime primeSupport_pow_prime posCompositions posCompositions_spec_and_card
   permFinsetAux permFinsetAux_spec_and_card evalPrimeSig evalPrimeSig_roundtrip evalPrimeSig_of_n)

/-- Exact species prefix count `N_sp(X) = #{n ∈ [1, X] | exactSpeciesOf n = sp}` and odd-carrier count on `[3, X]`. -/
def exactSpeciesPrefixCount (sp : ExactSpecies14) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => exactSpeciesOf n = sp)).card

def oddSpeciesPrefixCount (sp : ExactSpecies14) (X : ℕ) : ℕ :=
  ((Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ exactSpeciesOf n = sp)).card

/-- Odd prime count `π_{odd}(y) = #{3 ≤ p ≤ y | Nat.Prime p}` and `ℕ`-safe mod-6 wheel cap `Π_6(y) = 1 + (y + 1)/6 + (y - 1)/6` (`p. 14`). -/
def piOddExec (y : ℕ) : ℕ := ((Finset.Icc 3 y).filter Nat.Prime).card
def wheel6OddPrimeCap (y : ℕ) : ℕ := 1 + (y + 1) / 6 + (y - 1) / 6

/-- Exact odd-rail strike count `H_m^{odd}(A, B) = ⌊(B + m)/(2m)⌋ - ⌊(A + m - 1)/(2m)⌋` (`IdeasConvoContinued.pdf` p. 5, zero `ℤ` underflow!). -/
def oddRailStrikeCount (m A B : ℕ) : ℕ :=
  (B + m) / (2 * m) - (A + m - 1) / (2 * m)

/-- **`2026-10-11` §§4.2–4.3, `2026-10-12` §3.4 & `CR-COM-001`–`004` Fixed-GPF Shell Combinatorial Capacities:** -/
def gpfDepthAllCount (n k : ℕ) : ℕ := Nat.choose (n + k - 2) (k - 1)
def gpfDepthSquarefreeCount (n k : ℕ) : ℕ := Nat.choose (n - 1) (k - 1)
def gpfDepthRepeatedCount (n k : ℕ) : ℕ := gpfDepthAllCount n k - gpfDepthSquarefreeCount n k

def gpfSignatureMultinomialCount (m d : ℕ) (mults : List ℕ) : ℕ :=
  (Nat.choose m (d - 1) * Nat.factorial d) / (mults.map Nat.factorial).prod

/-- **`BC02R` & `BC17` Joint `(LPF = ℓ, GPF = g)` Interior-Prime Count, `(k, t)` Support-Depth Count & Multiset Pattern Count (`Native Prime Generation` §12):** -/
def interiorPrimeCount (ℓ g : ℕ) : ℕ :=
  ((Finset.Ioo ℓ g).filter Nat.Prime).card

def jointLPFGPFSupportDepthCount (ℓ g k t : ℕ) : ℕ :=
  Nat.choose (interiorPrimeCount ℓ g) (k - 2) * Nat.choose (t - 1) (k - 1)

def jointLPFGPFPatternCount (ℓ g k : ℕ) (mults : List ℕ) : ℕ :=
  (Nat.choose (interiorPrimeCount ℓ g) (k - 2) * Nat.factorial k) / (mults.map Nat.factorial).prod

private theorem irootExec_two_eq_isqrtExec (X : ℕ) : GPFownershipRules.irootExec X 2 = isqrtExec X := by
  obtain ⟨hl1, hh1⟩ := GPFownershipRules.irootExec_spec (X := X) (by norm_num : 1 ≤ 2)
  obtain ⟨hl2, hh2⟩ := Topologies.Domains.NaturalNumbers.isqrtExec_spec X; apply le_antisymm
  · by_contra hgt; have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have := Nat.mul_le_mul hle hle; nlinarith [sq (GPFownershipRules.irootExec X 2)]
  · by_contra hgt; have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have := Nat.mul_le_mul hle hle; nlinarith [sq (GPFownershipRules.irootExec X 2 + 1)]

private theorem exactSpecies_le_one_eq_UNIT {m : ℕ} (hm : m ≤ 1) : exactSpeciesOf m = .UNIT := by
  have hs : primeSupportFinset m = ∅ := by
    ext q; simp only [Finset.notMem_empty, iff_false]; rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
    · unfold primeSupportFinset Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport; simp
    · obtain rfl : m = 1 := le_antisymm hm (Nat.succ_le_of_lt hpos); rw [mem_primeSupportFinset_iff le_rfl]; exact fun ⟨hq, hd⟩ => hq.not_dvd_one hd
  unfold exactSpeciesOf classify5Tuple indexedRSC5Of; simp [hs]

private theorem chain2_iff_square {n : ℕ} (hn1 : 1 ≤ n) :
    (exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .SQ_B ∨ exactSpeciesOf n = .SQ_SQ) ↔ ∃ m : ℕ, 2 ≤ m ∧ n = m * m := by
  refine ⟨fun hch => ?_, ?_⟩
  · have hn2 : 2 ≤ n := by by_contra hlt; rw [exactSpecies_le_one_eq_UNIT (by linarith)] at hch; rcases hch with h | h | h <;> cases h
    set I := indexedRSC5Of n
    have hkl : (∑ p ∈ primeSupportFinset n, linExp (eDepthExec n p)) = 0 ∧
        (∑ p ∈ primeSupportFinset n, cbExp (eDepthExec n p)) = 0 := by
      change I.k = 0 ∧ I.ell = 0
      change classify5Tuple I = .SQ_A ∨ classify5Tuple I = .SQ_B ∨ classify5Tuple I = .SQ_SQ at hch
      unfold classify5Tuple at hch
      by_cases h0 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
      · rw [ite_eq_left h0] at hch; rcases hch with h | h | h <;> cases h
      · rw [ite_eq_right h0] at hch
        by_cases hjl : (I.j == 0 && I.ell == 0) = true
        · rw [ite_eq_left hjl] at hch
          by_cases hk1 : I.k == 1 <;> simp only [hk1, ↓reduceIte] at hch <;> rcases hch with h | h | h <;> cases h
        · rw [ite_eq_right hjl] at hch
          by_cases hkl' : (I.k == 0 && I.ell == 0) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hkl'; exact hkl'
          · rw [ite_eq_right hkl'] at hch
            by_cases hkj0 : (I.k == 0 && I.j0 == 0) = true
            · rw [ite_eq_left hkj0] at hch
              by_cases hl1 : I.ell == 1 <;> by_cases hs0 : I.s == 0 <;> by_cases hB1 : I.B == 1 <;>
                simp only [hl1, hs0, hB1, ↓reduceIte] at hch <;> rcases hch with h | h | h <;> cases h
            · rw [ite_eq_right hkj0] at hch
              by_cases hl0 : I.ell == 0 <;> by_cases hj0 : I.j0 == 0 <;> by_cases hk0 : I.k == 0 <;>
                simp only [hl0, hj0, hk0, ↓reduceIte] at hch <;> rcases hch with h | h | h <;> cases h
    set S := primeSupportFinset n
    have heven : ∀ p ∈ S, eDepthExec n p = 2 * (eDepthExec n p / 2) ∧ 1 ≤ eDepthExec n p / 2 := fun p hp => by
      have hlin0 := (Finset.sum_eq_zero_iff.mp hkl.1) p hp
      have hcb0 := (Finset.sum_eq_zero_iff.mp hkl.2) p hp
      have hrec := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity (eDepthExec n p)).1
      rw [hlin0, hcb0, zero_add, mul_zero, add_zero] at hrec
      have hsq_eq : sqExp (eDepthExec n p) = eDepthExec n p / 2 := by unfold sqExp; rw [hcb0, Nat.sub_zero]
      rw [hsq_eq] at hrec
      obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hp
      obtain ⟨_, hnot⟩ := eDepthExec_spec hn1 hp_pr.two_le
      have hv_pos : 1 ≤ eDepthExec n p := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hp_dvd
      exact ⟨hrec.symm, by linarith⟩
    set m := ∏ p ∈ S, p ^ (eDepthExec n p / 2)
    obtain ⟨g, hgS⟩ := GPFownershipRules.primeSupport_nonempty_of_two_le hn2
    have hg_pr := ((mem_primeSupportFinset_iff hn1).mp hgS).1
    have hm2 : 2 ≤ m := calc 2 ≤ g ^ 1 := by rw [pow_one]; exact hg_pr.two_le
      _ ≤ g ^ (eDepthExec n g / 2) := Nat.pow_le_pow_right hg_pr.pos (heven g hgS).2
      _ ≤ m := Finset.single_le_prod (f := fun q => q ^ (eDepthExec n q / 2))
                 (fun q hq => Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hq).1).pos) hgS
    refine ⟨m, hm2, ?_⟩
    calc n = ∏ p ∈ S, p ^ eDepthExec n p := (CompositeKnowledgeRules.prod_primePower_eq_self hn1).symm
      _ = ∏ p ∈ S, (p ^ (eDepthExec n p / 2) * p ^ (eDepthExec n p / 2)) :=
        Finset.prod_congr rfl fun p hp => by conv_lhs => rw [(heven p hp).1, two_mul, pow_add]
      _ = m * m := Finset.prod_mul_distrib
  · rintro ⟨m, hm2, rfl⟩
    have hm1 : 1 ≤ m := by linarith
    have hmm1 : 1 ≤ m * m := by nlinarith
    set S := primeSupportFinset (m * m)
    have hval_ev : ∀ p ∈ S, linExp (eDepthExec (m * m) p) = 0 ∧ cbExp (eDepthExec (m * m) p) = 0 ∧ 1 ≤ sqInd (eDepthExec (m * m) p) := by
      intro p hp
      obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hmm1).mp hp
      have hp_dvd_m : p ∣ m := (hp_pr.dvd_mul.mp hp_dvd).elim id id
      obtain ⟨_, hnotm⟩ := eDepthExec_spec hm1 hp_pr.two_le
      have hvm1 : 1 ≤ eDepthExec m p := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotm; exact hnotm hp_dvd_m
      have h2 : eDepthExec (m * m) p = 2 * eDepthExec m p := by rw [eDepthExec_mul hm1 hm1 hp_pr, two_mul]
      have hcb : cbExp (eDepthExec (m * m) p) = 0 := by unfold cbExp natMin; rw [h2, Nat.mul_mod_right 2 _]; simp
      have hsi : sqInd (eDepthExec (m * m) p) = 1 := by
        unfold sqInd sqExp natMin; rw [hcb, Nat.sub_zero, h2, Nat.mul_div_cancel_left _ (by norm_num), Nat.sub_eq_zero_of_le hvm1, Nat.sub_zero]
      exact ⟨by unfold linExp; rw [hcb, Nat.sub_zero, h2, Nat.mul_mod_right 2 _], hcb, by linarith⟩
    set I := indexedRSC5Of (m * m)
    have hk0 : I.k = 0 := by dsimp only [I, indexedRSC5Of]; exact Finset.sum_eq_zero fun p hp => (hval_ev p hp).1
    have hl0 : I.ell = 0 := by dsimp only [I, indexedRSC5Of]; exact Finset.sum_eq_zero fun p hp => (hval_ev p hp).2.1
    obtain ⟨p0, hp0⟩ := GPFownershipRules.primeSupport_nonempty_of_two_le (by nlinarith : 2 ≤ m * m)
    have hj_pos : 1 ≤ I.j := by
      dsimp only [I, indexedRSC5Of]
      exact (hval_ev p0 hp0).2.2.trans
        (Finset.single_le_sum (f := fun p => sqInd (eDepthExec (m * m) p)) (fun _ _ => Nat.zero_le _) hp0)
    have hj_ne0 : (I.j == 0) = false := beq_eq_false_iff_ne.mpr (by linarith)
    change classify5Tuple I = .SQ_A ∨ classify5Tuple I = .SQ_B ∨ classify5Tuple I = .SQ_SQ
    unfold classify5Tuple
    by_cases hj1 : I.j == 1 <;> by_cases hB1 : I.B == 1 <;> simp [hk0, hl0, hj_ne0, hj1, hB1]

theorem chain2_prefix_count_eq_isqrtExec_sub_one {X : ℕ} (hX : 1 ≤ X) :
    exactSpeciesPrefixCount .SQ_A X + exactSpeciesPrefixCount .SQ_B X + exactSpeciesPrefixCount .SQ_SQ X =
      isqrtExec X - 1 := by
  set F := fun sp => (Finset.Icc 1 X).filter (fun n => exactSpeciesOf n = sp)
  have hd_ab : Disjoint (F .SQ_A) (F .SQ_B) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hd_ab_c : Disjoint (F .SQ_A ∪ F .SQ_B) (F .SQ_SQ) := Finset.disjoint_left.mpr fun n hn12 hn3 => by
    have h3 := (Finset.mem_filter.mp hn3).2
    rcases Finset.mem_union.mp hn12 with h1 | h2 <;> (have := (Finset.mem_filter.mp ‹_›).2; rw [h3] at this; cases this)
  have hunion : F .SQ_A ∪ F .SQ_B ∪ F .SQ_SQ = (Finset.Icc 2 (isqrtExec X)).image (fun m => m * m) := by
    ext n; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    have hfwd : ∀ hn : 1 ≤ n ∧ n ≤ X,
        (exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .SQ_B ∨ exactSpeciesOf n = .SQ_SQ) →
        ∃ m, (2 ≤ m ∧ m ≤ isqrtExec X) ∧ m * m = n := fun hn hch => by
      obtain ⟨m, hm2, rfl⟩ := (chain2_iff_square hn.1).mp hch
      exact ⟨m, ⟨hm2, irootExec_two_eq_isqrtExec X ▸ (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr (by simpa [sq] using hn.2)⟩, rfl⟩
    constructor
    · rintro ((⟨hn, h1⟩ | ⟨hn, h2⟩) | ⟨hn, h3⟩)
      · exact hfwd hn (Or.inl h1)
      · exact hfwd hn (Or.inr (Or.inl h2))
      · exact hfwd hn (Or.inr (Or.inr h3))
    · rintro ⟨m, ⟨hm2, hm_le⟩, rfl⟩
      have hm_sq : m * m ≤ X := (Nat.mul_le_mul hm_le hm_le).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).1
      have h1_le : 1 ≤ m * m := by nlinarith
      rcases (chain2_iff_square h1_le).mpr ⟨m, hm2, rfl⟩ with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨⟨h1_le, hm_sq⟩, h1⟩)
      · exact Or.inl (Or.inr ⟨⟨h1_le, hm_sq⟩, h2⟩)
      · exact Or.inr ⟨⟨h1_le, hm_sq⟩, h3⟩
  unfold exactSpeciesPrefixCount
  rw [← Finset.card_union_of_disjoint hd_ab, ← Finset.card_union_of_disjoint hd_ab_c, hunion,
    Finset.card_image_of_injective _ (fun a b hab => Nat.mul_self_inj.mp hab), Nat.card_Icc]
  have hisqrt1 : 1 ≤ isqrtExec X := irootExec_two_eq_isqrtExec X ▸
    (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr (by simpa using hX)
  exact Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hisqrt1; linarith)

private theorem single_prime_power_species_iff {n : ℕ} :
    (exactSpeciesOf n = .P_A ↔ ∃ p, Nat.Prime p ∧ n = p ^ 1) ∧
    (exactSpeciesOf n = .SQ_A ↔ ∃ p, Nat.Prime p ∧ n = p ^ 2) ∧
    (exactSpeciesOf n = .C_A ↔ ∃ p, Nat.Prime p ∧ n = p ^ 3) ∧
    (exactSpeciesOf n = .SQ_A_C_A ↔ ∃ p, Nat.Prime p ∧ n = p ^ 5) := by
  have hcard1_pow : ∀ {m e : ℕ}, 2 ≤ m → (primeSupportFinset m).card = 1 → bigOmega m = e → ∃ p, Nat.Prime p ∧ m = p ^ e := by
    intro m e hm2 hc1 hom
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hp_pr := ((mem_primeSupportFinset_iff (by linarith)).mp (hp ▸ Finset.mem_singleton_self p)).1
    have hprod := CompositeKnowledgeRules.prod_primePower_eq_self (by linarith : 1 ≤ m)
    change (∏ q ∈ primeSupportFinset m, q ^ eDepthExec m q) = m at hprod; rw [hp, Finset.prod_singleton] at hprod
    have hve : eDepthExec m p = e := by rw [bigOmega_eq_sum, hp, Finset.sum_singleton] at hom; exact hom
    exact ⟨p, hp_pr, by rw [← hprod, hve]⟩
  have hpow_rsc : ∀ {p : ℕ}, Nat.Prime p →
      exactSpeciesOf (p ^ 1) = .P_A ∧ exactSpeciesOf (p ^ 2) = .SQ_A ∧
      exactSpeciesOf (p ^ 3) = .C_A ∧ exactSpeciesOf (p ^ 5) = .SQ_A_C_A := fun {p} hp => by
    have hs1 := primeSupport_pow_prime hp (by norm_num : 1 ≤ 1)
    have hs2 := primeSupport_pow_prime hp (by norm_num : 1 ≤ 2)
    have hs3 := primeSupport_pow_prime hp (by norm_num : 1 ≤ 3)
    have hs5 := primeSupport_pow_prime hp (by norm_num : 1 ≤ 5)
    have hv1 := eDepthExec_pow_prime (e := 1) hp hp; rw [ite_eq_left rfl] at hv1
    have hv2 := eDepthExec_pow_prime (e := 2) hp hp; rw [ite_eq_left rfl] at hv2
    have hv3 := eDepthExec_pow_prime (e := 3) hp hp; rw [ite_eq_left rfl] at hv3
    have hv5 := eDepthExec_pow_prime (e := 5) hp hp; rw [ite_eq_left rfl] at hv5
    exact ⟨by unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hs1]; simp only [Finset.sum_singleton, hv1]; rfl,
           by unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hs2]; simp only [Finset.sum_singleton, hv2]; rfl,
           by unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hs3]; simp only [Finset.sum_singleton, hv3]; rfl,
           by unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hs5]; simp only [Finset.sum_singleton, hv5]; rfl⟩
  have hrev : ∀ sp : ExactSpecies14, sp ∈ ([.P_A, .SQ_A, .C_A, .SQ_A_C_A] : List ExactSpecies14) →
      exactSpeciesOf n = sp → 2 ≤ n ∧ (primeSupportFinset n).card = 1 ∧
      bigOmega n = (match sp with | .P_A => 1 | .SQ_A => 2 | .C_A => 3 | _ => 5) := by
    intro sp hmem hsp
    have hn2 : 2 ≤ n := by by_contra hlt; rw [exactSpecies_le_one_eq_UNIT (by linarith)] at hsp; subst hsp; simp at hmem
    have hom_c := indexedRSC5_omega_and_bigOmega_conservation (by linarith : 1 ≤ n)
    set I := indexedRSC5Of n
    change classify5Tuple I = sp at hsp
    unfold classify5Tuple at hsp
    by_cases h0 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
    · rw [ite_eq_left h0] at hsp; subst hsp; simp at hmem
    · rw [ite_eq_right h0] at hsp
      by_cases hjl : (I.j == 0 && I.ell == 0) = true
      · rw [ite_eq_left hjl] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hjl
        by_cases hk1 : (I.k == 1) = true
        · rw [ite_eq_left hk1] at hsp; subst hsp
          have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hjl.1 ▸ hom_c.1)
          exact ⟨hn2, by have := hom_c.2.2.2.2.2.1; rw [beq_iff_eq.mp hk1, hjl.1, hjl.2, hs0, smallOmega_eq_card] at this; exact this.symm,
                 by have := hom_c.2.2.2.2.2.2; rw [beq_iff_eq.mp hk1, GPFownershipRules.B_eq_zero_of_j_eq_zero hjl.1, hjl.2] at this; exact this.symm⟩
        · rw [ite_eq_right hk1] at hsp; subst hsp; simp at hmem
      · rw [ite_eq_right hjl] at hsp
        by_cases hkl : (I.k == 0 && I.ell == 0) = true
        · rw [ite_eq_left hkl] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hkl
          by_cases hj1 : (I.j == 1) = true
          · rw [ite_eq_left hj1] at hsp
            by_cases hB1 : (I.B == 1) = true
            · rw [ite_eq_left hB1] at hsp; subst hsp
              have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hkl.2 ▸ hom_c.2.1)
              exact ⟨hn2, by have := hom_c.2.2.2.2.2.1; rw [hkl.1, beq_iff_eq.mp hj1, hkl.2, hs0, smallOmega_eq_card] at this; exact this.symm,
                     by have := hom_c.2.2.2.2.2.2; rw [hkl.1, beq_iff_eq.mp hB1, hkl.2] at this; exact this.symm⟩
            · rw [ite_eq_right hB1] at hsp; subst hsp; simp at hmem
          · rw [ite_eq_right hj1] at hsp; subst hsp; simp at hmem
        · rw [ite_eq_right hkl] at hsp
          by_cases hkj0 : (I.k == 0 && I.j0 == 0) = true
          · rw [ite_eq_left hkj0] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hkj0
            by_cases hl1 : (I.ell == 1) = true
            · rw [ite_eq_left hl1] at hsp
              have hc1 : (primeSupportFinset n).card = 1 := by
                have := hom_c.2.2.2.2.1; rw [hkj0.1, hkj0.2, beq_iff_eq.mp hl1, smallOmega_eq_card] at this; exact this.symm
              by_cases hs0 : (I.s == 0) = true
              · rw [ite_eq_left hs0] at hsp; subst hsp
                have hj0 : I.j = 0 := by have := hom_c.2.2.1; rw [hkj0.2, beq_iff_eq.mp hs0, Nat.sub_zero] at this; exact this.symm
                exact ⟨hn2, hc1, by have := hom_c.2.2.2.2.2.2; rw [hkj0.1, GPFownershipRules.B_eq_zero_of_j_eq_zero hj0, beq_iff_eq.mp hl1] at this; exact this.symm⟩
              · rw [ite_eq_right hs0] at hsp
                by_cases hB1 : (I.B == 1) = true
                · rw [ite_eq_left hB1] at hsp; subst hsp
                  exact ⟨hn2, hc1, by have := hom_c.2.2.2.2.2.2; rw [hkj0.1, beq_iff_eq.mp hB1, beq_iff_eq.mp hl1] at this; exact this.symm⟩
                · rw [ite_eq_right hB1] at hsp; subst hsp; simp at hmem
            · rw [ite_eq_right hl1] at hsp; subst hsp; simp at hmem
          · rw [ite_eq_right hkj0] at hsp
            by_cases hl0 : I.ell == 0 <;> by_cases hj0 : I.j0 == 0 <;> by_cases hk0 : I.k == 0 <;>
              simp only [hl0, hj0, hk0, ↓reduceIte] at hsp <;> subst hsp <;> simp at hmem
  exact ⟨⟨fun h => by obtain ⟨h2, hc, ho⟩ := hrev .P_A (by simp) h; exact hcard1_pow h2 hc ho,
          by rintro ⟨p, hp, rfl⟩; exact (hpow_rsc hp).1⟩,
         ⟨fun h => by obtain ⟨h2, hc, ho⟩ := hrev .SQ_A (by simp) h; exact hcard1_pow h2 hc ho,
          by rintro ⟨p, hp, rfl⟩; exact (hpow_rsc hp).2.1⟩,
         ⟨fun h => by obtain ⟨h2, hc, ho⟩ := hrev .C_A (by simp) h; exact hcard1_pow h2 hc ho,
          by rintro ⟨p, hp, rfl⟩; exact (hpow_rsc hp).2.2.1⟩,
         ⟨fun h => by obtain ⟨h2, hc, ho⟩ := hrev .SQ_A_C_A (by simp) h; exact hcard1_pow h2 hc ho,
          by rintro ⟨p, hp, rfl⟩; exact (hpow_rsc hp).2.2.2⟩⟩

theorem sqa_prefix_count_eq_primes_le_isqrtExec (X : ℕ) :
    exactSpeciesPrefixCount .SQ_A X =
      ((Finset.Icc 2 (isqrtExec X)).filter Nat.Prime).card := by
  have heq : (Finset.Icc 1 X).filter (fun n => exactSpeciesOf n = .SQ_A) =
      (((Finset.Icc 2 (isqrtExec X)).filter Nat.Prime).image (fun p => p ^ 2)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hnX⟩, hsp⟩
      obtain ⟨p, hp, rfl⟩ := single_prime_power_species_iff.2.1.mp hsp
      exact ⟨p, ⟨⟨hp.two_le, irootExec_two_eq_isqrtExec X ▸ (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr hnX⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨⟨hp2, hp_le⟩, hp⟩, rfl⟩
      have hsq_pos : 1 ≤ p ^ 2 := pow_pos hp.pos 2
      have hp_sq : p ^ 2 ≤ isqrtExec X * isqrtExec X := by simpa [sq] using Nat.mul_le_mul hp_le hp_le
      exact ⟨⟨hsq_pos, hp_sq.trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).1⟩,
             single_prime_power_species_iff.2.1.mpr ⟨p, hp, rfl⟩⟩
  unfold exactSpeciesPrefixCount
  rw [heq, Finset.card_image_of_injective _ fun a b hab => Nat.mul_self_inj.mp (by simpa [sq] using hab)]

private theorem pow_inj_of_pos {e : ℕ} (he : 1 ≤ e) : Function.Injective (fun p : ℕ => p ^ e) := fun a b hab => by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (Nat.pow_lt_pow_left hlt (by linarith)).ne
  · rfl
  · exact absurd hab.symm (Nat.pow_lt_pow_left hgt (by linarith)).ne

private theorem odd_species_power_count_eq {X e : ℕ} {sp : ExactSpecies14}
    (hiff : ∀ n, exactSpeciesOf n = sp ↔ ∃ p, Nat.Prime p ∧ n = p ^ e) (he : 1 ≤ e) :
    oddSpeciesPrefixCount sp X = piOddExec (GPFownershipRules.irootExec X e) := by
  have heq : (Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ exactSpeciesOf n = sp) =
      (((Finset.Icc 3 (GPFownershipRules.irootExec X e)).filter Nat.Prime).image (fun p => p ^ e)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hiff]
    constructor
    · rintro ⟨⟨_, hnX⟩, hodd, p, hp, rfl⟩
      have hp_ne2 : p ≠ 2 := fun h2 => by
        subst h2; have hd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by linarith)
        have := Nat.mod_eq_zero_of_dvd hd; linarith
      exact ⟨p, ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le hp_ne2.symm),
                  (GPFownershipRules.le_irootExec_iff he).mpr hnX⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨⟨hp3, hp_le⟩, hp⟩, rfl⟩
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith)
      have hpow_odd : (p ^ e) % 2 = 1 := by
        clear * - hp_odd
        induction e with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
      exact ⟨⟨hp3.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by linarith) he)),
              (GPFownershipRules.le_irootExec_iff he).mp hp_le⟩, hpow_odd, p, hp, rfl⟩
  unfold oddSpeciesPrefixCount piOddExec
  rw [heq, Finset.card_image_of_injective _ (pow_inj_of_pos he)]

/-- **Page 14 §§1–2: Mod-6 Wheel Cap, Single-Source Root Formulas & Exact Closed `SQ/SQ` Odd Identity (`60 - 29 - 6 = 25` at `15,013`):** -/
theorem odd_species_root_and_closed_sqsq_identities {X : ℕ} (hX : 3 ≤ X) :
    piOddExec X ≤ wheel6OddPrimeCap X ∧
    oddSpeciesPrefixCount .P_A X = piOddExec X ∧
    oddSpeciesPrefixCount .SQ_A X = piOddExec (GPFownershipRules.irootExec X 2) ∧
    oddSpeciesPrefixCount .C_A X = piOddExec (GPFownershipRules.irootExec X 3) ∧
    oddSpeciesPrefixCount .SQ_A_C_A X = piOddExec (GPFownershipRules.irootExec X 5) ∧
    oddSpeciesPrefixCount .SQ_A X + oddSpeciesPrefixCount .SQ_B X + oddSpeciesPrefixCount .SQ_SQ X =
      (isqrtExec X - 1) / 2 := by
  have hwheel : piOddExec X ≤ wheel6OddPrimeCap X := by
    set P := (Finset.Icc 3 X).filter Nat.Prime
    set P3 := P.filter (· = 3); set P1 := P.filter (fun p => p % 6 = 1); set P5 := P.filter (fun p => p % 6 = 5)
    have hsub : P ⊆ P3 ∪ P1 ∪ P5 := fun p hp => by
      obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3, _⟩ := Finset.mem_Icc.mp hp_icc
      have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by linarith)
      have hdm := Nat.div_add_mod p 6; have hlt6 : p % 6 < 6 := Nat.mod_lt p (by norm_num)
      have hrem_odd : (p % 6) % 2 = 1 := by
        have hm2 := congrArg (· % 2) hdm
        rw [show 6 * (p / 6) + p % 6 = p % 6 + (3 * (p / 6)) * 2 by ring, Nat.add_mul_mod_self_right, hp_odd] at hm2
        exact hm2
      interval_cases hr : p % 6
      · norm_num at hrem_odd
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hr⟩))
      · norm_num at hrem_odd
      · have hd3 : 3 ∣ p := ⟨2 * (p / 6) + 1, by linarith⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hp, ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_pr).mp hd3).symm⟩))
      · norm_num at hrem_odd
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hr⟩)
    have hc3 : P3.card ≤ 1 := (Finset.card_le_card (show P3 ⊆ {3} from fun p hp =>
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2)).trans (by simp)
    have hc1 : P1.card ≤ (X - 1) / 6 := by
      have hinj : Set.InjOn (fun p => (p - 1) / 6) (↑P1 : Set ℕ) := fun a ha b hb hab => by
        obtain ⟨haP, ha1⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbP, hb1⟩ := Finset.mem_filter.mp hb
        have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haP).1).1
        have hb3 : 3 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbP).1).1
        have hda := Nat.div_add_mod a 6; have hdb := Nat.div_add_mod b 6
        have hqa : (a - 1) / 6 = a / 6 := by
          rw [show a - 1 = 6 * (a / 6) by linarith [Nat.sub_add_cancel (show 1 ≤ a by linarith)],
            Nat.mul_div_cancel_left _ (by norm_num)]
        have hqb : (b - 1) / 6 = b / 6 := by
          rw [show b - 1 = 6 * (b / 6) by linarith [Nat.sub_add_cancel (show 1 ≤ b by linarith)],
            Nat.mul_div_cancel_left _ (by norm_num)]
        linarith
      have himg : P1.image (fun p => (p - 1) / 6) ⊆ Finset.Icc 1 ((X - 1) / 6) := fun k hk => by
        obtain ⟨p, hp1, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hpP, hmod1⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hpP
        obtain ⟨_, hpX⟩ := Finset.mem_Icc.mp hp_icc
        have hp_ge7 : 7 ≤ p := by by_contra hlt7; interval_cases p <;> norm_num at hmod1
        exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by norm_num)).mpr
          (by linarith [Nat.sub_add_cancel (show 1 ≤ p by linarith)]),
          Nat.div_le_div_right (Nat.sub_le_sub_right hpX 1)⟩
      calc P1.card = (P1.image _).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ((X - 1) / 6)).card := Finset.card_le_card himg
        _ = (X - 1) / 6 := by simp [Nat.card_Icc]
    have hc5 : P5.card ≤ (X + 1) / 6 := by
      have hinj : Set.InjOn (fun p => (p + 1) / 6) (↑P5 : Set ℕ) := fun a ha b hb hab => by
        have ha5 := (Finset.mem_filter.mp ha).2; have hb5 := (Finset.mem_filter.mp hb).2
        have hda := Nat.div_add_mod a 6; have hdb := Nat.div_add_mod b 6
        have hqa : (a + 1) / 6 = a / 6 + 1 := by rw [show a + 1 = 6 * (a / 6 + 1) by linarith, Nat.mul_div_cancel_left _ (by norm_num)]
        have hqb : (b + 1) / 6 = b / 6 + 1 := by rw [show b + 1 = 6 * (b / 6 + 1) by linarith, Nat.mul_div_cancel_left _ (by norm_num)]
        linarith
      have himg : P5.image (fun p => (p + 1) / 6) ⊆ Finset.Icc 1 ((X + 1) / 6) := fun k hk => by
        obtain ⟨p, hp5, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hpP, hmod5⟩ := Finset.mem_filter.mp hp5
        obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hpP
        obtain ⟨_, hpX⟩ := Finset.mem_Icc.mp hp_icc
        have hp_ge5 : 5 ≤ p := by by_contra hlt5; interval_cases p <;> norm_num at hmod5
        exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith),
          Nat.div_le_div_right (Nat.add_le_add_right hpX 1)⟩
      calc P5.card = (P5.image _).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ((X + 1) / 6)).card := Finset.card_le_card himg
        _ = (X + 1) / 6 := by simp [Nat.card_Icc]
    unfold piOddExec wheel6OddPrimeCap
    calc P.card ≤ (P3 ∪ P1 ∪ P5).card := Finset.card_le_card hsub
      _ ≤ (P3 ∪ P1).card + P5.card := Finset.card_union_le _ _
      _ ≤ P3.card + P1.card + P5.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + (X + 1) / 6 + (X - 1) / 6 := by linarith
  have hiroot1 : GPFownershipRules.irootExec X 1 = X :=
    le_antisymm (by have := (GPFownershipRules.irootExec_spec (X := X) le_rfl).1; simpa using this)
      ((GPFownershipRules.le_irootExec_iff le_rfl).mpr (by simp))
  have hodd_ch2 : oddSpeciesPrefixCount .SQ_A X + oddSpeciesPrefixCount .SQ_B X + oddSpeciesPrefixCount .SQ_SQ X =
      (isqrtExec X - 1) / 2 := by
    set G := fun sp => (Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ exactSpeciesOf n = sp)
    have hd_ab : Disjoint (G .SQ_A) (G .SQ_B) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; cases h2.2
    have hd_ab_c : Disjoint (G .SQ_A ∪ G .SQ_B) (G .SQ_SQ) := Finset.disjoint_left.mpr fun n hn12 hn3 => by
      have h3 := (Finset.mem_filter.mp hn3).2.2
      rcases Finset.mem_union.mp hn12 with h1 | h2
      · have h1' := (Finset.mem_filter.mp h1).2.2; rw [h3] at h1'; cases h1'
      · have h2' := (Finset.mem_filter.mp h2).2.2; rw [h3] at h2'; cases h2'
    set K := (isqrtExec X - 1) / 2
    have hisqrt1 : 1 ≤ isqrtExec X := irootExec_two_eq_isqrtExec X ▸
      (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr (by linarith)
    have hfwd_odd : ∀ {n : ℕ}, 3 ≤ n ∧ n ≤ X → n % 2 = 1 →
        (exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .SQ_B ∨ exactSpeciesOf n = .SQ_SQ) →
        ∃ k, (1 ≤ k ∧ k ≤ K) ∧ (2 * k + 1) * (2 * k + 1) = n := fun {n} hn hodd hch => by
      obtain ⟨m, hm2, rfl⟩ := (chain2_iff_square (by linarith)).mp hch
      have hm_odd : m % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · rw [Nat.mul_mod, hm0] at hodd; norm_num at hodd
        · exact hm1
      have hm_le : m ≤ isqrtExec X := irootExec_two_eq_isqrtExec X ▸
        (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr (by simpa [sq] using hn.2)
      have hdm := Nat.div_add_mod m 2; rw [hm_odd] at hdm
      exact ⟨m / 2, ⟨by linarith, (Nat.le_div_iff_mul_le (by norm_num)).mpr
        (by linarith [Nat.sub_add_cancel hisqrt1])⟩, by nlinarith⟩
    have hunion : G .SQ_A ∪ G .SQ_B ∪ G .SQ_SQ = (Finset.Icc 1 K).image (fun k => (2 * k + 1) * (2 * k + 1)) := by
      ext n; simp only [G, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ((⟨hn, ho, h1⟩ | ⟨hn, ho, h2⟩) | ⟨hn, ho, h3⟩)
        · exact hfwd_odd hn ho (Or.inl h1)
        · exact hfwd_odd hn ho (Or.inr (Or.inl h2))
        · exact hfwd_odd hn ho (Or.inr (Or.inr h3))
      · rintro ⟨k, ⟨hk1, hkK⟩, rfl⟩
        have h2K : 2 * K ≤ isqrtExec X - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self (isqrtExec X - 1) 2
        have h2k_le : 2 * k + 1 ≤ isqrtExec X := by
          have := Nat.sub_add_cancel hisqrt1; linarith
        have hsq_le : (2 * k + 1) * (2 * k + 1) ≤ X :=
          (Nat.mul_le_mul h2k_le h2k_le).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).1
        have hodd_sq : ((2 * k + 1) * (2 * k + 1)) % 2 = 1 := by rw [Nat.mul_mod, Nat.mul_add_mod]
        have h3_le : 3 ≤ (2 * k + 1) * (2 * k + 1) := by nlinarith
        rcases (chain2_iff_square (by linarith)).mpr ⟨2 * k + 1, by linarith, rfl⟩ with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨⟨h3_le, hsq_le⟩, hodd_sq, h1⟩)
        · exact Or.inl (Or.inr ⟨⟨h3_le, hsq_le⟩, hodd_sq, h2⟩)
        · exact Or.inr ⟨⟨h3_le, hsq_le⟩, hodd_sq, h3⟩
    unfold oddSpeciesPrefixCount
    rw [← Finset.card_union_of_disjoint hd_ab, ← Finset.card_union_of_disjoint hd_ab_c, hunion,
      Finset.card_image_of_injective _ (fun a b hab => by have := Nat.mul_self_inj.mp hab; linarith)]
    simp [Nat.card_Icc]
  exact ⟨hwheel, by rw [odd_species_power_count_eq (fun _ => single_prime_power_species_iff.1) le_rfl, hiroot1],
         odd_species_power_count_eq (fun _ => single_prime_power_species_iff.2.1) (by norm_num),
         odd_species_power_count_eq (fun _ => single_prime_power_species_iff.2.2.1) (by norm_num),
         odd_species_power_count_eq (fun _ => single_prime_power_species_iff.2.2.2) (by norm_num), hodd_ch2⟩

/-- **Page 14 §3 & `2026-10-11` §7.2: Disjoint GPF-Stage `PureP(2)` Sum & Cutoff-Bounded Semiprime Count `|S(H, K)|`:** -/
theorem odd_pureP2_disjoint_gpf_sum (X : ℕ) :
    (((Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ IsPurePk 2 n)).card) =
      ∑ p₁ ∈ (Finset.Icc 3 (isqrtExec X)).filter Nat.Prime,
        (piOddExec (X / p₁) - piOddExec p₁) := by
  set S_src := (Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ IsPurePk 2 n)
  set P_lo := (Finset.Icc 3 (isqrtExec X)).filter Nat.Prime
  have hin_Plo : ∀ n ∈ S_src, n.minFac ∈ P_lo := fun n hn => by
    obtain ⟨hn_icc, hodd, hpk⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn3, hnX⟩ := Finset.mem_Icc.mp hn_icc
    obtain ⟨p, q, hp, hq, hlt, rfl⟩ := (isPurePk_two_iff (by linarith)).mp hpk
    rw [(GPFownershipRules.minFac_and_gpfOf_semiprime hp hq hlt.le).1]
    have hp_ne2 : p ≠ 2 := fun h2 => by subst h2; norm_num at hodd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le hp_ne2.symm),
      irootExec_two_eq_isqrtExec X ▸ (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr
        (by simpa [sq] using (Nat.mul_le_mul_left p hlt.le).trans hnX)⟩, hp⟩
  rw [Finset.card_eq_sum_card_fiberwise fun n hn => Finset.mem_coe.mpr (hin_Plo n hn)]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  obtain ⟨hp1_icc, hp1_pr⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp1_3, hp1_sq⟩ := Finset.mem_Icc.mp hp1_icc
  have hp1_odd : p₁ % 2 = 1 := hp1_pr.eq_two_or_odd.resolve_left (by linarith)
  set Q_hi := (Finset.Icc 3 (X / p₁)).filter Nat.Prime
  set Q_lo := (Finset.Icc 3 p₁).filter Nat.Prime
  have hsub_Q : Q_lo ⊆ Q_hi := fun q hq => by
    obtain ⟨hq_icc, hq_pr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq3, hqp1⟩ := Finset.mem_Icc.mp hq_icc
    have hp1_le_div : p₁ ≤ X / p₁ := (Nat.le_div_iff_mul_le (by linarith)).mpr
      ((Nat.mul_le_mul hp1_sq hp1_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hqp1.trans hp1_le_div⟩, hq_pr⟩
  have hfib : S_src.filter (fun n => n.minFac = p₁) = (Q_hi \ Q_lo).image (fun q => p₁ * q) := by
    ext n; simp only [S_src, Q_hi, Q_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hn3, hnX⟩, _, hpk⟩, hmin⟩
      obtain ⟨p, q, hp, hq, hlt, rfl⟩ := (isPurePk_two_iff (by linarith)).mp hpk
      obtain rfl : p = p₁ := (GPFownershipRules.minFac_and_gpfOf_semiprime hp hq hlt.le).1.symm.trans hmin
      exact ⟨q, ⟨⟨⟨hp1_3.trans hlt.le, (Nat.le_div_iff_mul_le (by linarith)).mpr (by rw [mul_comm]; exact hnX)⟩, hq⟩,
                 fun hbad => absurd hlt (not_lt_of_ge hbad.1.2)⟩, rfl⟩
    · rintro ⟨q, ⟨⟨⟨hq3, hq_div⟩, hq_pr⟩, hnot_lo⟩, rfl⟩
      have hlt : p₁ < q := Nat.lt_of_not_ge fun hle => hnot_lo ⟨⟨hq3, hle⟩, hq_pr⟩
      have hq_odd : q % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left (by linarith)
      have hprod_le : p₁ * q ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by linarith)).mp hq_div
      exact ⟨⟨⟨by nlinarith, hprod_le⟩, by rw [Nat.mul_mod, hp1_odd, hq_odd],
              (isPurePk_two_iff (by nlinarith)).mpr ⟨p₁, q, hp1_pr, hq_pr, hlt, rfl⟩⟩,
             (GPFownershipRules.minFac_and_gpfOf_semiprime hp1_pr hq_pr hlt.le).1⟩
  rw [hfib, Finset.card_image_of_injective _ (fun _ _ hxy => mul_left_cancel₀ hp1_pr.ne_zero hxy),
    Finset.card_sdiff_of_subset hsub_Q]; rfl

theorem cutoff_bounded_semiprime_and_lpf_rail_counts {H K p : ℕ}
    (hH : 2 ≤ H) (hp : Nat.Prime p) :
    let piAll := fun y => ((Finset.Icc 2 y).filter Nat.Prime).card
    let A_HK := ((Finset.Icc (K + 1) (isqrtExec H)).filter Nat.Prime)
    let P_lt_p := ((Finset.Ico 2 p).filter Nat.Prime).prod id
    (((Finset.Icc 2 H).filter (fun n => bigOmega n = 2 ∧ K < n.minFac)).card) =
      (∑ a ∈ A_HK, (piAll (H / a) - piAll a + 1)) ∧
    (((Finset.Icc 2 H).filter (fun n => LPFownershipRules.lpfOf n = p)).card) =
      (if p ≤ H then 1 else 0) +
      ((Finset.Icc p (H / p)).filter (fun m => Nat.Coprime m P_lt_p)).card := by
  have _ := hH; dsimp only
  set piAll := fun y => ((Finset.Icc 2 y).filter Nat.Prime).card
  set A_HK := (Finset.Icc (K + 1) (isqrtExec H)).filter Nat.Prime
  set P_lt_p := ((Finset.Ico 2 p).filter Nat.Prime).prod id
  have hpart1 : (((Finset.Icc 2 H).filter (fun n => bigOmega n = 2 ∧ K < n.minFac)).card) =
      ∑ a ∈ A_HK, (piAll (H / a) - piAll a + 1) := by
    set S_hk := (Finset.Icc 2 H).filter (fun n => bigOmega n = 2 ∧ K < n.minFac)
    have hin_A : ∀ n ∈ S_hk, n.minFac ∈ A_HK := fun n hn => by
      obtain ⟨hn_icc, hom2, hK⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn_icc
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := (bigOmega_two_factor_unique hn2).mp hom2
      rw [(GPFownershipRules.minFac_and_gpfOf_semiprime hu hv huv).1] at hK ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hK,
        irootExec_two_eq_isqrtExec H ▸ (GPFownershipRules.le_irootExec_iff (by norm_num)).mpr
          (by simpa [sq] using (Nat.mul_le_mul_left u huv).trans hnH)⟩, hu⟩
    rw [Finset.card_eq_sum_card_fiberwise fun n hn => Finset.mem_coe.mpr (hin_A n hn)]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha_icc, ha_pr⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, ha_sq⟩ := Finset.mem_Icc.mp ha_icc
    have ha_le_div : a ≤ H / a := (Nat.le_div_iff_mul_le ha_pr.pos).mpr
      ((Nat.mul_le_mul ha_sq ha_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec H).1)
    set Q_hi := (Finset.Icc 2 (H / a)).filter Nat.Prime; set Q_lo := (Finset.Icc 2 a).filter Nat.Prime
    have hsub_Q : Q_lo ⊆ Q_hi := fun q hq => by
      obtain ⟨hq_icc, hq_pr⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq2, hqa⟩ := Finset.mem_Icc.mp hq_icc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hqa.trans ha_le_div⟩, hq_pr⟩
    have hfib : S_hk.filter (fun n => n.minFac = a) = (insert a (Q_hi \ Q_lo)).image (fun q => a * q) := by
      ext n; simp only [S_hk, Q_hi, Q_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image]
      have haK : K < a := Nat.lt_of_succ_le (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨hn2, hnH⟩, hom2, _⟩, hmin⟩
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := (bigOmega_two_factor_unique hn2).mp hom2
        obtain rfl : u = a := (GPFownershipRules.minFac_and_gpfOf_semiprime hu hv huv).1.symm.trans hmin
        exact (eq_or_lt_of_le huv).elim (fun h => ⟨u, Or.inl rfl, by rw [h]⟩) fun hlt =>
          ⟨v, Or.inr ⟨⟨⟨hv.two_le, (Nat.le_div_iff_mul_le ha_pr.pos).mpr (by rw [mul_comm]; exact hnH)⟩, hv⟩,
                      fun hbad => absurd hlt (not_lt_of_ge hbad.1.2)⟩, rfl⟩
      · rintro ⟨q, hqa | ⟨⟨⟨hq2, hq_div⟩, hq_pr⟩, hnot_lo⟩, rfl⟩
        · rw [hqa]
          have haa_le : a * a ≤ H := (Nat.mul_le_mul ha_sq ha_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec H).1
          have hmin := (GPFownershipRules.minFac_and_gpfOf_semiprime ha_pr ha_pr le_rfl).1
          exact ⟨⟨⟨by nlinarith [ha_pr.two_le], haa_le⟩,
                  (bigOmega_two_factor_unique (by nlinarith [ha_pr.two_le])).mpr ⟨a, a, ha_pr, ha_pr, le_rfl, rfl⟩,
                  by rw [hmin]; exact haK⟩, hmin⟩
        · have hlt : a < q := Nat.lt_of_not_ge fun hle => hnot_lo ⟨⟨hq2, hle⟩, hq_pr⟩
          have hmin := (GPFownershipRules.minFac_and_gpfOf_semiprime ha_pr hq_pr hlt.le).1
          exact ⟨⟨⟨by nlinarith [ha_pr.two_le], by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha_pr.pos).mp hq_div⟩,
                  (bigOmega_two_factor_unique (by nlinarith [ha_pr.two_le])).mpr ⟨a, q, ha_pr, hq_pr, hlt.le, rfl⟩,
                  by rw [hmin]; exact haK⟩, hmin⟩
    have ha_not : a ∉ Q_hi \ Q_lo := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pr.two_le, le_rfl⟩, ha_pr⟩)
    rw [hfib, Finset.card_image_of_injective _ (fun _ _ hxy => mul_left_cancel₀ ha_pr.ne_zero hxy),
      Finset.card_insert_of_notMem ha_not, Finset.card_sdiff_of_subset hsub_Q]
  refine ⟨hpart1, ?_⟩
  set R_p := (Finset.Icc 2 H).filter (fun n => LPFownershipRules.lpfOf n = p)
  set C_p := (Finset.Icc p (H / p)).filter (fun m => Nat.Coprime m P_lt_p)
  by_cases hpH : p ≤ H
  · rw [ite_eq_left hpH]
    have hp_in : p ∈ R_p := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpH⟩, hp.minFac_eq⟩
    have hera_eq : R_p.erase p = C_p.image (fun m => p * m) := by
      ext n; simp only [R_p, C_p, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨hne, ⟨hn2, hnH⟩, hlpf⟩
        have hmul : p * LPFownershipRules.lpfCofactor n = n := by rw [← hlpf]; exact LPFownershipRules.lpfOf_mul_lpfCofactor n
        have hc : CompositeKnowledgeRules.IsProperComposite n := ⟨hn2, fun hn_pr => hne (by rw [← hlpf]; exact hn_pr.minFac_eq.symm)⟩
        obtain ⟨_, hpm, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc; rw [hlpf] at hpm
        have hcop : Nat.Coprime (LPFownershipRules.lpfCofactor n) P_lt_p := Nat.coprime_prod_right_iff.mpr fun q hq => by
          obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq; have hqp : q < p := (Finset.mem_Ico.mp hq_ico).2
          refine (hq_pr.coprime_iff_not_dvd.mpr fun hqm => ?_).symm
          have hqn : q ∣ n := by rw [← hmul]; exact dvd_mul_of_dvd_right hqm p
          linarith [show p ≤ q from hlpf ▸ Nat.minFac_le_of_dvd hq_pr.two_le hqn]
        exact ⟨LPFownershipRules.lpfCofactor n, ⟨⟨hpm, (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm, hmul]; exact hnH)⟩, hcop⟩, hmul⟩
      · rintro ⟨m, ⟨⟨hpm, hm_div⟩, hcop⟩, rfl⟩
        have hm2 : 2 ≤ m := hp.two_le.trans hpm
        have hm_min : p ≤ m.minFac := by
          by_contra hlt; have hpr_m := Nat.minFac_prime (by linarith : m ≠ 1)
          have hd_prod : m.minFac ∣ P_lt_p := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpr_m.two_le, Nat.lt_of_not_ge hlt⟩, hpr_m⟩)
          exact hpr_m.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd m) hd_prod)
        have hpm2 : 2 ≤ p * m := by nlinarith [hp.two_le, hm2]
        have hlpf_pm : LPFownershipRules.lpfOf (p * m) = p := le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
          (by have hpr := Nat.minFac_prime (by linarith : p * m ≠ 1)
              exact (hpr.dvd_mul.mp (Nat.minFac_dvd (p * m))).elim (fun hdp => le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdp).symm)
                (fun hdm => hm_min.trans (Nat.minFac_le_of_dvd hpr.two_le hdm)))
        exact ⟨by nlinarith [hp.pos], ⟨⟨hpm2, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hm_div⟩, hlpf_pm⟩⟩
    have hcard_era := Finset.card_erase_add_one hp_in
    rw [hera_eq, Finset.card_image_of_injective _ (fun _ _ hxy => mul_left_cancel₀ hp.ne_zero hxy)] at hcard_era; linarith
  · rw [ite_eq_right hpH, zero_add]
    have hemp1 : R_p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
      obtain ⟨hn_icc, hlpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn_icc
      have hpn : p ∣ n := by rw [← hlpf]; exact Nat.minFac_dvd n
      exact hpH ((Nat.le_of_dvd (by linarith) hpn).trans hnH)
    have hemp2 : C_p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm => by
      obtain ⟨hm_icc, _⟩ := Finset.mem_filter.mp hm
      obtain ⟨hpm, hm_div⟩ := Finset.mem_Icc.mp hm_icc
      have := (Nat.le_div_iff_mul_le hp.pos).mp (hpm.trans hm_div); nlinarith [hp.two_le, Nat.lt_of_not_ge hpH]
    rw [hemp1, hemp2]

/-- **`CR-COM-001`–`002` & `2026-10-11` §4.2 Fixed-GPF Squarefree Total (`2^m`, `P-B = 2^m - 1`) & Squarelike Orientation Count (`2(n - 1)`):** -/
theorem gpf_shell_squarefree_and_depth_three_identities {n m : ℕ} (hn1 : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (m + 1), Nat.choose m (k - 1)) = 2 ^ m ∧
    (∑ k ∈ Finset.Icc 2 (m + 1), Nat.choose m (k - 1)) = 2 ^ m - 1 ∧
    gpfSignatureMultinomialCount (n - 1) 2 [1, 1] = 2 * (n - 1) ∧
    gpfDepthAllCount n 4 = Nat.choose (n + 2) 3 := by
  have _ := hn1
  have hsum1 : (∑ k ∈ Finset.Icc 1 (m + 1), Nat.choose m (k - 1)) = 2 ^ m := by
    rw [← Nat.sum_range_choose m]
    refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hk).2, Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]))
      (fun a ha b hb hab => by linarith [Nat.sub_add_cancel (Finset.mem_Icc.mp ha).1, Nat.sub_add_cancel (Finset.mem_Icc.mp hb).1])
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by linarith, by linarith [Finset.mem_range.mp hj]⟩, by simp⟩) (fun _ _ => rfl)
  have hsum2 : (∑ k ∈ Finset.Icc 2 (m + 1), Nat.choose m (k - 1)) = 2 ^ m - 1 := by
    have hins : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨Nat.succ_le_of_lt h, h2⟩),
             by rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, by linarith⟩; exact ⟨by linarith, h2⟩⟩
    rw [hins, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (m + 1)), Nat.sub_self, Nat.choose_zero_right] at hsum1
    exact (Nat.sub_eq_of_eq_add (by linarith : 2 ^ m = (∑ k ∈ Finset.Icc 2 (m + 1), Nat.choose m (k - 1)) + 1)).symm
  exact ⟨hsum1, hsum2, by unfold gpfSignatureMultinomialCount; simp [Nat.choose_one_right, Nat.factorial, mul_comm],
    by unfold gpfDepthAllCount; rw [Nat.add_sub_assoc (by norm_num : 2 ≤ 4) n]⟩

/-- **`BC02R` & `BC17` Exact Fixed-GPF `(k, t)`, Joint `(LPF, GPF, k, t)` & Multiset Pattern Counts (`PrimeEX` §9, `Native Prime Generation` §12):** -/
theorem joint_lpf_gpf_support_depth_and_pattern_counts
    {ℓ g k k_g t : ℕ} (pat mults : List ℕ)
    (hℓ : Nat.Prime ℓ) (hg : Nat.Prime g) (hℓg : ℓ < g)
    (hk_g : 1 ≤ k_g ∧ k_g ≤ t) (hk : 2 ≤ k ∧ k ≤ t)
    (hpat_len : 2 ≤ pat.length) (hpat_pos : ∀ e ∈ pat, 1 ≤ e)
    (hmults_sum : mults.sum = pat.length)
    (hmults_freq : Multiset.ofList mults =
      (Multiset.ofList pat).dedup.map (fun e => (Multiset.ofList pat).count e)) :
    let m_lt := ((Finset.Ico 2 g).filter Nat.Prime).card
    (((Finset.Icc 2 (g ^ t)).filter (fun n =>
        GPFownershipRules.gpfOf n = g ∧
        smallOmega n = k_g ∧ bigOmega n = t)).card) =
      Nat.choose m_lt (k_g - 1) * Nat.choose (t - 1) (k_g - 1) ∧
    (((Finset.Icc 2 (g ^ t)).filter (fun n =>
        LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
        smallOmega n = k ∧ bigOmega n = t)).card) =
      jointLPFGPFSupportDepthCount ℓ g k t ∧
    (((Finset.Icc 2 (g ^ pat.sum)).filter (fun n =>
        LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
        Multiset.ofList ((LPFownershipRules.lpfSignature n).map Prod.snd) =
          Multiset.ofList pat)).card) =
      jointLPFGPFPatternCount ℓ g pat.length mults ∧
    jointLPFGPFPatternCount 3 11 3 [2, 1] = 6 := by
  have _ := hmults_sum; have ht1 : 1 ≤ t := hk_g.1.trans hk_g.2; have ht_sub : (t - 1) + 1 = t := Nat.sub_add_cancel ht1
  have hlpf_gpf_of_supp : ∀ {n : ℕ} (hn2 : 2 ≤ n),
      (GPFownershipRules.gpfOf n = g ↔ g ∈ primeSupportFinset n ∧ ∀ q ∈ primeSupportFinset n, q ≤ g) ∧
      (LPFownershipRules.lpfOf n = ℓ ↔ ℓ ∈ primeSupportFinset n ∧ ∀ q ∈ primeSupportFinset n, ℓ ≤ q) := fun {n} hn2 => by
    have hn1 : 1 ≤ n := by linarith
    refine ⟨⟨fun hg_eq => ⟨hg_eq ▸ GPFownershipRules.gpfOf_mem_primeSupport hn2, fun q hq => hg_eq ▸ GPFownershipRules.mem_primeSupport_le_gpfOf hq⟩,
             fun ⟨hg_in, hall⟩ => le_antisymm (hall _ (GPFownershipRules.gpfOf_mem_primeSupport hn2)) (GPFownershipRules.mem_primeSupport_le_gpfOf hg_in)⟩,
            ⟨fun hℓ_eq => ⟨hℓ_eq ▸ (mem_primeSupportFinset_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩,
              fun q hq => hℓ_eq ▸ Nat.minFac_le_of_dvd (((mem_primeSupportFinset_iff hn1).mp hq).1).two_le (((mem_primeSupportFinset_iff hn1).mp hq).2)⟩,
             fun ⟨hℓ_in, hall⟩ => le_antisymm (Nat.minFac_le_of_dvd hℓ.two_le ((mem_primeSupportFinset_iff hn1).mp hℓ_in).2)
              (hall _ ((mem_primeSupportFinset_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩))⟩⟩
  set P_lt := (Finset.Ico 2 g).filter Nat.Prime; set Pow1 := P_lt.powersetCard (k_g - 1); set Comp1 := posCompositions k_g t
  have hpart1 : (((Finset.Icc 2 (g ^ t)).filter (fun n =>
      GPFownershipRules.gpfOf n = g ∧ smallOmega n = k_g ∧ bigOmega n = t)).card) =
      Nat.choose P_lt.card (k_g - 1) * Nat.choose (t - 1) (k_g - 1) := by
    have hbij : (Finset.Icc 2 (g ^ t)).filter (fun n => GPFownershipRules.gpfOf n = g ∧ smallOmega n = k_g ∧ bigOmega n = t) =
        (Pow1 ×ˢ Comp1).image (fun sc => evalPrimeSig (insert g sc.1) sc.2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨hn2, _⟩, hgpf, hsm, hbg⟩
        obtain ⟨heval, hlen, hsum, hpos⟩ := evalPrimeSig_of_n hn2; obtain ⟨hg_in, hall_le⟩ := (hlpf_gpf_of_supp hn2).1.mp hgpf
        set S_low := (primeSupportFinset n).erase g
        have hS_sub : S_low ⊆ P_lt := fun q hq => by
          obtain ⟨hq_ne, hq_in⟩ := Finset.mem_erase.mp hq; have hq_pr := ((mem_primeSupportFinset_iff (by linarith)).mp hq_in).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_pr.two_le, lt_of_le_of_ne (hall_le q hq_in) hq_ne⟩, hq_pr⟩
        have hS_card : S_low.card = k_g - 1 := by rw [Finset.card_erase_of_mem hg_in]; rw [smallOmega_eq_card] at hsm; exact congrArg (· - 1) hsm
        have hes_in : (LPFownershipRules.lpfSignature n).map Prod.snd ∈ Comp1 := by
          dsimp only [Comp1]; rw [← ht_sub]
          exact ((posCompositions_spec_and_card (t - 1) k_g hk_g.1).1 _).mpr ⟨hlen.trans hsm, hsum.trans (hbg.trans ht_sub.symm), hpos⟩
        exact ⟨(S_low, (LPFownershipRules.lpfSignature n).map Prod.snd), ⟨Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩, hes_in⟩,
          by rw [Finset.insert_erase hg_in, heval]⟩
      · rintro ⟨⟨S_low, es⟩, ⟨hS_pow, hes_comp⟩, rfl⟩
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_pow
        have hg_not : g ∉ S_low := fun hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_sub hm)).1).2.false
        have hins_card : (insert g S_low).card = k_g := by rw [Finset.card_insert_of_notMem hg_not, hS_card]; exact Nat.sub_add_cancel hk_g.1
        have hcomp_spec : es.length = k_g ∧ es.sum = t ∧ ∀ e ∈ es, 1 ≤ e := by
          dsimp only [Comp1] at hes_comp; rw [← ht_sub] at hes_comp
          obtain ⟨h1, h2, h3⟩ := ((posCompositions_spec_and_card (t - 1) k_g hk_g.1).1 es).mp hes_comp; exact ⟨h1, h2.trans ht_sub, h3⟩
        have hins_pr : ∀ q ∈ insert g S_low, Nat.Prime q := fun q hq =>
          (Finset.mem_insert.mp hq).elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hS_sub hm)).2
        obtain ⟨hn2, hsupp, _, hsm, hbg⟩ := evalPrimeSig_roundtrip ⟨g, Finset.mem_insert_self g S_low⟩ hins_pr (hcomp_spec.1.trans hins_card.symm) hcomp_spec.2.2
        have hgpf : GPFownershipRules.gpfOf (evalPrimeSig (insert g S_low) es) = g :=
          (hlpf_gpf_of_supp hn2).1.mpr ⟨by rw [hsupp]; exact Finset.mem_insert_self g S_low, fun q hq =>
            (Finset.mem_insert.mp (by rwa [hsupp] at hq)).elim le_of_eq fun hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_sub hm)).1).2.le⟩
        have hle_gt : evalPrimeSig (insert g S_low) es ≤ g ^ t := by
          have := (GPFownershipRules.gpfOf_mul_transfer_and_dual_depth_envelope hn2 hn2 hn2).2.2; rw [hgpf, hbg, hcomp_spec.2.1] at this; exact this
        exact ⟨⟨hn2, hle_gt⟩, hgpf, hsm.trans hins_card, hbg.trans hcomp_spec.2.1⟩
    have hinj : Set.InjOn (fun sc : Finset ℕ × List ℕ => evalPrimeSig (insert g sc.1) sc.2) (↑(Pow1 ×ˢ Comp1)) := by
      rintro ⟨S1, es1⟩ h1 ⟨S2, es2⟩ h2 heq
      obtain ⟨hS1, hc1⟩ := Finset.mem_product.mp h1; obtain ⟨hS2, hc2⟩ := Finset.mem_product.mp h2
      obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hS1; obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.mp hS2
      have hg1 : g ∉ S1 := fun hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub1 hm)).1).2.false
      have hg2 : g ∉ S2 := fun hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub2 hm)).1).2.false
      have hsp1 := ((posCompositions_spec_and_card (t - 1) k_g hk_g.1).1 es1).mp (by dsimp only [Comp1] at hc1; rwa [← ht_sub] at hc1)
      have hsp2 := ((posCompositions_spec_and_card (t - 1) k_g hk_g.1).1 es2).mp (by dsimp only [Comp1] at hc2; rwa [← ht_sub] at hc2)
      have hr1 := evalPrimeSig_roundtrip ⟨g, Finset.mem_insert_self g S1⟩
        (fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hsub1 hm)).2)
        (hsp1.1.trans (by rw [Finset.card_insert_of_notMem hg1, hcard1, Nat.sub_add_cancel hk_g.1])) hsp1.2.2
      have hr2 := evalPrimeSig_roundtrip ⟨g, Finset.mem_insert_self g S2⟩
        (fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hsub2 hm)).2)
        (hsp2.1.trans (by rw [Finset.card_insert_of_notMem hg2, hcard2, Nat.sub_add_cancel hk_g.1])) hsp2.2.2
      have hsupp_eq : insert g S1 = insert g S2 := hr1.2.1.symm.trans ((congrArg primeSupportFinset heq).trans hr2.2.1)
      exact Prod.ext (by rw [← Finset.erase_insert hg1, hsupp_eq, Finset.erase_insert hg2])
        (hr1.2.2.1.symm.trans ((congrArg (fun x => (LPFownershipRules.lpfSignature x).map Prod.snd) heq).trans hr2.2.2.1))
    have hcomp1_card : Comp1.card = Nat.choose (t - 1) (k_g - 1) := by dsimp only [Comp1]; rw [← ht_sub]; exact (posCompositions_spec_and_card (t - 1) k_g hk_g.1).2
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powersetCard, hcomp1_card]
  set P_int := (Finset.Ioo ℓ g).filter Nat.Prime
  have hjoint_bij : ∀ (d T_cap : ℕ) (E_set : Finset (List ℕ)), 2 ≤ d →
      (∀ es : List ℕ, es ∈ E_set → es.length = d ∧ es.sum ≤ T_cap ∧ ∀ e ∈ es, 1 ≤ e) →
      ((Finset.Icc 2 (g ^ T_cap)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
        (LPFownershipRules.lpfSignature n).map Prod.snd ∈ E_set)).card = Nat.choose P_int.card (d - 2) * E_set.card := by
    intro d T_cap E_set hd2 hE; set PowJ := P_int.powersetCard (d - 2)
    have hbijJ : (Finset.Icc 2 (g ^ T_cap)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
        (LPFownershipRules.lpfSignature n).map Prod.snd ∈ E_set) =
        (PowJ ×ˢ E_set).image (fun sc => evalPrimeSig (insert ℓ (insert g sc.1)) sc.2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨hn2, _⟩, hlpf, hgpf, hesE⟩
        obtain ⟨heval, hlen, _, _⟩ := evalPrimeSig_of_n hn2
        obtain ⟨hg_in, hall_le⟩ := (hlpf_gpf_of_supp hn2).1.mp hgpf; obtain ⟨hℓ_in, hall_ge⟩ := (hlpf_gpf_of_supp hn2).2.mp hlpf
        set S_mid := ((primeSupportFinset n).erase g).erase ℓ
        have hS_sub : S_mid ⊆ P_int := fun q hq => by
          obtain ⟨hq_neℓ, hq_erag⟩ := Finset.mem_erase.mp hq; obtain ⟨hq_neg, hq_in⟩ := Finset.mem_erase.mp hq_erag
          have hq_pr := ((mem_primeSupportFinset_iff (by linarith)).mp hq_in).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne (hall_ge q hq_in) hq_neℓ.symm, lt_of_le_of_ne (hall_le q hq_in) hq_neg⟩, hq_pr⟩
        have hS_card : S_mid.card = d - 2 := by
          have hd_eq : (primeSupportFinset n).card = d := by rw [← smallOmega_eq_card]; exact hlen.symm.trans (hE _ hesE).1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hℓg.ne, hℓ_in⟩), Finset.card_erase_of_mem hg_in, hd_eq]; rfl
        have hins_eq : insert ℓ (insert g S_mid) = primeSupportFinset n := by
          ext q; simp only [S_mid, Finset.mem_insert, Finset.mem_erase]
          exact ⟨by rintro (rfl | rfl | ⟨_, _, hq⟩); exact hℓ_in; exact hg_in; exact hq,
                 fun hq => if h1 : q = ℓ then Or.inl h1 else if h2 : q = g then Or.inr (Or.inl h2) else Or.inr (Or.inr ⟨h1, h2, hq⟩)⟩
        exact ⟨(S_mid, (LPFownershipRules.lpfSignature n).map Prod.snd), ⟨Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩, hesE⟩, by rw [hins_eq, heval]⟩
      · rintro ⟨⟨S_mid, es⟩, ⟨hS_pow, hesE⟩, rfl⟩
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_pow; obtain ⟨hes_len, hes_sum, hes_pos⟩ := hE es hesE
        have hg_not : g ∉ S_mid := fun hm => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hm)).1).2.false
        have hℓ_not : ℓ ∉ insert g S_mid := fun hm =>
          (Finset.mem_insert.mp hm).elim (hℓg.ne ·) fun hm' => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hm')).1).1.ne' rfl
        have hins_card : (insert ℓ (insert g S_mid)).card = d := by
          rw [Finset.card_insert_of_notMem hℓ_not, Finset.card_insert_of_notMem hg_not, hS_card]; linarith [Nat.sub_add_cancel hd2]
        have hins_pr : ∀ q ∈ insert ℓ (insert g S_mid), Nat.Prime q := fun q hq =>
          (Finset.mem_insert.mp hq).elim (· ▸ hℓ) fun h2 => (Finset.mem_insert.mp h2).elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hS_sub hm)).2
        obtain ⟨hn2, hsupp, hsig_eq, _, hbg⟩ := evalPrimeSig_roundtrip ⟨ℓ, Finset.mem_insert_self _ _⟩ hins_pr (hes_len.trans hins_card.symm) hes_pos
        have hgpf : GPFownershipRules.gpfOf (evalPrimeSig (insert ℓ (insert g S_mid)) es) = g :=
          (hlpf_gpf_of_supp hn2).1.mpr ⟨by rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self g S_mid),
            fun q hq => (Finset.mem_insert.mp (by rwa [hsupp] at hq)).elim (fun h => by rw [h]; exact hℓg.le) fun h2 =>
              (Finset.mem_insert.mp h2).elim le_of_eq fun hm => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hm)).1).2.le⟩
        have hlpf : LPFownershipRules.lpfOf (evalPrimeSig (insert ℓ (insert g S_mid)) es) = ℓ :=
          (hlpf_gpf_of_supp hn2).2.mpr ⟨by rw [hsupp]; exact Finset.mem_insert_self _ _,
            fun q hq => (Finset.mem_insert.mp (by rwa [hsupp] at hq)).elim (fun h => le_of_eq h.symm) fun h2 =>
              (Finset.mem_insert.mp h2).elim (fun h => by rw [h]; exact hℓg.le) fun hm => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hm)).1).1.le⟩
        have hle_cap : evalPrimeSig (insert ℓ (insert g S_mid)) es ≤ g ^ T_cap := by
          have := (GPFownershipRules.gpfOf_mul_transfer_and_dual_depth_envelope hn2 hn2 hn2).2.2
          rw [hgpf, hbg] at this; exact this.trans (Nat.pow_le_pow_right hg.pos hes_sum)
        exact ⟨⟨hn2, hle_cap⟩, hlpf, hgpf, by rw [hsig_eq]; exact hesE⟩
    have hinjJ : Set.InjOn (fun sc : Finset ℕ × List ℕ => evalPrimeSig (insert ℓ (insert g sc.1)) sc.2) (↑(PowJ ×ˢ E_set)) := by
      rintro ⟨S1, es1⟩ h1 ⟨S2, es2⟩ h2 heq
      obtain ⟨hS1, he1⟩ := Finset.mem_product.mp h1; obtain ⟨hS2, he2⟩ := Finset.mem_product.mp h2
      obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hS1; obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.mp hS2
      have hg1 : g ∉ S1 := fun hm => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hsub1 hm)).1).2.false
      have hg2 : g ∉ S2 := fun hm => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hsub2 hm)).1).2.false
      have hℓ1 : ℓ ∉ insert g S1 := fun hm => (Finset.mem_insert.mp hm).elim (hℓg.ne ·) fun hm' => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hsub1 hm')).1).1.ne' rfl
      have hℓ2 : ℓ ∉ insert g S2 := fun hm => (Finset.mem_insert.mp hm).elim (hℓg.ne ·) fun hm' => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hsub2 hm')).1).1.ne' rfl
      have hc_ins1 : (insert ℓ (insert g S1)).card = d := by rw [Finset.card_insert_of_notMem hℓ1, Finset.card_insert_of_notMem hg1, hcard1]; linarith [Nat.sub_add_cancel hd2]
      have hc_ins2 : (insert ℓ (insert g S2)).card = d := by rw [Finset.card_insert_of_notMem hℓ2, Finset.card_insert_of_notMem hg2, hcard2]; linarith [Nat.sub_add_cancel hd2]
      have hr1 := evalPrimeSig_roundtrip ⟨ℓ, Finset.mem_insert_self _ _⟩
        (fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ hℓ) fun h2' => (Finset.mem_insert.mp h2').elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hsub1 hm)).2)
        ((hE es1 he1).1.trans hc_ins1.symm) (hE es1 he1).2.2
      have hr2 := evalPrimeSig_roundtrip ⟨ℓ, Finset.mem_insert_self _ _⟩
        (fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ hℓ) fun h2' => (Finset.mem_insert.mp h2').elim (· ▸ hg) fun hm => (Finset.mem_filter.mp (hsub2 hm)).2)
        ((hE es2 he2).1.trans hc_ins2.symm) (hE es2 he2).2.2
      have hsupp_eq : insert ℓ (insert g S1) = insert ℓ (insert g S2) := hr1.2.1.symm.trans ((congrArg primeSupportFinset heq).trans hr2.2.1)
      have hS_eq : S1 = S2 := by
        have : insert g S1 = insert g S2 := by rw [← Finset.erase_insert hℓ1, hsupp_eq, Finset.erase_insert hℓ2]
        rw [← Finset.erase_insert hg1, this, Finset.erase_insert hg2]
      exact Prod.ext hS_eq (hr1.2.2.1.symm.trans ((congrArg (fun x => (LPFownershipRules.lpfSignature x).map Prod.snd) heq).trans hr2.2.2.1))
    rw [hbijJ, Finset.card_image_of_injOn hinjJ, Finset.card_product, Finset.card_powersetCard]
  have hpart2 : (((Finset.Icc 2 (g ^ t)).filter (fun n =>
      LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧ smallOmega n = k ∧ bigOmega n = t)).card) =
      jointLPFGPFSupportDepthCount ℓ g k t := by
    have hfilt_eq : (Finset.Icc 2 (g ^ t)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧ smallOmega n = k ∧ bigOmega n = t) =
        (Finset.Icc 2 (g ^ t)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
          (LPFownershipRules.lpfSignature n).map Prod.snd ∈ posCompositions k t) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hn, hl, hg', hsm, hbg⟩ => ⟨hn, hl, hg', ?_⟩, fun ⟨hn, hl, hg', hmem⟩ => ⟨hn, hl, hg', ?_⟩⟩
      · obtain ⟨_, hlen, hsum, hpos⟩ := evalPrimeSig_of_n hn.1; rw [← ht_sub]
        exact ((posCompositions_spec_and_card (t - 1) k (by linarith)).1 _).mpr ⟨hlen.trans hsm, hsum.trans (hbg.trans ht_sub.symm), hpos⟩
      · obtain ⟨_, hlen, hsum, _⟩ := evalPrimeSig_of_n hn.1; rw [← ht_sub] at hmem
        obtain ⟨hl_eq, hs_eq, _⟩ := ((posCompositions_spec_and_card (t - 1) k (by linarith)).1 _).mp hmem
        exact ⟨hlen.symm.trans hl_eq, hsum.symm.trans (hs_eq.trans ht_sub)⟩
    have hcomp_card : (posCompositions k t).card = Nat.choose (t - 1) (k - 1) := by rw [← ht_sub]; exact (posCompositions_spec_and_card (t - 1) k (by linarith)).2
    rw [hfilt_eq, hjoint_bij k t (posCompositions k t) hk.1 (fun es hes => by
      rw [← ht_sub] at hes; obtain ⟨h1, h2, h3⟩ := ((posCompositions_spec_and_card (t - 1) k (by linarith)).1 es).mp hes
      exact ⟨h1, (h2.trans ht_sub).le, h3⟩), hcomp_card]; rfl
  have hpart3 : (((Finset.Icc 2 (g ^ pat.sum)).filter (fun n =>
      LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
      Multiset.ofList ((LPFownershipRules.lpfSignature n).map Prod.snd) = Multiset.ofList pat)).card) =
      jointLPFGPFPatternCount ℓ g pat.length mults := by
    set M_pat := Multiset.ofList pat; have hM_card : M_pat.card = pat.length := Multiset.coe_card pat
    obtain ⟨hperm_mem, hperm_card⟩ := permFinsetAux_spec_and_card pat.length M_pat hM_card
    have hfilt_eq : (Finset.Icc 2 (g ^ pat.sum)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
        Multiset.ofList ((LPFownershipRules.lpfSignature n).map Prod.snd) = M_pat) =
        (Finset.Icc 2 (g ^ pat.sum)).filter (fun n => LPFownershipRules.lpfOf n = ℓ ∧ GPFownershipRules.gpfOf n = g ∧
          (LPFownershipRules.lpfSignature n).map Prod.snd ∈ permFinsetAux pat.length M_pat) := by
      ext n; simp only [Finset.mem_filter, hperm_mem]
    rw [hfilt_eq, hjoint_bij pat.length pat.sum (permFinsetAux pat.length M_pat) hpat_len (fun es hes => by
      have hm_eq : Multiset.ofList es = Multiset.ofList pat := (hperm_mem es).mp hes
      exact ⟨(show (Multiset.ofList es).card = M_pat.card by exact congrArg Multiset.card hm_eq).trans hM_card,
             (show (Multiset.ofList es).sum = M_pat.sum by exact congrArg Multiset.sum hm_eq).le,
             fun e he => hpat_pos e (Multiset.mem_coe.mp (by rw [← hm_eq]; exact Multiset.mem_coe.mpr he))⟩)]
    unfold jointLPFGPFPatternCount interiorPrimeCount
    have hdenom_eq : (mults.map Nat.factorial).prod = ∏ x ∈ M_pat.toFinset, (M_pat.count x).factorial := by
      calc (mults.map Nat.factorial).prod = ((Multiset.ofList mults).map Nat.factorial).prod := rfl
        _ = ((M_pat.dedup.map (fun e => M_pat.count e)).map Nat.factorial).prod := by rw [hmults_freq]
        _ = (M_pat.toFinset.val.map (fun e => (M_pat.count e).factorial)).prod := by rw [Multiset.map_map]; rfl
        _ = _ := rfl
    rw [hdenom_eq, ← hperm_card, ← mul_assoc, Nat.mul_div_cancel _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)]
  have hpart4 : jointLPFGPFPatternCount 3 11 3 [2, 1] = 6 := by
    have hioo : (Finset.Ioo 3 11).filter Nat.Prime = {5, 7} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨⟨hx1, hx2⟩, hpr⟩; interval_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hpr (by norm_num),
             by rintro (rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩⟩
    unfold jointLPFGPFPatternCount interiorPrimeCount; rw [hioo, Finset.card_pair (by norm_num)]; norm_num [Nat.factorial]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- **Page 5 Exact Odd-Rail Strike Formula (`H_m^{odd}(A, B)` without `ℤ` underflow):** -/
theorem oddRailStrikeCount_eq_card_odd_multiples {m A B : ℕ}
    (hm_odd : m % 2 = 1) (hm1 : 1 ≤ m) (hA1 : 1 ≤ A) (hAB : A ≤ B) :
    oddRailStrikeCount m A B =
      ((Finset.Icc A B).filter (fun x => x % 2 = 1 ∧ m ∣ x)).card := by
  have _ := hAB; set lo := (A + m - 1) / (2 * m); set hi := (B + m) / (2 * m)
  have h2m_pos : 0 < 2 * m := by linarith
  have hbij : (Finset.Icc A B).filter (fun x => x % 2 = 1 ∧ m ∣ x) =
      (Finset.Icc (lo + 1) hi).image (fun k => 2 * m * k - m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨hAx, hxB⟩, hx_odd, u, rfl⟩
      have hu_odd : u % 2 = 1 := (Nat.mod_two_eq_zero_or_one u).resolve_left fun hu0 => by
        rw [Nat.mul_mod, hu0] at hx_odd; norm_num at hx_odd
      have hu_dm := Nat.div_add_mod u 2; rw [hu_odd] at hu_dm; set k := u / 2 + 1
      have hu_eq : u = 2 * k - 1 := (Nat.sub_eq_of_eq_add (by dsimp only [k]; linarith : 2 * k = u + 1)).symm
      have hmu_eq : 2 * m * k - m = m * u := by
        calc 2 * m * k - m = m * (2 * k) - m * 1 := by ring_nf
          _ = m * (2 * k - 1) := (Nat.mul_sub_left_distrib m (2 * k) 1).symm
          _ = m * u := by rw [hu_eq]
      have h2mk_eq : 2 * m * k = m * u + m := by
        have : m ≤ 2 * m * k := by dsimp only [k]; nlinarith
        linarith [Nat.sub_add_cancel this]
      have hk_hi : k ≤ hi := (Nat.le_div_iff_mul_le h2m_pos).mpr (by rw [mul_comm, h2mk_eq]; linarith)
      have hk_lo : lo + 1 ≤ k := by
        by_contra hlt
        have hmul_le : 2 * m * k ≤ A + m - 1 := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le h2m_pos).mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt))
        linarith [Nat.sub_add_cancel (by linarith : 1 ≤ A + m)]
      exact ⟨k, ⟨hk_lo, hk_hi⟩, hmu_eq⟩
    · rintro ⟨k, ⟨hk_lo, hk_hi⟩, rfl⟩
      have hk1 : 1 ≤ k := by linarith
      have hsub_m : (2 * m * k - m) + m = 2 * m * k := Nat.sub_add_cancel (by nlinarith)
      have hx_le_B : 2 * m * k - m ≤ B := by
        have h1 : 2 * m * k ≤ B + m := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h2m_pos).mp hk_hi
        linarith
      have hA_le_x : A ≤ 2 * m * k - m := by
        by_contra hlt
        have h_le : 2 * m * k ≤ A + m - 1 := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ A + m)]
        have hk_lo' : k ≤ lo := (Nat.le_div_iff_mul_le h2m_pos).mpr (by rw [mul_comm]; exact h_le)
        linarith
      have hx_dvd : m ∣ (2 * m * k - m) := ⟨2 * k - 1, by
        calc 2 * m * k - m = m * (2 * k) - m * 1 := by ring_nf
          _ = m * (2 * k - 1) := (Nat.mul_sub_left_distrib m (2 * k) 1).symm⟩
      have hx_odd : (2 * m * k - m) % 2 = 1 := by
        have hmod : ((2 * m * k - m) + m) % 2 = 0 := by rw [hsub_m, mul_assoc]; exact Nat.mul_mod_right 2 (m * k)
        rw [Nat.add_mod, hm_odd] at hmod
        exact (Nat.mod_two_eq_zero_or_one (2 * m * k - m)).resolve_left fun h0 => by rw [h0] at hmod; norm_num at hmod
      exact ⟨⟨hA_le_x, hx_le_B⟩, hx_odd, hx_dvd⟩
  have hinj : Set.InjOn (fun k => 2 * m * k - m) (↑(Finset.Icc (lo + 1) hi) : Set ℕ) := fun a ha b hb hab => by
    have := Nat.sub_add_cancel (by nlinarith [(Finset.mem_Icc.mp ha).1] : m ≤ 2 * m * a)
    have := Nat.sub_add_cancel (by nlinarith [(Finset.mem_Icc.mp hb).1] : m ≤ 2 * m * b)
    exact mul_left_cancel₀ (by linarith : 2 * m ≠ 0) (by linarith)
  unfold oddRailStrikeCount; rw [hbij, Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.succ_sub_succ_eq_sub]

end

end ExactFlickerTheorem.LimitsAndBounds.UniversalExactSpeciesDensities
