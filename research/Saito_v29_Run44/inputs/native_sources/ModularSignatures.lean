module

public import Topologies.ModularTopologies
public import Topologies.GeometricTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.ModularSignatures

@[expose] public section

/-- **Full Modular Signature (`FMS`):** evaluates `(⌊n / m⌋, n mod m)` across **every** modulus fiber `m` (both prime and composite),
    keeping anchor type strictly orthogonal to signature type. -/
def FullModularSignature (n m : ℕ) : ModularTopologies.QRCoordinate :=
  ModularTopologies.qrEncode n m

/-- Multi-modulus `k`-channel `QRCoordinate` signature vector (`MURHPCSignatureArithmetic.lean`). -/
abbrev SignatureVec (k : ℕ) : Type := Fin k → ModularTopologies.QRCoordinate

def encodeSignatureVec {k : ℕ} (moduli : Fin k → ℕ) (n : ℕ) : SignatureVec k :=
  fun i => FullModularSignature n (moduli i)

def signatureVecAdd {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k :=
  fun i => ModularTopologies.qrAdd (moduli i) (a i) (b i)

def signatureVecMul {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k :=
  fun i => ModularTopologies.qrMul (moduli i) (a i) (b i)

/-- **Proper Full-Modular Zero Set `F_0^*(n) = {2 ≤ m < n : m ∣ n}` (`2026-10-05` §8):**
    Excludes `1` and terminal `n` so primes have `F_0^*(p) = ∅`. -/
def properFMSZeroSet (n : ℕ) : Finset ℕ :=
  (Finset.Ico 2 n).filter (fun m => (FullModularSignature n m).2 == 0)

/-- Mod-4 Dirichlet character `χ_4`, unit quadratic residues, and unit cubic residues modulo `W`. -/
def chi4Nat (n : ℕ) : ℤ :=
  if n % 2 == 0 then 0 else if n % 4 == 1 then 1 else -1

def unitQuadraticResidues (W : ℕ) : Finset ℕ :=
  (ModularTopologies.unitResidueFinset W).image (fun u => (u * u) % W)

def unitCubicResidues (W : ℕ) : Finset ℕ :=
  (ModularTopologies.unitResidueFinset W).image (fun u => (u ^ 3) % W)

theorem signatureVecAdd_mul_exact {k : ℕ} (moduli : Fin k → ℕ) (x y : ℕ) (i : Fin k) :
    ModularTopologies.qrDecode (moduli i)
      (signatureVecAdd moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x + y ∧
    ModularTopologies.qrDecode (moduli i)
      (signatureVecMul moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x * y := by
  unfold signatureVecAdd signatureVecMul encodeSignatureVec FullModularSignature
  refine ⟨?_, ?_⟩
  · rw [ModularTopologies.qrDecode_qrAdd, ModularTopologies.qrDecode_qrEncode,
      ModularTopologies.qrDecode_qrEncode]
  · rw [ModularTopologies.qrDecode_qrMul, ModularTopologies.qrDecode_qrEncode,
      ModularTopologies.qrDecode_qrEncode]

theorem mem_properFMSZeroSet_iff {n m : ℕ} :
    m ∈ properFMSZeroSet n ↔ 2 ≤ m ∧ m < n ∧ m ∣ n := by
  unfold properFMSZeroSet FullModularSignature ModularTopologies.qrEncode
  simp [Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem properFMSZeroSet_empty_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    properFMSZeroSet n = ∅ ↔ Nat.Prime n := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hno
    by_contra hnp
    have hm_prime : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hm_lt : n.minFac < n := by
      by_contra hge
      have h_eq : n.minFac = n :=
        le_antisymm (Nat.minFac_le (by linarith)) (Nat.le_of_not_gt hge)
      exact hnp (h_eq ▸ hm_prime)
    exact hno n.minFac (mem_properFMSZeroSet_iff.mpr ⟨hm_prime.two_le, hm_lt, Nat.minFac_dvd n⟩)
  · intro hp m hm
    obtain ⟨hm2, hmn, hdvd⟩ := mem_properFMSZeroSet_iff.mp hm
    rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> linarith

private def allDivisorsFinset (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun d => m % d == 0)

private theorem mem_allDivisorsFinset_iff {m d : ℕ} (hm1 : 1 ≤ m) :
    d ∈ allDivisorsFinset m ↔ 1 ≤ d ∧ d ∣ m := by
  unfold allDivisorsFinset
  simp only [Finset.mem_filter, Finset.mem_Icc, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨⟨hd1, _⟩, hdvd⟩ => ⟨hd1, hdvd⟩,
    fun ⟨hd1, hdvd⟩ => ⟨⟨hd1, Nat.le_of_dvd hm1 hdvd⟩, hdvd⟩⟩

private theorem eDepthExec_pow_self_and_other {p q k : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ k) p = k ∧
    (q ≠ p → Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ k) q = 0) := by
  induction k with
  | zero =>
    have h0 : ∀ r : ℕ, Nat.Prime r →
        Domains.ExactExponentDomains_PrimeEx.eDepthExec 1 r = 0 := by
      intro r hr
      have hspec := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := 1) (p := r)
        (by norm_num) hr.two_le
      by_contra hne0
      exact hr.not_dvd_one (dvd_trans (dvd_pow_self r hne0) hspec.1)
    exact ⟨h0 p hp, fun _ => h0 q hq⟩
  | succ k ih =>
    have he_pp : Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 1 := by
      obtain ⟨hd0, hnot0⟩ := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec
        hp.pos hp.two_le
      apply le_antisymm
      · by_contra hgt
        have h2 : 2 ≤ Domains.ExactExponentDomains_PrimeEx.eDepthExec p p :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hsq_dvd : p * p ∣ p := by
          simpa [sq] using dvd_trans (pow_dvd_pow p h2) hd0
        have hle := Nat.le_of_dvd hp.pos hsq_dvd
        have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
        have hp1 : 1 ≤ p := hp.pos
        linarith
      · by_contra h0
        have he0 : Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 0 :=
          Nat.eq_zero_of_not_pos h0
        rw [he0, zero_add, pow_one] at hnot0
        exact hnot0 (dvd_refl p)
    refine ⟨?_, ?_⟩
    · rw [pow_succ',
        Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos (Nat.one_le_pow k p hp.pos) hp,
        he_pp, ih.1, Nat.add_comm 1 k]
    · intro hne
      rw [pow_succ',
        Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos (Nat.one_le_pow k p hp.pos) hq,
        ih.2 hne, add_zero]
      obtain ⟨hd0, _⟩ := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp.pos hq.two_le
      by_contra hpos
      have hqp : q ∣ p := dvd_trans (dvd_pow_self q hpos) hd0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)

private theorem allDivisorsFinset_card_eq_tau :
    ∀ m : ℕ, 1 ≤ m →
      (allDivisorsFinset m).card = Domains.ExactExponentDomains_PrimeEx.divisorCountTau m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · have hdiv1 : allDivisorsFinset 1 = {1} := by
        ext d
        rw [mem_allDivisorsFinset_iff le_rfl, Finset.mem_singleton]
        exact ⟨fun ⟨hd1, hdvd⟩ => le_antisymm (Nat.le_of_dvd Nat.zero_lt_one hdvd) hd1,
          by rintro rfl; exact ⟨le_rfl, dvd_refl 1⟩⟩
      have hsupp1 : Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
        ext p
        rw [Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hp hdvd
        exact absurd hdvd hp.not_dvd_one
      unfold Domains.ExactExponentDomains_PrimeEx.divisorCountTau
      rw [hdiv1, Finset.card_singleton, hsupp1, Finset.prod_empty]
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      set e := Domains.ExactExponentDomains_PrimeEx.eDepthExec m p
      obtain ⟨hpe_dvd, hpe_not⟩ :=
        Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp.two_le
      change p ^ e ∣ m at hpe_dvd
      change ¬ (p ^ (e + 1) ∣ m) at hpe_not
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
        rw [he0, zero_add, pow_one] at hpe_not
        exact hpe_not (Nat.minFac_dvd m)
      set u := m / p ^ e
      have hmul : p ^ e * u = m := Nat.mul_div_cancel' hpe_dvd
      have hu1 : 1 ≤ u := by
        by_contra hu0
        have hu_eq : u = 0 := Nat.eq_zero_of_not_pos hu0
        rw [hu_eq, mul_zero] at hmul
        linarith
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc
          2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hu_lt : u < m := by
        have h2u : 2 * u ≤ p ^ e * u := Nat.mul_le_mul_right u hpe_ge2
        exact Nat.lt_of_succ_le (by linarith)
      have hp_not_dvd_u : ¬ (p ∣ u) := by
        intro hpu
        apply hpe_not
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left (p ^ e) hpu
      let f : ℕ × ℕ → ℕ := fun id => p ^ id.1 * id.2
      have h_img :
          allDivisorsFinset m = (Finset.range (e + 1) ×ˢ allDivisorsFinset u).image f := by
        ext d
        rw [mem_allDivisorsFinset_iff hm1, Finset.mem_image]
        constructor
        · rintro ⟨hd1, hdm⟩
          set i := Domains.ExactExponentDomains_PrimeEx.eDepthExec d p
          obtain ⟨hpi_dvd, hpi_not⟩ :=
            Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hd1 hp.two_le
          change p ^ i ∣ d at hpi_dvd
          change ¬ (p ^ (i + 1) ∣ d) at hpi_not
          set du := d / p ^ i
          have hdmul : p ^ i * du = d := Nat.mul_div_cancel' hpi_dvd
          have hdu1 : 1 ≤ du := by
            by_contra h0
            have hdu0 : du = 0 := Nat.eq_zero_of_not_pos h0
            rw [hdu0, mul_zero] at hdmul
            linarith
          have hp_not_du : ¬ (p ∣ du) := by
            intro hpdu
            apply hpi_not
            rw [pow_succ]
            conv_rhs => rw [← hdmul]
            exact mul_dvd_mul_left (p ^ i) hpdu
          have hi_le : i ≤ e := by
            obtain ⟨k, hmk⟩ := hdm
            have hk1 : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
              rw [hk_eq, mul_zero] at hmk
              linarith
            have he_eq : e =
                Domains.ExactExponentDomains_PrimeEx.eDepthExec d p +
                  Domains.ExactExponentDomains_PrimeEx.eDepthExec k p := by
              dsimp only [e]
              rw [hmk]
              exact Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hd1 hk1 hp
            exact Nat.le.intro he_eq.symm
          have hdu_dvd_u : du ∣ u := by
            have hdiv_step : p ^ i * du ∣ p ^ i * (p ^ (e - i) * u) := by
              have hpow_eq : p ^ i * (p ^ (e - i) * u) = m := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le, hmul]
              rw [hdmul, hpow_eq]
              exact hdm
            have hdu_dvd_prod : du ∣ p ^ (e - i) * u :=
              (mul_dvd_mul_iff_left (Nat.ne_of_gt (pow_pos hp.pos i))).mp hdiv_step
            have hcop : Nat.Coprime du (p ^ (e - i)) :=
              ((hp.coprime_iff_not_dvd.mpr hp_not_du).symm).pow_right (e - i)
            exact hcop.dvd_of_dvd_mul_left hdu_dvd_prod
          refine ⟨(i, du), ?_, hdmul⟩
          simp only [Finset.mem_product, Finset.mem_range, mem_allDivisorsFinset_iff hu1]
          exact ⟨Nat.lt_succ_of_le hi_le, hdu1, hdu_dvd_u⟩
        · rintro ⟨⟨i, du⟩, hmem_prod, rfl⟩
          simp only [Finset.mem_product, Finset.mem_range, mem_allDivisorsFinset_iff hu1] at hmem_prod
          obtain ⟨hi_lt, hdu1, hdu_u⟩ := hmem_prod
          have hi_le : i ≤ e := Nat.lt_succ_iff.mp hi_lt
          refine ⟨Nat.mul_pos (pow_pos hp.pos i) hdu1, ?_⟩
          rw [← hmul]
          exact mul_dvd_mul (pow_dvd_pow p hi_le) hdu_u
      have h_inj : Set.InjOn f ↑(Finset.range (e + 1) ×ˢ allDivisorsFinset u) := by
        rintro ⟨i₁, d₁⟩ h₁ ⟨i₂, d₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range,
          mem_allDivisorsFinset_iff hu1] at h₁ h₂
        have hd₁_ndvd : ¬ (p ∣ d₁) := fun hpd => hp_not_dvd_u (dvd_trans hpd h₁.2.2)
        have hd₂_ndvd : ¬ (p ∣ d₂) := fun hpd => hp_not_dvd_u (dvd_trans hpd h₂.2.2)
        have he_d₁ : Domains.ExactExponentDomains_PrimeEx.eDepthExec d₁ p = 0 := by
          obtain ⟨hd0, _⟩ := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec h₁.2.1 hp.two_le
          by_contra hpos
          exact hd₁_ndvd (dvd_trans (dvd_pow_self p hpos) hd0)
        have he_d₂ : Domains.ExactExponentDomains_PrimeEx.eDepthExec d₂ p = 0 := by
          obtain ⟨hd0, _⟩ := Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec h₂.2.1 hp.two_le
          by_contra hpos
          exact hd₂_ndvd (dvd_trans (dvd_pow_self p hpos) hd0)
        have hi_eq : i₁ = i₂ := by
          have hv := congrArg (fun z => Domains.ExactExponentDomains_PrimeEx.eDepthExec z p) heq
          dsimp only [f] at hv
          rw [Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
              (Nat.one_le_pow i₁ p hp.pos) h₁.2.1 hp,
            Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
              (Nat.one_le_pow i₂ p hp.pos) h₂.2.1 hp,
            (eDepthExec_pow_self_and_other hp hp).1, (eDepthExec_pow_self_and_other hp hp).1,
            he_d₁, he_d₂, add_zero, add_zero] at hv
          exact hv
        subst hi_eq
        have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i₁) heq
        exact Prod.ext rfl hd_eq
      have hsupp_eq :
          Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m =
            insert p (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u) := by
        ext q
        rw [Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1,
          Finset.mem_insert,
          Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1]
        constructor
        · rintro ⟨hq, hqm⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right
            refine ⟨hq, ?_⟩
            rw [← hmul] at hqm
            rcases hq.dvd_mul.mp hqm with hqp_pow | hqu
            · exfalso
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp_pow))
            · exact hqu
        · rintro (rfl | ⟨hq, hqu⟩)
          · exact ⟨hp, Nat.minFac_dvd m⟩
          · exact ⟨hq, dvd_trans hqu ⟨p ^ e, by linarith⟩⟩
      have hp_notin_u : p ∉ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u := by
        rw [Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1]
        exact fun h => hp_not_dvd_u h.2
      have htau_split :
          Domains.ExactExponentDomains_PrimeEx.divisorCountTau m =
            (e + 1) * Domains.ExactExponentDomains_PrimeEx.divisorCountTau u := by
        unfold Domains.ExactExponentDomains_PrimeEx.divisorCountTau
        rw [hsupp_eq, Finset.prod_insert hp_notin_u]
        congr 1
        refine Finset.prod_congr rfl fun q hq_mem => ?_
        obtain ⟨hq, _⟩ :=
          (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1).mp hq_mem
        have hqp : q ≠ p := fun h => hp_notin_u (h ▸ hq_mem)
        have hm_rw :
            Domains.ExactExponentDomains_PrimeEx.eDepthExec m q =
              Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e * u) q :=
          congrArg (fun z => Domains.ExactExponentDomains_PrimeEx.eDepthExec z q) hmul.symm
        rw [hm_rw,
          Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
            (Nat.one_le_pow e p hp.pos) hu1 hq,
          (eDepthExec_pow_self_and_other hp hq).2 hqp, zero_add]
      rw [h_img, Finset.card_image_of_injOn h_inj, Finset.card_product, Finset.card_range,
        ih u hu_lt hu1, htau_split]

/-- `T7`: Proper Full-Modular zero count equals `τ(n) - 2` for all `n ≥ 2` (`2026-10-05` §§8, 20). -/
theorem t7_properFMSZeroSet_card_add_two_eq_tau {n : ℕ} (hn : 2 ≤ n) :
    (properFMSZeroSet n).card + 2 = Domains.ExactExponentDomains_PrimeEx.divisorCountTau n := by
  have hn1 : 1 ≤ n := by linarith
  have h_decomp : allDivisorsFinset n = insert 1 (insert n (properFMSZeroSet n)) := by
    ext d
    rw [mem_allDivisorsFinset_iff hn1, Finset.mem_insert, Finset.mem_insert,
      mem_properFMSZeroSet_iff]
    constructor
    · rintro ⟨hd1, hdvd⟩
      have hdn : d ≤ n := Nat.le_of_dvd hn1 hdvd
      rcases eq_or_lt_of_le hd1 with rfl | hd2
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hdn with rfl | hlt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hd2, hlt, hdvd⟩)
    · rintro (hd1 | hdn | ⟨hd2, _, hdvd⟩)
      · rw [hd1]; exact ⟨le_rfl, one_dvd n⟩
      · rw [hdn]; exact ⟨hn1, dvd_refl n⟩
      · exact ⟨by linarith, hdvd⟩
  have hn_notin : n ∉ properFMSZeroSet n := by
    rw [mem_properFMSZeroSet_iff]
    exact fun h => lt_irrefl n h.2.1
  have h1_notin : 1 ∉ insert n (properFMSZeroSet n) := by
    rw [Finset.mem_insert, mem_properFMSZeroSet_iff]
    rintro (h1n | ⟨h21, _, _⟩) <;> linarith
  rw [← allDivisorsFinset_card_eq_tau n hn1, h_decomp,
    Finset.card_insert_of_notMem h1_notin, Finset.card_insert_of_notMem hn_notin]

private theorem mod4_cases (x : ℕ) : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (x % 4)) with h0 | h1
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h1' | h2
    · exact Or.inr (Or.inl h1'.symm)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with h2' | h3
      · exact Or.inr (Or.inr (Or.inl h2'.symm))
      · right; right; right
        exact le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h3)

private theorem mod2_from_mod4 (x : ℕ) : x % 2 = (x % 4) % 2 := by
  have hdm : 4 * (x / 4) + x % 4 = x := Nat.div_add_mod x 4
  conv_lhs => rw [← hdm]
  have hmul : 4 * (x / 4) + x % 4 = x % 4 + (2 * (x / 4)) * 2 := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

theorem chi4Nat_mul (a b : ℕ) : chi4Nat (a * b) = chi4Nat a * chi4Nat b := by
  unfold chi4Nat
  rw [mod2_from_mod4 (a * b), mod2_from_mod4 a, mod2_from_mod4 b, Nat.mul_mod a b 4]
  rcases mod4_cases a with ha | ha | ha | ha <;>
    rcases mod4_cases b with hb | hb | hb | hb <;>
    rw [ha, hb] <;> norm_num

theorem sq_mod_three_ne_two (n : ℕ) : (n * n) % 3 ≠ 2 := by
  rw [Nat.mul_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (n % 3)) with h0 | h1
  · rw [← h0]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h1' | h2
    · rw [← h1']; norm_num
    · have h2' : n % 3 = 2 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h2)
      rw [h2']; norm_num

theorem unit_sq_mod_twentyFour_eq_one {u : ℕ} (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) :
    (u * u) % 24 = 1 ∧ (u * u) % 12 = 1 := by
  have hu_eq : u = 2 * (u / 2) + 1 := by
    have hdm := Nat.div_add_mod u 2
    rw [h2] at hdm
    exact hdm.symm
  set k := u / 2
  have hk_even : 2 ∣ k * (k + 1) := by
    have hlt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have hdm := Nat.div_add_mod k 2
    rcases eq_or_lt_of_le (Nat.zero_le (k % 2)) with hr0 | hr_pos
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hr0.symm) (k + 1)
    · have hr1 : k % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hr_pos)
      have hk1 : k + 1 = 2 * (k / 2 + 1) := by linarith
      rw [hk1]
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) k
  obtain ⟨m, hm⟩ := hk_even
  have hdvd8 : 8 ∣ u * u - 1 := by
    have hsq : u * u = 4 * (k * (k + 1)) + 1 := by rw [hu_eq]; ring
    rw [hsq, Nat.add_sub_cancel, hm]
    exact ⟨m, by ring⟩
  have hdvd3 : 3 ∣ u * u - 1 := by
    set q3 := u / 3
    have hlt3 : u % 3 < 3 := Nat.mod_lt u (by norm_num)
    have hdm3 : 3 * q3 + u % 3 = u := Nat.div_add_mod u 3
    rcases eq_or_lt_of_le (Nat.zero_le (u % 3)) with hr0 | hr_pos
    · exact absurd hr0.symm h3
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with hr1 | hr2
      · have hu3 : u = 3 * q3 + 1 := by linarith
        have hsq3 : u * u = 3 * (3 * q3 * q3 + 2 * q3) + 1 := by
          rw [hu3]; ring
        rw [hsq3, Nat.add_sub_cancel]
        exact dvd_mul_right 3 _
      · have hr2_eq : u % 3 = 2 := le_antisymm (Nat.lt_succ_iff.mp hlt3) (Nat.succ_le_of_lt hr2)
        have hu3 : u = 3 * q3 + 2 := by linarith
        have hsq3 : u * u = 3 * (3 * q3 * q3 + 4 * q3 + 1) + 1 := by
          rw [hu3]; ring
        rw [hsq3, Nat.add_sub_cancel]
        exact dvd_mul_right 3 _
  have hcop : Nat.Coprime 8 3 := Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)
  obtain ⟨q, hq⟩ := hcop.mul_dvd_of_dvd_of_dvd hdvd8 hdvd3
  have hu1 : 1 ≤ u * u := by rw [hu_eq]; nlinarith
  have husq : u * u = 1 + q * 24 := by
    have hsub := Nat.sub_add_cancel hu1
    linarith
  have husq12 : u * u = 1 + (2 * q) * 12 := by linarith
  refine ⟨?_, ?_⟩
  · rw [husq, Nat.add_mul_mod_self_right]
  · rw [husq12, Nat.add_mul_mod_self_right]

end

end ExactFlickerTheorem.Topologies.ModularSignatures
