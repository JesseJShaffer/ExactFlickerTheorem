module

public import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx

@[expose] public section

def rehydrateR {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.linMap p
def rehydrateS {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.sqMap p
def rehydrateC {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ := ∏ p ∈ D.support, p ^ D.cbMap p
def rehydrateValue {n : ℕ} (D : DehydratingPrimeEx.DehydratedPrimeEx n) : ℕ :=
  rehydrateR D * (rehydrateS D) ^ 2 * (rehydrateC D) ^ 3

/-- Local one-step LPF peel transition `(e ≥ 1) ↦ e - 1` (`1:P→0`, `2:SQ-A→P`, `3:C-A→SQ-A`, `4:SQ-B→C-A`, `5:SQ-A/C-A→SQ-B`, ...). -/
def peelOneExponentRole (e : ℕ) : PrimeExDefinitions.LocalPrimeExSpecies :=
  PrimeExDefinitions.classifyLocalExponent (e - 1)

private theorem eDepthExec_pow_self_and_other {p q k : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ k) p = k ∧
    (q ≠ p → Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ k) q = 0) := by
  induction k with
  | zero =>
    have h0 : ∀ r : ℕ, Nat.Prime r →
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec 1 r = 0 := by
      intro r hr
      obtain ⟨hd, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := 1) (p := r) le_rfl hr.two_le
      by_contra hne
      exact hr.not_dvd_one (dvd_trans (dvd_pow_self r hne) hd)
    exact ⟨h0 p hp, fun _ => h0 q hq⟩
  | succ k ih =>
    have he_pp : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 1 := by
      obtain ⟨hd0, hnot0⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp.pos hp.two_le
      apply le_antisymm
      · by_contra hgt
        have h2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hsq_dvd : p * p ∣ p := by
          simpa [sq] using dvd_trans (pow_dvd_pow p h2) hd0
        have hle := Nat.le_of_dvd hp.pos hsq_dvd
        have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
        have hp1 : 1 ≤ p := hp.pos
        linarith
      · by_contra h0
        have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 0 :=
          Nat.eq_zero_of_not_pos h0
        rw [he0, zero_add, pow_one] at hnot0
        exact hnot0 (dvd_refl p)
    refine ⟨?_, ?_⟩
    · rw [pow_succ',
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos (Nat.one_le_pow k p hp.pos) hp,
        he_pp, ih.1, Nat.add_comm 1 k]
    · intro hne
      rw [pow_succ',
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos (Nat.one_le_pow k p hp.pos) hq,
        ih.2 hne, add_zero]
      obtain ⟨hd0, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp.pos hq.two_le
      by_contra hpos
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (dvd_trans (dvd_pow_self q hpos) hd0))

private theorem prod_primePower_eq_self :
    ∀ m : ℕ, 1 ≤ m →
      ∏ p ∈ DehydratingPrimeEx.primeSupportFinset m,
        p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    unfold DehydratingPrimeEx.primeSupportFinset at *
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · have hemp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
        ext p
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hp hdvd
        exact absurd hdvd hp.not_dvd_one
      rw [hemp, Finset.prod_empty]
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p
      obtain ⟨hpe_dvd, hpe_not⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp.two_le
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
      have hp_not_u : ¬ (p ∣ u) := by
        intro hpu
        apply hpe_not
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left (p ^ e) hpu
      have hsupp :
          Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m =
            insert p (Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u) := by
        ext q
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1,
          Finset.mem_insert,
          Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1]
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
      have hp_notin : p ∉ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u := by
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1]
        exact fun h => hp_not_u h.2
      rw [hsupp, Finset.prod_insert hp_notin]
      have hprod_congr :
          (∏ q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u,
            q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m q) =
          (∏ q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport u,
            q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec u q) := by
        refine Finset.prod_congr rfl fun q hq_mem => ?_
        obtain ⟨hq, _⟩ :=
          (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1).mp hq_mem
        have hqp : q ≠ p := fun h => hp_notin (h ▸ hq_mem)
        have hm_rw :
            Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m q =
              Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e * u) q :=
          congrArg (fun z => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec z q) hmul.symm
        rw [hm_rw,
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
            (Nat.one_le_pow e p hp.pos) hu1 hq,
          (eDepthExec_pow_self_and_other hp hq).2 hqp, zero_add]
      rw [hprod_congr, ih u hu_lt hu1, hmul]

theorem rehydrateValue_dehydrateNat_eq {n : ℕ} (hn : 1 ≤ n) :
    rehydrateValue (DehydratingPrimeEx.dehydrateNat n) = n := by
  unfold rehydrateValue rehydrateR rehydrateS rehydrateC
  have hsq :
      (∏ p ∈ (DehydratingPrimeEx.dehydrateNat n).support,
        p ^ (DehydratingPrimeEx.dehydrateNat n).sqMap p) ^ 2 =
      ∏ p ∈ (DehydratingPrimeEx.dehydrateNat n).support,
        (p ^ (DehydratingPrimeEx.dehydrateNat n).sqMap p) ^ 2 :=
    (Finset.prod_pow _ 2 _).symm
  have hcb :
      (∏ p ∈ (DehydratingPrimeEx.dehydrateNat n).support,
        p ^ (DehydratingPrimeEx.dehydrateNat n).cbMap p) ^ 3 =
      ∏ p ∈ (DehydratingPrimeEx.dehydrateNat n).support,
        (p ^ (DehydratingPrimeEx.dehydrateNat n).cbMap p) ^ 3 :=
    (Finset.prod_pow _ 3 _).symm
  rw [hsq, hcb, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hcongr :
      (∏ p ∈ (DehydratingPrimeEx.dehydrateNat n).support,
        p ^ (DehydratingPrimeEx.dehydrateNat n).linMap p *
          (p ^ (DehydratingPrimeEx.dehydrateNat n).sqMap p) ^ 2 *
          (p ^ (DehydratingPrimeEx.dehydrateNat n).cbMap p) ^ 3) =
      ∏ p ∈ DehydratingPrimeEx.primeSupportFinset n,
        p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
    refine Finset.prod_congr rfl fun p _ => ?_
    exact ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  rw [hcongr]
  exact prod_primePower_eq_self n hn

private theorem squarefree_mul_of_coprime_local {a b : ℕ}
    (hcop : Nat.Coprime a b) (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a * b) := by
  have hpos_a : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos h0
    subst ha0
    exact (by simp : ¬ IsUnit (0 : ℕ)) (ha 0 (dvd_zero 0))
  have hpos_b : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0
    subst hb0
    exact (by simp : ¬ IsUnit (0 : ℕ)) (hb 0 (dvd_zero 0))
  have hcop' : Nat.Coprime a (1 * b) := by simpa using hcop
  exact (ExSquareExCubeAbsorbers.squareAbsorber_global_and_gcd_recovery
    hpos_a le_rfl hpos_b ha hb hcop').2.2.1

private theorem coprime_prod_right_finset {S : Finset ℕ} {a : ℕ} (f : ℕ → ℕ)
    (h : ∀ p ∈ S, Nat.Coprime a (f p)) : Nat.Coprime a (∏ p ∈ S, f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.Coprime.mul_right (h x (Finset.mem_insert_self x s))
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

private theorem coprime_prod_left_finset {S : Finset ℕ} {b : ℕ} (f : ℕ → ℕ)
    (h : ∀ p ∈ S, Nat.Coprime (f p) b) : Nat.Coprime (∏ p ∈ S, f p) b :=
  (coprime_prod_right_finset f fun p hp => (h p hp).symm).symm

private theorem squarefree_prime_pow_le_one {S : Finset ℕ} (f : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hle : ∀ p ∈ S, f p ≤ 1) :
    Squarefree (∏ p ∈ S, p ^ f p) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact squarefree_one
  | @insert q s hqs ih =>
    have hq : Nat.Prime q := hprime q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hs_le : ∀ p ∈ s, f p ≤ 1 := fun p hp => hle p (Finset.mem_insert_of_mem hp)
    have hfq : f q ≤ 1 := hle q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hqs]
    rcases eq_or_lt_of_le (Nat.zero_le (f q)) with hf0 | hf_pos
    · rw [← hf0, pow_zero, one_mul]
      exact ih hs_prime hs_le
    · have hf1 : f q = 1 := le_antisymm hfq (Nat.succ_le_of_lt hf_pos)
      rw [hf1, pow_one]
      have hcop : Nat.Coprime q (∏ p ∈ s, p ^ f p) := by
        refine coprime_prod_right_finset (fun p => p ^ f p) fun p hp => ?_
        have hp_pr : Nat.Prime p := hs_prime p hp
        have hne : q ≠ p := fun h => hqs (h ▸ hp)
        exact (hq.coprime_iff_not_dvd.mpr fun hdvd =>
          hne ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hdvd)).pow_right (f p)
      exact squarefree_mul_of_coprime_local hcop hq.squarefree (ih hs_prime hs_le)

theorem rehydrateR_C_squarefree_and_coprime {n : ℕ} (hn : 1 ≤ n) :
    let D := DehydratingPrimeEx.dehydrateNat n
    Squarefree (rehydrateR D) ∧ Squarefree (rehydrateC D) ∧
    Nat.Coprime (rehydrateR D) (rehydrateS D * rehydrateC D) := by
  dsimp only
  set D := DehydratingPrimeEx.dehydrateNat n
  have hS_prime : ∀ p ∈ D.support, Nat.Prime p := fun p hp =>
    ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp).1
  have hR_sqf : Squarefree (rehydrateR D) := by
    unfold rehydrateR
    exact squarefree_prime_pow_le_one D.linMap hS_prime fun p _ =>
      (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.1
  have hC_sqf : Squarefree (rehydrateC D) := by
    unfold rehydrateC
    exact squarefree_prime_pow_le_one D.cbMap hS_prime fun p _ =>
      (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.2.1
  have h_cop : Nat.Coprime (rehydrateR D) (rehydrateS D * rehydrateC D) := by
    unfold rehydrateR rehydrateS rehydrateC
    refine Nat.Coprime.mul_right ?_ ?_
    · refine coprime_prod_left_finset (fun p => p ^ D.linMap p) fun p hp =>
        coprime_prod_right_finset (fun q => q ^ D.sqMap q) fun q hq => ?_
      by_cases hpq : p = q
      · subst hpq
        have hmul0 :=
          (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)).2.2.2.2.1
        change D.linMap p * D.sqMap p = 0 at hmul0
        rcases mul_eq_zero.mp hmul0 with h0 | h0
        · rw [h0, pow_zero]; exact Nat.coprime_one_left _
        · rw [h0, pow_zero]; exact Nat.coprime_one_right _
      · have hp_pr := hS_prime p hp
        have hq_pr := hS_prime q hq
        exact ((hp_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdvd)).pow_left _).pow_right _
    · refine coprime_prod_left_finset (fun p => p ^ D.linMap p) fun p hp =>
        coprime_prod_right_finset (fun q => q ^ D.cbMap q) fun q hq => ?_
      by_cases hpq : p = q
      · subst hpq
        have hmul0 :=
          (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)).2.2.2.1
        change D.linMap p * D.cbMap p = 0 at hmul0
        rcases mul_eq_zero.mp hmul0 with h0 | h0
        · rw [h0, pow_zero]; exact Nat.coprime_one_left _
        · rw [h0, pow_zero]; exact Nat.coprime_one_right _
      · have hp_pr := hS_prime p hp
        have hq_pr := hS_prime q hq
        exact ((hp_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdvd)).pow_left _).pow_right _
  exact ⟨hR_sqf, hC_sqf, h_cop⟩

theorem one_step_lpf_cofactor_dehydrate_law {n : ℕ} (hn : 2 ≤ n) :
    let q := Topologies.Domains.PvenDomains.unitYV4 n
    let t := Topologies.Domains.PvenDomains.unitZV4 n
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec t q =
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q - 1 ∧
    ∀ p : ℕ, Nat.Prime p → p ≠ q →
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec t p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  dsimp only
  obtain ⟨hy, _, hprod⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  set q := Topologies.Domains.PvenDomains.unitYV4 n
  set t := Topologies.Domains.PvenDomains.unitZV4 n
  have hq : Nat.Prime q := by
    rw [hy]
    exact Nat.minFac_prime (by linarith)
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have htz : t = 0 := Nat.eq_zero_of_not_pos ht0
    rw [htz, mul_zero] at hprod
    linarith
  have he_qq : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q q = 1 := by
    simpa using (eDepthExec_pow_self_and_other (k := 1) hq hq).1
  refine ⟨?_, ?_⟩
  · have hmul_q :
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q =
          1 + Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec t q := by
      conv_lhs => rw [← hprod]
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq.pos ht1 hq, he_qq]
    rw [hmul_q, Nat.add_sub_cancel_left]
  · intro p hp hpq
    have he_qp : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q p = 0 := by
      simpa using (eDepthExec_pow_self_and_other (k := 1) hq hp).2 hpq
    conv_lhs => skip
    conv_rhs => rw [← hprod]
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq.pos ht1 hp,
      he_qp, zero_add]

/-- **Bridge `B03` (`PrimeEX` §9): Initial LPF Ownership Persistence Duration Equals `eDepthExec n (unitYV4 n)`:**
    For `2 ≤ n`, setting `p := unitYV4 n` and `e := eDepthExec n p` (`n = p^e * m`), the first `e` iterated quotient extractions
    retain `LPF = p` (`∀ j < e, unitYV4 (n / p ^ j) = p`), while `n / p ^ e = 1 ∨ p < unitYV4 (n / p ^ e)`! -/
theorem initial_lpf_ownership_duration_eq_eDepth {n : ℕ} (hn : 2 ≤ n) :
    let p := Topologies.Domains.PvenDomains.unitYV4 n
    let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
    1 ≤ e ∧
    (∀ j : ℕ, j < e → Topologies.Domains.PvenDomains.unitYV4 (n / (p ^ j)) = p) ∧
    (n / (p ^ e) = 1 ∨ p < Topologies.Domains.PvenDomains.unitYV4 (n / (p ^ e))) := by
  dsimp only
  obtain ⟨hyp, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  set p := Topologies.Domains.PvenDomains.unitYV4 n
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  have hp : Nat.Prime p := by
    rw [hyp]
    exact Nat.minFac_prime (by linarith)
  obtain ⟨hpe_dvd, hpe_not⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith : 1 ≤ n) hp.two_le
  change p ^ e ∣ n at hpe_dvd
  change ¬ (p ^ (e + 1) ∣ n) at hpe_not
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
    rw [he0, zero_add, pow_one, hyp] at hpe_not
    exact hpe_not (Nat.minFac_dvd n)
  set m := n / p ^ e
  have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hmz, mul_zero] at hmul
    linarith
  have hp_not_m : ¬ (p ∣ m) := by
    intro hpm
    apply hpe_not
    rw [pow_succ]
    conv_rhs => rw [← hmul]
    exact mul_dvd_mul_left (p ^ e) hpm
  refine ⟨he1, ?_, ?_⟩
  · intro j hj
    have hje_pos : 1 ≤ e - j := by
      have := Nat.sub_add_cancel (le_of_lt hj)
      linarith
    have hn_split : n = p ^ j * (p ^ (e - j) * m) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hj), hmul]
    have h_quot : n / p ^ j = p ^ (e - j) * m := by
      rw [hn_split, Nat.mul_div_right _ (pow_pos hp.pos j)]
    have hq2 : 2 ≤ n / p ^ j := by
      rw [h_quot]
      calc
        2 ≤ p ^ 1 * 1 := by simp [hp.two_le]
        _ ≤ p ^ (e - j) * m := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hje_pos) hm1
    obtain ⟨hyq, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hq2
    rw [hyq]
    have hp_dvd_q : p ∣ n / p ^ j := by
      rw [h_quot]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by linarith)) m
    have hq_min_le : (n / p ^ j).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd_q
    have hq_min_pr : Nat.Prime (n / p ^ j).minFac := Nat.minFac_prime (by linarith)
    have hq_dvd_n : n / p ^ j ∣ n := ⟨p ^ j, by rw [h_quot]; linarith⟩
    have hp_le_min : p ≤ (n / p ^ j).minFac := by
      conv_lhs => rw [hyp]
      exact Nat.minFac_le_of_dvd hq_min_pr.two_le (dvd_trans (Nat.minFac_dvd _) hq_dvd_n)
    exact le_antisymm hq_min_le hp_le_min
  · rcases eq_or_lt_of_le hm1 with h_eq1 | hm2
    · exact Or.inl h_eq1.symm
    · right
      have hm2' : 2 ≤ m := Nat.succ_le_of_lt hm2
      obtain ⟨hym, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hm2'
      change p < Topologies.Domains.PvenDomains.unitYV4 m
      rw [hym]
      have hm_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
      have hm_dvd_n : m.minFac ∣ n := dvd_trans (Nat.minFac_dvd m) ⟨p ^ e, by linarith⟩
      have hp_le : p ≤ m.minFac := by
        rw [hyp]
        exact Nat.minFac_le_of_dvd hm_pr.two_le hm_dvd_n
      have hp_ne : p ≠ m.minFac := fun heq => hp_not_m (heq ▸ Nat.minFac_dvd m)
      exact lt_of_le_of_ne hp_le hp_ne

end

end ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx
