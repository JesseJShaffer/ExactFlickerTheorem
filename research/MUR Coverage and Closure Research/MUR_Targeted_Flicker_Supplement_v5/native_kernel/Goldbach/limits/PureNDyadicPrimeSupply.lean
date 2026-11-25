module

public import Goldbach.limits.MidpointToPrimeComplementRelationships

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.PureNDyadicPrimeSupply

@[expose] public section

open Topologies.Domains.ExactExponentDomains_PrimeEx

/-- Central binomial coefficient `centralBinomial n = Nat.choose (2 * n) n`. -/
def centralBinomial (n : ℕ) : ℕ := Nat.choose (2 * n) n

/-- **100% Prime-Free Constructive Dyadic Prime Supply Floor (`Step255a` L731–737):**
    Computes a strictly algebraic `ℕ` lower bound on `(subHalfLowerPrimeRadii M).card`
    using `isqrtExec (2 * n)` and `Nat.clog (2 * n)` minus Erdős `(2n/3, n]` cofactor cap (`0` for `M < 4`),
    with **zero** circular reference to prime enumeration (`GUARD-35`, `GUARD-37`). -/
def erdosDyadicPrimeFloor (M : ℕ) : ℕ :=
  let n := M / 2
  let k_sq := (Topologies.Domains.NaturalNumbers.isqrtExec (2 * n) + 1) / 2
  let D_alg := (2 * n + 1) * (2 * n) ^ k_sq
  if 2 ≤ n then
    Nat.clog (2 * n) ((4 ^ (n - (2 * n) / 3) + D_alg - 1) / D_alg)
  else 0

theorem kummer_prime_pow_centralBinomial_le_two_mul
    {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
    q ^ (eDepthExec (centralBinomial n) q) ≤ 2 * n :=
  (LimitsAndBounds.PrimeProgressionPnPlusOneRules.kummer_centralBinomial_bertrand_witness
    (q := q) hn).1 hq

private theorem prime_dvd_factorial_iff_local {p m : ℕ} (hp : Nat.Prime p) :
    p ∣ m.factorial ↔ p ≤ m := by
  induction m with
  | zero =>
    rw [Nat.factorial_zero]
    exact ⟨fun hd => False.elim (hp.not_dvd_one hd), fun h0 => by linarith [hp.two_le]⟩
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    exact ⟨fun h => h.elim (Nat.le_of_dvd (Nat.succ_pos m)) (fun hm => hm.trans (Nat.le_succ m)),
           fun h => (eq_or_lt_of_le h).elim (fun heq => Or.inl (heq ▸ dvd_refl _))
             (fun hlt => Or.inr (Nat.lt_succ_iff.mp hlt))⟩

private theorem eDepthExec_eq_of_pow_dvd {x q e : ℕ} (hx : 1 ≤ x) (hq : Nat.Prime q)
    (hdvd : q ^ e ∣ x) (hndvd : ¬ (q ^ (e + 1) ∣ x)) : eDepthExec x q = e := by
  obtain ⟨hd_dvd, hd_ndvd⟩ := eDepthExec_spec hx hq.two_le
  refine le_antisymm ?_ ?_
  · by_contra hlt; exact hndvd (dvd_trans (Nat.pow_dvd_pow q (Nat.lt_of_not_ge hlt)) hd_dvd)
  · by_contra hgt; exact hd_ndvd (dvd_trans (Nat.pow_dvd_pow q (Nat.lt_of_not_ge hgt)) hdvd)

private theorem succ_div_eq_ite_dvd {D : ℕ} (hD : 0 < D) (m : ℕ) :
    (m + 1) / D = m / D + (if D ∣ m + 1 then 1 else 0) := by
  have h_alg := Nat.div_add_mod m D
  have hr_lt : m % D < D := Nat.mod_lt m hD
  by_cases h_end : m % D + 1 = D
  · have hm1_eq : m + 1 = D * (m / D + 1) := by
      calc m + 1 = D * (m / D) + (m % D + 1) := by linarith
        _ = D * (m / D) + D := by rw [h_end]
        _ = D * (m / D + 1) := by ring
    have hdvd : D ∣ m + 1 := ⟨m / D + 1, hm1_eq⟩
    rw [ite_eq_left hdvd, hm1_eq, Nat.mul_div_right _ hD]
  · have hr1_lt : m % D + 1 < D := lt_of_le_of_ne (Nat.succ_le_of_lt hr_lt) h_end
    have hm1_eq : m + 1 = (m % D + 1) + D * (m / D) := by linarith
    have hndvd : ¬ (D ∣ m + 1) := fun hdvd => by
      have hmod0 : (m + 1) % D = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hm1_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt] at hmod0
      exact Nat.succ_ne_zero (m % D) hmod0
    rw [ite_eq_right hndvd, add_zero, hm1_eq, Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_zero_iff.mpr (Or.inr hr1_lt), zero_add]

private theorem eDepthExec_factorial_eq_sum_div {q : ℕ} (hq : Nat.Prime q) (K m : ℕ)
    (hm_lt : m < q ^ (K + 1)) :
    eDepthExec (m.factorial) q = ∑ j ∈ Finset.Icc 1 K, m / (q ^ j) := by
  induction m with
  | zero =>
    have he1 : eDepthExec 1 q = 0 :=
      eDepthExec_eq_of_pow_dvd le_rfl hq ⟨1, by simp⟩ (by rw [zero_add, pow_one]; exact hq.not_dvd_one)
    simp [Nat.factorial_zero, he1]
  | succ m ih =>
    rw [Nat.factorial_succ, eDepthExec_mul (Nat.succ_pos m) (Nat.factorial_pos m) hq,
      ih (lt_trans (Nat.lt_succ_self m) hm_lt)]
    set e := eDepthExec (m + 1) q
    obtain ⟨he_dvd, he_ndvd⟩ := eDepthExec_spec (Nat.succ_pos m) hq.two_le
    have he_le_K : e ≤ K := by
      by_contra hgt
      exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right hq.pos (Nat.lt_of_not_ge hgt)).trans
        (Nat.le_of_dvd (Nat.succ_pos m) he_dvd))) hm_lt
    have h_step : (∑ j ∈ Finset.Icc 1 K, (m + 1) / (q ^ j)) =
        (∑ j ∈ Finset.Icc 1 K, m / (q ^ j)) + ∑ j ∈ Finset.Icc 1 K, if q ^ j ∣ m + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => succ_div_eq_ite_dvd (pow_pos hq.pos j) m
    have h_ind : (∑ j ∈ Finset.Icc 1 K, if q ^ j ∣ m + 1 then (1 : ℕ) else 0) = e := by
      rw [Finset.sum_boole]; simp only [Nat.cast_id]
      have h_filt : (Finset.Icc 1 K).filter (fun j => q ^ j ∣ m + 1) = Finset.Icc 1 e := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hj1, _⟩, hj_dvd⟩ => ⟨hj1, ?_⟩,
                fun ⟨hj1, hj_e⟩ => ⟨⟨hj1, hj_e.trans he_le_K⟩, dvd_trans (Nat.pow_dvd_pow q hj_e) he_dvd⟩⟩
        by_contra hlt; exact he_ndvd (dvd_trans (Nat.pow_dvd_pow q (Nat.lt_of_not_ge hlt)) hj_dvd)
      rw [h_filt, Nat.card_Icc, Nat.add_sub_cancel]
    rw [h_step, h_ind, Nat.add_comm]

theorem not_prime_dvd_centralBinomial_of_two_mul_lt_three_mul
    {n p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (h_lo : 2 * n < 3 * p) (h_hi : p ≤ n) :
    ¬ (p ∣ centralBinomial n) := by
  have h3p_sq : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  have h2n_lt_p2 : 2 * n < p ^ (1 + 1) := by simpa [sq] using lt_of_lt_of_le h_lo h3p_sq
  have hn_lt_p2 : n < p ^ (1 + 1) := lt_of_le_of_lt (by linarith) h2n_lt_p2
  set B := centralBinomial n
  have h_fac : B * (n.factorial * n.factorial) = (2 * n).factorial := by
    unfold B centralBinomial
    have h0 := Nat.choose_mul_factorial_mul_factorial (by linarith : n ≤ 2 * n)
    rw [show 2 * n - n = n by rw [two_mul, Nat.add_sub_cancel], Nat.mul_assoc] at h0; exact h0
  have hB_pos : 1 ≤ B := Nat.choose_pos (by linarith)
  have hnf_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  have h_val : eDepthExec B p + 2 * eDepthExec (n.factorial) p = eDepthExec ((2 * n).factorial) p := by
    have hm1 := eDepthExec_mul hB_pos (Nat.mul_pos hnf_pos hnf_pos) hp
    have hm2 := eDepthExec_mul hnf_pos hnf_pos hp
    rw [h_fac] at hm1; linarith
  rw [eDepthExec_factorial_eq_sum_div hp 1 n hn_lt_p2,
      eDepthExec_factorial_eq_sum_div hp 1 (2 * n) h2n_lt_p2] at h_val
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at h_val
  have hn_div : n / p = 1 := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)))
    ((Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using h_hi))
  have h2n_div : (2 * n) / p ≤ 2 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr h_lo)
  have he0 : eDepthExec B p = 0 := by linarith
  intro hdvd
  obtain ⟨_, hndvd⟩ := eDepthExec_spec hB_pos hp.two_le
  rw [he0, zero_add, pow_one] at hndvd
  exact hndvd hdvd

private theorem distinct_primes_prod_dvd {S : Finset ℕ} {N : ℕ}
    (hpr : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) : (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : Nat.Prime a := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      ha_pr.coprime_iff_not_dvd.mpr fun had =>
        ha ((Nat.prime_dvd_prime_iff_eq ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mp had ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp)) (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private theorem primorial_finset_le_four_pow (m : ℕ) :
    (((Finset.Icc 2 m).filter Nat.Prime).prod id) ≤ 4 ^ m := by
  have h_odd_cb : ∀ k : ℕ, (2 * k + 1).choose (k + 1) ≤ 4 ^ k := fun k => by
    have h_symm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
      have hs := Nat.choose_symm (by linarith : k + 1 ≤ 2 * k + 1)
      rwa [show 2 * k + 1 - (k + 1) = k from Nat.sub_eq_of_eq_add (by ring)] at hs
    have h_sub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun _ => Finset.mem_range.mpr (by linarith))
        (fun h => Finset.mem_range.mpr (by rw [Finset.mem_singleton.mp h]; linarith))
    have h_le := Finset.sum_le_sum_of_subset (f := fun x => (2 * k + 1).choose x) h_sub
    rw [Finset.sum_pair (by linarith : k ≠ k + 1), h_symm, ← two_mul,
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.sum_range_choose, pow_succ', pow_mul] at h_le
    norm_num at h_le; exact h_le
  induction m using Nat.strongRecOn with
  | ind t ih =>
    rcases lt_or_ge t 2 with ht2 | ht2
    · have hemp : (Finset.Icc 2 t).filter Nat.Prime = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp => by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2]
      rw [hemp, Finset.prod_empty]; exact Nat.one_le_pow t 4 (by norm_num)
    · rcases eq_or_lt_of_le ht2 with rfl | hgt2
      · have h2 : (Finset.Icc 2 2).filter Nat.Prime = {2} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun h => le_antisymm h.1.2 h.1.1, by rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩⟩
        rw [h2, Finset.prod_singleton]; norm_num
      · rcases Nat.mod_two_eq_zero_or_one t with hev | hod
        · have hnot_t : ¬ Nat.Prime t := fun hp => by
            linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hev)]
          have heq : (Finset.Icc 2 t).filter Nat.Prime = (Finset.Icc 2 (t - 1)).filter Nat.Prime := by
            ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, (eq_or_lt_of_le h2).elim (fun h => False.elim (hnot_t (h ▸ hp)))
              Nat.le_sub_one_of_lt⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, h2.trans (Nat.sub_le t 1)⟩, hp⟩⟩
          rw [heq]; exact (ih (t - 1) (Nat.sub_lt (by linarith) Nat.one_pos)).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le t 1))
        · let k := t / 2
          have ht_eq : t = 2 * k + 1 := by have hdm := Nat.div_add_mod t 2; rw [hod] at hdm; exact hdm.symm
          set P_lo := (Finset.Icc 2 (k + 1)).filter Nat.Prime
          set P_hi := (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime
          have hdisj : Disjoint P_lo P_hi := Finset.disjoint_left.mpr fun p h1 h2 => by
            linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1]
          have hunion : (Finset.Icc 2 (2 * k + 1)).filter Nat.Prime = P_lo ∪ P_hi := by
            ext p; simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun h => (le_or_gt p (k + 1)).elim (fun hle => Or.inl ⟨⟨h.1.1, hle⟩, h.2⟩) (fun hgt => Or.inr ⟨⟨hgt, h.1.2⟩, h.2⟩),
                   fun h => h.elim (fun hl => ⟨⟨hl.1.1, by linarith [hl.1.2]⟩, hl.2⟩) (fun hr => ⟨⟨by linarith [hr.1.1], hr.1.2⟩, hr.2⟩)⟩
          have h_dvd : (∏ p ∈ P_hi, p) ∣ (2 * k + 1).choose (k + 1) := by
            refine distinct_primes_prod_dvd (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
            obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp_ge, hp_le⟩ := Finset.mem_Icc.mp hp_icc
            have h_fac := Nat.choose_mul_factorial_mul_factorial (by linarith : k + 1 ≤ 2 * k + 1)
            rw [show 2 * k + 1 - (k + 1) = k from Nat.sub_eq_of_eq_add (by ring)] at h_fac
            have htop : p ∣ (2 * k + 1).factorial := (prime_dvd_factorial_iff_local hp_pr).mpr hp_le
            rw [← h_fac] at htop
            rcases hp_pr.dvd_mul.mp htop with hl | hr
            · exact (hp_pr.dvd_mul.mp hl).resolve_right fun hd => absurd ((prime_dvd_factorial_iff_local hp_pr).mp hd) (by linarith)
            · exact absurd ((prime_dvd_factorial_iff_local hp_pr).mp hr) (by linarith)
          have h_hi_le : P_hi.prod id ≤ 4 ^ k :=
            (Nat.le_of_dvd (Nat.choose_pos (by linarith)) h_dvd).trans (h_odd_cb k)
          have h_lo_le : P_lo.prod id ≤ 4 ^ (k + 1) := ih (k + 1) (by linarith)
          rw [ht_eq, hunion, Finset.prod_union hdisj]
          exact (Nat.mul_le_mul h_lo_le h_hi_le).trans (by rw [← pow_add]; ring_nf; exact le_rfl)

theorem odd_primorial_le_four_pow (m : ℕ) :
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo m ≤ 4 ^ m := by
  have heq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset m =
      (Finset.Icc 2 m).filter Nat.Prime := by
    ext d
    rw [PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime,
      Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hdm, hp⟩ => ⟨⟨hp.two_le, hdm⟩, hp⟩, fun ⟨⟨_, hdm⟩, hp⟩ => ⟨hdm, hp⟩⟩
  unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
  rw [heq]
  exact primorial_finset_le_four_pow m

private theorem primes_card_le_half_succ {K : ℕ} (hK2 : 2 ≤ K) :
    ((Finset.Icc 2 K).filter Nat.Prime).card ≤ (K + 1) / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK2; clear hK2
  induction d with
  | zero =>
    have h2 : (Finset.Icc 2 2).filter Nat.Prime = {2} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm h.1.2 h.1.1, by rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩⟩
    rw [Nat.add_zero, h2, Finset.card_singleton]
  | succ d ih =>
    let m := 2 + d
    rw [show 2 + (d + 1) = m + 1 by ring]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hev | hod
    · have hnp : ¬ Nat.Prime (m + 1) := fun hp => by
        have h2_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hev)
        dsimp only [m] at h2_eq; linarith
      have heq : (Finset.Icc 2 (m + 1)).filter Nat.Prime = (Finset.Icc 2 m).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h => ⟨⟨h.1.1, (eq_or_lt_of_le h.1.2).elim (fun he => False.elim (hnp (he ▸ h.2)))
          Nat.le_of_lt_succ⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2.trans (Nat.le_succ m)⟩, h.2⟩⟩
      rw [heq]; exact ih.trans (Nat.div_le_div_right (by dsimp only [m]; linarith))
    · have hsub : (Finset.Icc 2 (m + 1)).filter Nat.Prime ⊆ insert (m + 1) ((Finset.Icc 2 m).filter Nat.Prime) :=
        fun p hp => by
          obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hp_icc
          exact (eq_or_lt_of_le h2).elim (fun h => Finset.mem_insert.mpr (Or.inl h))
            fun hlt => Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_of_lt_succ hlt⟩, hp_pr⟩))
      have hdiv_step : (m + 1) / 2 + 1 = (m + 1 + 1) / 2 := by
        have hdm := Nat.div_add_mod (m + 1) 2; rw [hod] at hdm
        rw [show m + 1 + 1 = 2 * ((m + 1) / 2 + 1) by linarith, Nat.mul_div_right _ Nat.two_pos]
      calc ((Finset.Icc 2 (m + 1)).filter Nat.Prime).card
          ≤ (insert (m + 1) ((Finset.Icc 2 m).filter Nat.Prime)).card := Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 2 m).filter Nat.Prime).card + 1 := Finset.card_insert_le _ _
        _ ≤ (m + 1) / 2 + 1 := Nat.add_le_add_right ih 1
        _ = (m + 1 + 1) / 2 := hdiv_step

private theorem prod_primePower_eq_self_local {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ primeDivisorSupport n, p ^ eDepthExec n p) = n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm2
    · have hemp : primeDivisorSupport 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp => ((mem_primeDivisorSupport_iff le_rfl).mp hp).1.not_dvd_one
          ((mem_primeDivisorSupport_iff le_rfl).mp hp).2
      rw [hemp, Finset.prod_empty]
    · set p := m.minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
      obtain ⟨hdv, hnotv⟩ := eDepthExec_spec (by linarith) hp_pr.two_le
      set q_cof := m / (p ^ eDepthExec m p)
      have hmul : p ^ eDepthExec m p * q_cof = m := Nat.mul_div_cancel' hdv
      have hq_pos : 1 ≤ q_cof := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
      have hv_pos : 1 ≤ eDepthExec m p := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotv; exact hnotv (Nat.minFac_dvd m)
      have hp_not_q : ¬ (p ∣ q_cof) := fun ⟨u, hu⟩ => hnotv ⟨u, by
        calc m = p ^ eDepthExec m p * q_cof := hmul.symm
          _ = p ^ eDepthExec m p * (p * u) := by rw [hu]
          _ = p ^ (eDepthExec m p + 1) * u := by rw [pow_succ]; ring⟩
      have hq_lt : q_cof < m := by
        have hgt1 : 1 < p ^ eDepthExec m p :=
          lt_of_lt_of_le hp_pr.one_lt ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp_pr.pos hv_pos))
        nlinarith
      have hsupp : primeDivisorSupport m = insert p (primeDivisorSupport q_cof) := by
        ext r; rw [Finset.mem_insert, mem_primeDivisorSupport_iff (by linarith), mem_primeDivisorSupport_iff hq_pos]
        constructor
        · rintro ⟨hr, hd⟩; rw [← hmul] at hd
          exact (hr.dvd_mul.mp hd).elim
            (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp_pr).mp (hr.dvd_of_dvd_pow h)))
            (fun h => Or.inr ⟨hr, h⟩)
        · rintro (rfl | ⟨hr, hd⟩)
          · exact ⟨hp_pr, Nat.minFac_dvd m⟩
          · exact ⟨hr, by rw [← hmul]; exact dvd_mul_of_dvd_right hd _⟩
      have hp_not_supp : p ∉ primeDivisorSupport q_cof :=
        fun hm => hp_not_q ((mem_primeDivisorSupport_iff hq_pos).mp hm).2
      have hval_eq : ∀ r ∈ primeDivisorSupport q_cof, eDepthExec m r = eDepthExec q_cof r := fun r hr => by
        obtain ⟨hr_pr, _⟩ := (mem_primeDivisorSupport_iff hq_pos).mp hr
        have hne : r ≠ p := fun heq => hp_not_supp (heq ▸ hr)
        have hv0 : eDepthExec (p ^ eDepthExec m p) r = 0 :=
          eDepthExec_eq_of_pow_dvd (pow_pos hp_pr.pos _) hr_pr ⟨_, (one_mul _).symm⟩
            (by rw [zero_add, pow_one]; exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp (hr_pr.dvd_of_dvd_pow hd)))
        rw [← hmul, eDepthExec_mul (pow_pos hp_pr.pos _) hq_pos hr_pr, hv0, zero_add]
      rw [hsupp, Finset.prod_insert hp_not_supp,
        Finset.prod_congr rfl (fun r hr => by rw [hval_eq r hr]), ih q_cof hq_lt hq_pos, hmul]

private theorem choose_le_centralBinomial (n k : ℕ) : Nat.choose (2 * n) k ≤ centralBinomial n := by
  unfold centralBinomial
  have hlow : ∀ j : ℕ, j ≤ n → Nat.choose (2 * n) j ≤ Nat.choose (2 * n) n := by
    intro j hj
    obtain ⟨d, hd⟩ : ∃ d, n = j + d := ⟨n - j, by rw [add_comm, Nat.sub_add_cancel hj]⟩
    induction d generalizing j with
    | zero => rw [hd, add_zero]
    | succ d ih =>
      have hj1 : j + 1 ≤ n := by linarith
      have hstep : Nat.choose (2 * n) j ≤ Nat.choose (2 * n) (j + 1) := by
        have hrec := Nat.choose_succ_right_eq (2 * n) j
        have hle_coef : j + 1 ≤ 2 * n - j := Nat.le_sub_of_add_le (by linarith)
        have hmul_le : Nat.choose (2 * n) j * (j + 1) ≤ Nat.choose (2 * n) (j + 1) * (j + 1) := by
          rw [hrec]; exact Nat.mul_le_mul_left _ hle_coef
        exact le_of_mul_le_mul_right hmul_le (Nat.succ_pos j)
      exact hstep.trans (ih (j + 1) hj1 (by ring_nf; linarith))
  rcases le_or_gt k (2 * n) with hk2n | hgt2n
  · rcases le_or_gt k n with hkn | hgtn
    · exact hlow k hkn
    · rw [← Nat.choose_symm hk2n]
      exact hlow (2 * n - k) (Nat.sub_le_of_le_add (by linarith))
  · rw [Nat.choose_eq_zero_of_lt hgt2n]; exact Nat.zero_le _

private theorem four_pow_le_succ_mul_centralBinomial (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * centralBinomial n := by
  have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [h4, ← Nat.sum_range_choose (2 * n)]
  calc (∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k)
      ≤ ∑ _k ∈ Finset.range (2 * n + 1), centralBinomial n :=
        Finset.sum_le_sum fun k _ => choose_le_centralBinomial n k
    _ = (2 * n + 1) * centralBinomial n := by simp

private theorem prod_le_pow_card (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (hB : ∀ x ∈ S, f x ≤ B) :
    (∏ x ∈ S, f x) ≤ B ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha_not ih =>
    rw [Finset.prod_insert ha_not, Finset.card_insert_of_notMem ha_not, pow_succ']
    exact Nat.mul_le_mul (hB a (Finset.mem_insert_self a s))
      (ih (fun x hx => hB x (Finset.mem_insert_of_mem hx)))

theorem erdosDyadicPrimeFloor_le_subHalfLowerPrimeRadii_card (M : ℕ) :
    erdosDyadicPrimeFloor M ≤
      (MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).card := by
  set n := M / 2
  by_cases hn2 : 2 ≤ n
  · have hn1 : 1 ≤ n := by linarith
    set S_sq := Topologies.Domains.NaturalNumbers.isqrtExec (2 * n)
    obtain ⟨hS_lo, hS_hi⟩ := Topologies.Domains.NaturalNumbers.isqrtExec_spec (2 * n)
    have hS2 : 2 ≤ S_sq := by
      by_contra hlt; have hle1 : S_sq ≤ 1 := by linarith
      have : (S_sq + 1) * (S_sq + 1) ≤ 4 := by nlinarith
      linarith
    set k_sq := (S_sq + 1) / 2
    set D_alg := (2 * n + 1) * (2 * n) ^ k_sq
    set B := centralBinomial n
    have hB_pos : 1 ≤ B := Nat.choose_pos (by linarith)
    have h_fac : B * (n.factorial * n.factorial) = (2 * n).factorial := by
      unfold B centralBinomial
      have h0 := Nat.choose_mul_factorial_mul_factorial (by linarith : n ≤ 2 * n)
      rw [show 2 * n - n = n by rw [two_mul, Nat.add_sub_cancel], Nat.mul_assoc] at h0; exact h0
    set P_all := primeDivisorSupport B
    have hP_le_2n : ∀ q ∈ P_all, Nat.Prime q ∧ q ≤ 2 * n := by
      intro q hq
      obtain ⟨hqp, hqd⟩ := (mem_primeDivisorSupport_iff hB_pos).mp hq
      refine ⟨hqp, (prime_dvd_factorial_iff_local hqp).mp ?_⟩
      rw [← h_fac]; exact dvd_mul_of_dvd_left hqd _
    set P_sm := P_all.filter (fun q => q ≤ S_sq)
    set P_md := P_all.filter (fun q => ¬ (q ≤ S_sq) ∧ q ≤ n)
    set P_hi := P_all.filter (fun q => ¬ (q ≤ n))
    have hd_sm_md : Disjoint P_sm P_md := Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hd_smmd_hi : Disjoint (P_sm ∪ P_md) P_hi := Finset.disjoint_left.mpr fun q h12 h3 => by
      have hgt : n < q := Nat.lt_of_not_ge (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hqS := (Finset.mem_filter.mp h1).2
        have : S_sq * S_sq ≤ n * n := by nlinarith
        nlinarith
      · exact absurd (Finset.mem_filter.mp h2).2.2 (by linarith)
    have hunion : P_all = (P_sm ∪ P_md) ∪ P_hi := by
      ext q; simp only [P_sm, P_md, P_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        by_cases hqn : q ≤ n
        · by_cases hqS : q ≤ S_sq
          · exact Or.inl (Or.inl ⟨hq, hqS⟩)
          · exact Or.inl (Or.inr ⟨hq, hqS, hqn⟩)
        · exact Or.inr ⟨hq, hqn⟩
      · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    have h_sm_sub : P_sm ⊆ (Finset.Icc 2 S_sq).filter Nat.Prime := fun q hq => by
      obtain ⟨hq_in, hqS⟩ := Finset.mem_filter.mp hq
      have hqp := (hP_le_2n q hq_in).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, hqS⟩, hqp⟩
    have h_sm_prod : (∏ q ∈ P_sm, q ^ eDepthExec B q) ≤ (2 * n) ^ k_sq := by
      have h1 : (∏ q ∈ P_sm, q ^ eDepthExec B q) ≤ (2 * n) ^ P_sm.card :=
        prod_le_pow_card P_sm (fun q => q ^ eDepthExec B q) (2 * n) fun q hq =>
          kummer_prime_pow_centralBinomial_le_two_mul hn1 (hP_le_2n q (Finset.mem_filter.mp hq).1).1
      exact h1.trans (Nat.pow_le_pow_right (by linarith)
        ((Finset.card_le_card h_sm_sub).trans (primes_card_le_half_succ hS2)))
    have h_exp_one_above_sqrt : ∀ q ∈ P_all, S_sq < q → q ^ eDepthExec B q = q := by
      intro q hq_in hgtS
      obtain ⟨hqp, hqd⟩ := (mem_primeDivisorSupport_iff hB_pos).mp hq_in
      obtain ⟨_, hnot2⟩ := eDepthExec_spec hB_pos hqp.two_le
      have hge1 : 1 ≤ eDepthExec B q := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot2; exact hnot2 hqd
      have hle1 : eDepthExec B q ≤ 1 := by
        by_contra hgt1
        have hsq_le : q * q ≤ 2 * n := by
          have hp2 : q ^ 2 ≤ q ^ eDepthExec B q := Nat.pow_le_pow_right hqp.pos (Nat.lt_of_not_ge hgt1)
          rw [sq] at hp2; exact hp2.trans (kummer_prime_pow_centralBinomial_le_two_mul hn1 hqp)
        have hS1_le : (S_sq + 1) * (S_sq + 1) ≤ q * q :=
          Nat.mul_le_mul (Nat.succ_le_of_lt hgtS) (Nat.succ_le_of_lt hgtS)
        linarith
      rw [le_antisymm hle1 hge1, pow_one]
    have h_md_sub : P_md ⊆ (Finset.Icc 2 ((2 * n) / 3)).filter Nat.Prime := fun q hq => by
      obtain ⟨hq_in, hnotS, hqn⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqp, hqd⟩ := (mem_primeDivisorSupport_iff hB_pos).mp hq_in
      have hgtS : S_sq < q := Nat.lt_of_not_ge hnotS
      have hq3 : 3 ≤ q := by linarith
      have h3q : 3 * q ≤ 2 * n := by
        by_contra hlt
        exact not_prime_dvd_centralBinomial_of_two_mul_lt_three_mul hqp hq3 (Nat.lt_of_not_ge hlt) hqn hqd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le,
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by linarith)⟩, hqp⟩
    have h_md_prod : (∏ q ∈ P_md, q ^ eDepthExec B q) ≤ 4 ^ ((2 * n) / 3) := by
      rw [Finset.prod_congr rfl (fun q hq => h_exp_one_above_sqrt q (Finset.mem_filter.mp hq).1
        (Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2.1))]
      exact (Finset.prod_le_prod_of_subset_of_one_le h_md_sub
        (fun q hq _ => by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1])).trans
        (primorial_finset_le_four_pow ((2 * n) / 3))
    set U_n := (Finset.Icc (n + 1) (2 * n)).filter Nat.Prime
    have h_hi_sub : P_hi ⊆ U_n := fun q hq => by
      obtain ⟨hq_in, hnotn⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqp, hq2n⟩ := hP_le_2n q hq_in
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hnotn), hq2n⟩, hqp⟩
    have h_hi_prod : (∏ q ∈ P_hi, q ^ eDepthExec B q) ≤ (2 * n) ^ U_n.card := by
      have h1 : (∏ q ∈ P_hi, q ^ eDepthExec B q) ≤ (2 * n) ^ P_hi.card :=
        prod_le_pow_card P_hi (fun q => q ^ eDepthExec B q) (2 * n) fun q hq =>
          kummer_prime_pow_centralBinomial_le_two_mul hn1 (hP_le_2n q (Finset.mem_filter.mp hq).1).1
      exact h1.trans (Nat.pow_le_pow_right (by linarith) (Finset.card_le_card h_hi_sub))
    have hB_le : B ≤ (2 * n) ^ k_sq * 4 ^ ((2 * n) / 3) * (2 * n) ^ U_n.card := by
      rw [← prod_primePower_eq_self_local hB_pos]
      change (∏ q ∈ P_all, q ^ eDepthExec B q) ≤ _
      rw [hunion, Finset.prod_union hd_smmd_hi, Finset.prod_union hd_sm_md]
      exact Nat.mul_le_mul (Nat.mul_le_mul h_sm_prod h_md_prod) h_hi_prod
    have h2n3_le : (2 * n) / 3 ≤ n := by have hm := Nat.mul_div_le (2 * n) 3; linarith
    have h4_split : 4 ^ ((2 * n) / 3) * 4 ^ (n - (2 * n) / 3) = 4 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le h2n3_le]
    have h4_rem : 4 ^ (n - (2 * n) / 3) ≤ D_alg * (2 * n) ^ U_n.card := by
      have hmul4 : 4 ^ ((2 * n) / 3) * 4 ^ (n - (2 * n) / 3) ≤
          4 ^ ((2 * n) / 3) * (D_alg * (2 * n) ^ U_n.card) := by
        rw [h4_split]
        calc 4 ^ n ≤ (2 * n + 1) * B := four_pow_le_succ_mul_centralBinomial n
          _ ≤ (2 * n + 1) * ((2 * n) ^ k_sq * 4 ^ ((2 * n) / 3) * (2 * n) ^ U_n.card) :=
              Nat.mul_le_mul_left _ hB_le
          _ = 4 ^ ((2 * n) / 3) * (D_alg * (2 * n) ^ U_n.card) := by dsimp [D_alg]; ring
      exact le_of_mul_le_mul_left hmul4 (pow_pos (by norm_num) _)
    have hD_pos : 0 < D_alg := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by linarith) _)
    have h_ceil : (4 ^ (n - (2 * n) / 3) + D_alg - 1) / D_alg ≤ (2 * n) ^ U_n.card := by
      apply (Nat.div_le_iff_le_mul_add_pred hD_pos).mpr
      rw [Nat.add_sub_assoc hD_pos]
      exact Nat.add_le_add_right h4_rem (D_alg - 1)
    have h_floor_le_Un : erdosDyadicPrimeFloor M ≤ U_n.card := by
      unfold erdosDyadicPrimeFloor; dsimp only [n, S_sq, k_sq, D_alg]
      rw [ite_eq_left hn2]
      exact (Nat.clog_le_iff_le_pow (by linarith : 1 < 2 * n)).mpr h_ceil
    have h_Un_le_sub : U_n.card ≤
        (MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).card := by
      have hdm : 2 * n + M % 2 = M := Nat.div_add_mod M 2
      have hM4 : 4 ≤ M := (Nat.mul_le_mul_left 2 hn2).trans (Nat.mul_div_le M 2)
      have hinj : Set.InjOn (fun p => M - p) (↑U_n : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        have h1M : p1 ≤ M := ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1).2).trans
          (Nat.mul_div_le M 2)
        have h2M : p2 ≤ M := ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).1).2).trans
          (Nat.mul_div_le M 2)
        change M - p1 = M - p2 at heq
        linarith [Nat.sub_add_cancel h1M, Nat.sub_add_cancel h2M]
      have hsub_map : U_n.image (fun p => M - p) ⊆
          MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M := by
        intro r hr
        obtain ⟨p, hp_in, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hp_icc, hpp⟩ := Finset.mem_filter.mp hp_in
        obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
        have hpM_lt : p < M := by
          rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
          · rw [hm0, add_zero] at hdm
            have hp_le_M : p ≤ M := by linarith
            rcases eq_or_lt_of_le hp_le_M with rfl | hlt
            · exfalso
              have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp ⟨n, hdm.symm⟩
              linarith
            · exact hlt
          · rw [hm1] at hdm; linarith
        have hsub_inv : M - (M - p) = p := Nat.sub_sub_self (le_of_lt hpM_lt)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · linarith [Nat.sub_add_cancel (le_of_lt hpM_lt)]
        · rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
          · rw [hm0, add_zero] at hdm
            have hq_sub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
            have hm1_eq : M - 1 = 1 + 2 * (n - 1) := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ M)]
            have hd1 : (M - 1) / 2 = n - 1 := by
              rw [hm1_eq, Nat.add_mul_div_left 1 _ Nat.two_pos]; norm_num
            rw [hd1]; linarith [Nat.sub_add_cancel (le_of_lt hpM_lt)]
          · rw [hm1] at hdm
            have hm1_eq : M - 1 = 2 * n := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ M)]
            have hd1 : (M - 1) / 2 = n := by rw [hm1_eq, Nat.mul_div_right _ Nat.two_pos]
            rw [hd1]; linarith [Nat.sub_add_cancel (le_of_lt hpM_lt)]
        · rw [hsub_inv]; linarith
        · rwa [hsub_inv]
      calc U_n.card = (U_n.image (fun p => M - p)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub_map
    exact h_floor_le_Un.trans h_Un_le_sub
  · unfold erdosDyadicPrimeFloor; dsimp only [n]
    rw [ite_eq_right hn2]; exact Nat.zero_le _

private theorem sq_succ_le_two_pow_half_of_ge_18 {s : ℕ} (hs18 : 18 ≤ s) :
    (s + 1) ^ 2 ≤ 2 ^ (s / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs18; clear hs18
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases lt_or_ge d 2 with hd_lt2 | hd_ge2
    · rcases eq_or_ne d 0 with rfl | hd_ne0
      · norm_num
      · have hd1 : d = 1 := le_antisymm (Nat.le_of_lt_succ hd_lt2) (Nat.pos_of_ne_zero hd_ne0)
        rw [hd1]; norm_num
    · set d' := d - 2
      have hd_eq : d = d' + 2 := (Nat.sub_add_cancel hd_ge2).symm
      have h_prev : (18 + d' + 1) ^ 2 ≤ 2 ^ ((18 + d') / 2) := ih d' (by linarith)
      set u := 18 + d'
      have hu18 : 18 ≤ u := Nat.le_add_right 18 d'
      have h_sq_step : (u + 3) ^ 2 ≤ 2 * (u + 1) ^ 2 := by nlinarith
      have h_div_step : (18 + d) / 2 = u / 2 + 1 := by
        rw [show 18 + d = u + 2 by rw [hd_eq]; ring, Nat.add_mul_div_left u 1 Nat.two_pos]
      rw [show (18 + d + 1) ^ 2 = (u + 3) ^ 2 by rw [hd_eq]; ring, h_div_step, pow_succ' 2 (u / 2)]
      exact h_sq_step.trans (Nat.mul_le_mul_left 2 h_prev)

private theorem shell_pow_lt_four_pow_div_six {s : ℕ} (hs14 : 14 ≤ s) :
    ((s + 1) ^ 2) ^ (1 + (s + 1) / 2) < 4 ^ ((s * s) / 6) := by
  rcases lt_or_ge s 18 with hs_lt18 | hs_ge18
  · rcases eq_or_lt_of_le hs14 with rfl | h14
    · norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h14) with rfl | h15
      · norm_num
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h15) with rfl | h16
        · norm_num
        · have hs17 : s = 17 := by linarith
          subst hs17; norm_num
  · have h_base : (s + 1) ^ 2 ≤ 2 ^ (s / 2) := sq_succ_le_two_pow_half_of_ge_18 hs_ge18
    have h_pow_le : ((s + 1) ^ 2) ^ (1 + (s + 1) / 2) ≤ 2 ^ ((s / 2) * (1 + (s + 1) / 2)) :=
      pow_mul 2 (s / 2) (1 + (s + 1) / 2) ▸ Nat.pow_le_pow_left h_base (1 + (s + 1) / 2)
    have h_exp_lt : (s / 2) * (1 + (s + 1) / 2) < 2 * ((s * s) / 6) := by
      have ha : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
      have hb : 2 * ((s + 1) / 2) ≤ s + 1 := Nat.mul_div_le (s + 1) 2
      have h_prod4 : 4 * ((s / 2) * (1 + (s + 1) / 2)) ≤ s * (s + 3) := by
        calc 4 * ((s / 2) * (1 + (s + 1) / 2))
            = (2 * (s / 2)) * (2 + 2 * ((s + 1) / 2)) := by ring
          _ ≤ s * (s + 3) := Nat.mul_le_mul ha (by linarith)
      have hc_mod := Nat.div_add_mod (s * s) 6
      have hc_lt : (s * s) % 6 < 6 := Nat.mod_lt (s * s) (by norm_num)
      nlinarith
    have h_two_four : 2 ^ (2 * ((s * s) / 6)) = 4 ^ ((s * s) / 6) := by rw [pow_mul]; norm_num
    exact lt_of_le_of_lt h_pow_le (h_two_four ▸ (Nat.pow_lt_pow_right Nat.one_lt_two h_exp_lt))

theorem erdosDyadicPrimeFloor_pos_of_ge_200 {M : ℕ} (hM : 200 ≤ M) :
    1 ≤ erdosDyadicPrimeFloor M := by
  set n := M / 2
  have hn100 : 100 ≤ n := (Nat.le_div_iff_mul_le Nat.two_pos).mpr (by linarith)
  have hn2 : 2 ≤ n := by linarith
  have h1_lt_2n : 1 < 2 * n := by linarith
  set s := Topologies.Domains.NaturalNumbers.isqrtExec (2 * n)
  obtain ⟨hs_sq_le, h2n_lt_succ_sq⟩ := Topologies.Domains.NaturalNumbers.isqrtExec_spec (2 * n)
  have hs14 : 14 ≤ s := by
    by_contra hlt; have hle13 : s ≤ 13 := by linarith
    have : (s + 1) * (s + 1) ≤ 196 := by nlinarith
    linarith
  set k_sq := (s + 1) / 2
  set D_alg := (2 * n + 1) * (2 * n) ^ k_sq
  have hD_pos : 0 < D_alg := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by linarith) _)
  have h2n1_le_sq : 2 * n + 1 ≤ (s + 1) ^ 2 := by rw [sq]; exact Nat.succ_le_of_lt h2n_lt_succ_sq
  have h2n_le_sq : 2 * n ≤ (s + 1) ^ 2 := by rw [sq]; exact le_of_lt h2n_lt_succ_sq
  have hD_le_shell : D_alg ≤ ((s + 1) ^ 2) ^ (1 + (s + 1) / 2) := by
    dsimp [D_alg, k_sq]; rw [pow_add, pow_one]
    exact Nat.mul_le_mul h2n1_le_sq (Nat.pow_le_pow_left h2n_le_sq _)
  have h2n3_le : (2 * n) / 3 ≤ n := by have hm := Nat.mul_div_le (2 * n) 3; linarith
  have h_exp_ge : (s * s) / 6 ≤ n - (2 * n) / 3 := by
    apply (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 6)).mpr
    have hd2 : 3 * ((2 * n) / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have h_sub_add : n - (2 * n) / 3 + (2 * n) / 3 = n := Nat.sub_add_cancel h2n3_le
    linarith
  have hD_lt_A : D_alg < 4 ^ (n - (2 * n) / 3) :=
    lt_of_le_of_lt hD_le_shell
      (lt_of_lt_of_le (shell_pow_lt_four_pow_div_six hs14) (Nat.pow_le_pow_right (by norm_num) h_exp_ge))
  have h_quot_gt1 : 1 < (4 ^ (n - (2 * n) / 3) + D_alg - 1) / D_alg := by
    have h2D_le : 2 * D_alg ≤ 4 ^ (n - (2 * n) / 3) + D_alg - 1 := by
      rw [Nat.add_sub_assoc hD_pos]
      have h_sub1 : D_alg - 1 + 1 = D_alg := Nat.sub_add_cancel hD_pos
      linarith
    exact (Nat.le_div_iff_mul_le hD_pos).mpr h2D_le
  unfold erdosDyadicPrimeFloor; dsimp only [n, s, k_sq, D_alg]
  rw [ite_eq_left hn2]
  by_contra hlt1
  have h0 := Nat.eq_zero_of_not_pos hlt1
  have h_le_pow0 := (Nat.clog_le_iff_le_pow h1_lt_2n).mp (le_of_eq h0)
  rw [pow_zero] at h_le_pow0
  exact (Nat.not_lt_of_ge h_le_pow0) h_quot_gt1

end
end ExactFlickerTheorem.Goldbach.limits.PureNDyadicPrimeSupply
