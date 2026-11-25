module

public import PrimePulseGenerator.PrimeKnowledgeRules
public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec_spec eDepthExec_mul)

/-- Bounded consecutive-prime progression witness `p_curr < p_next ≤ 2 * p_curr` (`p_next < 2 * p_curr` for `p_curr ≥ 2`). -/
structure BoundedNextPrimeClamp where
  anchor : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor
  h_bertrand : anchor.p_next < 2 * anchor.p_curr

theorem odd_prime_step_ge_two {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hlt : p < q) :
    p + 2 ≤ q := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
  · exfalso; rw [← heq] at hq_odd; change (p + 1) % 2 = 1 at hq_odd; rw [Nat.add_mod, hp_odd] at hq_odd; norm_num at hq_odd
  · exact Nat.succ_le_of_lt hgt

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

private theorem two_mul_div_le_two_mul_div_add_one {D : ℕ} (hD : 0 < D) (n : ℕ) :
    (2 * n) / D ≤ 2 * (n / D) + 1 := by
  have h_alg := Nat.div_add_mod n D
  have hr_lt : n % D < D := Nat.mod_lt n hD
  have h_lt : 2 * n < (2 * (n / D) + 2) * D := by
    have h1 : 2 * n = 2 * (D * (n / D)) + 2 * (n % D) := by linarith
    have h2 : (2 * (n / D) + 2) * D = 2 * (D * (n / D)) + 2 * D := by ring
    linarith
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr h_lt)

private theorem kummer_cap_core {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
    q ^ (eDepthExec (Nat.choose (2 * n) n) q) ≤ 2 * n := by
  set B := Nat.choose (2 * n) n
  set e := eDepthExec B q
  rcases eq_or_ne e 0 with he0 | he_ne
  · rw [he0, pow_zero]; linarith
  · by_contra hgt
    have h2n_lt : 2 * n < q ^ e := Nat.lt_of_not_ge hgt
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero he_ne
    set K := e - 1
    have hK_succ : K + 1 = e := Nat.sub_add_cancel he1
    have h2n_lt_K : 2 * n < q ^ (K + 1) := hK_succ.symm ▸ h2n_lt
    have hn_lt_K : n < q ^ (K + 1) := lt_of_le_of_lt (by linarith) h2n_lt_K
    have h_fac : B * (n.factorial * n.factorial) = (2 * n).factorial := by
      have h0 := Nat.choose_mul_factorial_mul_factorial (by linarith : n ≤ 2 * n)
      rw [show 2 * n - n = n by rw [two_mul, Nat.add_sub_cancel], Nat.mul_assoc] at h0; exact h0
    have hB_pos : 1 ≤ B := Nat.choose_pos (by linarith)
    have hnf_pos : 1 ≤ n.factorial := Nat.factorial_pos n
    have h_val : e + 2 * eDepthExec (n.factorial) q = eDepthExec ((2 * n).factorial) q := by
      have hm1 := eDepthExec_mul hB_pos (Nat.mul_pos hnf_pos hnf_pos) hq
      have hm2 := eDepthExec_mul hnf_pos hnf_pos hq
      rw [h_fac] at hm1; linarith
    rw [eDepthExec_factorial_eq_sum_div hq K n hn_lt_K,
      eDepthExec_factorial_eq_sum_div hq K (2 * n) h2n_lt_K] at h_val
    have h_sum_le : (∑ j ∈ Finset.Icc 1 K, (2 * n) / (q ^ j)) ≤
        2 * (∑ j ∈ Finset.Icc 1 K, n / (q ^ j)) + K := by
      calc (∑ j ∈ Finset.Icc 1 K, (2 * n) / (q ^ j))
          ≤ ∑ j ∈ Finset.Icc 1 K, (2 * (n / (q ^ j)) + 1) :=
            Finset.sum_le_sum fun j _ => two_mul_div_le_two_mul_div_add_one (pow_pos hq.pos j) n
        _ = 2 * (∑ j ∈ Finset.Icc 1 K, n / (q ^ j)) + K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
              Nat.mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    linarith

private theorem erdos_two_thirds_exclusion {n p : ℕ} (hn4 : 4 ≤ n) (hp : Nat.Prime p)
    (h_lo : 2 * n < 3 * p) (h_hi : p ≤ n) : ¬ (p ∣ Nat.choose (2 * n) n) := by
  have h3p : 2 * n + 1 ≤ 3 * p := Nat.succ_le_of_lt h_lo
  have h_sq : 2 * n < p * p := by nlinarith
  have h2n_lt_p2 : 2 * n < p ^ (1 + 1) := by simpa [sq] using h_sq
  have hn_lt_p2 : n < p ^ (1 + 1) := lt_of_le_of_lt (by linarith) h2n_lt_p2
  set B := Nat.choose (2 * n) n
  have h_fac : B * (n.factorial * n.factorial) = (2 * n).factorial := by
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
  rw [he0, zero_add, pow_one] at hndvd; exact hndvd hdvd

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
      (Finset.mem_insert.mp hx).elim (fun h => Finset.mem_range.mpr (by linarith))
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

private theorem choose_le_centralBinomial (n k : ℕ) : Nat.choose (2 * n) k ≤ Nat.choose (2 * n) n := by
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
    4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [h4, ← Nat.sum_range_choose (2 * n)]
  calc (∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k)
      ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n :=
        Finset.sum_le_sum fun k _ => choose_le_centralBinomial n k
    _ = (2 * n + 1) * Nat.choose (2 * n) n := by simp

private theorem sixteen_mul_sq_le_four_pow {m : ℕ} (hm : 8 ≤ m) : 16 * (m + 1) ^ 2 ≤ 4 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hsq_step : (8 + (d + 1) + 1) ^ 2 ≤ 4 * (8 + d + 1) ^ 2 := by ring_nf; nlinarith
    calc 16 * (8 + (d + 1) + 1) ^ 2 ≤ 16 * (4 * (8 + d + 1) ^ 2) := Nat.mul_le_mul_left 16 hsq_step
      _ = 4 * (16 * (8 + d + 1) ^ 2) := by ring
      _ ≤ 4 * 4 ^ (8 + d) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (8 + (d + 1)) := by rw [show 8 + (d + 1) = (8 + d) + 1 by ring, pow_succ']

/-- **Pure-`ℕ` Kummer Valuation Cap & Bertrand Witness (`R13`, reused downstream by Stage 8 `#102` with `0` `ℝ` imports):** -/
theorem kummer_centralBinomial_bertrand_witness {n q : ℕ} (hn1 : 1 ≤ n) :
    (Nat.Prime q →
      q ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.choose (2 * n) n) q) ≤ 2 * n) ∧
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  refine ⟨kummer_cap_core hn1, ?_⟩
  rcases lt_or_ge n 512 with h_small | h_large
  · rcases lt_or_ge n 2 with h2 | h2
    · exact ⟨2, by norm_num, by linarith, by linarith⟩
    · rcases lt_or_ge n 3 with h3 | h3
      · exact ⟨3, by norm_num, by linarith, by linarith⟩
      · rcases lt_or_ge n 5 with h5 | h5
        · exact ⟨5, by norm_num, by linarith, by linarith⟩
        · rcases lt_or_ge n 7 with h7 | h7
          · exact ⟨7, by norm_num, by linarith, by linarith⟩
          · rcases lt_or_ge n 13 with h13 | h13
            · exact ⟨13, by norm_num, by linarith, by linarith⟩
            · rcases lt_or_ge n 23 with h23 | h23
              · exact ⟨23, by norm_num, by linarith, by linarith⟩
              · rcases lt_or_ge n 43 with h43 | h43
                · exact ⟨43, by norm_num, by linarith, by linarith⟩
                · rcases lt_or_ge n 83 with h83 | h83
                  · exact ⟨83, by norm_num, by linarith, by linarith⟩
                  · rcases lt_or_ge n 163 with h163 | h163
                    · exact ⟨163, by norm_num, by linarith, by linarith⟩
                    · rcases lt_or_ge n 317 with h317 | h317
                      · exact ⟨317, by norm_num, by linarith, by linarith⟩
                      · exact ⟨631, by norm_num, by linarith, by linarith⟩
  · by_contra h_none; push Not at h_none
    set B := Nat.choose (2 * n) n
    have hB_pos : 1 ≤ B := Nat.choose_pos (by linarith)
    set S := primeDivisorSupport B
    set K := isqrtExec (2 * n)
    obtain ⟨hK_lo, hK_hi⟩ := Topologies.Domains.NaturalNumbers.isqrtExec_spec (2 * n)
    have hK32 : 32 ≤ K := by
      by_contra hlt; have hle31 : K + 1 ≤ 32 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      have := Nat.mul_le_mul hle31 hle31; linarith
    have hS_le_2n3 : ∀ p ∈ S, p ≤ (2 * n) / 3 := fun p hp => by
      obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeDivisorSupport_iff hB_pos).mp hp
      have hp_2n : p ≤ 2 * n := by
        have hfac := Nat.choose_mul_factorial_mul_factorial (by linarith : n ≤ 2 * n)
        exact (prime_dvd_factorial_iff_local hp_pr).mp
          (dvd_trans hp_dvd ⟨n.factorial * (2 * n - n).factorial, by rw [← mul_assoc]; exact hfac.symm⟩)
      have hp_le_n : p ≤ n := by by_contra hgt; exact absurd hp_2n (not_le_of_gt (h_none p hp_pr (Nat.lt_of_not_ge hgt)))
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      by_contra hgt3; exact erdos_two_thirds_exclusion (by linarith) hp_pr (by linarith) hp_le_n hp_dvd
    set S_lo := S.filter (fun p => p * p ≤ 2 * n)
    set S_hi := S.filter (fun p => 2 * n < p * p)
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun p h1 h2 =>
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S_lo ∪ S_hi = S := by
      ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => (le_or_gt (p * p) (2 * n)).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h1 => Or.inr ⟨h, h1⟩)⟩
    have hlo_sub : S_lo ⊆ (Finset.Icc 2 K).filter Nat.Prime := fun p hp => by
      obtain ⟨hpS, hp_sq⟩ := Finset.mem_filter.mp hp
      have hp_pr := ((mem_primeDivisorSupport_iff hB_pos).mp hpS).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, ?_⟩, hp_pr⟩
      by_contra hgt; have hge := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have := Nat.mul_le_mul hge hge; linarith
    have hlo_card : S_lo.card ≤ (K + 1) / 2 :=
      (Finset.card_le_card hlo_sub).trans (primes_card_le_half_succ (by linarith))
    have hprod_lo : (∏ p ∈ S_lo, p ^ eDepthExec B p) ≤ (2 * n) ^ ((K + 1) / 2) := by
      calc (∏ p ∈ S_lo, p ^ eDepthExec B p)
          ≤ ∏ _p ∈ S_lo, (2 * n) := Finset.prod_le_prod fun p hp =>
            kummer_cap_core hn1 ((mem_primeDivisorSupport_iff hB_pos).mp (Finset.mem_filter.mp hp).1).1
        _ = (2 * n) ^ S_lo.card := by simp
        _ ≤ (2 * n) ^ ((K + 1) / 2) := Nat.pow_le_pow_right (by linarith) hlo_card
    have hhi_sub : S_hi ⊆ (Finset.Icc 2 ((2 * n) / 3)).filter Nat.Prime := fun p hp => by
      obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
      have hp_pr := ((mem_primeDivisorSupport_iff hB_pos).mp hpS).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hS_le_2n3 p hpS⟩, hp_pr⟩
    have hprod_hi : (∏ p ∈ S_hi, p ^ eDepthExec B p) ≤ 4 ^ ((2 * n) / 3) := by
      have hv1 : ∀ p ∈ S_hi, p ^ eDepthExec B p = p := fun p hp => by
        obtain ⟨hpS, hp_gt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeDivisorSupport_iff hB_pos).mp hpS
        have hkum := kummer_cap_core hn1 hp_pr
        have hv_le1 : eDepthExec B p ≤ 1 := by
          by_contra hgt1
          have h2_le := (Nat.pow_le_pow_right hp_pr.pos (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))).trans hkum
          nlinarith [sq p]
        obtain ⟨_, hnot0⟩ := eDepthExec_spec hB_pos hp_pr.two_le
        have hv_ge1 : 1 ≤ eDepthExec B p := by
          by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot0; exact hnot0 hp_dvd
        rw [le_antisymm hv_le1 hv_ge1, pow_one]
      calc (∏ p ∈ S_hi, p ^ eDepthExec B p) = ∏ p ∈ S_hi, id p := Finset.prod_congr rfl hv1
        _ ≤ ((Finset.Icc 2 ((2 * n) / 3)).filter Nat.Prime).prod id :=
          Finset.prod_le_prod_of_subset_of_one_le hhi_sub fun q hq _ => (Finset.mem_filter.mp hq).2.pos
        _ ≤ 4 ^ ((2 * n) / 3) := primorial_finset_le_four_pow _
    have hB_le : B ≤ (2 * n) ^ ((K + 1) / 2) * 4 ^ ((2 * n) / 3) := by
      rw [← prod_primePower_eq_self_local hB_pos]
      change (∏ p ∈ S, p ^ eDepthExec B p) ≤ _
      rw [← hunion, Finset.prod_union hdisj]
      exact Nat.mul_le_mul hprod_lo hprod_hi
    let e1 := K / 4
    have he1_8 : 8 ≤ e1 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hK_step : (K + 1) * (K + 1) ≤ 4 ^ e1 := by
      have hK_le4 : K + 1 ≤ 4 * (e1 + 1) := by
        have hdm := Nat.div_add_mod K 4; have hrem : K % 4 < 4 := Nat.mod_lt K (by norm_num)
        dsimp only [e1]; linarith
      calc (K + 1) * (K + 1) ≤ (4 * (e1 + 1)) * (4 * (e1 + 1)) := Nat.mul_le_mul hK_le4 hK_le4
        _ = 16 * (e1 + 1) ^ 2 := by ring
        _ ≤ 4 ^ e1 := sixteen_mul_sq_le_four_pow he1_8
    have h2n1_le : 2 * n + 1 ≤ 4 ^ e1 := (Nat.succ_le_of_lt hK_hi).trans hK_step
    have h2n_pow : (2 * n) ^ ((K + 1) / 2) ≤ 4 ^ (e1 * ((K + 1) / 2)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (hK_hi.le.trans hK_step) _
    have h4n_le : 4 ^ n ≤ 4 ^ (e1 + e1 * ((K + 1) / 2) + (2 * n) / 3) := by
      calc 4 ^ n ≤ (2 * n + 1) * B := four_pow_le_succ_mul_centralBinomial n
        _ ≤ 4 ^ e1 * ((2 * n) ^ ((K + 1) / 2) * 4 ^ ((2 * n) / 3)) :=
          Nat.mul_le_mul h2n1_le hB_le
        _ ≤ 4 ^ e1 * (4 ^ (e1 * ((K + 1) / 2)) * 4 ^ ((2 * n) / 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2n_pow)
        _ = 4 ^ (e1 + e1 * ((K + 1) / 2) + (2 * n) / 3) := by rw [pow_add, pow_add, mul_assoc]
    have hexp_lt : e1 + e1 * ((K + 1) / 2) + (2 * n) / 3 < n := by
      have h4e1 : 4 * e1 ≤ K := Nat.mul_div_le K 4
      have h2k1 : 2 * ((K + 1) / 2) ≤ K + 1 := Nat.mul_div_le (K + 1) 2
      have h3n2 : 3 * ((2 * n) / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
      have hprod_ek : 8 * (e1 * ((K + 1) / 2)) ≤ K * (K + 1) := by
        calc 8 * (e1 * ((K + 1) / 2)) = (4 * e1) * (2 * ((K + 1) / 2)) := by ring
          _ ≤ K * (K + 1) := Nat.mul_le_mul h4e1 h2k1
      nlinarith
    exact (Nat.pow_lt_pow_right (by norm_num : 1 < 4) hexp_lt).not_ge h4n_le

theorem exists_boundedNextPrimeClamp {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∃ C : BoundedNextPrimeClamp, C.anchor.p_curr = p := by
  obtain ⟨q_wit, hq_pr, h_gt, h_le⟩ := (kummer_centralBinomial_bertrand_witness (q := 2) (by linarith : 1 ≤ p)).2
  set S_pr := (Finset.Icc (p + 1) (2 * p)).filter Nat.Prime
  have hne : S_pr.Nonempty := ⟨q_wit, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt h_gt, h_le⟩, hq_pr⟩⟩
  set p_next := S_pr.min' hne
  obtain ⟨hp_icc, hp_next_pr⟩ := Finset.mem_filter.mp (Finset.min'_mem S_pr hne)
  obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
  have hp_lt_2p : p_next < 2 * p := lt_of_le_of_ne hp_hi fun heq => by
    have h2_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_next_pr).mp ⟨p, heq⟩
    linarith
  refine ⟨{ anchor :=
              { p_curr := p
                p_next := p_next
                h_curr_prime := hp
                h_next_prime := hp_next_pr
                h_lt := hp_lo
                h_adjacent := fun m hm_lo hm_hi hm_pr => ?_ }
            h_bertrand := hp_lt_2p }, rfl⟩
  have hm_in : m ∈ S_pr := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hm_lo, hm_hi.le.trans hp_hi⟩, hm_pr⟩
  exact (not_le_of_gt hm_hi) (Finset.min'_le S_pr m hm_in)

/-- `Step240`: Universal square-onset primality & next-prime connection (`n < B^2` clearing primes `< B` certifies `n ∈ UnifiedPrimeCarrier` and `Ω(n) = 1`). -/
theorem generalized_square_onset_primality_and_omega_one {n B : ℕ}
    (hn2 : 2 ≤ n) (h_sq : n < B ^ 2)
    (h_clear : ∀ p : ℕ, Nat.Prime p → p < B → ¬ (p ∣ n)) :
    n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 1 := by
  have hn_pr : Nat.Prime n := by
    by_contra hnp
    set p := n.minFac
    have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
    set k := n / p
    have hmul : p * k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hk2 : 2 ≤ k := by
      have hk1 : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
      exact (eq_or_lt_of_le hk1).elim (fun h1 => False.elim (hnp (by rw [← hmul, ← h1, mul_one]; exact hp_pr))) Nat.succ_le_of_lt
    have hp_le_k : p ≤ k := by
      have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
      exact (Nat.minFac_le_of_dvd hkm_pr.two_le (by rw [← hmul]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) p)).trans
        (Nat.minFac_le (by linarith))
    have hp_lt_B : p < B := by
      by_contra hge
      have hB_le : B * B ≤ p * p := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      have hpp_le : p * p ≤ n := (Nat.mul_le_mul_left p hp_le_k).trans hmul.le
      nlinarith [sq B]
    exact h_clear p hp_pr hp_lt_B (Nat.minFac_dvd n)
  refine ⟨hn_pr, ?_⟩
  have hsupp : primeDivisorSupport n = {n} := by
    ext q; rw [Finset.mem_singleton, mem_primeDivisorSupport_iff (by linarith)]
    exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hn_pr).mp hd, by rintro rfl; exact ⟨hn_pr, dvd_refl q⟩⟩
  have hv1 : eDepthExec n n = 1 :=
    eDepthExec_eq_of_pow_dvd (by linarith) hn_pr (by rw [pow_one])
      (fun hd => by have hle := Nat.le_of_dvd (by linarith) hd; rw [pow_succ, pow_one] at hle; nlinarith)
  unfold bigOmega; rw [hsupp, Finset.sum_singleton, hv1]

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules
