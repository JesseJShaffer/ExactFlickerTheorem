module

public import Topologies.Domains.PvenDomains
public import Topologies.CoordinateGridTopology
public import PrimePulseGenerator.FTDMPrimeSourceGenerator

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PvenDefinitions

@[expose] public section

/-- Disjoint first-owned composite P-ven layer `V_q^{comp}(N) = {m ∈ [2, N] | q < m ∧ unitYV4 m = q}`. -/
def disjointOwnedCompositePven (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun m => q < m ∧ Topologies.Domains.PvenDomains.unitYV4 m = q)

/-- `PureP(k)` slice (`P-2, P-3, ...`) inside `V_q(N)`: squarefree `k`-prime products with `LPF = q`. -/
def ownedPurePkSlice (N q k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun m =>
    Topologies.Domains.PvenDomains.unitYV4 m = q ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta m = 0 ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega m = k)

/-- `GPF ≤ p` smooth physical position polynomial `Φ_{p, U}(x) = ∑_{1 ≤ n ≤ U, ∀ r ∈ primeDivisorSupport n, r ≤ p} x^n` (`1 ≤ n ≤ U` so `n = 1` contributes `X^1`, `PseudoExactSpeciesDefinitions` eq. 355). -/
noncomputable def gpfSmoothPositionPoly (p U : ℕ) : Polynomial ℤ :=
  ∑ n ∈ (Finset.Icc 1 U).filter (fun m =>
      ∀ r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m, r ≤ p),
    (Polynomial.X : Polynomial ℤ) ^ n

open Classical in
theorem disjointOwnedCompositePven_partition (N : ℕ) :
    let P_sqrt := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec N)).filter Nat.Prime
    (Finset.Icc 2 N) \ (P_sqrt.biUnion (disjointOwnedCompositePven N)) =
      (Finset.Icc 2 N).filter (fun p => p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
  dsimp only
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter,
    disjointOwnedCompositePven]
  change (_ ∧ _) ↔ (_ ∧ Nat.Prime m)
  constructor
  · rintro ⟨⟨hm2, hmN⟩, hnot⟩
    refine ⟨⟨hm2, hmN⟩, ?_⟩
    by_contra hnp
    obtain ⟨hym, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hm2
    obtain ⟨_, hmin_sqrt⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hm2 hnp
    have hm_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
    have hsqrt_mono :
        Topologies.Domains.NaturalNumbers.isqrtExec m ≤
          Topologies.Domains.NaturalNumbers.isqrtExec N := by
      have hsq :
          Topologies.Domains.NaturalNumbers.isqrtExec m *
            Topologies.Domains.NaturalNumbers.isqrtExec m ≤ N :=
        ((Topologies.Domains.NaturalNumbers.isqrtExec_spec m).1).trans hmN
      by_contra hgt
      have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hsq))
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
    have hlt_m : m.minFac < m := by
      by_contra hge
      have heq : m.minFac = m := le_antisymm (Nat.minFac_le (by linarith)) (Nat.le_of_not_gt hge)
      exact hnp (heq ▸ hm_pr)
    apply hnot
    exact ⟨m.minFac, ⟨⟨hm_pr.two_le, hmin_sqrt.trans hsqrt_mono⟩, hm_pr⟩, ⟨hm2, hmN⟩, hlt_m, hym⟩
  · rintro ⟨⟨hm2, hmN⟩, hmp⟩
    refine ⟨⟨hm2, hmN⟩, ?_⟩
    rintro ⟨q, _, _, hqm, hyq⟩
    obtain ⟨hym, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hm2
    have hqm_eq : q = m := hyq.symm.trans (hym.trans hmp.minFac_eq)
    exact (ne_of_lt hqm) hqm_eq

private def smoothSet (b U : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter (fun m =>
    ∀ r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m, r ≤ b)

private theorem poly_sum_comp {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Polynomial ℤ) (g : Polynomial ℤ) :
    (∑ a ∈ S, f a).comp g = ∑ a ∈ S, (f a).comp g := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

/-- `PseudoExactSpeciesDefinitions` §12 eq. (355): Exact GPF-shell physical position recurrence `Φ_{q, U}(x) = Φ_{p, U}(x) + ∑_{e ≥ 1, q^e ≤ U} Φ_{p, ⌊U/q^e⌋}(x^{q^e})`. -/
theorem gpfSmoothPositionPoly_next_prime_recurrence {p q U : ℕ}
    (hp_lt : p < q) (hq : Nat.Prime q)
    (h_adj : ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) :
    gpfSmoothPositionPoly q U =
      gpfSmoothPositionPoly p U +
        ∑ e ∈ (Finset.Icc 1 U).filter (fun e => q ^ e ≤ U),
          (gpfSmoothPositionPoly p (U / (q ^ e))).comp ((Polynomial.X : Polynomial ℤ) ^ (q ^ e)) := by
  unfold gpfSmoothPositionPoly
  change (∑ n ∈ smoothSet q U, (Polynomial.X : Polynomial ℤ) ^ n) =
    (∑ n ∈ smoothSet p U, (Polynomial.X : Polynomial ℤ) ^ n) +
      ∑ e ∈ (Finset.Icc 1 U).filter (fun e => q ^ e ≤ U),
        (∑ k ∈ smoothSet p (U / (q ^ e)), (Polynomial.X : Polynomial ℤ) ^ k).comp
          ((Polynomial.X : Polynomial ℤ) ^ (q ^ e))
  have h_not_dvd_split :
      (smoothSet q U).filter (fun n => ¬ (q ∣ n)) = smoothSet p U := by
    ext n
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1, hnU⟩, hle_q⟩, hnot_q⟩
      refine ⟨⟨hn1, hnU⟩, ?_⟩
      intro r hr_mem
      have hr_le_q : r ≤ q := hle_q r hr_mem
      obtain ⟨hr_pr, hr_dvd⟩ :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hr_mem
      have hr_ne_q : r ≠ q := fun heq => hnot_q (heq ▸ hr_dvd)
      have hr_lt_q : r < q := lt_of_le_of_ne hr_le_q hr_ne_q
      by_contra hgt_p
      exact h_adj r (Nat.lt_of_not_ge hgt_p) hr_lt_q hr_pr
    · rintro ⟨⟨hn1, hnU⟩, hle_p⟩
      refine ⟨⟨⟨hn1, hnU⟩, fun r hr => (hle_p r hr).trans (le_of_lt hp_lt)⟩, ?_⟩
      intro hq_dvd
      have hq_mem : q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hq, hq_dvd⟩
      exact (Nat.not_lt_of_ge (hle_p q hq_mem)) hp_lt
  have h_split := (Finset.sum_filter_add_sum_filter_not (smoothSet q U)
    (fun n => q ∣ n) (fun n => (Polynomial.X : Polynomial ℤ) ^ n)).symm
  rw [h_not_dvd_split, add_comm] at h_split
  rw [h_split]
  congr 1
  set E_set := (Finset.Icc 1 U).filter (fun e => q ^ e ≤ U)
  have h_rhs_sigma :
      (∑ e ∈ E_set,
        (∑ k ∈ smoothSet p (U / (q ^ e)), (Polynomial.X : Polynomial ℤ) ^ k).comp
          ((Polynomial.X : Polynomial ℤ) ^ (q ^ e))) =
      ∑ ek ∈ E_set.sigma (fun e => smoothSet p (U / (q ^ e))),
        (Polynomial.X : Polynomial ℤ) ^ (ek.2 * q ^ ek.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [poly_sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
  rw [h_rhs_sigma]
  have h_pow_gt : ∀ e : ℕ, e < q ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ']
      have h1 : 1 ≤ q ^ e := Nat.one_le_pow e q hq.pos
      have h2 : 2 * q ^ e ≤ q * q ^ e := Nat.mul_le_mul_right (q ^ e) hq.two_le
      linarith
  refine Finset.sum_bij
    (fun n _ => ⟨Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q,
      n / q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q⟩)
    ?_ ?_ ?_ ?_
  · intro n hn
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨⟨hn1, hnU⟩, hle_q⟩, hq_dvd⟩
    set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
    obtain ⟨hqe_dvd, hqe_not⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hq.two_le
    change q ^ e ∣ n at hqe_dvd
    change ¬ (q ^ (e + 1) ∣ n) at hqe_not
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
      rw [he0, zero_add, pow_one] at hqe_not
      exact hqe_not hq_dvd
    have hqe_le_U : q ^ e ≤ U := (Nat.le_of_dvd hn1 hqe_dvd).trans hnU
    have he_le_U : e ≤ U := (le_of_lt (h_pow_gt e)).trans hqe_le_U
    set k := n / q ^ e
    have hmul : q ^ e * k = n := Nat.mul_div_cancel' hqe_dvd
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hkz, mul_zero] at hmul
      linarith
    have hk_le : k ≤ U / q ^ e :=
      (Nat.le_div_iff_mul_le (pow_pos hq.pos e)).mpr (by linarith)
    have hq_not_k : ¬ (q ∣ k) := by
      intro hqk
      apply hqe_not
      rw [pow_succ]
      conv_rhs => rw [← hmul]
      exact mul_dvd_mul_left (q ^ e) hqk
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le_U⟩, hqe_le_U⟩, ?_⟩
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk1, hk_le⟩, ?_⟩
    intro r hr_mem
    obtain ⟨hr_pr, hr_dvd_k⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hk1).mp hr_mem
    have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_k ⟨q ^ e, by linarith⟩
    have hr_mem_n : r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hr_pr, hr_dvd_n⟩
    have hr_le_q : r ≤ q := hle_q r hr_mem_n
    have hr_ne_q : r ≠ q := fun heq => hq_not_k (heq ▸ hr_dvd_k)
    by_contra hgt_p
    exact h_adj r (Nat.lt_of_not_ge hgt_p) (lt_of_le_of_ne hr_le_q hr_ne_q) hr_pr
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨he_eq, hk_eq⟩
    have hk_val :
        n₁ / q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n₁ q =
          n₂ / q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n₂ q := by
      simpa [he_eq] using hk_eq
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    obtain ⟨hd₁, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn₁.1.1.1 hq.two_le
    obtain ⟨hd₂, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn₂.1.1.1 hq.two_le
    have hm₁ := Nat.mul_div_cancel' hd₁
    have hm₂ := Nat.mul_div_cancel' hd₂
    rw [← hm₁, ← hm₂, hk_val, he_eq]
  · rintro ⟨e, k⟩ hek
    rw [Finset.mem_sigma] at hek
    rcases hek with ⟨he_mem, hk_mem⟩
    simp only [E_set, Finset.mem_filter, Finset.mem_Icc] at he_mem
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hk_mem
    rcases he_mem with ⟨⟨he1, _⟩, hqe_le_U⟩
    rcases hk_mem with ⟨⟨hk1, hk_le⟩, hk_smooth⟩
    have hmul_le_U : k * q ^ e ≤ U :=
      (Nat.le_div_iff_mul_le (pow_pos hq.pos e)).mp hk_le
    have hmul_pos : 1 ≤ k * q ^ e := Nat.mul_pos hk1 (pow_pos hq.pos e)
    have hq_not_k : ¬ (q ∣ k) := by
      intro hqk
      have hq_mem : q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport k :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hk1).mpr ⟨hq, hqk⟩
      exact (Nat.not_lt_of_ge (hk_smooth q hq_mem)) hp_lt
    have he_k0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec k q = 0 := by
      obtain ⟨hdk, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hk1 hq.two_le
      by_contra hpos
      exact hq_not_k (dvd_trans (dvd_pow_self q hpos) hdk)
    have he_qe : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ e) q = e := by
      obtain ⟨hdq, hnq⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (pow_pos hq.pos e) hq.two_le
      apply le_antisymm
      · by_contra hgt
        have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hdvd_pow : q ^ (e + 1) ∣ q ^ e := dvd_trans (pow_dvd_pow q hle) hdq
        have hpow_le : q ^ (e + 1) ≤ q ^ e := Nat.le_of_dvd (pow_pos hq.pos e) hdvd_pow
        have hpow_lt : q ^ e < q ^ (e + 1) := by
          rw [pow_succ]
          exact lt_mul_of_one_lt_right (pow_pos hq.pos e) hq.one_lt
        exact (Nat.not_lt_of_ge hpow_le) hpow_lt
      · by_contra hgt
        have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        exact hnq (pow_dvd_pow q hle)
    have he_prod : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (k * q ^ e) q = e := by
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hk1 (pow_pos hq.pos e) hq,
        he_k0, he_qe, zero_add]
    refine ⟨k * q ^ e, ?_, ?_⟩
    · simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hmul_pos, hmul_le_U⟩, ?_⟩, ?_⟩
      · intro r hr_mem
        obtain ⟨hr_pr, hr_dvd⟩ :=
          (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hmul_pos).mp hr_mem
        rcases hr_pr.dvd_mul.mp hr_dvd with hrk | hrqe
        · have hrm : r ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport k :=
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hk1).mpr ⟨hr_pr, hrk⟩
          exact (hk_smooth r hrm).trans (le_of_lt hp_lt)
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr_pr hq).mp (hr_pr.dvd_of_dvd_pow hrqe))
      · exact dvd_mul_of_dvd_right (dvd_pow_self q (by linarith)) k
    · ext
      · exact he_prod
      · simp [he_prod, Nat.mul_div_left k (pow_pos hq.pos e)]
  · intro n hn
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨hd, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn.1.1.1 hq.two_le
    dsimp only
    rw [mul_comm, Nat.mul_div_cancel' hd]

end

end ExactFlickerTheorem.ExactSpecies.PvenDefinitions
