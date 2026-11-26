module

public import Topologies.ModularSignatures
public import Topologies.Domains.PvenDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.PrimeModularSignatures

@[expose] public section

/-- **Prime Modular Signature (`PMS`):** exact restriction of `FullModularSignature` onto prime fibers `p`. -/
def PrimeModularSignature (n : ℕ) (p : {p : ℕ // Nat.Prime p}) : ModularTopologies.QRCoordinate :=
  ModularSignatures.FullModularSignature n p.1

/-- **Proper Prime-Modular Zero Set `P_0^*(n) = {p prime : p < n ∧ p ∣ n}` (`2026-10-05` §8).** -/
def properPMSZeroSet (n : ℕ) : Finset ℕ :=
  (ModularSignatures.properFMSZeroSet n).filter
    (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)

/-- **Structured FMS \ PMS Composite Zero-Fiber Excess Set (`2026-10-05` §16):**
    All proper **composite** moduli `m < n` at which `FullModularSignature n m` has zero residual. -/
def compositeZeroFiberSet (n : ℕ) : Finset ℕ :=
  ModularSignatures.properFMSZeroSet n \ properPMSZeroSet n

/-- **Full/Prime Zero Surplus `Σ_0(n) = |F_0^*(n)| - |P_0^*(n)|` (`2026-10-05` §8):** -/
def fmsPmsZeroSurplus (n : ℕ) : ℕ :=
  (ModularSignatures.properFMSZeroSet n).card - (properPMSZeroSet n).card

/-- First-primorial prefix primes `P_Lower = {2, 3, 5}` (`p < 6 = P_2#`) and mod-12 unit rails `{1, 5, 7, 11}`. -/
def lowerPrefixPrimesFinset : Finset ℕ := {2, 3, 5}
def mod12UnitRailsFinset : Finset ℕ := {1, 5, 7, 11}

theorem primeModularSignature_eq_restriction (n : ℕ) (p : {p : ℕ // Nat.Prime p}) :
    PrimeModularSignature n p = ModularSignatures.FullModularSignature n p.1 := rfl

theorem mem_properPMSZeroSet_iff {n m : ℕ} :
    m ∈ properPMSZeroSet n ↔ m ∈ ModularSignatures.properFMSZeroSet n ∧ Nat.Prime m := by
  unfold properPMSZeroSet
  rw [Finset.mem_filter, beq_iff_eq]
  refine and_congr_right fun hm => ?_
  have hm2 : 2 ≤ m := (ModularSignatures.mem_properFMSZeroSet_iff.mp hm).1
  exact (Domains.PvenDomains.c04_prime_iff_unit_terminal hm2).1.symm

private theorem properPMSZeroSet_eq_primeDivisorSupport_of_composite {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    properPMSZeroSet n = Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n := by
  ext p
  rw [mem_properPMSZeroSet_iff, ModularSignatures.mem_properFMSZeroSet_iff,
    Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)]
  constructor
  · exact fun ⟨⟨_, _, hdvd⟩, hp⟩ => ⟨hp, hdvd⟩
  · rintro ⟨hp, hdvd⟩
    have hle : p ≤ n := Nat.le_of_dvd (by linarith) hdvd
    have hne : p ≠ n := fun heq => h_comp (heq ▸ hp)
    exact ⟨⟨hp.two_le, lt_of_le_of_ne hle hne, hdvd⟩, hp⟩

/-- `T6`: For composite `n ≥ 4`, `|P_0^*(n)| = ω(n)` and `Σ_0(n) = (compositeZeroFiberSet n).card = τ(n) - 2 - ω(n)`. -/
theorem t6_properPMSZeroSet_card_eq_smallOmega_of_composite {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    (properPMSZeroSet n).card = Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
    fmsPmsZeroSurplus n = (compositeZeroFiberSet n).card ∧
    fmsPmsZeroSurplus n + 2 + Domains.ExactExponentDomains_PrimeEx.smallOmega n =
      Domains.ExactExponentDomains_PrimeEx.divisorCountTau n := by
  have hpms_eq := properPMSZeroSet_eq_primeDivisorSupport_of_composite hn h_comp
  have hcard_pms : (properPMSZeroSet n).card = Domains.ExactExponentDomains_PrimeEx.smallOmega n := by
    unfold Domains.ExactExponentDomains_PrimeEx.smallOmega
    rw [hpms_eq]
  have hsub : properPMSZeroSet n ⊆ ModularSignatures.properFMSZeroSet n :=
    Finset.filter_subset _ _
  have h_union : compositeZeroFiberSet n ∪ properPMSZeroSet n = ModularSignatures.properFMSZeroSet n :=
    Finset.sdiff_union_of_subset hsub
  have h_disj : Disjoint (compositeZeroFiberSet n) (properPMSZeroSet n) :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have h_add : (compositeZeroFiberSet n).card + (properPMSZeroSet n).card =
      (ModularSignatures.properFMSZeroSet n).card := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union]
  have hsurp_eq : fmsPmsZeroSurplus n = (compositeZeroFiberSet n).card := by
    unfold fmsPmsZeroSurplus
    exact (Nat.eq_sub_of_add_eq h_add).symm
  have ht7 := ModularSignatures.t7_properFMSZeroSet_card_add_two_eq_tau hn
  refine ⟨hcard_pms, hsurp_eq, ?_⟩
  rw [hsurp_eq, ← hcard_pms]
  linarith

private theorem pow_two_gt_add_two : ∀ k : ℕ, 3 ≤ k → k + 2 < 2 ^ k := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 3 := ⟨k - 3, (Nat.sub_add_cancel hk).symm⟩
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hprev := ih (Nat.le_add_left 3 d)
    have hpow : 2 ^ (d + 1 + 3) = 2 * 2 ^ (d + 3) := by ring
    rw [hpow]
    exact Nat.lt_of_succ_le (by
      have := Nat.succ_le_of_lt hprev
      linarith)

private theorem eDepth_pos_of_mem {n p : ℕ} (hn1 : 1 ≤ n)
    (hp : p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n) :
    1 ≤ Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  obtain ⟨hpr, hdvd⟩ :=
    (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp
  obtain ⟨_, hnot⟩ :=
    Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hpr.two_le
  by_contra h0
  have he0 : Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 0 := Nat.eq_zero_of_not_pos h0
  rw [he0, zero_add, pow_one] at hnot
  exact hnot hdvd

/-- **`T8` (Semiprime Zero-Surplus Theorem — `2026-10-05` §§8, 20):**
    For any composite `n ≥ 4`, `fmsPmsZeroSurplus n = 0 ↔ bigOmega n = 2`. -/
theorem t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    fmsPmsZeroSurplus n = 0 ↔ Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2 := by
  have hn1 : 1 ≤ n := by linarith
  obtain ⟨_, _, ht6⟩ := t6_properPMSZeroSet_card_eq_smallOmega_of_composite hn h_comp
  have hsurp0_iff :
      fmsPmsZeroSurplus n = 0 ↔
        Domains.ExactExponentDomains_PrimeEx.divisorCountTau n =
          Domains.ExactExponentDomains_PrimeEx.smallOmega n + 2 := by
    constructor <;> intro h <;> linarith
  rw [hsurp0_iff]
  set S := Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n
  have hS_nonempty : S.Nonempty := by
    refine ⟨n.minFac,
      (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
  rcases eq_or_lt_of_le hS_pos with hcard1 | hcard_gt1
  · obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hcard1.symm
    unfold Domains.ExactExponentDomains_PrimeEx.divisorCountTau
      Domains.ExactExponentDomains_PrimeEx.smallOmega
      Domains.ExactExponentDomains_PrimeEx.bigOmega
    change (∏ q ∈ S, (Domains.ExactExponentDomains_PrimeEx.eDepthExec n q + 1) = S.card + 2) ↔
      (∑ q ∈ S, Domains.ExactExponentDomains_PrimeEx.eDepthExec n q = 2)
    rw [hpS, Finset.prod_singleton, Finset.card_singleton, Finset.sum_singleton]
    constructor <;> intro h <;> linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard_gt1) with hcard2 | hcard_gt2
    · obtain ⟨p, q, hpq, hpqS⟩ := Finset.card_eq_two.mp hcard2.symm
      have hp_mem : p ∈ S := by rw [hpqS]; simp
      have hq_mem : q ∈ S := by rw [hpqS]; simp
      have hep : 1 ≤ Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := eDepth_pos_of_mem hn1 hp_mem
      have heq : 1 ≤ Domains.ExactExponentDomains_PrimeEx.eDepthExec n q := eDepth_pos_of_mem hn1 hq_mem
      have hp_not_q : p ∉ ({q} : Finset ℕ) := Finset.notMem_singleton.mpr hpq
      unfold Domains.ExactExponentDomains_PrimeEx.divisorCountTau
        Domains.ExactExponentDomains_PrimeEx.smallOmega
        Domains.ExactExponentDomains_PrimeEx.bigOmega
      change (∏ r ∈ S, (Domains.ExactExponentDomains_PrimeEx.eDepthExec n r + 1) = S.card + 2) ↔
        (∑ r ∈ S, Domains.ExactExponentDomains_PrimeEx.eDepthExec n r = 2)
      rw [hpqS, Finset.prod_insert hp_not_q, Finset.prod_singleton,
        Finset.card_insert_of_notMem hp_not_q, Finset.card_singleton,
        Finset.sum_insert hp_not_q, Finset.sum_singleton]
      constructor
      · intro hprod4
        by_contra hsum_ne2
        have hsum_ge3 :
            3 ≤ Domains.ExactExponentDomains_PrimeEx.eDepthExec n p +
              Domains.ExactExponentDomains_PrimeEx.eDepthExec n q :=
          Nat.succ_le_of_lt (lt_of_le_of_ne (by linarith) (Ne.symm hsum_ne2))
        nlinarith
      · intro hsum2
        have hp1 : Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 1 := by linarith
        have hq1 : Domains.ExactExponentDomains_PrimeEx.eDepthExec n q = 1 := by linarith
        rw [hp1, hq1]
        rfl
    · have hcard3 : 3 ≤ S.card := Nat.succ_le_of_lt hcard_gt2
      have htau_ge : 2 ^ S.card ≤ Domains.ExactExponentDomains_PrimeEx.divisorCountTau n := by
        unfold Domains.ExactExponentDomains_PrimeEx.divisorCountTau
        calc
          2 ^ S.card = ∏ _p ∈ S, 2 := by simp
          _ ≤ ∏ p ∈ S, (Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) := by
            refine Finset.prod_le_prod fun p hp => ?_
            have := eDepth_pos_of_mem hn1 hp
            linarith
      have htau_gt :
          Domains.ExactExponentDomains_PrimeEx.smallOmega n + 2 <
            Domains.ExactExponentDomains_PrimeEx.divisorCountTau n :=
        lt_of_lt_of_le (pow_two_gt_add_two S.card hcard3) htau_ge
      have hbig_ge3 : 3 ≤ Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
        unfold Domains.ExactExponentDomains_PrimeEx.bigOmega
        calc
          3 ≤ S.card := hcard3
          _ = ∑ _p ∈ S, 1 := by simp
          _ ≤ ∑ p ∈ S, Domains.ExactExponentDomains_PrimeEx.eDepthExec n p :=
            Finset.sum_le_sum fun p hp => eDepth_pos_of_mem hn1 hp
      constructor
      · intro h_eq
        exact absurd h_eq (ne_of_gt htau_gt)
      · intro h_eq2
        linarith

theorem prime_two_three_five : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 := by
  norm_num

theorem prime_mod_twelve_mem_unitRails {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p % 12 ∈ mod12UnitRailsFinset := by
  have hp_ne2 : p ≠ 2 := by linarith
  have hp_ne3 : p ≠ 3 := by linarith
  have hnd2 : ¬ (2 ∣ p) := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  have hnd3 : ¬ (3 ∣ p) := fun h => hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  set r := p % 12
  have hdm : 12 * (p / 12) + r = p := Nat.div_add_mod p 12
  have hmod2 : r % 2 ≠ 0 := by
    intro h0
    apply hnd2
    rw [← hdm]
    exact dvd_add ⟨6 * (p / 12), by ring⟩ (Nat.dvd_of_mod_eq_zero h0)
  have hmod3 : r % 3 ≠ 0 := by
    intro h0
    apply hnd3
    rw [← hdm]
    exact dvd_add ⟨4 * (p / 12), by ring⟩ (Nat.dvd_of_mod_eq_zero h0)
  have hlt12 : r < 12 := Nat.mod_lt p (by norm_num)
  unfold mod12UnitRailsFinset
  -- Exhaust r ∈ 0..11 by bounded step elimination
  rcases eq_or_lt_of_le (Nat.zero_le r) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod3; norm_num at hmod3
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod3; norm_num at hmod3
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exfalso; rw [← h] at hmod2; norm_num at hmod2
  have h11 : r = 11 := le_antisymm (Nat.lt_succ_iff.mp hlt12) (Nat.succ_le_of_lt h)
  rw [h11]; simp

theorem sole_mod_twelve_violators {p : ℕ} (hp : Nat.Prime p) :
    p % 12 ∉ mod12UnitRailsFinset ↔ p = 2 ∨ p = 3 := by
  constructor
  · intro hnot
    by_contra hne23
    have hne2 : p ≠ 2 := fun h => hne23 (Or.inl h)
    have hne3 : p ≠ 3 := fun h => hne23 (Or.inr h)
    have hp2 : 2 ≤ p := hp.two_le
    have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp2 hne2.symm)
    have hp4 : 4 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp3 hne3.symm)
    have hp_ne4 : p ≠ 4 := fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp)
    have hp5 : 5 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp4 hp_ne4.symm)
    exact hnot (prime_mod_twelve_mem_unitRails hp hp5)
  · rintro (rfl | rfl) <;> simp [mod12UnitRailsFinset]

end

end ExactFlickerTheorem.Topologies.PrimeModularSignatures
