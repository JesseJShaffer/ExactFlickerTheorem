module

public import Topologies.Domains.PvenDomains
public import Topologies.ModularTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource

@[expose] public section

/-- Constructive factorial `n!` without external tactic dependencies. -/
def factorialExec : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factorialExec n

/-- Derived first-owner generators up to `N`: `{d ∈ [2, N] | IsFirstOwner d d}` (no prime table assumed). -/
def derivedGeneratorFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun d => Topologies.Domains.PvenDomains.IsFirstOwner d d)

/-- Constructive primorial `P#(N) = ∏_{d ∈ derivedGeneratorFinset N} d` derived purely from first-ownership. -/
def primorialUpTo (N : ℕ) : ℕ :=
  ∏ d ∈ derivedGeneratorFinset N, d

/-- Global set of relational first-owner generators `{d : ℕ | IsFirstOwner d d}`. -/
def RelationalFirstOwnerGeneratorSet : Set ℕ :=
  {d : ℕ | Topologies.Domains.PvenDomains.IsFirstOwner d d}

/-- **Integer/Factorial-Cutoff Next-Prime Predicate `P_{next}(N) = min {q > N : Prime q}`:**
    Explicitly supports the second indexing convention alongside prime-indexed `P(n+1)`
    (e.g. `P(5) = 11 → P(6) = 13`, whereas at factorial cutoff `N = 10`, `P_{next}(10) = 11`). -/
def IsNextPrimeAboveCutoff (N q : ℕ) : Prop :=
  Nat.Prime q ∧ N < q ∧ ∀ m : ℕ, N < m → m < q → ¬ Nat.Prime m

/-- **`FactorialDerivedGenerators` Low/High Partition & Pure-`ℚ` First-Owner Plane Density (`Native Prime Gen` §§4–5, 8):** -/
def lowOwnerGenerators (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec N)).filter
    (fun d => (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N d).Nonempty)

def derivedGeneratorsLowHigh (N : ℕ) : Finset ℕ :=
  lowOwnerGenerators N ∪ Topologies.Domains.PvenDomains.highStageSurvivorSet N

def firstOwnerDensityQ (p : ℕ) : ℚ :=
  (1 / (p : ℚ)) * ∏ q ∈ derivedGeneratorFinset (p - 1), (1 - 1 / (q : ℚ))

theorem isFirstOwner_self_iff_prime {d : ℕ} :
    Topologies.Domains.PvenDomains.IsFirstOwner d d ↔ Nat.Prime d := by
  unfold Topologies.Domains.PvenDomains.IsFirstOwner
  constructor
  · rintro ⟨hd2, _, hno⟩
    by_contra hnp
    have hm_prime : Nat.Prime d.minFac := Nat.minFac_prime (by linarith)
    have hm_lt : d.minFac < d := by
      by_contra hge
      have h_eq : d.minFac = d :=
        le_antisymm (Nat.minFac_le (by linarith)) (Nat.le_of_not_gt hge)
      exact hnp (h_eq ▸ hm_prime)
    exact hno d.minFac hm_prime.two_le hm_lt (Nat.minFac_dvd d)
  · intro hp
    refine ⟨hp.two_le, dvd_refl d, ?_⟩
    intro j hj2 hj_lt hdvd
    rcases hp.eq_one_or_self_of_dvd j hdvd with rfl | rfl <;> linarith

theorem factorialExec_pos_and_dvd (N : ℕ) :
    1 ≤ factorialExec N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → k ∣ factorialExec N := by
  induction N with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro k hk1 hk0
    linarith
  | succ n ih =>
    obtain ⟨hpos, hdvd⟩ := ih
    refine ⟨Nat.mul_pos (Nat.succ_pos n) hpos, ?_⟩
    intro k hk1 hkle
    unfold factorialExec
    rcases eq_or_lt_of_le hkle with rfl | hklt
    · exact dvd_mul_right (n + 1) _
    · exact dvd_mul_of_dvd_right (hdvd k hk1 (Nat.lt_succ_iff.mp hklt)) (n + 1)

theorem mem_derivedGeneratorFinset_iff_prime {N d : ℕ} :
    d ∈ derivedGeneratorFinset N ↔ d ≤ N ∧ Nat.Prime d := by
  unfold derivedGeneratorFinset
  simp only [Finset.mem_filter, Finset.mem_Icc, isFirstOwner_self_iff_prime]
  exact ⟨fun ⟨⟨_, hdN⟩, hp⟩ => ⟨hdN, hp⟩, fun ⟨hdN, hp⟩ => ⟨⟨hp.two_le, hdN⟩, hp⟩⟩

theorem primorialUpTo_pos (N : ℕ) : 1 ≤ primorialUpTo N := by
  unfold primorialUpTo
  apply Nat.pos_of_ne_zero
  rw [Finset.prod_ne_zero_iff]
  intro d hd
  exact (mem_derivedGeneratorFinset_iff_prime.mp hd).2.ne_zero

private theorem prime_dvd_finset_prod_of_primes {S : Finset ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hS : ∀ q ∈ S, Nat.Prime q) :
    (p ∣ ∏ q ∈ S, q) ↔ p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, Finset.mem_insert,
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    rw [Nat.prime_dvd_prime_iff_eq hp ha_prime]

theorem prime_dvd_primorialUpTo_iff {N p : ℕ} (hp : Nat.Prime p) :
    p ∣ primorialUpTo N ↔ p ≤ N := by
  unfold primorialUpTo
  rw [prime_dvd_finset_prod_of_primes hp (fun q hq => (mem_derivedGeneratorFinset_iff_prime.mp hq).2),
    mem_derivedGeneratorFinset_iff_prime]
  exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩

private theorem prime_dvd_factorialExec_iff {N p : ℕ} (hp : Nat.Prime p) :
    p ∣ factorialExec N ↔ p ≤ N := by
  constructor
  · induction N with
    | zero =>
      intro hdvd
      exact absurd hdvd hp.not_dvd_one
    | succ n ih =>
      unfold factorialExec
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact (ih h2).trans (Nat.le_succ n)
  · intro hpN
    exact (factorialExec_pos_and_dvd N).2 p hp.pos hpN

private theorem not_coprime_iff_exists_prime_dvd {a b : ℕ} (_hb : 1 ≤ b) :
    ¬ Nat.Coprime a b ↔ ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b := by
  constructor
  · intro hnc
    have hg_ne1 : Nat.gcd a b ≠ 1 := hnc
    let p := (Nat.gcd a b).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
    have hp_dvd_g : p ∣ Nat.gcd a b := Nat.minFac_dvd (Nat.gcd a b)
    exact ⟨p, hp, dvd_trans hp_dvd_g (Nat.gcd_dvd_left a b),
      dvd_trans hp_dvd_g (Nat.gcd_dvd_right a b)⟩
  · rintro ⟨p, hp, hpa, hpb⟩ hcop
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)

theorem factorial_unitCoset_eq_primorial_unitCoset (N n : ℕ) :
    Nat.Coprime n (factorialExec N) ↔ Nat.Coprime n (primorialUpTo N) := by
  rw [← not_iff_not,
    not_coprime_iff_exists_prime_dvd (factorialExec_pos_and_dvd N).1,
    not_coprime_iff_exists_prime_dvd (primorialUpTo_pos N)]
  constructor
  · rintro ⟨p, hp, hpn, hpf⟩
    exact ⟨p, hp, hpn, (prime_dvd_primorialUpTo_iff hp).mpr ((prime_dvd_factorialExec_iff hp).mp hpf)⟩
  · rintro ⟨p, hp, hpn, hpp⟩
    exact ⟨p, hp, hpn, (prime_dvd_factorialExec_iff hp).mpr ((prime_dvd_primorialUpTo_iff hp).mp hpp)⟩

theorem euclid_factorial_succ_minFac_gt (N : ℕ) :
    let q := (factorialExec N + 1).minFac
    Nat.Prime q ∧ N < q := by
  dsimp only
  have hf_pos := (factorialExec_pos_and_dvd N).1
  have hne1 : factorialExec N + 1 ≠ 1 := by linarith
  have hq : Nat.Prime (factorialExec N + 1).minFac := Nat.minFac_prime hne1
  refine ⟨hq, ?_⟩
  by_contra hle
  have hq_le : (factorialExec N + 1).minFac ≤ N := Nat.le_of_not_gt hle
  have hdvd_f : (factorialExec N + 1).minFac ∣ factorialExec N :=
    (factorialExec_pos_and_dvd N).2 _ hq.pos hq_le
  have hdvd_s : (factorialExec N + 1).minFac ∣ factorialExec N + 1 :=
    Nat.minFac_dvd (factorialExec N + 1)
  obtain ⟨u, hu⟩ := hdvd_f
  obtain ⟨v, hv⟩ := hdvd_s
  have huv : u < v := by
    by_contra hge
    have hm : (factorialExec N + 1).minFac * v ≤ (factorialExec N + 1).minFac * u :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_gt hge)
    linarith
  have hdvd1 : (factorialExec N + 1).minFac ∣ 1 := by
    refine ⟨v - u, ?_⟩
    have hmul :
        (factorialExec N + 1).minFac * (v - u) + (factorialExec N + 1).minFac * u =
          (factorialExec N + 1).minFac * v := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.le_of_lt huv)]
    linarith
  exact hq.not_dvd_one hdvd1

theorem exists_unique_nextPrimeAboveCutoff (N : ℕ) :
    ∃! q : ℕ, IsNextPrimeAboveCutoff N q := by
  have hex := Nat.exists_infinite_primes (N + 1)
  set q := Nat.find hex
  obtain ⟨hq_ge, hq_prime⟩ := Nat.find_spec hex
  have hq_valid : IsNextPrimeAboveCutoff N q := by
    refine ⟨hq_prime, Nat.lt_of_succ_le hq_ge, ?_⟩
    intro m hNm hmq hm_prime
    exact Nat.find_min hex hmq ⟨Nat.succ_le_of_lt hNm, hm_prime⟩
  refine ⟨q, hq_valid, ?_⟩
  intro y hy
  rcases lt_trichotomy y q with hlt | rfl | hgt
  · exfalso
    exact hq_valid.2.2 y hy.2.1 hlt hy.1
  · rfl
  · exfalso
    exact hy.2.2 q hq_valid.2.1 hgt hq_valid.1

theorem nextPrimeAboveCutoff_ten_eq_eleven :
    IsNextPrimeAboveCutoff 10 11 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hm2
  linarith

private theorem isqrtExec_le_self (N : ℕ) :
    Topologies.Domains.NaturalNumbers.isqrtExec N ≤ N := by
  obtain ⟨hlo, _⟩ := Topologies.Domains.NaturalNumbers.isqrtExec_spec N
  rcases eq_or_lt_of_le (Nat.zero_le (Topologies.Domains.NaturalNumbers.isqrtExec N)) with h0 | hpos
  · rw [← h0]; exact Nat.zero_le N
  · calc
      Topologies.Domains.NaturalNumbers.isqrtExec N
          ≤ Topologies.Domains.NaturalNumbers.isqrtExec N *
              Topologies.Domains.NaturalNumbers.isqrtExec N :=
        Nat.le_mul_of_pos_right _ hpos
      _ ≤ N := hlo

private theorem prod_primes_dvd_iff_forall_dvd {D : Finset ℕ} {k : ℕ}
    (hD : ∀ q ∈ D, Nat.Prime q) :
    (∏ q ∈ D, q) ∣ k ↔ ∀ q ∈ D, q ∣ k := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    have hr_prime : Nat.Prime r := hD r (Finset.mem_insert_self r s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hr, Finset.forall_mem_insert, ← ih hs_prime]
    constructor
    · intro hdvd
      exact ⟨dvd_trans (dvd_mul_right r _) hdvd, dvd_trans (dvd_mul_left _ r) hdvd⟩
    · rintro ⟨hrk, hsk⟩
      have hcop : Nat.Coprime r (∏ q ∈ s, q) := by
        apply hr_prime.coprime_iff_not_dvd.mpr
        intro hdvd_prod
        have hmem := (prime_dvd_finset_prod_of_primes hr_prime hs_prime).mp hdvd_prod
        exact hr hmem
      exact hcop.mul_dvd_of_dvd_of_dvd hrk hsk

private theorem sum_powerset_neg_one_pow (T : Finset ℕ) :
    (∑ D ∈ T.powerset, (-1 : ℤ) ^ D.card) = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          (∑ D ∈ s.powerset.image (insert a), (-1 : ℤ) ^ D.card) =
            -(∑ D ∈ s.powerset, (-1 : ℤ) ^ D.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          have haD : a ∉ D := fun hmem => ha ((Finset.mem_powerset.mp hD) hmem)
          rw [Finset.card_insert_of_notMem haD, pow_succ]
          ring
        · intro D₁ hD₁ D₂ hD₂ heq
          have ha₁ : a ∉ D₁ := fun hmem => ha ((Finset.mem_powerset.mp hD₁) hmem)
          have ha₂ : a ∉ D₂ := fun hmem => ha ((Finset.mem_powerset.mp hD₂) hmem)
          have her := congrArg (fun X => X.erase a) heq
          rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at her
      rw [himg, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro D hD₁ hD₂
      obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hD₂
      exact ha ((Finset.mem_powerset.mp hD₁) (Finset.mem_insert_self a E))

private theorem card_multiples_in_Icc (M d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card = M / d := by
  have h_bij :
      (Finset.Icc 1 M).filter (fun k => d ∣ k) =
        (Finset.Icc 1 (M / d)).map ⟨fun t => d * t, fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, ⟨t, rfl⟩⟩
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have htz : t = 0 := Nat.eq_zero_of_not_pos ht0
        rw [htz, mul_zero] at hk1
        linarith
      have ht_le : t ≤ M / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      exact ⟨t, ⟨ht1, ht_le⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht_le⟩, rfl⟩
      have hmul_le : d * t ≤ M := by
        have := (Nat.le_div_iff_mul_le hd).mp ht_le
        linarith
      exact ⟨⟨Nat.mul_pos hd ht1, hmul_le⟩, dvd_mul_right d t⟩
  rw [h_bij, Finset.card_map, Nat.card_Icc, Nat.add_sub_cancel]

private theorem density_telescope_all (B : ℕ) :
    (∑ q ∈ derivedGeneratorFinset B, firstOwnerDensityQ q) =
      1 - ∏ q ∈ derivedGeneratorFinset B, (1 - 1 / (q : ℚ)) := by
  induction B with
  | zero =>
    have hemp : derivedGeneratorFinset 0 = ∅ := by
      ext d
      rw [mem_derivedGeneratorFinset_iff_prime]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hd0 hp
      have := hp.two_le
      linarith
    rw [hemp, Finset.sum_empty, Finset.prod_empty, sub_self]
  | succ b ih =>
    by_cases hpb : Nat.Prime (b + 1)
    · have h_ins : derivedGeneratorFinset (b + 1) = insert (b + 1) (derivedGeneratorFinset b) := by
        ext q
        rw [mem_derivedGeneratorFinset_iff_prime, Finset.mem_insert,
          mem_derivedGeneratorFinset_iff_prime]
        constructor
        · rintro ⟨hqle, hqp⟩
          rcases eq_or_lt_of_le hqle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hqp⟩
        · rintro (rfl | ⟨hqb, hqp⟩)
          · exact ⟨le_rfl, hpb⟩
          · exact ⟨hqb.trans (Nat.le_succ b), hqp⟩
      have h_notin : b + 1 ∉ derivedGeneratorFinset b := by
        rw [mem_derivedGeneratorFinset_iff_prime]
        intro h
        linarith [h.1]
      rw [h_ins, Finset.sum_insert h_notin, Finset.prod_insert h_notin, ih]
      unfold firstOwnerDensityQ
      simp only [Nat.add_sub_cancel]
      ring
    · have h_same : derivedGeneratorFinset (b + 1) = derivedGeneratorFinset b := by
        ext q
        rw [mem_derivedGeneratorFinset_iff_prime, mem_derivedGeneratorFinset_iff_prime]
        constructor
        · rintro ⟨hqle, hqp⟩
          rcases eq_or_lt_of_le hqle with rfl | hlt
          · exact absurd hqp hpb
          · exact ⟨Nat.lt_succ_iff.mp hlt, hqp⟩
        · rintro ⟨hqb, hqp⟩
          exact ⟨hqb.trans (Nat.le_succ b), hqp⟩
      rw [h_same, ih]

/-- **`FactorialDerivedGenerators` Low/High Split, Primorial Product, Owner Inclusion–Exclusion & Density Telescope (`Native Prime Gen` §§4–6, 8):** -/
theorem derivedGenerators_low_high_partition_and_owner_counting
    {N B p m : ℕ} (hN2 : 2 ≤ N) (hp : Nat.Prime p) (_hpN : p ≤ N) :
    let P_lt := derivedGeneratorFinset (p - 1)
    Disjoint (lowOwnerGenerators N) (Topologies.Domains.PvenDomains.highStageSurvivorSet N) ∧
    derivedGeneratorsLowHigh N = derivedGeneratorFinset N ∧
    primorialUpTo N =
      (∏ d ∈ lowOwnerGenerators N, d) *
        (∏ q ∈ Topologies.Domains.PvenDomains.highStageSurvivorSet N, q) ∧
    (∑ d ∈ Finset.Icc 2 N, (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N d).card) = N - 1 ∧
    N - 1 =
      (derivedGeneratorFinset N).card +
        (∑ q ∈ derivedGeneratorFinset N,
          ((Topologies.Domains.PvenDomains.firstOwnerLayerFinset N q).card - 1)) ∧
    (p < m → Topologies.Domains.PvenDomains.IsFirstOwner m p → p * p ≤ m) ∧
    ((Topologies.Domains.PvenDomains.firstOwnerLayerFinset N p).card : ℤ) =
      (∑ D ∈ P_lt.powerset,
        ((-1 : ℤ) ^ D.card) * ((N / (p * ∏ q ∈ D, q) : ℕ) : ℤ)) ∧
    (∑ q ∈ derivedGeneratorFinset B, firstOwnerDensityQ q) =
      1 - ∏ q ∈ derivedGeneratorFinset B, (1 - 1 / (q : ℚ)) := by
  dsimp only
  set P_lt := derivedGeneratorFinset (p - 1)
  have h_low_iff : ∀ d : ℕ,
      d ∈ lowOwnerGenerators N ↔
        2 ≤ d ∧ d ≤ Topologies.Domains.NaturalNumbers.isqrtExec N ∧ Nat.Prime d := by
    intro d
    unfold lowOwnerGenerators
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd2, hd_sqrt⟩, hne⟩
      have hdN : d ≤ N := hd_sqrt.trans (isqrtExec_le_self N)
      exact ⟨hd2, hd_sqrt,
        (Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hd2 hdN le_rfl).2.2.mp hne⟩
    · rintro ⟨hd2, hd_sqrt, hdp⟩
      have hdN : d ≤ N := hd_sqrt.trans (isqrtExec_le_self N)
      exact ⟨⟨hd2, hd_sqrt⟩,
        (Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hd2 hdN le_rfl).2.2.mpr hdp⟩
  have h_disj : Disjoint (lowOwnerGenerators N) (Topologies.Domains.PvenDomains.highStageSurvivorSet N) := by
    rw [Finset.disjoint_left]
    intro d hlow hhigh
    obtain ⟨_, hd_le, _⟩ := (h_low_iff d).mp hlow
    rw [Topologies.Domains.PvenDomains.c12_highStageSurvivorSet_eq_primes_above_sqrt] at hhigh
    obtain ⟨_, hd_gt, _⟩ := Finset.mem_filter.mp hhigh
    exact (Nat.not_lt_of_ge hd_le) hd_gt
  have h_lh_eq : derivedGeneratorsLowHigh N = derivedGeneratorFinset N := by
    ext d
    unfold derivedGeneratorsLowHigh
    rw [Finset.mem_union, h_low_iff,
      Topologies.Domains.PvenDomains.c12_highStageSurvivorSet_eq_primes_above_sqrt,
      Finset.mem_filter, Finset.mem_Icc, mem_derivedGeneratorFinset_iff_prime]
    constructor
    · rintro (⟨_, hd_sqrt, hdp⟩ | ⟨⟨_, hdN⟩, _, hdp⟩)
      · exact ⟨hd_sqrt.trans (isqrtExec_le_self N), hdp⟩
      · exact ⟨hdN, hdp⟩
    · rintro ⟨hdN, hdp⟩
      rcases le_or_gt d (Topologies.Domains.NaturalNumbers.isqrtExec N) with hle | hgt
      · exact Or.inl ⟨hdp.two_le, hle, hdp⟩
      · exact Or.inr ⟨⟨hdp.two_le, hdN⟩, hgt, hdp⟩
  have h_prim_prod :
      primorialUpTo N =
        (∏ d ∈ lowOwnerGenerators N, d) *
          (∏ q ∈ Topologies.Domains.PvenDomains.highStageSurvivorSet N, q) := by
    unfold primorialUpTo
    rw [← h_lh_eq]
    unfold derivedGeneratorsLowHigh
    exact Finset.prod_union h_disj
  have h_sum_layers :
      (∑ d ∈ Finset.Icc 2 N, (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N d).card) = N - 1 := by
    have h_biu :
        (Finset.Icc 2 N).biUnion (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N) =
          Finset.Icc 2 N := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨d, ⟨hd2, hdN⟩, hx_mem⟩
        have hx2 : 2 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_mem).1).1
        have hxN := ((Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hd2 hdN hx2).1.mp hx_mem).1
        exact ⟨hx2, hxN⟩
      · rintro ⟨hx2, hxN⟩
        set d := Topologies.Domains.PvenDomains.unitYV4 x
        obtain ⟨hyd, _, _⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2
        have hd_eq : d = x.minFac := hyd
        have hd2 : 2 ≤ d := hd_eq.symm ▸ (Nat.minFac_prime (by linarith)).two_le
        have hdN : d ≤ N := (hd_eq.symm ▸ Nat.minFac_le (by linarith)).trans hxN
        refine ⟨d, ⟨hd2, hdN⟩, ?_⟩
        exact (Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hd2 hdN hx2).1.mpr ⟨hxN, rfl⟩
    have h_pdisj :
        Set.PairwiseDisjoint (↑(Finset.Icc 2 N) : Set ℕ)
          (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N) := by
      intro d hd j _ hdj
      obtain ⟨hd2, hdN⟩ := Finset.mem_Icc.mp hd
      exact (Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws hd2 hdN le_rfl).2.1 hdj
    have hcard_eq := Finset.card_biUnion h_pdisj
    rw [h_biu, Nat.card_Icc] at hcard_eq
    have hNsub : N + 1 - 2 = N - 1 := by
      have : N - 1 + 1 = N := Nat.sub_add_cancel (by linarith)
      exact Nat.sub_eq_of_eq_add (by linarith)
    exact hcard_eq.symm.trans hNsub
  have h_sum_primes :
      N - 1 =
        (derivedGeneratorFinset N).card +
          (∑ q ∈ derivedGeneratorFinset N,
            ((Topologies.Domains.PvenDomains.firstOwnerLayerFinset N q).card - 1)) := by
    have h_split := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N)
      (fun d => Topologies.Domains.PvenDomains.IsFirstOwner d d)
      (fun d => (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N d).card)).symm
    change (∑ d ∈ Finset.Icc 2 N, _) =
      (∑ d ∈ derivedGeneratorFinset N, _) + _ at h_split
    have h_comp_zero :
        (∑ d ∈ (Finset.Icc 2 N).filter
          (fun d => ¬ Topologies.Domains.PvenDomains.IsFirstOwner d d),
            (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N d).card) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hd_icc, hnot⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd2, hdN⟩ := Finset.mem_Icc.mp hd_icc
      rw [isFirstOwner_self_iff_prime] at hnot
      rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      intro hne
      exact hnot ((Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hd2 hdN le_rfl).2.2.mp hne)
    rw [h_sum_layers, h_comp_zero, add_zero] at h_split
    have h_pos_each :
        ∀ q ∈ derivedGeneratorFinset N,
          1 ≤ (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N q).card := by
      intro q hq
      obtain ⟨hqN, hqp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hq
      exact Finset.card_pos.mpr
        ((Topologies.Domains.PvenDomains.c08_c10_ownerLayer_laws (j := 0) hqp.two_le hqN le_rfl).2.2.mpr hqp)
    have h_add_one :
        (∑ q ∈ derivedGeneratorFinset N,
          (Topologies.Domains.PvenDomains.firstOwnerLayerFinset N q).card) =
        ∑ q ∈ derivedGeneratorFinset N,
          (1 + ((Topologies.Domains.PvenDomains.firstOwnerLayerFinset N q).card - 1)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have h1 := h_pos_each q hq
      exact (Nat.add_sub_of_le h1).symm
    rw [h_split, h_add_one, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h_sq_act : p < m → Topologies.Domains.PvenDomains.IsFirstOwner m p → p * p ≤ m := by
    intro hpm hown
    obtain ⟨_, ⟨k, rfl⟩, hno⟩ := hown
    have hk_gt1 : 1 < k := by
      by_contra hle1
      have hk_le : k ≤ 1 := Nat.le_of_not_gt hle1
      have hmul : p * k ≤ p * 1 := Nat.mul_le_mul_left p hk_le
      linarith
    have hkm_prime : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
    have hkm_dvd : k.minFac ∣ p * k := dvd_mul_of_dvd_right (Nat.minFac_dvd k) p
    have hp_le_km : p ≤ k.minFac := by
      by_contra hlt
      exact hno k.minFac hkm_prime.two_le (Nat.lt_of_not_ge hlt) hkm_dvd
    have hp_le_k : p ≤ k := hp_le_km.trans (Nat.minFac_le (by linarith))
    exact Nat.mul_le_mul_left p hp_le_k
  have h_ie :
      ((Topologies.Domains.PvenDomains.firstOwnerLayerFinset N p).card : ℤ) =
        (∑ D ∈ P_lt.powerset,
          ((-1 : ℤ) ^ D.card) * ((N / (p * ∏ q ∈ D, q) : ℕ) : ℤ)) := by
    let M := N / p
    let U := (Finset.Icc 1 M).filter (fun k => ∀ q ∈ P_lt, ¬ (q ∣ k))
    have h_layer_bij :
        Topologies.Domains.PvenDomains.firstOwnerLayerFinset N p =
          U.map ⟨fun k => p * k, fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h⟩ := by
      ext x
      simp only [Finset.mem_map]
      unfold Topologies.Domains.PvenDomains.firstOwnerLayerFinset
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hx2, hxN⟩, ⟨_, ⟨k, rfl⟩, hno⟩⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
          rw [hkz, mul_zero] at hx2
          linarith
        have hkM : k ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
        refine ⟨k, ?_, rfl⟩
        unfold U
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hk1, hkM⟩, ?_⟩
        intro q hq hqk
        obtain ⟨hq_le, hqp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hq
        have hq_lt_p : q < p := by
          have := Nat.sub_add_cancel hp.pos
          linarith
        exact hno q hqp.two_le hq_lt_p (dvd_mul_of_dvd_right hqk p)
      · rintro ⟨k, hkU, rfl⟩
        unfold U at hkU
        simp only [Finset.mem_filter, Finset.mem_Icc] at hkU
        obtain ⟨⟨hk1, hkM⟩, hno_q⟩ := hkU
        have hpk2 : 2 ≤ p * k := calc
          2 ≤ p * 1 := by linarith [hp.two_le]
          _ ≤ p * k := Nat.mul_le_mul_left p hk1
        have hpkN : p * k ≤ N := by
          have := (Nat.le_div_iff_mul_le hp.pos).mp hkM
          linarith
        refine ⟨⟨hpk2, hpkN⟩, ⟨hp.two_le, dvd_mul_right p k, ?_⟩⟩
        intro j hj2 hj_lt hjpk
        have hjm_prime : Nat.Prime j.minFac := Nat.minFac_prime (by linarith)
        have hjm_lt : j.minFac < p := lt_of_le_of_lt (Nat.minFac_le (by linarith)) hj_lt
        have hjm_le : j.minFac ≤ p - 1 := by
          have := Nat.sub_add_cancel hp.pos
          linarith
        have hjm_mem : j.minFac ∈ P_lt :=
          mem_derivedGeneratorFinset_iff_prime.mpr ⟨hjm_le, hjm_prime⟩
        have hjm_dvd_pk : j.minFac ∣ p * k := dvd_trans (Nat.minFac_dvd j) hjpk
        rcases hjm_prime.dvd_mul.mp hjm_dvd_pk with hjp | hjk
        · have heq := (Nat.prime_dvd_prime_iff_eq hjm_prime hp).mp hjp
          linarith
        · exact hno_q j.minFac hjm_mem hjk
    rw [h_layer_bij, Finset.card_map]
    have hPlt_prime : ∀ q ∈ P_lt, Nat.Prime q :=
      fun q hq => (mem_derivedGeneratorFinset_iff_prime.mp hq).2
    have hrhs_rw :
        (∑ D ∈ P_lt.powerset,
          ((-1 : ℤ) ^ D.card) * ((N / (p * ∏ q ∈ D, q) : ℕ) : ℤ)) =
        ∑ D ∈ P_lt.powerset,
          ∑ k ∈ Finset.Icc 1 M,
            if D ⊆ P_lt.filter (fun q => q ∣ k) then (-1 : ℤ) ^ D.card else 0 := by
      refine Finset.sum_congr rfl fun D hD => ?_
      have hD_sub := Finset.mem_powerset.mp hD
      have hD_prime : ∀ q ∈ D, Nat.Prime q := fun q hq => hPlt_prime q (hD_sub hq)
      have hd_pos : 1 ≤ ∏ q ∈ D, q := by
        apply Nat.pos_of_ne_zero
        rw [Finset.prod_ne_zero_iff]
        exact fun q hq => (hD_prime q hq).ne_zero
      rw [← Nat.div_div_eq_div_mul N p (∏ q ∈ D, q)]
      change ((-1 : ℤ) ^ D.card) * ((M / (∏ q ∈ D, q) : ℕ) : ℤ) = _
      rw [← card_multiples_in_Icc M (∏ q ∈ D, q) hd_pos]
      have h_sub_iff : ∀ k : ℕ,
          ((∏ q ∈ D, q) ∣ k) ↔ D ⊆ P_lt.filter (fun q => q ∣ k) := by
        intro k
        rw [prod_primes_dvd_iff_forall_dvd hD_prime, Finset.subset_iff]
        constructor
        · intro hall q hq
          exact Finset.mem_filter.mpr ⟨hD_sub hq, hall q hq⟩
        · intro hsub q hq
          exact (Finset.mem_filter.mp (hsub hq)).2
      have h_card_sum :
          (((Finset.Icc 1 M).filter (fun k => (∏ q ∈ D, q) ∣ k)).card : ℤ) =
            ∑ k ∈ Finset.Icc 1 M, if D ⊆ P_lt.filter (fun q => q ∣ k) then (1 : ℤ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hsub : D ⊆ P_lt.filter (fun q => q ∣ k)
        · have hdvd := (h_sub_iff k).mpr hsub
          simp [hdvd, hsub]
        · have hndvd : ¬ ((∏ q ∈ D, q) ∣ k) := fun hd => hsub ((h_sub_iff k).mp hd)
          simp [hndvd, hsub]
      rw [h_card_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hsub : D ⊆ P_lt.filter (fun q => q ∣ k) <;> simp [hsub]
    rw [hrhs_rw, Finset.sum_comm]
    have h_inner :
        (∑ x ∈ Finset.Icc 1 M,
          ∑ y ∈ P_lt.powerset,
            if y ⊆ P_lt.filter (fun q => q ∣ x) then (-1 : ℤ) ^ y.card else 0) =
        ∑ x ∈ Finset.Icc 1 M,
          if P_lt.filter (fun q => q ∣ x) = ∅ then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      set T := P_lt.filter (fun q => q ∣ k)
      have hT_sub : T.powerset ⊆ P_lt.powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      have h_restrict :
          (∑ y ∈ P_lt.powerset, if y ⊆ T then (-1 : ℤ) ^ y.card else 0) =
            ∑ y ∈ T.powerset, (-1 : ℤ) ^ y.card := by
        rw [← Finset.sum_subset hT_sub]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.mem_powerset] at hy
          simp [hy]
        · intro y _ hy_not
          rw [Finset.mem_powerset] at hy_not
          simp [hy_not]
      rw [h_restrict, sum_powerset_neg_one_pow]
    rw [h_inner]
    unfold U
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_empty_iff : P_lt.filter (fun q => q ∣ k) = ∅ ↔ ∀ q ∈ P_lt, ¬ (q ∣ k) := by
      rw [Finset.filter_eq_empty_iff]
    by_cases hall : ∀ q ∈ P_lt, ¬ (q ∣ k)
    · have hemp := h_empty_iff.mpr hall
      simp only [hemp, eq_true hall, ↓reduceIte, Nat.cast_one]
    · have hne : P_lt.filter (fun q => q ∣ k) ≠ ∅ := fun hemp => hall (h_empty_iff.mp hemp)
      simp only [hne, eq_false hall, ↓reduceIte, Nat.cast_zero]
  exact ⟨h_disj, h_lh_eq, h_prim_prod, h_sum_layers, h_sum_primes,
    h_sq_act, h_ie, density_telescope_all B⟩

end

end ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
