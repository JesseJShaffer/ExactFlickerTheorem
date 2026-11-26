module

public import ExactSpecies.SixRail_EvenSpecies
public import Operations.MUR.MURmaxWindowRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships

@[expose] public section

/-- Canonical midpoint `midpointOf E := E / 2` for even target `E = 2 * M`. -/
def midpointOf (E : ℕ) : ℕ := E / 2

/-- **`P_n+1` Part II Version 12 (`ExactGapSaturationTesting` — New-Prime Midpoint-Activation Wave & Saturation Deficit):**
    For ordered odd primes `Q : List ℕ` (`3 = Q_1 < Q_2 < ... < Q_j < Q_{j+1}`), `midpointGenerationWave Q_next prevOddPrimes`
    is `{(Q_next + q_i) / 2 | q_i ∈ prevOddPrimes ∪ {Q_next}}`, and `midpointSaturationDeficit Q_curr C_curr := (Q_curr - 2) - C_curr.card`
    counts uncovered integer midpoints in `[3, Q_curr]`. -/
def midpointGenerationWave (Q_next : ℕ) (prevOddPrimes : Finset ℕ) : Finset ℕ :=
  (insert Q_next prevOddPrimes).image (fun q_i => (Q_next + q_i) / 2)

def midpointSaturationDeficit (Q_curr : ℕ) (C_curr : Finset ℕ) : ℕ :=
  (Q_curr - 2) - C_curr.card

/-- **Certified Midpoint Wave-Activation Witness (`v1.7.0` `#098 → #113` Carrier Handoff):**
    Packages an upper odd prime `q_next ∈ UnifiedPrimeCarrier` (`3 ≤ q_next`) and a lower odd-prime pool
    `prevOddPrimes` (`∀ p ∈ prevOddPrimes, p ∈ UnifiedPrimeCarrier ∧ 3 ≤ p ∧ p < q_next`) whose generation wave
    `midpointGenerationWave q_next prevOddPrimes` activates midpoint `M` (covering both off-diagonal `p < M < q_next`
    and diagonal `p = q_next = M`). -/
structure MidpointWaveActivationWitness (M : ℕ) where
  q_next : ℕ
  prevOddPrimes : Finset ℕ
  hq_prime : q_next ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  hq_ge3 : 3 ≤ q_next
  h_prev_primes : ∀ p ∈ prevOddPrimes,
    p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧ 3 ≤ p ∧ p < q_next
  h_mem_wave : M ∈ midpointGenerationWave q_next prevOddPrimes

private theorem odd_of_prime_ge3 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
  · exfalso
    have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)
    linarith
  · exact h1

private theorem two_mul_half_odd_sum {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    2 * ((a + b) / 2) = a + b := by
  have heven : (a + b) % 2 = 0 := by rw [Nat.add_mod, ha, hb]
  have hd := Nat.div_add_mod (a + b) 2
  rw [heven, Nat.add_zero] at hd
  exact hd

theorem even_eq_two_mul_midpointOf {E : ℕ} (hEven : E % 2 = 0) :
    2 * midpointOf E = E := by
  unfold midpointOf
  have hd := Nat.div_add_mod E 2
  rw [hEven, Nat.add_zero] at hd
  exact hd

theorem odd_candidate_radius_parity_law {M r : ℕ} (hr : r < M) :
    (M - r) % 2 = 1 ↔ (M + r) % 2 = 1 ∧ r % 2 ≠ M % 2 := by
  have hsub : M - r + r = M := Nat.sub_add_cancel (le_of_lt hr)
  have hsum : M + r = (M - r) + 2 * r := by linarith
  have hmod_eq : (M + r) % 2 = (M - r) % 2 := by
    rw [hsum, Nat.add_mul_mod_self_left]
  rw [hmod_eq]
  constructor
  · intro h1
    refine ⟨h1, ?_⟩
    intro heq
    have hm := congrArg (· % 2) hsub
    rw [Nat.add_mod, h1, heq] at hm
    rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
    · rw [hm0] at hm; norm_num at hm
    · rw [hm1] at hm; norm_num at hm
  · exact fun h => h.1

theorem midpoint_prime_immediate_goldbach {M : ℕ} (hp : Nat.Prime M) :
    Nat.Prime M ∧ M + M = 2 * M :=
  ⟨hp, (two_mul M).symm⟩

/-- **Exact Odd-Pair Membership Law on `midpointGenerationWave` (`v1.7.0` Repair 1):** -/
theorem mem_midpointGenerationWave_iff_pair_sum
    {Q_next M : ℕ} (prevOddPrimes : Finset ℕ)
    (hQ_odd : Q_next % 2 = 1)
    (h_prev_odd : ∀ p ∈ prevOddPrimes, p % 2 = 1) :
    M ∈ midpointGenerationWave Q_next prevOddPrimes ↔
      ∃ p ∈ insert Q_next prevOddPrimes, p + Q_next = 2 * M := by
  unfold midpointGenerationWave
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp_mem, hdiv⟩
    have hp_odd : p % 2 = 1 := by
      rcases Finset.mem_insert.mp hp_mem with rfl | hp_in
      · exact hQ_odd
      · exact h_prev_odd p hp_in
    have h2 := two_mul_half_odd_sum hQ_odd hp_odd
    exact ⟨p, hp_mem, by linarith⟩
  · rintro ⟨p, hp_mem, hsum⟩
    refine ⟨p, hp_mem, ?_⟩
    have h2 : Q_next + p = 2 * M := by linarith
    rw [h2, Nat.mul_div_right M Nat.two_pos]

/-- **Prime-Pair Extraction from `MidpointWaveActivationWitness` (`v1.7.0` Repair 1):** -/
theorem midpointWaveActivation_recovers_prime_pair
    {M : ℕ} (W : MidpointWaveActivationWitness M) :
    ∃ p ∈ insert W.q_next W.prevOddPrimes,
      p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      W.q_next ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      3 ≤ p ∧ p ≤ M ∧ M ≤ W.q_next ∧ p + W.q_next = 2 * M := by
  have hQ_odd : W.q_next % 2 = 1 := odd_of_prime_ge3 W.hq_prime W.hq_ge3
  have h_prev_odd : ∀ p ∈ W.prevOddPrimes, p % 2 = 1 := fun p hp =>
    let ⟨hpp, hp3, _⟩ := W.h_prev_primes p hp
    odd_of_prime_ge3 hpp hp3
  obtain ⟨p, hp_mem, hsum⟩ :=
    (mem_midpointGenerationWave_iff_pair_sum W.prevOddPrimes hQ_odd h_prev_odd).mp W.h_mem_wave
  have hp_spec :
      p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      3 ≤ p ∧ p ≤ W.q_next := by
    rcases Finset.mem_insert.mp hp_mem with rfl | hp_in
    · exact ⟨W.hq_prime, W.hq_ge3, le_rfl⟩
    · obtain ⟨hpp, hp3, hplt⟩ := W.h_prev_primes p hp_in
      exact ⟨hpp, hp3, le_of_lt hplt⟩
  obtain ⟨hpp, hp3, hp_le_q⟩ := hp_spec
  exact ⟨p, hp_mem, hpp, W.hq_prime, hp3, by linarith, by linarith, hsum⟩

/-- **Certified `P_{n+1}` Cutoff Specialization Constructing `MidpointWaveActivationWitness` (`v1.7.0` Repair 1):** -/
theorem midpointWaveActivation_of_nextPrimeAboveCutoff
    {Q_prev q_next M : ℕ} (hQ : 2 ≤ Q_prev)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff Q_prev q_next)
    (h_mem : M ∈ midpointGenerationWave q_next ((Finset.Icc 3 Q_prev).filter Nat.Prime)) :
    ∃ W : MidpointWaveActivationWitness M,
      W.q_next = q_next ∧ W.prevOddPrimes = (Finset.Icc 3 Q_prev).filter Nat.Prime := by
  refine ⟨{
    q_next := q_next
    prevOddPrimes := (Finset.Icc 3 Q_prev).filter Nat.Prime
    hq_prime := hq_next.1
    hq_ge3 := by have := hq_next.2.1; linarith
    h_prev_primes := fun p hp => by
      obtain ⟨h_icc, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3, hp_le⟩ := Finset.mem_Icc.mp h_icc
      exact ⟨hpp, hp3, lt_of_le_of_lt hp_le hq_next.2.1⟩
    h_mem_wave := h_mem
  }, rfl, rfl⟩

/-- **`P_n+1` Part II Version 12 (New-Prime Midpoint Coverage & Deficit Recurrence `D_{j+1} - D_j = (Q_{j+1} - Q_j) - (j + 1) + O_{j+1}`):** -/
theorem newPrime_midpoint_activation_and_deficit_transition
    {Q_j Q_next : ℕ} (prevOddPrimes C_j : Finset ℕ)
    (hQj : 3 ≤ Q_j)
    (h_odd_prev : ∀ q ∈ prevOddPrimes, 3 ≤ q ∧ q % 2 = 1 ∧ q ≤ Q_j)
    (hQ_next : 3 ≤ Q_next ∧ Q_next % 2 = 1 ∧ Q_j < Q_next)
    (hC_sub : C_j ⊆ Finset.Icc 3 Q_j) :
    let B_next := midpointGenerationWave Q_next prevOddPrimes
    let A_next := (B_next \ C_j).card
    let O_next := (B_next ∩ C_j).card
    let C_next := C_j ∪ B_next
    B_next.card = prevOddPrimes.card + 1 ∧
    A_next + O_next = prevOddPrimes.card + 1 ∧
    C_next.card = C_j.card + A_next ∧
    C_next ⊆ Finset.Icc 3 Q_next ∧
    (midpointSaturationDeficit Q_next C_next : ℤ) - (midpointSaturationDeficit Q_j C_j : ℤ) =
      ((Q_next : ℤ) - (Q_j : ℤ)) - ((prevOddPrimes.card + 1 : ℕ) : ℤ) + (O_next : ℤ) := by
  dsimp only
  set B_next := midpointGenerationWave Q_next prevOddPrimes
  set A_next := (B_next \ C_j).card
  set O_next := (B_next ∩ C_j).card
  set C_next := C_j ∪ B_next
  have hQ_not_mem : Q_next ∉ prevOddPrimes := fun hmem => by
    have hle := (h_odd_prev Q_next hmem).2.2
    linarith [hQ_next.2.2]
  have hinj : Set.InjOn (fun q_i => (Q_next + q_i) / 2) (↑(insert Q_next prevOddPrimes) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    have hodd1 : q1 % 2 = 1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq1) with rfl | h1
      · exact hQ_next.2.1
      · exact (h_odd_prev q1 h1).2.1
    have hodd2 : q2 % 2 = 1 := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq2) with rfl | h2
      · exact hQ_next.2.1
      · exact (h_odd_prev q2 h2).2.1
    have hsum1 := two_mul_half_odd_sum hQ_next.2.1 hodd1
    have hsum2 := two_mul_half_odd_sum hQ_next.2.1 hodd2
    change (Q_next + q1) / 2 = (Q_next + q2) / 2 at heq
    linarith
  have hB_card : B_next.card = prevOddPrimes.card + 1 := by
    unfold B_next midpointGenerationWave
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem hQ_not_mem]
  have hAO_sum : A_next + O_next = prevOddPrimes.card + 1 := by
    have hpart : (B_next \ C_j) ∪ (B_next ∩ C_j) = B_next := Finset.sdiff_union_inter B_next C_j
    have hdisj : Disjoint (B_next \ C_j) (B_next ∩ C_j) := Finset.disjoint_sdiff_inter B_next C_j
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hpart] at hc
    linarith
  have hC_card : C_next.card = C_j.card + A_next := by
    have hunion : C_next = C_j ∪ (B_next \ C_j) := (Finset.union_sdiff_self_eq_union).symm
    have hdisj : Disjoint C_j (B_next \ C_j) := disjoint_sdiff_self_right
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hB_sub : B_next ⊆ Finset.Icc 3 Q_next := by
    intro m hm
    obtain ⟨q, hq_ins, rfl⟩ := Finset.mem_image.mp hm
    have hq_bounds : 3 ≤ q ∧ q ≤ Q_next := by
      rcases Finset.mem_insert.mp hq_ins with rfl | hq_in
      · exact ⟨hQ_next.1, le_rfl⟩
      · exact ⟨(h_odd_prev q hq_in).1, (h_odd_prev q hq_in).2.2.trans (le_of_lt hQ_next.2.2)⟩
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le Nat.two_pos).mpr (by linarith)
    · exact Nat.div_le_of_le_mul (by linarith)
  have hC_next_sub : C_next ⊆ Finset.Icc 3 Q_next := by
    refine Finset.union_subset ?_ hB_sub
    intro x hx
    obtain ⟨hx3, hxQ⟩ := Finset.mem_Icc.mp (hC_sub hx)
    exact Finset.mem_Icc.mpr ⟨hx3, hxQ.trans (le_of_lt hQ_next.2.2)⟩
  have hCj_le : C_j.card ≤ Q_j - 2 := by
    have hc := Finset.card_le_card hC_sub
    rw [Nat.card_Icc] at hc
    have hsub : Q_j + 1 - 3 = Q_j - 2 :=
      Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (by linarith : 2 ≤ Q_j)])
    rwa [hsub] at hc
  have hCn_le : C_next.card ≤ Q_next - 2 := by
    have hc := Finset.card_le_card hC_next_sub
    rw [Nat.card_Icc] at hc
    have hQ3 : 3 ≤ Q_next := hQ_next.1
    have hsub : Q_next + 1 - 3 = Q_next - 2 :=
      Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (by linarith : 2 ≤ Q_next)])
    rwa [hsub] at hc
  refine ⟨hB_card, hAO_sum, hC_card, hC_next_sub, ?_⟩
  unfold midpointSaturationDeficit
  have hQj2 : 2 ≤ Q_j := by linarith
  have hQn2 : 2 ≤ Q_next := by linarith [hQ_next.1]
  have hd_j : (Q_j - 2 - C_j.card) + C_j.card + 2 = Q_j := by
    linarith [Nat.sub_add_cancel hCj_le, Nat.sub_add_cancel hQj2]
  have hd_n : (Q_next - 2 - C_next.card) + C_next.card + 2 = Q_next := by
    linarith [Nat.sub_add_cancel hCn_le, Nat.sub_add_cancel hQn2]
  have hd_jZ : ((Q_j - 2 - C_j.card : ℕ) : ℤ) + (C_j.card : ℤ) + 2 = (Q_j : ℤ) := by
    exact_mod_cast hd_j
  have hd_nZ : ((Q_next - 2 - C_next.card : ℕ) : ℤ) + (C_next.card : ℤ) + 2 = (Q_next : ℤ) := by
    exact_mod_cast hd_n
  have hC_Z : (C_next.card : ℤ) = (C_j.card : ℤ) + (A_next : ℤ) := by exact_mod_cast hC_card
  have hAO_Z : (A_next : ℤ) + (O_next : ℤ) = ((prevOddPrimes.card + 1 : ℕ) : ℤ) := by
    exact_mod_cast hAO_sum
  linarith

private theorem coprime6_odd_and_mod3 {x : ℕ} (hx : Nat.Coprime x 6) :
    x % 2 = 1 ∧ x % 3 ≠ 0 := by
  have hx2 : ¬ (2 ∣ x) := fun h2 =>
    Nat.prime_two.not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd h2 ⟨3, rfl⟩)
  have hx3 : ¬ (3 ∣ x) := fun h3 =>
    Nat.prime_three.not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd h3 ⟨2, rfl⟩)
  refine ⟨?_, fun hm0 => hx3 (Nat.dvd_of_mod_eq_zero hm0)⟩
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · exact False.elim (hx2 (Nat.dvd_of_mod_eq_zero h0))
  · exact h1

private theorem mod12_mem_by_parity_and_mod3 {s : ℕ} (hs_lt : s < 12) :
    (s % 2 = 1 → s % 3 ≠ 0 → s ∈ ({1, 5, 7, 11} : Finset ℕ)) ∧
    (s % 2 = 0 → s % 3 = 0 → s ∈ ({0, 6} : Finset ℕ)) ∧
    (s % 2 = 1 → s % 3 = 0 → s ∈ ({3, 9} : Finset ℕ)) ∧
    (s % 2 = 0 → s % 3 ≠ 0 → s ∈ ({2, 4, 8, 10} : Finset ℕ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | h0
  · norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h0) with rfl | h1
    · norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h2
      · norm_num
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h3
        · norm_num
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with rfl | h4
          · norm_num
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h4) with rfl | h5
            · norm_num
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h5) with rfl | h6
              · norm_num
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h6) with rfl | h7
                · norm_num
                · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h7) with rfl | h8
                  · norm_num
                  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h8) with rfl | h9
                    · norm_num
                    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h9) with rfl | h10
                      · norm_num
                      · have hs11 : s = 11 := by linarith
                        subst hs11; norm_num

private theorem prime_ge5_sq_mod24_eq_one {p : ℕ} (hp5 : 5 ≤ p) (hp : Nat.Prime p) :
    (p * p) % 24 = 1 := by
  have hp_odd : p % 2 = 1 := odd_of_prime_ge3 hp (by linarith)
  have hp3 : p % 3 ≠ 0 := by
    intro hm0
    have h3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hm0)
    linarith
  set q := p / 12
  set s := p % 12
  have hp_div : 12 * q + s = p := Nat.div_add_mod p 12
  have hs_lt : s < 12 := Nat.mod_lt p (by norm_num)
  have hs2 : s % 2 = 1 := by
    have hm := congrArg (· % 2) hp_div
    rw [Nat.add_mod, hp_odd] at hm
    have h12 : (12 * q) % 2 = 0 := by
      have : 12 * q = 2 * (6 * q) := by ring
      rw [this, Nat.mul_mod_right]
    rw [h12, zero_add, Nat.mod_mod] at hm
    exact hm
  have hs3 : s % 3 ≠ 0 := by
    intro h0
    apply hp3
    have hm := congrArg (· % 3) hp_div
    rw [Nat.add_mod] at hm
    have h12 : (12 * q) % 3 = 0 := by
      have : 12 * q = 3 * (4 * q) := by ring
      rw [this, Nat.mul_mod_right]
    rw [h12, h0] at hm
    exact hm.symm
  have hs_mem := (mod12_mem_by_parity_and_mod3 hs_lt).1 hs2 hs3
  have hsq : p * p = s * s + 24 * (6 * q * q + q * s) := by
    calc
      p * p = (12 * q + s) * (12 * q + s) := by rw [hp_div]
      _ = s * s + 24 * (6 * q * q + q * s) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
  rcases hs_mem with hs1 | hs5 | hs7 | hs11
  · rw [hs1]
  · rw [hs5]
  · rw [hs7]
  · rw [hs11]

/-- **`Primes Minus One Modulo` p. 12 §§2–3: Midpoint Mod-6 Threeven Lighthouse Distance, Mod-12 Radius Lattice & Frozen Striker Basis Outside `E_R2`:** -/
theorem midpoint_mod6_lighthouse_radius_lattice_and_frozen_strikers
    {M r p : ℕ} (hM3 : 3 ≤ M) (hrM : r ≤ M) (hp5 : 5 ≤ p) (hp : Nat.Prime p) :
    let E := 2 * M
    (M % 3 ≠ 0 → (M - 1) % 3 = 0 ∨ (M + 1) % 3 = 0) ∧
    ((Nat.Coprime (M - r) 6 ∧ Nat.Coprime (M + r) 6) →
      (M % 6 = 0 → r % 12 ∈ ({1, 5, 7, 11} : Finset ℕ)) ∧
      (M % 6 = 1 ∨ M % 6 = 5 → r % 12 ∈ ({0, 6} : Finset ℕ)) ∧
      (M % 6 = 2 ∨ M % 6 = 4 → r % 12 ∈ ({3, 9} : Finset ℕ)) ∧
      (M % 6 = 3 → r % 12 ∈ ({2, 4, 8, 10} : Finset ℕ))) ∧
    (E - 2 < p * p → p * p ≤ E → E = p * p + 1 ∧ E % 24 = 2 ∧ E % 12 = 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hM_mod3
    have hdiv := Nat.div_add_mod M 3
    have hlt : M % 3 < 3 := Nat.mod_lt M (by norm_num)
    rcases eq_or_lt_of_le (Nat.zero_le (M % 3)) with hm0 | hpos
    · exact False.elim (hM_mod3 hm0.symm)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with hm1 | hgt1
      · left
        have hM_eq : M - 1 = 3 * (M / 3) := by
          have hsub : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
          linarith
        rw [hM_eq, Nat.mul_mod_right]
      · right
        have hm2 : M % 3 = 2 := by linarith
        have hM_eq : M + 1 = 3 * (M / 3 + 1) := by linarith
        rw [hM_eq, Nat.mul_mod_right]
  · rintro ⟨hcopL, hcopU⟩
    obtain ⟨ha_odd, ha3⟩ := coprime6_odd_and_mod3 hcopL
    obtain ⟨_, hb3⟩ := coprime6_odd_and_mod3 hcopU
    have hM_eq : M = (M - r) + r := (Nat.sub_add_cancel hrM).symm
    have hb_eq : M + r = (M - r) + 2 * r := by linarith
    set s := r % 12
    have hs_lt : s < 12 := Nat.mod_lt r (by norm_num)
    have hs2_eq : s % 2 = r % 2 := by
      have hd := Nat.div_add_mod r 12
      have hm := congrArg (· % 2) hd
      have h12 : (12 * (r / 12)) % 2 = 0 := by
        have : 12 * (r / 12) = 2 * (6 * (r / 12)) := by ring
        rw [this, Nat.mul_mod_right]
      rw [Nat.add_mod, h12, zero_add, Nat.mod_mod] at hm
      exact hm
    have hs3_eq : s % 3 = r % 3 := by
      have hd := Nat.div_add_mod r 12
      have hm := congrArg (· % 3) hd
      have h12 : (12 * (r / 12)) % 3 = 0 := by
        have : 12 * (r / 12) = 3 * (4 * (r / 12)) := by ring
        rw [this, Nat.mul_mod_right]
      rw [Nat.add_mod, h12, zero_add, Nat.mod_mod] at hm
      exact hm
    have hr3_zero_of_M3_nz : M % 3 ≠ 0 → r % 3 = 0 := by
      intro hM3_nz
      have ha_lt : (M - r) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hr_lt : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
      by_contra hr3_nz
      have ha12 : (M - r) % 3 = 1 ∨ (M - r) % 3 = 2 := by
        rcases eq_or_lt_of_le (Nat.zero_le ((M - r) % 3)) with h0 | hp1
        · exact False.elim (ha3 h0.symm)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp1) with h1 | hp2
          · exact Or.inl h1.symm
          · exact Or.inr (by linarith)
      have hr12 : r % 3 = 1 ∨ r % 3 = 2 := by
        rcases eq_or_lt_of_le (Nat.zero_le (r % 3)) with h0 | hp1
        · exact False.elim (hr3_nz h0.symm)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp1) with h1 | hp2
          · exact Or.inl h1.symm
          · exact Or.inr (by linarith)
      rcases ha12 with ha1 | ha2 <;> rcases hr12 with hr1 | hr2
      · apply hb3; rw [hb_eq, Nat.add_mod, Nat.mul_mod, ha1, hr1]
      · apply hM3_nz; rw [hM_eq, Nat.add_mod, ha1, hr2]
      · apply hM3_nz; rw [hM_eq, Nat.add_mod, ha2, hr1]
      · apply hb3; rw [hb_eq, Nat.add_mod, Nat.mul_mod, ha2, hr2]
    have hM_mod6_props : ∀ u : ℕ, M % 6 = u →
        (u = 0 → M % 2 = 0 ∧ M % 3 = 0) ∧
        (u = 1 ∨ u = 5 → M % 2 = 1 ∧ M % 3 ≠ 0) ∧
        (u = 2 ∨ u = 4 → M % 2 = 0 ∧ M % 3 ≠ 0) ∧
        (u = 3 → M % 2 = 1 ∧ M % 3 = 0) := by
      intro u hu
      have hd := Nat.div_add_mod M 6
      rw [hu] at hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        have h1 : M = 2 * (3 * (M / 6)) := by linarith
        have h2 : M = 3 * (2 * (M / 6)) := by linarith
        exact ⟨by rw [h1, Nat.mul_mod_right], by rw [h2, Nat.mul_mod_right]⟩
      · rintro (rfl | rfl)
        · have h1 : M = 1 + 2 * (3 * (M / 6)) := by linarith
          have h2 : M = 1 + 3 * (2 * (M / 6)) := by linarith
          exact ⟨by rw [h1, Nat.add_mul_mod_self_left], by rw [h2, Nat.add_mul_mod_self_left]; norm_num⟩
        · have h1 : M = 1 + 2 * (3 * (M / 6) + 2) := by linarith
          have h2 : M = 2 + 3 * (2 * (M / 6) + 1) := by linarith
          exact ⟨by rw [h1, Nat.add_mul_mod_self_left], by rw [h2, Nat.add_mul_mod_self_left]; norm_num⟩
      · rintro (rfl | rfl)
        · have h1 : M = 2 * (3 * (M / 6) + 1) := by linarith
          have h2 : M = 2 + 3 * (2 * (M / 6)) := by linarith
          exact ⟨by rw [h1, Nat.mul_mod_right], by rw [h2, Nat.add_mul_mod_self_left]; norm_num⟩
        · have h1 : M = 2 * (3 * (M / 6) + 2) := by linarith
          have h2 : M = 1 + 3 * (2 * (M / 6) + 1) := by linarith
          exact ⟨by rw [h1, Nat.mul_mod_right], by rw [h2, Nat.add_mul_mod_self_left]; norm_num⟩
      · rintro rfl
        have h1 : M = 1 + 2 * (3 * (M / 6) + 1) := by linarith
        have h2 : M = 3 * (2 * (M / 6) + 1) := by linarith
        exact ⟨by rw [h1, Nat.add_mul_mod_self_left], by rw [h2, Nat.mul_mod_right]⟩
    have hr_parity : (M % 2 = 0 → r % 2 = 1) ∧ (M % 2 = 1 → r % 2 = 0) := by
      refine ⟨fun hm0 => ?_, fun hm1 => ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
        · exfalso; have h := congrArg (· % 2) hM_eq; rw [hm0, Nat.add_mod, ha_odd, hr0] at h; norm_num at h
        · exact hr1
      · rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
        · exact hr0
        · exfalso; have h := congrArg (· % 2) hM_eq; rw [hm1, Nat.add_mod, ha_odd, hr1] at h; norm_num at h
    have hr3_nz_of_M3_z : M % 3 = 0 → r % 3 ≠ 0 := by
      intro hm3 hr3
      apply ha3
      have h := congrArg (· % 3) hM_eq
      rw [hm3, Nat.add_mod, hr3, add_zero, Nat.mod_mod] at h
      exact h.symm
    have hmem := mod12_mem_by_parity_and_mod3 hs_lt
    refine ⟨fun h0 => ?_, fun h15 => ?_, fun h24 => ?_, fun h3 => ?_⟩
    · obtain ⟨hm2, hm3⟩ := (hM_mod6_props 0 h0).1 rfl
      exact hmem.1 (hs2_eq.trans (hr_parity.1 hm2)) (hs3_eq ▸ hr3_nz_of_M3_z hm3)
    · obtain ⟨hm2, hm3⟩ := (hM_mod6_props (M % 6) rfl).2.1 h15
      exact hmem.2.1 (hs2_eq.trans (hr_parity.2 hm2)) (hs3_eq.trans (hr3_zero_of_M3_nz hm3))
    · obtain ⟨hm2, hm3⟩ := (hM_mod6_props (M % 6) rfl).2.2.1 h24
      exact hmem.2.2.1 (hs2_eq.trans (hr_parity.1 hm2)) (hs3_eq.trans (hr3_zero_of_M3_nz hm3))
    · obtain ⟨hm2, hm3⟩ := (hM_mod6_props 3 h3).2.2.2 rfl
      exact hmem.2.2.2 (hs2_eq.trans (hr_parity.2 hm2)) (hs3_eq ▸ hr3_nz_of_M3_z hm3)
  · intro h_gt h_le
    have hsq24 : (p * p) % 24 = 1 := prime_ge5_sq_mod24_eq_one hp5 hp
    have hpp_odd : (p * p) % 2 = 1 := by
      have hd := Nat.div_add_mod (p * p) 24
      rw [hsq24] at hd
      have h1 : p * p = 1 + 2 * (12 * ((p * p) / 24)) := by linarith
      rw [h1, Nat.add_mul_mod_self_left]
    have hne : p * p ≠ 2 * M := by
      intro heq
      rw [heq, Nat.mul_mod_right] at hpp_odd
      norm_num at hpp_odd
    have hsub : 2 * M - 2 + 2 = 2 * M := Nat.sub_add_cancel (by linarith)
    have hlt_E : p * p < 2 * M := lt_of_le_of_ne h_le hne
    have hE_eq : 2 * M = p * p + 1 := by linarith
    have hE24 : (2 * M) % 24 = 2 := by
      have hd := Nat.div_add_mod (p * p) 24
      rw [hsq24] at hd
      have hform : 2 * M = 2 + 24 * ((p * p) / 24) := by linarith
      rw [hform, Nat.add_mul_mod_self_left]
    have hE12 : (2 * M) % 12 = 2 := by
      have hd := Nat.div_add_mod (2 * M) 24
      rw [hE24] at hd
      have hform : 2 * M = 2 + 12 * (2 * ((2 * M) / 24)) := by linarith
      rw [hform, Nat.add_mul_mod_self_left]
    exact ⟨hE_eq, hE24, hE12⟩

end
end ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships
