module

public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import Topologies.PrimeModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies

@[expose] public section

/-- Exhaustive 5-subfamily partition of `UnifiedPrimeCarrier` locking `P_Lower` to `p < 6 = P_2#` (`{2, 3, 5}`). -/
inductive PrimeSubfamily where
  | P_Lower -- {2, 3, 5}
  | P_R1    -- p ≥ 7, p % 12 = 1: Both 4 ∣ (p - 1) ∧ 6 ∣ (p - 1)
  | P_R5    -- p ≥ 7, p % 12 = 5: Mod 4 only (4 ∣ (p - 1) ∧ ¬ 6 ∣ (p - 1))
  | P_R7    -- p ≥ 7, p % 12 = 7: Mod 6 only (¬ 4 ∣ (p - 1) ∧ 6 ∣ (p - 1))
  | P_R11   -- p ≥ 7, p % 12 = 11: Neither (¬ 4 ∣ (p - 1) ∧ ¬ 6 ∣ (p - 1))
  deriving DecidableEq, Repr

inductive Mod12PrimeRail where
  | R1 | R5 | R7 | R11
  deriving DecidableEq, Repr

def mod12RailResidue : Mod12PrimeRail → ℕ
  | .R1 => 1 | .R5 => 5 | .R7 => 7 | .R11 => 11

def mod12PrimeRailOf (n : ℕ) : Option Mod12PrimeRail :=
  if n % 12 == 1 then some .R1
  else if n % 12 == 5 then some .R5
  else if n % 12 == 7 then some .R7
  else if n % 12 == 11 then some .R11
  else none

def primeSubfamilyOf (p : ℕ) : Option PrimeSubfamily :=
  if p == 2 || p == 3 || p == 5 then some .P_Lower
  else match mod12PrimeRailOf p with
    | some .R1  => some .P_R1
    | some .R5  => some .P_R5
    | some .R7  => some .P_R7
    | some .R11 => some .P_R11
    | none      => none

/-- Klein 4-group `(ℤ/12ℤ)ˣ ≅ C_2 × C_2` multiplication table on `{R1, R5, R7, R11}` governing `PureP(k)` & composite rails. -/
def mulMod12Rail : Mod12PrimeRail → Mod12PrimeRail → Mod12PrimeRail
  | .R1, r => r | r, .R1 => r
  | .R5, .R5 => .R1 | .R7, .R7 => .R1 | .R11, .R11 => .R1
  | .R5, .R7 => .R11 | .R7, .R5 => .R11
  | .R5, .R11 => .R7 | .R11, .R5 => .R7
  | .R7, .R11 => .R5 | .R11, .R7 => .R5

/-- Count of `(6a - 1)`-chiral prime factors with multiplicity `Ω_{-1}(n) = ∑_{p ∣ n, p % 6 = 5} v_p(n)`. -/
def minusOneChiralBigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ (PrimeEX.DehydratingPrimeEx.primeSupportFinset n).filter (fun q => q % 6 == 5),
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p

theorem five_in_lowerPrefix_and_rail_R5 :
    5 ∈ Topologies.PrimeModularSignatures.lowerPrefixPrimesFinset ∧
    mod12PrimeRailOf 5 = some .R5 ∧
    primeSubfamilyOf 5 = some .P_Lower := by
  refine ⟨?_, rfl, rfl⟩
  unfold Topologies.PrimeModularSignatures.lowerPrefixPrimesFinset
  simp

theorem mulMod12Rail_self_eq_R1 (r : Mod12PrimeRail) :
    mulMod12Rail r r = .R1 := by
  cases r <;> rfl

theorem rough_purePk_mod12_rail_determined_by_factors {n : ℕ}
    (h_cop : Nat.Coprime n 6) :
    n % 12 ∈ Topologies.PrimeModularSignatures.mod12UnitRailsFinset := by
  have hnd2 : ¬ (2 ∣ n) := fun h2 =>
    (by norm_num : ¬ (2 ∣ 1)) (h_cop ▸ Nat.dvd_gcd h2 (by norm_num))
  have hnd3 : ¬ (3 ∣ n) := fun h3 =>
    (by norm_num : ¬ (3 ∣ 1)) (h_cop ▸ Nat.dvd_gcd h3 (by norm_num))
  set r := n % 12
  have hdm : 12 * (n / 12) + r = n := Nat.div_add_mod n 12
  have hmod2 : r % 2 ≠ 0 := by
    intro h0
    apply hnd2
    rw [← hdm]
    exact dvd_add ⟨6 * (n / 12), by ring⟩ (Nat.dvd_of_mod_eq_zero h0)
  have hmod3 : r % 3 ≠ 0 := by
    intro h0
    apply hnd3
    rw [← hdm]
    exact dvd_add ⟨4 * (n / 12), by ring⟩ (Nat.dvd_of_mod_eq_zero h0)
  have hlt12 : r < 12 := Nat.mod_lt n (by norm_num)
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset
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

private theorem mod12PrimeRailOf_eq_some_iff (n : ℕ) (r : Mod12PrimeRail) :
    mod12PrimeRailOf n = some r ↔ n % 12 = mod12RailResidue r := by
  unfold mod12PrimeRailOf mod12RailResidue
  cases r with
  | R1 =>
    by_cases h1 : n % 12 = 1
    · simp [h1]
    · have hb1 : (n % 12 == 1) = false := beq_false_of_ne h1
      rw [hb1]
      simp only [Bool.false_eq_true, ↓reduceIte, h1, iff_false]
      split_ifs <;> simp
  | R5 =>
    by_cases h5 : n % 12 = 5
    · simp [h5]
    · have hb5 : (n % 12 == 5) = false := beq_false_of_ne h5
      by_cases h1 : n % 12 == 1
      · simp [h1, h5]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, hb5, h5, iff_false]
        split_ifs <;> simp
  | R7 =>
    by_cases h7 : n % 12 = 7
    · simp [h7]
    · have hb7 : (n % 12 == 7) = false := beq_false_of_ne h7
      by_cases h1 : n % 12 == 1
      · simp [h1, h7]
      · by_cases h5 : n % 12 == 5
        · simp [h1, h5, h7]
        · simp only [h1, h5, hb7, Bool.false_eq_true, ↓reduceIte, h7, iff_false]
          split_ifs <;> simp
  | R11 =>
    by_cases h11 : n % 12 = 11
    · simp [h11]
    · have hb11 : (n % 12 == 11) = false := beq_false_of_ne h11
      by_cases h1 : n % 12 == 1
      · simp [h1, h11]
      · by_cases h5 : n % 12 == 5
        · simp [h1, h5, h11]
        · by_cases h7 : n % 12 == 7
          · simp [h1, h5, h7, h11]
          · simp [h1, h5, h7, hb11, h11]

private theorem add_twelve_mul_dvd_four {q c : ℕ} :
    4 ∣ (12 * q + c) ↔ 4 ∣ c := by
  have h12 : 12 * q + c = c + (3 * q) * 4 := by ring
  rw [h12, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_right]

private theorem add_twelve_mul_dvd_six {q c : ℕ} :
    6 ∣ (12 * q + c) ↔ 6 ∣ c := by
  have h12 : 12 * q + c = c + (2 * q) * 6 := by ring
  rw [h12, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_right]

private theorem chiral_mod6_lock :
    ∀ m : ℕ, 1 ≤ m → Nat.Coprime m 6 →
      m % 6 = if minusOneChiralBigOmega m % 2 = 0 then 1 else 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hcop
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · have h0 : minusOneChiralBigOmega 1 = 0 := by
        unfold minusOneChiralBigOmega PrimeEX.DehydratingPrimeEx.primeSupportFinset
        have hemp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
          ext p
          rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl]
          simp only [Finset.notMem_empty, iff_false, not_and]
          exact fun hp hd => hp.not_dvd_one hd
        rw [hemp]
        simp
      rw [h0]
      norm_num
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p
      obtain ⟨hpe_dvd, hpe_not⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp.two_le
      change p ^ e ∣ m at hpe_dvd
      change ¬ (p ^ (e + 1) ∣ m) at hpe_not
      have he1 : 1 ≤ e := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hpe_not
        exact hpe_not (Nat.minFac_dvd m)
      set u := m / p ^ e
      have hmul : p ^ e * u = m := Nat.mul_div_cancel' hpe_dvd
      have hu1 : 1 ≤ u := by
        by_contra hu0
        rw [Nat.eq_zero_of_not_pos hu0, mul_zero] at hmul
        linarith
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc
          2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      have hu_lt : u < m := Nat.lt_of_succ_le (by
        have := Nat.mul_le_mul_right u hpe_ge2
        linarith)
      have hp_not_u : ¬ (p ∣ u) := by
        intro hpu
        apply hpe_not
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left (p ^ e) hpu
      have hu_cop : Nat.Coprime u 6 := by
        have h1 : Nat.Coprime (p ^ e * u) 6 := hmul ▸ hcop
        exact (h1.symm.coprime_mul_left_right).symm
      have hp_cop6 : Nat.Coprime p 6 := by
        have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
        exact Nat.coprime_of_dvd' fun q _ hqp hq6 =>
          hcop ▸ Nat.dvd_gcd (dvd_trans hqp hp_dvd_m) hq6
      have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by
        have h12 := rough_purePk_mod12_rail_determined_by_factors hp_cop6
        unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at h12
        simp only [Finset.mem_insert, Finset.mem_singleton] at h12
        have hdm12 : 12 * (p / 12) + p % 12 = p := Nat.div_add_mod p 12
        have h6_from_12 : p % 6 = (p % 12) % 6 := by
          conv_lhs => rw [← hdm12]
          have hmul6 : 12 * (p / 12) + p % 12 = p % 12 + (2 * (p / 12)) * 6 := by ring
          rw [hmul6, Nat.add_mul_mod_self_right]
        rw [h6_from_12]
        rcases h12 with h | h | h | h <;> rw [h] <;> norm_num
      have hsupp :
          PrimeEX.DehydratingPrimeEx.primeSupportFinset m =
            insert p (PrimeEX.DehydratingPrimeEx.primeSupportFinset u) := by
        ext q
        unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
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
            rcases hq.dvd_mul.mp hqm with h1 | h2
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)) hqp
            · exact h2
        · rintro (rfl | ⟨hq, hqu⟩)
          · exact ⟨hp, Nat.minFac_dvd m⟩
          · exact ⟨hq, dvd_trans hqu ⟨p ^ e, by linarith⟩⟩
      have hp_notin_u : p ∉ PrimeEX.DehydratingPrimeEx.primeSupportFinset u := by
        unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1]
        exact fun h => hp_not_u h.2
      have he_other : ∀ q ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset u,
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m q =
            Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec u q := by
        intro q hqu
        obtain ⟨hq, _⟩ :=
          (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hu1).mp hqu
        have hqp : q ≠ p := fun h => hp_notin_u (h ▸ hqu)
        have hpe_q0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e) q = 0 := by
          obtain ⟨hd, _⟩ :=
            Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (pow_pos hp.pos e) hq.two_le
          by_contra hpos
          exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp
            (hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q hpos) hd)))
        conv_lhs => rw [← hmul]
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul
          (pow_pos hp.pos e) hu1 hq, hpe_q0, zero_add]
      have ih_u := ih u hu_lt hu1 hu_cop
      rcases hp_mod6 with hp1 | hp5
      · have hpe_mod6 : (p ^ e) % 6 = 1 := by
          clear hmul
          induction e with
          | zero => norm_num
          | succ k ihk =>
            rw [pow_succ', Nat.mul_mod, hp1, ihk]
        have h_chiral_eq : minusOneChiralBigOmega m = minusOneChiralBigOmega u := by
          unfold minusOneChiralBigOmega
          rw [hsupp, Finset.filter_insert]
          have hb : (p % 6 == 5) = false := by rw [hp1]; norm_num
          rw [hb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun q hq => he_other q (Finset.mem_filter.mp hq).1
        rw [h_chiral_eq]
        conv_lhs => rw [← hmul]
        rw [Nat.mul_mod, hpe_mod6, one_mul, ih_u]
        split_ifs <;> norm_num
      · have h_chiral_eq : minusOneChiralBigOmega m = e + minusOneChiralBigOmega u := by
          unfold minusOneChiralBigOmega
          rw [hsupp, Finset.filter_insert]
          have hb : (p % 6 == 5) = true := by rw [hp5]; norm_num
          have hnot_filt :
              p ∉ (PrimeEX.DehydratingPrimeEx.primeSupportFinset u).filter (fun q => q % 6 == 5) :=
            fun hm_f => hp_notin_u (Finset.mem_filter.mp hm_f).1
          rw [hb]
          simp only [↓reduceIte, Finset.sum_insert hnot_filt]
          congr 1
          refine Finset.sum_congr rfl fun q hq => he_other q (Finset.mem_filter.mp hq).1
        have hpe_mod6 : (p ^ e) % 6 = if e % 2 = 0 then 1 else 5 := by
          clear hmul h_chiral_eq
          induction e with
          | zero => norm_num
          | succ k ihk =>
            rw [pow_succ', Nat.mul_mod, hp5, ihk]
            have hk_lt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
            have hk1_mod : (k + 1) % 2 = (k % 2 + 1) % 2 := by rw [Nat.add_mod]
            rw [hk1_mod]
            rcases eq_or_lt_of_le (Nat.zero_le (k % 2)) with h0 | hpos
            · norm_num [← h0]
            · have h1 : k % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp hk_lt) (Nat.succ_le_of_lt hpos)
              norm_num [h1]
        rw [h_chiral_eq]
        conv_lhs => rw [← hmul]
        rw [Nat.mul_mod, hpe_mod6, ih_u, Nat.add_mod]
        have he_lt : e % 2 < 2 := Nat.mod_lt e (by norm_num)
        have hu_lt2 : minusOneChiralBigOmega u % 2 < 2 := Nat.mod_lt _ (by norm_num)
        rcases eq_or_lt_of_le (Nat.zero_le (e % 2)) with he0 | hep <;>
          rcases eq_or_lt_of_le (Nat.zero_le (minusOneChiralBigOmega u % 2)) with hu0 | hup
        · rw [← he0, ← hu0]; norm_num
        · have hu1' : minusOneChiralBigOmega u % 2 = 1 :=
            le_antisymm (Nat.lt_succ_iff.mp hu_lt2) (Nat.succ_le_of_lt hup)
          rw [← he0, hu1']; norm_num
        · have he1' : e % 2 = 1 :=
            le_antisymm (Nat.lt_succ_iff.mp he_lt) (Nat.succ_le_of_lt hep)
          rw [he1', ← hu0]; norm_num
        · have he1' : e % 2 = 1 :=
            le_antisymm (Nat.lt_succ_iff.mp he_lt) (Nat.succ_le_of_lt hep)
          have hu1' : minusOneChiralBigOmega u % 2 = 1 :=
            le_antisymm (Nat.lt_succ_iff.mp hu_lt2) (Nat.succ_le_of_lt hup)
          rw [he1', hu1']; norm_num

/-- **`Primes Minus One Modulo` pp. 1–3, 14–15, 41–42: Exhaustive 5-Subfamily Split, `p - 1` Divisibility Buckets, Klein Semiprime Collapse & `(6a - 1)`-Chiral Parity:** -/
theorem primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
    {p a b z : ℕ} {ra rb : Mod12PrimeRail}
    (hp : p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
    (hz1 : 1 ≤ z) (hz_cop : Nat.Coprime z 6) :
    ((p < 6 ∧ (p = 2 ∨ p = 3 ∨ p = 5) ∧ primeSubfamilyOf p = some .P_Lower) ∨
     (7 ≤ p ∧ ∃ r : Mod12PrimeRail, mod12PrimeRailOf p = some r ∧ p % 12 = mod12RailResidue r)) ∧
    (3 < p →
      ((p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))) ∧
       (p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))) ∧
       (p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))) ∧
       (p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1)))) ∧
       (6 ∣ (p - 1) ∨ 6 ∣ (p + 1)))) ∧
    (mod12PrimeRailOf a = some ra → mod12PrimeRailOf b = some rb →
      mod12PrimeRailOf (a * b) = some (mulMod12Rail ra rb) ∧
      mod12PrimeRailOf (a * a) = some .R1 ∧
      (ra = rb → (a * b) % 12 = 1) ∧
      (ra ≠ rb → ra ≠ .R1 → rb ≠ .R1 → mulMod12Rail ra rb ≠ .R1)) ∧
    ((z % 12 = 1 ∨ z % 12 = 7) ↔ minusOneChiralBigOmega z % 2 = 0) := by
  have hp_pr : Nat.Prime p := hp
  have hp2 : 2 ≤ p := hp_pr.two_le
  have h_part1 :
      (p < 6 ∧ (p = 2 ∨ p = 3 ∨ p = 5) ∧ primeSubfamilyOf p = some .P_Lower) ∨
      (7 ≤ p ∧ ∃ r : Mod12PrimeRail, mod12PrimeRailOf p = some r ∧ p % 12 = mod12RailResidue r) := by
    rcases lt_or_ge p 6 with hlt6 | hge6
    · left
      refine ⟨hlt6, ?_⟩
      rcases eq_or_lt_of_le hp2 with rfl | hgt2
      · exact ⟨Or.inl rfl, rfl⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
        · exact ⟨Or.inr (Or.inl rfl), rfl⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt3) with rfl | hgt4
          · exact absurd hp_pr (by norm_num)
          · have hp5 : p = 5 := le_antisymm (Nat.lt_succ_iff.mp hlt6) (Nat.succ_le_of_lt hgt4)
            subst hp5
            exact ⟨Or.inr (Or.inr rfl), rfl⟩
    · right
      have hp_ne6 : p ≠ 6 := fun h6 => (by norm_num : ¬ Nat.Prime 6) (h6 ▸ hp_pr)
      have hp7 : 7 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hge6 hp_ne6.symm)
      have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp_pr (by linarith)
      unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
      refine ⟨hp7, ?_⟩
      rcases hrails with h | h | h | h
      · exact ⟨.R1, (mod12PrimeRailOf_eq_some_iff p .R1).mpr h, h⟩
      · exact ⟨.R5, (mod12PrimeRailOf_eq_some_iff p .R5).mpr h, h⟩
      · exact ⟨.R7, (mod12PrimeRailOf_eq_some_iff p .R7).mpr h, h⟩
      · exact ⟨.R11, (mod12PrimeRailOf_eq_some_iff p .R11).mpr h, h⟩
  have h_part2 :
      3 < p →
        ((p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))) ∧
         (p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))) ∧
         (p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))) ∧
         (p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1)))) ∧
         (6 ∣ (p - 1) ∨ 6 ∣ (p + 1))) := by
    intro hp_gt3
    have hp4 : 4 ≤ p := Nat.succ_le_of_lt hp_gt3
    have hp_ne4 : p ≠ 4 := fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp_pr)
    have hp5 : 5 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp4 hp_ne4.symm)
    have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp_pr hp5
    unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
    have hdm : 12 * (p / 12) + p % 12 = p := Nat.div_add_mod p 12
    have hp_sub1 : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith)
    set q := p / 12
    rcases hrails with h | h | h | h
    · have hp_sub : p - 1 = 12 * q + 0 := by rw [h] at hdm; linarith
      rw [h, hp_sub, add_twelve_mul_dvd_four, add_twelve_mul_dvd_six]
      norm_num
    · have hp_sub : p - 1 = 12 * q + 4 := by rw [h] at hdm; linarith
      have hp_add : p + 1 = 12 * q + 6 := by rw [h] at hdm; linarith
      rw [h, hp_sub, hp_add, add_twelve_mul_dvd_four, add_twelve_mul_dvd_six, add_twelve_mul_dvd_six]
      norm_num
    · have hp_sub : p - 1 = 12 * q + 6 := by rw [h] at hdm; linarith
      rw [h, hp_sub, add_twelve_mul_dvd_four, add_twelve_mul_dvd_six]
      norm_num
    · have hp_sub : p - 1 = 12 * q + 10 := by rw [h] at hdm; linarith
      have hp_add : p + 1 = 12 * q + 12 := by rw [h] at hdm; linarith
      rw [h, hp_sub, hp_add, add_twelve_mul_dvd_four, add_twelve_mul_dvd_six, add_twelve_mul_dvd_six]
      norm_num
  have h_part3 :
      mod12PrimeRailOf a = some ra → mod12PrimeRailOf b = some rb →
        mod12PrimeRailOf (a * b) = some (mulMod12Rail ra rb) ∧
        mod12PrimeRailOf (a * a) = some .R1 ∧
        (ra = rb → (a * b) % 12 = 1) ∧
        (ra ≠ rb → ra ≠ .R1 → rb ≠ .R1 → mulMod12Rail ra rb ≠ .R1) := by
    intro ha hb
    have ha_mod := (mod12PrimeRailOf_eq_some_iff a ra).mp ha
    have hb_mod := (mod12PrimeRailOf_eq_some_iff b rb).mp hb
    rw [mod12PrimeRailOf_eq_some_iff, mod12PrimeRailOf_eq_some_iff, Nat.mul_mod a b 12,
      Nat.mul_mod a a 12, ha_mod, hb_mod]
    cases ra <;> cases rb <;> simp [mod12RailResidue, mulMod12Rail]
  have h_part4 : (z % 12 = 1 ∨ z % 12 = 7) ↔ minusOneChiralBigOmega z % 2 = 0 := by
    have hz_rails := rough_purePk_mod12_rail_determined_by_factors hz_cop
    unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hz_rails
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_rails
    have hch := chiral_mod6_lock z hz1 hz_cop
    have hdm12 : 12 * (z / 12) + z % 12 = z := Nat.div_add_mod z 12
    have h6_from_12 : z % 6 = (z % 12) % 6 := by
      conv_lhs => rw [← hdm12]
      have hmul6 : 12 * (z / 12) + z % 12 = z % 12 + (2 * (z / 12)) * 6 := by ring
      rw [hmul6, Nat.add_mul_mod_self_right]
    rw [h6_from_12] at hch
    by_cases hpar : minusOneChiralBigOmega z % 2 = 0
    · simp only [hpar, ↓reduceIte, iff_true] at hch ⊢
      rcases hz_rails with h | h | h | h
      · exact Or.inl h
      · exfalso; rw [h] at hch; norm_num at hch
      · exact Or.inr h
      · exfalso; rw [h] at hch; norm_num at hch
    · simp only [hpar, ↓reduceIte, iff_false] at hch ⊢
      rintro (h | h) <;> { rw [h] at hch; norm_num at hch }
  exact ⟨h_part1, h_part2, h_part3, h_part4⟩

end

end ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies
