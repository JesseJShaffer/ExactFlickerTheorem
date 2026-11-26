module

public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.LocalModularRestrictions

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMax isqrtExec)

/-- Least odd prime non-divisor `q_E ≥ 3` of `2 * M` (`q_E ∤ 2 * M` and every odd prime `3 ≤ ℓ < q_E` divides `M`). -/
def IsFirstNonDivisorPrime (M q_E : ℕ) : Prop :=
  Nat.Prime q_E ∧ 3 ≤ q_E ∧ ¬ (q_E ∣ M) ∧
  ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q_E → ℓ ∣ M

/-- **Guarded $q_E^2$ Upper-Prime Shield Zone (`Step253a` / `GUARD-29`):**
    Requires BOTH `M < g` AND `2 * M - q_E ^ 2 < g` (`natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3`). -/
def InGuardedUpperShieldZone (M q_E g : ℕ) : Prop :=
  natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3

/-- **Canonical First-Missing-Prime `r(E) = min {q prime | q ∤ E}` (`2026-10-23` Track A / Condition C):** -/
def IsFirstMissingPrime (E r_E : ℕ) : Prop :=
  Nat.Prime r_E ∧ ¬ (r_E ∣ E) ∧ ∀ q : ℕ, q < r_E → Nat.Prime q → q ∣ E

/-- **Quotient-One Upper-Prime Source Carrier `Q_E(M)`, Winners, Protected Tail `T_M` & Remaining/Active Owner Alphabets:** -/
def upperPrimeCandidates (M : ℕ) : Finset ℕ :=
  (Finset.Icc (M + 1) (2 * M - 3)).filter Nat.Prime

def upperPrimeGoldbachWinners (M : ℕ) : Finset ℕ :=
  (upperPrimeCandidates M).filter (fun g => Nat.Prime (2 * M - g))

def shieldProtectedTail (M r_E : ℕ) : Finset ℕ :=
  (upperPrimeCandidates M).filter (fun g => 2 * M - g < r_E * r_E)

def remainingOwnerAlphabet (E x : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 (isqrtExec x)).filter Nat.Prime).filter (fun q => ¬ (q ∣ E))

def activeObstructionAlphabet (M : ℕ) : Finset ℕ :=
  ((Finset.Icc 3 (isqrtExec (M - 1))).filter Nat.Prime).filter (fun q => ¬ (q ∣ 2 * M))

def clippedBadUpperClass (M q : ℕ) : Finset ℕ :=
  (upperPrimeCandidates M).filter (fun g =>
    (Topologies.ModularTopologies.qrEncode (2 * M - g) q).2 = 0 ∧ g + q * q ≤ 2 * M)

/-- **Local Raw Shield `S_q(M)`, Local Anti-Shield `A_q(M)` & Primorial `QRCoordinate` Ray (`GUARD-44`):** -/
def localRawShieldResidues (M q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun c =>
    c = (Topologies.ModularTopologies.qrEncode M q).2 ∨
    c = (q - (Topologies.ModularTopologies.qrEncode M q).2) % q)

def localRawAntiShieldResidues (M q : ℕ) : Finset ℕ :=
  (Finset.range q) \ localRawShieldResidues M q

def antiShieldRayPoint (P_N k a : ℕ) : ℕ :=
  Topologies.ModularTopologies.qrDecode P_N (k, a)

private theorem natMax_eq_max_local (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; rcases le_total a b with hab | hba
  · rw [Nat.add_sub_of_le hab, max_eq_right hab]
  · rw [Nat.sub_eq_zero_of_le hba, add_zero, max_eq_left hba]

private theorem card_filter_add_card_filter_not (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

private theorem lpfCofactor_eq_one_iff_prime_local {x : ℕ} (hx2 : 2 ≤ x) :
    LPFownershipRules.lpfCofactor x = 1 ↔ Nat.Prime x := by
  constructor
  · intro hz1
    rcases (LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨_, hp⟩ | ⟨_, hpz, _⟩
    · exact hp
    · have hp2 : 2 ≤ LPFownershipRules.lpfOf x := (Nat.minFac_prime (by linarith : x ≠ 1)).two_le
      linarith
  · intro hp
    rcases (LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨hz1, _⟩ | ⟨hc, _⟩
    · exact hz1
    · exact absurd hp hc.2

private theorem mod_eq_iff_dvd_sub {a b D : ℕ} (hD : 0 < D) (hab : a ≤ b) :
    a % D = b % D ↔ D ∣ (b - a) := by
  have _ := hD
  constructor
  · intro hmod
    have h1 := Nat.div_add_mod a D
    have h2 := Nat.div_add_mod b D
    have hq_le : a / D ≤ b / D := Nat.div_le_div_right hab
    rw [hmod] at h1
    refine ⟨b / D - a / D, ?_⟩
    calc b - a = D * (b / D) - D * (a / D) :=
          Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hab, Nat.sub_add_cancel (Nat.mul_le_mul_left D hq_le)])
      _ = D * (b / D - a / D) := (Nat.mul_sub_left_distrib D _ _).symm
  · rintro ⟨k, hk⟩
    have hb_eq : b = a + k * D := by linarith [Nat.sub_add_cancel hab]
    rw [hb_eq, Nat.add_mul_mod_self_right]

/-- **`S02.15` (`UnitModularTargetShield.targetShield_prime_complement_below_square`, `2026-10-23` §6):** -/
theorem targetShield_prime_complement_below_square
    {E P p : ℕ} (hp : Nat.Prime p) (hP_lt : P < p) (hp_le : p ≤ E) (h_diff : 2 ≤ E - p)
    (h_shield : ∀ r : ℕ, Nat.Prime r → r ≤ P → r ∣ E)
    (h_sq : E - p < (P + 1) ^ 2) :
    P < LPFownershipRules.lpfOf (E - p) ∧ Nat.Prime (E - p) := by
  set x := E - p
  set q := LPFownershipRules.lpfOf x
  have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
  have hq_dvd : q ∣ x := Nat.minFac_dvd x
  have hP_lt_q : P < q := by
    by_contra hle
    have hqE : q ∣ E := h_shield q hq_pr (Nat.le_of_not_lt hle)
    have hsub_p : E - x = p := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hp_le])
    have hqp : q ∣ p := hsub_p ▸ Nat.dvd_sub hqE hq_dvd
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hqp
    linarith [Nat.le_of_not_lt hle]
  refine ⟨hP_lt_q, ?_⟩
  by_contra hnp
  obtain ⟨_, hq_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := x) ⟨h_diff, hnp⟩
  have hqq : q * q ≤ x := (Nat.mul_le_mul_left q hq_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor x).le
  have hP1 : (P + 1) * (P + 1) ≤ q * q := Nat.mul_le_mul (Nat.succ_le_of_lt hP_lt_q) (Nat.succ_le_of_lt hP_lt_q)
  nlinarith [sq (P + 1)]

theorem guarded_upper_shield_prime_yields_goldbach_pair
    {M q_E g : ℕ}
    (hqE : IsFirstNonDivisorPrime M q_E)
    (hg_zone : InGuardedUpperShieldZone M q_E g)
    (hg_prime : Nat.Prime g) :
    Nat.Prime (2 * M - g) ∧ (2 * M - g) + g = 2 * M := by
  obtain ⟨hmax_lt, hg_hi⟩ := hg_zone
  rw [natMax_eq_max_local] at hmax_lt
  have hMg : M < g := (le_max_left _ _).trans_lt hmax_lt
  have hsh_lt : 2 * M - q_E ^ 2 < g := (le_max_right _ _).trans_lt hmax_lt
  have h3_2M : 3 ≤ 2 * M := by
    by_contra hlt; have : 2 * M - 3 = 0 := Nat.sub_eq_zero_of_le (by linarith)
    rw [this] at hg_hi; linarith [hg_prime.two_le]
  have hg_2M : g + 3 ≤ 2 * M := by linarith [Nat.sub_add_cancel h3_2M]
  have hsum : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
  have hdiff_lt_sq : 2 * M - g < q_E ^ 2 := by
    by_contra hge
    have hq2_le : q_E ^ 2 ≤ 2 * M := (Nat.le_of_not_lt hge).trans (by linarith)
    have := Nat.sub_add_cancel hq2_le; linarith
  have hg_odd : g % 2 = 1 := hg_prime.eq_two_or_odd.resolve_left (by linarith)
  have hdiff_odd : (2 * M - g) % 2 = 1 := by
    have hm := congrArg (· % 2) hsum
    rw [Nat.add_mod, hg_odd, Nat.mul_mod_right] at hm
    rcases Nat.mod_two_eq_zero_or_one (2 * M - g) with h0 | h1
    · rw [h0] at hm; norm_num at hm
    · exact h1
  refine ⟨?_, hsum⟩
  by_contra hnp
  set p := (2 * M - g).minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hp_dvd : p ∣ (2 * M - g) := Nat.minFac_dvd (2 * M - g)
  have hp_ne2 : p ≠ 2 := fun h2 => by have := Nat.mod_eq_zero_of_dvd (h2 ▸ hp_dvd); linarith
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp_pr.two_le hp_ne2.symm)
  obtain ⟨_, hp_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := 2 * M - g) ⟨by linarith, hnp⟩
  have hpp : p * p ≤ 2 * M - g := (Nat.mul_le_mul_left p hp_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor _).le
  have hp_lt_qE : p < q_E := by
    by_contra hge; have := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
    nlinarith [sq q_E]
  have hp_M : p ∣ M := hqE.2.2.2 p hp_pr hp3 hp_lt_qE
  have hp_2M : p ∣ 2 * M := dvd_mul_of_dvd_right hp_M 2
  have hp_g : p ∣ g := (Nat.sub_sub_self (show g ≤ 2 * M by linarith)) ▸ Nat.dvd_sub hp_2M hp_dvd
  have hpg_eq : p = g := (Nat.prime_dvd_prime_iff_eq hp_pr hg_prime).mp hp_g
  nlinarith

theorem adaptive_firstNonDivisorPrime_iff_pnPlusOne
    {M p_n q : ℕ} (hp2 : 2 ≤ p_n)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p_n q) :
    IsFirstNonDivisorPrime M q ↔
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo p_n ∣ 2 * M ∧ ¬ (q ∣ M)) := by
  have hq_pr : Nat.Prime q := hq_next.1
  have hq3 : 3 ≤ q := by linarith [hq_next.2.1]
  constructor
  · rintro ⟨_, _, hndvd, hall⟩
    refine ⟨?_, hndvd⟩
    unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
    set D := PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset p_n
    have hd_pr : ∀ d ∈ D, Nat.Prime d := fun d hd =>
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hd).2
    have hprod_dvd : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ 2 * M) → (∏ p ∈ S, p) ∣ 2 * M := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hpr hdvd; rw [Finset.prod_insert ha]
        have ha_pr := hpr a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
          ha_pr.coprime_iff_not_dvd.mpr fun had =>
            ha ((Nat.prime_dvd_prime_iff_eq ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mp had ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp)) (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
    refine hprod_dvd D hd_pr fun d hd => ?_
    obtain ⟨hd_le, hd_p⟩ := PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hd
    rcases eq_or_lt_of_le hd_p.two_le with h2 | hgt2
    · rw [← h2]; exact dvd_mul_right 2 M
    · exact dvd_mul_of_dvd_right (hall d hd_p (Nat.succ_le_of_lt hgt2) (lt_of_le_of_lt hd_le hq_next.2.1)) 2
  · rintro ⟨hprim_dvd, hndvd⟩
    refine ⟨hq_pr, hq3, hndvd, fun ℓ hℓ hℓ3 hℓq => ?_⟩
    have hℓ_le : ℓ ≤ p_n := by by_contra hgt; exact hq_next.2.2 ℓ (Nat.lt_of_not_ge hgt) hℓq hℓ
    have hℓ_2M : ℓ ∣ 2 * M := dvd_trans
      ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hℓ).mpr hℓ_le) hprim_dvd
    exact (hℓ.dvd_mul.mp hℓ_2M).resolve_left fun hd2 => by have := Nat.le_of_dvd Nat.two_pos hd2; linarith

theorem qE_shield_auto_promotion
    {W_s M r : ℕ} (hr : r < M) (hW_dvd : W_s ∣ 2 * M)
    (hp_low : Nat.Prime (M - r))
    (h_above : ∀ p : ℕ, Nat.Prime p → p ∣ W_s → p < M - r) :
    Nat.Coprime (M - r) W_s ∧ Nat.Coprime (M + r) W_s := by
  have hW_pos : 1 ≤ W_s := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hW_dvd
    have : 2 * M = 0 := zero_dvd_iff.mp hW_dvd; linarith
  have hcop_lo : Nat.Coprime (M - r) W_s :=
    hp_low.coprime_iff_not_dvd.mpr fun hd => (lt_irrefl _) (h_above (M - r) hp_low hd)
  refine ⟨hcop_lo, ?_⟩
  by_contra hnc
  set g := Nat.gcd (M + r) W_s
  have hg_ne1 : g ≠ 1 := hnc
  set p := g.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hg_ne1
  have hp_Mr : p ∣ M + r := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  have hp_Ws : p ∣ W_s := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have hp_2M : p ∣ 2 * M := dvd_trans hp_Ws hW_dvd
  have hsub : 2 * M - (M + r) = M - r := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hr.le])
  have hp_lo : p ∣ (M - r) := hsub ▸ Nat.dvd_sub hp_2M hp_Mr
  exact hp_pr.not_dvd_one (hcop_lo.gcd_eq_one ▸ Nat.dvd_gcd hp_lo hp_Ws)

theorem protective_and_complete_shield_laws
    {E M g q r_E R m B : ℕ} (hM1 : 1 ≤ M) (hm1 : 1 ≤ m) :
    let r_odd := 2 * m + 1
    let B_max := 2 * m * (m + 1) - 1
    (g ≤ E → Nat.Prime g → Nat.Prime q →
      (q ∣ E → q ∣ (E - g) → q = g) ∧ (q ∣ E → q ≠ g → ¬ (q ∣ (E - g)))) ∧
    (M < g → g + 1 < 2 * M → Nat.Prime g →
      Nat.Coprime (2 * M) (2 * M - g) ∧ Nat.Coprime M (2 * M - g) ∧
      ¬ (LPFownershipRules.lpfOf (2 * M - g) ∣ 2 * M)) ∧
    (IsFirstMissingPrime (2 * M) r_E ↔ IsFirstNonDivisorPrime M r_E) ∧
    (IsFirstMissingPrime (2 * M) r_E →
      (∀ u ∈ shieldProtectedTail M r_E,
        Nat.Prime (2 * M - u) ∧ LPFownershipRules.lpfCofactor (2 * M - u) = 1) ∧
      shieldProtectedTail M r_E ⊆ upperPrimeGoldbachWinners M ∧
      (activeObstructionAlphabet M = ∅ ↔ M < r_E * r_E) ∧
      (M < r_E * r_E → upperPrimeGoldbachWinners M = upperPrimeCandidates M)) ∧
    (M < g → g + 2 ≤ 2 * M → Nat.Prime g →
      (Nat.Prime (2 * M - g) ↔
        ∀ q_rem ∈ remainingOwnerAlphabet (2 * M) (2 * M - g), ¬ (q_rem ∣ (2 * M - g)))) ∧
    (1 ≤ R → R + 3 ≤ M →
      (((∀ p ≤ isqrtExec (M - R), Nat.Prime p → ¬ (p ∣ (M - R))) ∧
        (∀ q_u ≤ isqrtExec (M + R), Nat.Prime q_u → ¬ (q_u ∣ (M + R)))) ↔
        (LPFownershipRules.lpfCofactor (M - R) = 1 ∧
         LPFownershipRules.lpfCofactor (M + R) = 1))) ∧
    2 * B_max + 1 + 2 = r_odd ^ 2 ∧
    (B ≤ B_max → 2 * B + 1 < r_odd ^ 2) ∧
    2 * (B_max + 1) + 1 = r_odd ^ 2 := by
  dsimp only
  have hc1 : ∀ {E' g' q' : ℕ}, g' ≤ E' → Nat.Prime g' → Nat.Prime q' →
      (q' ∣ E' → q' ∣ (E' - g') → q' = g') ∧ (q' ∣ E' → q' ≠ g' → ¬ (q' ∣ (E' - g'))) := by
    intro E' g' q' hgE hg' hq'
    have hself : q' ∣ E' → q' ∣ (E' - g') → q' = g' := fun hE hd => by
      have hsub : E' - (E' - g') = g' := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hgE])
      exact (Nat.prime_dvd_prime_iff_eq hq' hg').mp (hsub ▸ Nat.dvd_sub hE hd)
    exact ⟨hself, fun hE hne hd => hne (hself hE hd)⟩
  have hc2 : ∀ {g' : ℕ}, M < g' → g' + 1 < 2 * M → Nat.Prime g' →
      Nat.Coprime (2 * M) (2 * M - g') ∧ Nat.Coprime M (2 * M - g') ∧
      ¬ (LPFownershipRules.lpfOf (2 * M - g') ∣ 2 * M) := by
    intro g' hMg hg2M hg_pr
    have hdiff2 : 2 ≤ 2 * M - g' := by linarith [Nat.sub_add_cancel (show g' ≤ 2 * M by linarith)]
    have hcop2M : Nat.Coprime (2 * M) (2 * M - g') := by
      by_contra hnc
      set d := Nat.gcd (2 * M) (2 * M - g')
      have hp : Nat.Prime d.minFac := Nat.minFac_prime hnc
      have hd1 : d.minFac ∣ 2 * M := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left _ _)
      have hd2 : d.minFac ∣ 2 * M - g' := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_right _ _)
      have heq := (hc1 (by linarith) hg_pr hp).1 hd1 hd2
      have hg_le : g' ≤ 2 * M - g' := Nat.le_of_dvd (by linarith) (heq ▸ hd2)
      linarith [Nat.sub_add_cancel (show g' ≤ 2 * M by linarith)]
    have hcopM : Nat.Coprime M (2 * M - g') := Nat.eq_one_of_dvd_one
      (hcop2M.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _))
    exact ⟨hcop2M, hcopM, fun hd => (Nat.minFac_prime (by linarith : 2 * M - g' ≠ 1)).not_dvd_one
      (hcop2M.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.minFac_dvd _))⟩
  have hc3 : IsFirstMissingPrime (2 * M) r_E ↔ IsFirstNonDivisorPrime M r_E := by
    constructor
    · rintro ⟨hr_pr, hr_ndvd, hr_all⟩
      have hr_ne2 : r_E ≠ 2 := fun h2 => hr_ndvd (h2 ▸ dvd_mul_right 2 M)
      refine ⟨hr_pr, Nat.succ_le_of_lt (lt_of_le_of_ne hr_pr.two_le hr_ne2.symm),
        fun hdM => hr_ndvd (dvd_mul_of_dvd_right hdM 2), fun ℓ hℓ hℓ3 hℓ_lt => ?_⟩
      exact (hℓ.dvd_mul.mp (hr_all ℓ hℓ_lt hℓ)).resolve_left fun hd2 => by
        have := Nat.le_of_dvd Nat.two_pos hd2; linarith
    · rintro ⟨hr_pr, hr3, hr_ndvd, hr_all⟩
      refine ⟨hr_pr, fun hd2M => hr_ndvd ((hr_pr.dvd_mul.mp hd2M).resolve_left fun hd2 => by
        have := Nat.le_of_dvd Nat.two_pos hd2; linarith), fun q' hq_lt hq_pr => ?_⟩
      rcases eq_or_lt_of_le hq_pr.two_le with h2 | hgt2
      · rw [← h2]; exact dvd_mul_right 2 M
      · exact dvd_mul_of_dvd_right (hr_all q' hq_pr (Nat.succ_le_of_lt hgt2) hq_lt) 2
  have hc4 : IsFirstMissingPrime (2 * M) r_E →
      (∀ u ∈ shieldProtectedTail M r_E,
        Nat.Prime (2 * M - u) ∧ LPFownershipRules.lpfCofactor (2 * M - u) = 1) ∧
      shieldProtectedTail M r_E ⊆ upperPrimeGoldbachWinners M ∧
      (activeObstructionAlphabet M = ∅ ↔ M < r_E * r_E) ∧
      (M < r_E * r_E → upperPrimeGoldbachWinners M = upperPrimeCandidates M) := by
    intro hfmp
    obtain ⟨hr_pr, hr3, hr_ndvdM, _⟩ := hc3.mp hfmp
    have htail_pr : ∀ u ∈ shieldProtectedTail M r_E,
        Nat.Prime (2 * M - u) ∧ LPFownershipRules.lpfCofactor (2 * M - u) = 1 := fun u hu => by
      obtain ⟨hu_cand, hu_sq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu_icc, hu_pr⟩ := Finset.mem_filter.mp hu_cand
      obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
      have h3_2M : 3 ≤ 2 * M := by
        by_contra hlt; rw [Nat.sub_eq_zero_of_le (by linarith)] at hu_hi; linarith
      have hu_2M : u + 3 ≤ 2 * M := by
        have : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel h3_2M; linarith
      have hdiff_u2 : 2 ≤ 2 * M - u := by
        have := Nat.sub_add_cancel (show u ≤ 2 * M by linarith); linarith
      have hu_ndvd : ¬ (u ∣ 2 * M) := by
        rintro ⟨k, hk⟩
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · linarith
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with rfl | hk_ge2 <;> nlinarith
      have hr_le_u : r_E ≤ u := by by_contra hgt; exact hu_ndvd (hfmp.2.2 u (Nat.lt_of_not_ge hgt) hu_pr)
      have hsub1 : (r_E - 1) + 1 = r_E := Nat.sub_add_cancel (by linarith)
      have hpr_compl : Nat.Prime (2 * M - u) :=
        (targetShield_prime_complement_below_square (P := r_E - 1) hu_pr (by linarith) (by linarith) hdiff_u2
          (fun r hr hrP => hfmp.2.2 r (by linarith) hr) (by rw [hsub1, sq]; exact hu_sq)).2
      exact ⟨hpr_compl, (lpfCofactor_eq_one_iff_prime_local hdiff_u2).mpr hpr_compl⟩
    have hsub_win : shieldProtectedTail M r_E ⊆ upperPrimeGoldbachWinners M := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (htail_pr u hu).1⟩
    have halph_emp : activeObstructionAlphabet M = ∅ ↔ M < r_E * r_E := by
      constructor
      · intro hemp; by_contra hge
        have hlt_M : r_E * r_E < M := lt_of_le_of_ne (Nat.le_of_not_lt hge) fun heq => hr_ndvdM ⟨r_E, heq.symm⟩
        have hr_le_sq : r_E ≤ isqrtExec (M - 1) := by
          have hle_m1 : r_E * r_E ≤ M - 1 := by linarith [Nat.sub_add_cancel hM1]
          by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          have := Nat.mul_le_mul h1 h1
          linarith [(Topologies.Domains.NaturalNumbers.isqrtExec_spec (M - 1)).2]
        have hmem : r_E ∈ activeObstructionAlphabet M :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr3, hr_le_sq⟩, hr_pr⟩, hfmp.2.1⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · intro hlt; refine Finset.eq_empty_iff_forall_notMem.mpr fun q_a hqa => ?_
        obtain ⟨hqa_p, hqa_nd⟩ := Finset.mem_filter.mp hqa
        obtain ⟨hqa_icc, hqa_pr⟩ := Finset.mem_filter.mp hqa_p
        have hqa_sq : q_a * q_a ≤ M - 1 :=
          (Nat.mul_le_mul (Finset.mem_Icc.mp hqa_icc).2 (Finset.mem_Icc.mp hqa_icc).2).trans
            (Topologies.Domains.NaturalNumbers.isqrtExec_spec (M - 1)).1
        have hqa_lt_r : q_a < r_E := by
          by_contra hge; have := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
          linarith [Nat.sub_add_cancel hM1]
        exact hqa_nd (hfmp.2.2 q_a hqa_lt_r hqa_pr)
    refine ⟨htail_pr, hsub_win, halph_emp, fun hlt => le_antisymm (Finset.filter_subset _ _) fun u hu => ?_⟩
    apply hsub_win; refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    have hu_lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have hu_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
    have : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by by_contra h; rw [Nat.sub_eq_zero_of_le (by linarith)] at hu_hi; linarith)
    have := Nat.sub_add_cancel (show u ≤ 2 * M by linarith); linarith
  have hc5 : M < g → g + 2 ≤ 2 * M → Nat.Prime g →
      (Nat.Prime (2 * M - g) ↔ ∀ q_rem ∈ remainingOwnerAlphabet (2 * M) (2 * M - g), ¬ (q_rem ∣ (2 * M - g))) := by
    intro hMg hg2M hg_pr
    have hdiff2 : 2 ≤ 2 * M - g := by linarith [Nat.sub_add_cancel (show g ≤ 2 * M by linarith)]
    constructor
    · intro hpr q_rem hqm hdvd
      obtain ⟨hqp, _⟩ := Finset.mem_filter.mp hqm
      obtain ⟨hq_icc, hq_pr⟩ := Finset.mem_filter.mp hqp
      have hq_sq : q_rem * q_rem ≤ 2 * M - g :=
        (Nat.mul_le_mul (Finset.mem_Icc.mp hq_icc).2 (Finset.mem_Icc.mp hq_icc).2).trans
          (Topologies.Domains.NaturalNumbers.isqrtExec_spec _).1
      have hq_eq : q_rem = 2 * M - g := (Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp hdvd
      rw [hq_eq] at hq_sq; nlinarith
    · intro hclear; by_contra hnp
      obtain ⟨hq_pr, _, hq_isqrt⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := 2 * M - g) ⟨hdiff2, hnp⟩
      have hnd2M := (hc2 hMg (by linarith) hg_pr).2.2
      exact hclear _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_isqrt⟩, hq_pr⟩, hnd2M⟩) (Nat.minFac_dvd _)
  have hclear_iff_cof1 : ∀ {x : ℕ}, 2 ≤ x →
      ((∀ p ≤ isqrtExec x, Nat.Prime p → ¬ (p ∣ x)) ↔ LPFownershipRules.lpfCofactor x = 1) := by
    intro x hx2; rw [lpfCofactor_eq_one_iff_prime_local hx2]
    refine ⟨fun hcl => ?_, fun hpr p hp_le hp_pr hdvd => ?_⟩
    · by_contra hnp
      obtain ⟨hp, _, hle⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := x) ⟨hx2, hnp⟩
      exact hcl _ hle hp (Nat.minFac_dvd x)
    · have hp_sq : p * p ≤ x := (Nat.mul_le_mul hp_le hp_le).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec x).1
      have heq : p = x := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hdvd
      rw [heq] at hp_sq; nlinarith
  have hc6 : 1 ≤ R → R + 3 ≤ M →
      (((∀ p ≤ isqrtExec (M - R), Nat.Prime p → ¬ (p ∣ (M - R))) ∧
        (∀ q_u ≤ isqrtExec (M + R), Nat.Prime q_u → ¬ (q_u ∣ (M + R)))) ↔
        (LPFownershipRules.lpfCofactor (M - R) = 1 ∧ LPFownershipRules.lpfCofactor (M + R) = 1)) := by
    intro hR1 hR3
    have hlo2 : 2 ≤ M - R := by linarith [Nat.sub_add_cancel (show R ≤ M by linarith)]
    rw [hclear_iff_cof1 hlo2, hclear_iff_cof1 (by linarith : 2 ≤ M + R)]
  have hB1 : (2 * m * (m + 1) - 1) + 1 = 2 * m * (m + 1) := Nat.sub_add_cancel (by nlinarith)
  have hsq_id : 2 * ((2 * m * (m + 1) - 1) + 1) + 1 = (2 * m + 1) ^ 2 := by rw [hB1]; ring
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, by linarith, fun hB => by linarith, hsq_id⟩

theorem quotientOne_twelve_rules_and_active_alphabet_coverage
    {M ℓ₁ ℓ₂ r d q a : ℕ} (hℓ : M < ℓ₁ ∧ ℓ₁ ≤ ℓ₂ ∧ ℓ₂ < 2 * M)
    (hr : r ≤ M) (hodd : (M - r) % 2 = 1) (hd1 : 1 ≤ d) (ha1 : 1 ≤ a) :
    Topologies.ModularTopologies.qrEncode (2 * M) ℓ₁ = (1, 2 * M - ℓ₁) ∧
    (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₁).2 -
      (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₂).2 = ℓ₂ - ℓ₁ ∧
    Nat.gcd (M - r) (M + r) = Nat.gcd M r ∧
    Nat.gcd (2 * M) (M - r) = Nat.gcd M r ∧
    (d ∣ 2 * M ↔ (d / Nat.gcd d 2) ∣ M) ∧
    ((Topologies.ModularTopologies.qrEncode (M - r) (q ^ a)).2 = 0 ↔
      r % (q ^ a) = M % (q ^ a)) ∧
    (upperPrimeGoldbachWinners M).card +
      ((activeObstructionAlphabet M).biUnion (clippedBadUpperClass M)).card =
      (upperPrimeCandidates M).card := by
  have hqr_one : ∀ {ℓ : ℕ}, M < ℓ → ℓ < 2 * M → Topologies.ModularTopologies.qrEncode (2 * M) ℓ = (1, 2 * M - ℓ) := by
    intro ℓ hMℓ hℓ2M; unfold Topologies.ModularTopologies.qrEncode
    have h2M_eq : 2 * M = (2 * M - ℓ) + 1 * ℓ := by linarith [Nat.sub_add_cancel hℓ2M.le]
    have hrem_lt : 2 * M - ℓ < ℓ := by linarith [Nat.sub_add_cancel hℓ2M.le]
    conv_lhs => rw [h2M_eq]
    rw [Nat.add_mul_div_right _ _ (by linarith), Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hr1 := hqr_one hℓ.1 (hℓ.2.1.trans_lt hℓ.2.2)
  have hr2 := hqr_one (hℓ.1.trans_le hℓ.2.1) hℓ.2.2
  have hdiff : (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₁).2 -
      (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₂).2 = ℓ₂ - ℓ₁ := by
    rw [hr1, hr2]; dsimp only
    apply Nat.sub_eq_of_eq_add
    have := Nat.sub_add_cancel (hℓ.2.1.trans_lt hℓ.2.2).le
    have := Nat.sub_add_cancel hℓ.2.2.le
    have := Nat.sub_add_cancel hℓ.2.1; linarith
  have hsub_Mr : (M - r) + r = M := Nat.sub_add_cancel hr
  have hgcd_2M : Nat.gcd (2 * M) (M - r) = Nat.gcd M r := by
    apply Nat.dvd_antisymm
    · set c := Nat.gcd (2 * M) (M - r)
      have hc_lo : c ∣ M - r := Nat.gcd_dvd_right _ _
      have hc_2M : c ∣ 2 * M := Nat.gcd_dvd_left _ _
      have hc_cop2 : Nat.Coprime c 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
        fun hd2 => by have := Nat.mod_eq_zero_of_dvd (dvd_trans hd2 hc_lo); linarith).symm
      have hc_M : c ∣ M := hc_cop2.dvd_of_dvd_mul_left hc_2M
      have hc_r : c ∣ r := (Nat.sub_sub_self hr) ▸ Nat.dvd_sub hc_M hc_lo
      exact Nat.dvd_gcd hc_M hc_r
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left M r) 2)
        (Nat.dvd_sub (Nat.gcd_dvd_left M r) (Nat.gcd_dvd_right M r))
  have hgcd_lr : Nat.gcd (M - r) (M + r) = Nat.gcd M r := by
    apply Nat.dvd_antisymm
    · rw [← hgcd_2M]
      have hsum : (M - r) + (M + r) = 2 * M := by linarith
      exact Nat.dvd_gcd (hsum ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _)
    · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left M r) (Nat.gcd_dvd_right M r))
        (dvd_add (Nat.gcd_dvd_left M r) (Nat.gcd_dvd_right M r))
  have hdvd_d : d ∣ 2 * M ↔ (d / Nat.gcd d 2) ∣ M := by
    have _ := hd1
    have hg2_pos : 1 ≤ Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d Nat.two_pos
    have hg2_le : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd Nat.two_pos (Nat.gcd_dvd_right d 2)
    rcases le_or_gt (Nat.gcd d 2) 1 with hle1 | hgt1
    · have hcop : Nat.Coprime d 2 := le_antisymm hle1 hg2_pos
      have hg2_eq1 : Nat.gcd d 2 = 1 := hcop
      rw [hg2_eq1, Nat.div_one]
      exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h 2⟩
    · have hg2_eq2 : Nat.gcd d 2 = 2 := le_antisymm hg2_le (Nat.succ_le_of_lt hgt1)
      have hd2 : 2 ∣ d := hg2_eq2 ▸ Nat.gcd_dvd_left d 2
      have hd_eq : 2 * (d / 2) = d := Nat.mul_div_cancel' hd2
      rw [hg2_eq2]; conv_lhs => rw [← hd_eq]
      exact mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)
  have hmod_qa : (Topologies.ModularTopologies.qrEncode (M - r) (q ^ a)).2 = 0 ↔ r % (q ^ a) = M % (q ^ a) := by
    dsimp only [Topologies.ModularTopologies.qrEncode]
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
    · rw [Nat.zero_pow (by linarith), Nat.mod_zero, Nat.mod_zero, Nat.mod_zero]
      exact ⟨fun h0 => le_antisymm hr (Nat.sub_eq_zero_iff_le.mp h0), fun heq => by rw [heq, Nat.sub_self]⟩
    · rw [← Nat.dvd_iff_mod_eq_zero, (mod_eq_iff_dvd_sub (pow_pos hq_pos a) hr).symm]
  have hbi_eq : (activeObstructionAlphabet M).biUnion (clippedBadUpperClass M) =
      (upperPrimeCandidates M).filter (fun u => ¬ Nat.Prime (2 * M - u)) := by
    ext u; simp only [Finset.mem_biUnion, clippedBadUpperClass, Finset.mem_filter]
    constructor
    · rintro ⟨q_o, hqo_in, hu_cand, hmod0, hsq_le⟩
      refine ⟨hu_cand, fun hpr_u => ?_⟩
      have hqo_pr : Nat.Prime q_o := (Finset.mem_filter.mp (Finset.mem_filter.mp hqo_in).1).2
      have hqo3 : 3 ≤ q_o := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqo_in).1).1).1
      have hdvd : q_o ∣ (2 * M - u) := Nat.dvd_of_mod_eq_zero hmod0
      have heq : q_o = 2 * M - u := (Nat.prime_dvd_prime_iff_eq hqo_pr hpr_u).mp hdvd
      have hle : q_o * q_o ≤ 2 * M - u := Nat.le_sub_of_add_le' hsq_le
      rw [← heq] at hle; nlinarith
    · rintro ⟨hu_cand, hnp_u⟩
      obtain ⟨hu_icc, hu_pr⟩ := Finset.mem_filter.mp hu_cand
      obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
      have h3_2M : 3 ≤ 2 * M := by
        by_contra h; rw [Nat.sub_eq_zero_of_le (by linarith)] at hu_hi; linarith [hu_pr.two_le]
      have hu_2M : u + 3 ≤ 2 * M := by linarith [Nat.sub_add_cancel h3_2M]
      have hM1_loc : 1 ≤ M := by linarith
      have hdiff_u2 : 2 ≤ 2 * M - u := by
        have := Nat.sub_add_cancel (show u ≤ 2 * M by linarith); linarith
      set q_o := LPFownershipRules.lpfOf (2 * M - u)
      obtain ⟨hqo_pr, hqo_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := 2 * M - u) ⟨hdiff_u2, hnp_u⟩
      have hqq_le : q_o * q_o ≤ 2 * M - u :=
        (Nat.mul_le_mul_left q_o hqo_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor _).le
      have hu_odd : u % 2 = 1 := hu_pr.eq_two_or_odd.resolve_left (by linarith)
      have hdiff_odd : (2 * M - u) % 2 = 1 := by
        have hm := congrArg (· % 2) (Nat.sub_add_cancel (show u ≤ 2 * M by linarith))
        rw [Nat.add_mod, hu_odd, Nat.mul_mod_right] at hm
        rcases Nat.mod_two_eq_zero_or_one (2 * M - u) with h0 | h1
        · rw [h0] at hm; norm_num at hm
        · exact h1
      have hqo_ne2 : q_o ≠ 2 := fun h2 => by
        have hd2 : 2 ∣ (2 * M - u) :=
          Eq.subst (motive := fun x => x ∣ 2 * M - u) h2 (Nat.minFac_dvd (2 * M - u))
        have := Nat.mod_eq_zero_of_dvd hd2; linarith
      have hqo3 : 3 ≤ q_o := Nat.succ_le_of_lt (lt_of_le_of_ne hqo_pr.two_le hqo_ne2.symm)
      have hqo_sq_m1 : q_o * q_o ≤ M - 1 := by
        have := Nat.sub_add_cancel (show u ≤ 2 * M by linarith)
        have := Nat.sub_add_cancel hM1_loc; linarith
      have hqo_isqrt : q_o ≤ isqrtExec (M - 1) := by
        by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have := Nat.mul_le_mul h1 h1
        linarith [(Topologies.Domains.NaturalNumbers.isqrtExec_spec (M - 1)).2]
      have hnd_2M : ¬ (q_o ∣ 2 * M) :=
        (protective_and_complete_shield_laws (E := 2 * M) (g := u) (q := 2) (r_E := 3) (R := 1) (B := 0) hM1_loc le_rfl).2.1
          (by linarith) (by linarith) hu_pr |>.2.2
      exact ⟨q_o, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqo3, hqo_isqrt⟩, hqo_pr⟩, hnd_2M⟩,
        hu_cand, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _),
        by linarith [Nat.sub_add_cancel (show u ≤ 2 * M by linarith)]⟩
  refine ⟨hr1, hdiff, hgcd_lr, hgcd_2M, hdvd_d, hmod_qa, ?_⟩
  rw [hbi_eq]; exact card_filter_add_card_filter_not _ _

theorem local_antiShield_rays_diameter_triangle_and_factorial_bracket
    {M q P_N k a_slot N r E t k_fac A p_leg q_f : ℕ}
    (A_legs Owners : Finset ℕ) (hq : Nat.Prime q) (hq_odd : q ≠ 2) :
    let fk := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec k_fac
    let fk1 := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec (k_fac + 1)
    Disjoint (localRawShieldResidues M q) (localRawAntiShieldResidues M q) ∧
    (localRawShieldResidues M q).card + (localRawAntiShieldResidues M q).card = q ∧
    (q ∣ M → (localRawAntiShieldResidues M q).card = q - 1) ∧
    (¬ (q ∣ M) → (localRawAntiShieldResidues M q).card = q - 2) ∧
    (q ∣ P_N →
      (Topologies.ModularTopologies.qrEncode (antiShieldRayPoint P_N k a_slot) q).2 = a_slot % q) ∧
    (3 ≤ M → r ∈ LPFownershipRules.midpointOddRadiusFinset M →
      (∀ p_b ≤ N, Nat.Prime p_b →
        ¬ (p_b ∣ (M - r) ∧ p_b < M - r) ∧ ¬ (p_b ∣ (M + r) ∧ p_b < M + r)) →
      M - r < (N + 1) ^ 2 → M + r < (N + 1) ^ 2 →
      Nat.Prime (M - r) ∧ Nat.Prime (M + r)) ∧
    ((∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
      (∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q) →
      ((A_legs.filter (fun a =>
        (Topologies.ModularTopologies.qrEncode (E - a) q).2 = 0)).card) ≤ 1) ∧
    ((∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
      (∀ a ∈ A_legs, ¬ Nat.Prime (E - a) → LPFownershipRules.lpfOf (E - a) ∈ Owners) →
      (∀ q' ∈ Owners, q' % 2 = 1 ∧ ∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q') →
      A_legs.card - Owners.card ≤ (A_legs.filter (fun a => Nat.Prime (E - a))).card) ∧
    (0 < r → r < M → Nat.Prime (M + r) → Nat.Prime t → t ≠ 2 → t < M + r →
      let H := (M + r) ^ 2 + (M - r) ^ 2
      (¬ (t ∣ (M - r)) ↔
        (Topologies.ModularTopologies.qrEncode (M + r) t).2 ≠
          (Topologies.ModularTopologies.qrEncode (2 * M) t).2) ∧
      (¬ (t ∣ (M - r)) ↔
        (Topologies.ModularTopologies.qrEncode r t).2 ≠
          (Topologies.ModularTopologies.qrEncode M t).2) ∧
      (¬ (t ∣ (M - r)) ↔
        (Topologies.ModularTopologies.qrEncode H t).2 ≠
          (Topologies.ModularTopologies.qrEncode ((2 * M) ^ 2) t).2)) ∧
    (fk ≤ A → A ≤ fk1 → p_leg ≤ A - fk → 1 ≤ q_f → q_f ≤ k_fac →
      A - p_leg = fk + ((A - fk) - p_leg) ∧
      A - p_leg = fk1 - ((fk1 - A) + p_leg) ∧
      (q_f ∣ (A - p_leg) ↔ q_f ∣ ((A - fk) - p_leg))) := by
  dsimp only
  have hq3 : 3 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne hq.two_le hq_odd.symm)
  have hdisj_loc : Disjoint (localRawShieldResidues M q) (localRawAntiShieldResidues M q) :=
    Finset.disjoint_sdiff
  have hcard_sum : (localRawShieldResidues M q).card + (localRawAntiShieldResidues M q).card = q := by
    unfold localRawAntiShieldResidues
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans (Finset.card_range q)
  have hdvd_card : q ∣ M → (localRawAntiShieldResidues M q).card = q - 1 := fun hd => by
    have hm0 : M % q = 0 := Nat.mod_eq_zero_of_dvd hd
    have hsh : localRawShieldResidues M q = {0} := by
      ext c
      rw [localRawShieldResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      dsimp only [Topologies.ModularTopologies.qrEncode]
      rw [hm0, Nat.sub_zero, Nat.mod_self, or_self]
      exact ⟨fun h => h.2, by rintro rfl; exact ⟨hq.pos, rfl⟩⟩
    rw [hsh, Finset.card_singleton] at hcard_sum
    exact (Nat.sub_eq_of_eq_add (by linarith : q = (localRawAntiShieldResidues M q).card + 1)).symm
  have hndvd_card : ¬ (q ∣ M) → (localRawAntiShieldResidues M q).card = q - 2 := fun hnd => by
    set m0 := M % q
    have hm0_lt : m0 < q := Nat.mod_lt M hq.pos
    have hm0_pos : 0 < m0 := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hsub_lt : q - m0 < q := Nat.sub_lt hq.pos hm0_pos
    have hne_pair : m0 ≠ q - m0 := fun heq => by
      have h2m : 2 * m0 = q := by linarith [Nat.sub_add_cancel hm0_lt.le]
      exact hq_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ⟨m0, h2m.symm⟩).symm
    have hsh : localRawShieldResidues M q = {m0, q - m0} := by
      ext c
      rw [localRawShieldResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [Topologies.ModularTopologies.qrEncode]
      change (c < q ∧ (c = m0 ∨ c = (q - m0) % q)) ↔ (c = m0 ∨ c = q - m0)
      rw [Nat.mod_eq_of_lt hsub_lt]
      exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨hm0_lt, Or.inl rfl⟩; exact ⟨hsub_lt, Or.inr rfl⟩⟩
    rw [hsh, Finset.card_pair hne_pair] at hcard_sum
    exact (Nat.sub_eq_of_eq_add (by linarith : q = (localRawAntiShieldResidues M q).card + 2)).symm
  have hray_mod : q ∣ P_N → (Topologies.ModularTopologies.qrEncode (antiShieldRayPoint P_N k a_slot) q).2 = a_slot % q := by
    rintro ⟨u, rfl⟩
    unfold antiShieldRayPoint Topologies.ModularTopologies.qrDecode Topologies.ModularTopologies.qrEncode
    dsimp only
    rw [show k * (q * u) + a_slot = a_slot + (k * u) * q by ring, Nat.add_mul_mod_self_right]
  have hsq_bar : 3 ≤ M → r ∈ LPFownershipRules.midpointOddRadiusFinset M →
      (∀ p_b ≤ N, Nat.Prime p_b → ¬ (p_b ∣ (M - r) ∧ p_b < M - r) ∧ ¬ (p_b ∣ (M + r) ∧ p_b < M + r)) →
      M - r < (N + 1) ^ 2 → M + r < (N + 1) ^ 2 → Nat.Prime (M - r) ∧ Nat.Prime (M + r) := by
    intro _ hr_mem hno hlo_sq hhi_sq
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hr_mem
    have hcert : ∀ x : ℕ, 2 ≤ x → x < (N + 1) ^ 2 → (∀ p_b ≤ N, Nat.Prime p_b → ¬ (p_b ∣ x ∧ p_b < x)) → Nat.Prime x := by
      intro x hx2 hx_sq hnx; by_contra hnp
      obtain ⟨hp, hp_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := x) ⟨hx2, hnp⟩
      have hpp : x.minFac * x.minFac ≤ x :=
        (Nat.mul_le_mul_left x.minFac hp_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor x).le
      have hpN : x.minFac ≤ N := by
        by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have := Nat.mul_le_mul h1 h1; nlinarith [sq (N + 1)]
      have hlt_x : x.minFac < x := by nlinarith [hp.two_le]
      exact hnx x.minFac hpN hp ⟨Nat.minFac_dvd x, hlt_x⟩
    exact ⟨hcert (M - r) (by linarith [hb.2.2.1]) hlo_sq (fun p hpN hp => (hno p hpN hp).1),
           hcert (M + r) (by linarith [hb.2.2.2.1]) hhi_sq (fun p hpN hp => (hno p hpN hp).2)⟩
  have hdiam_one : ∀ {q' : ℕ}, q' % 2 = 1 →
      (∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
      (∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q') →
      (A_legs.filter (fun a => (Topologies.ModularTopologies.qrEncode (E - a) q').2 = 0)).card ≤ 1 := by
    intro q' hq'_odd hlegs hspan
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨haL, hma⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbL, hmb⟩ := Finset.mem_filter.mp hb
    have hlt_imp_false : ∀ {u v : ℕ}, u ∈ A_legs → v ∈ A_legs →
        (E - u) % q' = 0 → (E - v) % q' = 0 → u < v → False := by
      intro u v hu hv hmu hmv huv
      have huE := (hlegs u hu).2.2; have hvE := (hlegs v hv).2.2
      have hdiff_E : (E - u) - (E - v) = v - u := Nat.sub_eq_of_eq_add
        (by linarith [Nat.sub_add_cancel huE, Nat.sub_add_cancel hvE, Nat.sub_add_cancel huv.le])
      have hq_dv : q' ∣ (v - u) := hdiff_E ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hmu) (Nat.dvd_of_mod_eq_zero hmv)
      have h2_dv : 2 ∣ (v - u) := by
        apply Nat.dvd_of_mod_eq_zero
        have hm := congrArg (· % 2) (Nat.sub_add_cancel huv.le)
        rw [Nat.add_mod, (hlegs u hu).1, (hlegs v hv).1] at hm
        rcases Nat.mod_two_eq_zero_or_one (v - u) with h0 | h1; exact h0; rw [h1] at hm; norm_num at hm
      have hcop2q : Nat.Coprime 2 q' := Nat.prime_two.coprime_iff_not_dvd.mpr
        fun hd => by have := Nat.mod_eq_zero_of_dvd hd; linarith
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) (hcop2q.mul_dvd_of_dvd_of_dvd h2_dv hq_dv)
      exact (not_le_of_gt (hspan u hu v hv huv)) hle
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hlt_imp_false haL hbL hma hmb hlt)
    · rfl
    · exact False.elim (hlt_imp_false hbL haL hmb hma hgt)
  have hdiam_q := hdiam_one (hq.eq_two_or_odd.resolve_left hq_odd)
  have hdiam_pool : (∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
      (∀ a ∈ A_legs, ¬ Nat.Prime (E - a) → LPFownershipRules.lpfOf (E - a) ∈ Owners) →
      (∀ q' ∈ Owners, q' % 2 = 1 ∧ ∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q') →
      A_legs.card - Owners.card ≤ (A_legs.filter (fun a => Nat.Prime (E - a))).card := by
    intro hlegs hcov hown
    set A_pr := A_legs.filter (fun a => Nat.Prime (E - a))
    set A_cp := A_legs.filter (fun a => ¬ Nat.Prime (E - a))
    have hpart : A_pr.card + A_cp.card = A_legs.card := card_filter_add_card_filter_not _ _
    have hsub_bi : A_cp ⊆ Owners.biUnion (fun q' =>
        A_legs.filter (fun a => (Topologies.ModularTopologies.qrEncode (E - a) q').2 = 0)) := fun a ha => by
      obtain ⟨haL, hnp⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨LPFownershipRules.lpfOf (E - a), hcov a haL hnp,
        Finset.mem_filter.mpr ⟨haL, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)⟩⟩
    have hcp_le : A_cp.card ≤ Owners.card := calc A_cp.card
        ≤ (Owners.biUnion _).card := Finset.card_le_card hsub_bi
      _ ≤ ∑ q' ∈ Owners, (A_legs.filter (fun a => (Topologies.ModularTopologies.qrEncode (E - a) q').2 = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q' ∈ Owners, 1 := Finset.sum_le_sum fun q' hq' => hdiam_one (hown q' hq').1 hlegs (hown q' hq').2
      _ = Owners.card := by simp
    exact Nat.sub_le_of_le_add (by linarith)
  have htri : 0 < r → r < M → Nat.Prime (M + r) → Nat.Prime t → t ≠ 2 → t < M + r →
      let H := (M + r) ^ 2 + (M - r) ^ 2
      (¬ (t ∣ (M - r)) ↔ (Topologies.ModularTopologies.qrEncode (M + r) t).2 ≠
        (Topologies.ModularTopologies.qrEncode (2 * M) t).2) ∧
      (¬ (t ∣ (M - r)) ↔ (Topologies.ModularTopologies.qrEncode r t).2 ≠
        (Topologies.ModularTopologies.qrEncode M t).2) ∧
      (¬ (t ∣ (M - r)) ↔ (Topologies.ModularTopologies.qrEncode H t).2 ≠
        (Topologies.ModularTopologies.qrEncode ((2 * M) ^ 2) t).2) := by
    intro _ hrM hp_Mr ht ht_ne2 ht_lt; dsimp only [Topologies.ModularTopologies.qrEncode]
    have hsubM : (M - r) + r = M := Nat.sub_add_cancel hrM.le
    have h1 : (M + r) % t = (2 * M) % t ↔ t ∣ (M - r) := by
      rw [mod_eq_iff_dvd_sub ht.pos (by linarith), show 2 * M - (M + r) = M - r from Nat.sub_eq_of_eq_add (by linarith)]
    have h2 : r % t = M % t ↔ t ∣ (M - r) := mod_eq_iff_dvd_sub ht.pos hrM.le
    have hH_le : (M + r) ^ 2 + (M - r) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
    have hH_diff : (2 * M) ^ 2 - ((M + r) ^ 2 + (M - r) ^ 2) = 2 * (M + r) * (M - r) :=
      Nat.sub_eq_of_eq_add (by nlinarith)
    have ht_nd2 : ¬ (t ∣ 2) := fun hd => ht_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd)
    have ht_nd_Mr : ¬ (t ∣ M + r) := fun hd =>
      (ne_of_lt ht_lt) ((Nat.prime_dvd_prime_iff_eq ht hp_Mr).mp hd)
    have h3 : ((M + r) ^ 2 + (M - r) ^ 2) % t = ((2 * M) ^ 2) % t ↔ t ∣ (M - r) := by
      rw [mod_eq_iff_dvd_sub ht.pos hH_le, hH_diff]
      exact ⟨fun hd => (ht.dvd_mul.mp hd).resolve_left
        (fun hd_left => (ht.dvd_mul.mp hd_left).elim ht_nd2 ht_nd_Mr),
        fun hd => dvd_mul_of_dvd_right hd _⟩
    exact ⟨not_congr h1.symm, not_congr h2.symm, not_congr h3.symm⟩
  refine ⟨hdisj_loc, hcard_sum, hdvd_card, hndvd_card, hray_mod, hsq_bar, hdiam_q, hdiam_pool, htri, ?_⟩
  intro hfk_A hA_fk1 hp_sub hqf1 hqfk
  set fk := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec k_fac
  set fk1 := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec (k_fac + 1)
  have s1 := Nat.sub_add_cancel hfk_A
  have s2 := Nat.sub_add_cancel hA_fk1
  have s3 := Nat.sub_add_cancel hp_sub
  have s4 := Nat.sub_add_cancel (show p_leg ≤ A by linarith)
  have heq1 : A - p_leg = fk + ((A - fk) - p_leg) := by linarith
  have heq2 : A - p_leg = fk1 - ((fk1 - A) + p_leg) :=
    (Nat.sub_eq_of_eq_add (by linarith : fk1 = (A - p_leg) + ((fk1 - A) + p_leg))).symm
  have hqf_fk : q_f ∣ fk :=
    (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd k_fac).2 q_f hqf1 hqfk
  exact ⟨heq1, heq2, by rw [heq1]; exact Nat.dvd_add_right hqf_fk⟩

end

end ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
