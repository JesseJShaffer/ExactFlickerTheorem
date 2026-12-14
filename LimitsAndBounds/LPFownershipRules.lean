module

public import LimitsAndBounds.CompositeKnowledgeRules
public import ExactSpecies.PvenDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules

@[expose] public section

/-- Canonical least prime factor `lpfOf n := n.minFac` (`≥ 2` for `n ≥ 2`). -/
def lpfOf (n : ℕ) : ℕ := n.minFac

/-- **Greatest Proper Divisor / Canonical LPF Cofactor `GPD(n) = lpfCofactor n := n / n.minFac` (`2026-10-12` §2.2):** -/
def lpfCofactor (n : ℕ) : ℕ := n / n.minFac

/-- Iterated LPF peel `iterLPFCofactor k n = T^[k](n)` removing one least prime factor per step (`2026-10-12` §2.3). -/
def iterLPFCofactor : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterLPFCofactor k (lpfCofactor n)

/-- Canonical ascending `LPFSignature(n) = [(p_1, e_1), ..., (p_k, e_k)]` (`p_1 < ... < p_k`, `2026-10-24` §1). -/
def lpfSignature (n : ℕ) : List (ℕ × ℕ) :=
  ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).sort (· ≤ ·)).map
    (fun p => (p, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

/-- **Four Exhaustive Joint-Owner Cofactor Regimes on Physical Pairs `(L, U) = (M - R, M + R)` (`S02.3`–`S02.4`):** -/
inductive JointCofactorRegime where
  | PP | PC | CP | CC
  deriving DecidableEq, Repr

def classifyJointCofactorRegime (M R : ℕ) : JointCofactorRegime :=
  let L := M - R
  let U := M + R
  let z := lpfCofactor L
  let w := lpfCofactor U
  if z == 1 then (if w == 1 then .PP else .PC)
  else (if w == 1 then .CP else .CC)

/-- Physical odd-endpoint MUR radius carrier `R_M = {R ≤ M - 3 | (M - R) % 2 = 1}` of exact cardinality `⌊(M - 1) / 2⌋` (`S02` §2). -/
def midpointOddRadiusFinset (M : ℕ) : Finset ℕ :=
  (Finset.range (M - 2)).filter (fun R => (M - R) % 2 = 1)

/-- **First Proper Pair-Obstruction Owner `pairProperOwner M R` (`S02.8`, `MISC-S02-002`):** -/
def pairProperOwner (M R : ℕ) : ℕ :=
  let L := M - R
  let U := M + R
  if CompositeKnowledgeRules.IsProperComposite L then
    if CompositeKnowledgeRules.IsProperComposite U then
      Topologies.Domains.NaturalNumbers.natMin (lpfOf L) (lpfOf U)
    else lpfOf L
  else if CompositeKnowledgeRules.IsProperComposite U then lpfOf U
  else 0

/-- **`CR-PHY-002` Anchored New-LPF-Owner Sieve `New_r(B, W_m, L)` (`CatalanRefocus` Step 01 §5):** -/
def anchoredNewOwnerFinset (B W_m r L : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 L).filter (fun s => r ∣ (B + s) ∧ Nat.Coprime s W_m ∧ r * r ≤ B + s)).image (B + ·)

theorem lpfOf_mul_lpfCofactor (n : ℕ) : lpfOf n * lpfCofactor n = n :=
  Nat.mul_div_cancel' (Nat.minFac_dvd n)

theorem natMin_eq_min (x y : ℕ) :
    Topologies.Domains.NaturalNumbers.natMin x y = min x y := by
  unfold Topologies.Domains.NaturalNumbers.natMin
  rcases le_total x y with hxy | hyx
  · rw [Nat.sub_eq_zero_of_le hxy, Nat.sub_zero, min_eq_left hxy]
  · rw [Nat.sub_sub_self hyx, min_eq_right hyx]

/-- Arithmetic and parity invariants for any `R ∈ midpointOddRadiusFinset M` (`0` arithmetic tactic helper). -/
theorem mem_midpointOddRadiusFinset_bounds {M R : ℕ} (hR : R ∈ midpointOddRadiusFinset M) :
    3 ≤ M ∧ R + 3 ≤ M ∧ 3 ≤ M - R ∧ 3 ≤ M + R ∧ M + R ≤ 2 * M ∧
    (M - R) + R = M ∧ (M - R) + (M + R) = 2 * M ∧
    (M - R) % 2 = 1 ∧ (M + R) % 2 = 1 := by
  obtain ⟨hR_rng, hodd_L⟩ := Finset.mem_filter.mp hR
  have hR_lt : R < M - 2 := Finset.mem_range.mp hR_rng
  have hM2_pos : 1 ≤ M - 2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le R) hR_lt)
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt2
    have h0 : M - 2 = 0 := Nat.sub_eq_zero_of_le (by linarith)
    linarith
  have hM2_eq : (M - 2) + 2 = M := Nat.sub_add_cancel hM_ge2
  have hR3 : R + 3 ≤ M := by linarith
  have hMR_eq : (M - R) + R = M := Nat.sub_add_cancel (by linarith)
  have hodd_U : (M + R) % 2 = 1 := by
    have hU_eq : M + R = (M - R) + 2 * R := by linarith
    rw [hU_eq, Nat.add_mul_mod_self_left]
    exact hodd_L
  exact ⟨by linarith, hR3, by linarith, by linarith, by linarith,
    hMR_eq, by linarith, hodd_L, hodd_U⟩

private theorem eDepthExec_prime_self_and_other {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 1 ∧
    (q ≠ p → Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p q = 0) := by
  obtain ⟨hd, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp.pos hp.two_le
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · by_contra hgt
      have h2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p :=
        Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : p * p ≤ p := Nat.le_of_dvd hp.pos (by simpa [sq] using dvd_trans (pow_dvd_pow p h2) hd)
      have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
      linarith [hp.pos]
    · by_contra h0
      have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 0 :=
        Nat.eq_zero_of_not_pos h0
      rw [he0, zero_add, pow_one] at hnot
      exact hnot (dvd_refl p)
  · intro hne
    obtain ⟨hdq, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp.pos hq.two_le
    by_contra hne0
    have hqp : q ∣ p := dvd_trans (dvd_pow_self q hne0) hdq
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)

theorem bigOmega_mul_prime {p m : ℕ} (hp : Nat.Prime p) (hm1 : 1 ≤ m) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (p * m) =
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m + 1 := by
  have hpm1 : 1 ≤ p * m := Nat.mul_pos hp.pos hm1
  have hsupp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport (p * m) =
      insert p (Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m) := by
    ext q
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hpm1,
      Finset.mem_insert,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1]
    constructor
    · rintro ⟨hq, hq_dvd⟩
      rcases hq.dvd_mul.mp hq_dvd with hqp | hqm
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
      · exact Or.inr ⟨hq, hqm⟩
    · rintro (rfl | ⟨hq, hqm⟩)
      · exact ⟨hp, dvd_mul_right q m⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hqm p⟩
  unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hsupp]
  set S := Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport m
  by_cases hpS : p ∈ S
  · rw [Finset.insert_eq_of_mem hpS, ← Finset.add_sum_erase S _ hpS,
      ← Finset.add_sum_erase S _ hpS]
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos hm1 hp,
      (eDepthExec_prime_self_and_other hp hp).1]
    have hcongr : ∑ x ∈ S.erase p,
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p * m) x =
        ∑ x ∈ S.erase p, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m x := by
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
      have hq_pr : Nat.Prime q :=
        ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hq_mem).1
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos hm1 hq_pr,
        (eDepthExec_prime_self_and_other hp hq_pr).2 hq_ne, zero_add]
    rw [hcongr]
    ring
  · rw [Finset.sum_insert hpS,
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos hm1 hp,
      (eDepthExec_prime_self_and_other hp hp).1]
    have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m p = 0 := by
      obtain ⟨hdm, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hm1 hp.two_le
      by_contra hne0
      have hpm : p ∣ m := dvd_trans (dvd_pow_self p hne0) hdm
      exact hpS ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mpr ⟨hp, hpm⟩)
    rw [he0, add_zero]
    have hcongr : ∑ x ∈ S,
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p * m) x =
        ∑ x ∈ S, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec m x := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_ne : q ≠ p := fun h => hpS (h ▸ hq)
      have hq_pr : Nat.Prime q :=
        ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hq).1
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hp.pos hm1 hq_pr,
        (eDepthExec_prime_self_and_other hp hq_pr).2 hq_ne, zero_add]
    rw [hcongr]
    ring

theorem bigOmega_one : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 1 = 0 := rfl

private theorem iterLPFCofactor_terminal_aux :
    ∀ k m : ℕ, 2 ≤ m →
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m = k + 1 →
      Nat.Prime (iterLPFCofactor k m) ∧ iterLPFCofactor k m ∣ m ∧
      (∀ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset m,
        q ≤ iterLPFCofactor k m) := by
  intro k
  induction k with
  | zero =>
    intro m hm2 hom
    have hm1 : 1 ≤ m := by linarith
    have hp : Nat.Prime (lpfOf m) := Nat.minFac_prime (by linarith)
    have hmul : lpfOf m * lpfCofactor m = m := lpfOf_mul_lpfCofactor m
    have hz1 : 1 ≤ lpfCofactor m := by
      by_contra hz0
      rw [Nat.eq_zero_of_not_pos hz0, mul_zero] at hmul
      linarith
    have hom_eq := bigOmega_mul_prime hp hz1
    rw [hmul, hom] at hom_eq
    have hz_om0 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (lpfCofactor m) = 0 := by
      linarith
    have hz_eq1 : lpfCofactor m = 1 := by
      rcases eq_or_lt_of_le hz1 with h1 | hgt1
      · exact h1.symm
      · exfalso
        have hpr_z : Nat.Prime (lpfCofactor m).minFac := Nat.minFac_prime (by linarith)
        have hmem_z : (lpfCofactor m).minFac ∈
            Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport (lpfCofactor m) :=
          (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hz1).mpr
            ⟨hpr_z, Nat.minFac_dvd _⟩
        obtain ⟨_, hnot0⟩ :=
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hz1 hpr_z.two_le
        have he_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec
            (lpfCofactor m) (lpfCofactor m).minFac := by
          by_contra h0
          rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot0
          exact hnot0 (Nat.minFac_dvd _)
        have hge : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (lpfCofactor m) :=
          he_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_z)
        linarith
    rw [hz_eq1, mul_one] at hmul
    have hm_pr : Nat.Prime m := hmul ▸ hp
    dsimp only [iterLPFCofactor]
    refine ⟨hm_pr, dvd_refl m, fun q hq => ?_⟩
    obtain ⟨_, hqm⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hq
    exact Nat.le_of_dvd hm1 hqm
  | succ k ih =>
    intro m hm2 hom
    have hm1 : 1 ≤ m := by linarith
    have hp : Nat.Prime (lpfOf m) := Nat.minFac_prime (by linarith)
    have hmul : lpfOf m * lpfCofactor m = m := lpfOf_mul_lpfCofactor m
    have hz1 : 1 ≤ lpfCofactor m := by
      by_contra hz0
      rw [Nat.eq_zero_of_not_pos hz0, mul_zero] at hmul
      linarith
    have hom_eq := bigOmega_mul_prime hp hz1
    rw [hmul, hom] at hom_eq
    have hz_om : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (lpfCofactor m) = k + 1 := by
      linarith
    have hz2 : 2 ≤ lpfCofactor m := by
      rcases eq_or_lt_of_le hz1 with h1 | hgt1
      · exfalso; rw [← h1, bigOmega_one] at hz_om; linarith
      · exact Nat.succ_le_of_lt hgt1
    dsimp only [iterLPFCofactor]
    obtain ⟨ht_pr, ht_dvd_z, ht_max⟩ := ih (lpfCofactor m) hz2 hz_om
    refine ⟨ht_pr, ht_dvd_z.trans ⟨lpfOf m, by linarith⟩, fun q hq => ?_⟩
    obtain ⟨hq_pr, hqm⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hm1).mp hq
    rw [← hmul] at hqm
    rcases hq_pr.dvd_mul.mp hqm with hq_lpf | hq_z
    · have hq_eq : q = lpfOf m := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hq_lpf
      have hz_min_pr : Nat.Prime (lpfCofactor m).minFac := Nat.minFac_prime (by linarith)
      have hlpf_le_z : lpfOf m ≤ (lpfCofactor m).minFac :=
        Nat.minFac_le_of_dvd hz_min_pr.two_le ((Nat.minFac_dvd (lpfCofactor m)).trans ⟨lpfOf m, by linarith⟩)
      have hz_mem : (lpfCofactor m).minFac ∈
          ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset (lpfCofactor m) :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mpr
          ⟨hz_min_pr, Nat.minFac_dvd _⟩
      exact hq_eq ▸ hlpf_le_z.trans (ht_max _ hz_mem)
    · exact ht_max q ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
        (by linarith)).mpr ⟨hq_pr, hq_z⟩)

/-- **`CR-OWN-001` Multiplicative LPF Transfer, Power-Depth Floor & Iterated Reduction to Terminal Prime (`2026-10-12` §§1.3, 2.3):** -/
theorem lpf_transfer_power_floor_and_terminal_reduction {a b n : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
    lpfOf (a * b) = Topologies.Domains.NaturalNumbers.natMin (lpfOf a) (lpfOf b) ∧
    lpfOf n ^ Ω ≤ n ∧
    Nat.Prime (iterLPFCofactor (Ω - 1) n) ∧
    (∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      p ≤ iterLPFCofactor (Ω - 1) n) ∧
    ((lpfCofactor n : ℚ) / (n : ℚ) = 1 / ((lpfOf n : ℚ))) := by
  have hn1 : 1 ≤ n := by linarith
  have hp_n : Nat.Prime (lpfOf n) := Nat.minFac_prime (by linarith)
  have hpa : Nat.Prime (lpfOf a) := Nat.minFac_prime (by linarith)
  have hpb : Nat.Prime (lpfOf b) := Nat.minFac_prime (by linarith)
  have hpab : Nat.Prime (lpfOf (a * b)) := Nat.minFac_prime (by nlinarith)
  have hlpf_ab : lpfOf (a * b) = Topologies.Domains.NaturalNumbers.natMin (lpfOf a) (lpfOf b) := by
    rw [natMin_eq_min]
    apply le_antisymm
    · exact le_min
        (Nat.minFac_le_of_dvd hpa.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd a) b))
        (Nat.minFac_le_of_dvd hpb.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd b) a))
    · rcases hpab.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hda | hdb
      · exact (min_le_left _ _).trans (Nat.minFac_le_of_dvd hpab.two_le hda)
      · exact (min_le_right _ _).trans (Nat.minFac_le_of_dvd hpab.two_le hdb)
  have hceil := CompositeKnowledgeRules.valuation_pow_le_and_bigOmega_height_ceilings
    (b := lpfOf n) (p := 2) hn le_rfl le_rfl
  have hmin_le : ∀ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, lpfOf n ≤ q := by
    intro q hq
    obtain ⟨hq_pr, hq_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq
    exact Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
  set Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
  have hΩ_pos : 1 ≤ Ω := by
    have hmul := lpfOf_mul_lpfCofactor n
    have hz1 : 1 ≤ lpfCofactor n := by
      by_contra hz0; rw [Nat.eq_zero_of_not_pos hz0, mul_zero] at hmul; linarith
    have hom := bigOmega_mul_prime hp_n hz1
    rw [hmul] at hom; linarith
  obtain ⟨ht_pr, _, ht_max⟩ := iterLPFCofactor_terminal_aux (Ω - 1) n hn (Nat.sub_add_cancel hΩ_pos).symm
  have hrat : ((lpfCofactor n : ℚ) / (n : ℚ)) = 1 / ((lpfOf n : ℚ)) := by
    have hmul_q : ((lpfOf n : ℚ) * (lpfCofactor n : ℚ)) = (n : ℚ) := by
      exact_mod_cast lpfOf_mul_lpfCofactor n
    have hp_ne : (lpfOf n : ℚ) ≠ 0 := by exact_mod_cast hp_n.ne_zero
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by linarith)
    rw [div_eq_div_iff hn_ne hp_ne, one_mul, ← hmul_q, mul_comm]
  exact ⟨hlpf_ab, hceil.1 hmin_le, ht_pr, ht_max, hrat⟩

/-- **`S02.3` Sharp First-Owner Cofactor Gap, `InverseProcession` Cofactor Roughness & Fixed-LPF Squarefree Floor:** -/
theorem firstOwned_cofactor_dichotomy_and_roughness {n : ℕ} (hn : 2 ≤ n) :
    let p := lpfOf n
    let z := lpfCofactor n
    ((z = 1 ∧ Nat.Prime n) ∨
     (CompositeKnowledgeRules.IsProperComposite n ∧ p ≤ z ∧ p ≤ lpfOf z ∧ p * p ≤ n ∧
      p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n)) ∧
    (∏ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q) ≤ n := by
  have hn1 : 1 ≤ n := by linarith
  set p := lpfOf n
  set z := lpfCofactor n
  have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hmul : p * z = n := lpfOf_mul_lpfCofactor n
  have hsqfree_le : (∏ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q) ≤ n := by
    conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
    refine Finset.prod_le_prod fun q hq => ?_
    obtain ⟨hq_pr, hqdvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq
    obtain ⟨_, hnot0⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hq_pr.two_le
    have he1 : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot0
      exact hnot0 hqdvd
    exact (pow_one q).symm.le.trans (Nat.pow_le_pow_right hq_pr.pos he1)
  refine ⟨?_, hsqfree_le⟩
  by_cases hpr : Nat.Prime n
  · left
    have hp_eq : p = n := (hpr.eq_one_or_self_of_dvd p (Nat.minFac_dvd n)).resolve_left hp.ne_one
    have hz1 : z = 1 := by
      have h1 : n * z = n * 1 := by
        calc n * z = p * z := by rw [hp_eq]
          _ = n * 1 := by rw [hmul, mul_one]
      exact mul_left_cancel₀ (by linarith) h1
    exact ⟨hz1, hpr⟩
  · right
    have hc : CompositeKnowledgeRules.IsProperComposite n := ⟨hn, hpr⟩
    obtain ⟨_, hp_sqrt⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hn hpr
    have hpp : p * p ≤ n :=
      (Nat.mul_le_mul hp_sqrt hp_sqrt).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
    have hp_le_z : p ≤ z := le_of_mul_le_mul_left (hmul ▸ hpp) hp.pos
    have hz2 : 2 ≤ z := hp.two_le.trans hp_le_z
    have hz_pr : Nat.Prime (lpfOf z) := Nat.minFac_prime (by linarith)
    have hp_le_lpfz : p ≤ lpfOf z :=
      Nat.minFac_le_of_dvd hz_pr.two_le ((Nat.minFac_dvd z).trans ⟨p, by linarith⟩)
    exact ⟨hc, hp_le_z, hp_le_lpfz, hpp, hp_sqrt⟩

theorem composite_lpfOf_le_lpfCofactor {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n) :
    Nat.Prime (lpfOf n) ∧ lpfOf n ≤ lpfCofactor n ∧ lpfOf n ≤ Topologies.Domains.NaturalNumbers.isqrtExec n := by
  have hp : Nat.Prime (lpfOf n) := Nat.minFac_prime (by linarith [hc.1])
  rcases (firstOwned_cofactor_dichotomy_and_roughness hc.1).1 with ⟨_, hpr⟩ | ⟨_, hpz, _, _, hpsq⟩
  · exact absurd hpr hc.2
  · exact ⟨hp, hpz, hpsq⟩

theorem odd_lpf_cell_at_most_one_hit {d x y : ℕ}
    (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
    (hdx : d ∣ x) (hdy : d ∣ y) (hxy_lt : x ≤ y) (h_span : y - x < 2 * d) :
    x = y := by
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hxy_lt hne
  have hpos : 0 < y - x := Nat.sub_pos_of_lt hlt
  have hd_sub : d ∣ y - x := Nat.dvd_sub hdy hdx
  have h2_sub : 2 ∣ y - x := by
    have hsum : (y - x) + x = y := Nat.sub_add_cancel hxy_lt
    have hmod := congrArg (· % 2) hsum
    rw [Nat.add_mod, hx_odd, hy_odd] at hmod
    have hm_lt : (y - x) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    apply Nat.dvd_of_mod_eq_zero
    interval_cases ((y - x) % 2) <;> simp at hmod ⊢
  have hcop : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    (fun h2d => by have := Nat.mod_eq_zero_of_dvd h2d; linarith)
  have h2d_sub : 2 * d ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h2_sub hd_sub
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hpos h2d_sub)) h_span

theorem nextPrime_prefixSafe_strike_is_exact_lpf_owner
    {N W q m : ℕ} (hm1 : 1 < m) (hcop : Nat.Coprime m W)
    (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q)
    (hq_dvd : q ∣ m) :
    lpfOf m = q ∧ (q < m → CompositeKnowledgeRules.IsProperComposite m) := by
  have hp_min : Nat.Prime (lpfOf m) := Nat.minFac_prime (by linarith)
  have hle_q : lpfOf m ≤ q := Nat.minFac_le_of_dvd hq_next.1.two_le hq_dvd
  have hgt_N : N < lpfOf m := by
    by_contra hle_N
    have hdW : lpfOf m ∣ W := h_base (lpfOf m) hp_min (Nat.le_of_not_gt hle_N)
    have h1 : lpfOf m ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd m) hdW
    exact hp_min.not_dvd_one h1
  have heq_q : lpfOf m = q := by
    rcases eq_or_lt_of_le hle_q with heq | hlt
    · exact heq
    · exact False.elim (hq_next.2.2 (lpfOf m) hgt_N hlt hp_min)
  refine ⟨heq_q, fun hqm => ⟨by linarith, fun hm_pr => ?_⟩⟩
  have hm_nat : Nat.Prime m := hm_pr
  rcases hm_nat.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl
  · exact absurd hq_next.1.two_le (by norm_num)
  · exact (lt_irrefl _) hqm

theorem anchored_firstOwner_sieve_and_power_termination
    {m B W_m r L e s_e p a : ℕ}
    (h_divB : ∀ q : ℕ, Nat.Prime q → q ≤ m → q ∣ B ∧ (q ∣ W_m))
    (hW_only : ∀ q : ℕ, Nat.Prime q → q ∣ W_m → q ≤ m)
    (hr_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff m r) :
    anchoredNewOwnerFinset B W_m r L =
      (Finset.Icc (B + 1) (B + L)).filter (fun n => CompositeKnowledgeRules.IsProperComposite n ∧ lpfOf n = r) ∧
    (1 ≤ e → 1 ≤ s_e → s_e < r ^ e → r ^ e ∣ (B + s_e) → L < s_e →
      ∀ n ∈ Finset.Icc (B + 1) (B + L), ¬ (r ^ e ∣ n)) ∧
    (0 < p → B + 1 ≤ p ^ 4 * a → p ^ 4 * a ≤ B + L →
      B / (p ^ 4) + 1 ≤ a ∧ a ≤ (B + L) / (p ^ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    unfold anchoredNewOwnerFinset
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨s, ⟨⟨hs1, hsL⟩, hrd, hscop, hrr⟩, rfl⟩
      have hB1 : B + 1 ≤ B + s := by linarith
      have hBL : B + s ≤ B + L := by linarith
      have hr2 : 2 ≤ r := hr_next.1.two_le
      have hBs_gt1 : 1 < B + s := by nlinarith
      have hcop_Bs : Nat.Coprime (B + s) W_m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        set g := (B + s).gcd W_m
        have hg_gt1 : 1 < g := lt_of_le_of_ne (Nat.pos_of_ne_zero fun h0 => by
          have := Nat.gcd_eq_zero_iff.mp h0; linarith) (Ne.symm hne1)
        have hgp : Nat.Prime g.minFac := Nat.minFac_prime (by linarith)
        have hgp_Bs : g.minFac ∣ B + s := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
        have hgp_W : g.minFac ∣ W_m := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
        have hgp_B : g.minFac ∣ B := (h_divB g.minFac hgp (hW_only g.minFac hgp hgp_W)).1
        have hgp_s : g.minFac ∣ s := (Nat.dvd_add_right hgp_B).mp hgp_Bs
        exact hgp.not_dvd_one (hscop.gcd_eq_one ▸ Nat.dvd_gcd hgp_s hgp_W)
      have hown := nextPrime_prefixSafe_strike_is_exact_lpf_owner hBs_gt1 hcop_Bs
        (fun q hq hqm => (h_divB q hq hqm).2) hr_next hrd
      have hr_lt : r < B + s := by nlinarith
      exact ⟨⟨hB1, hBL⟩, hown.2 hr_lt, hown.1⟩
    · rintro ⟨⟨hB1, hBL⟩, hc, hlpf⟩
      have hBn : B ≤ n := by linarith
      have hBs_eq : B + (n - B) = n := Nat.add_sub_of_le hBn
      refine ⟨n - B, ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩, hBs_eq⟩
      · rw [hBs_eq, ← hlpf]
        exact Nat.minFac_dvd n
      · rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        set g := (n - B).gcd W_m
        have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by
          have := Nat.gcd_eq_zero_iff.mp h0; linarith
        have hgp : Nat.Prime g.minFac := Nat.minFac_prime (Ne.symm (by
          intro h1; exact hne1 h1.symm))
        have hgp_s : g.minFac ∣ n - B := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
        have hgp_W : g.minFac ∣ W_m := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
        have hgp_m : g.minFac ≤ m := hW_only g.minFac hgp hgp_W
        have hgp_B : g.minFac ∣ B := (h_divB g.minFac hgp hgp_m).1
        have hgp_n : g.minFac ∣ n := hBs_eq ▸ dvd_add hgp_B hgp_s
        have hle_lpf : lpfOf n ≤ g.minFac := Nat.minFac_le_of_dvd hgp.two_le hgp_n
        linarith [hr_next.2.1]
      · rw [hBs_eq, ← hlpf]
        rcases (firstOwned_cofactor_dichotomy_and_roughness hc.1).1 with ⟨_, hpr⟩ | ⟨_, _, _, hpp, _⟩
        · exact absurd hpr hc.2
        · exact hpp
  · intro _ hs1 hs_lt hrd hLs n hn hnd
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    set s := n - B
    have hBs : B + s = n := Nat.add_sub_of_le (by linarith)
    have hs_lt_se : s < s_e := by linarith
    have hs_sub_eq : (s_e - s) + s = s_e := Nat.sub_add_cancel (by linarith)
    have hd_diff : r ^ e ∣ s_e - s := by
      have hadd : (B + s) + (s_e - s) = B + s_e := by linarith
      exact (Nat.dvd_add_right (hBs ▸ hnd)).mp (hadd ▸ hrd)
    have hdiff_pos : 0 < s_e - s := Nat.sub_pos_of_lt hs_lt_se
    have hge : r ^ e ≤ s_e - s := Nat.le_of_dvd hdiff_pos hd_diff
    linarith
  · intro hp_pos hlo hhi
    have hp4_pos : 0 < p ^ 4 := pow_pos hp_pos 4
    refine ⟨?_, (Nat.le_div_iff_mul_le hp4_pos).mpr (by rw [mul_comm]; exact hhi)⟩
    by_contra hlt
    have ha_le : a ≤ B / (p ^ 4) := by linarith
    have hmul : a * p ^ 4 ≤ B := (Nat.le_div_iff_mul_le hp4_pos).mp ha_le
    nlinarith

theorem midpointOddRadiusFinset_eq_image {M : ℕ} (hM : 3 ≤ M) :
    (Finset.range ((M - 1) / 2)).image (fun j => (M + 1) % 2 + 2 * j) =
      midpointOddRadiusFinset M := by
  obtain ⟨m0, rfl⟩ : ∃ m0 : ℕ, M = m0 + 3 := ⟨M - 3, (Nat.sub_add_cancel hM).symm⟩
  have hm_sub1 : m0 + 3 - 1 = m0 + 2 := rfl
  have hm_sub2 : m0 + 3 - 2 = m0 + 1 := rfl
  ext R
  simp only [Finset.mem_image, Finset.mem_range, midpointOddRadiusFinset, Finset.mem_filter,
    hm_sub1, hm_sub2]
  have hM_mod : (m0 + 3) % 2 = 0 ∨ (m0 + 3) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m0 + 3)
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj1 : 2 * (j + 1) ≤ m0 + 2 := by
      have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hj)
      linarith [Nat.mul_div_le (m0 + 2) 2]
    rcases hM_mod with hm0_ev | hm0_od
    · have hf : (m0 + 3 + 1) % 2 = 1 := by
        have : m0 + 3 + 1 = (m0 + 3) + 1 := rfl
        rw [this, Nat.add_mod, hm0_ev]
      rw [hf]
      have hparity : (m0 + 2) % 2 = 1 := by
        have hm : ((m0 + 2) % 2 + 1 % 2) % 2 = (m0 + 3) % 2 := (Nat.add_mod (m0 + 2) 1 2).symm
        rw [hm0_ev] at hm
        have hlt2 : (m0 + 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        interval_cases ((m0 + 2) % 2) <;> simp at hm ⊢
      have hdm : 2 * ((m0 + 2) / 2) + (m0 + 2) % 2 = m0 + 2 := Nat.div_add_mod (m0 + 2) 2
      rw [hparity] at hdm
      have hlt : 1 + 2 * j < m0 + 1 := by linarith
      refine ⟨hlt, ?_⟩
      have hsum : (m0 + 3 - (1 + 2 * j)) + (1 + 2 * j) = m0 + 3 := Nat.sub_add_cancel (by linarith)
      have hm := congrArg (· % 2) hsum
      have h12 : (1 + 2 * j) % 2 = 1 := by rw [Nat.add_mul_mod_self_left]
      rw [Nat.add_mod, hm0_ev, h12] at hm
      have hlt2 : (m0 + 3 - (1 + 2 * j)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases ((m0 + 3 - (1 + 2 * j)) % 2) <;> simp at hm ⊢
    · have hf : (m0 + 3 + 1) % 2 = 0 := by
        have : m0 + 3 + 1 = (m0 + 3) + 1 := rfl
        rw [this, Nat.add_mod, hm0_od]
      rw [hf, zero_add]
      refine ⟨by linarith, ?_⟩
      have hsum : (m0 + 3 - 2 * j) + 2 * j = m0 + 3 := Nat.sub_add_cancel (by linarith)
      have hm := congrArg (· % 2) hsum
      rw [Nat.add_mul_mod_self_left, hm0_od] at hm
      exact hm
  · rintro ⟨hR_lt, hodd⟩
    have hdmR : 2 * (R / 2) + R % 2 = R := Nat.div_add_mod R 2
    have hsum : (m0 + 3 - R) + R = m0 + 3 := Nat.sub_add_cancel (by linarith)
    have hm := congrArg (· % 2) hsum
    rw [Nat.add_mod, hodd] at hm
    have hR_lt2 : R % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine ⟨R / 2, ?_, ?_⟩
    · rcases hM_mod with hm0_ev | hm0_od
      · rw [hm0_ev] at hm
        have hR1 : R % 2 = 1 := by interval_cases (R % 2) <;> simp at hm ⊢
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
      · rw [hm0_od] at hm
        have hR0 : R % 2 = 0 := by interval_cases (R % 2) <;> simp at hm ⊢
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    · rcases hM_mod with hm0_ev | hm0_od
      · rw [hm0_ev] at hm
        have hR1 : R % 2 = 1 := by interval_cases (R % 2) <;> simp at hm ⊢
        have hf : (m0 + 3 + 1) % 2 = 1 := by
          have : m0 + 3 + 1 = (m0 + 3) + 1 := rfl
          rw [this, Nat.add_mod, hm0_ev]
        linarith
      · rw [hm0_od] at hm
        have hR0 : R % 2 = 0 := by interval_cases (R % 2) <;> simp at hm ⊢
        have hf : (m0 + 3 + 1) % 2 = 0 := by
          have : m0 + 3 + 1 = (m0 + 3) + 1 := rfl
          rw [this, Nat.add_mod, hm0_od]
        linarith

theorem midpointOddRadiusFinset_card {M : ℕ} (hM : 3 ≤ M) :
    (midpointOddRadiusFinset M).card = (M - 1) / 2 := by
  rw [← midpointOddRadiusFinset_eq_image hM, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro x y hxy; linarith

/-- **`S02.1`–`S02.11` Joint 4-Regime Partition, `CC` Owner-Square Budget (`p^2 + q^2 ≤ 2M`), Symmetric Pair GCD & `pairProperOwner` Conservation:** -/
theorem jointOwner_four_regimes_square_budget_and_pairProperOwner
    {M R : ℕ} (hM : 3 ≤ M) (hR : R ∈ midpointOddRadiusFinset M) :
    let L := M - R
    let U := M + R
    let p := lpfOf L
    let q := lpfOf U
    let R_M := midpointOddRadiusFinset M
    R_M.card = (M - 1) / 2 ∧
    (classifyJointCofactorRegime M R = .PP ↔ Nat.Prime L ∧ Nat.Prime U) ∧
    (CompositeKnowledgeRules.IsProperComposite L ∧ CompositeKnowledgeRules.IsProperComposite U →
      p * p + q * q ≤ 2 * M) ∧
    (2 * M < p * p + q * q → Nat.Prime L ∨ Nat.Prime U) ∧
    Nat.gcd L (2 * M) = Nat.gcd U (2 * M) ∧ Nat.gcd L (2 * M) = Nat.gcd L U ∧
    R_M.card =
      (R_M.filter (fun r => classifyJointCofactorRegime M r = .PP)).card +
      ∑ p_st ∈ (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime,
        (R_M.filter (fun r => pairProperOwner M r = p_st)).card := by
  have hbR := mem_midpointOddRadiusFinset_bounds hR
  set L := M - R
  set U := M + R
  have hL3 : 3 ≤ L := hbR.2.2.1
  have hU3 : 3 ≤ U := hbR.2.2.2.1
  have hsum : L + U = 2 * M := hbR.2.2.2.2.2.2.1
  have hcof_one_iff : ∀ x : ℕ, 2 ≤ x → (lpfCofactor x = 1 ↔ Nat.Prime x) := by
    intro x hx2
    constructor
    · intro hz1
      rcases (firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨_, hp⟩ | ⟨_, hpz, _⟩
      · exact hp
      · have hp2 : 2 ≤ lpfOf x := (Nat.minFac_prime (by linarith)).two_le
        linarith
    · intro hp
      rcases (firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨hz1, _⟩ | ⟨hc, _⟩
      · exact hz1
      · exact absurd hp hc.2
  have hpp_iff : ∀ r ∈ midpointOddRadiusFinset M,
      classifyJointCofactorRegime M r = .PP ↔ Nat.Prime (M - r) ∧ Nat.Prime (M + r) := by
    intro r hr
    have hbr := mem_midpointOddRadiusFinset_bounds hr
    have h1 := hcof_one_iff (M - r) (by linarith [hbr.2.2.1])
    have h2 := hcof_one_iff (M + r) (by linarith [hbr.2.2.2.1])
    unfold classifyJointCofactorRegime
    by_cases hz : lpfCofactor (M - r) = 1 <;> by_cases hw : lpfCofactor (M + r) = 1
    · simp [hz, hw, h1.mp hz, h2.mp hw]
    · simp only [hz, hw, beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, false_iff, not_and]
      intro _ hpU; exact hw (h2.mpr hpU)
    · simp only [hz, hw, beq_iff_eq, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hpL _; exact hz (h1.mpr hpL)
    · simp only [hz, hw, beq_iff_eq, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hpL _; exact hz (h1.mpr hpL)
  have hcc_sq : CompositeKnowledgeRules.IsProperComposite L ∧ CompositeKnowledgeRules.IsProperComposite U →
      lpfOf L * lpfOf L + lpfOf U * lpfOf U ≤ 2 * M := by
    rintro ⟨hcL, hcU⟩
    rcases (firstOwned_cofactor_dichotomy_and_roughness (by linarith : 2 ≤ L)).1 with ⟨_, hpL⟩ | ⟨_, _, _, hppL, _⟩
    · exact absurd hpL hcL.2
    · rcases (firstOwned_cofactor_dichotomy_and_roughness (by linarith : 2 ≤ U)).1 with ⟨_, hpU⟩ | ⟨_, _, _, hppU, _⟩
      · exact absurd hpU hcU.2
      · linarith
  have hcc_contra : 2 * M < lpfOf L * lpfOf L + lpfOf U * lpfOf U → Nat.Prime L ∨ Nat.Prime U := by
    intro hgt
    by_cases hpL : Nat.Prime L
    · exact Or.inl hpL
    · by_cases hpU : Nat.Prime U
      · exact Or.inr hpU
      · exact False.elim ((Nat.not_lt_of_ge (hcc_sq ⟨⟨by linarith, hpL⟩, ⟨by linarith, hpU⟩⟩)) hgt)
  have hgcd1 : Nat.gcd L (2 * M) = Nat.gcd L U := by
    rw [← hsum, add_comm L U, Nat.gcd_add_self_right]
  have hgcd2 : Nat.gcd U (2 * M) = Nat.gcd L U := by
    rw [← hsum, Nat.gcd_add_self_right, Nat.gcd_comm]
  refine ⟨midpointOddRadiusFinset_card hM, hpp_iff R hR, hcc_sq, hcc_contra,
    hgcd1.trans hgcd2.symm, hgcd1, ?_⟩
  set R_M := midpointOddRadiusFinset M
  set PP := R_M.filter (fun r => classifyJointCofactorRegime M r = .PP)
  set Comp := R_M.filter (fun r => classifyJointCofactorRegime M r ≠ .PP)
  set P_act := (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
  have hpart_RM : R_M.card = PP.card + Comp.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : classifyJointCofactorRegime M r = .PP <;> simp [h]
  rw [hpart_RM]
  congr 1
  have howner_in_Pact : ∀ r ∈ Comp, pairProperOwner M r ∈ P_act := by
    intro r hr
    obtain ⟨hr_mem, hnot_pp⟩ := Finset.mem_filter.mp hr
    have hbr := mem_midpointOddRadiusFinset_bounds hr_mem
    have hLr3 : 3 ≤ M - r := hbr.2.2.1
    have hUr3 : 3 ≤ M + r := hbr.2.2.2.1
    have hUr_le : M + r ≤ 2 * M := hbr.2.2.2.2.1
    have hLr_le : M - r ≤ 2 * M := by linarith [hbr.2.2.2.2.2.2.1]
    have hLr_odd : (M - r) % 2 = 1 := hbr.2.2.2.2.2.2.2.1
    have hUr_odd : (M + r) % 2 = 1 := hbr.2.2.2.2.2.2.2.2
    have hodd_lpf : ∀ x : ℕ, 3 ≤ x → x % 2 = 1 → CompositeKnowledgeRules.IsProperComposite x →
        x ≤ 2 * M → lpfOf x ∈ P_act := by
      intro x _ hx_odd hcx hx2M
      obtain ⟨hp_x, _, hx_sq⟩ := composite_lpfOf_le_lpfCofactor hcx
      have hne2 : lpfOf x ≠ 2 := fun h2 => by
        have hd : 2 ∣ x := h2 ▸ Nat.minFac_dvd x
        have := Nat.mod_eq_zero_of_dvd hd; linarith
      have hx_le_sqrt2M : lpfOf x ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
        apply hx_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt hx2M
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hp_x.two_le hne2.symm), hx_le_sqrt2M⟩, hp_x⟩
    have hnot_both_pr : ¬ (Nat.Prime (M - r) ∧ Nat.Prime (M + r)) :=
      fun hb => hnot_pp ((hpp_iff r hr_mem).mpr hb)
    unfold pairProperOwner
    by_cases hcL : CompositeKnowledgeRules.IsProperComposite (M - r)
    · by_cases hcU : CompositeKnowledgeRules.IsProperComposite (M + r)
      · simp only [hcL, hcU, ↓reduceIte, natMin_eq_min]
        rcases le_total (lpfOf (M - r)) (lpfOf (M + r)) with hle | hle
        · rw [min_eq_left hle]
          exact hodd_lpf (M - r) hLr3 hLr_odd hcL hLr_le
        · rw [min_eq_right hle]
          exact hodd_lpf (M + r) hUr3 hUr_odd hcU hUr_le
      · simp only [hcL, hcU, ↓reduceIte]
        exact hodd_lpf (M - r) hLr3 hLr_odd hcL hLr_le
    · have hpL : Nat.Prime (M - r) := by
        by_contra hnpL; exact hcL ⟨by linarith, hnpL⟩
      have hcU : CompositeKnowledgeRules.IsProperComposite (M + r) :=
        ⟨by linarith, fun hpU => hnot_both_pr ⟨hpL, hpU⟩⟩
      simp only [hcL, hcU, ↓reduceIte]
      exact hodd_lpf (M + r) hUr3 hUr_odd hcU hUr_le
  have hfib_card : ∀ p_st ∈ P_act,
      (R_M.filter (fun r => pairProperOwner M r = p_st)).card =
        (Comp.filter (fun r => pairProperOwner M r = p_st)).card := by
    intro p_st hp_st
    have hp3 : 3 ≤ p_st := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_st).1).1
    have heq_f : R_M.filter (fun r => pairProperOwner M r = p_st) =
        Comp.filter (fun r => pairProperOwner M r = p_st) := by
      ext r
      dsimp only [Comp]
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hr_mem, heq⟩ => ⟨⟨hr_mem, ?_⟩, heq⟩, fun ⟨⟨hr_mem, _⟩, heq⟩ => ⟨hr_mem, heq⟩⟩
      intro hpp
      obtain ⟨hpL, hpU⟩ := (hpp_iff r hr_mem).mp hpp
      have hcL_f : ¬ CompositeKnowledgeRules.IsProperComposite (M - r) := fun hc => hc.2 hpL
      have hcU_f : ¬ CompositeKnowledgeRules.IsProperComposite (M + r) := fun hc => hc.2 hpU
      have h0 : pairProperOwner M r = 0 := by unfold pairProperOwner; simp [hcL_f, hcU_f]
      linarith
    rw [heq_f]
  rw [Finset.sum_congr rfl hfib_card]
  exact Finset.card_eq_sum_card_fiberwise fun r hr => Finset.mem_coe.mpr (howner_in_Pact r hr)

/-- **`v1.5.5` Carrier Continuity: `ScopedFTDMCarrier` LPF-Fiber Ownership & Cofactor Floor:** -/
theorem scopedCarrier_lpfFiber_and_cofactor_laws {A q : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) :
    ∀ n ∈ S.lpfFiber q,
      let s := S.sampleAt n
      s.lpfDivisor = q ∧ q * q ≤ n ∧ q ≤ s.lpfCofactor ∧ q * s.lpfCofactor = n := by
  intro n hn
  dsimp only
  rw [S.h_lpf] at hn
  obtain ⟨hn_comp, hy_eq⟩ := Finset.mem_filter.mp hn
  rw [S.h_comp] at hn_comp
  obtain ⟨hnC, hne_emp⟩ := Finset.mem_filter.mp hn_comp
  have hn2 : 2 ≤ n := S.h_pos n hnC
  have hnot_emp : Topologies.Domains.PvenDomains.detectionZeroSupport n ≠ ∅ := by simpa using hne_emp
  have hnp : ¬ Nat.Prime n := fun hp =>
    hnot_emp ((Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hn2).1.mp hp)
  have hc03 := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2
  have hlpf_eq : lpfOf n = q := hc03.1.symm.trans hy_eq
  rcases (firstOwned_cofactor_dichotomy_and_roughness hn2).1 with ⟨_, hpr⟩ | ⟨_, hpz, _, hpp, _⟩
  · exact absurd hpr hnp
  · rw [S.h_sample]
    dsimp only [FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
    rw [hy_eq, hc03.2.1]
    exact ⟨rfl, hlpf_eq ▸ hpp, hlpf_eq ▸ hpz, hlpf_eq ▸ lpfOf_mul_lpfCofactor n⟩

end

end ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules
