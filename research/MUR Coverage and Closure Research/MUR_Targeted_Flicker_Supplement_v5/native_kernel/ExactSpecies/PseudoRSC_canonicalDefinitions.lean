module

public import ExactSpecies.RSC_canonicalDefinitions
public import Topologies.GeometricTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

/-- Model A (`ρ_A = k + B + 2ℓ = ∑ ⌈v_p/2⌉`) and Model B (`ρ_B = k + ℓ + [B + ℓ > 0] = ω(A_sq) + [T > 1]`). -/
def pseudoRankModelA (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ := I.k + I.B + 2 * I.ell
def pseudoRankModelB (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ℕ := I.k + I.ell + natMin 1 (I.B + I.ell)

def IsChain2PseudoSquare (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : Prop :=
  I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0

/-- **Model A Truncated Euler Generator `D̃_A(r) = ∏_{p ∈ S} (1 + r z_p) * (∑_{m=0}^{B_max} (r z_p^2)^m)` (eq. 95):** -/
noncomputable def pseudoModelAEulerProduct {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : Polynomial R :=
  ∏ p ∈ S,
    (1 + Polynomial.C (z p) * Polynomial.X) *
      (∑ m ∈ Finset.range (B_max + 1), (Polynomial.C ((z p) ^ 2) * Polynomial.X) ^ m)

/-- **Model B Truncated Euler Generator `D̃_B(r) = E(r) + r * (Z_{kernel}(r) - E(r))` (eq. 100 & §3 kernel-marking table):** -/
noncomputable def pseudoModelBEulerProduct {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : Polynomial R :=
  let E_r : Polynomial R := ∏ p ∈ S, (1 + Polynomial.C (z p) * Polynomial.X)
  let Z_kernel : Polynomial R :=
    ∏ p ∈ S,
      (Polynomial.C (∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m)) +
       Polynomial.C (∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1)) * Polynomial.X)
  E_r + Polynomial.X * (Z_kernel - E_r)

private theorem local_ceil_half_eq (e : ℕ) :
    PrimeEX.PrimeExDefinitions.linExp e +
      PrimeEX.PrimeExDefinitions.sqExp e +
      2 * PrimeEX.PrimeExDefinitions.cbExp e = (e + 1) / 2 := by
  have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  have hlt : e % 2 < 2 := Nat.mod_lt e (by norm_num)
  unfold PrimeEX.PrimeExDefinitions.linExp PrimeEX.PrimeExDefinitions.sqExp
    PrimeEX.PrimeExDefinitions.cbExp natMin
  rcases eq_or_lt_of_le (Nat.zero_le (e % 2)) with h0 | hpos
  · rw [← h0]
    simp only [Nat.zero_sub, Nat.sub_zero, mul_zero, zero_add, add_zero]
    have he_eq : e + 1 = 1 + (e / 2) * 2 := by linarith
    rw [he_eq, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    norm_num
  · have h1 : e % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hpos)
    rw [h1]
    rcases eq_or_lt_of_le (Nat.zero_le (e / 2)) with hq0 | hq_pos
    · rw [← hq0]
      have he1 : e = 1 := by linarith
      subst he1
      norm_num
    · have hq1 : 1 ≤ e / 2 := Nat.succ_le_of_lt hq_pos
      rw [Nat.sub_eq_zero_of_le hq1, Nat.sub_zero, Nat.sub_self, zero_add]
      have hlhs : e / 2 - 1 + 2 * 1 = e / 2 + 1 := by
        have := Nat.sub_add_cancel hq1
        linarith
      have he_eq : e + 1 = (e / 2 + 1) * 2 := by linarith
      rw [hlhs, he_eq, Nat.mul_div_left _ (by norm_num : 0 < 2)]

theorem pseudoRankModelA_eq_sum_ceil_half {n : ℕ} (_hn : 1 ≤ n) :
    pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n) =
      ∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) / 2 := by
  unfold pseudoRankModelA RSC_canonicalDefinitions.indexedRSC5Of
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => local_ceil_half_eq _

theorem pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare {n : ℕ} (hn : 2 ≤ n) :
    let I := RSC_canonicalDefinitions.indexedRSC5Of n
    pseudoRankModelB I = 1 ↔
      n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∨ IsChain2PseudoSquare I := by
  dsimp only
  have hn1 : 1 ≤ n := by linarith
  obtain ⟨_, _, hj0_eq, _, h_om, _, h_bom⟩ :=
    RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  set I := RSC_canonicalDefinitions.indexedRSC5Of n
  have h_prime_iff :
      n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ↔
        I.k = 1 ∧ I.j = 0 ∧ I.ell = 0 := by
    change Nat.Prime n ↔ _
    constructor
    · intro hp
      have hsupp : PrimeEX.DehydratingPrimeEx.primeSupportFinset n = {n} := by
        ext q
        unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
        rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1,
          Finset.mem_singleton]
        exact ⟨fun ⟨hq, hdvd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd,
          by rintro rfl; exact ⟨hp, dvd_refl _⟩⟩
      have he1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n = 1 := by
        obtain ⟨hd, hnot⟩ :=
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp.two_le
        apply le_antisymm
        · by_contra hgt
          have hsq : n * n ∣ n := by
            simpa [sq] using dvd_trans (pow_dvd_pow n (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd
          have hle := Nat.le_of_dvd hn1 hsq
          have h2n := Nat.mul_le_mul_right n hp.two_le
          linarith
        · by_contra h0
          have he0 := Nat.eq_zero_of_not_pos h0
          rw [he0, zero_add, pow_one] at hnot
          exact hnot (dvd_refl n)
      have hI : I = { k := 1, j := 0, j0 := 0, ell := 0, c0 := 0, s := 0, B := 0 } := by
        dsimp only [I, RSC_canonicalDefinitions.indexedRSC5Of]
        rw [hsupp]
        simp [he1, PrimeEX.PrimeExDefinitions.linExp, PrimeEX.PrimeExDefinitions.sqInd,
          PrimeEX.PrimeExDefinitions.cbExp, PrimeEX.PrimeExDefinitions.sharedInd,
          PrimeEX.PrimeExDefinitions.sqExp, natMin]
      rw [hI]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hk1, hj0', hell0⟩
      have hB0 : I.B = 0 := by
        by_contra hBn
        have hBp : 1 ≤ I.B := Nat.pos_of_ne_zero hBn
        obtain ⟨p, hp_mem, hpe⟩ :
            ∃ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
              1 ≤ PrimeEX.PrimeExDefinitions.sqExp
                (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
          by_contra hall
          have hsum0 : I.B = 0 := Finset.sum_eq_zero fun p hp =>
            Nat.eq_zero_of_not_pos fun h1 => hall ⟨p, hp, h1⟩
          linarith
        have hj_pos : 1 ≤ I.j := by
          calc
            1 ≤ PrimeEX.PrimeExDefinitions.sqInd
                  (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
              unfold PrimeEX.PrimeExDefinitions.sqInd natMin
              rw [Nat.sub_eq_zero_of_le hpe, Nat.sub_zero]
            _ ≤ I.j := by
              dsimp only [I, RSC_canonicalDefinitions.indexedRSC5Of]
              exact Finset.single_le_sum
                (f := fun q =>
                  PrimeEX.PrimeExDefinitions.sqInd
                    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q))
                (fun _ _ => Nat.zero_le _) hp_mem
        linarith
      have hΩ1 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 1 := by linarith
      by_contra hnp
      have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
      set q := n / n.minFac
      have hmul : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq2 : 2 ≤ q := by
        have hq1 : 1 ≤ q := by
          by_contra h0
          rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
          linarith
        rcases eq_or_lt_of_le hq1 with h1q | hgt
        · rw [← h1q, mul_one] at hmul; exact absurd (hmul ▸ hm_pr) hnp
        · exact Nat.succ_le_of_lt hgt
      have hqm_pr : Nat.Prime q.minFac := Nat.minFac_prime (by linarith)
      have hΩ_ge2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
        by_cases hsame : n.minFac = q.minFac
        · have hsq_dvd : n.minFac ^ 2 ∣ n := by
            rw [sq]
            conv_rhs => rw [← hmul]
            exact mul_dvd_mul_left n.minFac (hsame ▸ Nat.minFac_dvd q)
          obtain ⟨hd, hnot⟩ :=
            Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hm_pr.two_le
          have he_ge2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n.minFac := by
            by_contra hlt2
            have hle1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n.minFac + 1 ≤ 2 :=
              Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt2)
            exact hnot (dvd_trans (pow_dvd_pow n.minFac hle1) hsq_dvd)
          have hmem : n.minFac ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
              ⟨hm_pr, Nat.minFac_dvd n⟩
          calc
            2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n.minFac := he_ge2
            _ ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        · have hm_mem : n.minFac ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
              ⟨hm_pr, Nat.minFac_dvd n⟩
          have hqm_mem : q.minFac ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
              ⟨hqm_pr, dvd_trans (Nat.minFac_dvd q) ⟨n.minFac, by linarith⟩⟩
          have hcard2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n :=
            Finset.one_lt_card.mpr ⟨n.minFac, hm_mem, q.minFac, hqm_mem, hsame⟩
          have h_le :
              Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ≤
                Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
            unfold Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega
              Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
            calc
              (Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n).card
                  = ∑ _p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n, 1 := by simp
              _ ≤ ∑ p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n,
                    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
                refine Finset.sum_le_sum fun p hp => ?_
                obtain ⟨hpr, hdvd⟩ :=
                  (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp
                obtain ⟨_, hnot⟩ :=
                  Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hpr.two_le
                by_contra h0
                rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot
                exact hnot hdvd
          exact hcard2.trans h_le
      linarith
  have hω_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n := by
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega
    exact Finset.card_pos.mpr ⟨n.minFac,
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩
  have hj_le_B : I.j ≤ I.B := by
    dsimp only [I, RSC_canonicalDefinitions.indexedRSC5Of]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold PrimeEX.PrimeExDefinitions.sqInd natMin
    rcases le_or_gt 1 (PrimeEX.PrimeExDefinitions.sqExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
    · rw [Nat.sub_sub_self (le_of_lt h)]
  rw [h_prime_iff]
  unfold pseudoRankModelB IsChain2PseudoSquare
  rcases eq_or_lt_of_le (Nat.zero_le (I.B + I.ell)) with hBe0 | hBe_pos
  · have hBe_z : I.B + I.ell = 0 := hBe0.symm
    have hB0 : I.B = 0 := by linarith
    have hell0 : I.ell = 0 := by linarith
    have hj0' : I.j = 0 := le_antisymm (hB0 ▸ hj_le_B) (Nat.zero_le _)
    have hj0_z : I.j0 = 0 := by rw [hj0_eq, hj0', Nat.zero_sub]
    have hmin0 : natMin 1 (I.B + I.ell) = 0 := by rw [hBe_z]; unfold natMin; norm_num
    rw [hmin0, hell0, add_zero, add_zero]
    constructor
    · intro hk1
      exact Or.inl ⟨hk1, hj0', rfl⟩
    · rintro (⟨hk1, _, _⟩ | ⟨_, _, hj0_pos⟩)
      · exact hk1
      · linarith
  · have hBe1 : 1 ≤ I.B + I.ell := Nat.succ_le_of_lt hBe_pos
    have hmin1 : natMin 1 (I.B + I.ell) = 1 := by
      unfold natMin
      rw [Nat.sub_eq_zero_of_le hBe1, Nat.sub_zero]
    rw [hmin1]
    constructor
    · intro hsum1
      have hk0 : I.k = 0 := by linarith
      have hell0 : I.ell = 0 := by linarith
      right
      refine ⟨hk0, hell0, ?_⟩
      linarith
    · rintro (⟨hk1, hj0', hell0⟩ | ⟨hk0, hell0, _⟩)
      · exfalso
        have hB0 : I.B = 0 := by
          by_contra hBn
          obtain ⟨p, hp_mem, hpe⟩ :
              ∃ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
                1 ≤ PrimeEX.PrimeExDefinitions.sqExp
                  (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
            by_contra hall
            have hsum0 : I.B = 0 := Finset.sum_eq_zero fun p hp =>
              Nat.eq_zero_of_not_pos fun h1 => hall ⟨p, hp, h1⟩
            exact hBn hsum0
          have hj_pos : 1 ≤ I.j := by
            calc
              1 ≤ PrimeEX.PrimeExDefinitions.sqInd
                    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
                unfold PrimeEX.PrimeExDefinitions.sqInd natMin
                rw [Nat.sub_eq_zero_of_le hpe, Nat.sub_zero]
              _ ≤ I.j := by
                dsimp only [I, RSC_canonicalDefinitions.indexedRSC5Of]
                exact Finset.single_le_sum
                  (f := fun q =>
                    PrimeEX.PrimeExDefinitions.sqInd
                      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q))
                  (fun _ _ => Nat.zero_le _) hp_mem
          linarith
        linarith
      · rw [hk0, hell0]

/-- **`CC-3` (Master Indexed RSC → Truncated Model A & Model B Specializations):**
    1. Evaluating `(u, v, w, h, a) = (r, 1, r^2, 1, r)` in the truncated local factor `L_{RSC,p}(B_max)` yields
       `(1 + r z_p) * (∑_{m=0}^{B_max} (r z_p^2)^m) + r^{B_max + 2} z_p^{2 B_max + 3}`,
    2. Evaluating `r * D_RSC(r, 1, r, 1, 1) + (1 - r) * D_RSC(r, 0, 0, 1, 1)` matches `pseudoModelBEulerProduct S z B_max` (`E(r) = D_RSC(r, 0, 0, 1, 1)`). -/
theorem cc3_local_indexedRSC_specializes_to_modelA_and_modelB {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (z_p r : R) (B_max : ℕ) :
    (1 + z_p * r + (∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b)) + r ^ 2 * z_p ^ 3 +
      r ^ 2 * ∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b + 3)) =
      (1 + r * z_p) * (∑ m ∈ Finset.range (B_max + 1), (r * z_p ^ 2) ^ m) +
        r ^ (B_max + 2) * z_p ^ (2 * B_max + 3) ∧
    (let evalAt := fun (u v w h a : Polynomial R) =>
       MvPolynomial.eval
         (fun i : Fin 5 => match i.1 with | 0 => u | 1 => v | 2 => w | 3 => h | _ => a)
         (RSC_canonicalDefinitions.masterIndexedRSCEulerProduct S (fun p => Polynomial.C (z p)) B_max)
     Polynomial.X * evalAt Polynomial.X 1 Polynomial.X 1 1 +
       (1 - Polynomial.X) * evalAt Polynomial.X 0 0 1 1 =
       pseudoModelBEulerProduct S z B_max) := by
  have h_part1 :
      (1 + z_p * r + (∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b)) + r ^ 2 * z_p ^ 3 +
        r ^ 2 * ∑ b ∈ Finset.Icc 1 B_max, r ^ b * z_p ^ (2 * b + 3)) =
        (1 + r * z_p) * (∑ m ∈ Finset.range (B_max + 1), (r * z_p ^ 2) ^ m) +
          r ^ (B_max + 2) * z_p ^ (2 * B_max + 3) := by
    induction B_max with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := by simp
      rw [hemp, Finset.sum_empty, Finset.sum_empty, Finset.sum_range_one]
      ring
    | succ k ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext b
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨hb1, hble⟩
          rcases eq_or_lt_of_le hble with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hb1, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨hb1, hbk⟩)
          · exact ⟨Nat.succ_pos k, le_rfl⟩
          · exact ⟨hb1, hbk.trans (Nat.le_succ k)⟩
      have hnot : k + 1 ∉ Finset.Icc 1 k := by
        rw [Finset.mem_Icc]; intro h; linarith [h.2]
      rw [hins, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_range_succ]
      calc
        1 + z_p * r + (r ^ (k + 1) * z_p ^ (2 * (k + 1)) + ∑ b ∈ Finset.Icc 1 k, r ^ b * z_p ^ (2 * b)) +
            r ^ 2 * z_p ^ 3 +
            r ^ 2 * (r ^ (k + 1) * z_p ^ (2 * (k + 1) + 3) +
              ∑ b ∈ Finset.Icc 1 k, r ^ b * z_p ^ (2 * b + 3))
            = (1 + z_p * r + (∑ b ∈ Finset.Icc 1 k, r ^ b * z_p ^ (2 * b)) + r ^ 2 * z_p ^ 3 +
                r ^ 2 * ∑ b ∈ Finset.Icc 1 k, r ^ b * z_p ^ (2 * b + 3)) +
              r ^ (k + 1) * z_p ^ (2 * (k + 1)) + r ^ 2 * (r ^ (k + 1) * z_p ^ (2 * (k + 1) + 3)) := by ring
        _ = ((1 + r * z_p) * (∑ m ∈ Finset.range (k + 1), (r * z_p ^ 2) ^ m) +
              r ^ (k + 2) * z_p ^ (2 * k + 3)) +
              r ^ (k + 1) * z_p ^ (2 * (k + 1)) + r ^ 2 * (r ^ (k + 1) * z_p ^ (2 * (k + 1) + 3)) := by
              rw [ih]
        _ = (1 + r * z_p) * ((∑ m ∈ Finset.range (k + 1), (r * z_p ^ 2) ^ m) + (r * z_p ^ 2) ^ (k + 1)) +
              r ^ (k + 1 + 2) * z_p ^ (2 * (k + 1) + 3) := by
              have hp1 : z_p ^ (2 * (k + 1)) = (z_p ^ 2) ^ (k + 1) := by rw [← pow_mul]
              have hp2 : z_p ^ (2 * k + 3) = z_p * (z_p ^ 2) ^ (k + 1) := by
                have hexp : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
                rw [← pow_mul, ← pow_succ', hexp]
              rw [hp1, hp2, mul_pow]
              ring
  refine ⟨h_part1, ?_⟩
  dsimp only
  unfold RSC_canonicalDefinitions.masterIndexedRSCEulerProduct pseudoModelBEulerProduct
  dsimp only
  rw [map_prod, map_prod]
  set f0 : Fin 5 → Polynomial R :=
    fun i : Fin 5 => match i.1 with | 0 => Polynomial.X | 1 => 0 | 2 => 0 | 3 => 1 | _ => 1
  set f1 : Fin 5 → Polynomial R :=
    fun i : Fin 5 => match i.1 with | 0 => Polynomial.X | 1 => 1 | 2 => Polynomial.X | 3 => 1 | _ => 1
  have hf0_0 : f0 0 = Polynomial.X := rfl
  have hf0_1 : f0 1 = 0 := rfl
  have hf0_2 : f0 2 = 0 := rfl
  have hf0_3 : f0 3 = 1 := rfl
  have hf0_4 : f0 4 = 1 := rfl
  have hf1_0 : f1 0 = Polynomial.X := rfl
  have hf1_1 : f1 1 = 1 := rfl
  have hf1_2 : f1 2 = Polynomial.X := rfl
  have hf1_3 : f1 3 = 1 := rfl
  have hf1_4 : f1 4 = 1 := rfl
  have hev0 :
      (∏ x ∈ S,
        (MvPolynomial.eval f0)
          (1 + MvPolynomial.C (Polynomial.C (z x)) * MvPolynomial.X 0 +
            MvPolynomial.X 1 *
              (∑ b ∈ Finset.Icc 1 B_max,
                MvPolynomial.C (Polynomial.C (z x) ^ (2 * b)) * MvPolynomial.X 4 ^ b) +
            MvPolynomial.C (Polynomial.C (z x) ^ 3) * MvPolynomial.X 2 +
            MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
              ∑ b ∈ Finset.Icc 1 B_max,
                MvPolynomial.C (Polynomial.C (z x) ^ (2 * b + 3)) * MvPolynomial.X 4 ^ b)) =
      ∏ p ∈ S, (1 + Polynomial.C (z p) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [map_add, map_mul, map_one, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hf0_0, hf0_1, hf0_2, hf0_3, hf0_4, zero_mul, mul_zero, add_zero]
  have hev1 :
      (∏ x ∈ S,
        (MvPolynomial.eval f1)
          (1 + MvPolynomial.C (Polynomial.C (z x)) * MvPolynomial.X 0 +
            MvPolynomial.X 1 *
              (∑ b ∈ Finset.Icc 1 B_max,
                MvPolynomial.C (Polynomial.C (z x) ^ (2 * b)) * MvPolynomial.X 4 ^ b) +
            MvPolynomial.C (Polynomial.C (z x) ^ 3) * MvPolynomial.X 2 +
            MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
              ∑ b ∈ Finset.Icc 1 B_max,
                MvPolynomial.C (Polynomial.C (z x) ^ (2 * b + 3)) * MvPolynomial.X 4 ^ b)) =
      ∏ p ∈ S,
        (Polynomial.C (∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m)) +
         Polynomial.C (∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1)) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [map_add, map_mul, map_one, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, one_pow, mul_one, one_mul]
    simp only [← Polynomial.C_pow, ← map_sum]
    have h_even_idx :
        (1 : R) + (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b)) =
          ∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m) := by
      have h_rng : Finset.range (B_max + 1) = insert 0 (Finset.Icc 1 B_max) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        constructor
        · intro hlt
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
          · exact Or.inl rfl
          · exact Or.inr ⟨Nat.succ_le_of_lt hm1, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨_, hm⟩)
          · exact Nat.succ_pos _
          · exact Nat.lt_succ_of_le hm
      rw [h_rng, Finset.sum_insert (by simp)]
      simp
    have h_odd_idx :
        z p + (z p) ^ 3 + (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b + 3)) =
          ∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1) := by
      rw [Finset.sum_range_succ' (fun m => (z p) ^ (2 * m + 1)) (B_max + 1),
        Finset.sum_range_succ' (fun m => (z p) ^ (2 * (m + 1) + 1)) B_max]
      have h_bij :
          (∑ k ∈ Finset.range B_max, (z p) ^ (2 * (k + 1 + 1) + 1)) =
            ∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b + 3) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩
        · intro k₁ _ k₂ _ h
          exact Nat.succ.inj h
        · intro b hb
          obtain ⟨hb1, hble⟩ := Finset.mem_Icc.mp hb
          exact ⟨b - 1, Finset.mem_range.mpr (by have := Nat.sub_add_cancel hb1; linarith),
            Nat.sub_add_cancel hb1⟩
        · intro k _
          congr 1
      rw [h_bij]
      simp only [mul_zero, zero_add, pow_one]
      have h3_eq : (z p) ^ (2 * (0 + 1) + 1) = (z p) ^ 3 := by norm_num
      rw [h3_eq]
      ring
    calc
      1 + Polynomial.C (z p) * Polynomial.X +
          Polynomial.C (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b)) +
          Polynomial.C ((z p) ^ 3) * Polynomial.X +
          Polynomial.X * Polynomial.C (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b + 3))
          = (Polynomial.C 1 + Polynomial.C (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b))) +
            (Polynomial.C (z p) + Polynomial.C ((z p) ^ 3) +
              Polynomial.C (∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b + 3))) * Polynomial.X := by
              simp only [map_one]; ring
      _ = Polynomial.C (1 + ∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b)) +
            Polynomial.C (z p + (z p) ^ 3 + ∑ b ∈ Finset.Icc 1 B_max, (z p) ^ (2 * b + 3)) *
              Polynomial.X := by
              simp only [← Polynomial.C_add]
      _ = Polynomial.C (∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m)) +
            Polynomial.C (∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1)) * Polynomial.X := by
              rw [h_even_idx, h_odd_idx]
  rw [hev0, hev1]
  ring

end

end ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions
