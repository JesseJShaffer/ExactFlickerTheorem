module

public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import ExactSpecies.PvenDefinitions
public import Mathlib.Algebra.MvPolynomial.Monad

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions

@[expose] public section

/-- Canonical `(R, S, C)` + pairwise-coprime `(R, S_0, K_odd)` decomposition (`n = R * S^2 * C^3 = R * S_0^2 * K_odd`). -/
structure CanonicalRSC (n : ℕ) where
  R : ℕ
  S : ℕ
  C : ℕ
  S0 : ℕ
  K_odd : ℕ
  h_eq : R * (S ^ 2) * (C ^ 3) = n
  h_cop_eq : R * (S0 ^ 2) * K_odd = n
  hR_sqf : Squarefree R
  hC_sqf : Squarefree C
  hR_SC_cop : Nat.Coprime R (S * C)
  h_cop_R_S0 : Nat.Coprime R S0
  h_cop_R_K : Nat.Coprime R K_odd
  h_cop_S0_K : Nat.Coprime S0 K_odd

private theorem prime_dvd_prod_mem {α : Type*} [DecidableEq α] {q : ℕ} (hq : Nat.Prime q)
    (s : Finset α) (f : α → ℕ) (hdvd : q ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, q ∣ f x := by
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one] at hdvd
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqt
    · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
    · obtain ⟨x, hxt, hqx⟩ := ih hqt
      exact ⟨x, Finset.mem_insert_of_mem hxt, hqx⟩

/-- Constructive `CanonicalRSC n` decomposition for every `n ≥ 1`, factoring `S^2 * C^3 = S0^2 * K_odd` into
    pairwise-coprime `(R, S0, K_odd)` components for Stage 6 (`#068`–`#069`) GPF ownership shells. -/
def canonicalRSCOf {n : ℕ} (hn : 1 ≤ n) : CanonicalRSC n :=
  let D := PrimeEX.DehydratingPrimeEx.dehydrateNat n
  let R := PrimeEX.RehydratingPrimeEx.rehydrateR D
  let S := PrimeEX.RehydratingPrimeEx.rehydrateS D
  let C := PrimeEX.RehydratingPrimeEx.rehydrateC D
  let A0 := D.support.filter (fun p => D.cbMap p == 0)
  let A1 := D.support.filter (fun p => !(D.cbMap p == 0))
  let S0 := ∏ p ∈ A0, p ^ D.sqMap p
  let K_odd := ∏ p ∈ A1, p ^ (2 * D.sqMap p + 3 * D.cbMap p)
  have h_reh : R * (S ^ 2) * (C ^ 3) = n :=
    PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn
  have h_rc := PrimeEX.RehydratingPrimeEx.rehydrateR_C_squarefree_and_coprime hn
  have h_disj : Disjoint A0 A1 :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by simp [h0] at h1
  have h_uni : A0 ∪ A1 = D.support := by
    ext p; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    by_cases hc : D.cbMap p == 0 <;> simp [hc]
  have hS_split : S = S0 * (∏ p ∈ A1, p ^ D.sqMap p) := by
    dsimp only [S, S0, PrimeEX.RehydratingPrimeEx.rehydrateS]
    rw [← h_uni, Finset.prod_union h_disj]
  have hSC_eq : S ^ 2 * C ^ 3 = S0 ^ 2 * K_odd := by
    dsimp only [S, C, S0, K_odd, PrimeEX.RehydratingPrimeEx.rehydrateS,
      PrimeEX.RehydratingPrimeEx.rehydrateC]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← h_uni, Finset.prod_union h_disj, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hc0 : D.cbMap p = 0 := by simpa [A0] using (Finset.mem_filter.mp hp).2
      rw [hc0, pow_zero, one_pow, mul_one]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (D.sqMap p) 2, mul_comm (D.cbMap p) 3]
  have h_cop_R_S0 : Nat.Coprime R S0 :=
    h_rc.2.2.coprime_dvd_right (dvd_trans ⟨_, hS_split⟩ (dvd_mul_right S C))
  have h_cop_R_K : Nat.Coprime R K_odd := by
    have hd_SC3 : K_odd ∣ (S * C) ^ 3 := by
      refine ⟨S * S0 ^ 2, ?_⟩
      calc (S * C) ^ 3 = S * (S ^ 2 * C ^ 3) := by ring
        _ = S * (S0 ^ 2 * K_odd) := by rw [hSC_eq]
        _ = K_odd * (S * S0 ^ 2) := by ring
    exact (h_rc.2.2.pow_right 3).coprime_dvd_right hd_SC3
  have h_cop_S0_K : Nat.Coprime S0 K_odd := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set g := S0.gcd K_odd
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      have hS0_0 : S0 = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have hn0 : n = 0 := by rw [← h_reh, mul_assoc, hSC_eq, hS0_0]; ring
      linarith
    have hq_pr : Nat.Prime g.minFac := Nat.minFac_prime hne1
    obtain ⟨p0, hp0_A0, hqp0⟩ :=
      prime_dvd_prod_mem hq_pr A0 _ (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left S0 K_odd))
    obtain ⟨p1, hp1_A1, hqp1⟩ :=
      prime_dvd_prod_mem hq_pr A1 _ (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right S0 K_odd))
    have hp0_pr : Nat.Prime p0 :=
      ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp
        (Finset.mem_of_mem_filter p0 hp0_A0)).1
    have hp1_pr : Nat.Prime p1 :=
      ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp
        (Finset.mem_of_mem_filter p1 hp1_A1)).1
    have hqp0_eq : g.minFac = p0 :=
      (Nat.prime_dvd_prime_iff_eq hq_pr hp0_pr).mp (hq_pr.dvd_of_dvd_pow hqp0)
    have hqp1_eq : g.minFac = p1 :=
      (Nat.prime_dvd_prime_iff_eq hq_pr hp1_pr).mp (hq_pr.dvd_of_dvd_pow hqp1)
    exact Finset.disjoint_left.mp h_disj hp0_A0 (hqp0_eq ▸ hqp1_eq.symm ▸ hp1_A1)
  { R := R, S := S, C := C, S0 := S0, K_odd := K_odd
    h_eq := h_reh
    h_cop_eq := by rw [mul_assoc, hSC_eq, ← mul_assoc] at h_reh; exact h_reh
    hR_sqf := h_rc.1
    hC_sqf := h_rc.2.1
    hR_SC_cop := h_rc.2.2
    h_cop_R_S0 := h_cop_R_S0
    h_cop_R_K := h_cop_R_K
    h_cop_S0_K := h_cop_S0_K }

/-- **Authoritative Indexed RSC Record `P-k / SQ-j / C-ℓ [shared=s]; B` (`5UP_ExactSpecies_Indexed_RSC` §2):**
    - `k` (`ω(R)`): count of exponent-1 `P` sources (`PDepth(k)`),
    - `j` (`ω(S)`): count of square-backbone sources,
    - `j0` (`a = j - s`): independent even-power `SQ` sources (`ω(S_0)`),
    - `ell` (`ω(C)`): odd-power `≥ 3` cube sources,
    - `c0` (`ell - s`): pure exponent-`3` cube sources,
    - `s` (`ω(gcd(S, C))`): shared `S ∩ C` sources (`v_p ≥ 5` odd),
    - `B` (`squareBlockDepth = Ω(S)`): total elementary square blocks. -/
structure IndexedRSC5Tuple where
  k : ℕ
  j : ℕ
  j0 : ℕ
  ell : ℕ
  c0 : ℕ
  s : ℕ
  B : ℕ
  deriving DecidableEq, Repr

def indexedRSC5Of (n : ℕ) : IndexedRSC5Tuple :=
  let S := PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  let k := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.linExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  let j := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sqInd (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  let ell := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.cbExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  let s := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sharedInd (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  let B := ∑ p ∈ S, PrimeEX.PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := B }

/-- **`PureP(k)` (`P-0` Monad, `P-1` Prime, `P-2` Distinct Semiprime, `P-3` Simple 3-Prime, ..., `P-k`):**
    Squarefree product of **exact** `k` distinct primes (`S = C = 1`, `j = 0, ell = 0, k = ω(n)`). -/
def IsPurePk (k n : ℕ) : Prop :=
  1 ≤ n ∧
  let I := indexedRSC5Of n
  I.k = k ∧ I.j = 0 ∧ I.ell = 0

/-- **`PDepth(k)`:** General `k` exponent-1 contributors allowing mixed `SQ-j / C-ℓ` factors (`I.k = k`). -/
def HasPDepthK (k n : ℕ) : Prop := (indexedRSC5Of n).k = k

/-- **Ring-Generic `PureP(k)` Elementary Symmetric Formula (`D_{PureP(k)} = [u^k] ∏_{p ∈ S} (1 + u z_p)`):** -/
noncomputable def purePkSymmetricSum {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (k : ℕ) : R :=
  ((∏ p ∈ S, (1 + Polynomial.C (z p) * (Polynomial.X : Polynomial R))).coeff k)

/-- **5-Marker Master Indexed RSC Euler Factor & Product (`PseudoExactSpeciesDefinitions` §2 eq. 70):**
    `L_{RSC, p}(u, v, w, h, a) = 1 + u z_p + v (∑_{b=1}^{B_max} a^b z_p^{2b}) + w z_p^3 + v w h (∑_{b=1}^{B_max} a^b z_p^{2b+3})`
    in `MvPolynomial (Fin 5) R` (`0=u, 1=v, 2=w, 3=h, 4=a`), whose `[u^k v^j w^ℓ h^s a^B]` coefficient is `D_{(k,j,ℓ,s;B)}`. -/
noncomputable def masterIndexedRSCEulerProduct {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (B_max : ℕ) : MvPolynomial (Fin 5) R :=
  ∏ p ∈ S,
    (1 +
      MvPolynomial.C (z p) * MvPolynomial.X 0 +
      MvPolynomial.X 1 *
        (∑ b ∈ Finset.Icc 1 B_max,
          MvPolynomial.C ((z p) ^ (2 * b)) * (MvPolynomial.X 4) ^ b) +
      MvPolynomial.C ((z p) ^ 3) * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
        (∑ b ∈ Finset.Icc 1 B_max,
          MvPolynomial.C ((z p) ^ (2 * b + 3)) * (MvPolynomial.X 4) ^ b))

/-- **Exact Domain-Guarded Source-Assignment Multinomial + Stars-and-Bars Formula (eq. 78):**
    Guarded against `ℕ` subtraction truncation (`s ≤ j`, `s ≤ ell`, `t = k + (j - s) + ell ≤ N`, and `(j = 0 ∧ B = 0) ∨ (1 ≤ j ∧ j ≤ B)`). -/
def indexedRSCAssignmentCount (N k j ell s B : ℕ) : ℕ :=
  if s ≤ j ∧ s ≤ ell ∧ k + (j - s) + ell ≤ N ∧ ((j = 0 ∧ B = 0) ∨ (1 ≤ j ∧ j ≤ B)) then
    let t := k + (j - s) + ell
    let starsBars := if j == 0 then 1 else Nat.choose (B - 1) (j - 1)
    (Nat.factorial N /
      (Nat.factorial (N - t) * Nat.factorial k * Nat.factorial (j - s) *
       Nat.factorial (ell - s) * Nat.factorial s)) * starsBars
  else 0

private theorem eDepth_pos_of_mem_support {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n) :
    1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  obtain ⟨hpr, hdvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp
  obtain ⟨_, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hpr.two_le
  by_contra h0
  have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 0 :=
    Nat.eq_zero_of_not_pos h0
  rw [he0, zero_add, pow_one] at hnot
  exact hnot hdvd

private theorem local_reg_bounds (e : ℕ) :
    PrimeEX.PrimeExDefinitions.sharedInd e ≤ PrimeEX.PrimeExDefinitions.sqInd e ∧
    PrimeEX.PrimeExDefinitions.sharedInd e ≤ PrimeEX.PrimeExDefinitions.cbExp e ∧
    PrimeEX.PrimeExDefinitions.sqInd e ≤ PrimeEX.PrimeExDefinitions.sqExp e := by
  have hcb1 : PrimeEX.PrimeExDefinitions.cbExp e ≤ 1 :=
    (PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).2.2.1
  have hsq_le : PrimeEX.PrimeExDefinitions.sqInd e ≤ PrimeEX.PrimeExDefinitions.sqExp e := by
    unfold PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
    rcases le_or_gt 1 (PrimeEX.PrimeExDefinitions.sqExp e) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
    · rw [Nat.sub_sub_self (le_of_lt h)]
  have hsq1 : PrimeEX.PrimeExDefinitions.sqInd e ≤ 1 := by
    unfold PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
    exact Nat.sub_le _ _
  refine ⟨?_, ?_, hsq_le⟩
  · unfold PrimeEX.PrimeExDefinitions.sharedInd
    calc
      PrimeEX.PrimeExDefinitions.sqInd e * PrimeEX.PrimeExDefinitions.cbExp e
          ≤ PrimeEX.PrimeExDefinitions.sqInd e * 1 := Nat.mul_le_mul_left _ hcb1
      _ = PrimeEX.PrimeExDefinitions.sqInd e := mul_one _
  · unfold PrimeEX.PrimeExDefinitions.sharedInd
    calc
      PrimeEX.PrimeExDefinitions.sqInd e * PrimeEX.PrimeExDefinitions.cbExp e
          ≤ 1 * PrimeEX.PrimeExDefinitions.cbExp e := Nat.mul_le_mul_right _ hsq1
      _ = PrimeEX.PrimeExDefinitions.cbExp e := one_mul _

theorem indexedRSC5_omega_and_bigOmega_conservation {n : ℕ} (hn : 1 ≤ n) :
    let I := indexedRSC5Of n
    I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.j0 = I.j - I.s ∧ I.c0 = I.ell - I.s ∧
    I.k + I.j0 + I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
    I.k + I.j + I.ell - I.s = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
    I.k + 2 * I.B + 3 * I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
  dsimp only
  set I := indexedRSC5Of n
  set S := PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hs_le_j : I.s ≤ I.j := by
    dsimp only [I, indexedRSC5Of]
    exact Finset.sum_le_sum fun p _ => (local_reg_bounds _).1
  have hs_le_ell : I.s ≤ I.ell := by
    dsimp only [I, indexedRSC5Of]
    exact Finset.sum_le_sum fun p _ => (local_reg_bounds _).2.1
  have h_sum_bal :
      I.k + I.j + I.ell =
        Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n + I.s := by
    have h1 :
        I.k + I.j + I.ell =
          ∑ p ∈ S,
            (PrimeEX.PrimeExDefinitions.linExp
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) +
             PrimeEX.PrimeExDefinitions.sqInd
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) +
             PrimeEX.PrimeExDefinitions.cbExp
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) := by
      dsimp only [I, indexedRSC5Of]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h2 :
        (∑ p ∈ S,
          (PrimeEX.PrimeExDefinitions.linExp
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) +
           PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) +
           PrimeEX.PrimeExDefinitions.cbExp
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))) =
        ∑ p ∈ S,
          (1 + PrimeEX.PrimeExDefinitions.sharedInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact PrimeEX.PrimeExDefinitions.local_primeEx_source_balance (eDepth_pos_of_mem_support hn hp)
    rw [h1, h2, Finset.sum_add_distrib]
    simp [Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega, S, I, indexedRSC5Of,
      PrimeEX.DehydratingPrimeEx.primeSupportFinset]
  have hj0 : I.j0 = I.j - I.s := rfl
  have hc0 : I.c0 = I.ell - I.s := rfl
  have h_omega1 : I.k + I.j0 + I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n := by
    rw [hj0]
    have := Nat.sub_add_cancel hs_le_j
    linarith
  have h_omega2 : I.k + I.j + I.ell - I.s = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n := by
    rw [h_sum_bal, Nat.add_sub_cancel]
  have h_bigOmega : I.k + 2 * I.B + 3 * I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
    dsimp only [I, indexedRSC5Of]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).1
  exact ⟨hs_le_j, hs_le_ell, hj0, hc0, h_omega1, h_omega2, h_bigOmega⟩

private theorem coeff_add_local {R : Type*} [Semiring R] (p q : Polynomial R) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  Finsupp.add_apply p.coeff q.coeff n

private theorem coeff_C_mul_X_mul_local {R : Type*} [CommRing R] (c : R) (P : Polynomial R) :
    (Polynomial.C c * (Polynomial.X * P)).coeff 0 = 0 ∧
    ∀ k : ℕ, (Polynomial.C c * (Polynomial.X * P)).coeff (k + 1) = c * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, mul_add]
    refine ⟨?_, ?_⟩
    · rw [coeff_add_local, ihp.1, ihq.1, add_zero]
    · intro k
      rw [coeff_add_local, coeff_add_local, ihp.2 k, ihq.2 k, mul_add]
  | monomial n b =>
    have hmon : Polynomial.C c * (Polynomial.X * Polynomial.monomial n b) =
        Polynomial.monomial (n + 1) (c * b) := by
      have hC : Polynomial.C c = Polynomial.monomial 0 c := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one]
      rw [Polynomial.X_mul_monomial, hC, Polynomial.monomial_mul_monomial, zero_add]
    rw [hmon]
    refine ⟨by simp, ?_⟩
    intro k
    simp only [Polynomial.coeff_monomial_apply, Nat.succ.injEq]
    split_ifs <;> ring

private theorem purePkSymmetricSum_empty_zero {R : Type*} [CommRing R] (z : ℕ → R) :
    purePkSymmetricSum ∅ z 0 = 1 ∧ ∀ k : ℕ, purePkSymmetricSum ∅ z (k + 1) = 0 := by
  unfold purePkSymmetricSum
  simp only [Finset.prod_empty]
  exact ⟨by simp, fun k => by simp [Polynomial.coeff_one]⟩

private theorem purePkSymmetricSum_insert {R : Type*} [CommRing R]
    {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (z : ℕ → R) :
    purePkSymmetricSum (insert a s) z 0 = purePkSymmetricSum s z 0 ∧
    ∀ k : ℕ,
      purePkSymmetricSum (insert a s) z (k + 1) =
        purePkSymmetricSum s z (k + 1) + z a * purePkSymmetricSum s z k := by
  unfold purePkSymmetricSum
  set P := ∏ p ∈ s, (1 + Polynomial.C (z p) * (Polynomial.X : Polynomial R))
  have hmul :
      (∏ p ∈ insert a s, (1 + Polynomial.C (z p) * (Polynomial.X : Polynomial R))) =
        P + Polynomial.C (z a) * (Polynomial.X * P) := by
    rw [Finset.prod_insert ha]
    ring
  rw [hmul]
  obtain ⟨hc0, hck⟩ := coeff_C_mul_X_mul_local (z a) P
  refine ⟨?_, ?_⟩
  · rw [coeff_add_local, hc0, add_zero]
  · intro k
    rw [coeff_add_local, hck k]

private theorem purePkSymmetricSum_eq_zero_of_gt_card {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) :
    ∀ k : ℕ, S.card < k → purePkSymmetricSum S z k = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    rcases k with _ | k
    · simp at hk
    · exact (purePkSymmetricSum_empty_zero z).2 k
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rcases k with _ | k
    · linarith
    · have hlt : s.card < k := Nat.lt_of_succ_lt_succ hk
      rw [(purePkSymmetricSum_insert ha z).2 k,
        ih (k + 1) (Nat.lt_succ_of_lt hlt),
        ih k hlt, mul_zero, add_zero]

/-- Sum of `PureP(k)` across all `k ≥ 0` recovers the full squarefree spine `H_P = ∏_{p ∈ S} (1 + z_p)`. -/
theorem sum_purePkSymmetricSum_eq_H_P {R : Type*} [CommRing R] (S : Finset ℕ) (z : ℕ → R) :
    (∑ k ∈ Finset.range (S.card + 1), purePkSymmetricSum S z k) = ∏ p ∈ S, (1 + z p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [(purePkSymmetricSum_empty_zero z).1]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha,
      Finset.sum_range_succ' (fun k => purePkSymmetricSum (insert a s) z k) (s.card + 1)]
    obtain ⟨h0, hsucc⟩ := purePkSymmetricSum_insert ha z
    rw [h0]
    have h_step :
        (∑ k ∈ Finset.range (s.card + 1), purePkSymmetricSum (insert a s) z (k + 1)) =
          (∑ k ∈ Finset.range (s.card + 1), purePkSymmetricSum s z (k + 1)) +
            z a * (∑ k ∈ Finset.range (s.card + 1), purePkSymmetricSum s z k) := by
      simp_rw [hsucc]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [h_step]
    have h_shift :
        (∑ k ∈ Finset.range (s.card + 1), purePkSymmetricSum s z (k + 1)) +
          purePkSymmetricSum s z 0 =
        ∑ k ∈ Finset.range (s.card + 1), purePkSymmetricSum s z k := by
      rw [Finset.sum_range_succ (fun k => purePkSymmetricSum s z (k + 1)) s.card,
        purePkSymmetricSum_eq_zero_of_gt_card s z (s.card + 1) (Nat.lt_succ_self _),
        add_zero, ← Finset.sum_range_succ']
    rw [add_comm _ (purePkSymmetricSum s z 0), ← add_assoc,
      add_comm (purePkSymmetricSum s z 0) _, h_shift, ih]
    ring

/-- Explicit Newton–Girard closed forms for `P-1`, `P-2` (`2 * D_{P-2} = (∑ z)^2 - ∑ z^2`), and `P-3` (`6 * D_{P-3} = (∑ z)^3 - 3(∑ z)(∑ z^2) + 2 ∑ z^3`). -/
theorem pureP1_P2_P3_newton_girard_formulas {R : Type*} [CommRing R] (S : Finset ℕ) (z : ℕ → R) :
    let s1 := ∑ p ∈ S, z p
    let s2 := ∑ p ∈ S, (z p) ^ 2
    let s3 := ∑ p ∈ S, (z p) ^ 3
    purePkSymmetricSum S z 0 = 1 ∧
    purePkSymmetricSum S z 1 = s1 ∧
    2 * purePkSymmetricSum S z 2 = s1 ^ 2 - s2 ∧
    6 * purePkSymmetricSum S z 3 = s1 ^ 3 - 3 * s1 * s2 + 2 * s3 := by
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨h0, hsucc⟩ := purePkSymmetricSum_empty_zero z
    refine ⟨h0, ?_, ?_, ?_⟩
    · simp [hsucc 0]
    · simp [hsucc 1]
    · simp [hsucc 2]
  | @insert a s ha ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3⟩
    obtain ⟨hins0, hins⟩ := purePkSymmetricSum_insert ha z
    simp only [Finset.sum_insert ha]
    have h0 : purePkSymmetricSum (insert a s) z 0 = 1 := hins0.trans ih0
    have h1 : purePkSymmetricSum (insert a s) z 1 = z a + ∑ p ∈ s, z p := by
      rw [hins 0, ih1, ih0]
      ring
    have h2 :
        2 * purePkSymmetricSum (insert a s) z 2 =
          (z a + ∑ p ∈ s, z p) ^ 2 - ((z a) ^ 2 + ∑ p ∈ s, (z p) ^ 2) := by
      calc
        2 * purePkSymmetricSum (insert a s) z 2
            = 2 * purePkSymmetricSum s z 2 + 2 * z a * purePkSymmetricSum s z 1 := by
                rw [hins 1]; ring
        _ = ((∑ p ∈ s, z p) ^ 2 - ∑ p ∈ s, (z p) ^ 2) + 2 * z a * (∑ p ∈ s, z p) := by
              rw [ih2, ih1]
        _ = (z a + ∑ p ∈ s, z p) ^ 2 - ((z a) ^ 2 + ∑ p ∈ s, (z p) ^ 2) := by ring
    have h3 :
        6 * purePkSymmetricSum (insert a s) z 3 =
          (z a + ∑ p ∈ s, z p) ^ 3 -
            3 * (z a + ∑ p ∈ s, z p) * ((z a) ^ 2 + ∑ p ∈ s, (z p) ^ 2) +
            2 * ((z a) ^ 3 + ∑ p ∈ s, (z p) ^ 3) := by
      calc
        6 * purePkSymmetricSum (insert a s) z 3
            = 6 * purePkSymmetricSum s z 3 + 3 * z a * (2 * purePkSymmetricSum s z 2) := by
                rw [hins 2]; ring
        _ = ((∑ p ∈ s, z p) ^ 3 - 3 * (∑ p ∈ s, z p) * (∑ p ∈ s, (z p) ^ 2) +
              2 * ∑ p ∈ s, (z p) ^ 3) +
            3 * z a * ((∑ p ∈ s, z p) ^ 2 - ∑ p ∈ s, (z p) ^ 2) := by
              rw [ih3, ih2]
        _ = (z a + ∑ p ∈ s, z p) ^ 3 -
              3 * (z a + ∑ p ∈ s, z p) * ((z a) ^ 2 + ∑ p ∈ s, (z p) ^ 2) +
              2 * ((z a) ^ 3 + ∑ p ∈ s, (z p) ^ 3) := by ring
    exact ⟨h0, h1, h2, h3⟩

private theorem eDepthExec_prime_pow_self {p e : ℕ} (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (p ^ e) p = e := by
  obtain ⟨hd, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (pow_pos hp.pos e) hp.two_le
  apply le_antisymm
  · by_contra hgt
    have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hpow_le : p ^ (e + 1) ≤ p ^ e :=
      Nat.le_of_dvd (pow_pos hp.pos e) (dvd_trans (pow_dvd_pow p hle) hd)
    have hpow_lt : p ^ e < p ^ (e + 1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
    exact (Nat.not_lt_of_ge hpow_le) hpow_lt
  · by_contra hgt
    exact hnot (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))

private theorem primeSupportFinset_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    PrimeEX.DehydratingPrimeEx.primeSupportFinset (p ^ e) = {p} := by
  ext q
  unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
  rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (pow_pos hp.pos e),
    Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  · rintro rfl
    exact ⟨hp, dvd_pow_self q (by linarith)⟩

private theorem indexedRSC5Of_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    indexedRSC5Of (p ^ e) =
      { k := PrimeEX.PrimeExDefinitions.linExp e
        j := PrimeEX.PrimeExDefinitions.sqInd e
        j0 := PrimeEX.PrimeExDefinitions.sqInd e - PrimeEX.PrimeExDefinitions.sharedInd e
        ell := PrimeEX.PrimeExDefinitions.cbExp e
        c0 := PrimeEX.PrimeExDefinitions.cbExp e - PrimeEX.PrimeExDefinitions.sharedInd e
        s := PrimeEX.PrimeExDefinitions.sharedInd e
        B := PrimeEX.PrimeExDefinitions.sqExp e } := by
  unfold indexedRSC5Of
  rw [primeSupportFinset_prime_pow hp he]
  simp [eDepthExec_prime_pow_self hp]

private theorem indexedRSC5Of_mul_coprime {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    let Ia := indexedRSC5Of a
    let Ib := indexedRSC5Of b
    indexedRSC5Of (a * b) =
      { k := Ia.k + Ib.k
        j := Ia.j + Ib.j
        j0 := (Ia.j + Ib.j) - (Ia.s + Ib.s)
        ell := Ia.ell + Ib.ell
        c0 := (Ia.ell + Ib.ell) - (Ia.s + Ib.s)
        s := Ia.s + Ib.s
        B := Ia.B + Ib.B } := by
  dsimp only
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hdisj :
      Disjoint (PrimeEX.DehydratingPrimeEx.primeSupportFinset a)
        (PrimeEX.DehydratingPrimeEx.primeSupportFinset b) := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hp, hdvd_a⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff ha).mp hpa
    obtain ⟨_, hdvd_b⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hb).mp hpb
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd_a hdvd_b)
  have hunion :
      PrimeEX.DehydratingPrimeEx.primeSupportFinset (a * b) =
        PrimeEX.DehydratingPrimeEx.primeSupportFinset a ∪
          PrimeEX.DehydratingPrimeEx.primeSupportFinset b := by
    ext p
    unfold PrimeEX.DehydratingPrimeEx.primeSupportFinset
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hab,
      Finset.mem_union,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff ha,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hb]
    constructor
    · rintro ⟨hp, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left h1 b⟩
      · exact ⟨hp, dvd_mul_of_dvd_right h2 a⟩
  have he_a : ∀ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset a,
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (a * b) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a p := by
    intro p hpa
    obtain ⟨hp, hdvd_a⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff ha).mp hpa
    have hp_not_b : ¬ (p ∣ b) := fun hdvd_b => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd_a hdvd_b)
    have heb0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec b p = 0 := by
      obtain ⟨hdb, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hb hp.two_le
      by_contra hpos
      exact hp_not_b (dvd_trans (dvd_pow_self p hpos) hdb)
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul ha hb hp, heb0, add_zero]
  have he_b : ∀ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset b,
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (a * b) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec b p := by
    intro p hpb
    obtain ⟨hp, hdvd_b⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hb).mp hpb
    have hp_not_a : ¬ (p ∣ a) := fun hdvd_a => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd_a hdvd_b)
    have hea0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a p = 0 := by
      obtain ⟨hda, _⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec ha hp.two_le
      by_contra hpos
      exact hp_not_a (dvd_trans (dvd_pow_self p hpos) hda)
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul ha hb hp, hea0, zero_add]
  have hsum_eq : ∀ f : ℕ → ℕ,
      (∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset (a * b),
        f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (a * b) p)) =
      (∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset a,
        f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a p)) +
      (∑ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset b,
        f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec b p)) := by
    intro f
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun p hp => congrArg f (he_a p hp)
    · exact Finset.sum_congr rfl fun p hp => congrArg f (he_b p hp)
  unfold indexedRSC5Of
  dsimp only
  rw [hsum_eq PrimeEX.PrimeExDefinitions.linExp,
    hsum_eq PrimeEX.PrimeExDefinitions.sqInd,
    hsum_eq PrimeEX.PrimeExDefinitions.cbExp,
    hsum_eq PrimeEX.PrimeExDefinitions.sharedInd,
    hsum_eq PrimeEX.PrimeExDefinitions.sqExp]

private theorem isPurePk_prime {p : ℕ} (hp : Nat.Prime p) : IsPurePk 1 p := by
  unfold IsPurePk
  refine ⟨hp.pos, ?_⟩
  have h1 := indexedRSC5Of_prime_pow (e := 1) hp le_rfl
  rw [pow_one] at h1
  rw [h1]
  exact ⟨rfl, rfl, rfl⟩

private theorem isPurePk_mul_prime {k m p : ℕ}
    (hm : IsPurePk k m) (hp : Nat.Prime p) (hnot : ¬ (p ∣ m)) :
    IsPurePk (k + 1) (m * p) := by
  obtain ⟨hm1, hmk, hmj, hmell⟩ := hm
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hmul := indexedRSC5Of_mul_coprime hm1 hp.pos hcop
  have hp1 := indexedRSC5Of_prime_pow (e := 1) hp le_rfl
  rw [pow_one] at hp1
  unfold IsPurePk
  refine ⟨Nat.mul_pos hm1 hp.pos, ?_⟩
  rw [hmul, hp1, hmk, hmj, hmell]
  exact ⟨rfl, rfl, rfl⟩

/-- Minimal first births (`5UP_ExactSpecies_Indexed_RSC` §6): `min PureP(k) = p_k#` (`P-1=2, P-2=6, P-3=30, P-4=210, P-5=2310`). -/
theorem minimal_purePk_births_primorial :
    IsPurePk 1 2 ∧ IsPurePk 2 6 ∧ IsPurePk 3 30 ∧ IsPurePk 4 210 ∧ IsPurePk 5 2310 := by
  have h2 : IsPurePk 1 2 := isPurePk_prime (by norm_num)
  have h6 : IsPurePk 2 6 := by
    simpa using isPurePk_mul_prime h2 (p := 3) (by norm_num) (by norm_num)
  have h30 : IsPurePk 3 30 := by
    simpa using isPurePk_mul_prime h6 (p := 5) (by norm_num) (by norm_num)
  have h210 : IsPurePk 4 210 := by
    simpa using isPurePk_mul_prime h30 (p := 7) (by norm_num) (by norm_num)
  have h2310 : IsPurePk 5 2310 := by
    simpa using isPurePk_mul_prime h210 (p := 11) (by norm_num) (by norm_num)
  exact ⟨h2, h6, h30, h210, h2310⟩

/-- All 14 worked crosswalk fixtures from `SpecSheet 3.0` §3.1 (`1, 13, 30, 36, 72, 75, 81, 96, 128, 288, 315, 360, 540, 1859`). -/
theorem specsheet3_fourteen_worked_fixtures :
    indexedRSC5Of 1 = { k := 0, j := 0, j0 := 0, ell := 0, c0 := 0, s := 0, B := 0 } ∧
    indexedRSC5Of 13 = { k := 1, j := 0, j0 := 0, ell := 0, c0 := 0, s := 0, B := 0 } ∧
    (indexedRSC5Of 30).k = 3 ∧
    indexedRSC5Of 36 = { k := 0, j := 2, j0 := 2, ell := 0, c0 := 0, s := 0, B := 2 } ∧
    indexedRSC5Of 72 = { k := 0, j := 1, j0 := 1, ell := 1, c0 := 1, s := 0, B := 1 } ∧
    indexedRSC5Of 75 = { k := 1, j := 1, j0 := 1, ell := 0, c0 := 0, s := 0, B := 1 } ∧
    indexedRSC5Of 81 = { k := 0, j := 1, j0 := 1, ell := 0, c0 := 0, s := 0, B := 2 } ∧
    (indexedRSC5Of 96).s = 1 ∧
    (indexedRSC5Of 128).B = 2 ∧
    indexedRSC5Of 288 = { k := 0, j := 2, j0 := 1, ell := 1, c0 := 0, s := 1, B := 2 } ∧
    (indexedRSC5Of 315).k = 2 ∧
    indexedRSC5Of 360 = { k := 1, j := 1, j0 := 1, ell := 1, c0 := 1, s := 0, B := 1 } ∧
    indexedRSC5Of 540 = { k := 1, j := 1, j0 := 1, ell := 1, c0 := 1, s := 0, B := 1 } ∧
    indexedRSC5Of 1859 = { k := 1, j := 1, j0 := 1, ell := 0, c0 := 0, s := 0, B := 1 } := by
  have h288 : indexedRSC5Of 288 = { k := 0, j := 2, j0 := 1, ell := 1, c0 := 0, s := 1, B := 2 } := by
    rw [show (288 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num,
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num)]
    rfl
  have h315 : (indexedRSC5Of 315).k = 2 := by
    rw [show (315 : ℕ) = (3 ^ 2 * 5 ^ 1) * 7 ^ 1 by norm_num,
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num)]
    rfl
  have h360 : indexedRSC5Of 360 = { k := 1, j := 1, j0 := 1, ell := 1, c0 := 1, s := 0, B := 1 } := by
    rw [show (360 : ℕ) = (2 ^ 3 * 3 ^ 2) * 5 ^ 1 by norm_num,
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num)]
    rfl
  have h540 : indexedRSC5Of 540 = { k := 1, j := 1, j0 := 1, ell := 1, c0 := 1, s := 0, B := 1 } := by
    rw [show (540 : ℕ) = (2 ^ 2 * 3 ^ 3) * 5 ^ 1 by norm_num,
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num)]
    rfl
  have h1859 : indexedRSC5Of 1859 = { k := 1, j := 1, j0 := 1, ell := 0, c0 := 0, s := 0, B := 1 } := by
    rw [show (1859 : ℕ) = 11 ^ 1 * 13 ^ 2 by norm_num,
      indexedRSC5Of_mul_coprime (by norm_num) (by norm_num) (Nat.coprime_iff_gcd_eq_one.mpr (by norm_num)),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num),
      indexedRSC5Of_prime_pow (by norm_num) (by norm_num)]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h288, h315, h360, h540, h1859⟩

private theorem sqInd_zero_iff_sqExp_zero {n : ℕ} :
    (indexedRSC5Of n).j = 0 ↔ (indexedRSC5Of n).B = 0 := by
  unfold indexedRSC5Of
  simp only [Finset.sum_eq_zero_iff]
  refine forall₂_congr fun p _ => ?_
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  unfold PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
  rcases eq_or_lt_of_le (Nat.zero_le (PrimeEX.PrimeExDefinitions.sqExp e)) with h0 | hpos
  · rw [← h0]
  · have h1 : 1 ≤ PrimeEX.PrimeExDefinitions.sqExp e := Nat.succ_le_of_lt hpos
    rw [Nat.sub_eq_zero_of_le h1, Nat.sub_zero]
    exact ⟨fun h => absurd h Nat.one_ne_zero, fun h => absurd h (Nat.ne_of_gt hpos)⟩

private def classifyByOmegaXi (Ω ξ : ℕ) : PrimeEX.PrimeExDefinitions.PrimeEXSpecies9 :=
  if Ω == 1 then .Prime
  else if Ω == 2 then (if ξ == 0 then .MixedSemiprime else .PrimeSquare)
  else if Ω == 3 then
    (if ξ == 0 then .ThreeFactorSquarefree else if ξ == 1 then .SquareLikeThreeFactor else .PrimeCube)
  else (if ξ == 0 then .HigherSquarefreeComplex else .HigherRepeatedComplex)

private theorem classifyByOmegaXi_iffs {Ω ξ : ℕ} (hΩ : 1 ≤ Ω) :
    (classifyByOmegaXi Ω ξ = .Prime ↔ Ω = 1) ∧
    (classifyByOmegaXi Ω ξ = .MixedSemiprime ↔ Ω = 2 ∧ ξ = 0) ∧
    (classifyByOmegaXi Ω ξ = .PrimeSquare ↔ Ω = 2 ∧ ξ ≠ 0) ∧
    (classifyByOmegaXi Ω ξ = .ThreeFactorSquarefree ↔ Ω = 3 ∧ ξ = 0) ∧
    (classifyByOmegaXi Ω ξ = .SquareLikeThreeFactor ↔ Ω = 3 ∧ ξ = 1) ∧
    (classifyByOmegaXi Ω ξ = .PrimeCube ↔ Ω = 3 ∧ ξ ≠ 0 ∧ ξ ≠ 1) ∧
    (classifyByOmegaXi Ω ξ = .HigherSquarefreeComplex ↔ 4 ≤ Ω ∧ ξ = 0) ∧
    (classifyByOmegaXi Ω ξ = .HigherRepeatedComplex ↔ 4 ≤ Ω ∧ ξ ≠ 0) := by
  unfold classifyByOmegaXi
  rcases eq_or_lt_of_le hΩ with rfl | hgt1
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with rfl | hgt2
    · by_cases hξ0 : ξ = 0
      · subst hξ0; simp
      · have hb0 : (ξ == 0) = false := beq_false_of_ne hξ0
        simp [hb0, hξ0]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
      · by_cases hξ0 : ξ = 0
        · subst hξ0; simp
        · have hb0 : (ξ == 0) = false := beq_false_of_ne hξ0
          by_cases hξ1 : ξ = 1
          · subst hξ1; simp
          · have hb1 : (ξ == 1) = false := beq_false_of_ne hξ1
            simp [hb0, hb1, hξ0, hξ1]
      · have hΩ4 : 4 ≤ Ω := Nat.succ_le_of_lt hgt3
        have ho1 : (Ω == 1) = false := beq_false_of_ne (by linarith)
        have ho2 : (Ω == 2) = false := beq_false_of_ne (by linarith)
        have ho3 : (Ω == 3) = false := beq_false_of_ne (by linarith)
        have hne1 : Ω ≠ 1 := by linarith
        have hne2 : Ω ≠ 2 := by linarith
        have hne3 : Ω ≠ 3 := by linarith
        by_cases hξ0 : ξ = 0
        · subst hξ0
          simp [ho1, ho2, ho3, hne1, hne2, hne3, hΩ4]
        · have hb0 : (ξ == 0) = false := beq_false_of_ne hξ0
          simp [ho1, ho2, ho3, hb0, hne1, hne2, hne3, hΩ4, hξ0]

/-- **`CC-7` (`PrimeEX` Precursor `↔` `IndexedRSC5Tuple` & Reversible `U^2 D` Crosswalk):**
    For every `n ≥ 2` (`I := indexedRSC5Of n`, `D_nat := dehydrateNat n`, `R := rehydrateR D_nat`, `S := rehydrateS D_nat`, `C := rehydrateC D_nat`):
    1. `PrimeEXSpecies9` maps onto exact `IndexedRSC5Tuple` coordinates:
       - `.Prime ↔ IsPurePk 1 n`,
       - `.MixedSemiprime ↔ IsPurePk 2 n`,
       - `.PrimeSquare ↔ (I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)`,
       - `.ThreeFactorSquarefree ↔ IsPurePk 3 n`,
       - `.SquareLikeThreeFactor ↔ (I.k = 1 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)`,
       - `.PrimeCube ↔ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 1 ∧ I.B = 0)`,
       - `.HigherSquarefreeComplex ↔ (4 ≤ I.k ∧ IsPurePk I.k n)`,
       - `.HigherRepeatedComplex ↔ (4 ≤ I.k + 2 * I.B + 3 * I.ell ∧ (1 ≤ I.B ∨ 1 ≤ I.ell))`,
    2. **Reversible `R * S^2 * C^3 ↔ A_sq * T^2` Recovery:** setting `(A_sq, T) := toSquareAbsorberPair R S C`,
       `A_sq * T ^ 2 = n ∧ Squarefree A_sq ∧ fromSquareAbsorberPair A_sq T = (R, S, C)`. -/
theorem cc7_primeEX_to_indexedRSC_and_species_crosswalk {n : ℕ} (hn : 2 ≤ n) :
    let sp9 := PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n
    let I := indexedRSC5Of n
    let D_nat := PrimeEX.DehydratingPrimeEx.dehydrateNat n
    let R := PrimeEX.RehydratingPrimeEx.rehydrateR D_nat
    let S := PrimeEX.RehydratingPrimeEx.rehydrateS D_nat
    let C := PrimeEX.RehydratingPrimeEx.rehydrateC D_nat
    let (A_sq, T) := PrimeEX.ExSquareExCubeAbsorbers.toSquareAbsorberPair R S C
    (sp9 = .Prime ↔ IsPurePk 1 n) ∧
    (sp9 = .MixedSemiprime ↔ IsPurePk 2 n) ∧
    (sp9 = .PrimeSquare ↔ (I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)) ∧
    (sp9 = .ThreeFactorSquarefree ↔ IsPurePk 3 n) ∧
    (sp9 = .SquareLikeThreeFactor ↔ (I.k = 1 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1)) ∧
    (sp9 = .PrimeCube ↔ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 1 ∧ I.B = 0)) ∧
    (sp9 = .HigherSquarefreeComplex ↔ (4 ≤ I.k ∧ IsPurePk I.k n)) ∧
    (sp9 = .HigherRepeatedComplex ↔ (4 ≤ I.k + 2 * I.B + 3 * I.ell ∧ (1 ≤ I.B ∨ 1 ≤ I.ell))) ∧
    A_sq * T ^ 2 = n ∧
    Squarefree A_sq ∧
    PrimeEX.ExSquareExCubeAbsorbers.fromSquareAbsorberPair A_sq T = (R, S, C) := by
  have hn1 : 1 ≤ n := by linarith
  have hcons := indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at hcons
  set I := indexedRSC5Of n
  obtain ⟨hs_j, hs_ell, hj0_eq, _, h_om, _, h_bom⟩ := hcons
  have hj_le_B : I.j ≤ I.B := by
    dsimp only [I, indexedRSC5Of]
    exact Finset.sum_le_sum fun p _ => (local_reg_bounds _).2.2
  have hj0_le_j : I.j0 ≤ I.j := hj0_eq ▸ Nat.sub_le I.j I.s
  have hjB0 : I.j = 0 ↔ I.B = 0 := sqInd_zero_iff_sqExp_zero
  have hω_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n :=
    Finset.card_pos.mpr ⟨n.minFac,
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩
  have hω_le_Ω : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ≤
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
    linarith [h_om, h_bom, hj0_le_j, hj_le_B]
  have hΩ_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n :=
    hω_pos.trans hω_le_Ω
  have hξ_formula : Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n =
      I.B + (I.B - I.j) + I.s + 2 * I.ell := by
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta
    linarith [h_om, h_bom, hj0_eq, Nat.sub_add_cancel hω_le_Ω, Nat.sub_add_cancel hj_le_B, Nat.sub_add_cancel hs_j]
  have hξ0_iff : Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n = 0 ↔
      I.j = 0 ∧ I.ell = 0 := by
    rw [hξ_formula]
    refine ⟨fun h0 => ⟨hjB0.mpr (by linarith), by linarith⟩, fun ⟨hj0', hell0⟩ => ?_⟩
    have hB0 : I.B = 0 := hjB0.mp hj0'
    have hs0 : I.s = 0 := le_antisymm (hs_j.trans (le_of_eq hj0')) (Nat.zero_le _)
    rw [hB0, hj0', hs0, hell0]
  have hsp_eq : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n =
      classifyByOmegaXi (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n)
        (Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n) := by
    unfold PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 classifyByOmegaXi
    have hnot : ¬ (n < 2) := by linarith
    simp only [hnot, ↓reduceIte]
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8⟩ := classifyByOmegaXi_iffs hΩ_pos
  have h_c1 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .Prime ↔ IsPurePk 1 n := by
    rw [hsp_eq, hi1, ← h_bom]; unfold IsPurePk; change _ ↔ 1 ≤ n ∧ I.k = 1 ∧ I.j = 0 ∧ I.ell = 0
    refine ⟨fun h1 => ?_, fun ⟨_, hk1, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; linarith⟩
    have hB0 : I.B = 0 := by linarith
    have hell0 : I.ell = 0 := by linarith
    exact ⟨hn1, by linarith, hjB0.mpr hB0, hell0⟩
  have h_c2 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .MixedSemiprime ↔ IsPurePk 2 n := by
    rw [hsp_eq, hi2, ← h_bom, hξ0_iff]; unfold IsPurePk; change _ ↔ 1 ≤ n ∧ I.k = 2 ∧ I.j = 0 ∧ I.ell = 0
    exact ⟨fun ⟨h2, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨hn1, by linarith, hj0', hell0⟩,
      fun ⟨_, hk2, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨by linarith, hj0', hell0⟩⟩
  have h_c3 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .PrimeSquare ↔
      (I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1) := by
    rw [hsp_eq, hi3, ← h_bom, Ne, hξ0_iff]; constructor
    · rintro ⟨h2, hnot⟩
      have hell0 : I.ell = 0 := by linarith
      have hj_ne0 : I.j ≠ 0 := fun hj0' => hnot ⟨hj0', hell0⟩
      have hB_pos : 1 ≤ I.B := Nat.pos_of_ne_zero fun hB0 => hj_ne0 (hjB0.mpr hB0)
      have hB1 : I.B = 1 := by linarith
      exact ⟨by linarith, le_antisymm (hB1 ▸ hj_le_B) (Nat.pos_of_ne_zero hj_ne0), hell0, hB1⟩
    · rintro ⟨hk0, hj1, hell0, hB1⟩; exact ⟨by linarith, fun ⟨hj0', _⟩ => by linarith⟩
  have h_c4 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .ThreeFactorSquarefree ↔ IsPurePk 3 n := by
    rw [hsp_eq, hi4, ← h_bom, hξ0_iff]; unfold IsPurePk; change _ ↔ 1 ≤ n ∧ I.k = 3 ∧ I.j = 0 ∧ I.ell = 0
    exact ⟨fun ⟨h3, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨hn1, by linarith, hj0', hell0⟩,
      fun ⟨_, hk3, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨by linarith, hj0', hell0⟩⟩
  have h_c5 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .SquareLikeThreeFactor ↔
      (I.k = 1 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1) := by
    rw [hsp_eq, hi5, ← h_bom, hξ_formula]; constructor
    · rintro ⟨h3, hξ1⟩
      have hell0 : I.ell = 0 := by linarith
      have hs0 : I.s = 0 := le_antisymm (hs_ell.trans (le_of_eq hell0)) (Nat.zero_le _)
      have hB1 : I.B = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le I.B) with hB0 | hBp
        · have hj0' : I.j = 0 := hjB0.mpr hB0.symm; rw [← hB0, hj0', hs0, hell0] at hξ1; norm_num at hξ1
        · exact le_antisymm (by linarith) (Nat.succ_le_of_lt hBp)
      have hj_pos : 1 ≤ I.j := Nat.pos_of_ne_zero fun hj0' => by have := hjB0.mp hj0'; linarith
      exact ⟨by linarith, le_antisymm (hB1 ▸ hj_le_B) hj_pos, hell0, hB1⟩
    · rintro ⟨hk1, hj1, hell0, hB1⟩
      have hs0 : I.s = 0 := le_antisymm (hs_ell.trans (le_of_eq hell0)) (Nat.zero_le _)
      rw [hk1, hj1, hell0, hB1, hs0]; norm_num
  have h_c6 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .PrimeCube ↔
      (I.k = 0 ∧ I.j = 0 ∧ I.ell = 1 ∧ I.B = 0) := by
    rw [hsp_eq, hi6, ← h_bom, hξ_formula]; constructor
    · rintro ⟨h3, hne0, hne1⟩
      have hell_pos : 1 ≤ I.ell := by
        by_contra h0
        have hell0 : I.ell = 0 := Nat.eq_zero_of_not_pos h0
        have hs0 : I.s = 0 := le_antisymm (hs_ell.trans (le_of_eq hell0)) (Nat.zero_le _)
        rcases eq_or_lt_of_le (Nat.zero_le I.B) with hB0 | hBp
        · have hj0' : I.j = 0 := hjB0.mpr hB0.symm; apply hne0; rw [← hB0, hj0', hs0, hell0]
        · have hB1 : I.B = 1 := le_antisymm (by linarith) (Nat.succ_le_of_lt hBp)
          have hj_pos : 1 ≤ I.j := Nat.pos_of_ne_zero fun hj0' => by have := hjB0.mp hj0'; linarith
          apply hne1; rw [hB1, le_antisymm (hB1 ▸ hj_le_B) hj_pos, hs0, hell0]
      have hB0 : I.B = 0 := by linarith
      exact ⟨by linarith, hjB0.mpr hB0, by linarith, hB0⟩
    · rintro ⟨hk0, hj0', hell1, hB0⟩
      have hs0 : I.s = 0 := le_antisymm (hs_j.trans (le_of_eq hj0')) (Nat.zero_le _)
      rw [hk0, hj0', hell1, hB0, hs0]; norm_num
  have h_c7 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .HigherSquarefreeComplex ↔
      (4 ≤ I.k ∧ IsPurePk I.k n) := by
    rw [hsp_eq, hi7, ← h_bom, hξ0_iff]; unfold IsPurePk
    change _ ↔ 4 ≤ I.k ∧ 1 ≤ n ∧ I.k = I.k ∧ I.j = 0 ∧ I.ell = 0
    exact ⟨fun ⟨h4, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨by linarith, hn1, rfl, hj0', hell0⟩,
      fun ⟨hk4, _, _, hj0', hell0⟩ => by have hB0 := hjB0.mp hj0'; exact ⟨by linarith, hj0', hell0⟩⟩
  have h_c8 : PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9 n = .HigherRepeatedComplex ↔
      (4 ≤ I.k + 2 * I.B + 3 * I.ell ∧ (1 ≤ I.B ∨ 1 ≤ I.ell)) := by
    rw [hsp_eq, hi8, ← h_bom, Ne, hξ0_iff]
    refine ⟨fun ⟨h4, hnot⟩ => ⟨h4, ?_⟩, fun ⟨h4, hrep⟩ => ⟨h4, fun ⟨hj0', hell0⟩ => ?_⟩⟩
    · by_contra hnone
      exact hnot ⟨hjB0.mpr (Nat.eq_zero_of_not_pos fun hp => hnone (Or.inl hp)),
        Nat.eq_zero_of_not_pos fun hp => hnone (Or.inr hp)⟩
    · have hB0 : I.B = 0 := hjB0.mp hj0'; rcases hrep with hB | hell <;> linarith
  set D_nat := PrimeEX.DehydratingPrimeEx.dehydrateNat n
  set R := PrimeEX.RehydratingPrimeEx.rehydrateR D_nat
  set S := PrimeEX.RehydratingPrimeEx.rehydrateS D_nat
  set C := PrimeEX.RehydratingPrimeEx.rehydrateC D_nat
  have h_reh : R * S ^ 2 * C ^ 3 = n := PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
  obtain ⟨hR_sqf, hC_sqf, hR_cop⟩ := PrimeEX.RehydratingPrimeEx.rehydrateR_C_squarefree_and_coprime hn1
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun hRz => by rw [hRz, zero_mul, zero_mul] at h_reh; linarith
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero fun hSz => by rw [hSz] at h_reh; norm_num at h_reh; linarith
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero fun hCz => by rw [hCz] at h_reh; norm_num at h_reh; linarith
  have h_abs := PrimeEX.ExSquareExCubeAbsorbers.squareAbsorber_global_and_gcd_recovery
    hR1 hS1 hC1 hR_sqf hC_sqf hR_cop
  unfold PrimeEX.ExSquareExCubeAbsorbers.toSquareAbsorberPair at h_abs ⊢
  dsimp only at h_abs ⊢
  exact ⟨h_c1, h_c2, h_c3, h_c4, h_c5, h_c6, h_c7, h_c8,
    h_abs.1.trans h_reh, h_abs.2.2.1, h_abs.2.2.2.2⟩

end

end ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
