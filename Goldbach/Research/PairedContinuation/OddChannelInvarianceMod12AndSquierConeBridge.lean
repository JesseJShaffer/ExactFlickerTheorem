module
public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.FourRailPrimeSpecies
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Topologies.Domains.SignedIntegerDomains
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
@[expose] public section
open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (primeDivisorSupport eDepthExec eDepthExec_spec eDepthExec_mul mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (cbExp linExp sqExp sqInd sharedInd local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies RSC_canonicalDefinitions ExactSpecies_canonicalDefinitions FourRailPrimeSpecies NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat tHat sHat_sub_add two_mul_tHat_sub_sHat four_mul_eq_sHat_sub)
/-!
# Odd-Channel Mod-12 Invariance, `ZSqrt3`, `ColumnLatticeClock` & Squier Unitary Cone (`LAW-4`)
Pure discrete (zero real/complex imports, zero choice axioms, zero RH imports) bridge unifying:
1. Canonical `B = ∑ sqExp` `Ω`-conservation & `#025` Formula Set I `H_PQC = H_P * H_Q` decoupling;
2. Constructive `EisenInt` (`ℤ[ω]`), `ZSqrt3` (`ℤ[√3]`, `N(x + y√3) = x^2 - 3 y^2`), `R1`/`R11` signs,
   and hyperbolic `ColumnLatticeClock` trichotomy;
3. Lifted exponent maps across `ℤ[i], ℤ[ω], ℤ[√3], ℤ[ζ_{12}]`, Full Mod-12 conservation, & `R8.2-GUARD-MOD12`;
4. Unramified channel invariance (`6` transitions + `100% P_A → P_B` in `ℤ[ζ_{12}]`) & `Q1`/`S6` crosswalks;
5. Denominator-free `sHat`/`tHat` Squier Unitary Cone (`b^4 + a^4 > 6 a^2 b^2`) & Mod-12 `R1`/`R5` split.
-/
-- SECTION 1: CANONICAL `B = ∑ sqExp` `Ω`-CONSERVATION & `#025` DECOUPLING
theorem indexedRSC5_B_omega_conservation {n : ℕ} (hn : 1 ≤ n) :
    let I := indexedRSC5Of n
    I.B = ∑ p ∈ primeSupportFinset n, sqExp (eDepthExec n p) ∧
    I.k + 2 * I.B + 3 * I.ell = bigOmega5UP n ∧ I.k + I.j0 + I.ell = omega5UP n ∧
    omegaQuarterTurnRotor (bigOmega5UP n) = triadicIndexedRotor I.k I.B I.ell := by
  have hc := indexedRSC5_omega_and_bigOmega_conservation hn; dsimp only at hc ⊢
  exact ⟨rfl, hc.2.2.2.2.2.2, hc.2.2.2.2.1, omegaQuarterTurnRotor_eq_triadicIndexedRotor hn⟩
theorem exactSpecies_formulaSet1_HP_HQ_decoupling {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
    let B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
    1 + B.D_PA + B.D_PB + B.D_SQA + B.D_SQB + B.D_SQSQ + B.D_CA + B.D_SQACA + B.D_SQBCA +
      B.D_CC + B.D_PSQ + B.D_PC + B.D_SQC + B.D_PSQC = B.H_PQC ∧
    ((∀ p ∈ S, C_A p + SQA_CA p + SQB_CA p = P p * (SQ_A p + SQ_B p)) → B.H_PQC = B.H_P * B.H_Q) ∧
    B.D_PA = purePkSymmetricSum S P 1 ∧
    B.D_PB = (∑ k ∈ Finset.Icc 2 S.card, purePkSymmetricSum S P k) ∧
    B.D_SP_semiprime = purePkSymmetricSum S P 2 + B.D_SQA := by
  obtain ⟨h1, h2⟩ := master_fourteen_species_partition_and_HP_HQ_decoupling S P SQ_A SQ_B C_A SQA_CA SQB_CA
  obtain ⟨h3, h4, h5, _⟩ := cc1_purePk_refines_PA_PB_and_semiprime S P SQ_A SQ_B C_A SQA_CA SQB_CA
  exact ⟨h1, h2, h3, h4, h5⟩
-- SECTION 2: LOCAL `EisenInt`, `ZSqrt3`, `R1`/`R11` & `ColumnLatticeClock`
@[ext] structure EisenInt where
  re : ℤ
  om : ℤ
  deriving DecidableEq, Repr
def eisenOmega : EisenInt := ⟨0, 1⟩
def eisenConj (z : EisenInt) : EisenInt := ⟨z.re - z.om, -z.om⟩
def eisenNormSq (z : EisenInt) : ℤ := z.re * z.re - z.re * z.om + z.om * z.om
def eisenInPrimaryS6 (z : EisenInt) : Prop := z.om < z.re ∧ 0 ≤ z.om
instance : Zero EisenInt := ⟨⟨0, 0⟩⟩
instance : One EisenInt := ⟨⟨1, 0⟩⟩
instance : Add EisenInt := ⟨fun a b => ⟨a.re + b.re, a.om + b.om⟩⟩
instance : Neg EisenInt := ⟨fun a => ⟨-a.re, -a.om⟩⟩
instance : Sub EisenInt := ⟨fun a b => ⟨a.re - b.re, a.om - b.om⟩⟩
instance : Mul EisenInt := ⟨fun a b => ⟨a.re * b.re - a.om * b.om, a.re * b.om + a.om * b.re - a.om * b.om⟩⟩
@[simp] theorem eisen_zero_re : (0 : EisenInt).re = 0 := rfl
@[simp] theorem eisen_zero_om : (0 : EisenInt).om = 0 := rfl
@[simp] theorem eisen_one_re : (1 : EisenInt).re = 1 := rfl
@[simp] theorem eisen_one_om : (1 : EisenInt).om = 0 := rfl
@[simp] theorem eisen_add_re (a b : EisenInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem eisen_add_om (a b : EisenInt) : (a + b).om = a.om + b.om := rfl
@[simp] theorem eisen_neg_re (a : EisenInt) : (-a).re = -a.re := rfl
@[simp] theorem eisen_neg_om (a : EisenInt) : (-a).om = -a.om := rfl
@[simp] theorem eisen_sub_re (a b : EisenInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem eisen_sub_om (a b : EisenInt) : (a - b).om = a.om - b.om := rfl
@[simp] theorem eisen_mul_re (a b : EisenInt) : (a * b).re = a.re * b.re - a.om * b.om := rfl
@[simp] theorem eisen_mul_om (a b : EisenInt) : (a * b).om = a.re * b.om + a.om * b.re - a.om * b.om := rfl
instance : CommRing EisenInt :=
  { nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := fun _ _ _ => (by ext <;> simp <;> ring), zero_add := fun _ => (by ext <;> simp),
    add_zero := fun _ => (by ext <;> simp), add_comm := fun _ _ => (by ext <;> simp <;> ring), neg_add_cancel := fun _ => (by ext <;> simp),
    sub_eq_add_neg := fun _ _ => (by ext <;> simp <;> ring), mul_assoc := fun _ _ _ => (by ext <;> simp <;> ring), one_mul := fun _ => (by ext <;> simp),
    mul_one := fun _ => (by ext <;> simp), left_distrib := fun _ _ _ => (by ext <;> simp <;> ring), right_distrib := fun _ _ _ => (by ext <;> simp <;> ring),
    zero_mul := fun _ => (by ext <;> simp), mul_zero := fun _ => (by ext <;> simp), mul_comm := fun _ _ => (by ext <;> simp <;> ring) }
theorem eisenOmega_minpoly : eisenOmega ^ 2 + eisenOmega + 1 = 0 := by ext <;> simp [eisenOmega, pow_two]
theorem eisenNormSq_mul (a b : EisenInt) : eisenNormSq (a * b) = eisenNormSq a * eisenNormSq b := by unfold eisenNormSq; simp; ring
theorem eisenNormSq_nonneg (z : EisenInt) : 0 ≤ eisenNormSq z := by unfold eisenNormSq; nlinarith [sq_nonneg (2 * z.re - z.om), sq_nonneg z.om]
@[ext] structure ZSqrt3 where
  re : ℤ
  sq3 : ℤ
  deriving DecidableEq, Repr
def zSqrt3Gen : ZSqrt3 := ⟨0, 1⟩
def zSqrt3Conj (z : ZSqrt3) : ZSqrt3 := ⟨z.re, -z.sq3⟩
def zSqrt3Norm (z : ZSqrt3) : ℤ := z.re * z.re - 3 * z.sq3 * z.sq3
def zSqrt3Unit : ZSqrt3 := ⟨2, 1⟩
instance : Zero ZSqrt3 := ⟨⟨0, 0⟩⟩
instance : One ZSqrt3 := ⟨⟨1, 0⟩⟩
instance : Add ZSqrt3 := ⟨fun a b => ⟨a.re + b.re, a.sq3 + b.sq3⟩⟩
instance : Neg ZSqrt3 := ⟨fun a => ⟨-a.re, -a.sq3⟩⟩
instance : Sub ZSqrt3 := ⟨fun a b => ⟨a.re - b.re, a.sq3 - b.sq3⟩⟩
instance : Mul ZSqrt3 := ⟨fun a b => ⟨a.re * b.re + 3 * a.sq3 * b.sq3, a.re * b.sq3 + a.sq3 * b.re⟩⟩
@[simp] theorem zsqrt3_zero_re : (0 : ZSqrt3).re = 0 := rfl
@[simp] theorem zsqrt3_zero_sq3 : (0 : ZSqrt3).sq3 = 0 := rfl
@[simp] theorem zsqrt3_one_re : (1 : ZSqrt3).re = 1 := rfl
@[simp] theorem zsqrt3_one_sq3 : (1 : ZSqrt3).sq3 = 0 := rfl
@[simp] theorem zsqrt3_add_re (a b : ZSqrt3) : (a + b).re = a.re + b.re := rfl
@[simp] theorem zsqrt3_add_sq3 (a b : ZSqrt3) : (a + b).sq3 = a.sq3 + b.sq3 := rfl
@[simp] theorem zsqrt3_neg_re (a : ZSqrt3) : (-a).re = -a.re := rfl
@[simp] theorem zsqrt3_neg_sq3 (a : ZSqrt3) : (-a).sq3 = -a.sq3 := rfl
@[simp] theorem zsqrt3_sub_re (a b : ZSqrt3) : (a - b).re = a.re - b.re := rfl
@[simp] theorem zsqrt3_sub_sq3 (a b : ZSqrt3) : (a - b).sq3 = a.sq3 - b.sq3 := rfl
@[simp] theorem zsqrt3_mul_re (a b : ZSqrt3) : (a * b).re = a.re * b.re + 3 * a.sq3 * b.sq3 := rfl
@[simp] theorem zsqrt3_mul_sq3 (a b : ZSqrt3) : (a * b).sq3 = a.re * b.sq3 + a.sq3 * b.re := rfl
instance : CommRing ZSqrt3 :=
  { nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := fun _ _ _ => (by ext <;> simp <;> ring), zero_add := fun _ => (by ext <;> simp),
    add_zero := fun _ => (by ext <;> simp), add_comm := fun _ _ => (by ext <;> simp <;> ring), neg_add_cancel := fun _ => (by ext <;> simp),
    sub_eq_add_neg := fun _ _ => (by ext <;> simp <;> ring), mul_assoc := fun _ _ _ => (by ext <;> simp <;> ring), one_mul := fun _ => (by ext <;> simp),
    mul_one := fun _ => (by ext <;> simp), left_distrib := fun _ _ _ => (by ext <;> simp <;> ring), right_distrib := fun _ _ _ => (by ext <;> simp <;> ring),
    zero_mul := fun _ => (by ext <;> simp), mul_zero := fun _ => (by ext <;> simp), mul_comm := fun _ _ => (by ext <;> simp <;> ring) }
theorem zSqrt3Gen_sq : zSqrt3Gen * zSqrt3Gen = ⟨3, 0⟩ := by ext <;> simp [zSqrt3Gen]
theorem zSqrt3_mul_conj (z : ZSqrt3) : z * zSqrt3Conj z = ⟨zSqrt3Norm z, 0⟩ := by ext <;> simp [zSqrt3Conj, zSqrt3Norm] <;> ring
theorem zSqrt3Norm_mul (a b : ZSqrt3) : zSqrt3Norm (a * b) = zSqrt3Norm a * zSqrt3Norm b := by unfold zSqrt3Norm; simp; ring
theorem zSqrt3Unit_norm : zSqrt3Norm zSqrt3Unit = 1 ∧ zSqrt3Unit * zSqrt3Conj zSqrt3Unit = 1 :=
  ⟨by norm_num [zSqrt3Norm, zSqrt3Unit], by ext <;> norm_num [zSqrt3Unit, zSqrt3Conj]⟩
private theorem mod4_mod3_from_mod12 (p : ℕ) : p % 4 = (p % 12) % 4 ∧ p % 3 = (p % 12) % 3 :=
  ⟨by conv_lhs => rw [← Nat.div_add_mod p 12, show 12 * (p / 12) + p % 12 = p % 12 + (3 * (p / 12)) * 4 by ring, Nat.add_mul_mod_self_right],
   by conv_lhs => rw [← Nat.div_add_mod p 12, show 12 * (p / 12) + p % 12 = p % 12 + (4 * (p / 12)) * 3 by ring, Nat.add_mul_mod_self_right]⟩
private theorem prime_ge_five_of_ne23 {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra hlt; have hle4 : p ≤ 4 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  rcases eq_or_lt_of_le hp.two_le with h | h; · exact h2 h.symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact h3 h.symm
  exact (by norm_num : ¬ Nat.Prime 4) (le_antisymm hle4 (Nat.succ_le_of_lt h) ▸ hp)
private theorem sq_mod3_cases (x : ℤ) : ((x * x) % 3 = 0 ∧ (3 : ℤ) ∣ x) ∨ ((x * x) % 3 = 1 ∧ ¬ ((3 : ℤ) ∣ x)) := by
  have hdm := Int.mul_ediv_add_emod x 3; set r := (x % 3).toNat
  have h1 : (r : ℤ) = x % 3 := Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))
  have h2 : r < 3 := by exact_mod_cast (h1 ▸ Int.emod_lt_of_pos x (by norm_num))
  rcases r with _ | _ | _ | _ <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h1
  · have hx : x = 3 * (x / 3) := (by linarith); exact Or.inl ⟨by rw [hx, show (3 * (x / 3)) * (3 * (x / 3)) = (3 * (x / 3) * (x / 3)) * 3 by ring, Int.mul_emod_left], ⟨x / 3, hx⟩⟩
  · have hx : x = 3 * (x / 3) + 1 := (by linarith); exact Or.inr ⟨by rw [hx, show (3 * (x / 3) + 1) * (3 * (x / 3) + 1) = 1 + (3 * (x / 3) * (x / 3) + 2 * (x / 3)) * 3 by ring, Int.add_mul_emod_self_right]; norm_num, fun hd => by have := Int.emod_eq_zero_of_dvd hd; linarith⟩
  · have hx : x = 3 * (x / 3) + 2 := (by linarith); exact Or.inr ⟨by rw [hx, show (3 * (x / 3) + 2) * (3 * (x / 3) + 2) = 1 + (3 * (x / 3) * (x / 3) + 4 * (x / 3) + 1) * 3 by ring, Int.add_mul_emod_self_right]; norm_num, fun hd => by have := Int.emod_eq_zero_of_dvd hd; linarith⟩
  · linarith
private theorem sq_mod4_cases (x : ℤ) : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
  have hdm := Int.mul_ediv_add_emod x 4; set r := (x % 4).toNat
  have h1 : (r : ℤ) = x % 4 := Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))
  have h2 : r < 4 := by exact_mod_cast (h1 ▸ Int.emod_lt_of_pos x (by norm_num))
  rcases r with _ | _ | _ | _ | _ <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h1
  · have hx : x = 4 * (x / 4) := (by linarith); exact Or.inl (by rw [hx, show (4 * (x / 4)) * (4 * (x / 4)) = (4 * (x / 4) * (x / 4)) * 4 by ring, Int.mul_emod_left])
  · have hx : x = 4 * (x / 4) + 1 := (by linarith); exact Or.inr (by rw [hx, show (4 * (x / 4) + 1) * (4 * (x / 4) + 1) = 1 + (4 * (x / 4) * (x / 4) + 2 * (x / 4)) * 4 by ring, Int.add_mul_emod_self_right]; norm_num)
  · have hx : x = 4 * (x / 4) + 2 := (by linarith); exact Or.inl (by rw [hx, show (4 * (x / 4) + 2) * (4 * (x / 4) + 2) = (4 * (x / 4) * (x / 4) + 4 * (x / 4) + 1) * 4 by ring, Int.mul_emod_left])
  · have hx : x = 4 * (x / 4) + 3 := (by linarith); exact Or.inr (by rw [hx, show (4 * (x / 4) + 3) * (4 * (x / 4) + 3) = 1 + (4 * (x / 4) * (x / 4) + 6 * (x / 4) + 2) * 4 by ring, Int.add_mul_emod_self_right]; norm_num)
  · linarith
theorem zSqrt3Norm_mod3_and_mod4 (z : ZSqrt3) :
    (zSqrt3Norm z % 3 = 0 ∨ zSqrt3Norm z % 3 = 1) ∧ (zSqrt3Norm z % 4 = 0 ∨ zSqrt3Norm z % 4 = 1 ∨ zSqrt3Norm z % 4 = 2) := by
  unfold zSqrt3Norm; have h3x := sq_mod3_cases z.re; have hdm3 := Int.mul_ediv_add_emod (z.re * z.re) 3
  have hdm4x := Int.mul_ediv_add_emod (z.re * z.re) 4; have hdm4y := Int.mul_ediv_add_emod (z.sq3 * z.sq3) 4
  have hm3 : (z.re * z.re - 3 * z.sq3 * z.sq3) % 3 = (z.re * z.re) % 3 := by
    rw [show z.re * z.re - 3 * z.sq3 * z.sq3 = (z.re * z.re) % 3 + ((z.re * z.re) / 3 - z.sq3 * z.sq3) * 3 by linarith, Int.add_mul_emod_self_right]
    rcases h3x with ⟨h0, _⟩ | ⟨h1, _⟩ <;> [rw [h0]; rw [h1]] <;> norm_num
  have hm4 : (z.re * z.re - 3 * z.sq3 * z.sq3) % 4 = ((z.re * z.re) % 4 + (z.sq3 * z.sq3) % 4) % 4 := by
    rw [show z.re * z.re - 3 * z.sq3 * z.sq3 = ((z.re * z.re) % 4 + (z.sq3 * z.sq3) % 4) + ((z.re * z.re) / 4 - 3 * ((z.sq3 * z.sq3) / 4) - (z.sq3 * z.sq3) % 4) * 4 by linarith, Int.add_mul_emod_self_right]
  exact ⟨by rw [hm3]; rcases h3x with ⟨h0, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h0; exact Or.inr h1],
    by rw [hm4]; rcases sq_mod4_cases z.re with hx | hx <;> rcases sq_mod4_cases z.sq3 with hy | hy <;> rw [hx, hy] <;> norm_num⟩
theorem zSqrt3_mod12_split_sign_and_inert {z : ZSqrt3} {p : ℕ}
    (hp5 : 5 ≤ p) (hp : Nat.Prime p) (hnorm : (zSqrt3Norm z).natAbs = p) :
    (p % 12 = 1 ∨ p % 12 = 11) ∧ (p % 12 = 1 → zSqrt3Norm z = (p : ℤ)) ∧ (p % 12 = 11 → zSqrt3Norm z = -(p : ℤ)) := by
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp hp5
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
  have hpc : (p : ℤ) = (p % 12 : ℕ) + ((p / 12 : ℕ) : ℤ) * 12 := by exact_mod_cast (Nat.div_add_mod p 12).symm.trans (by ring)
  have hm3p : (p : ℤ) % 3 = ((p % 12 : ℕ) : ℤ) % 3 := by rw [hpc, show ((p % 12 : ℕ) : ℤ) + ((p / 12 : ℕ) : ℤ) * 12 = ((p % 12 : ℕ) : ℤ) + (4 * ((p / 12 : ℕ) : ℤ)) * 3 by ring, Int.add_mul_emod_self_right]
  have hm4p : (p : ℤ) % 4 = ((p % 12 : ℕ) : ℤ) % 4 := by rw [hpc, show ((p % 12 : ℕ) : ℤ) + ((p / 12 : ℕ) : ℤ) * 12 = ((p % 12 : ℕ) : ℤ) + (3 * ((p / 12 : ℕ) : ℤ)) * 4 by ring, Int.add_mul_emod_self_right]
  have hm3n : (-(p : ℤ)) % 3 = (-((p % 12 : ℕ) : ℤ)) % 3 := by rw [hpc, show -(((p % 12 : ℕ) : ℤ) + ((p / 12 : ℕ) : ℤ) * 12) = -((p % 12 : ℕ) : ℤ) + (-4 * ((p / 12 : ℕ) : ℤ)) * 3 by ring, Int.add_mul_emod_self_right]
  have hm4n : (-(p : ℤ)) % 4 = (-((p % 12 : ℕ) : ℤ)) % 4 := by rw [hpc, show -(((p % 12 : ℕ) : ℤ) + ((p / 12 : ℕ) : ℤ) * 12) = -((p % 12 : ℕ) : ℤ) + (-3 * ((p / 12 : ℕ) : ℤ)) * 4 by ring, Int.add_mul_emod_self_right]
  have ⟨hm3, hm4⟩ := zSqrt3Norm_mod3_and_mod4 z
  rcases Int.natAbs_eq (zSqrt3Norm z) with hpos | hneg
  · rw [hnorm] at hpos; rw [hpos, hm3p] at hm3; rw [hpos, hm4p] at hm4; rcases hrails with hr | hr | hr | hr <;> [exact ⟨Or.inl hr, fun _ => hpos, fun h11 => by linarith⟩; (rw [hr] at hm3; norm_num at hm3); (rw [hr] at hm4; norm_num at hm4); (rw [hr] at hm3; norm_num at hm3)]
  · rw [hnorm] at hneg; rw [hneg, hm3n] at hm3; rw [hneg, hm4n] at hm4; rcases hrails with hr | hr | hr | hr <;> [(rw [hr] at hm3; norm_num at hm3); (rw [hr] at hm4; norm_num at hm4); (rw [hr] at hm3; norm_num at hm3); exact ⟨Or.inr hr, fun h1 => by linarith, fun _ => hneg⟩]
theorem zSqrt3_r5_r7_inert {p : ℕ} (hp5 : 5 ≤ p) (hp : Nat.Prime p) (h57 : p % 12 = 5 ∨ p % 12 = 7) :
    ¬ ∃ z : ZSqrt3, (zSqrt3Norm z).natAbs = p := by
  rintro ⟨z, hz⟩; rcases (zSqrt3_mod12_split_sign_and_inert hp5 hp hz).1 with h1 | h11 <;> rcases h57 with h5 | h7 <;> linarith
structure ColumnLatticeClock where
  row_step : ℕ
  period : ℕ
  advance : ℕ
  deriving DecidableEq, Repr
def inColumnLattice (clk : ColumnLatticeClock) (x y : ℤ) : Prop :=
  ∃ q k : ℤ, x = (clk.period : ℤ) * q + (clk.advance : ℤ) * k ∧ y = (clk.row_step : ℤ) * k
def columnLatticeRowScan (clk : ColumnLatticeClock) (x y : ℤ) : Prop :=
  (clk.row_step : ℤ) ∣ y ∧ (clk.period : ℤ) ∣ (x - (clk.advance : ℤ) * (y / (clk.row_step : ℤ)))
def bPulseℤ (v m : ℤ) : ℤ := (m / v) - ((m - 1) / v)
def columnLatticePulse (clk : ColumnLatticeClock) (x y : ℤ) : ℤ :=
  bPulseℤ (clk.row_step : ℤ) y * bPulseℤ (clk.period : ℤ) (x - (clk.advance : ℤ) * (y / (clk.row_step : ℤ)))
theorem inColumnLattice_iff_rowScan {clk : ColumnLatticeClock} (hr : 0 < clk.row_step) (x y : ℤ) :
    inColumnLattice clk x y ↔ columnLatticeRowScan clk x y := by
  have hr_ne : (clk.row_step : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  exact ⟨fun ⟨q, k, hx, hy⟩ => ⟨⟨k, hy⟩, ⟨q, by rw [hy, Int.mul_ediv_cancel_left _ hr_ne, hx]; ring⟩⟩,
    fun ⟨⟨k, hy⟩, ⟨q, hq⟩⟩ => ⟨q, k, by rw [hy, Int.mul_ediv_cancel_left _ hr_ne] at hq; linarith, hy⟩⟩
def mkZSqrt3ColumnLatticeClock (d : ZSqrt3) : ColumnLatticeClock :=
  if d = 0 then ⟨0, 0, 0⟩
  else let g := Int.gcd d.re d.sq3; let u := d.re / (g : ℤ); let v := d.sq3 / (g : ℤ)
       let q := (u * u - 3 * v * v).natAbs
       ⟨g, g * q, if q = 0 then 0 else g * ((u * Int.gcdA v (q : ℤ)) % (q : ℤ)).toNat⟩
private theorem zSqrt3_gcd_mul_unit_eq {p : ℕ} {unit : ZSqrt3} (hu : (zSqrt3Norm unit).natAbs = 1) :
    Int.gcd ((⟨(p : ℤ), 0⟩ : ZSqrt3) * unit).re ((⟨(p : ℤ), 0⟩ : ZSqrt3) * unit).sq3 = p := by
  set gu := Int.gcd unit.re unit.sq3
  rcases Int.gcd_dvd_left unit.re unit.sq3 with ⟨u', hu'⟩; change unit.re = (gu : ℤ) * u' at hu'
  rcases Int.gcd_dvd_right unit.re unit.sq3 with ⟨v', hv'⟩; change unit.sq3 = (gu : ℤ) * v' at hv'
  have hgu1 : gu = 1 := Nat.eq_one_of_dvd_one (dvd_trans ⟨gu, rfl⟩ (by
    have := congrArg Int.natAbs (show zSqrt3Norm unit = ((gu : ℤ) * gu) * (u' * u' - 3 * v' * v') by unfold zSqrt3Norm; rw [hu', hv']; ring)
    rw [hu, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this; exact ⟨_, this⟩))
  have hbez : unit.re * Int.gcdA unit.re unit.sq3 + unit.sq3 * Int.gcdB unit.re unit.sq3 = 1 := by
    have h := Int.gcd_eq_gcd_ab unit.re unit.sq3; change (gu : ℤ) = _ at h; rw [hgu1, Nat.cast_one] at h; exact h.symm
  set d : ZSqrt3 := ⟨(p : ℤ), 0⟩ * unit
  have hdr : d.re = (p : ℤ) * unit.re := by simp [d]
  have hds : d.sq3 = (p : ℤ) * unit.sq3 := by simp [d]
  refine Nat.dvd_antisymm (Int.ofNat_dvd.mp ?_) (Nat.dvd_gcd (by rw [hdr, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right p _)
    (by rw [hds, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right p _))
  rw [show (p : ℤ) = d.re * Int.gcdA unit.re unit.sq3 + d.sq3 * Int.gcdB unit.re unit.sq3 by rw [← mul_one (p : ℤ), ← hbez, hdr, hds]; ring]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left d.re d.sq3) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right d.re d.sq3) _)
theorem zSqrt3_columnLatticeClock_trichotomy {p : ℕ} (hp5 : 5 ≤ p) (hp : Nat.Prime p) :
    (∀ z : ZSqrt3, (zSqrt3Norm z).natAbs = p →
      (p % 12 = 1 ∨ p % 12 = 11) ∧ (mkZSqrt3ColumnLatticeClock z).row_step = 1 ∧
      (mkZSqrt3ColumnLatticeClock z).period = p ∧ (mkZSqrt3ColumnLatticeClock z).advance < p ∧
      z ∣ ⟨((mkZSqrt3ColumnLatticeClock z).period : ℤ), 0⟩ ∧
      z ∣ ⟨((mkZSqrt3ColumnLatticeClock z).advance : ℤ), 1⟩) ∧
    (p % 12 = 5 ∨ p % 12 = 7 → (¬ ∃ z : ZSqrt3, (zSqrt3Norm z).natAbs = p) ∧
      ∀ unit : ZSqrt3, (zSqrt3Norm unit).natAbs = 1 → mkZSqrt3ColumnLatticeClock (⟨(p : ℤ), 0⟩ * unit) = ⟨p, p, 0⟩) := by
  constructor
  · intro z hz; have hmod := (zSqrt3_mod12_split_sign_and_inert hp5 hp hz).1
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [zSqrt3Norm] at hz; exact hp.ne_zero hz.symm
    set g := Int.gcd z.re z.sq3
    rcases Int.gcd_dvd_left z.re z.sq3 with ⟨u', hu'⟩; change z.re = (g : ℤ) * u' at hu'
    rcases Int.gcd_dvd_right z.re z.sq3 with ⟨v', hv'⟩; change z.sq3 = (g : ℤ) * v' at hv'
    have hg_sq_dvd : g * g ∣ p := by
      have := congrArg Int.natAbs (show zSqrt3Norm z = ((g : ℤ) * g) * (u' * u' - 3 * v' * v') by unfold zSqrt3Norm; rw [hu', hv']; ring)
      rw [hz, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this; exact ⟨_, this⟩
    have hg1 : g = 1 := by
      by_contra hne1; have hge_p := (hp.eq_one_or_self_of_dvd g (dvd_trans ⟨g, rfl⟩ hg_sq_dvd)).resolve_left hne1
      rcases hg_sq_dvd with ⟨q0, hq0⟩
      have hsq : g * g ≤ p := by rw [hq0]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq0; exact hp.ne_zero hq0)
      rw [hge_p] at hsq; nlinarith [hp.two_le]
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    set sZ := (z.re * Int.gcdA z.sq3 (p : ℤ)) % (p : ℤ)
    have hs_cast : (sZ.toNat : ℤ) = sZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpZ_pos))
    have hclk : mkZSqrt3ColumnLatticeClock z = ⟨1, p, sZ.toNat⟩ := by
      have hg1' : Int.gcd z.re z.sq3 = 1 := hg1
      unfold mkZSqrt3ColumnLatticeClock; simp only [hz_ne, ↓reduceIte, hg1', Nat.cast_one, Int.ediv_one,
        show (z.re * z.re - 3 * z.sq3 * z.sq3).natAbs = p from hz, hp.ne_zero, one_mul]; rfl
    have hp_dvd_norm : (p : ℤ) ∣ zSqrt3Norm z := by
      rcases Int.natAbs_eq (zSqrt3Norm z) with hpos | hneg <;> [exact ⟨1, by rw [hpos, hz, mul_one]⟩; exact ⟨-1, by rw [hneg, hz]; ring⟩]
    have hbez0 : z.re * Int.gcdA z.re z.sq3 + z.sq3 * Int.gcdB z.re z.sq3 = 1 := by
      have h := Int.gcd_eq_gcd_ab z.re z.sq3; change (g : ℤ) = _ at h; rw [hg1, Nat.cast_one] at h; exact h.symm
    have hcop_zp : Int.gcd z.sq3 (p : ℤ) = 1 := by
      set gz := Int.gcd z.sq3 (p : ℤ)
      rcases Int.gcd_dvd_left z.sq3 (p : ℤ) with ⟨k1, hk1⟩; change z.sq3 = (gz : ℤ) * k1 at hk1
      rcases dvd_trans (Int.gcd_dvd_right z.sq3 (p : ℤ)) hp_dvd_norm with ⟨k2, hk2⟩; change zSqrt3Norm z = (gz : ℤ) * k2 at hk2
      rcases (⟨k2 + 3 * z.sq3 * k1, by unfold zSqrt3Norm at hk2; rw [show z.re * z.re = (z.re * z.re - 3 * z.sq3 * z.sq3) + 3 * z.sq3 * z.sq3 by ring, hk2, show 3 * z.sq3 * z.sq3 = 3 * z.sq3 * (↑gz * k1) by rw [← hk1]]; ring⟩ : (gz : ℤ) ∣ z.re * z.re) with ⟨k3, hk3⟩
      set A0 := Int.gcdA z.re z.sq3; set B0 := Int.gcdB z.re z.sq3
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp ⟨k3 * (A0 * A0) + k1 * (2 * z.re * A0 * B0 + z.sq3 * B0 * B0), by
        rw [Nat.cast_one, show (1 : ℤ) = (z.re * A0 + z.sq3 * B0) * (z.re * A0 + z.sq3 * B0) by rw [hbez0]; norm_num,
          show (z.re * A0 + z.sq3 * B0) * (z.re * A0 + z.sq3 * B0) = (z.re * z.re) * (A0 * A0) + z.sq3 * (2 * z.re * A0 * B0 + z.sq3 * B0 * B0) by ring, hk3, hk1]; ring⟩)
    have hbez_zp : z.sq3 * Int.gcdA z.sq3 (p : ℤ) + (p : ℤ) * Int.gcdB z.sq3 (p : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab z.sq3 (p : ℤ); rw [hcop_zp, Nat.cast_one] at h; exact h.symm
    have hdiv_s : (p : ℤ) ∣ z.re - sZ * z.sq3 := ⟨z.re * Int.gcdB z.sq3 (p : ℤ) + ((z.re * Int.gcdA z.sq3 (p : ℤ)) / (p : ℤ)) * z.sq3, by
      have hdm := Int.mul_ediv_add_emod (z.re * Int.gcdA z.sq3 (p : ℤ)) (p : ℤ)
      have hrem : z.re * Int.gcdA z.sq3 (p : ℤ) - sZ = (p : ℤ) * ((z.re * Int.gcdA z.sq3 (p : ℤ)) / (p : ℤ)) := by linarith
      conv_lhs => rw [← mul_one z.re, ← hbez_zp]
      rw [show z.re * (z.sq3 * Int.gcdA z.sq3 (p : ℤ) + (p : ℤ) * Int.gcdB z.sq3 (p : ℤ)) - sZ * z.sq3 =
        (z.re * Int.gcdA z.sq3 (p : ℤ) - sZ) * z.sq3 + (p : ℤ) * (z.re * Int.gcdB z.sq3 (p : ℤ)) by ring, hrem]; ring⟩
    have hdiv_us : (p : ℤ) ∣ z.re * sZ - 3 * z.sq3 := by
      rcases hdiv_s with ⟨b0, hb0⟩; rcases hp_dvd_norm with ⟨kn, hkn⟩; unfold zSqrt3Norm at hkn
      have hku : z.re * (z.re * sZ - 3 * z.sq3) = (p : ℤ) * (kn * sZ - 3 * z.sq3 * b0) := by
        rw [show z.re * (z.re * sZ - 3 * z.sq3) = sZ * (z.re * z.re - 3 * z.sq3 * z.sq3) - 3 * z.sq3 * (z.re - sZ * z.sq3) by ring, hkn, hb0]; ring
      have hkv : z.sq3 * (z.re * sZ - 3 * z.sq3) = (p : ℤ) * (kn - z.re * b0) := by
        rw [show z.sq3 * (z.re * sZ - 3 * z.sq3) = (z.re * z.re - 3 * z.sq3 * z.sq3) - z.re * (z.re - sZ * z.sq3) by ring, hkn, hb0]; ring
      exact ⟨Int.gcdA z.re z.sq3 * (kn * sZ - 3 * z.sq3 * b0) + Int.gcdB z.re z.sq3 * (kn - z.re * b0), by
        rw [← one_mul (z.re * sZ - 3 * z.sq3), ← hbez0, show (z.re * Int.gcdA z.re z.sq3 + z.sq3 * Int.gcdB z.re z.sq3) * (z.re * sZ - 3 * z.sq3) =
          Int.gcdA z.re z.sq3 * (z.re * (z.re * sZ - 3 * z.sq3)) + Int.gcdB z.re z.sq3 * (z.sq3 * (z.re * sZ - 3 * z.sq3)) by ring, hku, hkv]; ring⟩
    have hz_per : z ∣ ⟨(p : ℤ), 0⟩ := by
      rcases Int.natAbs_eq (zSqrt3Norm z) with hpos | hneg <;>
        [exact ⟨zSqrt3Conj z, by rw [zSqrt3_mul_conj, hpos, hz]⟩; exact ⟨-zSqrt3Conj z, by rw [mul_neg, zSqrt3_mul_conj, hneg, hz]; ext <;> simp⟩]
    have hz_hit : z ∣ ⟨(sZ.toNat : ℤ), 1⟩ := by
      rcases hdiv_us with ⟨a0, ha0⟩; rcases hdiv_s with ⟨b0, hb0⟩
      have hhit : ∀ {s : ℤ}, s * s = 1 → z.re * z.re - 3 * z.sq3 * z.sq3 = s * (p : ℤ) → z ∣ ⟨(sZ.toNat : ℤ), 1⟩ := fun {s} hs2 hnp =>
        ⟨⟨s * a0, s * b0⟩, ZSqrt3.ext (by simp only [zsqrt3_mul_re, hs_cast]; exact Int.eq_of_mul_eq_mul_left (ne_of_gt hpZ_pos) (by
          rw [show (p : ℤ) * sZ = s * (s * (p : ℤ)) * sZ by rw [← mul_assoc, hs2, one_mul], ← hnp,
            show s * (z.re * z.re - 3 * z.sq3 * z.sq3) * sZ = s * (z.re * (z.re * sZ - 3 * z.sq3) + 3 * z.sq3 * (z.re - sZ * z.sq3)) by ring, ha0, hb0]; ring))
          (by simp only [zsqrt3_mul_sq3]; exact Int.eq_of_mul_eq_mul_left (ne_of_gt hpZ_pos) (by
            rw [show (p : ℤ) * 1 = s * (s * (p : ℤ)) by rw [← mul_assoc, hs2, one_mul, mul_one], ← hnp,
              show s * (z.re * z.re - 3 * z.sq3 * z.sq3) = s * (z.re * (z.re - sZ * z.sq3) + z.sq3 * (z.re * sZ - 3 * z.sq3)) by ring, ha0, hb0]; ring))⟩
      rcases Int.natAbs_eq (zSqrt3Norm z) with hpos | hneg <;>
        [exact hhit (s := 1) rfl (by change zSqrt3Norm z = 1 * ↑p; rw [hpos, hz, one_mul]); exact hhit (s := -1) rfl (by change zSqrt3Norm z = -1 * ↑p; rw [hneg, hz]; ring)]
    rw [hclk]; exact ⟨hmod, rfl, rfl, Nat.cast_lt.mp (by rw [hs_cast]; exact Int.emod_lt_of_pos _ hpZ_pos), hz_per, hz_hit⟩
  · intro h57; refine ⟨zSqrt3_r5_r7_inert hp5 hp h57, fun unit hu => ?_⟩
    set d : ZSqrt3 := ⟨(p : ℤ), 0⟩ * unit; have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hd_ne : d ≠ 0 := fun h0 => by
      have hnz := congrArg zSqrt3Norm h0
      rw [zSqrt3Norm_mul, show zSqrt3Norm ⟨(p : ℤ), 0⟩ = (p : ℤ) * (p : ℤ) by simp [zSqrt3Norm], show zSqrt3Norm 0 = 0 by simp [zSqrt3Norm]] at hnz
      have hu0 := (mul_eq_zero.mp hnz).resolve_left (mul_ne_zero hpZ_ne hpZ_ne); rw [hu0] at hu; norm_num at hu
    have hu_div : d.re / (p : ℤ) = unit.re := by simp [d]; rw [mul_comm, Int.mul_ediv_cancel _ hpZ_ne]
    have hv_div : d.sq3 / (p : ℤ) = unit.sq3 := by simp [d]; rw [mul_comm, Int.mul_ediv_cancel _ hpZ_ne]
    have hgcd_d : Int.gcd d.re d.sq3 = p := zSqrt3_gcd_mul_unit_eq hu
    unfold mkZSqrt3ColumnLatticeClock
    simp only [hd_ne, ↓reduceIte, hgcd_d, hu_div, hv_div, show (unit.re * unit.re - 3 * unit.sq3 * unit.sq3).natAbs = 1 from hu, Nat.one_ne_zero, mul_one, Nat.cast_one, Int.emod_one]; rfl
theorem zSqrt3_r1_r11_norm_witnesses : zSqrt3Norm ⟨4, 1⟩ = 13 ∧ zSqrt3Norm ⟨1, 2⟩ = -11 :=
  ⟨by norm_num [zSqrt3Norm], by norm_num [zSqrt3Norm]⟩
-- SECTION 3: LIFTED EXPONENT MAPS, FULL MOD-12 CONSERVATION & `R8.2-GUARD-MOD12`
inductive QuadBiquadRing where | gaussZ | eisenZ | sqrt3Z | cyclo12Z deriving DecidableEq, Repr
def ringSplitCount (R : QuadBiquadRing) (p : ℕ) : ℕ :=
  match R with
  | .gaussZ => if p = 2 then 1 else if p % 4 = 1 then 2 else 1
  | .eisenZ => if p = 3 then 1 else if p % 3 = 1 then 2 else 1
  | .sqrt3Z => if p = 2 ∨ p = 3 then 1 else if p % 12 = 1 ∨ p % 12 = 11 then 2 else 1
  | .cyclo12Z => if p = 2 ∨ p = 3 then 1 else if p % 12 = 1 then 4 else 2
def ringRamifIndex (R : QuadBiquadRing) (p : ℕ) : ℕ :=
  match R with | .gaussZ => if p = 2 then 2 else 1 | .eisenZ => if p = 3 then 2 else 1 | .sqrt3Z => if p = 2 ∨ p = 3 then 2 else 1 | .cyclo12Z => if p = 2 ∨ p = 3 then 2 else 1
def liftedBigOmega (R : QuadBiquadRing) (n : ℕ) : ℕ := ∑ p ∈ primeSupportFinset n, ringSplitCount R p * ringRamifIndex R p * eDepthExec n p
def omegaGauss (n : ℕ) : ℕ := liftedBigOmega .gaussZ n
def omegaEisen (n : ℕ) : ℕ := liftedBigOmega .eisenZ n
def omegaZSqrt3 (n : ℕ) : ℕ := liftedBigOmega .sqrt3Z n
def omegaCyclo12 (n : ℕ) : ℕ := liftedBigOmega .cyclo12Z n
def liftedRSC5Of (R : QuadBiquadRing) (n : ℕ) : IndexedRSC5Tuple :=
  let S := primeSupportFinset n
  let k := ∑ p ∈ S, ringSplitCount R p * linExp (ringRamifIndex R p * eDepthExec n p)
  let j := ∑ p ∈ S, ringSplitCount R p * sqInd (ringRamifIndex R p * eDepthExec n p)
  let ell := ∑ p ∈ S, ringSplitCount R p * cbExp (ringRamifIndex R p * eDepthExec n p)
  let s := ∑ p ∈ S, ringSplitCount R p * sharedInd (ringRamifIndex R p * eDepthExec n p)
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := ∑ p ∈ S, ringSplitCount R p * sqExp (ringRamifIndex R p * eDepthExec n p) }
private theorem sharedInd_le_sqInd (e : ℕ) : sharedInd e ≤ sqInd e := by
  unfold sharedInd; simpa using Nat.mul_le_mul_left (sqInd e) (local_primeEx_reconstruct_and_exclusivity e).2.2.1
private theorem sharedInd_le_cbExp (e : ℕ) : sharedInd e ≤ cbExp e := by
  unfold sharedInd sqInd Topologies.Domains.NaturalNumbers.natMin; simpa using Nat.mul_le_mul_right (cbExp e) (Nat.sub_le 1 (1 - sqExp e))
theorem liftedRSC5_omega_conservation (R : QuadBiquadRing) (n : ℕ) :
    let I := liftedRSC5Of R n; I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.k + 2 * I.B + 3 * I.ell = liftedBigOmega R n := by
  dsimp only [liftedRSC5Of, liftedBigOmega]
  refine ⟨Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (sharedInd_le_sqInd _), Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (sharedInd_le_cbExp _), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hloc := (local_primeEx_reconstruct_and_exclusivity (ringRamifIndex R p * eDepthExec n p)).1
  rw [show ringSplitCount R p * linExp (ringRamifIndex R p * eDepthExec n p) + 2 * (ringSplitCount R p * sqExp (ringRamifIndex R p * eDepthExec n p)) +
    3 * (ringSplitCount R p * cbExp (ringRamifIndex R p * eDepthExec n p)) = ringSplitCount R p * (linExp (ringRamifIndex R p * eDepthExec n p) +
    2 * sqExp (ringRamifIndex R p * eDepthExec n p) + 3 * cbExp (ringRamifIndex R p * eDepthExec n p)) by ring, hloc]; ring
private theorem local_mod12_omega_balance {p : ℕ} (hp : Nat.Prime p) :
    ringSplitCount .gaussZ p * ringRamifIndex .gaussZ p + ringSplitCount .eisenZ p * ringRamifIndex .eisenZ p +
    ringSplitCount .sqrt3Z p * ringRamifIndex .sqrt3Z p =
      2 + (if p = 2 then 1 else 0) + (if p = 3 then 1 else 0) + ringSplitCount .cyclo12Z p * ringRamifIndex .cyclo12Z p := by
  by_cases h2 : p = 2; · subst h2; norm_num [ringSplitCount, ringRamifIndex]
  by_cases h3 : p = 3; · subst h3; norm_num [ringSplitCount, ringRamifIndex]
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp (prime_ge_five_of_ne23 hp h2 h3)
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
  obtain ⟨hm4, hm3⟩ := mod4_mod3_from_mod12 p
  rcases hrails with h | h | h | h <;> simp [ringSplitCount, ringRamifIndex, h2, h3, hm4, hm3, h]
private theorem sum_filter_eq_eDepth (n q : ℕ) (hq : Nat.Prime q) :
    (∑ p ∈ primeSupportFinset n, (if p = q then eDepthExec n p else 0)) = eDepthExec n q := by
  unfold primeSupportFinset
  cases n with
  | zero => have hemp : primeDivisorSupport 0 = ∅ := by ext p; simp [primeDivisorSupport]
            rw [hemp, Finset.sum_empty]; rfl
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    by_cases hd : q ∣ m + 1
    · rw [← Finset.add_sum_erase _ _ ((mem_primeDivisorSupport_iff hn1).mpr ⟨hq, hd⟩), Finset.sum_eq_zero fun p hp => by simp only [(Finset.mem_erase.mp hp).1, ↓reduceIte]]
      simp
    · have hed0 : eDepthExec (m + 1) q = 0 := by obtain ⟨hdq, _⟩ := eDepthExec_spec hn1 hq.two_le; by_contra hne; exact hd (dvd_trans (dvd_pow_self q hne) hdq)
      rw [hed0]; exact Finset.sum_eq_zero fun p hp => if hpq : p = q then by subst hpq; simp [hed0] else by simp [hpq]
theorem full_mod12_omega_conservation (n : ℕ) :
    omegaCyclo12 n ≤ omegaGauss n + omegaEisen n + omegaZSqrt3 n ∧
    omegaGauss n + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + eDepthExec n 2 + eDepthExec n 3 + omegaCyclo12 n ∧
    (omegaGauss n : ℤ) + omegaEisen n + omegaZSqrt3 n - omegaCyclo12 n = 2 * bigOmega5UP n + eDepthExec n 2 + eDepthExec n 3 := by
  have hmain : omegaGauss n + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + eDepthExec n 2 + eDepthExec n 3 + omegaCyclo12 n := by
    cases n with
    | zero =>
      have hemp : primeDivisorSupport 0 = ∅ := by ext p; simp [primeDivisorSupport]
      unfold omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12 liftedBigOmega primeSupportFinset bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      change (∑ p ∈ primeDivisorSupport 0, _) + (∑ p ∈ primeDivisorSupport 0, _) + (∑ p ∈ primeDivisorSupport 0, _) = _
      rw [hemp, show eDepthExec 0 2 = 0 from rfl, show eDepthExec 0 3 = 0 from rfl]; simp
    | succ m =>
      have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
      unfold omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12 liftedBigOmega primeSupportFinset bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      change (∑ p ∈ primeDivisorSupport (m + 1), _) + (∑ p ∈ primeDivisorSupport (m + 1), _) + (∑ p ∈ primeDivisorSupport (m + 1), _) = _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← sum_filter_eq_eDepth (m + 1) 2 (by norm_num), ← sum_filter_eq_eDepth (m + 1) 3 (by norm_num)]
      unfold primeSupportFinset; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hloc := local_mod12_omega_balance ((mem_primeDivisorSupport_iff hn1).mp hp).1
      rw [show ringSplitCount .gaussZ p * ringRamifIndex .gaussZ p * eDepthExec (m + 1) p +
        ringSplitCount .eisenZ p * ringRamifIndex .eisenZ p * eDepthExec (m + 1) p +
        ringSplitCount .sqrt3Z p * ringRamifIndex .sqrt3Z p * eDepthExec (m + 1) p =
        (ringSplitCount .gaussZ p * ringRamifIndex .gaussZ p + ringSplitCount .eisenZ p * ringRamifIndex .eisenZ p +
          ringSplitCount .sqrt3Z p * ringRamifIndex .sqrt3Z p) * eDepthExec (m + 1) p by ring, hloc]; split_ifs <;> ring
  have hmainZ : (omegaGauss n : ℤ) + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + eDepthExec n 2 + eDepthExec n 3 + omegaCyclo12 n := by exact_mod_cast hmain
  exact ⟨by rw [hmain]; exact Nat.le_add_left _ _, hmain, by linarith⟩
def chi3Int (x : ℤ) : ℤ := if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1
private theorem chi4_chi3_mul_compat (a b : ℕ) :
    chi4Int ((a * b : ℕ) : ℤ) * chi3Int ((a * b : ℕ) : ℤ) = (chi4Int (a : ℤ) * chi3Int (a : ℤ)) * (chi4Int (b : ℤ) * chi3Int (b : ℤ)) := by
  have hm4 : ∀ x : ℕ, x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := fun x => by
    have hlt := Nat.mod_lt x (by norm_num : 0 < 4); match hr : x % 4 with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl)) | _ + 4 => rw [hr] at hlt; linarith
  have hm3 : ∀ x : ℕ, x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := fun x => by
    have hlt := Nat.mod_lt x (by norm_num : 0 < 3); match hr : x % 3 with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | _ + 3 => rw [hr] at hlt; linarith
  have h4 : ∀ x y : ℕ, chi4Int ((x * y : ℕ) : ℤ) = chi4Int (x : ℤ) * chi4Int (y : ℤ) := fun x y => by
    unfold chi4Int
    have h2 : ∀ z : ℕ, z % 2 = (z % 4) % 2 := fun z => by conv_lhs => rw [← Nat.div_add_mod z 4, show 4 * (z / 4) + z % 4 = z % 4 + 2 * (2 * (z / 4)) by ring, Nat.add_mul_mod_self_left]
    rw [show ((x * y : ℕ) : ℤ) % 4 = (((x % 4) * (y % 4) % 4 : ℕ) : ℤ) from by exact_mod_cast Nat.mul_mod x y 4, show ((x * y : ℕ) : ℤ) % 2 = (((x % 2) * (y % 2) % 2 : ℕ) : ℤ) from by exact_mod_cast Nat.mul_mod x y 2,
      show ((x : ℤ) % 4) = (x % 4 : ℕ) from by exact_mod_cast rfl, show ((y : ℤ) % 4) = (y % 4 : ℕ) from by exact_mod_cast rfl, show ((x : ℤ) % 2) = (x % 2 : ℕ) from by exact_mod_cast rfl, show ((y : ℤ) % 2) = (y % 2 : ℕ) from by exact_mod_cast rfl, h2 x, h2 y]
    rcases hm4 x with hx | hx | hx | hx <;> rcases hm4 y with hy | hy | hy | hy <;> (simp only [hx, hy]; norm_num)
  have h3 : ∀ x y : ℕ, chi3Int ((x * y : ℕ) : ℤ) = chi3Int (x : ℤ) * chi3Int (y : ℤ) := fun x y => by
    unfold chi3Int; rw [show ((x * y : ℕ) : ℤ) % 3 = (((x % 3) * (y % 3) % 3 : ℕ) : ℤ) from by exact_mod_cast Nat.mul_mod x y 3, show ((x : ℤ) % 3) = (x % 3 : ℕ) from by exact_mod_cast rfl, show ((y : ℤ) % 3) = (y % 3 : ℕ) from by exact_mod_cast rfl]
    rcases hm3 x with hx | hx | hx <;> rcases hm3 y with hy | hy | hy <;> (simp only [hx, hy]; norm_num)
  rw [h4 a b, h3 a b]; ring
theorem r8_2_guard_mod12_chi12_parity_lock {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n 6) :
    (-1 : ℤ) ^ omegaZSqrt3 n = chi4Int (n : ℤ) * chi3Int (n : ℤ) := by
  induction n using Nat.strong_induction_on with | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm_gt1
    · have hemp : primeSupportFinset 1 = ∅ := by ext p; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff le_rfl]; exact ⟨fun ⟨hp, hd⟩ => absurd hd hp.not_dvd_one, fun h => False.elim (Finset.notMem_empty p h)⟩
      simp [omegaZSqrt3, liftedBigOmega, hemp, chi4Int, chi3Int]
    · set q := m.minFac; have hq : Nat.Prime q := Nat.minFac_prime (by linarith)
      obtain ⟨hqd, hqnot⟩ := eDepthExec_spec hn hq.two_le; set u := m / q ^ eDepthExec m q; have hmul : q ^ eDepthExec m q * u = m := Nat.mul_div_cancel' hqd
      have he_pos : 1 ≤ eDepthExec m q := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hqnot; exact hqnot (Nat.minFac_dvd m)
      have hpe2 : 2 ≤ q ^ eDepthExec m q := le_trans (by simp [hq.two_le]) (Nat.pow_le_pow_right hq.pos he_pos)
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
      have hsupp : primeSupportFinset m = insert q (primeSupportFinset u) := by
        ext p; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff hn, Finset.mem_insert, mem_primeDivisorSupport_iff hu1]
        exact ⟨fun ⟨hp, hpm⟩ => if hpq : p = q then Or.inl hpq else Or.inr ⟨hp, (hp.dvd_mul.mp (hmul.symm ▸ hpm)).resolve_left fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))⟩,
          fun h => h.elim (fun h => h ▸ ⟨hq, Nat.minFac_dvd m⟩) fun ⟨hp, hpu⟩ => ⟨hp, dvd_trans hpu ⟨q ^ eDepthExec m q, by rw [mul_comm, hmul]⟩⟩⟩
      have hq_notin_u : q ∉ primeSupportFinset u := fun h => by
        have hdvd : q ^ eDepthExec m q * q ∣ q ^ eDepthExec m q * u := mul_dvd_mul_left _ ((mem_primeDivisorSupport_iff hu1).mp h).2
        rw [← pow_succ, hmul] at hdvd; exact hqnot hdvd
      have hom_eq : omegaZSqrt3 m = ringSplitCount .sqrt3Z q * ringRamifIndex .sqrt3Z q * eDepthExec m q + omegaZSqrt3 u := by
        unfold omegaZSqrt3 liftedBigOmega; rw [hsupp, Finset.sum_insert hq_notin_u]; congr 1
        refine Finset.sum_congr rfl fun p hpu => ?_; obtain ⟨hp, _⟩ := (mem_primeDivisorSupport_iff hu1).mp hpu
        have heq0 : eDepthExec (q ^ eDepthExec m q) p = 0 := by
          obtain ⟨hd, _⟩ := eDepthExec_spec (pow_pos hq.pos _) hp.two_le
          by_contra hpos; have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p hpos) hd)); exact hq_notin_u (hpq ▸ hpu)
        rw [show eDepthExec m p = eDepthExec (q ^ eDepthExec m q * u) p from congrArg (fun z => eDepthExec z p) hmul.symm, eDepthExec_mul (pow_pos hq.pos _) hu1 hp, heq0, zero_add]
      have hq_ne2 : q ≠ 2 := fun h2 => (by norm_num : ¬ 2 ∣ 1) (hcop ▸ Nat.dvd_gcd (h2 ▸ Nat.minFac_dvd m) (by norm_num))
      have hq_ne3 : q ≠ 3 := fun h3 => (by norm_num : ¬ 3 ∣ 1) (hcop ▸ Nat.dvd_gcd (h3 ▸ Nat.minFac_dvd m) (by norm_num))
      have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hq (prime_ge_five_of_ne23 hq hq_ne2 hq_ne3)
      unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
      obtain ⟨hm4, hm3⟩ := mod4_mod3_from_mod12 q
      have hpow_chi : ∀ e : ℕ, chi4Int ((q ^ e : ℕ) : ℤ) * chi3Int ((q ^ e : ℕ) : ℤ) = (chi4Int (q : ℤ) * chi3Int (q : ℤ)) ^ e :=
        fun e => by induction e with | zero => simp [chi4Int, chi3Int] | succ k ihk => rw [pow_succ', chi4_chi3_mul_compat, ihk, pow_succ']
      have hq_chi : (-1 : ℤ) ^ (ringSplitCount .sqrt3Z q * ringRamifIndex .sqrt3Z q * eDepthExec m q) = chi4Int ((q ^ eDepthExec m q : ℕ) : ℤ) * chi3Int ((q ^ eDepthExec m q : ℕ) : ℤ) := by
        rw [hpow_chi]
        have hq2m : (q : ℤ) % 2 = ((q % 12 : ℕ) : ℤ) % 2 := by exact_mod_cast (by conv_lhs => rw [← Nat.div_add_mod q 12, show 12 * (q / 12) + q % 12 = q % 12 + (6 * (q / 12)) * 2 by ring, Nat.add_mul_mod_self_right] : q % 2 = (q % 12) % 2)
        have hq4m : (q : ℤ) % 4 = ((q % 12 : ℕ) : ℤ) % 4 := by exact_mod_cast hm4
        have hq3m : (q : ℤ) % 3 = ((q % 12 : ℕ) : ℤ) % 3 := by exact_mod_cast hm3
        rcases hrails with h | h | h | h <;> [
          rw [show chi4Int (q : ℤ) * chi3Int (q : ℤ) = 1 from by simp [chi4Int, chi3Int, hq4m, hq2m, hq3m, h]];
          rw [show chi4Int (q : ℤ) * chi3Int (q : ℤ) = -1 from by simp [chi4Int, chi3Int, hq4m, hq2m, hq3m, h]];
          rw [show chi4Int (q : ℤ) * chi3Int (q : ℤ) = -1 from by simp [chi4Int, chi3Int, hq4m, hq2m, hq3m, h]];
          rw [show chi4Int (q : ℤ) * chi3Int (q : ℤ) = 1 from by simp [chi4Int, chi3Int, hq4m, hq2m, hq3m, h]]] <;>
          simp [ringSplitCount, ringRamifIndex, hq_ne2, hq_ne3, h, pow_mul]
      have hcop_u : Nat.Coprime u 6 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left u 6) ⟨q ^ eDepthExec m q, by rw [mul_comm, hmul]⟩) (Nat.gcd_dvd_right u 6))
      (conv_rhs => rw [← hmul, chi4_chi3_mul_compat])
      rw [hom_eq, pow_add, hq_chi, ih u (by nlinarith) hu1 hcop_u]
-- SECTION 4: CHANNEL INVARIANCE (EXACT 6 TRANSITIONS) & `Q1`/`S6` CROSSWALKS
def IsUnramifiedFor (R : QuadBiquadRing) (n : ℕ) : Prop :=
  match R with | .gaussZ => ¬ (2 ∣ n) | .eisenZ => ¬ (3 ∣ n) | .sqrt3Z => ¬ (2 ∣ n) ∧ ¬ (3 ∣ n) | .cyclo12Z => ¬ (2 ∣ n) ∧ ¬ (3 ∣ n)
def liftedSpeciesOf (R : QuadBiquadRing) (n : ℕ) : ExactSpecies14 := classify5Tuple (liftedRSC5Of R n)
def IsExactSixIntraChannelTransition (a b : ExactSpecies14) : Prop :=
  (a = .P_A ∧ b = .P_B) ∨ (a = .SQ_A ∧ b = .SQ_SQ) ∨ (a = .SQ_B ∧ b = .SQ_SQ) ∨
  (a = .C_A ∧ b = .C_C) ∨ (a = .SQ_A_C_A ∧ b = .C_C) ∨ (a = .SQ_B_C_A ∧ b = .C_C)
private theorem ringSplitCount_pos (R : QuadBiquadRing) (p : ℕ) : 1 ≤ ringSplitCount R p := by cases R <;> unfold ringSplitCount <;> split_ifs <;> norm_num
private theorem sum_mul_eq_zero_iff (S : Finset ℕ) (g f : ℕ → ℕ) (hg : ∀ p ∈ S, 1 ≤ g p) : (∑ p ∈ S, g p * f p = 0) ↔ (∑ p ∈ S, f p = 0) := by
  rw [Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]; exact forall₂_congr fun p hp => ⟨fun h => (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt (hg p hp)), fun h => by rw [h, mul_zero]⟩
theorem channel_invariance_exact_six_transitions {R : QuadBiquadRing} {n : ℕ}
    (hn : 1 ≤ n) (hunr : IsUnramifiedFor R n) :
    liftedSpeciesOf R n = exactSpeciesOf n ∨ IsExactSixIntraChannelTransition (exactSpeciesOf n) (liftedSpeciesOf R n) := by
  set S := primeSupportFinset n
  have hram : ∀ p ∈ S, ringRamifIndex R p = 1 := fun p hp => by
    have hd := ((mem_primeDivisorSupport_iff hn).mp hp).2
    cases R with
    | gaussZ => simp [ringRamifIndex, show p ≠ 2 from fun h => hunr (h ▸ hd)]
    | eisenZ => simp [ringRamifIndex, show p ≠ 3 from fun h => hunr (h ▸ hd)]
    | sqrt3Z => simp [ringRamifIndex, show p ≠ 2 from fun h => hunr.1 (h ▸ hd), show p ≠ 3 from fun h => hunr.2 (h ▸ hd)]
    | cyclo12Z => simp [ringRamifIndex, show p ≠ 2 from fun h => hunr.1 (h ▸ hd), show p ≠ 3 from fun h => hunr.2 (h ▸ hd)]
  have hsum_eq : ∀ f : ℕ → ℕ, (∑ p ∈ S, ringSplitCount R p * f (ringRamifIndex R p * eDepthExec n p)) = ∑ p ∈ S, ringSplitCount R p * f (eDepthExec n p) :=
    fun f => Finset.sum_congr rfl fun p hp => by rw [hram p hp, one_mul]
  set I := indexedRSC5Of n; set I' := liftedRSC5Of R n
  have hk_eq := hsum_eq linExp; have hj_eq := hsum_eq sqInd; have hell_eq := hsum_eq cbExp
  have hs_eq := hsum_eq sharedInd; have hB_eq := hsum_eq sqExp
  have hj0_eq : I.j0 = ∑ p ∈ S, (sqInd (eDepthExec n p) - sharedInd (eDepthExec n p)) :=
    (Nat.eq_sub_of_add_eq (by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (sharedInd_le_sqInd _))).symm
  have hj0'_eq : I'.j0 = ∑ p ∈ S, ringSplitCount R p * (sqInd (eDepthExec n p) - sharedInd (eDepthExec n p)) :=
    (Nat.eq_sub_of_add_eq (by rw [show primeSupportFinset n = S from rfl, hs_eq, ← Finset.sum_add_distrib, hj_eq]; exact Finset.sum_congr rfl fun p _ => by rw [← Nat.mul_add, Nat.sub_add_cancel (sharedInd_le_sqInd _)])).symm
  have hg : ∀ p ∈ S, 1 ≤ ringSplitCount R p := fun p _ => ringSplitCount_pos R p
  have hk0 : I'.k = 0 ↔ I.k = 0 := by change (∑ p ∈ S, _) = 0 ↔ _; rw [hk_eq]; exact sum_mul_eq_zero_iff S _ _ hg
  have hj0 : I'.j = 0 ↔ I.j = 0 := by change (∑ p ∈ S, _) = 0 ↔ _; rw [hj_eq]; exact sum_mul_eq_zero_iff S _ _ hg
  have hj00 : I'.j0 = 0 ↔ I.j0 = 0 := by rw [hj0'_eq, hj0_eq]; exact sum_mul_eq_zero_iff S _ _ hg
  have hell0 : I'.ell = 0 ↔ I.ell = 0 := by change (∑ p ∈ S, _) = 0 ↔ _; rw [hell_eq]; exact sum_mul_eq_zero_iff S _ _ hg
  have hk_le : I.k ≤ I'.k := (by change _ ≤ ∑ p ∈ S, _; rw [hk_eq]; exact Finset.sum_le_sum fun p hp => Nat.le_mul_of_pos_left _ (hg p hp))
  have hj_le : I.j ≤ I'.j := (by change _ ≤ ∑ p ∈ S, _; rw [hj_eq]; exact Finset.sum_le_sum fun p hp => Nat.le_mul_of_pos_left _ (hg p hp))
  have hell_le : I.ell ≤ I'.ell := (by change _ ≤ ∑ p ∈ S, _; rw [hell_eq]; exact Finset.sum_le_sum fun p hp => Nat.le_mul_of_pos_left _ (hg p hp))
  have hcons := indexedRSC5_omega_and_bigOmega_conservation hn; dsimp only at hcons
  have hcard_eq : I.k + I.j0 + I.ell = S.card := by rw [hcons.2.2.2.2.1]; rfl
  have h1p : ∀ f : ℕ → ℕ, (∑ p ∈ S, ringSplitCount R p * f (eDepthExec n p)) = 1 → (∑ p ∈ S, f (eDepthExec n p)) = 1 →
      ∀ p₀, S = {p₀} → ringSplitCount R p₀ = 1 := fun f h1 h0 p₀ hp₀ => by
    rw [hp₀, Finset.sum_singleton] at h0 h1; rwa [h0, mul_one] at h1
  unfold liftedSpeciesOf exactSpeciesOf; change classify5Tuple I' = classify5Tuple I ∨ IsExactSixIntraChannelTransition (classify5Tuple I) (classify5Tuple I')
  by_cases hU : I.k = 0 ∧ I.j = 0 ∧ I.ell = 0
  · left; unfold classify5Tuple; simp [hU.1, hU.2.1, hU.2.2, hk0.mpr hU.1, hj0.mpr hU.2.1, hell0.mpr hU.2.2]
  · by_cases hP : I.j = 0 ∧ I.ell = 0
    · obtain ⟨hj, hell⟩ := hP; have hk1 : 1 ≤ I.k := Nat.pos_of_ne_zero fun h => hU ⟨h, hj, hell⟩
      rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
      · rcases eq_or_lt_of_le (hk1.trans hk_le) with hk'_eq1 | hk'_gt1
        · left; unfold classify5Tuple; simp [← hk_eq1, ← hk'_eq1, hj, hell, hj0.mpr hj, hell0.mpr hell]
        · right; exact Or.inl ⟨by unfold classify5Tuple; simp [← hk_eq1, hj, hell], by unfold classify5Tuple; simp [hj0.mpr hj, hell0.mpr hell, beq_false_of_ne (by linarith : I'.k ≠ 0), beq_false_of_ne (by linarith : I'.k ≠ 1)]⟩
      · left; unfold classify5Tuple; simp [hj, hell, hj0.mpr hj, hell0.mpr hell, beq_false_of_ne (by linarith : I.k ≠ 0), beq_false_of_ne (by linarith : I.k ≠ 1), beq_false_of_ne (by linarith : I'.k ≠ 0), beq_false_of_ne (by linarith : I'.k ≠ 1)]
    · by_cases hQ : I.k = 0 ∧ I.ell = 0
      · obtain ⟨hk, hell⟩ := hQ; have hj1 : 1 ≤ I.j := Nat.pos_of_ne_zero fun h => hP ⟨h, hell⟩
        rcases eq_or_lt_of_le hj1 with hj_eq1 | hj_gt1
        · rcases eq_or_lt_of_le (hj1.trans hj_le) with hj'_eq1 | hj'_gt1
          · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (by rw [← hcard_eq, hk, hell, hcons.2.2.1, ← hj_eq1, Nat.eq_zero_of_le_zero (le_trans hcons.2.1 (le_of_eq hell))] : S.card = 1)
            have hg1 := h1p sqInd (by rw [← hj_eq]; exact hj'_eq1.symm) hj_eq1.symm p₀ hp₀
            have hBs : I'.B = I.B := by change (∑ p ∈ S, _) = _; rw [hB_eq, hp₀, Finset.sum_singleton, hg1, one_mul]; change _ = ∑ p ∈ S, sqExp (eDepthExec n p); rw [hp₀, Finset.sum_singleton]
            left; unfold classify5Tuple; simp [hk, ← hj_eq1, hell, hk0.mpr hk, ← hj'_eq1, hell0.mpr hell, hBs]
          · have hI'sq : classify5Tuple I' = .SQ_SQ := by unfold classify5Tuple; simp [hk0.mpr hk, hell0.mpr hell, beq_false_of_ne (by linarith : I'.j ≠ 0), beq_false_of_ne (by linarith : I'.j ≠ 1)]
            by_cases hB1 : I.B = 1
            · right; exact Or.inr (Or.inl ⟨by unfold classify5Tuple; simp [hk, ← hj_eq1, hell, hB1], hI'sq⟩)
            · right; exact Or.inr (Or.inr (Or.inl ⟨by unfold classify5Tuple; simp [hk, ← hj_eq1, hell, beq_false_of_ne hB1], hI'sq⟩))
        · left; unfold classify5Tuple; simp [hk, hell, hk0.mpr hk, hell0.mpr hell, beq_false_of_ne (by linarith : I.j ≠ 0), beq_false_of_ne (by linarith : I.j ≠ 1), beq_false_of_ne (by linarith : I'.j ≠ 0), beq_false_of_ne (by linarith : I'.j ≠ 1)]
      · by_cases hC : I.k = 0 ∧ I.j0 = 0
        · obtain ⟨hk, hj0_0⟩ := hC; have hell1 : 1 ≤ I.ell := Nat.pos_of_ne_zero fun h => hQ ⟨hk, h⟩
          rcases eq_or_lt_of_le hell1 with hell_eq1 | hell_gt1
          · rcases eq_or_lt_of_le (hell1.trans hell_le) with hell'_eq1 | hell'_gt1
            · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (by rw [← hcard_eq, hk, hj0_0, ← hell_eq1] : S.card = 1)
              have hg1 := h1p cbExp (by rw [← hell_eq]; exact hell'_eq1.symm) hell_eq1.symm p₀ hp₀
              have hss : I'.s = I.s := by change (∑ p ∈ S, _) = _; rw [hs_eq, hp₀, Finset.sum_singleton, hg1, one_mul]; change _ = ∑ p ∈ S, sharedInd (eDepthExec n p); rw [hp₀, Finset.sum_singleton]
              have hBs : I'.B = I.B := by change (∑ p ∈ S, _) = _; rw [hB_eq, hp₀, Finset.sum_singleton, hg1, one_mul]; change _ = ∑ p ∈ S, sqExp (eDepthExec n p); rw [hp₀, Finset.sum_singleton]
              left; unfold classify5Tuple; simp [hk, hj0_0, ← hell_eq1, hk0.mpr hk, hj00.mpr hj0_0, ← hell'_eq1, hss, hBs]
            · have hI'cc : classify5Tuple I' = .C_C := by unfold classify5Tuple; simp [hk0.mpr hk, hj00.mpr hj0_0, beq_false_of_ne (by linarith : I'.ell ≠ 0), beq_false_of_ne (by linarith : I'.ell ≠ 1)]
              by_cases hs0 : I.s = 0
              · right; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold classify5Tuple; simp [hk, hj0_0, ← hell_eq1, hs0], hI'cc⟩)))
              · by_cases hB1 : I.B = 1
                · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold classify5Tuple; simp [hk, hj0_0, ← hell_eq1, beq_false_of_ne hs0, hB1], hI'cc⟩))))
                · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold classify5Tuple; simp [hk, hj0_0, ← hell_eq1, beq_false_of_ne hs0, beq_false_of_ne hB1], hI'cc⟩))))
          · left; unfold classify5Tuple; simp [hk, hj0_0, hk0.mpr hk, hj00.mpr hj0_0, beq_false_of_ne (by linarith : I.ell ≠ 0), beq_false_of_ne (by linarith : I.ell ≠ 1), beq_false_of_ne (by linarith : I'.ell ≠ 0), beq_false_of_ne (by linarith : I'.ell ≠ 1)]
        · left; unfold classify5Tuple
          by_cases hell : I.ell = 0
          · have hk_ne : I.k ≠ 0 := fun hk => hQ ⟨hk, hell⟩; have hj_ne : I.j ≠ 0 := fun hj => hP ⟨hj, hell⟩; simp [hell, hell0.mpr hell, beq_false_of_ne hk_ne, beq_false_of_ne hj_ne, beq_false_of_ne (mt hk0.mp hk_ne), beq_false_of_ne (mt hj0.mp hj_ne)]
          · by_cases hj0_0 : I.j0 = 0
            · have hk_ne : I.k ≠ 0 := fun hk => hC ⟨hk, hj0_0⟩; simp [hj0_0, hj00.mpr hj0_0, beq_false_of_ne hell, beq_false_of_ne hk_ne, beq_false_of_ne (mt hell0.mp hell), beq_false_of_ne (mt hk0.mp hk_ne)]
            · by_cases hk : I.k = 0
              · simp [hk, hk0.mpr hk, beq_false_of_ne hell, beq_false_of_ne hj0_0, beq_false_of_ne (mt hell0.mp hell), beq_false_of_ne (mt hj00.mp hj0_0)]
              · simp [beq_false_of_ne hell, beq_false_of_ne hj0_0, beq_false_of_ne hk, beq_false_of_ne (mt hell0.mp hell), beq_false_of_ne (mt hj00.mp hj0_0), beq_false_of_ne (mt hk0.mp hk)]
theorem cyclo12_coprime6_primes_PA_to_PB {p : ℕ} (hp : Nat.Prime p) (h2 : ¬ (2 ∣ p)) (h3 : ¬ (3 ∣ p)) :
    exactSpeciesOf p = .P_A ∧ liftedSpeciesOf .cyclo12Z p = .P_B := by
  have hsupp : primeSupportFinset p = {p} := by
    ext q; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd, fun h => by subst h; exact ⟨hp, dvd_refl q⟩⟩
  have hed : eDepthExec p p = 1 := by
    obtain ⟨hd, hnot⟩ := eDepthExec_spec hp.pos hp.two_le; apply le_antisymm
    · by_contra hgt; have := Nat.le_of_dvd hp.pos (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd); nlinarith [hp.two_le]
    · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (dvd_refl p)
  have h23 : ¬ (p = 2 ∨ p = 3) := fun h => h.elim (fun he => h2 ⟨1, by rw [he]⟩) (fun he => h3 ⟨1, by rw [he]⟩)
  have hram : ringRamifIndex .cyclo12Z p = 1 := by simp [ringRamifIndex, h23]
  have hsp2 : 2 ≤ ringSplitCount .cyclo12Z p := by unfold ringSplitCount; simp only [h23, ↓reduceIte]; split_ifs <;> norm_num
  have h1 : linExp 1 = 1 ∧ sqInd 1 = 0 ∧ cbExp 1 = 0 ∧ sharedInd 1 = 0 ∧ sqExp 1 = 0 := by
    norm_num [linExp, sqInd, cbExp, sharedInd, sqExp, Topologies.Domains.NaturalNumbers.natMin]
  constructor
  · unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hsupp]; simp [hed, h1]
  · unfold liftedSpeciesOf classify5Tuple liftedRSC5Of; rw [hsupp]; simp [hed, hram, h1, beq_false_of_ne (by linarith : ringSplitCount .cyclo12Z p ≠ 0), beq_false_of_ne (by linarith : ringSplitCount .cyclo12Z p ≠ 1)]
def omega1Mod4 (n : ℕ) : ℕ := ∑ p ∈ (primeSupportFinset n).filter (fun q => q % 4 == 1), eDepthExec n p
def omega1Mod3 (n : ℕ) : ℕ := ∑ p ∈ (primeSupportFinset n).filter (fun q => q % 3 == 1), eDepthExec n p
def q1GaugeRotor (n : ℕ) : GaussInt := (-gaussI) ^ omega1Mod4 n
def s6GaugeRotor (n : ℕ) : EisenInt := (-eisenOmega) ^ omega1Mod3 n
theorem q1_s6_gauge_crosswalk (n : ℕ) :
    gaussNormSq (q1GaugeRotor n) = 1 ∧ (q1GaugeRotor n) ^ 4 = 1 ∧ (q1GaugeRotor n) ^ 12 = 1 ∧
    (-eisenOmega) ^ 3 = (-1 : EisenInt) ∧ (-eisenOmega) ^ 6 = (1 : EisenInt) ∧ (s6GaugeRotor n) ^ 6 = 1 ∧ (s6GaugeRotor n) ^ 12 = 1 ∧
    (∀ a b : GaussInt, 0 < a.re ∧ 0 ≤ a.im → 0 < b.re ∧ 0 ≤ b.im →
      (0 < (a * b).re ∧ 0 ≤ (a * b).im) ∨ (0 < ((-gaussI) * (a * b)).re ∧ 0 ≤ ((-gaussI) * (a * b)).im)) ∧
    (∀ a b : EisenInt, eisenInPrimaryS6 a → eisenInPrimaryS6 b →
      eisenInPrimaryS6 (a * b) ∨ eisenInPrimaryS6 ((-eisenOmega) * (a * b))) := by
  have hgi4 : (-gaussI) ^ 4 = 1 := by rw [show (-gaussI) ^ 4 = gaussI ^ 4 by ring, gaussI_pow_four]
  have h2 : eisenOmega ^ 2 = -eisenOmega - 1 := by rw [show eisenOmega ^ 2 = (eisenOmega ^ 2 + eisenOmega + 1) - eisenOmega - 1 by ring, eisenOmega_minpoly]; ring
  have heo3 : (-eisenOmega) ^ 3 = (-1 : EisenInt) := by rw [show (-eisenOmega) ^ 3 = -(eisenOmega ^ 2 * eisenOmega) by ring, h2, show -((-eisenOmega - 1) * eisenOmega) = eisenOmega ^ 2 + eisenOmega by ring, h2]; ring
  have heo6 : (-eisenOmega) ^ 6 = (1 : EisenInt) := by rw [show (-eisenOmega) ^ 6 = ((-eisenOmega) ^ 3) ^ 2 by ring, heo3]; ring
  have hgn : ∀ k : ℕ, gaussNormSq ((-gaussI) ^ k) = 1 := fun k => by induction k with | zero => simp [gaussNormSq] | succ k ih => rw [pow_succ', gaussNormSq_mul, ih]; simp [gaussNormSq, gaussI]
  refine ⟨hgn _, by unfold q1GaugeRotor; rw [← pow_mul, mul_comm, pow_mul, hgi4, one_pow],
    by unfold q1GaugeRotor; rw [← pow_mul, mul_comm, pow_mul, show (-gaussI) ^ 12 = ((-gaussI) ^ 4) ^ 3 by ring, hgi4, one_pow, one_pow],
    heo3, heo6, by unfold s6GaugeRotor; rw [← pow_mul, mul_comm, pow_mul, heo6, one_pow],
    by unfold s6GaugeRotor; rw [← pow_mul, mul_comm, pow_mul, show (-eisenOmega) ^ 12 = ((-eisenOmega) ^ 6) ^ 2 by ring, heo6, one_pow, one_pow], ?_, ?_⟩
  · intro a b ha hb; by_cases hre : 0 < (a * b).re
    · exact Or.inl ⟨hre, add_nonneg (mul_nonneg ha.1.le hb.2) (mul_nonneg ha.2 hb.1.le)⟩
    · have him : 0 < (a * b).im := by
        simp only [gauss_mul_im]; rcases eq_or_lt_of_le ha.2 with ha0 | ha_pos
        · rcases eq_or_lt_of_le hb.2 with hb0 | hb_pos
          · exfalso; apply hre; simp only [gauss_mul_re, ← ha0, ← hb0, mul_zero, sub_zero]; exact mul_pos ha.1 hb.1
          · rw [← ha0, zero_mul, add_zero]; exact mul_pos ha.1 hb_pos
        · nlinarith [ha.1, hb.1, ha_pos, hb.2]
      exact Or.inr ⟨by simp [gaussI]; exact him, by have hle : (a * b).re ≤ 0 := not_lt.mp hre; simp only [gauss_mul_re, gauss_mul_im, gaussI, gauss_neg_re, gauss_neg_im] at hle ⊢; linarith⟩
  · intro a b ha hb
    have hre_pos : 0 < (a * b).re := by simp only [eisen_mul_re]; nlinarith [ha.1, ha.2, hb.1, hb.2]
    have hom_nn : 0 ≤ (a * b).om := by
      simp only [eisen_mul_om]; rw [show a.re * b.om + a.om * b.re - a.om * b.om = a.re * b.om + a.om * (b.re - b.om) by ring]
      exact add_nonneg (mul_nonneg (by linarith [ha.1, ha.2]) hb.2) (mul_nonneg ha.2 (by linarith [hb.1]))
    by_cases hwedge : (a * b).om < (a * b).re
    · exact Or.inl ⟨hwedge, hom_nn⟩
    · right; have hle : (a * b).re ≤ (a * b).om := not_lt.mp hwedge
      have hr : ((-eisenOmega) * (a * b)).re = (a * b).om := by simp [eisenOmega]
      have ho : ((-eisenOmega) * (a * b)).om = (a * b).om - (a * b).re := by simp [eisenOmega]
      exact ⟨by rw [hr, ho]; linarith, by rw [ho]; linarith⟩
-- SECTION 5: DENOMINATOR-FREE `sHat`/`tHat` SQUIER CONE & MOD-12 `R1`/`R5` SPLIT
theorem squier_cone_sHat_gauss_bridge (a b : ℤ) :
    let z : GaussInt := ⟨b, a⟩
    gaussNormSq z = 2 * tHat b - sHat a b + a - b ∧ (z ^ 2).re = sHat a b - (a + b) ∧ 2 * (z ^ 2).im = sHat (b - a) (b + a) - 2 * b ∧
    4 * (sHat a b - (a + b)) ^ 2 - (sHat (b - a) (b + a) - 2 * b) ^ 2 = 4 * (b ^ 4 + a ^ 4 - 6 * a ^ 2 * b ^ 2) ∧
    (4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
    (((z ^ 2).re) ^ 2 > ((z ^ 2).im) ^ 2 ↔ b ^ 4 + a ^ 4 > 6 * a ^ 2 * b ^ 2) := by
  have h1 : gaussNormSq ⟨b, a⟩ = 2 * tHat b - sHat a b + a - b := by rw [two_mul_tHat_sub_sHat]; unfold gaussNormSq; ring
  have h2 : ((⟨b, a⟩ : GaussInt) ^ 2).re = sHat a b - (a + b) := by rw [sHat_sub_add, sq]; simp
  have h3 : 2 * ((⟨b, a⟩ : GaussInt) ^ 2).im = sHat (b - a) (b + a) - 2 * b := by rw [← four_mul_eq_sHat_sub, sq]; simp; ring
  have h4 : 4 * (sHat a b - (a + b)) ^ 2 - (sHat (b - a) (b + a) - 2 * b) ^ 2 = 4 * (b ^ 4 + a ^ 4 - 6 * a ^ 2 * b ^ 2) := by rw [sHat_sub_add, ← four_mul_eq_sHat_sub]; ring
  have him : 4 * (((⟨b, a⟩ : GaussInt) ^ 2).im) ^ 2 = (sHat (b - a) (b + a) - 2 * b) ^ 2 := by rw [← h3]; ring
  exact ⟨h1, h2, h3, h4, ⟨fun h => by linarith [h4], fun h => by linarith [h4]⟩, ⟨fun h => by rw [h2] at h; linarith [h4, him], fun h => by rw [h2]; linarith [h4, him]⟩⟩
theorem squier_mod12_r1_vs_r5_split {p : ℕ} {a b : ℤ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hsum : (p : ℤ) = a ^ 2 + b ^ 2) :
    p % 4 = 1 ∧ (p % 12 = 1 ↔ ((3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b)) ∧ (p % 12 = 5 ↔ (¬ ((3 : ℤ) ∣ a) ∧ ¬ ((3 : ℤ) ∣ b))) := by
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp hp5
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
  obtain ⟨hm4, hm3⟩ := mod4_mod3_from_mod12 p
  have ha4 := Int.mul_ediv_add_emod (a * a) 4; have hb4 := Int.mul_ediv_add_emod (b * b) 4
  have hpZ4 : (p : ℤ) % 4 = ((a * a) % 4 + (b * b) % 4) % 4 := by rw [hsum, show a ^ 2 + b ^ 2 = ((a * a) % 4 + (b * b) % 4) + ((a * a) / 4 + (b * b) / 4) * 4 by linarith, Int.add_mul_emod_self_right]
  have hp4_ne3 : p % 4 ≠ 3 := fun h3 => by rw [show (p : ℤ) % 4 = 3 from by exact_mod_cast h3] at hpZ4; rcases sq_mod4_cases a with ha | ha <;> rcases sq_mod4_cases b with hb | hb <;> rw [ha, hb] at hpZ4 <;> norm_num at hpZ4
  have hp15 : p % 12 = 1 ∨ p % 12 = 5 := by rcases hrails with h | h | h | h <;> [exact Or.inl h; exact Or.inr h; exact absurd (by rw [hm4, h]) hp4_ne3; exact absurd (by rw [hm4, h]) hp4_ne3]
  have hnd3 : (p : ℤ) % 3 ≠ 0 := fun h0 => by have := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by exact_mod_cast h0))).resolve_left (by norm_num); linarith
  have ha3 := Int.mul_ediv_add_emod (a * a) 3; have hb3 := Int.mul_ediv_add_emod (b * b) 3
  have hpZ3 : (p : ℤ) % 3 = ((a * a) % 3 + (b * b) % 3) % 3 := by rw [hsum, show a ^ 2 + b ^ 2 = ((a * a) % 3 + (b * b) % 3) + ((a * a) / 3 + (b * b) / 3) * 3 by linarith, Int.add_mul_emod_self_right]
  have hp3_cases : ((p : ℤ) % 3 = 1 ↔ ((3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b)) ∧ ((p : ℤ) % 3 = 2 ↔ (¬ ((3 : ℤ) ∣ a) ∧ ¬ ((3 : ℤ) ∣ b))) := by
    rcases sq_mod3_cases a with ⟨ha0, had⟩ | ⟨ha1, hand⟩ <;> rcases sq_mod3_cases b with ⟨hb0, hbd⟩ | ⟨hb1, hbnd⟩
    · exfalso; apply hnd3; rw [hpZ3, ha0, hb0]; norm_num
    · rw [hpZ3, ha0, hb1]; refine ⟨⟨fun _ => Or.inl had, fun _ => by norm_num⟩, ⟨fun h => by norm_num at h, fun h => absurd had h.1⟩⟩
    · rw [hpZ3, ha1, hb0]; refine ⟨⟨fun _ => Or.inr hbd, fun _ => by norm_num⟩, ⟨fun h => by norm_num at h, fun h => absurd hbd h.2⟩⟩
    · rw [hpZ3, ha1, hb1]; refine ⟨⟨fun h => by norm_num at h, fun h => False.elim (h.elim hand hbnd)⟩, ⟨fun _ => ⟨hand, hbnd⟩, fun _ => by norm_num⟩⟩
  have hm3Z : (p : ℤ) % 3 = (p % 3 : ℕ) := by exact_mod_cast rfl
  refine ⟨by rcases hp15 with h | h <;> rw [hm4, h], ⟨fun h1 => hp3_cases.1.mp (by rw [hm3Z, hm3, h1]; norm_num),
    fun hd => by rcases hp15 with h1 | h5 <;> [exact h1; (exfalso; have := hp3_cases.1.mpr hd; rw [hm3Z, hm3, h5] at this; norm_num at this)]⟩,
    ⟨fun h5 => hp3_cases.2.mp (by rw [hm3Z, hm3, h5]; norm_num),
    fun hnd => by rcases hp15 with h1 | h5 <;> [ (exfalso; have := hp3_cases.2.mpr hnd; rw [hm3Z, hm3, h1] at this; norm_num at this); exact h5]⟩⟩
theorem squier_mod12_r1_vs_r5_split_nat {p a b : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hsum : p = a ^ 2 + b ^ 2) :
    p % 4 = 1 ∧ (p % 12 = 1 ↔ (3 ∣ a ∨ 3 ∣ b)) ∧ (p % 12 = 5 ↔ (¬ (3 ∣ a) ∧ ¬ (3 ∣ b))) := by
  have h := squier_mod12_r1_vs_r5_split hp hp5 (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hsum)
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  exact ⟨h.1, by simpa only [h3, Int.ofNat_dvd] using h.2.1, by simpa only [h3, Int.ofNat_dvd] using h.2.2⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
