module

public import LimitsAndBounds.CompositeKnowledgeRules
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin natMax isqrtExec ilog2Exec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega smallOmega mem_primeDivisorSupport_iff eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd sharedInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple indexedRSC5Of IsPurePk indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf classify5Tuple)

instance instDecidablePredIsPurePk (k : ℕ) : DecidablePred (IsPurePk k) :=
  fun n => by unfold IsPurePk; exact inferInstance

def gpfOf (n : ℕ) : ℕ := if h : (primeSupportFinset n).Nonempty then (primeSupportFinset n).max' h else 1
def gpfSignature (n : ℕ) : List (ℕ × ℕ) := (((primeSupportFinset n).sort (· ≤ ·)).reverse).map (fun p => (p, eDepthExec n p))
def gpfCofactor (n : ℕ) : ℕ := n / gpfOf n
def gpfShellPrecursor (n : ℕ) : ℕ := n / (gpfOf n ^ eDepthExec n (gpfOf n))
def profileFloorProduct (n : ℕ) (floor : ℕ → ℕ) : ℕ := ∏ p ∈ primeSupportFinset n, floor p ^ eDepthExec n p

inductive GPFAttachmentMode where
  | UnitNeutral | PrimeSource | LinearPAttach | SelfPowerLift
  deriving DecidableEq, Repr

def gpfAttachmentModeOf (n : ℕ) : GPFAttachmentMode :=
  if Nat.ble n 1 then .UnitNeutral else if gpfCofactor n == 1 then .PrimeSource
  else if eDepthExec n (gpfOf n) == 1 then .LinearPAttach else .SelfPowerLift

def irootLoop (X e lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 => cond (Nat.ble hi lo) lo (let mid := (lo + hi + 1) / 2
      cond (Nat.ble (mid ^ e) X) (irootLoop X e mid hi fuel) (irootLoop X e lo (mid - 1) fuel))

def irootExec (X e : ℕ) : ℕ := cond (Nat.beq e 0) 0 (cond (Nat.ble X 1) X (irootLoop X e 1 X (ilog2Exec X + 2)))

def speciesMinBirth (sp : ExactSpecies14) (q0 q1 q2 : ℕ) : ℕ :=
  match sp with
  | .UNIT => 1 | .P_A => q0 | .P_B => q0 * q1 | .SQ_A => q0 ^ 2 | .SQ_B => q0 ^ 4 | .SQ_SQ => q0 ^ 2 * q1 ^ 2
  | .C_A => q0 ^ 3 | .SQ_A_C_A => q0 ^ 5 | .SQ_B_C_A => q0 ^ 7 | .C_C => natMin (q0 ^ 3 * q1 ^ 3) (q0 ^ 5 * q1 ^ 3)
  | .P_SQ => natMin (q0 ^ 2 * q1) (q0 * q1 ^ 2) | .P_C => natMin (q0 ^ 3 * q1) (q0 * q1 ^ 3)
  | .SQ_C => natMin (q0 ^ 3 * q1 ^ 2) (q0 ^ 2 * q1 ^ 3) | .P_SQ_C => q0 ^ 3 * q1 ^ 2 * q2

def speciesGPFMaxBound (sp : ExactSpecies14) (q0 q1 _q2 X : ℕ) : ℕ :=
  match sp with
  | .UNIT => 1 | .P_A => X | .P_B => X / q0 | .SQ_A => irootExec X 2 | .SQ_B => irootExec X 4 | .SQ_SQ => irootExec (X / (q0 ^ 2)) 2
  | .C_A => irootExec X 3 | .SQ_A_C_A => irootExec X 5 | .SQ_B_C_A => irootExec X 7 | .C_C => irootExec (X / (q0 ^ 3)) 3
  | .P_SQ => natMax (X / (q0 ^ 2)) (irootExec (X / q0) 2) | .P_C => natMax (X / (q0 ^ 3)) (irootExec (X / q0) 3)
  | .SQ_C => natMax (irootExec (X / (q0 ^ 3)) 2) (irootExec (X / (q0 ^ 2)) 3)
  | .P_SQ_C => natMax (X / (natMin (q0 ^ 3 * q1 ^ 2) (q0 ^ 2 * q1 ^ 3)))
                 (natMax (irootExec (X / (q0 ^ 3 * q1)) 2) (irootExec (X / (q0 ^ 2 * q1)) 3))

def fixedGPFSpeciesMinGeneral (sp : ExactSpecies14) (g k_depth : ℕ) : ℕ :=
  match sp with
  | .UNIT => 1 | .P_A => g | .P_B => natMin (2 * g) (g * 2 ^ (k_depth - 1)) | .SQ_A => g ^ 2 | .SQ_B => g ^ 4 | .SQ_SQ => 4 * g ^ 2
  | .C_A => g ^ 3 | .SQ_A_C_A => g ^ 5 | .SQ_B_C_A => g ^ 7 | .C_C => 8 * g ^ 3 | .P_SQ => natMin (4 * g) (2 * g ^ 2)
  | .P_C => natMin (8 * g) (2 * g ^ 3) | .SQ_C => natMin (8 * g ^ 2) (4 * g ^ 3) | .P_SQ_C => natMin (72 * g) (natMin (24 * g ^ 2) (12 * g ^ 3))

def fixedGPFSpeciesMinOdd (sp : ExactSpecies14) (g k_depth : ℕ) : ℕ :=
  match sp with
  | .UNIT => 1 | .P_A => g | .P_B => natMin (3 * g) (g * 3 ^ (k_depth - 1)) | .SQ_A => g ^ 2 | .SQ_B => g ^ 4 | .SQ_SQ => 9 * g ^ 2
  | .C_A => g ^ 3 | .SQ_A_C_A => g ^ 5 | .SQ_B_C_A => g ^ 7 | .C_C => 27 * g ^ 3 | .P_SQ => natMin (9 * g) (3 * g ^ 2)
  | .P_C => natMin (27 * g) (3 * g ^ 3) | .SQ_C => natMin (27 * g ^ 2) (9 * g ^ 3) | .P_SQ_C => natMin (675 * g) (natMin (135 * g ^ 2) (45 * g ^ 3))

def speciesClippedRadiusWindow (M A_min B_min : ℕ) : Finset ℕ := Finset.Icc (natMax 0 (B_min - M)) (M - A_min)
def lowerEndpointGPFFiber (M : ℕ) (S : Finset ℕ) (g_lowerGPF : ℕ) : Finset ℕ := S.filter (fun R => gpfOf (M - R) = g_lowerGPF)
def zeroOriginDestination (p q : ℕ) : ℕ := p * q
def zeroOriginPrefixCount (p q : ℕ) : ℕ := p * q - 1
def basePrimePhysicalStep (p q : ℕ) : ℕ := p * (q - 1)
def basePrimeInteriorGap  (p q : ℕ) : ℕ := p * (q - 1) - 1
def windowGPFMax (W : Finset ℕ) : ℕ := W.sup gpfOf

theorem natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; exact (le_total a b).elim (fun h => by rw [Nat.add_sub_of_le h, max_eq_right h]) (fun h => by rw [Nat.sub_eq_zero_of_le h, add_zero, max_eq_left h])

theorem mem_primeSupportFinset_iff {n p : ℕ} (hn : 1 ≤ n) : p ∈ primeSupportFinset n ↔ Nat.Prime p ∧ p ∣ n := by
  unfold primeSupportFinset; exact mem_primeDivisorSupport_iff hn

theorem bigOmega_eq_sum (n : ℕ) : bigOmega n = ∑ p ∈ primeSupportFinset n, eDepthExec n p := rfl
theorem smallOmega_eq_card (n : ℕ) : smallOmega n = (primeSupportFinset n).card := rfl

private theorem ble_true_iff_local {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
private theorem ble_false_iff_local {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ble_true_iff_local]; exact ⟨Nat.lt_of_not_ge, Nat.not_le_of_gt⟩

private theorem irootLoop_spec {fuel X e lo hi : ℕ}
    (h_le : lo ≤ hi) (h_lo : lo ^ e ≤ X) (h_hi : X < (hi + 1) ^ e) (h_span : hi < lo + 2 ^ fuel) :
    (irootLoop X e lo hi fuel) ^ e ≤ X ∧ X < (irootLoop X e lo hi fuel + 1) ^ e := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [irootLoop, pow_zero] at h_span ⊢
    rcases le_antisymm (Nat.lt_succ_iff.mp h_span) h_le; exact ⟨h_lo, h_hi⟩
  | succ fuel ih =>
    unfold irootLoop; cases hble : Nat.ble hi lo
    · simp only [Bool.cond_false]
      have hlt_le : lo + 1 ≤ hi := Nat.succ_le_of_lt (ble_false_iff_local.mp hble)
      set mid := (lo + hi + 1) / 2
      have hdm : 2 * mid + (lo + hi + 1) % 2 = lo + hi + 1 := Nat.div_add_mod (lo + hi + 1) 2
      have hrem : (lo + hi + 1) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
      have h2mid_hi : 2 * mid ≤ lo + hi + 1 := Nat.le.intro hdm
      have h2mid_lo : lo + hi ≤ 2 * mid := by linarith
      have h_span_le : hi + 1 ≤ lo + 2 * 2 ^ fuel := by rw [← show 2 ^ (fuel + 1) = 2 * 2 ^ fuel by ring]; exact Nat.succ_le_of_lt h_span
      cases hmid : Nat.ble (mid ^ e) X
      · simp only [Bool.cond_false]; have hsub_m : (mid - 1) + 1 = mid := Nat.sub_add_cancel (by linarith)
        exact ih (by linarith) h_lo (by rw [hsub_m]; exact ble_false_iff_local.mp hmid) (by linarith)
      · simp only [Bool.cond_true]
        exact ih (by linarith) (ble_true_iff_local.mp hmid) h_hi (by linarith)
    · simp only [Bool.cond_true]; rcases le_antisymm (ble_true_iff_local.mp hble) h_le; exact ⟨h_lo, h_hi⟩

theorem irootExec_spec {X e : ℕ} (he : 1 ≤ e) :
    (irootExec X e) ^ e ≤ X ∧ X < (irootExec X e + 1) ^ e := by
  unfold irootExec; rw [show Nat.beq e 0 = false by cases e; linarith; rfl, Bool.cond_false]
  cases hX : Nat.ble X 1
  · simp only [Bool.cond_false]
    have hX2 : 2 ≤ X := Nat.succ_le_of_lt (ble_false_iff_local.mp hX)
    have hlog := (Topologies.Domains.NaturalNumbers.ilog2Exec_spec (by linarith : 1 ≤ X)).2
    have hpow_le : 2 ^ (ilog2Exec X + 1) ≤ 2 ^ (ilog2Exec X + 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
    have h_hi : X < (X + 1) ^ e := lt_of_lt_of_le (Nat.lt_succ_self X) ((pow_one (X + 1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos X) he))
    exact irootLoop_spec (by linarith) (by rw [one_pow]; linarith) h_hi (by linarith)
  · simp only [Bool.cond_true]; have hX1 : X ≤ 1 := ble_true_iff_local.mp hX; interval_cases X
    · rw [Nat.zero_pow (by linarith), zero_add, one_pow]; exact ⟨le_rfl, by norm_num⟩
    · rw [one_pow]; exact ⟨le_rfl, lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)⟩

theorem le_irootExec_iff {r X e : ℕ} (he : 1 ≤ e) : r ≤ irootExec X e ↔ r ^ e ≤ X := by
  obtain ⟨hlo, hhi⟩ := irootExec_spec (X := X) he
  refine ⟨fun hr => (Nat.pow_le_pow_left hr e).trans hlo, fun hr => ?_⟩
  by_contra hgt; exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)) e).trans hr)) hhi

theorem primeSupport_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : (primeSupportFinset n).Nonempty :=
  ⟨n.minFac, (mem_primeSupportFinset_iff (by linarith)).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩

theorem mem_primeSupport_le_gpfOf {n p : ℕ} (hp : p ∈ primeSupportFinset n) : p ≤ gpfOf n := by
  unfold gpfOf; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.le_max' _ p hp

theorem gpfOf_mem_primeSupport {n : ℕ} (hn : 2 ≤ n) : gpfOf n ∈ primeSupportFinset n := by
  have hne := primeSupport_nonempty_of_two_le hn; unfold gpfOf; rw [dite_eq_left hne]; exact Finset.max'_mem _ hne

theorem eDepthExec_prime_eq {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    eDepthExec p q = if q = p then 1 else 0 := by
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hp.pos hq.two_le
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte]; apply le_antisymm
    · by_contra hgt1
      have hsq := Nat.le_of_dvd hq.pos (by simpa [sq] using dvd_trans (Nat.pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))) hd)
      nlinarith [hq.two_le]
    · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (dvd_refl q)
  · simp only [hqp, ↓reduceIte]; by_contra hne0; exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (dvd_trans (dvd_pow_self q hne0) hd))

theorem bigOmega_prime_eq_one {p : ℕ} (hp : Nat.Prime p) : bigOmega p = 1 := by
  have hsupp : primeSupportFinset p = {p} := by
    ext q; rw [Finset.mem_singleton, mem_primeSupportFinset_iff hp.pos]
    exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd, by rintro rfl; exact ⟨hp, dvd_refl q⟩⟩
  rw [bigOmega_eq_sum, hsupp, Finset.sum_singleton, eDepthExec_prime_eq hp hp, ite_eq_left rfl]

theorem bigOmega_mul_prime_gpf {p m : ℕ} (hp : Nat.Prime p) (hm1 : 1 ≤ m) : bigOmega (p * m) = bigOmega m + 1 := by
  set S := primeSupportFinset m
  have hsupp : primeSupportFinset (p * m) = insert p S := by
    ext q; rw [Finset.mem_insert, mem_primeSupportFinset_iff (Nat.mul_pos hp.pos hm1), mem_primeSupportFinset_iff hm1]
    exact ⟨fun ⟨hq, hd⟩ => (hq.dvd_mul.mp hd).elim (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)) (fun h => Or.inr ⟨hq, h⟩),
           fun h => h.elim (by rintro rfl; exact ⟨hp, dvd_mul_right q m⟩) (fun ⟨hq, hd⟩ => ⟨hq, dvd_mul_of_dvd_right hd p⟩)⟩
  have hterm : ∀ q ∈ insert p S, eDepthExec (p * m) q = (if q = p then 1 else 0) + eDepthExec m q := fun q hq => by
    have hq_pr : Nat.Prime q := (Finset.mem_insert.mp hq).elim (· ▸ hp) fun hm => ((mem_primeSupportFinset_iff hm1).mp hm).1
    rw [eDepthExec_mul hp.pos hm1 hq_pr, eDepthExec_prime_eq hp hq_pr]
  have hsum_m : (∑ q ∈ insert p S, eDepthExec m q) = bigOmega m := by
    rw [bigOmega_eq_sum]; symm; refine Finset.sum_subset (Finset.subset_insert p S) fun q hq_ins hnot => ?_
    rcases Finset.mem_insert.mp hq_ins with rfl | hqS
    · by_contra hne0; exact hnot ((mem_primeSupportFinset_iff hm1).mpr ⟨hp, dvd_trans (dvd_pow_self q hne0) (eDepthExec_spec hm1 hp.two_le).1⟩)
    · exact False.elim (hnot hqS)
  rw [bigOmega_eq_sum, hsupp, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_m, Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self p S), add_comm]

theorem gpfOf_prime_and_dvd {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (gpfOf n) ∧ gpfOf n ∣ n ∧ gpfOf n * gpfCofactor n = n ∧
    gpfCofactor n = gpfShellPrecursor n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1) := by
  have hn1 : 1 ≤ n := by linarith
  obtain ⟨hg_pr, hg_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp (gpfOf_mem_primeSupport hn)
  have hmul : gpfOf n * gpfCofactor n = n := Nat.mul_div_cancel' hg_dvd
  obtain ⟨hdv, hnotv⟩ := eDepthExec_spec hn1 hg_pr.two_le
  have hv1 : 1 ≤ eDepthExec n (gpfOf n) := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotv; exact hnotv hg_dvd
  refine ⟨hg_pr, hg_dvd, hmul, mul_left_cancel₀ hg_pr.ne_zero ?_⟩
  calc gpfOf n * gpfCofactor n = (gpfOf n) ^ eDepthExec n (gpfOf n) * gpfShellPrecursor n := hmul.trans (Nat.mul_div_cancel' hdv).symm
    _ = (gpfOf n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1)) * gpfShellPrecursor n := by conv_lhs => rw [← Nat.sub_add_cancel hv1, pow_succ']
    _ = gpfOf n * (gpfShellPrecursor n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1)) := by ring

theorem gpfCofactor_eq_one_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    gpfCofactor n = 1 ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  obtain ⟨hg_pr, hg_dvd, hmul, _⟩ := gpfOf_prime_and_dvd hn
  refine ⟨fun hc1 => by rw [hc1, mul_one] at hmul; exact hmul ▸ hg_pr, fun hn_pr => ?_⟩
  have hg_eq : gpfOf n = n := ((hn_pr : Nat.Prime n).eq_one_or_self_of_dvd _ hg_dvd).resolve_left hg_pr.ne_one
  exact mul_left_cancel₀ (by linarith : n ≠ 0) ((congrArg (· * gpfCofactor n) hg_eq.symm).trans (hmul.trans (mul_one n).symm))

theorem gpfOf_mul_transfer_and_dual_depth_envelope {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    let Ω := bigOmega n; gpfOf (a * b) = natMax (gpfOf a) (gpfOf b) ∧ n.minFac ^ Ω ≤ n ∧ n ≤ gpfOf n ^ Ω := by
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hab2 : 2 ≤ a * b := by nlinarith
  have hn1 : 1 ≤ n := by linarith
  have hsupp_ab : primeSupportFinset (a * b) = primeSupportFinset a ∪ primeSupportFinset b := by
    ext p; simp only [Finset.mem_union, mem_primeSupportFinset_iff (by linarith : 1 ≤ a * b), mem_primeSupportFinset_iff ha1, mem_primeSupportFinset_iff hb1]
    exact ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.mp hd).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
           fun h => h.elim (fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_left hd b⟩) (fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_right hd a⟩)⟩
  have hgpf_ab : gpfOf (a * b) = natMax (gpfOf a) (gpfOf b) := by
    rw [natMax_eq_max]; refine le_antisymm ?_ (max_le (mem_primeSupport_le_gpfOf (hsupp_ab ▸ Finset.mem_union_left _ (gpfOf_mem_primeSupport ha)))
      (mem_primeSupport_le_gpfOf (hsupp_ab ▸ Finset.mem_union_right _ (gpfOf_mem_primeSupport hb))))
    exact (Finset.mem_union.mp (hsupp_ab ▸ gpfOf_mem_primeSupport hab2)).elim
      (fun hma => (mem_primeSupport_le_gpfOf hma).trans (le_max_left _ _)) (fun hmb => (mem_primeSupport_le_gpfOf hmb).trans (le_max_right _ _))
  have hceil := CompositeKnowledgeRules.valuation_pow_le_and_bigOmega_height_ceilings (b := n.minFac) (p := 2) hn le_rfl le_rfl
  have hgpf_pow : n ≤ gpfOf n ^ bigOmega n := by
    conv_lhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
    rw [bigOmega_eq_sum, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_le_prod fun q hq => Nat.pow_le_pow_left (mem_primeSupport_le_gpfOf hq) _
  exact ⟨hgpf_ab, hceil.1 fun q hq => Nat.minFac_le_of_dvd (((mem_primeSupportFinset_iff hn1).mp hq).1).two_le (((mem_primeSupportFinset_iff hn1).mp hq).2), hgpf_pow⟩

theorem trackF_gpf_minimum_product_floors {n b : ℕ} (hn : 2 ≤ n) (floor : ℕ → ℕ) :
    let supp := primeSupportFinset n; let g := gpfOf n; let v := eDepthExec n g; let Ω := bigOmega n
    ((∀ p ∈ supp, floor p ≤ p) → profileFloorProduct n floor ≤ n) ∧
    ((∀ p ∈ supp.erase g, b ≤ p) → g ^ v * b ^ (Ω - v) ≤ n) ∧ g * 2 ^ (Ω - 1) ≤ n ∧
    (n % 2 = 1 → g * 3 ^ (Ω - 1) ≤ n ∧ g ^ v * 3 ^ (Ω - v) ≤ n) := by
  have hn1 : 1 ≤ n := by linarith
  dsimp only; have hg_mem : gpfOf n ∈ primeSupportFinset n := gpfOf_mem_primeSupport hn
  obtain ⟨hg_pr, hg_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hg_mem
  obtain ⟨_, hnotv⟩ := eDepthExec_spec hn1 hg_pr.two_le
  have hv1 : 1 ≤ eDepthExec n (gpfOf n) := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotv; exact hnotv hg_dvd
  let supp := primeSupportFinset n; let g := gpfOf n; let v := eDepthExec n g; let Ω := bigOmega n
  have hΩ_split : v + (∑ p ∈ supp.erase g, eDepthExec n p) = Ω := (Finset.add_sum_erase supp (eDepthExec n) hg_mem).trans (bigOmega_eq_sum n).symm
  have hΩ_sub : Ω - v = ∑ p ∈ supp.erase g, eDepthExec n p := Nat.sub_eq_of_eq_add (by linarith)
  have hn_split : g ^ v * (∏ p ∈ supp.erase g, p ^ eDepthExec n p) = n :=
    (Finset.mul_prod_erase supp (fun p => p ^ eDepthExec n p) hg_mem).trans (CompositeKnowledgeRules.prod_primePower_eq_self hn1)
  have htail : ∀ c : ℕ, (∀ p ∈ supp.erase g, c ≤ p) → g ^ v * c ^ (Ω - v) ≤ n := fun c hc =>
    calc g ^ v * c ^ (Ω - v) = g ^ v * ∏ p ∈ supp.erase g, c ^ eDepthExec n p := by rw [hΩ_sub, ← Finset.prod_pow_eq_pow_sum]
      _ ≤ g ^ v * ∏ p ∈ supp.erase g, p ^ eDepthExec n p := Nat.mul_le_mul_left _ (Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (hc p hp) _)
      _ = n := hn_split
  have hlin : ∀ c : ℕ, c ≤ g → g ^ v * c ^ (Ω - v) ≤ n → g * c ^ (Ω - 1) ≤ n := fun c hcg hgv => by
    have hv1_eq : (v - 1) + 1 = v := Nat.sub_add_cancel hv1
    have hexp : Ω - 1 = (v - 1) + (Ω - v) := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (show v ≤ Ω by linarith)])
    have hgv_eq : g * g ^ (v - 1) = g ^ v := by conv_rhs => rw [← hv1_eq, pow_succ']
    calc g * c ^ (Ω - 1) = (g * c ^ (v - 1)) * c ^ (Ω - v) := by rw [hexp, pow_add]; ring
      _ ≤ (g * g ^ (v - 1)) * c ^ (Ω - v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hcg (v - 1)))
      _ = g ^ v * c ^ (Ω - v) := by rw [hgv_eq]
      _ ≤ n := hgv
  refine ⟨fun hf => by unfold profileFloorProduct; conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
                       exact Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (hf p hp) _,
          htail b, hlin 2 hg_pr.two_le (htail 2 fun p hp => (((mem_primeSupportFinset_iff hn1).mp (Finset.mem_of_mem_erase hp)).1).two_le),
          fun hodd => ?_⟩
  have h3_supp : ∀ p ∈ supp, 3 ≤ p := fun p hp => by
    obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hp
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hp_pr.two_le (Ne.symm fun h2 => by linarith [Nat.mod_eq_zero_of_dvd (h2 ▸ hp_dvd)]))
  have hgv3 := htail 3 (fun p hp => h3_supp p (Finset.mem_of_mem_erase hp))
  exact ⟨hlin 3 (h3_supp g hg_mem) hgv3, hgv3⟩

theorem minFac_and_gpfOf_semiprime {p g : ℕ} (hp : Nat.Prime p) (hg : Nat.Prime g) (hpg : p ≤ g) :
    (p * g).minFac = p ∧ gpfOf (p * g) = g := by
  have hpg2 : 2 ≤ p * g := by nlinarith [hp.two_le, hg.two_le]
  have hpg1 : 1 ≤ p * g := by linarith
  refine ⟨le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p g)) ?_,
          le_antisymm ?_ (mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hpg1).mpr ⟨hg, dvd_mul_left g p⟩))⟩
  · have hpr_m : Nat.Prime (p * g).minFac := Nat.minFac_prime (by linarith)
    exact (hpr_m.dvd_mul.mp (Nat.minFac_dvd (p * g))).elim (fun hdp => le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr_m hp).mp hdp).symm)
      (fun hdg => hpg.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr_m hg).mp hdg).symm))
  · obtain ⟨hq_pr, hq_dvd⟩ := (mem_primeSupportFinset_iff hpg1).mp (gpfOf_mem_primeSupport hpg2)
    exact (hq_pr.dvd_mul.mp hq_dvd).elim (fun hdp => (le_of_eq ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hdp)).trans hpg)
      (fun hdg => le_of_eq ((Nat.prime_dvd_prime_iff_eq hq_pr hg).mp hdg))

theorem dual_square_boundary_and_higher_pattern_gpf_horizons
    {p g p_next : ℕ} (hp : Nat.Prime p) (hg : Nat.Prime g) (hp_next : Nat.Prime p_next)
    (hpg : p < g) (h_succ : g < p_next) (I : Finset ℕ) (q_src cap e : ℕ → ℕ)
    (h_dom : ∀ i ∈ I, q_src i ≤ cap i ∧ cap i ≤ g) :
    (p * p < p * g ∧ p * g < g * g ∧ (p * g).minFac = p ∧ gpfOf (p * g) = g) ∧
    (g * g < g * p_next ∧ (g * p_next).minFac = g ∧ gpfOf (g * p_next) = p_next) ∧
    (∏ i ∈ I, q_src i ^ e i) ≤ (∏ i ∈ I, cap i ^ e i) ∧ (∏ i ∈ I, cap i ^ e i) ≤ g ^ (∑ i ∈ I, e i) := by
  have h1 := minFac_and_gpfOf_semiprime hp hg hpg.le; have h2 := minFac_and_gpfOf_semiprime hg hp_next h_succ.le
  refine ⟨⟨Nat.mul_lt_mul_of_pos_left hpg hp.pos, Nat.mul_lt_mul_of_pos_right hpg hg.pos, h1.1, h1.2⟩,
          ⟨Nat.mul_lt_mul_of_pos_left h_succ hg.pos, h2.1, h2.2⟩,
          Finset.prod_le_prod fun i hi => Nat.pow_le_pow_left (h_dom i hi).1 _, ?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_le_prod fun i hi => Nat.pow_le_pow_left (h_dom i hi).2 _

theorem gpf_quotient_zone_bijection {n E : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n) (hnE : n ≤ E) :
    let p := gpfOf n; let m := gpfCofactor n; 2 ≤ m ∧ gpfOf m ≤ p ∧ p ≤ E / m := by
  dsimp only; obtain ⟨_, _, hmul, _⟩ := gpfOf_prime_and_dvd hc.1
  have hm_ne0 : gpfCofactor n ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; linarith [hc.1]
  have hm2 : 2 ≤ gpfCofactor n := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hm_ne0) (Ne.symm fun h1 => hc.2 ((gpfCofactor_eq_one_iff_prime hc.1).mp h1)))
  obtain ⟨hq_pr, hq_dvd_m⟩ := (mem_primeSupportFinset_iff (by linarith)).mp (gpfOf_mem_primeSupport hm2)
  have hq_dvd_n : gpfOf (gpfCofactor n) ∣ n := Eq.subst (motive := (gpfOf (gpfCofactor n) ∣ ·)) hmul (dvd_mul_of_dvd_right hq_dvd_m (gpfOf n))
  exact ⟨hm2, mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (by linarith [hc.1])).mpr ⟨hq_pr, hq_dvd_n⟩),
    (Nat.le_div_iff_mul_le (by linarith)).mpr (by rw [hmul]; exact hnE)⟩

theorem bigOmega_eq_one_imp_prime {n : ℕ} (hn2 : 2 ≤ n) (hom : bigOmega n = 1) : Nat.Prime n := by
  obtain ⟨hg_pr, _, hmul, _⟩ := gpfOf_prime_and_dvd hn2
  have hm1 : 1 ≤ gpfCofactor n := by by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, mul_zero] at hmul; linarith
  rcases eq_or_lt_of_le hm1 with h1 | hgt1
  · rw [← h1, mul_one] at hmul; exact hmul ▸ hg_pr
  · obtain ⟨hq_pr, u, hu⟩ := (mem_primeSupportFinset_iff hm1).mp (gpfOf_mem_primeSupport (Nat.succ_le_of_lt hgt1))
    have hu1 : 1 ≤ u := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hu; linarith
    have hom_m := bigOmega_mul_prime_gpf hq_pr hu1; have hom_n := bigOmega_mul_prime_gpf hg_pr hm1
    rw [← hu] at hom_m; rw [hmul, hom] at hom_n; linarith

theorem B_eq_zero_of_j_eq_zero {n : ℕ} (hj : (indexedRSC5Of n).j = 0) : (indexedRSC5Of n).B = 0 := by
  dsimp only [indexedRSC5Of] at hj ⊢; refine Finset.sum_eq_zero fun p hp => ?_
  have hsi := (Finset.sum_eq_zero_iff.mp hj) p hp; unfold sqInd natMin at hsi
  by_contra hne; rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hne), Nat.sub_zero] at hsi; norm_num at hsi

theorem above_sqrt_eight_k_zero_species_extinction {n E : ℕ}
    (hc : CompositeKnowledgeRules.IsProperComposite n) (hnE : n ≤ E) (h_gt_sqrt : isqrtExec E < gpfOf n) :
    let sp := exactSpeciesOf n; sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C := by
  have hn1 : 1 ≤ n := by linarith [hc.1]
  obtain ⟨hg_pr, hg_dvd, _, _⟩ := gpfOf_prime_and_dvd hc.1
  have hE_lt_g2 : E < gpfOf n * gpfOf n := lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec E).2
    (Nat.mul_le_mul (Nat.succ_le_of_lt h_gt_sqrt) (Nat.succ_le_of_lt h_gt_sqrt))
  have hv_eq1 : eDepthExec n (gpfOf n) = 1 := by
    obtain ⟨hdv, hnotv⟩ := eDepthExec_spec hn1 hg_pr.two_le
    refine le_antisymm ?_ (by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotv; exact hnotv hg_dvd)
    by_contra hgt1
    linarith [Nat.le_of_dvd hn1 (by simpa [sq] using dvd_trans (Nat.pow_dvd_pow (gpfOf n) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))) hdv)]
  set I := indexedRSC5Of n
  have hk_pos : 1 ≤ I.k := (show 1 = linExp (eDepthExec n (gpfOf n)) by rw [hv_eq1]; rfl).le.trans
    (Finset.single_le_sum (f := fun p => linExp (eDepthExec n p)) (fun _ _ => Nat.zero_le _) (gpfOf_mem_primeSupport hc.1))
  have hk_f : (I.k == 0) = false := beq_eq_false_iff_ne.mpr (by linarith)
  dsimp only; unfold exactSpeciesOf classify5Tuple
  cases hj : I.j == 0 <;> cases hl : I.ell == 0
  · rw [hk_f]; simp only [Bool.false_and]
    cases hj0 : I.j0 == 0 <;> simp
  · rw [hk_f]; simp only [Bool.false_and, Bool.and_true, ↓reduceIte]; exact Or.inr (Or.inl rfl)
  · rw [hk_f]; simp only [Bool.false_and, Bool.and_false]
    cases hj0 : I.j0 == 0 <;> simp
  · rw [hk_f]; simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
    by_cases hk1 : (I.k == 1) = true
    · have hom := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
      rw [beq_iff_eq.mp hk1, B_eq_zero_of_j_eq_zero (beq_iff_eq.mp hj), beq_iff_eq.mp hl] at hom
      exact False.elim (hc.2 (bigOmega_eq_one_imp_prime hc.1 hom.symm))
    · rw [ite_eq_right hk1]; exact Or.inl rfl

private theorem two_distinct_elig_bounds {q0 q1 q2 p1 p2 : ℕ}
    (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2)
    (h1 : p1 = q0 ∨ p1 = q1 ∨ q2 ≤ p1) (h2 : p2 = q0 ∨ p2 = q1 ∨ q2 ≤ p2) (hlt : p1 < p2) :
    q0 ≤ p1 ∧ q1 ≤ p2 :=
  ⟨by rcases h1 with rfl | rfl | hge <;> linarith,
   by rcases h2 with rfl | rfl | hge; (rcases h1 with rfl | rfl | _ <;> linarith); exact le_rfl; linarith⟩

private theorem three_distinct_elig_prod_bound {q0 q1 q2 p1 p2 p3 : ℕ}
    (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2) (h1 : p1 = q0 ∨ p1 = q1 ∨ q2 ≤ p1)
    (h2 : p2 = q0 ∨ p2 = q1 ∨ q2 ≤ p2) (h3 : p3 = q0 ∨ p3 = q1 ∨ q2 ≤ p3)
    (hne12 : p1 ≠ p2) (hne13 : p1 ≠ p3) (hne23 : p2 ≠ p3) : q0 ^ 3 * q1 ^ 2 * q2 ≤ p1 * p2 ^ 2 * p3 ^ 3 := by
  have hord : ∀ u0 u1 u2 : ℕ, (u0 = q0 ∨ u0 = q1 ∨ q2 ≤ u0) → (u1 = q0 ∨ u1 = q1 ∨ q2 ≤ u1) →
      (u2 = q0 ∨ u2 = q1 ∨ q2 ≤ u2) → u0 < u1 → u1 < u2 → q0 ≤ u0 ∧ q1 ≤ u1 ∧ q2 ≤ u2 :=
    fun u0 u1 u2 hu0 hu1 hu2 h01 h12 => by
      obtain ⟨b0, b1⟩ := two_distinct_elig_bounds hq hu0 hu1 h01
      exact ⟨b0, b1, by rcases hu2 with rfl | rfl | hge <;> linarith⟩
  have hperm6 : ∀ u0 u1 u2 : ℕ, q0 ≤ u0 → q1 ≤ u1 → q2 ≤ u2 → u0 < u1 → u1 < u2 →
      q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 ^ 3 * u1 ^ 2 * u2 ∧ q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 ^ 3 * u1 * u2 ^ 2 ∧
      q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 ^ 2 * u1 ^ 3 * u2 ∧ q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 ^ 2 * u1 * u2 ^ 3 ∧
      q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 * u1 ^ 3 * u2 ^ 2 ∧ q0 ^ 3 * q1 ^ 2 * q2 ≤ u0 * u1 ^ 2 * u2 ^ 3 := by
    intro u0 u1 u2 h0 h1' h2' h01 h12
    have hb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h0 3) (Nat.pow_le_pow_left h1' 2)) h2'
    have hs1 : u0 ^ 3 * u1 ^ 2 * u2 ≤ u0 ^ 3 * u1 * u2 ^ 2 := by
      have := Nat.mul_le_mul_left (u0 ^ 3 * u1 * u2) h12.le; linarith [show u0 ^ 3 * u1 ^ 2 * u2 = u0 ^ 3 * u1 * u2 * u1 by ring, show u0 ^ 3 * u1 * u2 ^ 2 = u0 ^ 3 * u1 * u2 * u2 by ring]
    have hs2 : u0 ^ 3 * u1 ^ 2 * u2 ≤ u0 ^ 2 * u1 ^ 3 * u2 := by
      have := Nat.mul_le_mul_left (u0 ^ 2 * u1 ^ 2 * u2) h01.le; linarith [show u0 ^ 3 * u1 ^ 2 * u2 = u0 ^ 2 * u1 ^ 2 * u2 * u0 by ring, show u0 ^ 2 * u1 ^ 3 * u2 = u0 ^ 2 * u1 ^ 2 * u2 * u1 by ring]
    have hs3 : u0 ^ 2 * u1 ^ 3 * u2 ≤ u0 ^ 2 * u1 * u2 ^ 3 := by
      have := Nat.mul_le_mul_left (u0 ^ 2 * u1 * u2) (Nat.pow_le_pow_left h12.le 2); linarith [show u0 ^ 2 * u1 ^ 3 * u2 = u0 ^ 2 * u1 * u2 * u1 ^ 2 by ring, show u0 ^ 2 * u1 * u2 ^ 3 = u0 ^ 2 * u1 * u2 * u2 ^ 2 by ring]
    have hs4 : u0 ^ 2 * u1 ^ 3 * u2 ≤ u0 * u1 ^ 3 * u2 ^ 2 := by
      have := Nat.mul_le_mul_left (u0 * u1 ^ 3 * u2) (h01.trans h12).le; linarith [show u0 ^ 2 * u1 ^ 3 * u2 = u0 * u1 ^ 3 * u2 * u0 by ring, show u0 * u1 ^ 3 * u2 ^ 2 = u0 * u1 ^ 3 * u2 * u2 by ring]
    have hs5 : u0 ^ 3 * u1 * u2 ^ 2 ≤ u0 * u1 ^ 2 * u2 ^ 3 := by
      have := Nat.mul_le_mul_left (u0 * u1 * u2 ^ 2) (Nat.mul_le_mul h01.le (h01.trans h12).le); linarith [show u0 ^ 3 * u1 * u2 ^ 2 = u0 * u1 * u2 ^ 2 * (u0 * u0) by ring, show u0 * u1 ^ 2 * u2 ^ 3 = u0 * u1 * u2 ^ 2 * (u1 * u2) by ring]
    exact ⟨hb, hb.trans hs1, hb.trans hs2, hb.trans (hs2.trans hs3), hb.trans (hs2.trans hs4), hb.trans (hs1.trans hs5)⟩
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · rcases lt_or_gt_of_ne hne23 with h23 | h32
    · obtain ⟨b0, b1, b2⟩ := hord p1 p2 p3 h1 h2 h3 h12 h23; exact (hperm6 p1 p2 p3 b0 b1 b2 h12 h23).2.2.2.2.2
    · rcases lt_or_gt_of_ne hne13 with h13 | h31
      · obtain ⟨b0, b1, b2⟩ := hord p1 p3 p2 h1 h3 h2 h13 h32; exact ((hperm6 p1 p3 p2 b0 b1 b2 h13 h32).2.2.2.2.1).trans (by ring_nf; exact le_rfl)
      · obtain ⟨b0, b1, b2⟩ := hord p3 p1 p2 h3 h1 h2 h31 h12; exact ((hperm6 p3 p1 p2 b0 b1 b2 h31 h12).2.1).trans (by ring_nf; exact le_rfl)
  · rcases lt_or_gt_of_ne hne13 with h13 | h31
    · obtain ⟨b0, b1, b2⟩ := hord p2 p1 p3 h2 h1 h3 h21 h13; exact ((hperm6 p2 p1 p3 b0 b1 b2 h21 h13).2.2.2.1).trans (by ring_nf; exact le_rfl)
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · obtain ⟨b0, b1, b2⟩ := hord p2 p3 p1 h2 h3 h1 h23 h31; exact ((hperm6 p2 p3 p1 b0 b1 b2 h23 h31).2.2.1).trans (by ring_nf; exact le_rfl)
      · obtain ⟨b0, b1, b2⟩ := hord p3 p2 p1 h3 h2 h1 h32 h21; exact ((hperm6 p3 p2 p1 b0 b1 b2 h32 h21).1).trans (by ring_nf; exact le_rfl)

private theorem local_reg_exponent_floors {e : ℕ} :
    (1 ≤ linExp e → e = 1) ∧ (1 ≤ sqInd e → 2 ≤ e) ∧
    (1 ≤ sqInd e → cbExp e = 0 → 2 ≤ e ∧ e % 2 = 0) ∧ (1 ≤ cbExp e → 3 ≤ e ∧ e % 2 = 1) := by
  rcases lt_or_ge e 4 with hlt4 | hge4
  · interval_cases e <;> simp [linExp, sqInd, sqExp, cbExp, natMin]
  · unfold linExp sqInd sqExp cbExp natMin
    have hdiv1 : 1 ≤ e / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
    · rw [hm0]; simp only [Nat.zero_sub, Nat.sub_zero, Nat.sub_eq_zero_of_le hdiv1]
      exact ⟨by simp, fun _ => by linarith, fun _ _ => ⟨by linarith, trivial⟩, by simp⟩
    · have hsub1 : 1 - (1 - e / 2) = 1 := by rw [Nat.sub_eq_zero_of_le hdiv1, Nat.sub_zero]
      have hdiv2 : 2 ≤ e / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hge4
      have hsq_pos : 1 ≤ e / 2 - 1 := by linarith [Nat.sub_add_cancel hdiv1]
      rw [hm1, hsub1, Nat.sub_eq_zero_of_le hsq_pos, Nat.sub_zero, Nat.sub_self]
      exact ⟨by simp, fun _ => by linarith, by simp, fun _ => ⟨by linarith, rfl⟩⟩

private theorem prod_two_distinct_prime_powers_le {n p1 p2 e1 e2 : ℕ} (hn1 : 1 ≤ n)
    (hp1 : p1 ∈ primeSupportFinset n) (hp2 : p2 ∈ primeSupportFinset n) (hne : p1 ≠ p2)
    (he1 : e1 ≤ eDepthExec n p1) (he2 : e2 ≤ eDepthExec n p2) : p1 ^ e1 * p2 ^ e2 ≤ n := by
  have hsub : ({p1, p2} : Finset ℕ) ⊆ primeSupportFinset n := fun x hx =>
    (Finset.mem_insert.mp hx).elim (· ▸ hp1) (fun h => (Finset.mem_singleton.mp h) ▸ hp2)
  conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (((mem_primeSupportFinset_iff hn1).mp hp1).1).pos he1)
    (Nat.pow_le_pow_right (((mem_primeSupportFinset_iff hn1).mp hp2).1).pos he2)).trans
    ((Finset.prod_pair hne).symm.le.trans (Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ =>
      Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hq).1).pos))

private theorem prod_three_distinct_prime_powers_le {n p1 p2 p3 e1 e2 e3 : ℕ} (hn1 : 1 ≤ n)
    (hp1 : p1 ∈ primeSupportFinset n) (hp2 : p2 ∈ primeSupportFinset n) (hp3 : p3 ∈ primeSupportFinset n)
    (hne12 : p1 ≠ p2) (hne13 : p1 ≠ p3) (hne23 : p2 ≠ p3)
    (he1 : e1 ≤ eDepthExec n p1) (he2 : e2 ≤ eDepthExec n p2) (he3 : e3 ≤ eDepthExec n p3) : p1 ^ e1 * p2 ^ e2 * p3 ^ e3 ≤ n := by
  have hsub : ({p1, p2, p3} : Finset ℕ) ⊆ primeSupportFinset n := fun x hx =>
    (Finset.mem_insert.mp hx).elim (· ▸ hp1) fun h2 =>
      (Finset.mem_insert.mp h2).elim (· ▸ hp2) (fun h => (Finset.mem_singleton.mp h) ▸ hp3)
  have hp1_not : p1 ∉ ({p2, p3} : Finset ℕ) := by simp [hne12, hne13]
  conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
  calc p1 ^ e1 * p2 ^ e2 * p3 ^ e3
      ≤ p1 ^ eDepthExec n p1 * (p2 ^ eDepthExec n p2 * p3 ^ eDepthExec n p3) := by
        rw [mul_assoc]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (((mem_primeSupportFinset_iff hn1).mp hp1).1).pos he1)
          (Nat.mul_le_mul (Nat.pow_le_pow_right (((mem_primeSupportFinset_iff hn1).mp hp2).1).pos he2)
            (Nat.pow_le_pow_right (((mem_primeSupportFinset_iff hn1).mp hp3).1).pos he3))
    _ = ∏ q ∈ ({p1, p2, p3} : Finset ℕ), q ^ eDepthExec n q := by rw [Finset.prod_insert hp1_not, Finset.prod_pair hne23]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ => Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hq).1).pos

private theorem j0_zero_and_two_le_imp_three_le {n p : ℕ} (hn1 : 1 ≤ n)
    (hj0_z : (indexedRSC5Of n).j0 = 0) (hp : p ∈ primeSupportFinset n) (h2 : 2 ≤ eDepthExec n p) : 3 ≤ eDepthExec n p := by
  set S := primeSupportFinset n; set ep := eDepthExec n p
  by_cases hcb : cbExp ep = 0
  · exfalso
    have hsq_pos : 1 ≤ sqInd ep := by
      unfold sqInd sqExp natMin; rw [hcb, Nat.sub_zero, Nat.sub_eq_zero_of_le ((Nat.le_div_iff_mul_le (by norm_num)).mpr h2), Nat.sub_zero]
    have hsh0 : sharedInd ep = 0 := by unfold sharedInd; rw [hcb, mul_zero]
    have hle_all : ∀ q ∈ S, sharedInd (eDepthExec n q) ≤ sqInd (eDepthExec n q) := fun q _ => by
      unfold sharedInd; calc _ ≤ _ * 1 := Nat.mul_le_mul_left _ (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.2.1
        _ = _ := mul_one _
    have hj_gt_s : (indexedRSC5Of n).s + 1 ≤ (indexedRSC5Of n).j := by
      dsimp only [indexedRSC5Of]; rw [← Finset.add_sum_erase S _ hp, ← Finset.add_sum_erase S (fun q => sqInd (eDepthExec n q)) hp]
      linarith [Finset.sum_le_sum (s := S.erase p) fun q hq => hle_all q (Finset.mem_of_mem_erase hq)]
    have hcons_j0 := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.1
    rw [hj0_z] at hcons_j0; linarith [Nat.sub_eq_zero_iff_le.mp hcons_j0.symm]
  · exact (local_reg_exponent_floors.2.2.2 (Nat.pos_of_ne_zero hcb)).1

private theorem master_species_bounds_core {q0 q1 q2 X n : ℕ}
    (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2) (hn2 : 2 ≤ n)
    (h_elig : ∀ p ∈ primeSupportFinset n, p = q0 ∨ p = q1 ∨ q2 ≤ p) :
    let sp := exactSpeciesOf n; let g := gpfOf n
    speciesMinBirth sp q0 q1 q2 ≤ n ∧ (n ≤ X → g ≤ speciesGPFMaxBound sp q0 q1 q2 X) ∧
    (match sp with
     | .UNIT => 1 | .P_A => g | .P_B => q0 * g
     | .SQ_A => g ^ 2 | .SQ_B => g ^ 4 | .SQ_SQ => q0 ^ 2 * g ^ 2
     | .C_A => g ^ 3 | .SQ_A_C_A => g ^ 5 | .SQ_B_C_A => g ^ 7 | .C_C => q0 ^ 3 * g ^ 3
     | .P_SQ => natMin (q0 ^ 2 * g) (q0 * g ^ 2) | .P_C => natMin (q0 ^ 3 * g) (q0 * g ^ 3)
     | .SQ_C => natMin (q0 ^ 3 * g ^ 2) (q0 ^ 2 * g ^ 3)
     | .P_SQ_C => natMin ((q0 ^ 3 * q1 ^ 2) * g)
                    (natMin ((q0 ^ 3 * q1) * g ^ 2) ((q0 ^ 2 * q1) * g ^ 3))) ≤ n := by
  have hn1 : 1 ≤ n := by linarith
  dsimp only; obtain ⟨hg_pr, _, _, _⟩ := gpfOf_prime_and_dvd hn2
  set S := primeSupportFinset n; set g := gpfOf n; set I := indexedRSC5Of n
  have hg_mem : g ∈ S := gpfOf_mem_primeSupport hn2
  have hg_q0 : q0 ≤ g := by rcases h_elig g hg_mem with rfl | rfl | hge <;> linarith
  have hv_pos : ∀ p ∈ S, 1 ≤ eDepthExec n p := fun p hp => by
    obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hp
    obtain ⟨_, hnot⟩ := eDepthExec_spec hn1 hp_pr.two_le
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hp_dvd
  have hpow_le_n : ∀ p ∈ S, p ^ eDepthExec n p ≤ n := fun p hp =>
    Nat.le_of_dvd hn1 (eDepthExec_spec hn1 (((mem_primeSupportFinset_iff hn1).mp hp).1).two_le).1
  have hom_cons := indexedRSC5_omega_and_bigOmega_conservation hn1
  have hj_le_B : I.j ≤ I.B := by
    dsimp only [I, indexedRSC5Of]; refine Finset.sum_le_sum fun p _ => ?_
    unfold sqInd natMin; rcases le_or_gt 1 (sqExp _) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
    · rw [Nat.sub_sub_self h.le]
  have h_not_all0 : ¬ (I.k == 0 && I.j == 0 && I.ell == 0) = true := fun hall => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    have hsm := hom_cons.2.2.2.2.2.1; rw [hall.1.1, hall.1.2, hall.2, Nat.zero_sub, smallOmega_eq_card] at hsm
    linarith [show 1 ≤ S.card from Finset.card_pos.mpr ⟨g, hg_mem⟩]
  have hex_lin : 1 ≤ I.k → ∃ p ∈ S, eDepthExec n p = 1 := fun hk1 => by
    dsimp only [I, indexedRSC5Of] at hk1
    obtain ⟨p, hp, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : (∑ q ∈ S, linExp (eDepthExec n q)) ≠ 0)
    exact ⟨p, hp, local_reg_exponent_floors.1 (Nat.pos_of_ne_zero hpos)⟩
  have hex_sq : 1 ≤ I.j → ∃ p ∈ S, 2 ≤ eDepthExec n p := fun hj1 => by
    dsimp only [I, indexedRSC5Of] at hj1
    obtain ⟨p, hp, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : (∑ q ∈ S, sqInd (eDepthExec n q)) ≠ 0)
    exact ⟨p, hp, local_reg_exponent_floors.2.1 (Nat.pos_of_ne_zero hpos)⟩
  have hex_cb : 1 ≤ I.ell → ∃ p ∈ S, 3 ≤ eDepthExec n p ∧ eDepthExec n p % 2 = 1 := fun hl1 => by
    dsimp only [I, indexedRSC5Of] at hl1
    obtain ⟨p, hp, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : (∑ q ∈ S, cbExp (eDepthExec n q)) ≠ 0)
    exact ⟨p, hp, local_reg_exponent_floors.2.2.2 (Nat.pos_of_ne_zero hpos)⟩
  have hex_j0 : 1 ≤ I.j0 → ∃ p ∈ S, 2 ≤ eDepthExec n p ∧ eDepthExec n p % 2 = 0 := fun hj0_pos => by
    have hsum_j0 : (∑ p ∈ S, (sqInd (eDepthExec n p) - sharedInd (eDepthExec n p))) ≠ 0 := fun h0 => by
      have heq : I.j = I.s := by
        dsimp only [I, indexedRSC5Of]
        refine Finset.sum_congr rfl fun p hp => le_antisymm (Nat.le_of_sub_eq_zero ((Finset.sum_eq_zero_iff.mp h0) p hp)) ?_
        unfold sharedInd; calc _ ≤ _ * 1 := Nat.mul_le_mul_left _ (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.2.1
          _ = _ := mul_one _
      have hj0_z : I.j0 = 0 := by rw [hom_cons.2.2.1, heq, Nat.sub_self]
      linarith
    obtain ⟨p, hp, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_j0
    have hsi_pos : 1 ≤ sqInd (eDepthExec n p) := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.zero_sub] at hpos; exact hpos rfl
    have hcb0 : cbExp (eDepthExec n p) = 0 := by
      by_contra hne; have hcb1 := le_antisymm (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).2.2.1 (Nat.pos_of_ne_zero hne)
      unfold sharedInd at hpos; rw [hcb1, mul_one, Nat.sub_self] at hpos; exact hpos rfl
    exact ⟨p, hp, local_reg_exponent_floors.2.2.1 hsi_pos hcb0⟩
  have hex_lt_g : 2 ≤ S.card → ∃ p ∈ S, p < g := fun hc2 => by
    have hpos_era : 0 < (S.erase g).card := by rw [Finset.card_erase_of_mem hg_mem]; linarith [Nat.sub_add_cancel (by linarith : 1 ≤ S.card)]
    obtain ⟨p, hp_era⟩ := Finset.card_pos.mp hpos_era
    exact ⟨p, (Finset.mem_erase.mp hp_era).2, lt_of_le_of_ne (mem_primeSupport_le_gpfOf (Finset.mem_erase.mp hp_era).2) (Finset.mem_erase.mp hp_era).1⟩
  have hsingle_om : S.card = 1 → n = g ^ eDepthExec n g ∧ bigOmega n = eDepthExec n g := fun hc1 => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1; rcases Finset.mem_singleton.mp (ha ▸ hg_mem)
    have hprod := CompositeKnowledgeRules.prod_primePower_eq_self hn1
    change (∏ q ∈ S, q ^ eDepthExec n q) = n at hprod; rw [ha, Finset.prod_singleton] at hprod
    exact ⟨hprod.symm, by rw [bigOmega_eq_sum]; change (∑ q ∈ S, _) = _; rw [ha, Finset.sum_singleton]⟩
  have hpow_goal : ∀ e : ℕ, 1 ≤ e → e ≤ eDepthExec n g → q0 ^ e ≤ n ∧ (n ≤ X → g ≤ irootExec X e) ∧ g ^ e ≤ n :=
    fun e he1 hge => have hgpow := (Nat.pow_le_pow_right hg_pr.pos hge).trans (hpow_le_n g hg_mem)
      ⟨(Nat.pow_le_pow_left hg_q0 e).trans hgpow, fun hnX => (le_irootExec_iff he1).mpr (hgpow.trans hnX), hgpow⟩
  have hmix2_goal : ∀ p ep eg : ℕ, 1 ≤ eg → p ∈ S → p ≠ g → ep ≤ eDepthExec n p → eg ≤ eDepthExec n g →
      q0 ^ ep * q1 ^ eg ≤ n ∧ q0 ^ ep * g ^ eg ≤ n ∧ (n ≤ X → g ≤ irootExec (X / (q0 ^ ep)) eg) := by
    intro p ep eg heg1 hpS hne hep heg
    obtain ⟨hq0_p, hq1_g⟩ := two_distinct_elig_bounds hq (h_elig p hpS) (h_elig g hg_mem) (lt_of_le_of_ne (mem_primeSupport_le_gpfOf hpS) hne)
    have hprod := prod_two_distinct_prime_powers_le hn1 hpS hg_mem hne hep heg
    have hq0g : q0 ^ ep * g ^ eg ≤ n := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq0_p ep)).trans hprod
    exact ⟨(Nat.mul_le_mul (Nat.pow_le_pow_left hq0_p ep) (Nat.pow_le_pow_left hq1_g eg)).trans hprod, hq0g,
           fun hnX => (le_irootExec_iff heg1).mpr ((Nat.le_div_iff_mul_le (pow_pos (by linarith) ep)).mpr (by rw [mul_comm]; exact hq0g.trans hnX))⟩
  have hiroot1 : ∀ Y : ℕ, irootExec Y 1 = Y := fun Y =>
    le_antisymm (by have := (irootExec_spec (X := Y) le_rfl).1; simpa using this) ((le_irootExec_iff le_rfl).mpr (by simp))
  unfold exactSpeciesOf classify5Tuple; rw [ite_eq_right h_not_all0]
  by_cases hjl0 : (I.j == 0 && I.ell == 0) = true
  · rw [ite_eq_left hjl0]; simp only [Bool.and_eq_true, beq_iff_eq] at hjl0
    by_cases hk1 : (I.k == 1) = true
    · rw [ite_eq_left hk1]; dsimp only [speciesMinBirth, speciesGPFMaxBound]
      have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hjl0.1 ▸ hom_cons.1)
      have hcard1 : S.card = 1 := by have := hom_cons.2.2.2.2.2.1; rw [beq_iff_eq.mp hk1, hjl0.1, hjl0.2, hs0, Nat.sub_zero, smallOmega_eq_card] at this; exact this.symm
      have hv1 : eDepthExec n g = 1 := by have := hom_cons.2.2.2.2.2.2; rw [beq_iff_eq.mp hk1, B_eq_zero_of_j_eq_zero hjl0.1, hjl0.2, (hsingle_om hcard1).2] at this; linarith
      have hng : n = g := by rw [(hsingle_om hcard1).1, hv1, pow_one]
      exact ⟨hng ▸ hg_q0, fun hnX => hng ▸ hnX, hng.symm.le⟩
    · rw [ite_eq_right hk1]; dsimp only [speciesMinBirth, speciesGPFMaxBound]
      have hk2 : 2 ≤ I.k := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero fun h0 => h_not_all0 (by simp [h0, hjl0.1, hjl0.2])) (Ne.symm (by simpa using hk1)))
      obtain ⟨p, hpS, hpg⟩ := hex_lt_g (by have := hom_cons.2.2.2.2.1; rw [smallOmega_eq_card] at this; linarith)
      obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 1 1 le_rfl hpS hpg.ne (hv_pos p hpS) (hv_pos g hg_mem)
      exact ⟨by simpa using hb, fun hnX => by simpa [hiroot1] using hmax hnX, by simpa using hq0g⟩
  · rw [ite_eq_right hjl0]
    by_cases hkl0 : (I.k == 0 && I.ell == 0) = true
    · rw [ite_eq_left hkl0]; simp only [Bool.and_eq_true, beq_iff_eq] at hkl0
      have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hkl0.2 ▸ hom_cons.2.1)
      have hv_ge2_all : ∀ p ∈ S, 2 ≤ eDepthExec n p := fun p hp => by
        rcases eq_or_lt_of_le (hv_pos p hp) with he1 | hgt1
        · exfalso; have hlin0 := (Finset.sum_eq_zero_iff.mp (show (∑ q ∈ S, linExp (eDepthExec n q)) = 0 from hkl0.1)) p hp
          rw [← he1] at hlin0; norm_num [linExp, cbExp, natMin] at hlin0
        · exact Nat.succ_le_of_lt hgt1
      by_cases hj1 : (I.j == 1) = true
      · rw [ite_eq_left hj1]
        have hcard1 : S.card = 1 := by have := hom_cons.2.2.2.2.2.1; rw [hkl0.1, beq_iff_eq.mp hj1, hkl0.2, hs0, smallOmega_eq_card] at this; exact this.symm
        by_cases hB1 : (I.B == 1) = true
        · rw [ite_eq_left hB1]; exact hpow_goal 2 (by norm_num) (hv_ge2_all g hg_mem)
        · rw [ite_eq_right hB1]
          have hB_ge2 : 2 ≤ I.B := Nat.succ_le_of_lt (lt_of_le_of_ne (by linarith [beq_iff_eq.mp hj1]) (Ne.symm (by simpa using hB1)))
          exact hpow_goal 4 (by norm_num) (by have := hom_cons.2.2.2.2.2.2; rw [hkl0.1, hkl0.2, (hsingle_om hcard1).2] at this; linarith)
      · rw [ite_eq_right hj1]
        have hj_ge2 : 2 ≤ I.j := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero fun h0 => hjl0 (by simp [h0, hkl0.2])) (Ne.symm (by simpa using hj1)))
        obtain ⟨p, hpS, hpg⟩ := hex_lt_g (by have := hom_cons.2.2.2.2.2.1; rw [hkl0.1, hkl0.2, hs0, Nat.sub_zero, smallOmega_eq_card] at this; linarith)
        obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 2 2 (by norm_num) hpS hpg.ne (hv_ge2_all p hpS) (hv_ge2_all g hg_mem)
        exact ⟨hb, hmax, hq0g⟩
    · rw [ite_eq_right hkl0]
      by_cases hkj0 : (I.k == 0 && I.j0 == 0) = true
      · rw [ite_eq_left hkj0]; simp only [Bool.and_eq_true, beq_iff_eq] at hkj0
        have hl_pos : 1 ≤ I.ell := by
          by_contra hl0; have hl_z := Nat.eq_zero_of_not_pos hl0; have hs_z : I.s = 0 := Nat.eq_zero_of_le_zero (hl_z ▸ hom_cons.2.1)
          have hj_z : I.j = 0 := by have := hom_cons.2.2.1; change I.j0 = I.j - I.s at this; rw [hkj0.2, hs_z, Nat.sub_zero] at this; exact this.symm
          exact h_not_all0 (by simp [hkj0.1, hj_z, hl_z])
        have hv_ge3_all : ∀ p ∈ S, 3 ≤ eDepthExec n p := fun p hp => by
          rcases eq_or_lt_of_le (hv_pos p hp) with he1 | hgt1
          · exfalso; have hlin0 := (Finset.sum_eq_zero_iff.mp (show (∑ q ∈ S, linExp (eDepthExec n q)) = 0 from hkj0.1)) p hp
            rw [← he1] at hlin0; norm_num [linExp, cbExp, natMin] at hlin0
          · exact j0_zero_and_two_le_imp_three_le hn1 hkj0.2 hp (Nat.succ_le_of_lt hgt1)
        by_cases hl1 : (I.ell == 1) = true
        · rw [ite_eq_left hl1]
          have hcard1 : S.card = 1 := by have := hom_cons.2.2.2.2.1; rw [hkj0.1, hkj0.2, beq_iff_eq.mp hl1, smallOmega_eq_card] at this; exact this.symm
          by_cases hs0 : (I.s == 0) = true
          · rw [ite_eq_left hs0]; exact hpow_goal 3 (by norm_num) (hv_ge3_all g hg_mem)
          · rw [ite_eq_right hs0]
            have hB_ge1 : 1 ≤ I.B := le_trans (Nat.pos_of_ne_zero (by simpa using hs0)) (hom_cons.1.trans hj_le_B)
            by_cases hB1 : (I.B == 1) = true
            · rw [ite_eq_left hB1]
              exact hpow_goal 5 (by norm_num) (by have := hom_cons.2.2.2.2.2.2; rw [hkj0.1, beq_iff_eq.mp hB1, beq_iff_eq.mp hl1, (hsingle_om hcard1).2] at this; linarith)
            · rw [ite_eq_right hB1]
              have hB_ge2 : 2 ≤ I.B := Nat.succ_le_of_lt (lt_of_le_of_ne hB_ge1 (Ne.symm (by simpa using hB1)))
              exact hpow_goal 7 (by norm_num) (by have := hom_cons.2.2.2.2.2.2; rw [hkj0.1, beq_iff_eq.mp hl1, (hsingle_om hcard1).2] at this; linarith)
        · rw [ite_eq_right hl1]
          have hl_ge2 : 2 ≤ I.ell := Nat.succ_le_of_lt (lt_of_le_of_ne hl_pos (Ne.symm (by simpa using hl1)))
          obtain ⟨p, hpS, hpg⟩ := hex_lt_g (by have := hom_cons.2.2.2.2.1; rw [smallOmega_eq_card] at this; linarith)
          obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 3 3 (by norm_num) hpS hpg.ne (hv_ge3_all p hpS) (hv_ge3_all g hg_mem)
          exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans hb, hmax, hq0g⟩
      · rw [ite_eq_right hkj0]
        by_cases hl0 : (I.ell == 0) = true
        · rw [ite_eq_left hl0]; dsimp only [speciesMinBirth, speciesGPFMaxBound]; have hl_z := beq_iff_eq.mp hl0
          rcases eq_or_lt_of_le (hv_pos g hg_mem) with hvg1 | hvg_gt1
          · obtain ⟨p, hpS, hp2⟩ := hex_sq (Nat.pos_of_ne_zero fun hj0 => hjl0 (by simp [hj0, hl_z]))
            obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 2 1 le_rfl hpS (fun h : p = g => by subst h; linarith) hp2 (by linarith)
            exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans (by simpa [pow_one] using hb),
                   fun hnX => by rw [natMax_eq_max]; have hmx := hmax hnX; rw [hiroot1] at hmx; exact hmx.trans (le_max_left _ _),
                   (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans (by simpa [pow_one] using hq0g)⟩
          · obtain ⟨p, hpS, hp1⟩ := hex_lin (Nat.pos_of_ne_zero fun hk0 => hkl0 (by simp [hk0, hl_z]))
            obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 1 2 (by norm_num) hpS (fun h : p = g => by subst h; linarith) (by linarith) (Nat.succ_le_of_lt hvg_gt1)
            exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans (by simpa [pow_one] using hb),
                   fun hnX => by rw [natMax_eq_max]; have hmx := hmax hnX; rw [pow_one] at hmx; exact hmx.trans (le_max_right _ _),
                   (Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans (by simpa [pow_one] using hq0g)⟩
        · rw [ite_eq_right hl0]; have hl_pos : 1 ≤ I.ell := Nat.pos_of_ne_zero (by simpa using hl0)
          by_cases hj0_b : (I.j0 == 0) = true
          · rw [ite_eq_left hj0_b]; dsimp only [speciesMinBirth, speciesGPFMaxBound]; have hj0_z := beq_iff_eq.mp hj0_b
            rcases eq_or_lt_of_le (hv_pos g hg_mem) with hvg1 | hvg_gt1
            · obtain ⟨p, hpS, hp3, _⟩ := hex_cb hl_pos
              obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 3 1 le_rfl hpS (fun h : p = g => by subst h; linarith) hp3 (by linarith)
              exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans (by simpa [pow_one] using hb),
                     fun hnX => by rw [natMax_eq_max]; have hmx := hmax hnX; rw [hiroot1] at hmx; exact hmx.trans (le_max_left _ _),
                     (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans (by simpa [pow_one] using hq0g)⟩
            · obtain ⟨p, hpS, hp1⟩ := hex_lin (Nat.pos_of_ne_zero fun hk0 => hkj0 (by simp [hk0, hj0_z]))
              obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 1 3 (by norm_num) hpS (fun h : p = g => by subst h; linarith) (by linarith)
                (j0_zero_and_two_le_imp_three_le hn1 hj0_z hg_mem (Nat.succ_le_of_lt hvg_gt1))
              exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans (by simpa [pow_one] using hb),
                     fun hnX => by rw [natMax_eq_max]; have hmx := hmax hnX; rw [pow_one] at hmx; exact hmx.trans (le_max_right _ _),
                     (Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans (by simpa [pow_one] using hq0g)⟩
          · rw [ite_eq_right hj0_b]; have hj0_pos : 1 ≤ I.j0 := Nat.pos_of_ne_zero (by simpa using hj0_b)
            by_cases hk0_b : (I.k == 0) = true
            · rw [ite_eq_left hk0_b]; dsimp only [speciesMinBirth, speciesGPFMaxBound]
              have hk_z : (∑ q ∈ S, linExp (eDepthExec n q)) = 0 := beq_iff_eq.mp hk0_b
              set vg := eDepthExec n g
              have hvg2 : 2 ≤ vg := by
                rcases eq_or_lt_of_le (hv_pos g hg_mem) with he1 | hgt1
                · exfalso; have hlin0 := (Finset.sum_eq_zero_iff.mp hk_z) g hg_mem; rw [← he1] at hlin0; norm_num [linExp, cbExp, natMin] at hlin0
                · exact Nat.succ_le_of_lt hgt1
              rcases Nat.mod_two_eq_zero_or_one vg with hvg_ev | hvg_od
              · obtain ⟨p, hpS, hp3, _⟩ := hex_cb hl_pos
                obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 3 2 (by norm_num) hpS (fun h : p = g => by subst h; linarith) hp3 hvg2
                exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans hb,
                       fun hnX => by rw [natMax_eq_max]; exact (hmax hnX).trans (le_max_left _ _),
                       (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans hq0g⟩
              · have hvg3 : 3 ≤ vg := by rcases eq_or_lt_of_le hvg2 with he2 | hgt2; (rw [← he2] at hvg_od; norm_num at hvg_od); exact Nat.succ_le_of_lt hgt2
                obtain ⟨p, hpS, hp2, _⟩ := hex_j0 hj0_pos
                obtain ⟨hb, hq0g, hmax⟩ := hmix2_goal p 2 3 (by norm_num) hpS (fun h : p = g => by subst h; linarith) hp2 hvg3
                exact ⟨(Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans hb,
                       fun hnX => by rw [natMax_eq_max]; exact (hmax hnX).trans (le_max_right _ _),
                       (Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans hq0g⟩
            · rw [ite_eq_right hk0_b]; dsimp only [speciesMinBirth, speciesGPFMaxBound]
              obtain ⟨p1, hp1S, he1⟩ := hex_lin (Nat.pos_of_ne_zero (by simpa using hk0_b))
              obtain ⟨p2, hp2S, he2, _⟩ := hex_j0 hj0_pos; obtain ⟨p3, hp3S, he3, _⟩ := hex_cb hl_pos
              have hne12 : p1 ≠ p2 := fun h => by subst h; linarith
              have hne13 : p1 ≠ p3 := fun h => by subst h; linarith
              have hne23 : p2 ≠ p3 := fun h => by subst h; linarith
              have hbirth : q0 ^ 3 * q1 ^ 2 * q2 ≤ n :=
                (three_distinct_elig_prod_bound hq (h_elig p1 hp1S) (h_elig p2 hp2S) (h_elig p3 hp3S) hne12 hne13 hne23).trans
                  (by simpa using prod_three_distinct_prime_powers_le hn1 hp1S hp2S hp3S hne12 hne13 hne23 (show 1 ≤ eDepthExec n p1 by linarith) he2 he3)
              set vg := eDepthExec n g
              have hnm_32 : natMin (q0 ^ 3 * q1 ^ 2) (q0 ^ 2 * q1 ^ 3) = q0 ^ 3 * q1 ^ 2 := by
                rw [Topologies.Domains.NaturalNumbers.natMin_eq_min]; apply min_eq_left
                have := Nat.mul_le_mul_left (q0 ^ 2 * q1 ^ 2) hq.2.1.le
                linarith [show q0 ^ 3 * q1 ^ 2 = q0 ^ 2 * q1 ^ 2 * q0 by ring, show q0 ^ 2 * q1 ^ 3 = q0 ^ 2 * q1 ^ 2 * q1 by ring]
              have htwo_pair : ∀ u v eu ev : ℕ, u ∈ S → v ∈ S → u ≠ v → eu ≤ ev → q0 ^ ev * q1 ^ eu ≤ u ^ eu * v ^ ev := by
                intro u v eu ev huS hvS huv heuv; rcases lt_or_gt_of_ne huv with hlt | hgt
                · obtain ⟨bq0, bq1⟩ := two_distinct_elig_bounds hq (h_elig u huS) (h_elig v hvS) hlt
                  obtain ⟨d, rfl⟩ : ∃ d, ev = eu + d := ⟨ev - eu, by rw [add_comm, Nat.sub_add_cancel heuv]⟩
                  have hd := Nat.mul_le_mul_left (q0 ^ eu * q1 ^ eu) (Nat.pow_le_pow_left hq.2.1.le d)
                  exact (show q0 ^ (eu + d) * q1 ^ eu ≤ q0 ^ eu * q1 ^ (eu + d) by
                    linarith [show q0 ^ (eu + d) * q1 ^ eu = q0 ^ eu * q1 ^ eu * q0 ^ d by ring, show q0 ^ eu * q1 ^ (eu + d) = q0 ^ eu * q1 ^ eu * q1 ^ d by ring]).trans
                    (Nat.mul_le_mul (Nat.pow_le_pow_left bq0 eu) (Nat.pow_le_pow_left bq1 _))
                · obtain ⟨bq0, bq1⟩ := two_distinct_elig_bounds hq (h_elig v hvS) (h_elig u huS) hgt
                  exact (Nat.mul_le_mul (Nat.pow_le_pow_left bq0 ev) (Nat.pow_le_pow_left bq1 eu)).trans (by ring_nf; exact le_rfl)
              rcases eq_or_lt_of_le (hv_pos g hg_mem) with hvg1 | hvg_gt1
              · have hp23g := prod_three_distinct_prime_powers_le hn1 hp2S hp3S hg_mem hne23 (fun h : p2 = g => by subst h; linarith) (fun h : p3 = g => by subst h; linarith) he2 he3 (show 1 ≤ vg by linarith)
                have h72g : (q0 ^ 3 * q1 ^ 2) * g ≤ n := (Nat.mul_le_mul_right g (htwo_pair p2 p3 2 3 hp2S hp3S hne23 (by norm_num))).trans (by simpa using hp23g)
                refine ⟨hbirth, fun hnX => ?_, (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans h72g⟩
                rw [natMax_eq_max, hnm_32]
                exact ((Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 2))).mpr (by rw [mul_comm]; exact h72g.trans hnX)).trans (le_max_left _ _)
              · have hvg2 : 2 ≤ vg := Nat.succ_le_of_lt hvg_gt1
                rcases Nat.mod_two_eq_zero_or_one vg with hvg_ev | hvg_od
                · have hp13g2 := prod_three_distinct_prime_powers_le hn1 hp1S hp3S hg_mem hne13 (fun h : p1 = g => by subst h; linarith) (fun h : p3 = g => by subst h; linarith) (show 1 ≤ eDepthExec n p1 by linarith) he3 hvg2
                  have h24g2 : (q0 ^ 3 * q1) * g ^ 2 ≤ n := (Nat.mul_le_mul_right _ (by simpa using htwo_pair p1 p3 1 3 hp1S hp3S hne13 (by norm_num))).trans (by simpa using hp13g2)
                  refine ⟨hbirth, fun hnX => ?_, (Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans ((Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans h24g2)⟩
                  rw [natMax_eq_max, natMax_eq_max]
                  exact (((le_irootExec_iff (by norm_num)).mpr ((Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by linarith) 3) (by linarith))).mpr (by rw [mul_comm]; exact h24g2.trans hnX))).trans (le_max_left _ _)).trans (le_max_right _ _)
                · have hvg3 : 3 ≤ vg := by rcases eq_or_lt_of_le hvg2 with heq2 | hgt2; (rw [← heq2] at hvg_od; norm_num at hvg_od); exact Nat.succ_le_of_lt hgt2
                  have hp12g3 := prod_three_distinct_prime_powers_le hn1 hp1S hp2S hg_mem hne12 (fun h : p1 = g => by subst h; linarith) (fun h : p2 = g => by subst h; linarith) (show 1 ≤ eDepthExec n p1 by linarith) he2 hvg3
                  have h12g3 : (q0 ^ 2 * q1) * g ^ 3 ≤ n := (Nat.mul_le_mul_right _ (by simpa using htwo_pair p1 p2 1 2 hp1S hp2S hne12 (by norm_num))).trans (by simpa using hp12g3)
                  refine ⟨hbirth, fun hnX => ?_, (Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans ((Topologies.Domains.NaturalNumbers.natMin_le_right _ _).trans h12g3)⟩
                  rw [natMax_eq_max, natMax_eq_max]
                  exact (((le_irootExec_iff (by norm_num)).mpr ((Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by linarith) 2) (by linarith))).mpr (by rw [mul_comm]; exact h12g3.trans hnX))).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem speciesGPFMaxBound_sound {q0 q1 q2 X n : ℕ}
    (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2) (hn2 : 2 ≤ n) (hnX : n ≤ X)
    (h_elig : ∀ p ∈ primeSupportFinset n, p = q0 ∨ p = q1 ∨ q2 ≤ p) :
    let sp := exactSpeciesOf n
    speciesMinBirth sp q0 q1 q2 ≤ n ∧ gpfOf n ≤ speciesGPFMaxBound sp q0 q1 q2 X := by
  have hm := master_species_bounds_core (X := X) hq hn2 h_elig
  exact ⟨hm.1, hm.2.1 hnX⟩

theorem fixedGPFSpeciesMin_and_physical_radius_clipping
    {n M R A_min B_min : ℕ} (S : Finset ℕ) (hn2 : 2 ≤ n) :
    let sp := exactSpeciesOf n; let g := gpfOf n; let Ω := bigOmega n
    fixedGPFSpeciesMinGeneral sp g Ω ≤ n ∧ (n % 2 = 1 → fixedGPFSpeciesMinOdd sp g Ω ≤ n) ∧
    (R ≤ M → A_min ≤ M - R → B_min ≤ M + R → R ∈ speciesClippedRadiusWindow M A_min B_min) ∧
    (2 * M < A_min + B_min → ¬ (R ≤ M ∧ A_min ≤ M - R ∧ B_min ≤ M + R)) ∧
    S.card = ∑ g_lo ∈ S.image (fun r => gpfOf (M - r)), (lowerEndpointGPFFiber M S g_lo).card := by
  have hn1 : 1 ≤ n := by linarith
  have helig_gen : ∀ p ∈ primeSupportFinset n, p = 2 ∨ p = 3 ∨ 5 ≤ p := fun p hp => by
    obtain ⟨hp_pr, _⟩ := (mem_primeSupportFinset_iff hn1).mp hp
    rcases lt_or_ge p 5 with hlt5 | hge5
    · have := hp_pr.two_le; interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact False.elim ((by norm_num : ¬ Nat.Prime 4) hp_pr)
    · exact Or.inr (Or.inr hge5)
  have hgen_core := (master_species_bounds_core (q0 := 2) (q1 := 3) (q2 := 5) (X := n) ⟨le_rfl, by norm_num, by norm_num⟩ hn2 helig_gen).2.2
  have hgen : fixedGPFSpeciesMinGeneral (exactSpeciesOf n) (gpfOf n) (bigOmega n) ≤ n := by
    cases hsp : exactSpeciesOf n <;> rw [hsp] at hgen_core <;> dsimp only [fixedGPFSpeciesMinGeneral] at hgen_core ⊢ <;>
      first | exact hgen_core | exact (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans hgen_core
  have hodd : n % 2 = 1 → fixedGPFSpeciesMinOdd (exactSpeciesOf n) (gpfOf n) (bigOmega n) ≤ n := fun hn_odd => by
    have helig_odd : ∀ p ∈ primeSupportFinset n, p = 3 ∨ p = 5 ∨ 7 ≤ p := fun p hp => by
      obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hp
      have hne2 : p ≠ 2 := fun h2 => by linarith [Nat.mod_eq_zero_of_dvd (h2 ▸ hp_dvd)]
      rcases lt_or_ge p 7 with hlt7 | hge7
      · have := hp_pr.two_le; interval_cases p <;> first | exact False.elim (hne2 rfl) | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact absurd hp_pr (by norm_num)
      · exact Or.inr (Or.inr hge7)
    have hodd_core := (master_species_bounds_core (q0 := 3) (q1 := 5) (q2 := 7) (X := n) ⟨by norm_num, by norm_num, by norm_num⟩ hn2 helig_odd).2.2
    cases hsp : exactSpeciesOf n <;> rw [hsp] at hodd_core <;> dsimp only [fixedGPFSpeciesMinOdd] at hodd_core ⊢ <;>
      first | exact hodd_core | exact (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans hodd_core
  refine ⟨hgen, hodd, fun hRM hA hB => ?_, fun hgt ⟨hRM, _, _⟩ => by linarith [Nat.sub_add_cancel hRM],
          Finset.card_eq_sum_card_image (fun r => gpfOf (M - r)) S⟩
  unfold speciesClippedRadiusWindow; rw [Finset.mem_Icc, natMax_eq_max]
  exact ⟨max_le (Nat.zero_le R) (Nat.sub_le_iff_le_add'.mpr hB), Nat.le_sub_of_add_le (by linarith [Nat.sub_add_cancel hRM])⟩

theorem fixedBase_species_progression_gap_and_power_step
    {B e p q₁ q₂ : ℕ} (hB : 1 ≤ B) (he : 1 ≤ e) (hp : 1 ≤ p) (hq : 1 ≤ q₁ ∧ q₁ < q₂) :
    B * q₂ ^ e - B * q₁ ^ e = B * (q₂ ^ e - q₁ ^ e) ∧ B * q₂ ^ e - B * q₁ ^ e - 1 = B * (q₂ ^ e - q₁ ^ e) - 1 ∧
    p * q₂ - p * q₁ - 1 = p * (q₂ - q₁) - 1 ∧ q₂ ^ (e + 1) - q₂ ^ e = q₂ ^ e * (q₂ - 1) := by
  have _ : True := by have _ := hB; have _ := he; have _ := hp; have _ := hq; trivial
  exact ⟨(Nat.mul_sub_left_distrib B _ _).symm, congrArg (· - 1) (Nat.mul_sub_left_distrib B _ _).symm,
    congrArg (· - 1) (Nat.mul_sub_left_distrib p q₂ q₁).symm,
    (congrArg₂ (· - ·) (pow_succ q₂ e) (mul_one (q₂ ^ e)).symm).trans (Nat.mul_sub_left_distrib _ _ _).symm⟩

theorem composite_rough_gpfCofactor_ge_stage_next {W_s q_next n : ℕ}
    (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
    (h_cop : Nat.Coprime n W_s) (hc : CompositeKnowledgeRules.IsProperComposite n) :
    q_next ≤ gpfCofactor n ∧ q_next ≤ gpfOf n := by
  obtain ⟨hm2, _, _⟩ := gpf_quotient_zone_bijection hc le_rfl; obtain ⟨hp_pr, hp_dvd, hmul, _⟩ := gpfOf_prime_and_dvd hc.1
  have hp_ndvd : ¬ (gpfOf n ∣ W_s) := fun hd => hp_pr.not_dvd_one (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hd)
  have hmin_m_pr : Nat.Prime (gpfCofactor n).minFac := Nat.minFac_prime (by linarith)
  have hmin_dvd_n : (gpfCofactor n).minFac ∣ n := Eq.subst (motive := ((gpfCofactor n).minFac ∣ ·)) hmul (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
  exact ⟨(hq_min _ hmin_m_pr fun hd => hmin_m_pr.not_dvd_one (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hmin_dvd_n hd)).trans
    (Nat.le_of_dvd (by linarith) (Nat.minFac_dvd _)), hq_min _ hp_pr hp_ndvd⟩

theorem gpfFiber_pairwise_disjoint {W : Finset ℕ} {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    Disjoint (W.filter (fun n => gpfOf n = q₁)) (W.filter (fun n => gpfOf n = q₂)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)

theorem bigOmega_two_factor_unique {n : ℕ} (hn2 : 2 ≤ n) :
    bigOmega n = 2 ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ n = p * q := by
  refine ⟨fun hom2 => ?_, by rintro ⟨p, q, hp, hq, _, rfl⟩; rw [bigOmega_mul_prime_gpf hp hq.pos, bigOmega_prime_eq_one hq]⟩
  obtain ⟨hg_pr, _, hmul, _⟩ := gpfOf_prime_and_dvd hn2
  have hp1 : 1 ≤ gpfCofactor n := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
  have hp_ne1 : gpfCofactor n ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; linarith [bigOmega_prime_eq_one (show Nat.Prime n from hmul ▸ hg_pr)]
  have hom_m := bigOmega_mul_prime_gpf hg_pr hp1; rw [hmul, hom2] at hom_m
  have hp_pr : Nat.Prime (gpfCofactor n) := bigOmega_eq_one_imp_prime (Nat.succ_le_of_lt (lt_of_le_of_ne hp1 hp_ne1.symm)) (by linarith)
  exact ⟨gpfCofactor n, gpfOf n, hp_pr, hg_pr, mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (by linarith)).mpr
    ⟨hp_pr, Eq.subst (motive := (gpfCofactor n ∣ ·)) hmul (dvd_mul_left _ _)⟩), by rw [mul_comm]; exact hmul.symm⟩

theorem isPurePk_two_iff {n : ℕ} (hn2 : 2 ≤ n) :
    IsPurePk 2 n ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ n = p * q := by
  refine ⟨fun hpk => ?_, ?_⟩
  · have hom_c := indexedRSC5_omega_and_bigOmega_conservation (by linarith : 1 ≤ n)
    have hom2 : bigOmega n = 2 := by have := hom_c.2.2.2.2.2.2; rw [hpk.2.1, B_eq_zero_of_j_eq_zero hpk.2.2.1, hpk.2.2.2] at this; exact this.symm
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := (bigOmega_two_factor_unique hn2).mp hom2
    refine ⟨p, q, hp, hq, lt_of_le_of_ne hpq fun heq => ?_, rfl⟩; subst heq
    have hs : primeSupportFinset (p * p) = {p} := by
      ext r; rw [Finset.mem_singleton, mem_primeSupportFinset_iff (Nat.mul_pos hp.pos hp.pos)]
      exact ⟨fun ⟨hr, hd⟩ => (hr.dvd_mul.mp hd).elim (fun h => (Nat.prime_dvd_prime_iff_eq hr hp).mp h) (fun h => (Nat.prime_dvd_prime_iff_eq hr hp).mp h),
             by rintro rfl; exact ⟨hp, dvd_mul_right _ _⟩⟩
    have hv : eDepthExec (p * p) p = 2 := by rw [eDepthExec_mul hp.pos hp.pos hp, eDepthExec_prime_eq hp hp, ite_eq_left rfl]
    have hk := hpk.2.1; dsimp only [indexedRSC5Of] at hk; rw [hs, Finset.sum_singleton, hv] at hk; norm_num [linExp, cbExp, natMin] at hk
  · rintro ⟨p, q, hp, hq, hlt, rfl⟩; have hm1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
    have hs : primeSupportFinset (p * q) = {p, q} := by
      ext r; rw [Finset.mem_insert, Finset.mem_singleton, mem_primeSupportFinset_iff hm1]
      exact ⟨fun ⟨hr, hd⟩ => (hr.dvd_mul.mp hd).elim (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)) (fun h => Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)),
             fun h => h.elim (by rintro rfl; exact ⟨hp, dvd_mul_right _ _⟩) (by rintro rfl; exact ⟨hq, dvd_mul_left _ _⟩)⟩
    have hvp : eDepthExec (p * q) p = 1 := by rw [eDepthExec_mul hp.pos hq.pos hp, eDepthExec_prime_eq hp hp, eDepthExec_prime_eq hq hp, ite_eq_left rfl, ite_eq_right hlt.ne, add_zero]
    have hvq : eDepthExec (p * q) q = 1 := by rw [eDepthExec_mul hp.pos hq.pos hq, eDepthExec_prime_eq hp hq, eDepthExec_prime_eq hq hq, ite_eq_right hlt.ne.symm, ite_eq_left rfl, zero_add]
    exact ⟨hm1, by dsimp only [indexedRSC5Of]; rw [hs, Finset.sum_pair hlt.ne, hvp, hvq]; rfl,
      by dsimp only [indexedRSC5Of]; rw [hs, Finset.sum_pair hlt.ne, hvp, hvq]; rfl,
      by dsimp only [indexedRSC5Of]; rw [hs, Finset.sum_pair hlt.ne, hvp, hvq]; rfl⟩

theorem gpf_stage_semiprime_creation_count {p_n q : ℕ} (hp : Nat.Prime p_n)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p_n q) :
    let S_n := (Finset.Icc 2 p_n).filter Nat.Prime
    let mixedGPFq := (Finset.Icc 2 (q * q)).filter (fun m => IsPurePk 2 m ∧ gpfOf m = q)
    let allOmega2GPFq := (Finset.Icc 2 (q * q)).filter (fun m => bigOmega m = 2 ∧ gpfOf m = q)
    mixedGPFq = S_n.image (fun p_i => p_i * q) ∧ mixedGPFq.card = S_n.card ∧
    allOmega2GPFq = insert (q * q) mixedGPFq ∧ allOmega2GPFq.card = S_n.card + 1 := by
  have _ := hp; dsimp only; have hq_pr : Nat.Prime q := hq_next.1
  set S_n := (Finset.Icc 2 p_n).filter Nat.Prime
  set mixedGPFq := (Finset.Icc 2 (q * q)).filter (fun m => IsPurePk 2 m ∧ gpfOf m = q)
  set allOmega2GPFq := (Finset.Icc 2 (q * q)).filter (fun m => bigOmega m = 2 ∧ gpfOf m = q)
  have hqq_not_pk : ¬ IsPurePk 2 (q * q) := fun hpk => by
    obtain ⟨a, b, ha, _, _, heq⟩ := (isPurePk_two_iff (by nlinarith [hq_pr.two_le])).mp hpk
    rcases (Nat.prime_dvd_prime_iff_eq ha hq_pr).mp (ha.dvd_of_dvd_pow ⟨b, by rw [sq, heq]⟩); nlinarith [hq_pr.pos]
  have hmix_eq : mixedGPFq = S_n.image (fun p_i => p_i * q) := by
    ext m; dsimp only [mixedGPFq, S_n]; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨by rintro ⟨⟨hm2, _⟩, hpk2, hgpf⟩
               obtain ⟨p_i, b, hpi_pr, hb_pr, hlt, rfl⟩ := (isPurePk_two_iff hm2).mp hpk2
               rcases (minFac_and_gpfOf_semiprime hpi_pr hb_pr hlt.le).2.symm.trans hgpf
               exact ⟨p_i, ⟨⟨hpi_pr.two_le, by by_contra hgt; exact hq_next.2.2 p_i (Nat.lt_of_not_ge hgt) hlt hpi_pr⟩, hpi_pr⟩, rfl⟩,
            by rintro ⟨p_i, ⟨⟨_, hpi_le_pn⟩, hpi_pr⟩, rfl⟩
               have hlt : p_i < q := lt_of_le_of_lt hpi_le_pn hq_next.2.1; have hm2 : 2 ≤ p_i * q := by nlinarith [hpi_pr.two_le, hq_pr.two_le]
               exact ⟨⟨hm2, Nat.mul_le_mul_right q hlt.le⟩, (isPurePk_two_iff hm2).mpr ⟨p_i, q, hpi_pr, hq_pr, hlt, rfl⟩, (minFac_and_gpfOf_semiprime hpi_pr hq_pr hlt.le).2⟩⟩
  have hmix_card : mixedGPFq.card = S_n.card := by
    rw [hmix_eq, Finset.card_image_of_injective _ (fun _ _ hxy => mul_right_cancel₀ hq_pr.ne_zero hxy)]
  have hall_eq : allOmega2GPFq = insert (q * q) mixedGPFq := by
    ext m; dsimp only [allOmega2GPFq, mixedGPFq]; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by rintro ⟨⟨hm2, hm_hi⟩, hom2, hgpf⟩
               obtain ⟨p_i, b, hpi_pr, hb_pr, hle, rfl⟩ := (bigOmega_two_factor_unique hm2).mp hom2
               rcases (minFac_and_gpfOf_semiprime hpi_pr hb_pr hle).2.symm.trans hgpf
               exact (eq_or_lt_of_le hle).elim (fun h => Or.inl (by rw [h]))
                 (fun hlt => Or.inr ⟨⟨hm2, hm_hi⟩, (isPurePk_two_iff hm2).mpr ⟨p_i, q, hpi_pr, hq_pr, hlt, rfl⟩, hgpf⟩),
            by rintro (rfl | ⟨⟨hm2, hm_hi⟩, hpk2, hgpf⟩)
               · have hqq2 : 2 ≤ q * q := by nlinarith [hq_pr.two_le]
                 exact ⟨⟨hqq2, le_rfl⟩, (bigOmega_two_factor_unique hqq2).mpr ⟨q, q, hq_pr, hq_pr, le_rfl, rfl⟩, (minFac_and_gpfOf_semiprime hq_pr hq_pr le_rfl).2⟩
               · obtain ⟨p_i, b, hpi_pr, hb_pr, hlt, rfl⟩ := (isPurePk_two_iff hm2).mp hpk2
                 exact ⟨⟨hm2, hm_hi⟩, (bigOmega_two_factor_unique hm2).mpr ⟨p_i, b, hpi_pr, hb_pr, hlt.le, rfl⟩, hgpf⟩⟩
  have hqq_not : q * q ∉ mixedGPFq := fun hmem => hqq_not_pk (Finset.mem_filter.mp hmem).2.1
  exact ⟨hmix_eq, hmix_card, hall_eq, by rw [hall_eq, Finset.card_insert_of_notMem hqq_not, hmix_card]⟩

theorem scopedCarrier_speciesBirth_and_gpfMax_clip {A q0 q1 q2 X : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2)
    (h_elig : ∀ n ∈ S.carrier, n ≤ X ∧ ∀ p ∈ primeSupportFinset n, p = q0 ∨ p = q1 ∨ q2 ≤ p)
    (sp : ExactSpecies14) :
    (X < speciesMinBirth sp q0 q1 q2 → S.speciesFiber sp = ∅) ∧
    (∀ n ∈ S.speciesFiber sp, (S.sampleAt n).gpfDivisor ≤ speciesGPFMaxBound sp q0 q1 q2 X) := by
  refine ⟨fun hlt => ?_, fun n hn => ?_⟩
  · rw [S.h_species, Finset.eq_empty_iff_forall_notMem]; intro n hn; obtain ⟨hnC, hsp_eq⟩ := Finset.mem_filter.mp hn
    have hb := (speciesGPFMaxBound_sound hq (S.h_pos n hnC) (h_elig n hnC).1 (h_elig n hnC).2).1
    rw [hsp_eq] at hb; linarith [(h_elig n hnC).1]
  · rw [S.h_species] at hn; obtain ⟨hnC, hsp_eq⟩ := Finset.mem_filter.mp hn
    have hg := (speciesGPFMaxBound_sound hq (S.h_pos n hnC) (h_elig n hnC).1 (h_elig n hnC).2).2
    rw [hsp_eq] at hg; rw [S.h_sample]; exact hg

theorem gpfOf_eq_gpfMaxPrime (n : ℕ) :
    gpfOf n = FlickerWaveform.ExactFlicker.gpfMaxPrime n := rfl

theorem gpfAttachmentModeOf_and_windowGPFMax_spec {n : ℕ} (W : Finset ℕ) :
    (n ≤ 1 → gpfAttachmentModeOf n = .UnitNeutral) ∧
    (2 ≤ n → (gpfAttachmentModeOf n = .PrimeSource ↔
      n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)) ∧
    (2 ≤ n → ¬ Nat.Prime n → (gpfAttachmentModeOf n = .LinearPAttach ↔
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n) = 1)) ∧
    (2 ≤ n → (gpfAttachmentModeOf n = .SelfPowerLift ↔
      2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n))) ∧
    (∀ x ∈ W, gpfOf x ≤ windowGPFMax W) := by
  refine ⟨fun hn1 => by unfold gpfAttachmentModeOf; rw [ble_true_iff_local.mpr hn1]; simp,
    fun hn2 => ?_, fun hn2 hnp => ?_, fun hn2 => ?_, fun x hx => Finset.le_sup (f := gpfOf) hx⟩
  · unfold gpfAttachmentModeOf; rw [ble_false_iff_local.mpr (by linarith), ← gpfCofactor_eq_one_iff_prime hn2]
    cases hc1 : gpfCofactor n == 1
    · cases hv1 : eDepthExec n (gpfOf n) == 1 <;> simp [beq_eq_false_iff_ne.mp hc1]
    · simp [beq_iff_eq.mp hc1]
  · have hc_ne1 : (gpfCofactor n == 1) = false :=
      beq_false_of_ne fun h1 => hnp ((gpfCofactor_eq_one_iff_prime hn2).mp h1)
    unfold gpfAttachmentModeOf; rw [ble_false_iff_local.mpr (by linarith), hc_ne1]
    cases hv1 : eDepthExec n (gpfOf n) == 1
    · simp [beq_eq_false_iff_ne.mp hv1]
    · simp [beq_iff_eq.mp hv1]
  · obtain ⟨hg_pr, hg_dvd, _, _⟩ := gpfOf_prime_and_dvd hn2
    obtain ⟨_, hnotv⟩ := eDepthExec_spec (by linarith : 1 ≤ n) hg_pr.two_le
    have hv_pos : 1 ≤ eDepthExec n (gpfOf n) := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnotv; exact hnotv hg_dvd
    unfold gpfAttachmentModeOf; rw [ble_false_iff_local.mpr (by linarith)]
    cases hc1 : gpfCofactor n == 1
    · cases hv1 : eDepthExec n (gpfOf n) == 1
      · simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hv_pos (Ne.symm (beq_eq_false_iff_ne.mp hv1)))
      · rw [beq_iff_eq.mp hv1]; simp
    · have hn_pr : Nat.Prime n := (gpfCofactor_eq_one_iff_prime hn2).mp (beq_iff_eq.mp hc1)
      have hg_eq : gpfOf n = n := (hn_pr.eq_one_or_self_of_dvd _ hg_dvd).resolve_left hg_pr.ne_one
      rw [hg_eq, eDepthExec_prime_eq hn_pr hn_pr, ite_eq_left rfl]; simp

end

end ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
