module

public import Goldbach.Research.PairedContinuation.NativeOwnerSpeciesClips

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open ExactSpecies.PrimeEX.PrimeExDefinitions (local_primeEx_reconstruct_and_exclusivity)
open LimitsAndBounds.GPFownershipRules
  (gpfOf speciesGPFMaxBound gpfOf_mul_transfer_and_dual_depth_envelope
    bigOmega_prime_eq_one bigOmega_eq_one_imp_prime gpfOf_prime_and_dvd
    mem_primeSupportFinset_iff mem_primeSupport_le_gpfOf
    bigOmega_two_factor_unique minFac_and_gpfOf_semiprime)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)

noncomputable section

/-- All elementary square blocks and odd-power contributors remain in the height. -/
def nativeRSCMass (z : IndexedRSC5Tuple) : ℕ := z.k + 2 * z.B + 3 * z.ell

theorem nativeRSCMass_eq_depth (n : ℕ) : nativeRSCMass (indexedRSC5Of n) = bigOmega n := by
  dsimp only [nativeRSCMass, indexedRSC5Of]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold bigOmega
  exact Finset.sum_congr rfl (fun _ _ => (local_primeEx_reconstruct_and_exclusivity _).1)

theorem nativeRSCMass_lpf_gpf_envelope {n : ℕ} (hn : 2 ≤ n) :
    n.minFac ^ nativeRSCMass (indexedRSC5Of n) ≤ n ∧
      n ≤ gpfOf n ^ nativeRSCMass (indexedRSC5Of n) := by
  rw [nativeRSCMass_eq_depth]
  exact (gpfOf_mul_transfer_and_dual_depth_envelope hn hn hn).2

/-- The native height distinguishes composite endpoints without a prime test. -/
theorem nativeRSCMass_ge_two_iff {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ nativeRSCMass (indexedRSC5Of n) ↔ ¬ n.Prime := by
  rw [nativeRSCMass_eq_depth]
  constructor
  · intro hd hp
    rw [bigOmega_prime_eq_one hp] at hd
    exact (by norm_num : ¬ 2 ≤ 1) hd
  · intro hc
    have hpos : 0 < bigOmega n := by
      by_contra h
      have hz := Nat.eq_zero_of_not_pos h
      have hbound := (gpfOf_mul_transfer_and_dual_depth_envelope hn hn hn).2.2
      rw [hz, pow_zero] at hbound
      linarith
    by_contra h
    have hone : bigOmega n = 1 := by linarith
    exact hc (bigOmega_eq_one_imp_prime hn hone)

/-- The GPF height raises the exclusive lower cofactor endpoint. -/
def nativeRSCLowerClip (M ell g : ℕ) (z : IndexedRSC5Tuple) : ℕ :=
  max (max ell (M / ell + 1) - 1) ((2 * M - g ^ nativeRSCMass z - 1) / ell)

/-- The LPF height tightens the upper endpoint while retaining every earlier species clip. -/
def nativeRSCUpperClip (M ell p : ℕ) (z : IndexedRSC5Tuple) : ℕ :=
  min (nativeOwnerSpeciesUpper M ell p (classify5Tuple z))
    ((2 * M - p ^ nativeRSCMass z) / ell)

theorem nativeRSCLowerClip_ge_previous (M ell g : ℕ) (z : IndexedRSC5Tuple) :
    max ell (M / ell + 1) - 1 ≤ nativeRSCLowerClip M ell g z := le_max_left _ _

theorem nativeRSCUpperClip_le_previous (M ell p : ℕ) (z : IndexedRSC5Tuple) :
    nativeRSCUpperClip M ell p z ≤ nativeOwnerSpeciesUpper M ell p (classify5Tuple z) :=
  min_le_left _ _

theorem native_reflection_upper_clip {E ell k d : ℕ} (hell : 0 < ell)
    (hprod : ell * k ≤ E) (hd : d ≤ E - ell * k) : k ≤ (E - d) / ell := by
  apply (Nat.le_div_iff_mul_le hell).mpr
  have hb := Nat.sub_add_cancel hprod
  have hsum : ell * k + d ≤ E := by linarith
  simpa only [Nat.mul_comm] using Nat.le_sub_of_add_le hsum

theorem native_reflection_lower_clip {E ell k d : ℕ} (hell : 0 < ell)
    (hk : 0 < k) (hprod : ell * k ≤ E) (hd : E - ell * k ≤ d) :
    (E - d - 1) / ell < k := by
  by_cases hEd : E ≤ d
  · rw [Nat.sub_eq_zero_of_le hEd]
    simpa only [Nat.zero_sub, Nat.zero_div] using hk
  · have hdE : d < E := lt_of_not_ge hEd
    have hsub : 1 ≤ E - d := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hdE)
    have heq := Nat.sub_add_cancel hdE.le
    have hpred := Nat.sub_add_cancel hsub
    have hbalance := Nat.sub_add_cancel hprod
    apply (Nat.div_lt_iff_lt_mul hell).mpr
    nlinarith

/-- Both reciprocal endpoints use the actual lower owners and full indexed height. -/
theorem native_selected_rsc_owner_clips {M q ell k : ℕ} (hM : 26 ≤ M)
    (hell : ell.Prime) (hk : k ∈ concreteSelectedTailCofactors M q ell) :
    let x := 2 * M - ell * k
    let z := indexedRSC5Of x
    nativeRSCLowerClip M ell (gpfOf x) z < k ∧
      k ≤ nativeRSCUpperClip M ell x.minFac z ∧
      gpfOf x ≤ min (speciesGPFMaxBound (classify5Tuple z) 5 7 11 (M - 1))
        (nativeOwnerGPFCap (classify5Tuple z) x.minFac (M - 1)) := by
  dsimp only
  obtain ⟨hkp, _, _, hhi, _⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
  have hprod : ell * k ≤ 2 * M := hhi.trans (Nat.sub_le _ _)
  have hx := native_selected_lower_endpoint_bounds hM hell hk
  obtain ⟨hlpf, hgpf⟩ := nativeRSCMass_lpf_gpf_envelope (by linarith : 2 ≤ 2 * M - ell * k)
  obtain ⟨_, hold, hgOld⟩ := native_selected_cofactor_species_clip hM hell hk
  obtain ⟨_, howner, hgOwner⟩ := native_selected_owner_species_clip hM hell hk rfl
  obtain ⟨hwin, _⟩ := Finset.mem_filter.mp hk
  obtain ⟨hlo, hupper, _⟩ := mem_purePrimeWindow.mp hwin
  refine ⟨max_lt hlo (native_reflection_lower_clip hell.pos hkp.pos hprod hgpf), ?_, ?_⟩
  · exact le_min (le_min (le_min hupper hold) howner)
      (native_reflection_upper_clip hell.pos hprod hlpf)
  · exact le_min hgOld hgOwner

/-- A full integer window with native owner, species, GPF and height screens; no prime predicates. -/
def nativeSpeciesOwnerQuotaSupport (M q ell : ℕ) : Finset ℕ :=
  (Finset.Icc (max ell (M / ell + 1)) ((2 * M - 3) / ell)).filter fun k =>
    let x := 2 * M - ell * k
    let z := indexedRSC5Of x
    5 ≤ x.minFac ∧ x.minFac < q ∧ 2 ≤ nativeRSCMass z ∧
      nativeRSCLowerClip M ell (gpfOf x) z < k ∧
      k ≤ nativeRSCUpperClip M ell x.minFac z ∧
      gpfOf x ≤ min (speciesGPFMaxBound (classify5Tuple z) 5 7 11 (M - 1))
        (nativeOwnerGPFCap (classify5Tuple z) x.minFac (M - 1))

theorem nativeSpeciesOwnerQuotaSupport_subset_window (M q ell : ℕ) :
    nativeSpeciesOwnerQuotaSupport M q ell ⊆
      Finset.Icc (max ell (M / ell + 1)) ((2 * M - 3) / ell) := Finset.filter_subset _ _

theorem nativeQuotaSupport_physical_bounds {M q ell k : ℕ} (hM : 26 ≤ M)
    (hell : 0 < ell) (hk : k ∈ nativeSpeciesOwnerQuotaSupport M q ell) :
    ell ≤ k ∧ M < ell * k ∧ ell * k ≤ 2 * M - 3 ∧
      3 ≤ 2 * M - ell * k ∧ 2 * M - ell * k ≤ M - 1 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (nativeSpeciesOwnerQuotaSupport_subset_window M q ell hk)
  have hdiv : M / ell < k := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hlo)
  have hMprod : M < ell * k := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hell).mp hdiv
  have hprod : ell * k ≤ 2 * M - 3 := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hell).mp hhi
  have hbalance := Nat.sub_add_cancel (hprod.trans (Nat.sub_le (2 * M) 3))
  have hE := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
  have hMid := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  exact ⟨(le_max_left _ _).trans hlo, hMprod, hprod, by linarith, by linarith⟩

/-- Prime filtering is deferred to the native pulse counter on this fixed support. -/
theorem nativeSpeciesOwnerQuotaSupport_filter_prime (M q ell : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) :
    (nativeSpeciesOwnerQuotaSupport M q ell).filter Nat.Prime =
      concreteSelectedTailCofactors M q ell := by
  ext k
  constructor
  · intro hk
    obtain ⟨hsupport, hkp⟩ := Finset.mem_filter.mp hk
    obtain ⟨horder, hlo, hhi, hxlo, _⟩ := nativeQuotaSupport_physical_bounds hM hell.pos hsupport
    obtain ⟨_, hmin, hq, hdepth, _⟩ := Finset.mem_filter.mp hsupport
    exact (mem_concreteSelectedTailCofactors hell.pos).mpr
      ⟨hkp, horder, hlo, hhi, (nativeRSCMass_ge_two_iff (by linarith)).mp hdepth, hmin, hq⟩
  · intro hk
    obtain ⟨hkp, horder, hlo, hhi, hc, hmin, hq⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
    have hdiv : M / ell < k := (Nat.div_lt_iff_lt_mul hell.pos).mpr (by simpa [Nat.mul_comm] using hlo)
    have hlow : max ell (M / ell + 1) ≤ k := max_le horder (Nat.succ_le_of_lt hdiv)
    have hupp : k ≤ (2 * M - 3) / ell :=
      (Nat.le_div_iff_mul_le hell.pos).mpr (by simpa [Nat.mul_comm] using hhi)
    have hxlo := (native_selected_lower_endpoint_bounds hM hell hk).1
    have hclips := native_selected_rsc_owner_clips hM hell hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlow, hupp⟩, hmin, hq,
        (nativeRSCMass_ge_two_iff (by linarith)).mpr hc, hclips⟩, hkp⟩

def nativeSpeciesOwnerQuota (M q ell : ℕ) : ℕ :=
  ((nativeSpeciesOwnerQuotaSupport M q ell).filter Nat.Prime).card

theorem nativeSpeciesOwnerQuota_eq_selected_card (M q ell : ℕ) (hM : 26 ≤ M)
    (hell : ell.Prime) :
    nativeSpeciesOwnerQuota M q ell = (concreteSelectedTailCofactors M q ell).card := by
  rw [nativeSpeciesOwnerQuota, nativeSpeciesOwnerQuotaSupport_filter_prime M q ell hM hell]

/-- The key retains both actual lower owners and both full endpoint registers. -/
def nativeSpeciesOwnerQuotaKey (M ell k : ℕ) : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple) :=
  ((2 * M - ell * k).minFac, gpfOf (2 * M - ell * k), selectedRSCPair M (ell * k))

def nativeSpeciesOwnerQuotaKeys (M q ell : ℕ) :
    Finset (ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) :=
  (nativeSpeciesOwnerQuotaSupport M q ell).image (nativeSpeciesOwnerQuotaKey M ell)

def nativeSpeciesOwnerQuotaCell (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) : Finset ℕ :=
  (nativeSpeciesOwnerQuotaSupport M q ell).filter (fun k => nativeSpeciesOwnerQuotaKey M ell k = z)

theorem nativeSpeciesOwnerQuotaCell_disjoint (M q ell : ℕ)
    {z w : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)} (h : z ≠ w) :
    Disjoint (nativeSpeciesOwnerQuotaCell M q ell z) (nativeSpeciesOwnerQuotaCell M q ell w) :=
  Finset.disjoint_filter.mpr (fun _ _ hz hw => h (hz.symm.trans hw))

/-- The finite catalog is obtained from the complete integer support, before prime filtering. -/
theorem nativeSpeciesOwnerQuotaSupport_eq_union (M q ell : ℕ) :
    nativeSpeciesOwnerQuotaSupport M q ell =
      (nativeSpeciesOwnerQuotaKeys M q ell).biUnion (nativeSpeciesOwnerQuotaCell M q ell) := by
  ext k
  constructor
  · intro hk
    exact Finset.mem_biUnion.mpr ⟨nativeSpeciesOwnerQuotaKey M ell k,
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  · intro hk
    obtain ⟨_, _, hcell⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hcell).1

/-- No cofactor is charged again when its owner or species data are refined. -/
theorem nativeSpeciesOwnerQuota_eq_cell_sum (M q ell : ℕ) :
    nativeSpeciesOwnerQuota M q ell =
      ∑ z ∈ nativeSpeciesOwnerQuotaKeys M q ell,
        ((nativeSpeciesOwnerQuotaCell M q ell z).filter Nat.Prime).card := by
  have hmap : (↑((nativeSpeciesOwnerQuotaSupport M q ell).filter Nat.Prime) : Set ℕ).MapsTo
      (nativeSpeciesOwnerQuotaKey M ell) (nativeSpeciesOwnerQuotaKeys M q ell) := by
    intro k hk
    exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩
  unfold nativeSpeciesOwnerQuota
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg Finset.card
  ext k
  simp only [nativeSpeciesOwnerQuotaCell, Finset.mem_filter]
  tauto

theorem nativeQuotaSupport_key_bounds {M q ell k : ℕ} (hM : 26 ≤ M)
    (hell : 0 < ell) (hk : k ∈ nativeSpeciesOwnerQuotaSupport M q ell) :
    let x := 2 * M - ell * k
    let z := indexedRSC5Of x
    x.minFac.Prime ∧ (gpfOf x).Prime ∧ 5 ≤ x.minFac ∧ x.minFac < q ∧
      x.minFac ≤ gpfOf x ∧ 2 ≤ nativeRSCMass z ∧ x.minFac ^ nativeRSCMass z ≤ M - 1 ∧
      gpfOf x ≤ min (speciesGPFMaxBound (classify5Tuple z) 5 7 11 (M - 1))
        (nativeOwnerGPFCap (classify5Tuple z) x.minFac (M - 1)) := by
  dsimp only
  obtain ⟨_, _, _, hxlo, hxhi⟩ := nativeQuotaSupport_physical_bounds hM hell hk
  have hx2 : 2 ≤ 2 * M - ell * k := by linarith
  have hp := Nat.minFac_prime (by linarith : 2 * M - ell * k ≠ 1)
  have hgp := (gpfOf_prime_and_dvd hx2).1
  obtain ⟨_, hmin, hq, hmass, _, _, hgcap⟩ := Finset.mem_filter.mp hk
  have hp_le := mem_primeSupport_le_gpfOf
    ((mem_primeSupportFinset_iff (by linarith : 1 ≤ 2 * M - ell * k)).mpr
      ⟨hp, Nat.minFac_dvd _⟩)
  exact ⟨hp, hgp, hmin, hq, hp_le, hmass,
    (nativeRSCMass_lpf_gpf_envelope hx2).1.trans hxhi, hgcap⟩

theorem nativeQuotaCell_prime_subset_window (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) :
    (nativeSpeciesOwnerQuotaCell M q ell z).filter Nat.Prime ⊆
      purePrimeWindow (nativeRSCLowerClip M ell z.2.1 z.2.2.1)
        (nativeRSCUpperClip M ell z.1 z.2.2.1) := by
  intro k hk
  obtain ⟨hcell, hkp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hsupport, hkey⟩ := Finset.mem_filter.mp hcell
  obtain ⟨_, _, _, _, hlo, hhi, _⟩ := Finset.mem_filter.mp hsupport
  have hp : (2 * M - ell * k).minFac = z.1 := congrArg Prod.fst hkey
  have hg : gpfOf (2 * M - ell * k) = z.2.1 := congrArg (fun w => w.2.1) hkey
  have hz : indexedRSC5Of (2 * M - ell * k) = z.2.2.1 := congrArg (fun w => w.2.2.1) hkey
  rw [hg, hz] at hlo
  rw [hp, hz] at hhi
  exact mem_purePrimeWindow.mpr ⟨hlo, hhi, hkp⟩

theorem nativeQuotaCell_card_le_clipped_pi (M q ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) :
    ((nativeSpeciesOwnerQuotaCell M q ell z).filter Nat.Prime).card ≤
      Nat.primeCounting (nativeRSCUpperClip M ell z.1 z.2.2.1) -
        Nat.primeCounting (nativeRSCLowerClip M ell z.2.1 z.2.2.1) :=
  (Finset.card_le_card (nativeQuotaCell_prime_subset_window M q ell z)).trans_eq
    (card_purePrimeWindow _ _)

theorem nativeQuotaCell_pi_le_previous (M ell p g : ℕ) (z : IndexedRSC5Tuple) :
    Nat.primeCounting (nativeRSCUpperClip M ell p z) -
        Nat.primeCounting (nativeRSCLowerClip M ell g z) ≤
      Nat.primeCounting (nativeOwnerSpeciesUpper M ell p (classify5Tuple z)) -
        Nat.primeCounting (max ell (M / ell + 1) - 1) := by
  exact (Nat.sub_le_sub_right
    (Nat.monotone_primeCounting (nativeRSCUpperClip_le_previous M ell p z)) _).trans
      (Nat.sub_le_sub_left
        (Nat.monotone_primeCounting (nativeRSCLowerClip_ge_previous M ell g z)) _)

theorem nativeQuotaCell_empty_of_height (M q ell : ℕ) (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple))
    (hheight : M - 1 < z.1 ^ nativeRSCMass z.2.2.1) :
    nativeSpeciesOwnerQuotaCell M q ell z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hsupport, hkey⟩ := Finset.mem_filter.mp hk
  have hb := (nativeQuotaSupport_key_bounds hM hell hsupport).2.2.2.2.2.2.1
  have hp : (2 * M - ell * k).minFac = z.1 := congrArg Prod.fst hkey
  have hz : indexedRSC5Of (2 * M - ell * k) = z.2.2.1 := congrArg (fun w => w.2.2.1) hkey
  rw [hp, hz] at hb
  exact hheight.not_ge hb

theorem nativeQuotaCell_empty_of_gpf_cap (M q ell : ℕ) (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple))
    (hcap : min (speciesGPFMaxBound (classify5Tuple z.2.2.1) 5 7 11 (M - 1))
      (nativeOwnerGPFCap (classify5Tuple z.2.2.1) z.1 (M - 1)) < z.2.1) :
    nativeSpeciesOwnerQuotaCell M q ell z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hsupport, hkey⟩ := Finset.mem_filter.mp hk
  have hb := (nativeQuotaSupport_key_bounds hM hell hsupport).2.2.2.2.2.2.2
  have hp : (2 * M - ell * k).minFac = z.1 := congrArg Prod.fst hkey
  have hg : gpfOf (2 * M - ell * k) = z.2.1 := congrArg (fun w => w.2.1) hkey
  have hz : indexedRSC5Of (2 * M - ell * k) = z.2.2.1 := congrArg (fun w => w.2.2.1) hkey
  rw [hp, hg, hz] at hb
  exact hcap.not_ge hb

/-- Matching LPF and GPF owners determine the entire native power endpoint. -/
theorem nativeQuotaCell_power_endpoint {M q ell k : ℕ} (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) (howners : z.1 = z.2.1)
    (hk : k ∈ nativeSpeciesOwnerQuotaCell M q ell z) :
    2 * M - ell * k = z.1 ^ nativeRSCMass z.2.2.1 := by
  obtain ⟨hsupport, hkey⟩ := Finset.mem_filter.mp hk
  have hxlo := (nativeQuotaSupport_physical_bounds hM hell hsupport).2.2.2.1
  have henv := nativeRSCMass_lpf_gpf_envelope (by linarith : 2 ≤ 2 * M - ell * k)
  have hp : (2 * M - ell * k).minFac = z.1 := congrArg Prod.fst hkey
  have hg : gpfOf (2 * M - ell * k) = z.2.1 := congrArg (fun w => w.2.1) hkey
  have hz : indexedRSC5Of (2 * M - ell * k) = z.2.2.1 := congrArg (fun w => w.2.2.1) hkey
  rw [hp, hg, hz, ← howners] at henv
  exact le_antisymm henv.2 henv.1

/-- Rank two is a proved branch of the full native height, including its square diagonal. -/
theorem nativeQuotaCell_depth_two_endpoint {M q ell k : ℕ} (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple))
    (hdepth : nativeRSCMass z.2.2.1 = 2)
    (hk : k ∈ nativeSpeciesOwnerQuotaCell M q ell z) :
    2 * M - ell * k = z.1 * z.2.1 := by
  obtain ⟨hsupport, hkey⟩ := Finset.mem_filter.mp hk
  have hxlo := (nativeQuotaSupport_physical_bounds hM hell hsupport).2.2.2.1
  have hp : (2 * M - ell * k).minFac = z.1 := congrArg Prod.fst hkey
  have hg : gpfOf (2 * M - ell * k) = z.2.1 := congrArg (fun w => w.2.1) hkey
  have hz : indexedRSC5Of (2 * M - ell * k) = z.2.2.1 := congrArg (fun w => w.2.2.1) hkey
  have hd : bigOmega (2 * M - ell * k) = 2 := by
    rw [← nativeRSCMass_eq_depth, hz, hdepth]
  obtain ⟨a, b, ha, hb, hab, hx⟩ := (bigOmega_two_factor_unique (by linarith)).mp hd
  obtain ⟨hlpf, hgpf⟩ := minFac_and_gpfOf_semiprime ha hb hab
  rw [hx, hlpf] at hp
  rw [hx, hgpf] at hg
  simpa only [hp, hg] using hx

theorem nativeQuotaCell_card_le_one_of_endpoint (M q ell d : ℕ) (hM : 26 ≤ M)
    (hell : 0 < ell) (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple))
    (hpoint : ∀ k ∈ nativeSpeciesOwnerQuotaCell M q ell z, 2 * M - ell * k = d) :
    (nativeSpeciesOwnerQuotaCell M q ell z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k hk j hj
  have hkE := (nativeQuotaSupport_physical_bounds hM hell (Finset.mem_filter.mp hk).1).2.2.1
  have hjE := (nativeQuotaSupport_physical_bounds hM hell (Finset.mem_filter.mp hj).1).2.2.1
  have hkb := Nat.sub_add_cancel (hkE.trans (Nat.sub_le _ _))
  have hjb := Nat.sub_add_cancel (hjE.trans (Nat.sub_le _ _))
  have hke := hpoint k hk
  have hje := hpoint j hj
  exact Nat.eq_of_mul_eq_mul_left hell (by linarith : ell * k = ell * j)

theorem nativeQuotaCell_card_le_one (M q ell : ℕ) (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple))
    (hz : z.1 = z.2.1 ∨ nativeRSCMass z.2.2.1 = 2) :
    (nativeSpeciesOwnerQuotaCell M q ell z).card ≤ 1 := by
  rcases hz with hp | hd
  · exact nativeQuotaCell_card_le_one_of_endpoint M q ell _ hM hell z
      (fun _ hk => nativeQuotaCell_power_endpoint hM hell z hp hk)
  · exact nativeQuotaCell_card_le_one_of_endpoint M q ell _ hM hell z
      (fun _ hk => nativeQuotaCell_depth_two_endpoint hM hell z hd hk)

/-- One shared prime window caps the whole quota, regardless of how many cells it has. -/
theorem nativeSpeciesOwnerQuota_le_window (M q ell : ℕ) (hell : 0 < ell) :
    nativeSpeciesOwnerQuota M q ell ≤
      Nat.primeCounting ((2 * M - 3) / ell) -
        Nat.primeCounting (max ell (M / ell + 1) - 1) := by
  apply (Finset.card_le_card (t := purePrimeWindow (max ell (M / ell + 1) - 1)
    ((2 * M - 3) / ell)) ?_).trans_eq (card_purePrimeWindow _ _)
  intro k hk
  obtain ⟨hsupport, hkp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (nativeSpeciesOwnerQuotaSupport_subset_window M q ell hsupport)
  have hL : 0 < max ell (M / ell + 1) := hell.trans_le (le_max_left _ _)
  have hb := Nat.sub_add_cancel (Nat.succ_le_of_lt hL)
  exact mem_purePrimeWindow.mpr ⟨by linarith, hhi, hkp⟩

theorem nativeSpeciesOwnerQuota_le_cell_pi_sum (M q ell : ℕ) :
    nativeSpeciesOwnerQuota M q ell ≤
      ∑ z ∈ nativeSpeciesOwnerQuotaKeys M q ell,
        (Nat.primeCounting (nativeRSCUpperClip M ell z.1 z.2.2.1) -
          Nat.primeCounting (nativeRSCLowerClip M ell z.2.1 z.2.2.1)) := by
  rw [nativeSpeciesOwnerQuota_eq_cell_sum]
  exact Finset.sum_le_sum (fun z _ => nativeQuotaCell_card_le_clipped_pi M q ell z)

/-- Summed interval relaxations are capped once by the common physical prime window. -/
theorem nativeSpeciesOwnerQuota_le_min_window_sum (M q ell : ℕ) (hell : 0 < ell) :
    nativeSpeciesOwnerQuota M q ell ≤
      min (Nat.primeCounting ((2 * M - 3) / ell) -
        Nat.primeCounting (max ell (M / ell + 1) - 1))
        (∑ z ∈ nativeSpeciesOwnerQuotaKeys M q ell,
          (Nat.primeCounting (nativeRSCUpperClip M ell z.1 z.2.2.1) -
            Nat.primeCounting (nativeRSCLowerClip M ell z.2.1 z.2.2.1))) :=
  le_min (nativeSpeciesOwnerQuota_le_window M q ell hell)
    (nativeSpeciesOwnerQuota_le_cell_pi_sum M q ell)

/-- Exact power and rank-two cells use their physical singleton ceiling. -/
def nativeSpeciesOwnerCellCap (M ell : ℕ)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) : ℕ :=
  let cap := Nat.primeCounting (nativeRSCUpperClip M ell z.1 z.2.2.1) -
    Nat.primeCounting (nativeRSCLowerClip M ell z.2.1 z.2.2.1)
  if z.1 = z.2.1 ∨ nativeRSCMass z.2.2.1 = 2 then min 1 cap else cap

theorem nativeQuotaCell_prime_card_le_cap (M q ell : ℕ) (hM : 26 ≤ M) (hell : 0 < ell)
    (z : ℕ × ℕ × (IndexedRSC5Tuple × IndexedRSC5Tuple)) :
    ((nativeSpeciesOwnerQuotaCell M q ell z).filter Nat.Prime).card ≤
      nativeSpeciesOwnerCellCap M ell z := by
  unfold nativeSpeciesOwnerCellCap
  dsimp only
  by_cases hz : z.1 = z.2.1 ∨ nativeRSCMass z.2.2.1 = 2
  · rw [ite_eq_left hz]
    exact le_min ((Finset.card_filter_le _ _).trans (nativeQuotaCell_card_le_one M q ell hM hell z hz))
      (nativeQuotaCell_card_le_clipped_pi M q ell z)
  · rw [ite_eq_right hz]
    exact nativeQuotaCell_card_le_clipped_pi M q ell z

def nativeSpeciesOwnerRowBound (M q ell : ℕ) : ℕ :=
  min (Nat.primeCounting ((2 * M - 3) / ell) -
    Nat.primeCounting (max ell (M / ell + 1) - 1))
    (∑ z ∈ nativeSpeciesOwnerQuotaKeys M q ell, nativeSpeciesOwnerCellCap M ell z)

theorem nativeSpeciesOwnerQuota_le_rowBound (M q ell : ℕ) (hM : 26 ≤ M) (hell : 0 < ell) :
    nativeSpeciesOwnerQuota M q ell ≤ nativeSpeciesOwnerRowBound M q ell := by
  apply le_min (nativeSpeciesOwnerQuota_le_window M q ell hell)
  rw [nativeSpeciesOwnerQuota_eq_cell_sum]
  exact Finset.sum_le_sum (fun z _ => nativeQuotaCell_prime_card_le_cap M q ell hM hell z)

theorem nativeSpeciesOwnerRowBound_le_window (M q ell : ℕ) :
    nativeSpeciesOwnerRowBound M q ell ≤
      Nat.primeCounting ((2 * M - 3) / ell) -
        Nat.primeCounting (max ell (M / ell + 1) - 1) := min_le_left _ _

def nativeSpeciesOwnerJointQuota (M u : ℕ) : ℕ :=
  ∑ ell ∈ concreteUpperTailOwners M u,
    nativeSpeciesOwnerQuota M (canonicalSquareHorizonPrime M + 1) ell

def nativeSpeciesOwnerJointBound (M u : ℕ) : ℕ :=
  ∑ ell ∈ concreteUpperTailOwners M u,
    nativeSpeciesOwnerRowBound M (canonicalSquareHorizonPrime M + 1) ell

/-- The joint native budget is counted once on each physical upper-owner row. -/
theorem nativeOwnerSpeciesBudget_eq_jointQuota (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    nativeOwnerSpeciesBudget M u = nativeSpeciesOwnerJointQuota M u := by
  rw [← canonical_joint_card_eq_native_owner_species_budget M u hM hqu,
    canonical_joint_card_eq_selected_reciprocal_sum M u hM hqu]
  apply Finset.sum_congr rfl
  intro ell hell
  exact (nativeSpeciesOwnerQuota_eq_selected_card M _ ell hM
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2).symm

theorem nativeOwnerSpeciesBudget_le_jointBound (M u : ℕ) (hM : 26 ≤ M)
    (hqu : canonicalSquareHorizonPrime M ≤ u) :
    nativeOwnerSpeciesBudget M u ≤ nativeSpeciesOwnerJointBound M u := by
  rw [nativeOwnerSpeciesBudget_eq_jointQuota M u hM hqu]
  apply Finset.sum_le_sum
  intro ell hell
  exact nativeSpeciesOwnerQuota_le_rowBound M _ ell hM
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2.pos

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
