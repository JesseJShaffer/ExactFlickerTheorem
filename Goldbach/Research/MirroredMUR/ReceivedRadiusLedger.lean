import Goldbach.Research.MirroredMUR.MovingDonorWindow
import Goldbach.Research.PairedContinuation.PeanoCofactorBand
import Goldbach.CountercaseGoldbachRules
import Goldbach.FubiniCellTranspose6dPlacement

/-! Received, physically keyed rows on an arbitrary radius bank. The
projected species cells, all proper strikes and disjoint owner fibers use
the same keys. A change of target keeps the donor address fixed. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  (FTDMCodedSample decodeFTDMSample decodeFTDMSample_reconstruct_and_rsc_sound)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open FlickerWaveform.ExactSpeciesBridge (mirroredSpeciesPairTensor exactSpeciesOf_eq_PA_iff_prime)
open Operations.MUR.MURsummation (allExactSpecies14 murEndpointSpeciesCell)
open FubiniCellTranspose6dPlacement (commonTargetGlobalOwnerFiber)
open CountercaseGoldbachRules (PeanoFivePopulationLedger peano_five_population_winner_conservation)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (primorialUpTo IsNextPrimeAboveCutoff)

structure ReceivedRadiusRow (A : ℕ) where
  key : ℕ × ℕ
  lower : FTDMCodedSample A
  upper : FTDMCodedSample A
  lowerSources : Finset (ℕ × ℕ)
  upperSources : Finset (ℕ × ℕ)
  deriving DecidableEq

def receiveRadius (A M r : ℕ) : ReceivedRadiusRow A :=
  let pair := pairedRead A (2*M) (readTDMBurauState A (M-r))
  ⟨(2*M,r),pair.1,pair.2,sourceDepths A (M-r),sourceDepths A (M+r)⟩

def receivedRadiusLedger (A M : ℕ) (D : Finset ℕ) : Finset (ReceivedRadiusRow A) :=
  D.image (receiveRadius A M)

theorem ledger_keys (A M : ℕ) (D : Finset ℕ) :
    (receivedRadiusLedger A M D).image ReceivedRadiusRow.key = D.image (fun r => (2*M,r)) ∧
      (receivedRadiusLedger A M D).card=D.card := by
  refine ⟨by simp [receivedRadiusLedger,Finset.image_image,receiveRadius,Function.comp_def],?_⟩
  apply Finset.card_image_of_injective
  intro r s same
  exact congrArg (fun row : ReceivedRadiusRow A => row.key.2) same

theorem received_samples {A M r : ℕ} (pos : 0<A) (physical : r≤M) :
    (receiveRadius A M r).lower=decodeFTDMSample A (M-r) ∧
    (receiveRadius A M r).upper=decodeFTDMSample A (M+r) := by
  have hsub : M - r + r = M := Nat.sub_add_cancel physical
  simp [receiveRadius,pairedRead_at pos (by linarith : M-r≤2*M),
    show 2*M-(M-r)=M+r from Nat.sub_eq_of_eq_add (by linarith)]

theorem received_source_depths (A : ℕ) {M r : ℕ} (size : 2≤M) (fit : r≤M-2) (p d : ℕ) :
    ((p,d)∈(receiveRadius A M r).lowerSources ↔ p.Prime ∧ p∣M-r ∧
      d=Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (M-r) p) ∧
    ((p,d)∈(receiveRadius A M r).upperSources ↔ p.Prime ∧ p∣M+r ∧
      d=Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (M+r) p) := by
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel size
  have hsub : M - r + r = M := Nat.sub_add_cancel (by linarith)
  exact ⟨mem_sourceDepths (by linarith : 2≤M-r),
    mem_sourceDepths (size.trans (Nat.le_add_right M r))⟩

def receivedSpecies (A M r : ℕ) : ExactSpecies14 × ExactSpecies14 :=
  ((receiveRadius A M r).lower.species14,(receiveRadius A M r).upper.species14)

def receivedCell (A M : ℕ) (D : Finset ℕ) (k : ExactSpecies14 × ExactSpecies14) : Finset ℕ :=
  D.filter (fun r => receivedSpecies A M r=k)

theorem received_cell_eq {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) (k : ExactSpecies14 × ExactSpecies14) :
    receivedCell A M D k=murEndpointSpeciesCell M D k.1 k.2 := by
  apply Finset.filter_congr
  intro r hr
  have h := fit r hr
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel size
  have hrM : r ≤ M := by linarith
  have hsub : M - r + r = M := Nat.sub_add_cancel hrM
  obtain ⟨lo,hi⟩ := received_samples (A := A) pos hrM
  have sound (n : ℕ) (hn : 2≤n) := (decodeFTDMSample_reconstruct_and_rsc_sound (A := A) pos hn).2.2.2.2.2.2.2.2.2.1.2.1
  simp only [receivedSpecies,lo,hi,sound _ (by linarith : 2≤M-r),sound _ (by linarith : 2≤M+r),
    Prod.ext_iff]

theorem received_tensor_card {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) (k : ExactSpecies14 × ExactSpecies14) :
    (receivedCell A M D k).card=mirroredSpeciesPairTensor M D k.1 k.2 :=
  congrArg Finset.card (received_cell_eq pos size D fit k)

theorem received_cells_partition (A M : ℕ) (D : Finset ℕ) :
    (∀ i j, i≠j → Disjoint (receivedCell A M D i) (receivedCell A M D j)) ∧
    D.card=∑ k∈allExactSpecies14 ×ˢ allExactSpecies14, (receivedCell A M D k).card := by
  constructor
  · intro i j diff
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      diff ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  · apply Finset.card_eq_sum_card_fiberwise
    intro r _
    have full (t : ExactSpecies14) : t∈allExactSpecies14 := by cases t <;> simp [allExactSpecies14]
    exact Finset.mem_product.mpr ⟨full _,full _⟩

theorem received_prime_radii {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) :
    receivedCell A M D (.P_A,.P_A)=D.filter (fun r => (M-r).Prime ∧ (M+r).Prime) := by
  rw [received_cell_eq pos size D fit]
  apply Finset.filter_congr
  intro r hr
  have h := fit r hr
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel size
  have hsub : M - r + r = M := Nat.sub_add_cancel (by linarith)
  exact and_congr (exactSpeciesOf_eq_PA_iff_prime (by linarith : 2≤M-r))
    (exactSpeciesOf_eq_PA_iff_prime (size.trans (Nat.le_add_right M r)))

theorem received_winner_image {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) :
    (receivedCell A M D (.P_A,.P_A)).image (fun r => M-r)=
      D.image (fun r => M-r) ∩ frameWinners A (2*M) := by
  rw [received_prime_radii pos size D fit]
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel size
  ext a
  constructor
  · intro mem
    obtain ⟨r,good,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨hr,lp,up⟩ := Finset.mem_filter.mp good
    have h := fit r hr
    have hsub : M - r + r = M := Nat.sub_add_cancel (by linarith)
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hr,
      (ForwardBitmapStepping.mem_frameWinners pos).mpr
        ⟨⟨by linarith,by rw [Nat.mul_div_right M Nat.two_pos]; exact Nat.sub_le M r⟩,
          lp,by rwa [show 2*M-(M-r)=M+r from Nat.sub_eq_of_eq_add (by linarith)]⟩⟩
  · rintro mem
    obtain ⟨image,hit⟩ := Finset.mem_inter.mp mem
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp image
    obtain ⟨_,lp,up⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp hit
    have h := fit r hr
    have hsub : M - r + r = M := Nat.sub_add_cancel (by linarith)
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
      ⟨hr,lp,by rwa [show 2*M-(M-r)=M+r from Nat.sub_eq_of_eq_add (by linarith)] at up⟩,rfl⟩

theorem received_winner_card {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) :
    (receivedCell A M D (.P_A,.P_A)).card=(D.image (fun r => M-r) ∩ frameWinners A (2*M)).card := by
  rw [← received_winner_image pos size D fit]
  symm
  apply Finset.card_image_of_injOn
  intro r hr s hs eq
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel size
  have h1 := fit r (Finset.mem_filter.mp hr).1
  have h2 := fit s (Finset.mem_filter.mp hs).1
  have hrM : M - r + r = M := Nat.sub_add_cancel (by linarith)
  have hsM : M - s + s = M := Nat.sub_add_cancel (by linarith)
  change M-r=M-s at eq
  rw [eq] at hrM
  exact Nat.add_left_cancel (hrM.trans hsM.symm)

/-- The historical eleven-parent/five-loss band supplies at least six
native P-A/P-A radius records per target on its original donor clip. -/
theorem six_received_rows_in_cofactor_band {A M : ℕ} (pos : 0<A) (lo : 13783770≤2*M) (hi : 2*M<14294280) :
    6≤(receivedCell A M ((Finset.range (M-1)).filter (fun r => M-r≤7401)) (.P_A,.P_A)).card := by
  let D := (Finset.range (M-1)).filter (fun r => M-r≤7401)
  have hM2_le : 2 ≤ M := by linarith
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel hM2_le
  have fit (r : ℕ) (hr : r∈D) : r≤M-2 := by
    have hr1 : r + 1 ≤ M - 1 := Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    linarith
  rw [received_winner_card pos hM2_le D fit]
  apply (PairedContinuation.six_winners_per_target pos lo hi (Nat.mul_mod_right 2 M)).trans
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hit,cap⟩ := Finset.mem_filter.mp ha
  obtain ⟨⟨two,half⟩,_,_⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp hit
  rw [Nat.mul_div_right M Nat.two_pos] at half
  have eq : M-(M-a)=a := Nat.sub_sub_self half
  have hMa : M - a + a = M := Nat.sub_add_cancel half
  exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨M-a,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by linarith),by rwa [eq]⟩,eq⟩,hit⟩

def upperHits (A M : ℕ) (D : Finset ℕ) (q : ℕ) : Finset ℕ :=
  D.filter (fun r => q∈properSources A (M+r))

def upperHitUnion (A M : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D.biUnion (fun r => properSources A (M+r))).biUnion (upperHits A M D)

theorem upper_union_eq (A : ℕ) {M : ℕ} (size : 2≤M) (D : Finset ℕ) :
    upperHitUnion A M D=D.filter (fun r => ¬(M+r).Prime) := by
  ext r
  constructor
  · intro mem
    obtain ⟨q,_,hit⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨hr,proper⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨hr,fun p =>
      (Finset.nonempty_iff_ne_empty.mp ⟨q,proper⟩)
        ((properSources_empty_iff (size.trans (Nat.le_add_right M r))).mpr p)⟩
  · intro mem
    obtain ⟨hr,comp⟩ := Finset.mem_filter.mp mem
    obtain ⟨q,proper⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt (properSources_empty_iff (A := A) (size.trans (Nat.le_add_right M r))).mp comp)
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_biUnion.mpr ⟨r,hr,proper⟩,Finset.mem_filter.mpr ⟨hr,proper⟩⟩

theorem least_hit_eq_owner_fiber (A : ℕ) {M : ℕ} (size : 2≤M) (D : Finset ℕ) (q : ℕ) :
    (upperHits A M D q).filter (fun r => ∀ p∈properSources A (M+r), q≤p)=
      commonTargetGlobalOwnerFiber M D q := by
  classical
  ext r
  let n := M+r
  have two : 2≤n := size.trans (Nat.le_add_right M r)
  have term {p : ℕ} (h : p∈properSources A n) := (mem_sourceBases two).mp (Finset.mem_filter.mp h).1
  have least (comp : ¬n.Prime) : n.minFac∈properSources A n := Finset.mem_filter.mpr
    ⟨(mem_sourceBases two).mpr ⟨Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two two)),Nat.minFac_dvd n⟩,
      by simpa only [sq] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.two_pos two) comp⟩
  change r∈(upperHits A M D q).filter _ ↔ r∈(D.filter (fun t => ¬(M+t).Prime)).filter _
  constructor
  · intro mem
    obtain ⟨hit,first⟩ := Finset.mem_filter.mp mem
    obtain ⟨hr,src⟩ := Finset.mem_filter.mp hit
    have comp : ¬n.Prime := mt (properSources_empty_iff (A := A) two).mpr (Finset.nonempty_iff_ne_empty.mp ⟨q,src⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,comp⟩,
      le_antisymm (Nat.minFac_le_of_dvd (term src).1.two_le (term src).2) (first _ (least comp))⟩
  · intro mem
    obtain ⟨h,owner⟩ := Finset.mem_filter.mp mem
    obtain ⟨hr,comp⟩ := Finset.mem_filter.mp h
    change n.minFac=q at owner
    subst q
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,least comp⟩,
      fun p hp => Nat.minFac_le_of_dvd (term hp).1.two_le (term hp).2⟩

theorem distinct_owner_count (A : ℕ) {M : ℕ} (size : 2≤M) (D : Finset ℕ) :
    (upperHitUnion A M D).card=∑ q∈(upperHitUnion A M D).image (fun r => (M+r).minFac),
      (commonTargetGlobalOwnerFiber M D q).card := by
  rw [upper_union_eq A size D]
  exact Finset.card_eq_sum_card_fiberwise (fun r hr => Finset.mem_image_of_mem _ hr)

theorem received_losses_eq {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) (lower : ∀ r∈D, (M-r).Prime) :
    D \ receivedCell A M D (.P_A,.P_A)=upperHitUnion A M D := by
  rw [received_prime_radii pos size D fit,upper_union_eq A size D]
  ext r
  by_cases hr : r∈D
  · simp [hr,lower r hr]
  · simp [hr]

theorem received_escape_of_distinct_loss_bound {A M s b : ℕ} (pos : 0<A) (size : 2≤M)
    (D : Finset ℕ) (fit : ∀ r∈D, r≤M-2) (lower : ∀ r∈D, (M-r).Prime)
    (supply : s≤D.card) (loss : (upperHitUnion A M D).card≤b) (strict : b<s) :
    (receivedCell A M D (.P_A,.P_A)).Nonempty := by
  by_contra empty
  rw [← received_losses_eq pos size D fit lower,Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sdiff_empty] at loss
  linarith

/-- On the same lower-prime carrier, the next square band restricts the
entire physical upper loss set to one explicitly placed residue. -/
theorem promoted_radius_loss_set {A M z q t : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) (lower : ∀ r∈D, (M-r).Prime)
    (next : IsNextPrimeAboveCutoff z q) (after : IsNextPrimeAboveCutoff q t) (four : 4≤q)
    (head : ∀ r∈D, (M+r).Coprime (primorialUpTo z) ∧ q^2≤M+r ∧ M+r<t^2) :
    D \ receivedCell A M D (.P_A,.P_A)=D.filter (fun r => q∣M+r) := by
  rw [received_losses_eq pos size D fit lower,upper_union_eq A size D]
  apply Finset.filter_congr
  intro r hr
  obtain ⟨old,born,hi⟩ := head r hr
  constructor
  · intro comp
    have owner := (promoted_square_owner next after four old born hi comp).1
    rw [← owner]
    exact Nat.minFac_dvd _
  · intro div prime
    have eq := (Nat.prime_dvd_prime_iff_eq next.1 prime).mp div
    nlinarith

theorem received_pair_of_two_residues {A M z q t d e : ℕ} (pos : 0<A) (size : 2≤M)
    (D : Finset ℕ) (fit : ∀ r∈D, r≤M-2) (lower : ∀ r∈D, (M-r).Prime)
    (next : IsNextPrimeAboveCutoff z q) (after : IsNextPrimeAboveCutoff q t) (four : 4≤q)
    (head : ∀ r∈D, (M+r).Coprime (primorialUpTo z) ∧ q^2≤M+r ∧ M+r<t^2)
    (hd : d∈D) (he : e∈D) (distinct : d%q≠e%q) :
    (receivedCell A M D (.P_A,.P_A)).Nonempty := by
  by_contra empty
  have eq := promoted_radius_loss_set pos size D fit lower next after four head
  rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sdiff_empty] at eq
  have charged (r : ℕ) (hr : r∈D) : q∣M+r :=
    (Finset.mem_filter.mp (show r∈D.filter (fun a => q∣M+a) by rwa [← eq])).2
  exact distinct (Nat.ModEq.add_left_cancel' M
    ((Nat.modEq_zero_iff_dvd.mpr (charged _ hd)).trans (Nat.modEq_zero_iff_dvd.mpr (charged _ he)).symm))

/-- Any received escape on this physical bank gives a hit at the prescribed
old bitmap shift, with integer slack zero at this very target. -/
theorem received_escape_to_prior_bitmap {A M P Q s : ℕ} (pos : 0<A) (size : 2≤M)
    (D : Finset ℕ) (fit : ∀ r∈D, r≤M-2) (escape : (receivedCell A M D (.P_A,.P_A)).Nonempty)
    (hp : P.Prime) (h3 : 3≤P) (next : IsNextPrimeAboveCutoff P Q)
    (target : 2*M=P+3+2*s) (stop : 2*M≤Q+1) :
    (ForwardBitmapStepping.shiftedOverlapHits P s).Nonempty ∧ bitmapRemainder P s=0 := by
  obtain ⟨r,hr⟩ := escape
  have image := Finset.mem_image_of_mem (fun t => M-t) hr
  rw [received_winner_image pos size D fit] at image
  have pair := (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach pos _).mp
    ⟨M-r,(Finset.mem_inter.mp image).2⟩
  rw [target] at pair
  have hstop : P + 3 + 2 * s ≤ Q + 1 := by rw [← target]; exact stop
  have hit := (legal_bitmap_iff_pair hp h3 next hstop).mpr pair
  exact ⟨hit,(bitmap_remainder_zero_iff hp h3 next hstop).mpr hit⟩

theorem fixed_donor_peano_read {A M a : ℕ} (pos : 0<A) (physical : a≤M) :
    (M+1)-a=(M-a)+1 ∧
    (receiveRadius A (M+1) (M+1-a)).lower=(receiveRadius A M (M-a)).lower ∧
    (receiveRadius A M (M-a)).upper=decodeFTDMSample A (2*M-a) ∧
    (receiveRadius A (M+1) (M+1-a)).upper=decodeFTDMSample A (2*M-a+2) := by
  obtain ⟨l,u⟩ := received_samples (A := A) pos (Nat.sub_le M a)
  obtain ⟨l',u'⟩ := received_samples (A := A) pos (Nat.sub_le (M+1) a)
  have ha1 : a ≤ M + 1 := physical.trans (Nat.le_succ M)
  have hMa : M - a + a = M := Nat.sub_add_cancel physical
  have hM1a : M + 1 - a + a = M + 1 := Nat.sub_add_cancel ha1
  have h2Ma : 2 * M - a + a = 2 * M := Nat.sub_add_cancel (by linarith)
  refine ⟨by linarith,?_,?_,?_⟩
  · rw [l,l',Nat.sub_sub_self physical,Nat.sub_sub_self ha1]
  · rwa [show M+(M-a)=2*M-a by linarith] at u
  · rwa [show M+1+(M+1-a)=2*M-a+2 by linarith] at u'

theorem received_predecessor_union (A M : ℕ) (I : Finset ℕ) (bank : ℕ → Finset ℕ) (k) :
    receivedCell A M (I.biUnion bank) k=I.biUnion (fun i => receivedCell A M (bank i) k) := by
  ext r
  simp only [receivedCell,Finset.mem_filter,Finset.mem_biUnion]
  aesop

/-- Keep a record of every predecessor contributing to a physical radius,
while the target cell itself contains that radius once. -/
theorem predecessor_cell_multiplicity (A M : ℕ) (I : Finset ℕ) (bank : ℕ → Finset ℕ) (k) :
    (∑ i∈I, (receivedCell A M (bank i) k).card) =
    ∑ r∈receivedCell A M (I.biUnion bank) k, (I.filter (fun i => r∈bank i)).card := by
  let U := receivedCell A M (I.biUnion bank) k
  have eq (i : ℕ) (hi : i∈I) : receivedCell A M (bank i) k=U.filter (fun r => r∈bank i) := by
    ext r
    simp only [U,receivedCell,Finset.mem_filter,Finset.mem_biUnion]
    aesop
  calc
    _ = ∑ i∈I, (U.filter (fun r => r∈bank i)).card :=
      Finset.sum_congr rfl fun i hi => congrArg Finset.card (eq i hi)
    _ = _ := by simp_rw [Finset.card_filter]; rw [Finset.sum_comm]

/-- Turnover on any two clipped banks of lower addresses. T is retained,
R is released from the old bank, and B is newly blocked on the new bank.
Entrants and exits are charged separately at the banks' physical edges. -/
theorem clipped_received_turnover (A m N : ℕ) (C D : Finset ℕ) :
    let V := C ∩ frameWinners A (2*m)
    let U := D ∩ frameWinners A (2*N)
    let T := U ∩ V
    let R := (U \ V) ∩ C
    let B := (V \ U) ∩ D
    let entrants := U \ C
    let exits := V \ D
    U=T ∪ R ∪ entrants ∧ V=T ∪ B ∪ exits ∧
      U.card=T.card+R.card+entrants.card ∧
      U.card+B.card+exits.card=V.card+R.card+entrants.card := by
  intro V U T R B entrants exits
  have vc : V⊆C := Finset.inter_subset_left
  have ud : U⊆D := Finset.inter_subset_left
  have part (X Y Z : Finset ℕ) (sub : Y⊆Z) :
      X=(X∩Y) ∪ ((X\Y)∩Z) ∪ (X\Z) ∧
      X.card=(X∩Y).card+((X\Y)∩Z).card+(X\Z).card := by
    have same : (X\Y)\Z=X\Z := by
      ext t
      simp only [Finset.mem_sdiff]
      have := fun ht : t∈Y => sub ht
      tauto
    have a := Finset.card_sdiff_add_card_inter X Y
    have b := Finset.card_sdiff_add_card_inter (X\Y) Z
    rw [same] at b
    refine ⟨?_,by linarith⟩
    ext t
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    by_cases h : t∈Y <;> by_cases g : t∈Z <;> simp_all
  obtain ⟨cu,uc⟩ := part U V C vc
  obtain ⟨cv,vv⟩ := part V U D ud
  rw [Finset.inter_comm V U] at cv vv
  exact ⟨cu,cv,uc,by dsimp [R,B,entrants,exits]; linarith⟩

/-- The canonical Peano populations have exactly the received winning
address sets on their full lower-prime banks. The same physical intersection
with a smaller bank is used for the clipped turnover above. -/
theorem native_peano_received {A W m N : ℕ} (pos : 0<A) (wheel : 2≤W) (size : 3≤m) (step : m≤N) :
    ∃ L : PeanoFivePopulationLedger W m N,
      L.winPrev=Finset.Icc 3 m ∩ frameWinners A (2*m) ∧
      L.winCurr=Finset.Icc 3 N ∩ frameWinners A (2*N) ∧
      L.winCurr.card=L.retainedTwin.card+L.relRough.card+L.relWheel.card+L.entrantWin.card ∧
      L.winCurr.card+L.blkRough.card+L.blkWheel.card+L.exitWin.card=
        L.winPrev.card+L.relRough.card+L.relWheel.card+L.entrantWin.card := by
  obtain ⟨L,old,new,count,balance,_⟩ := peano_five_population_winner_conservation wheel size step
  have carrier (t : ℕ) :
      ((Finset.Icc 3 t).filter Nat.Prime).filter (fun a => (2*t-a).Prime)=
        Finset.Icc 3 t ∩ frameWinners A (2*t) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_inter,ForwardBitmapStepping.mem_frameWinners pos]
    constructor
    · rintro ⟨⟨ha,lp⟩,up⟩
      exact ⟨ha,⟨Nat.le_of_succ_le ha.1,by rw [Nat.mul_div_right t Nat.two_pos]; exact ha.2⟩,lp,up⟩
    · rintro ⟨ha,_,lp,up⟩
      exact ⟨⟨ha,lp⟩,up⟩
  exact ⟨L,old.trans (carrier m),new.trans (carrier N),count,balance⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
