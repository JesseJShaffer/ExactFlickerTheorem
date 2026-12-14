import Topologies.SignedCoordinateGridTopology
import FlickerWaveform.ExactSpeciesBridge
import Goldbach.Research.ProofPathChecks.SixRailWaveSync
import Goldbach.Research.PairedContinuation.CofactorWindow
import Goldbach.Research.PvenChannelPartition

/-! Two received endpoint species at each physical lower address, with the exact
proper-source count below an aligned quarter of the target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open Goldbach.Research
open Goldbach.Research.ProofPathChecks.SixRailWaveSync
open Goldbach.Research.PairedContinuation
open Goldbach.Research.TwinGoldbachTransfer (cleared)
open Goldbach.Research.CatalanCorrelatedOwners (squareStrike cutoffPulseRows)
open Goldbach.Research.PairedFTDMWave (clockPulse_eq firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (decodeFTDMSample_reconstruct_and_rsc_sound)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (mem_derivedGeneratorFinset_iff_prime)
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open FlickerWaveform.ExactSpeciesBridge (mirroredSpeciesPairTensor exactSpeciesOf_eq_PA_iff_prime)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec_eq_true_iff_prime)

/-- Lower addresses of one typed cell, prior to any cardinal projection. -/
def rowCell (A E : ℕ) (C : Finset ℕ) (l u : ExactSpecies14) : Finset ℕ :=
  C.filter fun a =>
    let row := pairedRead A E (readTDMBurauState A a)
    row.1.species14 = l ∧ row.2.species14 = u

theorem rowCell_at {A M : ℕ} (hA : 0 < A) (C : Finset ℕ)
    (fit : ∀ a ∈ C, 2 ≤ a ∧ a ≤ M) (l u : ExactSpecies14) :
    rowCell A (2*M) C l u = C.filter (fun a => exactSpeciesOf a = l ∧ exactSpeciesOf (2*M-a) = u) := by
  apply Finset.filter_congr
  intro a ha
  obtain ⟨h₂, hm⟩ := fit a ha
  have sound (n : ℕ) (hn : 2 ≤ n) := (decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA hn).2.2.2.2.2.2.2.2.2.1.2.1
  have ha2M : a ≤ 2*M := by linarith
  have hhi : 2 ≤ 2*M-a := Nat.le_sub_of_add_le (by linarith)
  simp only [pairedRead_at hA ha2M, sound a h₂, sound (2*M-a) hhi]

/-- The existing tensor uses radii; reflection is injective on the physical clip. -/
theorem tensor_eq_physical_rows {A M : ℕ} (hA : 0 < A) (C : Finset ℕ)
    (fit : ∀ a ∈ C, 2 ≤ a ∧ a ≤ M) (l u : ExactSpecies14) :
    mirroredSpeciesPairTensor M (C.image (fun a => M-a)) l u =
      (rowCell A (2*M) C l u).card := by
  rw [rowCell_at hA C fit]
  let good := C.filter fun a => exactSpeciesOf a = l ∧ exactSpeciesOf (2*M-a) = u
  have hrefl (a : ℕ) (hm : a ≤ M) : M - (M - a) = a ∧ M + (M - a) = 2 * M - a := by
    have h1 : M - a + a = M := Nat.sub_add_cancel hm
    have h2 : 2 * M - a + a = 2 * M := Nat.sub_add_cancel (by linarith)
    exact ⟨Nat.sub_sub_self hm, by linarith⟩
  have hset : (C.image (fun a => M-a)).filter (fun d => exactSpeciesOf (M-d) = l ∧
      exactSpeciesOf (M+d) = u) = good.image (fun a => M-a) := by
    ext d
    constructor
    · intro h
      obtain ⟨im, hl, hu⟩ := Finset.mem_filter.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp im
      have hm := (fit a ha).2
      rw [(hrefl a hm).1] at hl
      rw [(hrefl a hm).2] at hu
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl, hu⟩, rfl⟩
    · intro h
      obtain ⟨a, hg, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hl, hu⟩ := Finset.mem_filter.mp hg
      have hm := (fit a ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha,
        by rw [(hrefl a hm).1]; exact hl,
        by rw [(hrefl a hm).2]; exact hu⟩
  unfold mirroredSpeciesPairTensor
  rw [hset]
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have h₁ := (fit a (Finset.mem_filter.mp ha).1).2
  have h₂ := (fit b (Finset.mem_filter.mp hb).1).2
  change M-a=M-b at heq
  have haM := Nat.sub_add_cancel h₁
  have hbM := Nat.sub_add_cancel h₂
  linarith

theorem quarter_size {H : ℕ} (hH : 36 ≤ H) :
    let k := H.sqrt/2+1
    H < 4*k^2 ∧ H/k < k^2 := by
  intro k
  have hs := Nat.sqrt_lt'.mp (by
    dsimp [k]
    linarith [Nat.div_add_mod H.sqrt 2, Nat.mod_lt H.sqrt (by norm_num : 0 < 2)] : H.sqrt < 2*k)
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 from rfl] at hs
  have hk : 4 ≤ k := by
    have h6 : 6 ≤ H.sqrt := Nat.le_sqrt.mpr hH
    have h3 : 3 ≤ H.sqrt / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    dsimp [k]; linarith
  have hfour : H < 4*k^2 := hs
  refine ⟨hfour, (Nat.div_lt_iff_lt_mul (by linarith : 0 < k)).mpr ?_⟩
  exact hfour.trans_le (by simpa only [Nat.mul_comm (k^2) k] using Nat.mul_le_mul_right (k^2) hk)

private theorem head_lpf {A b a : ℕ} {C : Finset ℕ} {f : ℕ → ℕ}
    (ha : a ∈ C) (hn : 2 ≤ f a) (miss : a ∉ cutoffPulseRows A b C f)
    (composite : ¬(f a).Prime) : b < (f a).minFac := by
  by_contra! h
  have hp := Nat.minFac_prime (show f a ≠ 1 by linarith)
  have hsq := Nat.minFac_sq_le_self (by linarith : 0 < f a) composite
  apply miss
  exact Finset.mem_biUnion.mpr ⟨_, mem_derivedGeneratorFinset_iff_prime.mpr ⟨h, hp⟩,
    Finset.mem_filter.mpr ⟨ha, (by simpa [sq] using hsq), by simp [clockPulse_eq hp.pos, Nat.minFac_dvd]⟩⟩

theorem quarter_row {A W E a : ℕ} {C : Finset ℕ} (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E)
    (ha : a ∈ cleared A ((E-5).sqrt/2) C id (fun x => E-x)) :
    a.Prime ∧ ((E-a).Prime ∨ ∃ p q, p.Prime ∧ q.Prime ∧ (E-5).sqrt/2 < p ∧
      p ≤ q ∧ E-a = p*q) := by
  obtain ⟨hC, hmiss⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨h5, hcut⟩ := fit a hC
  have hW : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hE5 : E - 5 + 5 = E :=
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos (by linarith : 0 < E - 5)))
  have hu : 2 ≤ E-a := Nat.le_sub_of_add_le (by linarith)
  have lo : a.Prime := by
    by_contra hc
    have hmin := head_lpf (f := id) hC (by change 2 ≤ a; linarith) (fun h => hmiss (Finset.mem_union_left _ h)) hc
    have upper := hcut.trans (aligned_quarter_below_square W E)
    have lower := Nat.minFac_sq_le_self (by linarith : 0 < a) hc
    have hpow := Nat.pow_le_pow_left (by exact hmin : (E-5).sqrt/2+1 ≤ a.minFac) 2
    linarith
  refine ⟨lo, ?_⟩
  by_cases hp : (E-a).Prime
  · exact Or.inl hp
  · right
    have hmin := head_lpf (f := (fun x => E-x)) hC hu (fun h => hmiss (Finset.mem_union_right _ h)) hp
    have hc : earlierOwnersClear A ((E-5).sqrt/2+1) (E-a) := by
      rw [earlierOwnersClear, firstPulseOwner_eq hu]
      exact Or.inr hmin
    have prod := composite_mem_upperProducts (A := A) (z := (E-5).sqrt/2+1) (L := 0) (H := E-5)
      (Nat.succ_pos _) (Nat.zero_le _) (Nat.sub_le_sub_left h5 E) hu (quarter_size hH).2 hc hp
    obtain ⟨p, hpm, hqp⟩ := Finset.mem_biUnion.mp prod
    obtain ⟨q, hqm, hprod⟩ := Finset.mem_image.mp hqp
    obtain ⟨hpi, hprime⟩ := Finset.mem_filter.mp hpm
    obtain ⟨hqi, hqprime, _⟩ := Finset.mem_filter.mp hqm
    exact ⟨p,q,(isPrimeSqrtExec_eq_true_iff_prime _).mp hprime,
      (isPrimeSqrtExec_eq_true_iff_prime _).mp hqprime,(Finset.mem_Icc.mp hpi).1,
      (Finset.mem_Icc.mp hqi).1,hprod.symm⟩

private theorem upper_shape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    exactSpeciesOf (p*q) = (if p=q then .SQ_A else .P_B) := by
  rw [← (PvenChannelPartition.pven_progression_exact hp hq.pos).2]
  split
  · rename_i he; subst q; exact (PvenChannelPartition.prime_power_steps hp).2.1
  · rename_i hne; exact (PvenChannelPartition.distinct_prime_step hp hq hne).1

/-- Exact three-cell identity for every selected subset of the aligned quarter. -/
theorem quarter_typed_balance {A W E : ℕ} {C : Finset ℕ} (hA : 0 < A) (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E) :
    let V := cleared A ((E-5).sqrt/2) C id (fun x => E-x)
    V.card = (V ∩ frameWinners A E).card +
      (V.filter (fun a => exactSpeciesOf (E-a) = .SQ_A)).card +
      (V.filter (fun a => exactSpeciesOf (E-a) = .P_B)).card := by
  intro V
  let f := fun a => exactSpeciesOf (E-a)
  let K : Finset ExactSpecies14 := {.P_A, .SQ_A, .P_B}
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have bounds (a : ℕ) (ha : a ∈ V) : 5 ≤ a ∧ a ≤ E/2 := by
    have hh := fit a (Finset.mem_sdiff.mp ha).1
    exact ⟨hh.1, (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith [hh.2, Nat.sub_le E 5])⟩
  have maps : (↑V : Set ℕ).MapsTo f K := by
    intro a ha
    obtain ⟨_, cases⟩ := quarter_row hH fit ha
    change f a ∈ K
    rcases cases with hp | ⟨p,q,hp,hq,_,_,hprod⟩
    · have hh := bounds a ha
      have hs := (exactSpeciesOf_eq_PA_iff_prime (n := E-a)
        (Nat.le_sub_of_add_le (by linarith [hh.1, hh.2, Nat.div_mul_le_self E 2]))).mpr hp
      simp [f, K, hs]
    · dsimp only [f]; rw [hprod, upper_shape hp hq]
      by_cases he : p=q <;> simp [K, he]
  have wins : V.filter (fun a => f a = .P_A) = V ∩ frameWinners A E := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter, mem_frameWinners hA]
    apply and_congr_right
    intro ha
    have hh := bounds a ha
    have low := (quarter_row hH fit ha).1
    have pa := exactSpeciesOf_eq_PA_iff_prime (n := E-a)
      (Nat.le_sub_of_add_le (by linarith [hh.1, hh.2, Nat.div_mul_le_self E 2]))
    simp [f, pa, low, show 2 ≤ a by linarith [hh.1], hh.2]
  have mass := Finset.card_eq_sum_card_fiberwise maps
  simp [K] at mass
  rw [← wins]
  dsimp only [f] at mass ⊢
  linarith

/-- Only one source can pass the proper onset test at a surviving semiprime. -/
theorem proper_owner_of_product {d p q : ℕ} (hd : d.Prime) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (dvd : d ∣ p*q) (onset : d*d ≤ p*q) : d = p := by
  rcases hd.dvd_mul.mp dvd with dl | dr
  · exact (Nat.prime_dvd_prime_iff_eq hd hp).mp dl
  · have eq := (Nat.prime_dvd_prime_iff_eq hd hq).mp dr
    subst d
    have := Nat.le_of_mul_le_mul_right onset hq.pos
    linarith

theorem cofactor_table_bound {H p q : ℕ} (hH : 36 ≤ H) (hp : H.sqrt/2 < p) (hi : p*q ≤ H) :
    q < 4*(H.sqrt/2+1) := by
  let k := H.sqrt/2+1
  have hs := (quarter_size hH).1
  change H < 4*k^2 at hs
  have hk : k ≤ p := hp
  by_contra! bad
  have prod := Nat.mul_le_mul hk bad
  change k*(4*k) ≤ p*q at prod
  nlinarith

/-- Source-square phase on the physical lower address. -/
theorem square_phase {a E p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hit : a + p*p = E) :
    a%24 = (E-1)%24 := by
  have n2 : p%2 ≠ 0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)
    linarith
  have n3 : p%3 ≠ 0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    linarith
  have sig := (Topologies.SignedCoordinateGridTopology.neg_coprime_six_sq_mod_6_12_24 n2 n3).2.2
  have hdm := Int.mul_ediv_add_emod (-((p * p : ℕ) : ℤ)) 24
  have hq_eq : ((p * p : ℕ) : ℤ) = 24 * (-((-((p * p : ℕ) : ℤ)) / 24) - 1) + 1 := by linarith
  have hp4 : 4 ≤ p := Nat.succ_le_of_lt hp3
  have hp16 : 16 ≤ p * p := by nlinarith
  have h16 : (16 : ℤ) ≤ ((p * p : ℕ) : ℤ) := by exact_mod_cast hp16
  have hq_nn : 0 ≤ -((-((p * p : ℕ) : ℤ)) / 24) - 1 := by linarith
  obtain ⟨k, hkZ⟩ : ∃ k : ℕ, (k : ℤ) = -((-((p * p : ℕ) : ℤ)) / 24) - 1 :=
    ⟨(-((-((p * p : ℕ) : ℤ)) / 24) - 1).toNat, Int.toNat_of_nonneg hq_nn⟩
  have hsqZ : ((p * p : ℕ) : ℤ) = ((24 * k + 1 : ℕ) : ℤ) := by
    rw [hq_eq, ← hkZ]
    push_cast
    rfl
  have hsq : p * p = 24 * k + 1 := Int.ofNat.inj hsqZ
  have h1E : 1 ≤ E := by linarith
  have hE1 : E - 1 = a + 24 * k := by
    have hsub := Nat.sub_add_cancel h1E
    linarith
  rw [hE1, Nat.add_mul_mod_self_left]

theorem no_square_on_four_mod_six {E a p : ℕ} (ha : a.Prime) (h5 : 5 ≤ a)
    (hp : p.Prime) (hp3 : 3 < p) (rail : E % 6 = 4) : a+p*p ≠ E := by
  intro hit
  have phase := square_phase hp hp3 hit
  have hmod3 (n : ℕ) : (n % 24) % 3 = n % 3 := by
    have hdm := Nat.div_add_mod n 24
    have h := congrArg (· % 3) (show n % 24 + 3 * (8 * (n / 24)) = n by linarith)
    rw [Nat.add_mul_mod_self_left] at h
    exact h
  have nat3 : 3 ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    have hE6 := Nat.div_add_mod E 6
    have h1E : 1 ≤ E := by linarith [Nat.zero_le (E / 6)]
    have hE1 : E - 1 = 3 * (2 * (E / 6) + 1) := by linarith [Nat.sub_add_cancel h1E]
    calc
      a % 3 = (a % 24) % 3 := (hmod3 a).symm
      _ = ((E - 1) % 24) % 3 := by rw [phase]
      _ = (E - 1) % 3 := hmod3 (E - 1)
      _ = (3 * (2 * (E / 6) + 1)) % 3 := by rw [hE1]
      _ = 0 := Nat.mul_mod_right 3 _
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp nat3
  linarith

private theorem prime_misses_onset {A p n : ℕ} (hp : p.Prime) (hn : n.Prime) :
    ¬ squareStrike A p n := by
  rintro ⟨onset, pulse⟩
  have hd : p ∣ n := by simpa [clockPulse_eq hp.pos] using pulse
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
  nlinarith [hp.two_le]

/-- On an aligned quarter the existing numerical lower bound is the exact FTDM count. -/
theorem quarter_floor_exact {A W E : ℕ} {C : Finset ℕ} (hA : 0 < A) (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E) :
    TwinGoldbachTransfer.clippedFloor A (E-5) ((E-5).sqrt/2) C id (fun a => E-a) =
      (C ∩ frameWinners A E).card := by
  let b := (E-5).sqrt/2
  let V := cleared A b C id (fun a => E-a)
  let D := PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset (E-5).sqrt \
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset b
  let hits := TwinGoldbachTransfer.sourceHits A V id (fun a => E-a)
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have pr {d : ℕ} (hd : d ∈ D) : d.Prime := (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_sdiff.mp hd).1).2
  have upper {a d : ℕ} (hd : d ∈ D) (ha : a ∈ hits d) : a ∈ V ∧ squareStrike A d (E-a) := by
    obtain ⟨hv, h⟩ := Finset.mem_filter.mp ha
    exact ⟨hv, h.resolve_left (prime_misses_onset (pr hd) (quarter_row hH fit hv).1)⟩
  have disj : (↑D : Set ℕ).PairwiseDisjoint hits := by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro a had hae
    obtain ⟨hv, sd⟩ := upper hd had
    have se := (upper he hae).2
    rcases (quarter_row hH fit hv).2 with prime | ⟨p,q,hp,hq,_,hle,hprod⟩
    · exact prime_misses_onset (pr hd) prime sd
    · have only (r : ℕ) (hr : r.Prime) (s : squareStrike A r (E-a)) : r=p := by
        obtain ⟨onset, clock⟩ := s
        rw [hprod] at onset clock
        have divides : r ∣ p*q := by simpa [clockPulse_eq hr.pos] using clock
        exact proper_owner_of_product hr hp hq hle divides (by simpa only [sq] using onset)
      exact hne ((only d (pr hd) sd).trans (only e (pr he) se).symm)
  have sub : D.biUnion hits ⊆ V := Finset.biUnion_subset.mpr
    fun _ _ => Finset.filter_subset _ _
  have hh (a : ℕ) (ha : a ∈ C) : (2 ≤ id a ∧ id a ≤ E-5) ∧ (2 ≤ E-a ∧ E-a ≤ E-5) := by
    obtain ⟨h5, hlt⟩ := fit a ha
    dsimp only [id]
    have hE5 : E - 5 + 5 = E :=
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos (by linarith : 0 < E - 5)))
    exact ⟨⟨by linarith, by linarith⟩, ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_sub_left h5 E⟩⟩
  have allWins : C.filter (fun a => (id a).Prime ∧ (E-a).Prime) = C ∩ frameWinners A E := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter, mem_frameWinners hA, id_eq]
    apply and_congr_right
    intro ha
    obtain ⟨h5, hlt⟩ := fit a ha
    have h2 : 2 ≤ a := by linarith
    have hhalf : a ≤ E / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith [Nat.sub_le E 5])
    simp [h2, hhalf]
  calc
    _ = V.card - ∑ d ∈ D, (hits d).card := rfl
    _ = (V \ D.biUnion hits).card := by rw [Finset.card_sdiff_of_subset sub, Finset.card_biUnion disj]
    _ = _ := congrArg Finset.card ((TwinGoldbachTransfer.tail_survivors_eq (A := A) (z := b)
      C id (fun a => E-a) hh).trans allWins)

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
