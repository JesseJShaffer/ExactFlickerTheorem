import Goldbach.AnalyticLegacy.CosetContinuationAnalytic
import Goldbach.Research.ProofPathChecks.PrimorialRailCells
import Goldbach.Research.ProofPathChecks.SixRailWaveSync
import Goldbach.Research.ProofPathChecks.SquareSourceReturns
import Goldbach.Research.PairedContinuation.CayleyShieldWaveWindow
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Dirichlet-backed `PrimesInAP` theorems split out of `ProofPathChecks` and
`CayleyShieldWaveWindow` (quarantined in `GoldbachAnalyticLegacy`). -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.ProofPathChecksAnalytic

open Goldbach.Research
open Goldbach.Research.ProofPathChecks
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.ProofPathChecks.PrimorialRailCells
  (cellTarget seedBase seedSlots phase seed_table lower_seed_wins)
open Goldbach.Research.ProofPathChecks.PrimorialBisection (familyTarget)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (mem_primeWindow)
open Goldbach.Research.ProofPathChecks.SixRailWaveSync
  (step165Offsets step165_mixed_rail_winners)
open Goldbach.Research.ProofPathChecks.TranslatedRowCover
  (phaseRows bankRows translated_upper translated_subset_phase)
open Goldbach.Research.ProofPathChecks.RailCellMoments (placedRows mem_placed)
open Goldbach.Research.ProofPathChecks.SquareSourceReturns (CoversReduced)
open ExactSpecies.SixRail_EvenSpecies (oddCoreSpecies5Of)

/-- Every rail has arbitrarily large cells with four or five specified simultaneous FTDM hits. -/
theorem unbounded_shared_seed_cells {A : ℕ} (hA : 0<A) (i : Fin 6) (H : ℕ) :
    ∃ k g, H<k ∧ g.Prime ∧
      (seedSlots i).card = (if i.val=2 ∨ i.val=3 then 5 else 4) ∧
      ∀ j ∈ seedSlots i, seedBase i+12*j.val ∈ frameWinners A (cellTarget k i j) ∧
        seedBase i+12*j.val+g=cellTarget k i j := by
  obtain ⟨hc,hb,hr,hcount⟩ := seed_table i
  obtain ⟨g,hbig,hg,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (60*H+100) (by norm_num : 60≠0) hc
  let k := (g+seedBase i)/60
  have hres := hmod.add_right (seedBase i)
  change (g+seedBase i)%60=(phase i+seedBase i)%60 at hres
  have he : 60*k+2*i.val=g+seedBase i := by
    dsimp [k]; rw [← hr, ← hres]; exact Nat.div_add_mod (g+seedBase i) 60
  refine ⟨k,g,by linarith [i.isLt],hg,hcount,?_⟩
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  have := j.isLt
  have hs : seedBase i+12*j.val+g=cellTarget k i j := by dsimp [cellTarget]; rw [he]; ring
  exact ⟨lower_seed_wins hA hp hg (by linarith) hs,hs⟩

/-- On the existing rail-8 progression the same prime supplies the target and three neighbors. -/
theorem unbounded_four_on_residual_family {A : ℕ} (hA : 0<A) (H : ℕ) :
    ∃ t g, H<t ∧ g.Prime ∧ 31+g=familyTarget t ∧
      ∀ j : Fin 4, 7+12*j.val ∈ frameWinners A (7268+37777740*t+12*j.val) ∧
        7+12*j.val+g=7268+37777740*t+12*j.val := by
  obtain ⟨g,hbig,hg,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (37777740*(H+1))
    (by norm_num : 37777740 ≠ 0) (by norm_num : Nat.Coprime 7261 37777740)
  change g%37777740=7261%37777740 at hmod
  have hmod' : g%37777740=7261 := hmod.trans (by norm_num)
  let t := g/37777740
  have he : g=7261+37777740*t := by dsimp [t]; rw [← hmod', Nat.mod_add_div]
  have primes : ∀ j : Fin 4, Nat.Prime (7+12*j.val) := by
    intro j; fin_cases j <;> norm_num
  refine ⟨t,g,by linarith,hg,by unfold familyTarget; rw [he]; ring,?_⟩
  intro j
  have := j.isLt
  have hs : 7+12*j.val+g=7268+37777740*t+12*j.val := by rw [he]; ring
  exact ⟨lower_seed_wins hA (primes j) hg (by linarith) hs,hs⟩

/-- Every synchronized midpoint phase has arbitrarily large witnessed targets with
all FTDM winners in the interior, beyond any two fixed Extremis and midpoint windows. -/
theorem interior_winners_on_each_phase {W : ℕ} (hW : 0 < W) (h6 : 6 ∣ W) (phase R H : ℕ) :
    ∃ M, H < M ∧ M % (2*W) = phase % (2*W) ∧ (2*M)%12 = (2*phase)%12 ∧
      (frameWinners W (2*M)).Nonempty ∧
      ∀ a ∈ frameWinners W (2*M), R < a ∧ R < M-a := by
  obtain ⟨M, hm, hc, ⟨G,_⟩, hext, hmid⟩ :=
    Goldbach.AnalyticLegacy.CosetContinuationAnalytic.prime_pair_outside_both_windows
      (W := 2*W) (by linarith) phase R H
  have hm6 : M%6 = phase%6 := hc.of_dvd (dvd_trans h6 (dvd_mul_left W 2))
  have hmod12 (n : ℕ) : (2 * n) % 12 = 2 * (n % 6) := by
    have hn := Nat.div_add_mod n 6
    have hlt : 2 * (n % 6) < 12 := by linarith [Nat.mod_lt n (by norm_num : 0 < 6)]
    rw [show 2 * n = 12 * (n / 6) + 2 * (n % 6) by linarith, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨M, hm, hc, by rw [hmod12 M, hmod12 phase, hm6],
    (frameWinners_nonempty_iff_goldbach hW _).mpr ⟨G⟩, ?_⟩
  intro a h
  obtain ⟨⟨_, ha⟩, hl, hu⟩ := (mem_frameWinners hW).mp h
  have haM : a ≤ M := by rwa [Nat.mul_div_cancel_left M Nat.zero_lt_two] at ha
  constructor
  · exact lt_of_not_ge (fun h => hext a h hu)
  · by_contra hn
    have hh := (hmid (M-a) (Nat.le_of_not_lt hn)).1
    exact hh (by rw [Nat.sub_sub_self haM]; exact hl)

theorem step165_unbounded_ftdm_examples {W : ℕ} (hW : 0 < W) (H : ℕ) :
    ∃ p, H < p ∧ p.Prime ∧ ∀ d ∈ step165Offsets,
      d ∈ frameWinners W (p+d) ∧ oddCoreSpecies5Of (p+d) = .Core_Mixed ∧
      (p+d)%12 = (if d = 89 ∨ d = 1709 then 6 else 0) := by
  obtain ⟨p, hsize, hp, hphase⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (H+11159) (by norm_num : 151200 ≠ 0) (Nat.coprime_one_left _)
  exact ⟨p, by linarith, hp, fun _ hd => step165_mixed_rail_winners hW hp (by linarith) hphase hd⟩

/-- Every fixed centered radius bound eventually misses on the 420k track,
even at targets that have a prime pair. The multiplier exceeds any chosen K. -/
theorem fixedWindowMissesOn420 (R K : ℕ) :
    ∃ k, K < k ∧ (frameWinners 210 (420*k)).Nonempty ∧
      ∀ a ∈ frameWinners 210 (420*k), R < 210*k-a := by
  obtain ⟨M,hm,hphase,_,win,far⟩ :=
    interior_winners_on_each_phase (W := 210)
      (by norm_num) (show 6 ∣ 210 from ⟨35,rfl⟩) 0 R (210*K)
  have hc : M%420 = 0 := hphase
  obtain ⟨k,hk⟩ : 210 ∣ M := (show 210 ∣ 420 from ⟨2,rfl⟩).trans (Nat.dvd_of_mod_eq_zero hc)
  have he : 2*M = 420*k := by linarith
  rw [he] at win far
  exact ⟨k,by linarith,win,fun a ha => hk ▸ (far a ha).2⟩

/-- Dirichlet supplies the same lower address at arbitrarily late translated cells
exactly when its actual upper address is a unit of the stride. -/
theorem phase_iff_arbitrarily_late {A Y k D : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (c a : ℕ) :
    a ∈ phaseRows Y k c D ↔
      ∀ H : ℕ, ∃ j : ℕ, H<j ∧ a ∈ placedRows A Y (k+D*j) c := by
  constructor
  · intro ha H
    obtain ⟨hw,hu⟩ := Finset.mem_filter.mp ha
    obtain ⟨hal,hah,hp⟩ := mem_primeWindow.mp hw
    let g := 60*k+c-a
    obtain ⟨q,hbig,hq,he⟩ := Nat.forall_exists_prime_gt_and_modEq
      (g+(60*D)*H) (by linarith : 60*D≠0) hu
    have hgq : g≤q := (Nat.le_add_right g ((60*D)*H)).trans hbig.le
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hgq).mp he.symm
    have heq : q=g+(60*D)*j := by rw [← hj, Nat.add_sub_of_le hgq]
    have hjH : H<j := by
      by_contra! h
      have := Nat.mul_le_mul_left (60*D) h
      linarith
    refine ⟨j,hjH,(mem_placed hA (hk.trans (Nat.le_add_right k (D*j)))).mpr
      ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hp,?_⟩⟩
    rwa [translated_upper hk hah, ←heq]
  · intro h
    obtain ⟨j,hj,ha⟩ := h 0
    exact translated_subset_phase hA hk hD hj c ha

/-- A common finite bank supplies the complete phase set on any finite set of offsets,
including all six rails of five. Every chosen translation can exceed a specified bound. -/
theorem finite_bank_all_offsets {A Y k D : ℕ} (hA : 0<A) (hk : Y≤k) (hD : 0<D)
    (C : Finset ℕ) (H : ℕ) :
    ∃ J : Finset ℕ, (∀ j∈J, H<j) ∧ ∀ c∈C, bankRows A Y k c D J = phaseRows Y k c D := by
  classical
  let rows := C.biUnion fun c => (phaseRows Y k c D).image fun a => (c,a)
  have supply (r : ↥rows) : ∃ j, H<j ∧ r.val.2 ∈ placedRows A Y (k+D*j) r.val.1 := by
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp r.property
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hc
    rw [←he]
    exact (phase_iff_arbitrarily_late hA hk hD c a).mp ha H
  choose pick good using supply
  let J := Finset.univ.image pick
  refine ⟨J,?_,?_⟩
  · intro j hj
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
    exact (good r).1
  · intro c hc
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨j,hj,hd⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
      exact translated_subset_phase hA hk hD (by have := (good r).1; linarith) c hd
    · intro a ha
      have hr : (c,a) ∈ rows := Finset.mem_biUnion.mpr
        ⟨c,hc,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
      let r : ↥rows := ⟨(c,a),hr⟩
      exact Finset.mem_biUnion.mpr ⟨pick r,Finset.mem_image_of_mem _ (Finset.mem_univ r),(good r).2⟩

/-- On a phase row, the original pair is prime exactly when every square-onset
source can be included in a stride on which this same lower row returns. -/
theorem placed_iff_square_source_replays {A Y k c a D : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (ha : a ∈ phaseRows Y k c D) :
    a ∈ placedRows A Y k c ↔ ∀ p : ℕ, p.Prime → p^2≤60*k+c-a →
      ∀ H : ℕ, ∃ j : ℕ, H<j ∧ a ∈ placedRows A Y (k+(D*p)*j) c := by
  obtain ⟨hw,hu⟩ := Finset.mem_filter.mp ha
  obtain ⟨hal,hah,hp⟩ := mem_primeWindow.mp hw
  let g := 60*k+c-a
  have hg : 2≤g := by dsimp [g]; exact Nat.le_sub_of_add_le (by linarith [hp.two_le])
  constructor
  · intro h p hpr hs
    have hgp := ((mem_placed hA hk).mp h).2.2
    have hlt : p<g := by
      change p^2≤g at hs
      nlinarith [hpr.two_le]
    apply (phase_iff_arbitrarily_late hA hk (Nat.mul_pos hD hpr.pos) c a).mp
    refine Finset.mem_filter.mpr ⟨hw,?_⟩
    rw [←Nat.mul_assoc,Nat.coprime_mul_iff_right]
    exact ⟨hu,hgp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpr.pos hlt)⟩
  · intro h
    refine (mem_placed hA hk).mpr ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hp,?_⟩
    change g.Prime
    by_contra hc
    let p := g.minFac
    have hpr : p.Prime := Nat.minFac_prime (by linarith)
    have hs : p^2≤g := Nat.minFac_sq_le_self (by linarith) hc
    have hphase := (phase_iff_arbitrarily_late hA hk (Nat.mul_pos hD hpr.pos) c a).mpr (h p hpr hs)
    have hunit := (Finset.mem_filter.mp hphase).2
    have hd : p ∣ 60*(D*p) := dvd_mul_of_dvd_right (dvd_mul_left p D) 60
    have hone := Nat.eq_one_of_dvd_coprimes hunit (Nat.minFac_dvd g) hd
    exact hpr.ne_one hone

private noncomputable def firstInClass (m r : ℕ) : ℕ :=
  if h : 0<m ∧ r.Coprime m then Nat.find (Nat.forall_exists_prime_gt_and_modEq 0 h.1.ne' h.2)
  else 0

noncomputable def firstPrimeCeiling (X : ℕ) : ℕ :=
  ((Finset.range (X+1)) ×ˢ (Finset.range (X+1))).sup fun v => firstInClass v.1 v.2

theorem firstPrimeCeiling_spec (X : ℕ) : CoversReduced X (firstPrimeCeiling X) := by
  intro m hm hmX r hr hunit
  refine ⟨firstInClass m r,?_,?_⟩
  · exact Finset.le_sup (s := (Finset.range (X+1)) ×ˢ (Finset.range (X+1)))
      (f := fun v => firstInClass v.1 v.2) (b := (m,r))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by linarith),Finset.mem_range.mpr (by linarith)⟩)
  · rw [firstInClass,dite_eq_left ⟨hm,hunit⟩]
    exact (Nat.find_spec (Nat.forall_exists_prime_gt_and_modEq 0 hm.ne' hunit)).2

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.ProofPathChecksAnalytic
