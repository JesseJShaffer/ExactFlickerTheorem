import Goldbach.Research.ProofPathChecks.PrimorialRailCells
import Mathlib.Algebra.Order.Chebyshev

/-! Two moments of the physically placed reflected prime rows in a primorial cell.
The later LPF strikes, including repeated prime powers, each remove one address. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.RailCellMoments

open Goldbach.Research.ProofPathChecks.PrimorialRailCells (cellTarget)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
  (centeredWidth centeredMargin centered_margin_iff_window_pair primeWindow mem_primeWindow)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners pairedRead pairedRead_at)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)

/-- A common physical lower interval works for every offset and block index in this scale band. -/
theorem scale_placement {Y k c a : ℕ} (hY : 60≤Y) (hk : Y≤k) (hk' : 3*k<4*Y)
    (hc : c<60) (ha : a ∈ Finset.Ico (9*Y) (10*Y)) :
    a ∈ Finset.Ico (6*k) (12*k) ∧
    60*k+c-a ∈ Finset.Ico (48*k) (54*k) ∧ a≤(60*k+c)/2 := by
  simp only [Finset.mem_Ico] at *
  omega

def placedRows (A Y k c : ℕ) := frameWinners A (60*k+c) ∩ Finset.Ico (9*Y) (10*Y)

theorem mem_placed {A Y k c a : ℕ} (hA : 0<A) (hk : Y≤k) :
    a ∈ placedRows A Y k c ↔
      a ∈ Finset.Ico (9*Y) (10*Y) ∧ a.Prime ∧ (60*k+c-a).Prime := by
  rw [placedRows, Finset.mem_inter, mem_frameWinners hA]
  constructor
  · tauto
  · rintro ⟨ha,hp,hq⟩
    have := (Finset.mem_Ico.mp ha).2
    exact ⟨⟨⟨hp.two_le,by omega⟩,hp,hq⟩,ha⟩

theorem centered_margin_of_placed {A Y k c : ℕ} (hA : 0<A) (hY : 60≤Y) (hk : Y≤k)
    (hk' : 3*k<4*Y) (hc : c<60) (hn : (placedRows A Y k c).Nonempty) :
    centeredMargin 6 (60*k+c) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hI,hp,hq⟩ := (mem_placed hA hk).mp ha
  obtain ⟨hl,hu,hle⟩ := scale_placement hY hk hk' hc hI
  apply (centered_margin_iff_window_pair (by decide : 0<6) (by omega : 200*6≤60*k+c)).mpr
  have hx : centeredWidth 6 (60*k+c)=6*k := by unfold centeredWidth; omega
  rw [hx]
  obtain ⟨hal,hah⟩ := Finset.mem_Ico.mp hl
  obtain ⟨hgl,hgh⟩ := Finset.mem_Ico.mp hu
  exact ⟨(a,60*k+c-a),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨mem_primeWindow.mpr ⟨hal,by omega,hp⟩,mem_primeWindow.mpr ⟨by omega,by omega,hq⟩⟩,by dsimp; omega⟩⟩

def upperOwner (A E a : ℕ) := (pairedRead A E (readTDMBurauState A a)).2.lpfDivisor

theorem upperOwner_eq {A E a : ℕ} (hA : 0<A) (hg : a+2≤E) :
    upperOwner A E a = (E-a).minFac := by
  rw [upperOwner,pairedRead_at hA (by omega)]
  exact (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div (by omega : 2≤E-a)).1

def headRows (A z Y E : ℕ) := (primeWindow (9*Y) (10*Y)).filter fun a =>
  upperOwner A E a = E-a ∨ z<upperOwner A E a

def tailRows (A z Y E : ℕ) := (headRows A z Y E).filter fun a => upperOwner A E a ≠ E-a

/-- Subtract each upper obstruction on its unique least-owner row from the chosen head. -/
theorem owner_balance {A Y k : ℕ} (hA : 0<A) (hY : 1≤Y) (hk : Y≤k) (z c : ℕ) :
    (placedRows A Y k c).card + (tailRows A z Y (60*k+c)).card =
      (headRows A z Y (60*k+c)).card := by
  let E := 60*k+c
  let H := headRows A z Y E
  have hh : H.filter (fun a => upperOwner A E a=E-a) = placedRows A Y k c := by
    ext a
    rw [mem_placed hA hk]
    simp only [H, headRows, Finset.mem_filter, mem_primeWindow, Finset.mem_Ico]
    by_cases ha : 9*Y≤a ∧ a<10*Y
    · have hg : a+2≤E := by dsimp [E]; omega
      rw [upperOwner_eq hA hg]
      have hpr : (E-a).minFac=E-a ↔ (E-a).Prime :=
        ⟨fun he => he ▸ Nat.minFac_prime (by omega : E-a≠1),Nat.Prime.minFac_eq⟩
      change _ ↔ _ ∧ _ ∧ (E-a).Prime
      tauto
    · tauto
  have h := Finset.card_filter_add_card_filter_not (s := H) (fun a => upperOwner A E a=E-a)
  rw [hh] at h
  exact h

open Goldbach.Research.SquareTailCoverage (sources mem_sources)

def lostFromLater (A Y k t c : ℕ) := (placedRows A Y t c).filter fun a =>
  upperOwner A (60*k+c) a ≠ 60*k+c-a

def transferSources (E step : ℕ) := (sources E.sqrt).toFinset.filter fun p => ¬p∣step

/-- A pair lost when read back at the original target has a unique upper LPF.
That prime cannot divide the synchronized translation because the later upper endpoint is prime. -/
theorem lost_owner_on_translation {A Y k t c a : ℕ} (hA : 0<A) (hk : Y≤k)
    (ht : k≤t) (ha : a ∈ lostFromLater A Y k t c) :
    let g := 60*k+c-a
    let p := upperOwner A (60*k+c) a
    p ∈ transferSources (60*k+c) (60*(t-k)) ∧ p^2≤g ∧ p∣g := by
  intro g p
  obtain ⟨had,hne⟩ := Finset.mem_filter.mp ha
  obtain ⟨hi,_,hpr⟩ := (mem_placed hA (hk.trans ht)).mp had
  have hh := (Finset.mem_Ico.mp hi).2
  have h2 : a+2≤60*k+c := by omega
  have he : p=g.minFac := upperOwner_eq hA h2
  have hc : ¬g.Prime := fun hp => hne (he.trans hp.minFac_eq)
  have pp : p.Prime := he ▸ Nat.minFac_prime (show g≠1 by dsimp [g]; omega)
  have hs : p^2≤g := he ▸ Nat.minFac_sq_le_self (show 0<g by dsimp [g]; omega) hc
  have hd : p∣g := he ▸ Nat.minFac_dvd g
  refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_sources.mpr ⟨Nat.le_sqrt.mpr
    (by simpa only [←sq] using hs.trans (Nat.sub_le (60*k+c) a)),pp⟩),?_⟩,hs,hd⟩
  intro hstep
  have sum := dvd_add hd hstep
  have hsum : g+60*(t-k)=60*t+c-a := by dsimp [g]; omega
  rw [hsum] at sum
  have heq := (Nat.prime_dvd_prime_iff_eq pp hpr).mp sum
  have hproper : p<g := lt_of_le_of_ne (Nat.le_of_dvd (by dsimp [g]; omega) hd) hne
  dsimp [g] at hproper
  omega

/-- Exact transfer from a later rich cell into this target's actual FTDM address set. -/
theorem donor_owner_partition {A Y k t : ℕ} (hA : 0<A) (hk : Y≤k)
    (ht : k≤t) (c : ℕ) :
    let D := placedRows A Y t c
    let L := lostFromLater A Y k t c
    D.card = (D ∩ placedRows A Y k c).card +
      ∑ p ∈ transferSources (60*k+c) (60*(t-k)), (L.filter fun a => upperOwner A (60*k+c) a=p).card := by
  intro D L
  let E := 60*k+c
  have eqv : D.filter (fun a => upperOwner A E a=E-a) = D ∩ placedRows A Y k c := by
    ext a
    rw [Finset.mem_filter,Finset.mem_inter]
    apply and_congr_right
    intro had
    obtain ⟨hi,hp,_⟩ := (mem_placed hA (hk.trans ht)).mp had
    have := (Finset.mem_Ico.mp hi).2
    have hg : a+2≤E := by dsimp [E]; omega
    rw [upperOwner_eq hA hg,mem_placed hA hk]
    change (E-a).minFac=E-a ↔ _
    exact ⟨fun hh => ⟨hi,hp,hh ▸ Nat.minFac_prime (by omega : E-a≠1)⟩,fun h => h.2.2.minFac_eq⟩
  have h := Finset.card_filter_add_card_filter_not (s := D) (fun a => upperOwner A E a=E-a)
  rw [eqv] at h
  have hf := Finset.card_eq_sum_card_fiberwise (s := L) (f := upperOwner A E)
    (fun a (ha : a ∈ L) => (lost_owner_on_translation hA hk ht ha).1)
  change _ + L.card = D.card at h
  rw [←hf]
  exact h.symm

/-- Upper bounds for the eligible owners alone suffice to transfer a later cell's supply. -/
theorem centered_margin_of_donor_budget {A Y k t c : ℕ} (hA : 0<A) (hY : 60≤Y) (hk : Y≤k)
    (hk' : 3*k<4*Y) (ht : k≤t) (hc : c<60) (cap : ℕ → ℕ) :
    let D := placedRows A Y t c
    let L := lostFromLater A Y k t c
    let Q := transferSources (60*k+c) (60*(t-k))
    (∀ p ∈ Q, (L.filter fun a => upperOwner A (60*k+c) a=p).card ≤ cap p) →
    (∑ p ∈ Q, cap p) < D.card → centeredMargin 6 (60*k+c) := by
  intro D L Q hb hs
  have h := donor_owner_partition hA hk ht c
  change D.card=(D ∩ placedRows A Y k c).card +
    ∑ p ∈ Q, (L.filter fun a => upperOwner A (60*k+c) a=p).card at h
  have hh := Finset.sum_le_sum hb
  have hpos : 0<(D ∩ placedRows A Y k c).card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  exact centered_margin_of_placed hA hY hk hk' hc ⟨a,(Finset.mem_inter.mp ha).2⟩

/-- Requiring a shared lower row at one fixed positive stride for unbounded blocks would
also produce unbounded upper prime pairs at exactly sixty times that stride. -/
theorem fixed_transfer_forces_prime_pairs {A s c : ℕ} (hA : 0<A)
    (h : ∀ H, ∃ Y k, H<k ∧ Y≤k ∧ (placedRows A Y k c ∩ placedRows A Y (k+s) c).Nonempty) :
    ∀ H, ∃ g : ℕ, H<g ∧ g.Prime ∧ (g+60*s).Prime := by
  intro H
  obtain ⟨Y,k,hbig,hk,a,hpair⟩ := h H
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hpair
  obtain ⟨hI,_,hp⟩ := (mem_placed hA hk).mp h1
  obtain ⟨_,_,hq⟩ := (mem_placed hA (show Y≤k+s by omega)).mp h2
  have := (Finset.mem_Ico.mp hI).2
  exact ⟨_,by omega,hp,by rwa [show 60*k+c-a+60*s=60*(k+s)+c-a by omega]⟩

/-- Counting two independently chosen lower addresses at the same target gives its square. -/
theorem placed_second_moment_rows {A Y k : ℕ} (hA : 0<A) (hk : Y≤k) (c : ℕ) :
    let I := Finset.Ico (9*Y) (10*Y)
    ((I ×ˢ I).filter fun v => v.1.Prime ∧ (60*k+c-v.1).Prime ∧
      v.2.Prime ∧ (60*k+c-v.2).Prime).card = (placedRows A Y k c).card^2 := by
  intro I
  let P := placedRows A Y k c
  have hh : (I ×ˢ I).filter (fun v => v.1.Prime ∧ (60*k+c-v.1).Prime ∧
      v.2.Prime ∧ (60*k+c-v.2).Prime) = P ×ˢ P := by
    ext ⟨a,b⟩
    simp only [P,I,Finset.mem_filter,Finset.mem_product,mem_placed hA hk]
    tauto
  rw [hh, Finset.card_product, sq]

/-- If one coefficient vanished, at most four terms could contribute to the squared sum. -/
theorem all_five_of_dispersion (n w : Fin 5 → ℕ)
    (h : 4*(∑ j, (w j*n j)^2) < (∑ j, w j*n j)^2) (j : Fin 5) : 0<n j := by
  by_contra! hz
  have hj : n j=0 := by omega
  let s := (Finset.univ : Finset (Fin 5)).erase j
  have hm := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5)))
    (f := fun i => w i*n i) (Finset.mem_univ j)
  have hq := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5)))
    (f := fun i => (w i*n i)^2) (Finset.mem_univ j)
  simp only [hj,mul_zero,zero_pow (by decide : 2≠0),add_zero] at hm hq
  have hc : s.card=4 := by simp [s]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => w i*n i)
  rw [hc] at hcs
  change (∑ i ∈ Finset.univ.erase j, w i*n i)^2 ≤ 4*∑ i ∈ Finset.univ.erase j, (w i*n i)^2 at hcs
  rw [hm,hq] at hcs
  omega

/-- The input is expressed entirely in earlier head counts and the union of proper LPF losses. -/
theorem centered_five_of_owner_dispersion {A Y k : ℕ} (hA : 0<A) (hY : 60≤Y)
    (hk : Y≤k) (hk' : 3*k<4*Y) (i : Fin 6) (z : ℕ) (w : Fin 5 → ℕ) :
    let n := fun j => (headRows A z Y (cellTarget k i j)).card -
      (tailRows A z Y (cellTarget k i j)).card
    4*(∑ j, (w j*n j)^2) < (∑ j, w j*n j)^2 →
      ∀ j, centeredMargin 6 (cellTarget k i j) := by
  intro n h j
  let c := 2*i.val+12*j.val
  have he : cellTarget k i j=60*k+c := by dsimp [cellTarget,c]; omega
  have hh := owner_balance hA (by omega : 1≤Y) hk z c
  have hn := all_five_of_dispersion n w h j
  dsimp only [n] at hn
  rw [he] at hn ⊢
  have hpos : 0<(placedRows A Y k c).card := by omega
  apply centered_margin_of_placed hA hY hk hk' _ (Finset.card_pos.mp hpos)
  have := i.isLt
  have := j.isLt
  dsimp [c]
  omega

/-- Two forbidden residues coincide exactly at a dividing prime. -/
theorem local_unit_count {p : ℕ} (hp : 2≤p) (E : ℕ) :
    (((Finset.range p).erase 0).erase (E%p)).card = if E%p=0 then p-1 else p-2 := by
  have hz : 0 ∈ Finset.range p := by simpa using (show 0<p by omega)
  have hm : E%p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  by_cases he : E%p=0
  · simp [he,Finset.card_erase_of_mem hz]
  · rw [ite_eq_right he, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he,hm⟩),
      Finset.card_erase_of_mem hz, Finset.card_range]
    omega

/-- When the target is free modulo p the mean is one and the excess second moment
is exactly the reciprocal cube of p-1. At a fixed residue the factor is constant. -/
theorem free_source_moments {p : ℚ} (hp : 1<p) :
    let d := p/(p-1)
    let u := p*(p-2)/(p-1)^2
    (d+(p-1)*u)/p=1 ∧ (d^2+(p-1)*u^2)/p=1+1/(p-1)^3 := by
  have hn : p≠0 := by linarith
  have hd : p-1≠0 := by linarith
  dsimp only
  constructor <;> field_simp <;> ring

/-- A block whose count is at most half the reference contributes at least a quarter
of the squared reference to the total squared deviation. -/
theorem sparse_low_count (K : Finset ℕ) (f : ℕ → ℚ) {m : ℚ} (hm : 0≤m) :
    (((K.filter fun k => 2*f k≤m).card : ℚ)*m^2) ≤ 4*∑ k ∈ K, (f k-m)^2 := by
  let S := K.filter (fun k => 2*f k≤m)
  have hsingle (k : ℕ) (hk : k ∈ S) : m^2 ≤ 4*(f k-m)^2 := by
    have hh := (Finset.mem_filter.mp hk).2
    have hd : m≤2*(m-f k) := by linarith
    nlinarith [mul_self_le_mul_self hm hd]
  calc
    _ = ∑ _k ∈ S, m^2 := by simp [S]
    _ ≤ ∑ k ∈ S, 4*(f k-m)^2 := Finset.sum_le_sum hsingle
    _ ≤ ∑ k ∈ K, 4*(f k-m)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := (Finset.mul_sum ..).symm

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def trialHead (E : ℕ) := (Finset.Ico 2160 2400).filter fun a =>
  isPrimeSqrtExec a=true ∧ ((E-a).minFac=E-a ∨ 7<(E-a).minFac)

private def trialRows (E : ℕ) := (Finset.Ico 2160 2400).filter fun a =>
  isPrimeSqrtExec a=true ∧ isPrimeSqrtExec (E-a)=true

private theorem trial_head_eq {A E : ℕ} (hA : 0<A) (hE : 2402≤E) :
    headRows A 7 240 E = trialHead E := by
  ext a
  simp only [headRows,trialHead,Finset.mem_filter,mem_primeWindow,Finset.mem_Ico,
    isPrimeSqrtExec_eq_true_iff_prime]
  change ((2160≤a ∧ a<2400 ∧ a.Prime) ∧ _) ↔ _
  by_cases h : a<2400
  · rw [upperOwner_eq hA (by omega)]
    tauto
  · tauto

private theorem trial_rows_eq {A k : ℕ} (hA : 0<A) (hk : 240≤k) :
    placedRows A 240 k 26 = trialRows (60*k+26) := by
  ext a
  rw [mem_placed hA hk]
  simp only [trialRows, Finset.mem_filter, isPrimeSqrtExec_eq_true_iff_prime]
  rfl

set_option maxRecDepth 8192 in
private theorem phase_scans : trialHead 14606=trialHead 15026 ∧ (trialHead 14606).card=8 ∧
    (trialRows 14606).card=0 ∧ (trialRows 15026).card=4 := by decide +kernel

/-- Advancing by two full 7# periods preserves all eight head rows and changes
the square-root survivor count from zero to four at the same physical lower addresses. -/
theorem replay_after_420 {A : ℕ} (hA : 0<A) :
    headRows A 7 240 14606 = headRows A 7 240 15026 ∧ (headRows A 7 240 14606).card=8 ∧
    (placedRows A 240 243 26).card=0 ∧ (placedRows A 240 250 26).card=4 := by
  rw [trial_head_eq hA (by decide : 2402≤14606),trial_head_eq hA (by decide : 2402≤15026),
    trial_rows_eq hA (by decide : 240≤243),trial_rows_eq hA (by decide : 240≤250)]
  exact phase_scans

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.RailCellMoments
