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
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
  · have hle : a ≤ 60 * k + c := by linarith
    zify [hle]; linarith
  · have hle : a ≤ 60 * k + c := by linarith
    zify [hle]; linarith
  · exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)

def placedRows (A Y k c : ℕ) := frameWinners A (60*k+c) ∩ Finset.Ico (9*Y) (10*Y)

theorem mem_placed {A Y k c a : ℕ} (hA : 0<A) (hk : Y≤k) :
    a ∈ placedRows A Y k c ↔
      a ∈ Finset.Ico (9*Y) (10*Y) ∧ a.Prime ∧ (60*k+c-a).Prime := by
  rw [placedRows, Finset.mem_inter, mem_frameWinners hA]
  constructor
  · tauto
  · rintro ⟨ha,hp,hq⟩
    have hlt := (Finset.mem_Ico.mp ha).2
    have hdiv : a ≤ (60 * k + c) / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
    exact ⟨⟨⟨hp.two_le, hdiv⟩, hp, hq⟩, ha⟩

theorem centered_margin_of_placed {A Y k c : ℕ} (hA : 0<A) (hY : 60≤Y) (hk : Y≤k)
    (hk' : 3*k<4*Y) (hc : c<60) (hn : (placedRows A Y k c).Nonempty) :
    centeredMargin 6 (60*k+c) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hI,hp,hq⟩ := (mem_placed hA hk).mp ha
  obtain ⟨hl,hu,hle⟩ := scale_placement hY hk hk' hc hI
  apply (centered_margin_iff_window_pair (by norm_num : 0<6) (by linarith : 200*6≤60*k+c)).mpr
  have hdiv : (60 * k + c) / (10 * 6) = k := by
    have hq1 : (60 * k + c) = (10 * 6) * k + c := by ring
    rw [hq1, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (by linarith), add_zero]
  have hx : centeredWidth 6 (60*k+c)=6*k := by unfold centeredWidth; rw [hdiv]
  rw [hx]
  obtain ⟨hal,hah⟩ := Finset.mem_Ico.mp hl
  obtain ⟨hgl,hgh⟩ := Finset.mem_Ico.mp hu
  have hsum : a + (60 * k + c - a) = 60 * k + c := Nat.add_sub_cancel' (by linarith)
  exact ⟨(a,60*k+c-a),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨mem_primeWindow.mpr ⟨hal, by linarith, hp⟩, mem_primeWindow.mpr ⟨by linarith, by linarith, hq⟩⟩,
    by dsimp; exact hsum⟩⟩

def upperOwner (A E a : ℕ) := (pairedRead A E (readTDMBurauState A a)).2.lpfDivisor

theorem upperOwner_eq {A E a : ℕ} (hA : 0<A) (hg : a+2≤E) :
    upperOwner A E a = (E-a).minFac := by
  rw [upperOwner,pairedRead_at hA (by linarith)]
  exact (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div
    (Nat.le_sub_of_add_le' hg)).1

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
    · have hg : a+2≤E := by dsimp [E]; linarith
      rw [upperOwner_eq hA hg]
      have hne1 : E - a ≠ 1 := by
        intro he1
        have : E ≤ a + 1 := Nat.sub_le_iff_le_add'.mp (le_of_eq he1)
        linarith
      have hpr : (E-a).minFac=E-a ↔ (E-a).Prime :=
        ⟨fun he => he ▸ Nat.minFac_prime hne1, Nat.Prime.minFac_eq⟩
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
  have h2 : a+2≤60*k+c := by linarith
  have hg_pos : 0 < g := by dsimp [g]; exact Nat.sub_pos_of_lt (by linarith)
  have hg_ne1 : g ≠ 1 := by
    intro h1
    have hle : 60*k+c ≤ a + 1 := Nat.sub_le_iff_le_add'.mp (le_of_eq (by simpa [g] using h1))
    linarith
  have he : p=g.minFac := upperOwner_eq hA h2
  have hc : ¬g.Prime := fun hp => hne (he.trans hp.minFac_eq)
  have pp : p.Prime := he ▸ Nat.minFac_prime hg_ne1
  have hs : p^2≤g := he ▸ Nat.minFac_sq_le_self hg_pos hc
  have hd : p∣g := he ▸ Nat.minFac_dvd g
  refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_sources.mpr ⟨Nat.le_sqrt.mpr
    (by simpa only [←sq] using hs.trans (Nat.sub_le (60*k+c) a)),pp⟩),?_⟩,hs,hd⟩
  intro hstep
  have sum := dvd_add hd hstep
  have hle_k : a ≤ 60*k+c := by linarith
  have hle_t : a ≤ 60*t+c := by linarith
  have hsum : g+60*(t-k)=60*t+c-a := by
    dsimp [g]
    zify [hle_k, hle_t, ht]
    ring
  rw [hsum] at sum
  have heq := (Nat.prime_dvd_prime_iff_eq pp hpr).mp sum
  have hproper : p<g := lt_of_le_of_ne (Nat.le_of_dvd hg_pos hd) hne
  have hlt : g < 60*t+c-a := by
    dsimp [g]
    zify [hle_k, hle_t]
    have hlt_kt : k < t := by
      rcases eq_or_lt_of_le ht with rfl | hlt'
      · simp [mul_zero] at hsum
        rw [hsum] at hproper
        rw [heq] at hproper
        exact absurd hproper (lt_irrefl _)
      · exact hlt'
    linarith
  rw [heq] at hproper
  exact absurd (hproper.trans hlt) (lt_irrefl _)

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
    have hlt := (Finset.mem_Ico.mp hi).2
    have hg : a+2≤E := by dsimp [E]; linarith
    have hne1 : E - a ≠ 1 := by
      intro h1
      have : E ≤ a + 1 := Nat.sub_le_iff_le_add'.mp (le_of_eq h1)
      linarith
    rw [upperOwner_eq hA hg,mem_placed hA hk]
    change (E-a).minFac=E-a ↔ _
    exact ⟨fun hh => ⟨hi,hp,hh ▸ Nat.minFac_prime hne1⟩,fun h => h.2.2.minFac_eq⟩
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
  have hpos : 0<(D ∩ placedRows A Y k c).card := by linarith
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
  obtain ⟨_,_,hq⟩ := (mem_placed hA (le_trans hk (Nat.le_add_right k s))).mp h2
  have hlt := (Finset.mem_Ico.mp hI).2
  have hle1 : a ≤ 60*k+c := by linarith
  have hle2 : a ≤ 60*(k+s)+c := by linarith
  have hgt : H < 60*k+c-a := by zify [hle1]; linarith
  have heq : 60*k+c-a+60*s = 60*(k+s)+c-a := by zify [hle1, hle2]; ring
  exact ⟨_, hgt, hp, by rwa [heq]⟩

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
  have hj : n j=0 := Nat.eq_zero_of_le_zero hz
  let s := (Finset.univ : Finset (Fin 5)).erase j
  have hm := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5)))
    (f := fun i => w i*n i) (Finset.mem_univ j)
  have hq := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5)))
    (f := fun i => (w i*n i)^2) (Finset.mem_univ j)
  simp only [hj,mul_zero,zero_pow (by norm_num : 2≠0),add_zero] at hm hq
  have hc : s.card=4 := by simp [s]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => w i*n i)
  rw [hc] at hcs
  change (∑ i ∈ Finset.univ.erase j, w i*n i)^2 ≤ 4*∑ i ∈ Finset.univ.erase j, (w i*n i)^2 at hcs
  rw [hm,hq] at hcs
  linarith

/-- The input is expressed entirely in earlier head counts and the union of proper LPF losses. -/
theorem centered_five_of_owner_dispersion {A Y k : ℕ} (hA : 0<A) (hY : 60≤Y)
    (hk : Y≤k) (hk' : 3*k<4*Y) (i : Fin 6) (z : ℕ) (w : Fin 5 → ℕ) :
    let n := fun j => (headRows A z Y (cellTarget k i j)).card -
      (tailRows A z Y (cellTarget k i j)).card
    4*(∑ j, (w j*n j)^2) < (∑ j, w j*n j)^2 →
      ∀ j, centeredMargin 6 (cellTarget k i j) := by
  intro n h j
  let c := 2*i.val+12*j.val
  have he : cellTarget k i j=60*k+c := by dsimp [cellTarget,c]; ring
  have hh := owner_balance hA (le_trans (by norm_num : 1 ≤ 60) hY) hk z c
  have hn := all_five_of_dispersion n w h j
  dsimp only [n] at hn
  rw [he] at hn ⊢
  have hlt_card : (tailRows A z Y (60 * k + c)).card < (headRows A z Y (60 * k + c)).card :=
    Nat.lt_of_sub_pos hn
  have hpos : 0<(placedRows A Y k c).card := by linarith [hh, hlt_card]
  have hi := i.isLt
  have hj := j.isLt
  apply centered_margin_of_placed hA hY hk hk' (by dsimp [c]; linarith) (Finset.card_pos.mp hpos)

/-- Two forbidden residues coincide exactly at a dividing prime. -/
theorem local_unit_count {p : ℕ} (hp : 2≤p) (E : ℕ) :
    (((Finset.range p).erase 0).erase (E%p)).card = if E%p=0 then p-1 else p-2 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hz : 0 ∈ Finset.range p := Finset.mem_range.mpr hp0
  have hm : E%p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp0)
  by_cases he : E%p=0
  · simp [he,Finset.card_erase_of_mem hz]
  · rw [ite_eq_right he, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he,hm⟩),
      Finset.card_erase_of_mem hz, Finset.card_range, Nat.sub_sub]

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
  · rw [upperOwner_eq hA (by linarith)]
    tauto
  · tauto

private theorem trial_rows_eq {A k : ℕ} (hA : 0<A) (hk : 240≤k) :
    placedRows A 240 k 26 = trialRows (60*k+26) := by
  ext a
  rw [mem_placed hA hk]
  simp only [trialRows, Finset.mem_filter, isPrimeSqrtExec_eq_true_iff_prime]
  rfl

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private def head8 : List ℕ := [2179, 2203, 2239, 2269, 2287, 2347, 2383, 2389]
private def rows4 : List ℕ := [2203, 2269, 2287, 2389]

private def isSevenRough (n : ℕ) : Bool :=
  (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0)

private theorem sevenRough_iff_minFac {n : ℕ} (hn : 10 ≤ n) :
    (n.minFac = n ∨ 7 < n.minFac) ↔ isSevenRough n = true := by
  have hn1 : n ≠ 1 := by linarith
  have hp := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd n
  have hrough_of_gt : 7 < n.minFac → isSevenRough n = true := by
    intro hgt
    have not_dvd (p : ℕ) (hpl : p ≤ 7) (hp2 : 2 ≤ p) : ¬ p ∣ n := by
      intro hdp
      have := Nat.minFac_le_of_dvd hp2 hdp
      linarith
    have hm2 : n % 2 ≠ 0 := fun h => not_dvd 2 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hm3 : n % 3 ≠ 0 := fun h => not_dvd 3 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hm5 : n % 5 ≠ 0 := fun h => not_dvd 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hm7 : n % 7 ≠ 0 := fun h => not_dvd 7 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    simp only [isSevenRough, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨hm2, hm3⟩, hm5⟩, hm7⟩
  constructor
  · rintro (he | hgt)
    · exact hrough_of_gt (by rw [he]; linarith)
    · exact hrough_of_gt hgt
  · intro hr
    simp only [isSevenRough, Bool.and_eq_true, bne_iff_ne, ne_eq] at hr
    obtain ⟨⟨⟨hm2, hm3⟩, hm5⟩, hm7⟩ := hr
    right
    by_contra! hle
    have hcases : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨
        n.minFac = 6 ∨ n.minFac = 7 := by
      have h2 := hp.two_le
      rcases eq_or_lt_of_le h2 with h | h; · exact Or.inl h.symm
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inl h.symm)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inl h.symm))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hle (Nat.succ_le_of_lt h))))))
    rcases hcases with h | h | h | h | h | h
    · exact hm2 (Nat.mod_eq_zero_of_dvd (h ▸ hd))
    · exact hm3 (Nat.mod_eq_zero_of_dvd (h ▸ hd))
    · rw [h] at hp; norm_num at hp
    · exact hm5 (Nat.mod_eq_zero_of_dvd (h ▸ hd))
    · rw [h] at hp; norm_num at hp
    · exact hm7 (Nat.mod_eq_zero_of_dvd (h ▸ hd))

private def chkHead (E a : ℕ) : Bool :=
  !Nat.ble 2160 a || !Nat.blt a 2400 ||
    ((isPrimeSqrtExec a && isSevenRough (E - a)) == head8.contains a)

private def chkRows0 (a : ℕ) : Bool :=
  !Nat.ble 2160 a || !Nat.blt a 2400 || !(isPrimeSqrtExec a && isPrimeSqrtExec (14606 - a))

private def chkRows4 (a : ℕ) : Bool :=
  !Nat.ble 2160 a || !Nat.blt a 2400 ||
    ((isPrimeSqrtExec a && isPrimeSqrtExec (15026 - a)) == rows4.contains a)

private theorem ch14_0 : allTree (chkHead 14606) 6 2160 = true := rfl
private theorem ch14_1 : allTree (chkHead 14606) 6 2224 = true := rfl
private theorem ch14_2 : allTree (chkHead 14606) 6 2288 = true := rfl
private theorem ch14_3 : allTree (chkHead 14606) 6 2352 = true := rfl

private theorem ch15_0 : allTree (chkHead 15026) 6 2160 = true := rfl
private theorem ch15_1 : allTree (chkHead 15026) 6 2224 = true := rfl
private theorem ch15_2 : allTree (chkHead 15026) 6 2288 = true := rfl
private theorem ch15_3 : allTree (chkHead 15026) 6 2352 = true := rfl

private theorem cr14_0 : allTree chkRows0 6 2160 = true := rfl
private theorem cr14_1 : allTree chkRows0 6 2224 = true := rfl
private theorem cr14_2 : allTree chkRows0 6 2288 = true := rfl
private theorem cr14_3 : allTree chkRows0 6 2352 = true := rfl

private theorem cr15_0 : allTree chkRows4 6 2160 = true := rfl
private theorem cr15_1 : allTree chkRows4 6 2224 = true := rfl
private theorem cr15_2 : allTree chkRows4 6 2288 = true := rfl
private theorem cr15_3 : allTree chkRows4 6 2352 = true := rfl

private theorem all240_of_4 {f : ℕ → Bool}
    (h0 : allTree f 6 2160 = true) (h1 : allTree f 6 2224 = true)
    (h2 : allTree f 6 2288 = true) (h3 : allTree f 6 2352 = true)
    {a : ℕ} (ha1 : 2160 ≤ a) (ha2 : a < 2400) : f a = true := by
  rcases lt_or_ge a 2288 with hlt2 | hge2
  · rcases lt_or_ge a 2224 with hlt1 | hge1
    · exact allTree_sound f 6 2160 a h0 ha1 hlt1
    · exact allTree_sound f 6 2224 a h1 hge1 hlt2
  · rcases lt_or_ge a 2352 with hlt3 | hge3
    · exact allTree_sound f 6 2288 a h2 hge2 hlt3
    · exact allTree_sound f 6 2352 a h3 hge3 (lt_of_lt_of_le ha2 (by norm_num))

private theorem head8_bounds : head8.all (fun a => Nat.ble 2160 a && Nat.blt a 2400) = true := rfl
private theorem rows4_bounds : rows4.all (fun a => Nat.ble 2160 a && Nat.blt a 2400) = true := rfl
private theorem head8_nodup : head8.Nodup := by simp [head8]
private theorem rows4_nodup : rows4.Nodup := by simp [rows4]

private theorem trialHead_eq_head8 (E : ℕ) (hE : 14606 ≤ E)
    (h0 : allTree (chkHead E) 6 2160 = true) (h1 : allTree (chkHead E) 6 2224 = true)
    (h2 : allTree (chkHead E) 6 2288 = true) (h3 : allTree (chkHead E) 6 2352 = true) :
    trialHead E = head8.toFinset := by
  ext a
  simp only [trialHead, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hp, hmf⟩
    have hc := all240_of_4 h0 h1 h2 h3 ha1 ha2
    simp only [chkHead, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with (hc | hc) | hc
    · rw [Nat.ble_eq.mpr ha1] at hc; exact Bool.noConfusion hc
    · rw [Nat.blt_eq.mpr ha2] at hc; exact Bool.noConfusion hc
    · have hge10 : 10 ≤ E - a := by zify [show a ≤ E by linarith]; linarith
      have hsr : isSevenRough (E - a) = true := (sevenRough_iff_minFac hge10).mp hmf
      rw [hp, hsr] at hc
      exact List.contains_iff_mem.mp hc.symm
  · intro ha
    have hb := List.all_eq_true.mp head8_bounds a ha
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
    have hc := all240_of_4 h0 h1 h2 h3 hb.1 hb.2
    simp only [chkHead, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with (hc | hc) | hc
    · rw [Nat.ble_eq.mpr hb.1] at hc; exact Bool.noConfusion hc
    · rw [Nat.blt_eq.mpr hb.2] at hc; exact Bool.noConfusion hc
    · have hmem : head8.contains a = true := List.contains_iff_mem.mpr ha
      have heq := beq_iff_eq.mp hc
      rw [hmem, Bool.and_eq_true] at heq
      have hge10 : 10 ≤ E - a := by zify [show a ≤ E by linarith]; linarith
      exact ⟨hb, heq.1, (sevenRough_iff_minFac hge10).mpr heq.2⟩

private theorem phase_scans : trialHead 14606=trialHead 15026 ∧ (trialHead 14606).card=8 ∧
    (trialRows 14606).card=0 ∧ (trialRows 15026).card=4 := by
  have hh14 := trialHead_eq_head8 14606 (by norm_num) ch14_0 ch14_1 ch14_2 ch14_3
  have hh15 := trialHead_eq_head8 15026 (by norm_num) ch15_0 ch15_1 ch15_2 ch15_3
  have hr14 : trialRows 14606 = ∅ := by
    ext a
    simp only [trialRows, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    intro ⟨ha1, ha2⟩ hp1 hp2
    have hc := all240_of_4 cr14_0 cr14_1 cr14_2 cr14_3 ha1 ha2
    simp only [chkRows0, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with (hc | hc) | hc
    · rw [Nat.ble_eq.mpr ha1] at hc; exact Bool.noConfusion hc
    · rw [Nat.blt_eq.mpr ha2] at hc; exact Bool.noConfusion hc
    · simp [hp1, hp2] at hc
  have hr15 : trialRows 15026 = rows4.toFinset := by
    ext a
    simp only [trialRows, Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, hp1, hp2⟩
      have hc := all240_of_4 cr15_0 cr15_1 cr15_2 cr15_3 ha1 ha2
      simp only [chkRows4, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with (hc | hc) | hc
      · rw [Nat.ble_eq.mpr ha1] at hc; exact Bool.noConfusion hc
      · rw [Nat.blt_eq.mpr ha2] at hc; exact Bool.noConfusion hc
      · rw [hp1, hp2] at hc
        exact List.contains_iff_mem.mp hc.symm
    · intro ha
      have hb := List.all_eq_true.mp rows4_bounds a ha
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
      have hc := all240_of_4 cr15_0 cr15_1 cr15_2 cr15_3 hb.1 hb.2
      simp only [chkRows4, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with (hc | hc) | hc
      · rw [Nat.ble_eq.mpr hb.1] at hc; exact Bool.noConfusion hc
      · rw [Nat.blt_eq.mpr hb.2] at hc; exact Bool.noConfusion hc
      · have hmem : rows4.contains a = true := List.contains_iff_mem.mpr ha
        have heq := beq_iff_eq.mp hc
        rw [hmem, Bool.and_eq_true] at heq
        exact ⟨hb, heq.1, heq.2⟩
  refine ⟨hh14.trans hh15.symm, ?_, ?_, ?_⟩
  · rw [hh14, List.toFinset_card_of_nodup head8_nodup]; rfl
  · rw [hr14, Finset.card_empty]
  · rw [hr15, List.toFinset_card_of_nodup rows4_nodup]; rfl

/-- Advancing by two full 7# periods preserves all eight head rows and changes
the square-root survivor count from zero to four at the same physical lower addresses. -/
theorem replay_after_420 {A : ℕ} (hA : 0<A) :
    headRows A 7 240 14606 = headRows A 7 240 15026 ∧ (headRows A 7 240 14606).card=8 ∧
    (placedRows A 240 243 26).card=0 ∧ (placedRows A 240 250 26).card=4 := by
  rw [trial_head_eq hA (by norm_num : 2402≤14606),trial_head_eq hA (by norm_num : 2402≤15026),
    trial_rows_eq hA (by norm_num : 240≤243),trial_rows_eq hA (by norm_num : 240≤250)]
  exact phase_scans

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.RailCellMoments
