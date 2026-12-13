module

public import Goldbach.Research.JhObstruction.JhBoard
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

open Operations.OMC.QuotientWaveShearCRT Operations.OvercomingSelbergParity
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open ExactSpecies.RSC_canonicalDefinitions

/-- Every prime outside the frozen prefix is at least q. -/
def PrefixFloor (W q : ℕ) : Prop := ∀ p, Nat.Prime p → ¬ p ∣ W → q ≤ p

theorem stage_floor (n : ℕ) :
    2 ≤ (generatedStage n).primorial ∧ 2 ≤ genPrimeAt (n + 1) ∧
    PrefixFloor (generatedStage n).primorial (genPrimeAt (n + 1)) := by
  rw [(generatedStage_invariant n).2.2.1]
  have hs := genPrimeAt_and_genPrimorial_spec n
  refine ⟨hs.1, (genPrimeAt_and_genPrimorial_spec (n + 1)).2.1.two_le, ?_⟩
  intro p hp hnd
  have hgt := lt_of_not_ge (fun hle => hnd ((hs.2.2.2.1 p hp).mpr hle))
  exact le_of_not_gt (fun hlo => (hs.2.2.2.2.2 p hgt hlo) hp)

theorem outside_prefix {x W p : ℕ} (hc : x.Coprime W) (hp : p.Prime)
    (hd : p ∣ x) : ¬ p ∣ W := by
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)

theorem column_coprime {W q r i j : ℕ} (hf : PrefixFloor W q)
    (hr : r ∈ unitResidueFinset W) (hij : i < j) (hd : j - i < q) :
    Nat.Coprime (i * W + r) (j * W + r) := by
  apply Nat.coprime_of_dvd'
  intro p hp hx hy
  have hc : (i * W + r).Coprime W := by
    rw [add_comm, coprime_add_mul_self]
    exact (Finset.mem_filter.mp hr).2
  have hnd := outside_prefix hc hp hx
  have hsub : unitResidueFinset W ⊆ Finset.range W := Finset.filter_subset _ _
  have hrel := (circular_bit_rotation_and_non_repeating_flicker _ hsub
    (hp.coprime_iff_not_dvd.mpr hnd).symm hp.two_le (Nat.sub_pos_of_lt hij)
    (hd.trans_le (hf p hp hnd)) hx).2.1
  rw [Nat.add_sub_of_le hij.le] at hrel
  exact False.elim (hrel hy)

theorem same_slot_coprime {W q t h x y : ℕ} (hw : 0 < W)
    (hf : PrefixFloor W q) (hh : h ≤ q)
    (hx : x ∈ board W t h) (hy : y ∈ board W t h)
    (hr : x % W = y % W) (hne : x ≠ y) : x.Coprime y := by
  obtain ⟨h1,h2,h3⟩ := (board_grid hw).mp hx
  obtain ⟨h4,h5,h6⟩ := (board_grid hw).mp hy
  rcases lt_trichotomy (x / W) (y / W) with hlt | he | hgt
  · have hd : y / W - x / W < q := by
      have ht := Nat.sub_add_cancel hlt.le
      linarith
    have ha := column_coprime hf h3 hlt hd
    rw [Nat.div_add_mod', hr, Nat.div_add_mod'] at ha
    exact ha
  · have heq := Nat.div_add_mod' x W
    rw [he, hr, Nat.div_add_mod'] at heq
    exact False.elim (hne heq.symm)
  · have hd : x / W - y / W < q := by
      have ht := Nat.sub_add_cancel hgt.le
      linarith
    have ha := column_coprime hf h6 hgt hd
    rw [Nat.div_add_mod', ← hr, Nat.div_add_mod'] at ha
    exact ha.symm

/-- A prime occupies at most one address per selected column. This holds for
the entire source set, including repeated powers and non-first strikes. -/
theorem source_column_capacity {W q t h p : ℕ} {S : Finset ℕ}
    (hw : 0 < W) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hp : Nat.Prime p) :
    (S.filter (fun x => p ∣ x)).card ≤ (S.image (fun x => x % W)).card := by
  refine Finset.card_le_card_of_injOn (fun x => x % W) ?_ ?_
  · exact fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
  · intro x hx y hy he
    obtain ⟨hxs,hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys,hpy⟩ := Finset.mem_filter.mp hy
    by_contra hne
    exact outside_prefix (same_slot_coprime hw hf hh (hs hxs) (hs hys) he hne) hp hpx hpy

def shadow (S : Finset ℕ) := S.filter IsProperComposite
def owned (S : Finset ℕ) (p : ℕ) := (shadow S).filter (fun x => lpfOf x = p)
def sourceBank (q U : ℕ) := (Finset.Icc q (Nat.sqrt U)).filter Nat.Prime

/-- Independently computable gate on a candidate source. Earlier primes only
need the cofactor square horizon. U is inclusive. -/
def screened (S : Finset ℕ) (p U : ℕ) :=
  S.filter (fun x => p ∣ x ∧ p ≤ x / p ∧
    ∀ a ∈ Finset.Icc 2 (min (p - 1) (Nat.sqrt (U / p))), a.Prime → ¬ a ∣ x / p)

theorem screened_iff_owner {p U x : ℕ} {S : Finset ℕ} (hp : p.Prime) (hxU : x ≤ U) :
    x ∈ screened S p U ↔ x ∈ owned S p := by
  constructor
  · intro ha
    obtain ⟨hx,hd,hu,hgate⟩ := Finset.mem_filter.mp ha
    have he := Nat.mul_div_cancel' hd
    have hsq : p * p ≤ x := (Nat.mul_le_mul_left p hu).trans he.le
    have hlt : p < x := by have ht := hp.two_le; nlinarith
    have hc : IsProperComposite x :=
      ⟨hp.two_le.trans hlt.le, fun hpr =>
        (show x.Prime from hpr).eq_one_or_self_of_dvd p hd |>.elim hp.ne_one hlt.ne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hc⟩, ?_⟩
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd) (le_of_not_gt ?_)
    intro hl
    have hiff := cofactor_square_horizon_first_owner_iff hp hu (he.le.trans hxU)
    obtain ⟨a,ha,hal,had⟩ := hiff.mp ⟨lpfOf x, (composite_lpfOf_le_lpfCofactor hc).1,
      hl, by rw [he]; exact Nat.minFac_dvd x⟩
    exact hgate a (Finset.mem_Icc.mpr ⟨ha.two_le,hal⟩) ha had
  · intro ha
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp ha
    obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hs
    subst p
    have hd : lpfOf x ∣ x := Nat.minFac_dvd x
    refine Finset.mem_filter.mpr ⟨hx,hd,(composite_lpfOf_le_lpfCofactor hc).2.1,?_⟩
    intro a ha hpr had
    have hl := ((Finset.mem_Icc.mp ha).2).trans (min_le_left _ _)
    have hax : a ∣ x := dvd_trans had (Nat.div_dvd_of_dvd hd)
    exact (Nat.not_lt_of_ge (show lpfOf x ≤ a from Nat.minFac_le_of_dvd hpr.two_le hax))
      (Nat.lt_of_le_pred hp.pos hl)

theorem screened_eq_owned {S : Finset ℕ} {p U : ℕ} (hp : p.Prime)
    (hu : ∀ x ∈ S, x ≤ U) : screened S p U = owned S p := by
  ext x
  by_cases hx : x ∈ S
  · exact screened_iff_owner hp (hu x hx)
  · simp [screened,owned,shadow,hx]

theorem actual_owner {W q t h U x : ℕ} (hw : 0 < W) (hf : PrefixFloor W q)
    (hx : x ∈ board W t h) (hc : IsProperComposite x) (hu : x ≤ U) :
    lpfOf x ∈ sourceBank q U ∧
    waveIndex0 W (lpfOf x) ≤ Nat.sqrt ((x / W) / W) := by
  obtain ⟨hp,hco,_⟩ := composite_lpfOf_le_lpfCofactor hc
  have hnd := outside_prefix (Finset.mem_filter.mp hx).2 hp (Nat.minFac_dvd x)
  have hu' : lpfOf x * lpfOf x ≤ U := (Nat.mul_le_mul_left _ hco).trans
    ((lpfOf_mul_lpfCofactor x).le.trans hu)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf _ hp hnd,Nat.le_sqrt.mpr hu'⟩,hp⟩,
    (composite_in_wave_m_lpf_source_wave_bound hw hc.1 hc.2 rfl).2⟩

theorem owner_partition {W q t h U : ℕ} {S : Finset ℕ} (hw : 0 < W)
    (hf : PrefixFloor W q) (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) :
    (shadow S).card = ∑ p ∈ sourceBank q U, (screened S p U).card := by
  calc
    _ = ∑ p ∈ sourceBank q U, (owned S p).card :=
      Finset.card_eq_sum_card_fiberwise (f := lpfOf) (fun x hx => by
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hx
        exact (actual_owner hw hf (hs ha) hc (hu x ha)).1)
    _ = _ := Finset.sum_congr rfl fun _ hp => by
      rw [screened_eq_owned (Finset.mem_filter.mp hp).2 hu]

/-- The very same LPF cells regroup by the top-down GPF quotient m, or by
GPF itself. The P-2 bound is strict, including at the last partial column. -/
theorem three_owner_ledgers {W q t h U : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hf : PrefixFloor W q) (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) :
    let D := ∑ p ∈ sourceBank q U, (screened S p U).card
    D = (∑ m ∈ (Finset.Icc q (U / q)).filter (fun m => m.Coprime W),
      (quotientShearUpperFiber 0 S m).card) ∧
    D = (∑ b ∈ S.image LimitsAndBounds.GPFownershipRules.gpfOf,
      ((shadow S).filter (fun x => LimitsAndBounds.GPFownershipRules.gpfOf x = b)).card) ∧
    (∀ x ∈ S, IsPurePk 2 x → quotientShearCofactor x < gpfMaxSupport x) := by
  dsimp only
  rw [← owner_partition (by linarith : 0 < W) hf hs hu]
  have ha := obstructed_card_eq_quotientShear_sum_zero_slack
    (W_s := W) (M := 0) (b_hi := U) S hq hf
    (fun x hx => ⟨hu x hx, by rw [zero_add]; exact (Finset.mem_filter.mp (hs hx)).2⟩)
  simp only [zero_add] at ha
  exact ⟨ha.1, osp03_quotient_shear_zero_slack_partition S
    (fun x hx => (board_lower hw ht (hs hx)).2), ha.2⟩

end

end ExactFlickerTheorem.Research.FirstWave
