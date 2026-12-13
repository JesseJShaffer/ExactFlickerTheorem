module

public import Goldbach.Research.JhObstruction.JhPincer
public import Goldbach.Research.JhObstruction.JhNarrow
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- Both integer endpoints are inclusive. The reciprocal lower cutoff uses
the address just before the left mark. -/
def cofactorBand (W t h p : ℕ) :=
  Finset.Icc (max (p+2) ((t*W-1)/p+1)) (((t+h)*W-1)/p)

def pairBank (W t h p : ℕ) := (cofactorBand W t h p).filter Nat.Prime

def wheelBank (W t h p : ℕ) := (cofactorBand W t h p).filter (fun u => u.Coprime W)

theorem mem_cofactorBand {W t h p u : ℕ} (hw : 0 < W) (ht : 1 ≤ t) (hp : 0 < p) :
    u ∈ cofactorBand W t h p ↔ p + 2 ≤ u ∧ p*u ∈ spanW W t h := by
  have h1 : 1 ≤ t*W := Nat.mul_pos ht hw
  have h2 : 0 < (t+h)*W := Nat.mul_pos (by linarith) hw
  simp only [cofactorBand,Finset.mem_Icc,max_le_iff,spanW,Finset.mem_Ico,
    ← Nat.lt_iff_add_one_le (m := (t*W-1)/p),Nat.div_lt_iff_lt_mul hp,
    Nat.le_div_iff_mul_le hp, Nat.le_sub_one_iff_lt h2,
    Nat.sub_lt_iff_lt_add h1, mul_comm u p, and_assoc, Nat.lt_add_one_iff]

theorem pair_not_square {p u : ℕ} (hp : p.Prime) (hu : u.Prime) (hlt : p < u)
    (a : ℕ) : a*a ≠ p*u := by
  intro he
  have hd : p ∣ a*a := he.symm ▸ dvd_mul_right p u
  have hd' := (hp.dvd_mul.mp hd).elim id id
  have hd'' := Nat.mul_dvd_mul hd' hd'
  rw [he] at hd''
  exact (hu.eq_one_or_self_of_dvd _ (Nat.dvd_of_mul_dvd_mul_left hp.pos hd'')).elim
    hp.ne_one hlt.ne

theorem beyond_stage {n p : ℕ} (hp : p.Prime) (hl : genPrimeAt (n+1) ≤ p) :
    p.Coprime (generatedStage n).primorial := by
  rw [(generatedStage_invariant n).2.2.1, hp.coprime_iff_not_dvd]
  exact fun hd => (genPrimeAt_step_lt n).not_ge
    (hl.trans (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mp hd))

/-- General multi-column upper envelope. The cofactor can first be
screened with the frozen W head, without testing any late clock on S. -/
theorem late_subset_caps {W t h p z U : ℕ} {S : Finset ℕ}
    (hw : 0 < W) (he : 2 ∣ W) (ht : 1 ≤ t) (hs : S ⊆ board W t h)
    (hu : ∀ x ∈ S, x ≤ U) (hc : U < (z+1)*(z+1)*(z+1))
    (hp : p.Prime) (hz : z < p) :
    screened (nonsquares S) p U ⊆ (pairBank W t h p).image (p * ·) ∧
    screened (nonsquares S) p U ⊆ (wheelBank W t h p).image (p * ·) := by
  have hb : ∀ x ∈ screened (nonsquares S) p U,
      x/p ∈ cofactorBand W t h p ∧ (x/p).Prime ∧ (x/p).Coprime W ∧ p*(x/p) = x := by
    intro x hx
    obtain ⟨ha,hd,_⟩ := Finset.mem_filter.mp hx
    have hm := (Finset.mem_filter.mp ha).1
    obtain ⟨hl,hpr,_⟩ := terminal_pincer hp (board_odd he (hs hm)) (hu x hm) hc hz hx
    have hb := Finset.mem_filter.mp (hs hm)
    have hx' := Nat.mul_div_cancel' hd
    refine ⟨(mem_cofactorBand hw ht hp.pos).mpr ⟨hl,?_⟩,hpr,
      Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd) hb.2,hx'⟩
    rw [hx']
    exact hb.1
  constructor
  · intro x hx
    obtain ⟨ha,hp',_,he'⟩ := hb x hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨ha,hp'⟩,he'⟩
  · intro x hx
    obtain ⟨ha,_,hp',he'⟩ := hb x hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨ha,hp'⟩,he'⟩

/-- Every eligible prime pair maps back to a distinct screened first-owner
address. The inverse does not require a primality test on any wave address. -/
theorem terminal_bank_exact {W t h p z U n : ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t) (hu : ∀ x ∈ board W t h, x ≤ U)
    (hc : U < (z+1)*(z+1)*(z+1)) (hp : p.Prime) (hz : z < p)
    (hl : genPrimeAt (n+1) ≤ p) :
    (screened (nonsquares (board W t h)) p U).card = (pairBank W t h p).card := by
  subst W
  have hw' := Nat.lt_of_succ_lt (stage_floor n).1
  let W := (generatedStage n).primorial
  rw [← Finset.card_image_of_injective (pairBank W t h p)
    (show Function.Injective (p * ·) from fun _ _ => Nat.eq_of_mul_eq_mul_left hp.pos)]
  apply congrArg Finset.card
  refine Finset.Subset.antisymm (late_subset_caps hw' (generated_even n) ht
    (Finset.Subset.refl _) hu hc hp hz).1 ?_
  intro x hx
  obtain ⟨u,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb,hpr⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs,hm⟩ := (mem_cofactorBand hw' ht hp.pos).mp hb
  have hlt : p < u := by linarith
  have hu' : u.Coprime W := beyond_stage hpr (hl.trans hlt.le)
  have had : p*u ∈ board W t h := Finset.mem_filter.mpr
    ⟨hm,(beyond_stage hp hl).mul_left hu'⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨had,pair_not_square hp hpr hlt _⟩,dvd_mul_right _ _,?_⟩
  rw [Nat.mul_div_cancel_left _ hp.pos]
  refine ⟨hlt.le,?_⟩
  intro a haa hap had'
  have hle := (Finset.mem_Icc.mp haa).2.trans (min_le_left _ _)
  exact (hpr.eq_one_or_self_of_dvd _ had').elim hap.ne_one ((Nat.lt_of_le_pred hp.pos hle).trans hlt).ne

end

end ExactFlickerTheorem.Research.FirstWave
