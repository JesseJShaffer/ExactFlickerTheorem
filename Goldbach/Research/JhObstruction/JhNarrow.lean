module

public import Goldbach.Research.JhObstruction.JhSquareGap
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


open LimitsAndBounds.PrimeProgressionPnPlusOneRules

/-- A fallback for every ruler, even when the narrow bank already saturates.
The witness at twice the left endpoint cannot be prime. -/
theorem initial_waves_live {W t h : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) (he : t ≤ h) :
    ¬ Blocked W t h := by
  have hl : 2 ≤ t * W := by nlinarith
  obtain ⟨p,hp,ha,hb⟩ := (kummer_centralBinomial_bertrand_witness
    (n := t * W) (q := 2) (by linarith)).2
  have hn : p ≠ 2 * (t * W) := by
    intro e
    have hd : 2 ∣ p := e.symm ▸ dvd_mul_right 2 _
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> linarith
  have hl' := lt_of_le_of_ne hb hn
  intro hd
  exact hd p (Finset.mem_Ico.mpr ⟨ha.le,by nlinarith⟩) hp

theorem universal_start_floor {W h : ℕ} (hw : 2 ≤ W) (hh : 0 < h) :
    h + 1 ≤ Jh W h :=
  first_lower_bound hw hh (fun _ ht he => initial_waves_live hw ht (Nat.le_of_lt_succ he))

theorem generated_single_dual_floor (n : ℕ) :
    2 ≤ Jh (generatedStage n).primorial 1 ∧ 3 ≤ Jh (generatedStage n).primorial 2 :=
  ⟨universal_start_floor (stage_floor n).1 (by norm_num : 0 < 1),
    universal_start_floor (stage_floor n).1 (by norm_num : 0 < 2)⟩

theorem generated_even (n : ℕ) : 2 ∣ (generatedStage n).primorial := by
  rw [(generatedStage_invariant n).2.2.1]
  have he := genPrimeAt_and_genPrimorial_spec n
  exact (he.2.2.2.1 2 Nat.prime_two).mpr he.2.1.two_le

/-- Arbitrary offsets, including sets crossing a wave mark. -/
def Narrow (W q h b : ℕ) (D : Finset ℕ) : Prop :=
  D.Nonempty ∧ (∀ r ∈ D, r < h * W ∧ r.Coprime W ∧ r ≤ b) ∧
  ∀ r ∈ D, ∀ s ∈ D, s - r < 2 * q

def placed (W t : ℕ) (D : Finset ℕ) := D.image (fun r => t*W + r)

theorem narrow_placement {W q h b : ℕ} {D : Finset ℕ}
    (hn : Narrow W q h b D) (t : ℕ) :
    (placed W t D).card = D.card ∧ placed W t D ⊆ board W t h ∧
    (∀ x ∈ placed W t D, x ≤ t*W + b) ∧
    ∀ x ∈ placed W t D, ∀ y ∈ placed W t D, y - x < 2*q := by
  refine ⟨Finset.card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hc,_⟩ := hn.2.1 r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,by rw [add_mul]; linarith⟩,?_⟩
    rwa [add_comm,coprime_add_mul_self]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.add_le_add_left (hn.2.1 r hr).2.2 _
  · intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    rw [Nat.add_sub_add_left]
    exact hn.2.2 r hr s hs

/-- The last of k distinct eligible primes is at least the k-th generated source. -/
theorem generated_rank_birth {n k U g : ℕ} {P : Finset ℕ} (hk : 0 < k)
    (hc : k ≤ P.card) (hb : ∀ p ∈ P, p.Prime ∧ genPrimeAt (n+1) ≤ p ∧ p*(p+g) ≤ U) :
    genPrimeAt (n+k) * (genPrimeAt (n+k) + g) ≤ U := by
  by_contra ha
  have hs : P ⊆ (Finset.Ico (n+1) (n+k)).image genPrimeAt := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hb p hp
    obtain ⟨i,rfl⟩ := genPrimeAt_surj_prime hpr
    refine Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr
      ⟨genPrimeAt_strictMono.le_iff_le.mp hl,lt_of_not_ge ?_⟩, rfl⟩
    intro hi
    have he := genPrimeAt_strictMono.monotone hi
    exact ha ((Nat.mul_le_mul he (Nat.add_le_add_right he g)).trans hu)
  have he := hc.trans ((Finset.card_le_card hs).trans Finset.card_image_le)
  rw [Nat.card_Ico] at he
  have hd := Nat.sub_add_cancel (show n + 1 ≤ n + k by linarith)
  linarith

/-- A dead narrow selection needs one distinct LPF per address. Set g=0
on ordinary blocks and g=2 on blocks between consecutive squares. -/
theorem narrow_dead_birth {n W h t b g : ℕ} {D : Finset ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hn : Narrow W (genPrimeAt (n+1)) h b D) (hd : Blocked W t h)
    (hg : g = 0 ∨ (g = 2 ∧ SquareGap W t h)) :
    genPrimeAt (n+D.card) * (genPrimeAt (n+D.card) + g) ≤ t * W + b := by
  subst W
  obtain ⟨hc,hs,hu,hwid⟩ := narrow_placement hn t
  obtain ⟨hw,_,hf⟩ := stage_floor n
  let S := placed (generatedStage n).primorial t D
  let U := t * (generatedStage n).primorial + b
  have he : ∀ x ∈ S, (lpfOf x).Prime ∧ genPrimeAt (n+1) ≤ lpfOf x ∧
      x ∈ screened S (lpfOf x) U := by
    intro x hx
    have hco : IsProperComposite x := ⟨(board_lower hw ht (hs hx)).2,
      hd x (Finset.mem_filter.mp (hs hx)).1⟩
    have hpr := (composite_lpfOf_le_lpfCofactor hco).1
    exact ⟨hpr,hf _ hpr (outside_prefix (Finset.mem_filter.mp (hs hx)).2 hpr
      (Nat.minFac_dvd x)),(screened_iff_owner hpr (hu x hx)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hco⟩,rfl⟩)⟩
  apply generated_rank_birth (P := S.image lpfOf) (Finset.card_pos.mpr hn.1)
  · rw [← hc]
    refine Finset.card_le_card_of_injOn lpfOf (fun _ hx => Finset.mem_image_of_mem _ hx) ?_
    intro x hx y hy hxy
    obtain ⟨hp,hl,hx'⟩ := he x hx
    have hne : lpfOf x ≠ 2 := fun eq =>
      outside_prefix (Finset.mem_filter.mp (hs hx)).2 hp (Nat.minFac_dvd x) (eq.symm ▸ generated_even n)
    have cap := narrow_owner_capacity (U := U) (S := S) (Nat.odd_iff.mp (hp.odd_of_ne_two hne))
      (fun _ ha => board_odd (generated_even n) (hs ha))
      (fun a ha c hc' => (hwid a ha c hc').trans_le (Nat.mul_le_mul_left _ hl))
    have hy' := (he y hy).2.2
    rw [← hxy] at hy'
    exact Finset.card_le_one.mp cap x hx' y hy'
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr,hl,hx'⟩ := he x hx
    refine ⟨hpr,hl,le_trans ?_ (hu x hx)⟩
    rcases hg with rfl | ⟨rfl,hg⟩
    · exact (Finset.mem_filter.mp (screened_subset_hits _ _ _ hx')).2.2
    · exact (gap_screened_pincer (generated_even n) hg hs hpr hx').2.1

/-- Convert a physical birth address into a wave index, rounding upward. -/
def birthStart (W b p g : ℕ) := (p * (p+g) - b + (W-1)) / W

theorem birthStart_le {W b p g t : ℕ} (hw : 2 ≤ W) (hb : p * (p+g) ≤ t * W + b) :
    birthStart W b p g ≤ t := by
  apply (Nat.div_le_iff_le_mul (show 0 < W by linarith)).mpr
  have he : p * (p+g) - b ≤ t * W := Nat.sub_le_iff_le_add.mpr hb
  rw [Nat.add_sub_assoc (show 1 ≤ W by linarith)]
  exact Nat.add_le_add_right he _

theorem generated_narrow_floor {n W h b : ℕ} {D : Finset ℕ}
    (hw : W = (generatedStage n).primorial) (hh : 0 < h)
    (hn : Narrow W (genPrimeAt (n+1)) h b D) :
    max (h + 1) (birthStart W b (genPrimeAt (n + D.card)) 0) ≤ Jh W h ∧
    max (Jh W h) (birthStart W b (genPrimeAt (n + D.card)) 2) ≤ JhSq W h := by
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  obtain ⟨ht,hb,_⟩ := first_obstruction hw' hh
  obtain ⟨hs,hd,hg,_⟩ := first_gap_obstruction hw' hh
  exact ⟨max_le (universal_start_floor hw' hh)
    (birthStart_le hw' (narrow_dead_birth hw ht hn hb (Or.inl rfl))),
    max_le (Jh_le_JhSq hw' hh)
    (birthStart_le hw' (narrow_dead_birth hw hs hn hd (Or.inr ⟨rfl,hg⟩)))⟩

end

end ExactFlickerTheorem.Research.FirstWave
