module

public import Goldbach.Research.JhObstruction.JhIndexed
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open Topologies.Domains.ExactExponentDomains_PrimeEx
open LimitsAndBounds.GPFownershipRules
open ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

/-- #010 and #163. A proper owner occupies a lifted wave cell. Its diagonal
successor cannot keep that cofactor because its starting remainder is zero. -/
theorem owner_grid_shear {W x p U : ℕ} {S : Finset ℕ}
    (hw : 0 < W) (hp : p.Prime) (hs : x ∈ screened S p U) :
    p ∣ x % W + W * ((x / W) % p) ∧
    x % (p * p) = p * ((x / p) % p) ∧
    (x + 1) / (p + 1) < x / p := by
  obtain ⟨_,hd,hu,_⟩ := Finset.mem_filter.mp hs
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hg := (lifted_quotient_remainder_identity x W p hw hp.pos).1
  refine ⟨(Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right p W) _)).mp
    (hg.symm ▸ hd), ?_, ?_⟩
  · rw [lifted_remainder_eq x p p hp.pos hp.pos, hm, zero_add]
  · have ht := hp.two_le
    have he := Nat.mul_div_cancel' hd
    have hle : (x + 1) / (p + 1) ≤ x / p := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      nlinarith
    exact lt_of_le_of_ne hle (fun heq => by
      have hdiag := Topologies.CoordinateGridTopology.diagonal_quotient_band_shear_step
        hp.pos (hp.pos.trans_le hu) (X := x) rfl heq
      rw [hm] at hdiag
      have hpos := Nat.sub_pos_of_lt (hp.one_lt.trans_le hu)
      exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos (Nat.le_add_left _ _))) hdiag)

/-- #166. The physical source strike is periodic past birth. Restoring
the strike does not grant the source first ownership on the new address. -/
theorem owner_clock {W x p U : ℕ} {S : Finset ℕ}
    (hs : x ∈ screened S p U) (k : ℕ) :
    shadowProperOwner W p (x + p * W * k) = shadowProperOwner W p x := by
  obtain ⟨_,hd,hu,_⟩ := Finset.mem_filter.mp hs
  have hsq : p * p ≤ x := (Nat.mul_le_mul_left p hu).trans (Nat.mul_div_cancel' hd).le
  apply sub_eq_zero.mp
  rw [newtons_shadow_clock_stride_cancel (dvd_mul_right (p * W) k)]
  simp [not_lt.mpr hsq]

theorem pure_two_cofactor {x p u : ℕ} (hp : p.Prime) (hu : p < u) (he : x = p * u) :
    IsPurePk 2 x ↔ u.Prime := by
  have hp2 := hp.two_le
  have hu2 := hp2.trans hu.le
  have hx : 2 ≤ x := by nlinarith
  have hdepth : bigOmega x = bigOmega u + 1 := by
    rw [he, bigOmega_mul_prime_gpf hp (by linarith : 1 ≤ u)]
  rw [← (cc7_primeEX_to_indexedRSC_and_species_crosswalk hx).2.1]
  unfold ExactSpecies.PrimeEX.PrimeExDefinitions.classifyPrimeEXSpecies9
  simp only [Nat.not_lt.mpr hx, ↓reduceIte]
  constructor
  · intro hc
    apply bigOmega_eq_one_imp_prime hu2
    by_cases hb : bigOmega x = 2
    · linarith
    · simp only [beq_iff_eq, hb, ↓reduceIte] at hc
      split_ifs at hc
  · intro hupr
    have h2 : bigOmega x = 2 := by rw [hdepth, bigOmega_prime_eq_one hupr]
    have hsub : ({p,u} : Finset ℕ) ⊆ primeSupportFinset x := by
      intro a ha
      apply (mem_primeSupportFinset_iff (by linarith : 1 ≤ x)).mpr
      rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨hp,dvd_mul_right _ _⟩
      · exact ⟨hupr,dvd_mul_left _ _⟩
    have h2s : 2 ≤ smallOmega x := by
      rw [smallOmega_eq_card]
      exact le_trans (by simp [hu.ne]) (Finset.card_le_card hsub)
    have hd : repeatIndexDelta x = 0 := Nat.sub_eq_zero_of_le (h2.le.trans h2s)
    simp [hd,h2]

/-- #086 separates the indexed P-2 cell from the cubic exception. The
p = u square boundary is deliberately outside the strict pincer. -/
theorem screened_pincer {x p U : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (ho : p % 2 = 1) (hs : x ∈ screened S p U) (hu : p < x / p) :
    (Topologies.Domains.PvenDomains.unitYV4 x = p ∧ Topologies.GeometricTopologies.squareYV4 x = p) ↔
      IsPurePk 2 x ∨ x / p = p * p := by
  have he := (Nat.mul_div_cancel' (Finset.mem_filter.mp hs).2.1).symm
  have ha := (Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier
    hp.one_lt hu he ho).1
  rw [ha,pure_two_cofactor hp hu he,and_iff_right hp]

/-- F47 prime projection on each marked wave agrees with the physical
block predicate. A fixed odd or even start is allowed. -/
theorem blocked_iff_empty_P1 {W t h : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t)
    (hn : ¬ W.Prime ∨ 1 < t) :
    Blocked W t h ↔ ∀ i < h, pureSlots W W (t + i) 1 = ∅ := by
  have hw' : 0 < W := by linarith
  rw [blocked_iff_board hw ht hn]
  constructor
  · intro ha i hi
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hr
    have hx := address_mem (t := t) (W := W) hi hl
    rw [mul_comm W] at hp
    have hc := ha _ hx
    exact hc.2 ((pure_one_iff_prime hc.1).mp hp)
  · intro ha x hx
    have hl := (board_lower hw ht hx).2
    refine ⟨hl, ?_⟩
    intro hp
    obtain ⟨h1,h2,hr⟩ := (board_grid hw').mp hx
    have he := Nat.add_sub_of_le h1
    have hv := ha (x / W - t) (by linarith)
    rw [he] at hv
    have hx' : x % W ∈ pureSlots W W (x / W) 1 := by
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [Nat.div_add_mod]
      exact (pure_one_iff_prime hl).mpr hp
    exact Finset.notMem_empty _ (hv ▸ hx')

end

end ExactFlickerTheorem.Research.FirstWave
