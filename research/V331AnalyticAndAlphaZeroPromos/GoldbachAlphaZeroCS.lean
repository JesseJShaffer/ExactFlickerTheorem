module

public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
public import Goldbach.Research.PronicPairBudget.GoldbachPronicPairBudgetCapstone
public import Goldbach.Research.Covariant163.CovariantPairExcessCapstone
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V331
@[expose] public section
open Finset GoldbachPronicPairBudget GoldbachCovariant163
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
open ExactSpecies.RSC_canonicalDefinitions
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

variable {E x y a b : ℕ}

def linearZero (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  (∑ q ∈ Q, (q : ℚ) * armRightCount S E q) / (S.card : ℚ)^2

/-- Ordered distinct addresses on the same physical upper-arm pulse. -/
def pairZero (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  (∑ q ∈ Q, (q : ℚ) * (armRightHits S E q).offDiag.card) / (S.card : ℚ)^2

theorem pairZero_read (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) :
    pairZero S E Q = pairMassRat S E Q / (S.card : ℚ)^2 := by
  unfold pairZero pairMassRat orderedMass armRightCount
  simp only [offDiag_card, Nat.mul_sub, mul_one]

theorem dual_extremis_gram (h : 0 < (extremisCarrierV E).card) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    diagRat S E Q + (pairMassRat S E Q - pairBaseline S E Q) / (S.card:ℚ)^2 =
      weightedGramEnergyRat S E Q ∧
    covariantExcessRat S E Q + (S.card:ℚ)^2 * harmonicSumRat Q =
      (S.card:ℚ)^2 * weightedGramEnergyRat S E Q := by
  intro S Q
  have hp : ∀ q ∈ Q, 0 < q := fun _ hq => (late_prime_bounds hq).1.pos
  have hs : 0 < (S.card:ℚ) := Nat.cast_pos.mpr h
  rw [← scaled_offDiag h hp, mul_div_cancel_left₀ _ (pow_pos hs 2).ne']
  exact ⟨(gram_diagonal_split S E Q).symm,covariant_gram_identity h hp E⟩

/-- The cube cutoff uniquely fixes an upper arm struck by a given pair. -/
theorem cube_pair_address (ha : a ∈ extremisLateUnshieldedBank E)
    (hb : b ∈ extremisLateUnshieldedBank E) (hab : a < b)
    (hx : 0 < x) (hc : bilatHeadRough (icbrtNat E) x) (hle : x ≤ E)
    (h₁ : a ∣ x) (h₂ : b ∣ x) : x = a*b := by
  obtain ⟨pa,_,la,_⟩ := late_prime_bounds ha
  obtain ⟨pb,_,lb,_⟩ := late_prime_bounds hb
  obtain ⟨v,rfl⟩ := ((Nat.coprime_primes pa pb).mpr hab.ne).mul_dvd_of_dvd_of_dvd h₁ h₂
  by_cases hv : v = 1
  · rw [hv,mul_one]
  have hmin := Nat.minFac_prime hv
  have hvp : 0 < v := Nat.pos_of_mul_pos_left hx
  have hgt : icbrtNat E < v.minFac := lt_of_not_ge fun h =>
    (bilatHeadRough_iff _ _).mp hc _ hmin h
      (dvd_mul_of_dvd_right (Nat.minFac_dvd v) _)
  have h₃ := le_trans ((nextPrimeAbove_spec _).2.1 _ hmin hgt)
    (Nat.le_of_dvd hvp (Nat.minFac_dvd v))
  exact False.elim ((extremisP0_cube_gt E).not_ge (by
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul la lb) h₃).trans hle))

theorem no_double_coincidence (hxy : x < y) :
    ((extremisLateUnshieldedBank E).filter fun q =>
      x ∈ armRightHits (extremisCarrierV E) E q ∧
      y ∈ armRightHits (extremisCarrierV E) E q).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  rcases lt_trichotomy p r with h|h|h
  · apply False.elim
    apply single_shared_late_prime hp hr h hxy
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨hp',hr'⟩
  · exact h
  · apply False.elim
    apply single_shared_late_prime hr hp h hxy
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨hr',hp'⟩

theorem j1_no_repeat {k : ℕ} (hc : 3 ≤ icbrtNat E)
    (hk : 0 < k) (hu : k ≤ icbrtNat E) (hxy : x < y)
    (ha : a ∈ extremisLateUnshieldedBank E)
    (hb : b ∈ extremisLateUnshieldedBank (E+12*k))
    (hx : x ∈ armRightHits (extremisCarrierV E) E a)
    (hy : y ∈ armRightHits (extremisCarrierV E) E a)
    (hx' : x ∈ armRightHits (extremisCarrierV (E+12*k)) (E+12*k) b)
    (hy' : y ∈ armRightHits (extremisCarrierV (E+12*k)) (E+12*k) b) : False := by
  obtain ⟨pa,ga,la,_⟩ := late_prime_bounds ha
  obtain ⟨pb,gb,_,_⟩ := late_prime_bounds hb
  by_cases heq : a = b
  · subst b
    have hxle : x ≤ E := Nat.le_of_not_gt fun h =>
      (by have h2 := (mem_filter.mp (mem_filter.mp hx).1).2.1
          rw [Nat.sub_eq_zero_of_le h.le] at h2
          exact (by norm_num : ¬2 ≤ (0:ℕ)) h2)
    have hd := Nat.dvd_sub (mem_filter.mp hx').2 (mem_filter.mp hx).2
    rw [show E+12*k-x-(E-x) = 12*k by
      rw [add_comm E, Nat.add_sub_assoc hxle, Nat.add_sub_cancel]] at hd
    rcases pa.dvd_mul.mp hd with h|h
    · rw [show 12 = 2*(2*3) by norm_num] at h
      rcases pa.dvd_mul.mp h with h|h
      · exact (by linarith : ¬a ≤ 2) (Nat.le_of_dvd (by norm_num) h)
      rcases pa.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by norm_num) h <;> linarith
    · exact ga.not_ge ((Nat.le_of_dvd hk h).trans hu)
  have hcb : icbrtNat E < b := lt_of_not_ge fun h =>
    (icbrtNat_spec (E+12*k)).2.not_ge
      ((Nat.pow_le_pow_left (Nat.succ_le_of_lt gb |>.trans h) 3).trans
        ((icbrtNat_spec E).1.trans (Nat.le_add_right _ _)))
  obtain ⟨i,hi,_⟩ := shared_late_step hx hy hxy ha
  obtain ⟨j,hj,_⟩ := shared_late_step hx' hy' hxy hb
  have hab := ((Nat.coprime_primes pa pb).mpr heq).mul_dvd_of_dvd_of_dvd
    (show a ∣ y-x by rw [hi]; exact dvd_mul_left _ _)
    (show b ∣ y-x by rw [hj]; exact dvd_mul_left _ _)
  have lb : extremisP0 E ≤ b := (nextPrimeAbove_spec _).2.1 _ pb hcb
  have hl := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  rw [sq] at hl
  exact hl.not_ge ((Nat.mul_le_mul la lb).trans
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hab).trans (Nat.sub_le _ _)))

def AlphaZero (E : ℕ) : Prop :=
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  (extremisDivisorHits E).card < S.card ∧
    harmonicSumRat Q * (linearZero S E Q + pairZero S E Q) <
    (1 - ((extremisDivisorHits E).card : ℚ)/S.card)^2

theorem alpha0_margin (h : AlphaZero E) :
    (genCompPlus (extremisCarrierV E) (fun x => E-x) E (icbrtNat E)).card <
      (extremisCarrierV E).card := by
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  let D := (extremisDivisorHits E).card
  obtain ⟨hD,hcs⟩ := h
  have hsd : (D:ℚ) < S.card := Nat.cast_lt.mpr hD
  have hs : (0:ℚ) < S.card := lt_of_le_of_lt (Nat.cast_nonneg D) hsd
  have hw := finset_weighted_cauchy_schwarz_rat Q (fun q => q)
    (fun q => (armRightCount S E q:ℚ)) (fun _ hq => Nat.cast_pos.mpr (late_prime_bounds hq).1.pos)
  have hrew : linearZero S E Q + pairZero S E Q =
      (∑ q ∈ Q, (q:ℚ)*(armRightCount S E q:ℚ)^2) / (S.card:ℚ)^2 := by
    rw [pairZero_read,linearZero,← add_div,pairMassRat,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [orderedMass_cast]
    ring
  rw [hrew,← mul_div_assoc,div_lt_iff₀ (pow_pos hs 2)] at hcs
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hs.ne',one_mul] at hcs
  have ht : (∑ q ∈ Q, (armRightCount S E q:ℚ)) < (S.card:ℚ)-D := by
    apply lt_of_not_ge
    intro hn
    exact (lt_of_le_of_lt hw hcs).not_ge (sq_le_sq' (by linarith) hn)
  have hh : D + ∑ q ∈ Q, armRightCount S E q < S.card := by
    exact_mod_cast (show (D:ℚ) + ∑ q ∈ Q, (armRightCount S E q:ℚ) < S.card by linarith)
  exact lt_of_le_of_lt (extremis_late_bank_mult_le_two_and_exact_conservation E Q
    (filter_subset _ _)).2.2 hh

theorem alpha0_of_test (hs : 0 < (extremisCarrierV E).card)
    (ht : let S := extremisCarrierV E
          let Q := extremisLateUnshieldedBank E
          harmonicSumRat Q * (linearZero S E Q + pairZero S E Q) <
            (1 - ((extremisDivisorHits E).card:ℚ)/S.card)^2) : AlphaZero E := by
  refine ⟨lt_of_le_of_ne (card_le_card (filter_subset _ _)) ?_,ht⟩
  intro he
  dsimp only at ht
  change (extremisDivisorHits E).card = _ at he
  rw [he,div_self (Nat.cast_pos.mpr hs : (0:ℚ) < _).ne',sub_self,zero_pow (by norm_num : 2 ≠ 0)] at ht
  exact (show 0 ≤ harmonicSumRat (extremisLateUnshieldedBank E) *
    (linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) +
      pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E)) by
        unfold harmonicSumRat linearZero pairZero
        positivity).not_gt ht

theorem v331_goldbach_alpha0_cs_receiver (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card)
    (ht : let S := extremisCarrierV E
          let Q := extremisLateUnshieldedBank E
          harmonicSumRat Q * (linearZero S E Q + pairZero S E Q) <
            (1 - ((extremisDivisorHits E).card:ℚ)/S.card)^2) :
    1 ≤ (genGood (extremisCarrierV E) (fun x => E-x)).card ∧
    ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p+q = E := by
  have hp := alpha0_margin (alpha0_of_test hs ht)
  obtain ⟨p,q,h₁,h₂,hl,ht⟩ := (extremis_single_arm_goldbach_and_wave_activation_receiver he hev hp).1
  exact ⟨by linarith [extremis_single_arm_conservation he],
    p,q,indexed_singleton h₁,indexed_singleton h₂,hl,ht⟩

/-- The two certificates feed the same residual midpoint hook. -/
theorem binary_two_certificates (h :
    (∀ M, 30030 < M → ResidualMidpoint M → AlphaZero (2*M)) ∨
    (∀ M, 30030 < M → ResidualMidpoint M →
      let S := extremisCarrierV (2*M)
      let Q := extremisLateUnshieldedBank (2*M)
      let D := (extremisDivisorHits (2*M)).card
      0 < S.card ∧ harmonicSumRat Q + (D:ℚ)/S.card < 1 ∧
        actualMass (2*M) < pairBudgetRat S (2*M) Q D)) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  rcases h with h|h
  · exact binary_goldbach_from_extremis_single_arm_margin_above_30030 fun M hm hr =>
      alpha0_margin (h M hm hr)
  apply binary_goldbach_from_extremis_gram_cs_above_30030
  intro M hm hr
  obtain ⟨hs,hhead,hb⟩ := h M hm hr
  exact ⟨hs,hhead,(pairMass_lt_pairBudget_iff hs (fun _ hq => (late_prime_bounds hq).1.pos)
    _ _).mp hb⟩

open LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge (mirroredGram)

theorem dual_mirror_read (hs : 0 < (extremisCarrierV E).card) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    diagRat S E Q + offDiagRat S E Q =
      ∑ q ∈ Q, (((mirroredGram (S.image fun x : ℕ => (x:ℤ)) (E:ℤ) q 0 0:ℤ):ℚ) +
        (q:ℚ) * (if q ∈ S then (1:ℚ) else 0))^2 / ((q:ℚ) * (S.card:ℚ)^2) := by
  intro S Q
  rw [← gram_diagonal_split]
  refine weightedGramEnergyRat_eq_mirroredGram_sum S E Q hs ?_ ?_
  · intro z hz
    apply le_of_not_gt
    intro h
    have h₂ := (mem_filter.mp hz).2.1
    rw [Nat.sub_eq_zero_of_le h.le] at h₂
    exact (by norm_num : ¬2 ≤ (0:ℕ)) h₂
  intro q hq
  obtain ⟨hp,_,_,he⟩ := late_prime_bounds hq
  refine ⟨hp,he,?_⟩
  intro z hz hd
  exact (Nat.prime_dvd_prime_iff_eq hp ((extremis_lower_prime_and_Lcd_eq_zero E).2.1 z hz)).mp hd
    |>.symm

/-- The positive-weight model on E = 2^(6*b*m), with exponent a/b.
This is growth of the proposed comparison scale only. -/
theorem dyadic_model_growth (a b B : ℕ) (ha : 0 < a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, B * (6*b*m)^2 < 2^(a*m) := by
  refine ⟨max 10 (B*(6*b)^2+1),fun m hm => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have grow : m^3 ≤ 2^m := by
    clear hm hm₂
    induction m,hm₁ using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ 2 m]
      nlinarith [Nat.mul_le_mul_right (m^2) hm,Nat.mul_le_mul_right m hm]
  have hm₃ : 0 < m := by linarith
  rw [mul_pow,← mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show B*(6*b)^2 < m from hm₂)
    (pow_pos hm₃ 2)) (le_trans (by rw [← pow_succ']; exact grow)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_mul_of_pos_left m ha)))

end
end ExactFlickerTheorem.Research.V331
