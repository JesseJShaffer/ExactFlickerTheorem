module

public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import Operations.OMC.OMC5iBER_Definition
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachPronicPairBudget

@[expose] public section


open Finset
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge

def orderedMass (n : ℕ) := n * (n-1)
def pairMassRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, (q:ℚ) * ↑(orderedMass (armRightCount S E q))
def firstMomentRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, (armRightCount S E q : ℚ)
def discrepancyRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  firstMomentRat S E Q / S.card - harmonicSumRat Q
def diagRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  ((∑ q ∈ Q, (q:ℚ) * armRightCount S E q) - 2 * firstMomentRat S E Q +
    S.card * harmonicSumRat Q) / (S.card:ℚ)^2
def offDiagRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  weightedGramEnergyRat S E Q - diagRat S E Q
def pairBaseline (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  (S.card:ℚ) * (S.card - 1 : ℚ) * (harmonicSumRat Q + 2 * discrepancyRat S E Q)
def marginRat (s D : ℕ) (h : ℚ) := 1 - h - (D : ℚ)/s

/-- Only the outer CS bound h changes. All centering inside the Gram uses the exact bank.
    With an empty bank and h = 0, the strict test reduces to 0 < M². -/
def budgetAt (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) (D : ℕ) (h : ℚ) : ℚ :=
  if h = 0 then marginRat S.card D h ^ 2 else
  pairBaseline S E Q + (S.card:ℚ)^2 * (marginRat S.card D h ^ 2 / h - diagRat S E Q)
def pairBudgetRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) (D : ℕ) : ℚ :=
  budgetAt S E Q D (harmonicSumRat Q)
def pronicPairBudgetRat (E : ℕ) : ℚ :=
  budgetAt (extremisCarrierV E) E (extremisLateUnshieldedBank E)
    (extremisDivisorHits E).card (pronicHarmonicUpper (extremisLateUnshieldedBank E))

variable {S Q : Finset ℕ} {E q x x₁ x₂ : ℕ}

theorem orderedMass_cast (n : ℕ) : (orderedMass n : ℚ) = (n:ℚ)*(n-1:ℚ) := by
  cases n with
  | zero => simp [orderedMass]
  | succ n => simp [orderedMass]

theorem gram_diagonal_split (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) :
    weightedGramEnergyRat S E Q = diagRat S E Q + offDiagRat S E Q := by
  rw [offDiagRat,add_sub_cancel]

theorem gram_pair_expansion (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q) (E : ℕ) :
    (S.card:ℚ)^2 * weightedGramEnergyRat S E Q =
      pairMassRat S E Q + (∑ q ∈ Q, (q:ℚ) * armRightCount S E q) -
      2 * S.card * firstMomentRat S E Q + (S.card:ℚ)^2 * harmonicSumRat Q := by
  have hs' : (0:ℚ) < S.card := Nat.cast_pos.mpr hs
  unfold weightedGramEnergyRat pairMassRat firstMomentRat harmonicSumRat
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hm => ?_
  have hp : (0:ℚ) < q := Nat.cast_pos.mpr (hq q hm)
  rw [orderedMass_cast,armRightDiscrepancy]
  field_simp
  ring

theorem scaled_offDiag (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q) (E : ℕ) :
    (S.card:ℚ)^2 * offDiagRat S E Q = pairMassRat S E Q - pairBaseline S E Q := by
  have hp : (0:ℚ) < S.card := Nat.cast_pos.mpr hs
  rw [offDiagRat,mul_sub,gram_pair_expansion hs hq,diagRat,
    mul_div_cancel₀ _ (pow_pos hp 2).ne',pairBaseline,discrepancyRat]
  field_simp
  ring

theorem offDiag_le_zero_iff (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q) (E : ℕ) :
    offDiagRat S E Q ≤ 0 ↔ pairMassRat S E Q ≤
      (S.card:ℚ)*(S.card - 1:ℚ)*(harmonicSumRat Q + 2*discrepancyRat S E Q) := by
  rw [← mul_le_mul_iff_right₀ (pow_pos (Nat.cast_pos.mpr hs : (0:ℚ) < S.card) 2),
    mul_zero,scaled_offDiag hs hq,sub_nonpos]
  rfl

theorem budgetAt_iff_cs (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q)
    (E D : ℕ) {h : ℚ} (hh : harmonicSumRat Q ≤ h) :
    pairMassRat S E Q < budgetAt S E Q D h ↔
    h * weightedGramEnergyRat S E Q < marginRat S.card D h ^ 2 := by
  rcases Q.eq_empty_or_nonempty with he | hn
  · subst Q
    by_cases hz : h = 0
    · simp [budgetAt,hz,pairMassRat,weightedGramEnergyRat]
    have hp : 0 < h := lt_of_le_of_ne (by simpa [harmonicSumRat] using hh) (Ne.symm hz)
    have hpos : (0:ℚ) < S.card := Nat.cast_pos.mpr hs
    simp [budgetAt,hz,pairBaseline,discrepancyRat,firstMomentRat,diagRat,
      harmonicSumRat,pairMassRat,weightedGramEnergyRat,sq_pos_of_pos hpos, hp]
  · have hp : 0 < h := lt_of_lt_of_le (sum_pos (fun q hm =>
      one_div_pos.mpr (Nat.cast_pos.mpr (hq q hm))) hn) hh
    have hp' := pow_pos (Nat.cast_pos.mpr hs : (0:ℚ) < S.card) 2
    rw [budgetAt,ite_eq_right hp.ne',← sub_lt_iff_lt_add',
      ← scaled_offDiag hs hq,mul_lt_mul_iff_right₀ hp',offDiagRat,sub_lt_sub_iff_right,
      lt_div_iff₀ hp,mul_comm]

theorem pairMass_lt_pairBudget_iff (hs : 0 < S.card) (hq : ∀ q ∈ Q, 0 < q) (E D : ℕ) :
    pairMassRat S E Q < pairBudgetRat S E Q D ↔
    harmonicSumRat Q * weightedGramEnergyRat S E Q <
      (1 - harmonicSumRat Q - (D:ℚ)/S.card)^2 :=
  budgetAt_iff_cs hs hq E D le_rfl

theorem extremis_pair_budget_receiver (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card)
    (hh : harmonicSumRat (extremisLateUnshieldedBank E) +
      ((extremisDivisorHits E).card:ℚ)/(extremisCarrierV E).card < 1)
    (hb : pairMassRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) <
      pairBudgetRat (extremisCarrierV E) E (extremisLateUnshieldedBank E)
        (extremisDivisorHits E).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E :=
  (extremis_gram_cs_goldbach_receiver he hev hs hh
    ((pairMass_lt_pairBudget_iff hs (fun _ h => (late_prime_bounds h).1.pos) E _).mp hb)).2.1

open Operations.OMC.OMC5iBER_Definition

theorem arm_hit_read {S : Finset ℕ} :
    x ∈ armRightHits S E q ↔ x ∈ S ∧ (mkOMCComplementFiberEntry (E-x) q).qr.2 = 0 :=
  mem_filter.trans (and_congr_right fun _ => Nat.dvd_iff_mod_eq_zero)

theorem carrier_lt (h : x ∈ extremisCarrierV E) : x < E :=
  Nat.lt_of_sub_pos (lt_of_lt_of_le (by norm_num : 0 < 2) (mem_filter.mp h).2.1)

theorem carrier_pair_head (h₁ : x₁ ∈ extremisCarrierV E) (h₂ : x₂ ∈ extremisCarrierV E)
    (hlt : x₁ < x₂) : 3 ≤ icbrtNat E := by
  by_contra! hc
  have hp : extremisP0 E ≤ 3 := (nextPrimeAbove_spec _).2.1 _ Nat.prime_three hc
  have h : x₂ < 3^2 := ((mem_Ico.mp (mem_filter.mp h₂).1).2).trans_le
    (Nat.pow_le_pow_left hp _)
  have hx : x₂ = 8 := by linarith [(mem_Ico.mp (mem_filter.mp h₁).1).1]
  have hpr := (extremis_lower_prime_and_Lcd_eq_zero E).2.1 _ h₂
  rw [hx] at hpr
  norm_num at hpr

theorem carrier_residues (h : x ∈ extremisCarrierV E) (hc : 3 ≤ icbrtNat E) :
    x % 2 = 1 ∧ (¬3 ∣ E → E % 3 = (x%3 + x%3)%3) := by
  obtain ⟨_,_,hx,hy⟩ := mem_filter.mp h
  have hv := (bilatHeadRough_iff _ _).mp hx
  refine ⟨(Nat.mod_two_eq_zero_or_one x).resolve_left
    (mt Nat.dvd_of_mod_eq_zero (hv 2 Nat.prime_two (by linarith))), fun hE => ?_⟩
  have ha := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero (hv 3 Nat.prime_three hc))
  have hb := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero
    ((bilatHeadRough_iff _ _).mp hy 3 Nat.prime_three hc))
  have hh : E % 3 = ((E-x)%3 + x%3)%3 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel (carrier_lt h).le]
  have heq : (E-x)%3 = x%3 := by
    by_contra hn
    have hsum : (E-x)%3 + x%3 = 3 := by
      rcases lt_or_gt_of_ne hn with hlt | hgt <;>
        linarith [Nat.mod_lt x (by norm_num : 0 < 3), Nat.mod_lt (E-x) (by norm_num : 0 < 3)]
    exact hE (Nat.dvd_of_mod_eq_zero (by rw [hh,hsum,Nat.mod_self]))
  rwa [heq] at hh

theorem coincidence_step_lock (h₁ : x₁ ∈ extremisCarrierV E) (h₂ : x₂ ∈ extremisCarrierV E)
    (hlt : x₁ < x₂) (hq : q ∈ extremisLateUnshieldedBank E)
    {k : ℕ} (hk : x₂ - x₁ = k*q) : 2 ∣ k ∧ (¬3 ∣ E → 6 ∣ k) := by
  obtain ⟨hp,hc,_⟩ := late_prime_bounds hq
  have hh := carrier_pair_head h₁ h₂ hlt
  obtain ⟨ha,hb⟩ := carrier_residues h₁ hh
  obtain ⟨hd,hf⟩ := carrier_residues h₂ hh
  have h2 : 2 ∣ k := by
    apply ((Nat.coprime_primes Nat.prime_two hp).mpr (by linarith)).dvd_of_dvd_mul_right
    rw [← hk]
    exact (Nat.modEq_iff_dvd' hlt.le).mp (ha.trans hd.symm)
  refine ⟨h2, fun he => ?_⟩
  have h3 : 3 ∣ k := by
    have hr : (2*x₁)%3 = (2*x₂)%3 := by
      rw [two_mul,two_mul,Nat.add_mod,← hb he,Nat.add_mod x₂,← hf he]
    have hm := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hlt.le) (n:=3)).mp hr
    rw [← Nat.mul_sub,hk] at hm
    exact ((Nat.coprime_primes Nat.prime_three hp).mpr (by linarith)).dvd_of_dvd_mul_right
      (((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by norm_num)).dvd_of_dvd_mul_left hm)
  exact ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)).mul_dvd_of_dvd_of_dvd h2 h3

theorem shared_late_step (h₁ : x₁ ∈ armRightHits (extremisCarrierV E) E q)
    (h₂ : x₂ ∈ armRightHits (extremisCarrierV E) E q)
    (hlt : x₁ < x₂) (hq : q ∈ extremisLateUnshieldedBank E) :
    ∃ k, x₂ - x₁ = k*q ∧ 2 ∣ k ∧ (¬3 ∣ E → 6 ∣ k) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp h₁
  obtain ⟨hc,hd⟩ := mem_filter.mp h₂
  have hr : E-x₁-(E-x₂) = x₂-x₁ := by
    apply Nat.sub_eq_of_eq_add
    linarith [Nat.sub_add_cancel (carrier_lt ha).le,Nat.sub_add_cancel (carrier_lt hc).le,
      Nat.sub_add_cancel hlt.le]
  have h := Nat.dvd_sub hb hd
  rw [hr] at h
  obtain ⟨k,hk⟩ := h
  rw [mul_comm] at hk
  exact ⟨k,hk,coincidence_step_lock ha hc hlt hq hk⟩

theorem single_shared_late_prime {a b : ℕ} (ha : a ∈ extremisLateUnshieldedBank E)
    (hb : b ∈ extremisLateUnshieldedBank E) (hab : a < b) (hlt : x₁ < x₂)
    (h : ∀ q ∈ ({a,b} : Finset ℕ), x₁ ∈ armRightHits (extremisCarrierV E) E q ∧
      x₂ ∈ armRightHits (extremisCarrierV E) E q) : False := by
  obtain ⟨pa,_,la,_⟩ := late_prime_bounds ha
  obtain ⟨pb,_,lb,_⟩ := late_prime_bounds hb
  have hd : ∀ q ∈ ({a,b} : Finset ℕ), q ∣ x₂-x₁ := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := h q hq
    obtain ⟨k,hk,_⟩ := shared_late_step h₁ h₂ hlt (by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl <;> assumption)
    exact hk.symm ▸ dvd_mul_left _ _
  have hc := ((Nat.coprime_primes pa pb).mpr hab.ne).mul_dvd_of_dvd_of_dvd
    (hd a (by simp)) (hd b (by simp))
  have hu := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (h a (by simp)).2).1).1).2
  rw [pow_two] at hu
  exact (not_le.mpr hu) ((Nat.mul_le_mul la lb).trans
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hc).trans (Nat.sub_le _ _)))

end

end ExactFlickerTheorem.Research.GoldbachPronicPairBudget
