import Goldbach.Research.LegendreTail98ASliceDispersion.Cap2ASlicePartitionAndPureRatCS
import Goldbach.Research.LegendreTail98ASliceDispersion.TypeIIDiagOffDiagAndKuramaASliceCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.JhObstruction.JhHeadTurnover
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
open Finset FirstWave GoldbachO1GreedyDualOffDiag LegendreTail98ASliceDispersion
open LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

def rowCenteredWeight (D : Finset ℕ) (b : ℕ) : ℚ :=
  (scanWeight D (best D idQ) b)^2 - 1 / totalG D idQ

def rowDiagAt (n t : ℕ) (D : Finset ℕ) (a : ℕ) : ℚ :=
  ∑ v ∈ cap2ASlice n t a, (rowCenteredWeight D v.2.2)^2

/-- Erase one labelled triple. Equal cofactors in different rows stay distinct. -/
def rowOffAt (n t : ℕ) (D : Finset ℕ) (a : ℕ) : ℚ :=
  ∑ v ∈ cap2ASlice n t a, ∑ w ∈ (cap2ASlice n t a).erase v,
    rowCenteredWeight D v.2.2 * rowCenteredWeight D w.2.2

def aSliceRowDiagWt (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ a ∈ activeAShell n t, rowDiagAt n t D a / (cap2ASliceCard n t a : ℚ)

def aSliceRowOffDiagWt (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ a ∈ activeAShell n t, rowOffAt n t D a / (cap2ASliceCard n t a : ℚ)

variable {D : Finset ℕ}

theorem cap2ASliceErr_eq_sum_rowCentered (n t : ℕ) (hs : QuadSupport D idQ) (a : ℕ) :
    cap2ASliceErr n t D a = ∑ v ∈ cap2ASlice n t a, rowCenteredWeight D v.2.2 := by
  have h (b : ℕ) : (scanWeight D (best D idQ) b)^2 =
      ∑ m ∈ cap2LcmImage D, if m ∣ b then lambda2Weight D m else 0 := by
    have hh := lambda2_group D (fun m => if m ∣ b then 1 else 0)
    have he := lcm_expansion D (best D idQ) {b} id
    simp only [mul_ite, mul_one, mul_zero] at hh
    rw [hh]
    simpa [lcmForm,filter_singleton,apply_ite,mul_ite] using he
  simp only [rowCenteredWeight,h,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sum_comm, ← lambda2_main_conservation hs, mul_sum, ← sum_sub_distrib, cap2ASliceErr]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, cap2ASliceErrOne, cap2ASliceDivCount, cap2ASliceCard]
  ring

theorem paired_expand {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℚ) :
    (∑ v ∈ S, f v)^2 = (∑ v ∈ S, (f v)^2) + ∑ v ∈ S, ∑ w ∈ S.erase v, f v * f w := by
  rw [sq,sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [sq,add_comm]
  exact (sum_erase_add _ (fun w => f v * f w) hv).symm

theorem row_expand_at (n t : ℕ) (hs : QuadSupport D idQ) (a : ℕ) :
    (cap2ASliceErr n t D a)^2 = rowDiagAt n t D a + rowOffAt n t D a := by
  rw [cap2ASliceErr_eq_sum_rowCentered n t hs]
  exact paired_expand (cap2ASlice n t a) (fun v => rowCenteredWeight D v.2.2)

theorem aSlice_weighted_sq_eq_rowDiag_add_rowOffDiag (n t : ℕ) (hs : QuadSupport D idQ) :
    aSliceWeightedDiag n t D + aSliceWeightedOffDiag n t D =
      aSliceRowDiagWt n t D + aSliceRowOffDiagWt n t D := by
  rw [← aSlice_weighted_sq_eq_diag_add_offDiag]
  simp only [row_expand_at n t hs, add_div, sum_add_distrib, aSliceRowDiagWt, aSliceRowOffDiagWt]

theorem centered_square_bound (x c : ℚ) (h : x^2 ≤ 1) :
    (x^2-c)^2 ≤ max (c^2) ((1-c)^2) := by
  rcases le_total (x^2) c with hc|hc
  · refine le_trans ?_ (le_max_left _ _)
    rw [← neg_sq,neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hc) (sub_le_self _ (sq_nonneg _)) _
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr hc) (sub_le_sub h le_rfl) 2).trans (le_max_right _ _)

theorem aSliceRowDiagWt_le_of_abs_sw_le_one (n t : ℕ) (D : Finset ℕ)
    (hs : ∀ v ∈ cap2Rows n t, (scanWeight D (best D idQ) v.2.2)^2 ≤ 1) :
    aSliceRowDiagWt n t D ≤ ((activeAShell n t).card : ℚ) *
      max ((1 / totalG D idQ)^2) ((1 - 1 / totalG D idQ)^2) := by

  rw [aSliceRowDiagWt, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  have hp : (0:ℚ) < cap2ASliceCard n t a := Nat.cast_pos.mpr (mem_filter.mp ha).2
  rw [div_le_iff₀ hp, mul_comm, cap2ASliceCard, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hv => centered_square_bound _ _ (hs _ (mem_filter.mp hv).1)

theorem aSliceRowDiagWt_le_active (n t : ℕ) (D : Finset ℕ)
    (hg : 1 ≤ totalG D idQ)
    (hs : ∀ v ∈ cap2Rows n t, (scanWeight D (best D idQ) v.2.2)^2 ≤ 1) :
    aSliceRowDiagWt n t D ≤ ((activeAShell n t).card : ℚ) := by
  have hp : 0 < totalG D idQ := lt_of_lt_of_le zero_lt_one hg
  have hl := (one_div_pos.mpr hp).le
  have hu : 1 / totalG D idQ ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hg)
  have h : max ((1 / totalG D idQ)^2) ((1 - 1 / totalG D idQ)^2) ≤ 1 := by
    apply max_le <;> nlinarith only [hu,hl]
  exact (aSliceRowDiagWt_le_of_abs_sw_le_one n t D hs).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h)

theorem signedCrossRoom_of_rowSpace_bound (n t : ℕ) (hs : QuadSupport D idQ)
    (hp : mainMass n t D < (blockPure (genPrimorial n) t 2 : ℚ))
    (hc : (cap2Card n t : ℚ) * (aSliceRowDiagWt n t D + aSliceRowOffDiagWt n t D) <
      ((blockPure (genPrimorial n) t 2 : ℚ) - mainMass n t D)^2) :
    signedCrossRoom n t D := by
  rw [← aSlice_weighted_sq_eq_rowDiag_add_rowOffDiag n t hs, mul_add] at hc
  exact ⟨hp, lt_sub_iff_add_lt'.mpr hc⟩

/-- Delete zero coefficients only inside the proof. The public sums still
range over the entire nonunit image, even for degenerate supports. -/
theorem cap2CoherentErr_sq_le_mOuter_absLambda2_invM_cs (n t : ℕ) (D : Finset ℕ) :
    (cap2CoherentErr n t D)^2 ≤
      (∑ m ∈ (cap2LcmImage D).erase 1, |lambda2Weight D m| / (m : ℚ)) *
      (∑ m ∈ (cap2LcmImage D).erase 1, |lambda2Weight D m| * m * (cap2Err n t m)^2) := by
  let S := (cap2LcmImage D).erase 1
  let L := lambda2Weight D
  let T := S.filter fun m => m ≠ 0 ∧ L m ≠ 0
  have red (f : ℕ → ℚ) (hz : f 0 = 0) (hn : ∀ m, L m = 0 → f m = 0) :
      ∑ m ∈ T, f m = ∑ m ∈ S, f m := by
    refine sum_subset (filter_subset _ _) fun m hm ho => ?_
    by_cases h : m = 0
    · exact h.symm ▸ hz
    apply hn m
    by_contra hl
    exact ho (mem_filter.mpr ⟨hm,h,hl⟩)
  have hp (m : ℕ) (hm : m ∈ T) : 0 < |L m| * (m:ℚ) :=
    mul_pos (abs_pos.mpr (mem_filter.mp hm).2.2)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_filter.mp hm).2.1))
  have h := rat_weighted_cs T L (cap2Err n t) (fun m => |L m| * m) hp
  have hL : (∑ m ∈ T, L m ^ 2 / (|L m| * m)) = ∑ m ∈ T, |L m| / (m:ℚ) := by
    refine sum_congr rfl fun m hm => ?_
    have hv := (abs_pos.mpr (mem_filter.mp hm).2.2).ne'
    rw [← sq_abs (L m),sq,← div_div_eq_mul_div,mul_div_cancel_left₀ _ hv]
  rw [hL,red _ (by simp [cap2Err_zero]) (by intro m he; simp [he]),
    red _ (by simp) (by intro m he; simp [he]),
    red _ (by simp) (by intro m he; simp [he])] at h
  rw [cap2CoherentErr_eq_lcm_grouped,← erase_zero _ _ 1 (by simp [cap2Err_one])]
  exact h

/-- A second change of summation order. Each support column pays once,
with every activated divisor of the column retained in the same sum. -/
def rowCost (m b : ℕ) : ℚ :=
  (1 - ∑ d ∈ m.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℚ)*d else 0) /
    kernelG idQ m

theorem scaled_cost_sum (hs : QuadSupport D idQ) (b : ℕ) :
    scanWeight D (best D idQ) b * totalG D idQ = totalG D idQ - ∑ m ∈ D, rowCost m b := by
  have h (m : ℕ) (hm : m ∈ D) : D.filter (· ∣ m) = m.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun a => ⟨a.2,(support_pos hs hm).ne'⟩,fun a => ⟨hs.closed a.1 hm,a.1⟩⟩
  have hg := (totalG_pos hs).ne'
  unfold scanWeight
  simp only [best, sum_filter, mul_sum, ite_sum_zero, sum_mul]
  rw [sum_comm]
  conv_rhs => lhs; unfold totalG
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [rowCost, ← h m hm, sum_filter, sub_div, sub_sub_cancel, qsum]
  refine sum_congr rfl fun d _ => ?_
  rw [show idQ d = (d : ℚ) by rw [idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply]]
  split_ifs <;> simp
  field_simp

theorem rowCost_unit (b : ℕ) : rowCost 1 b = 0 := by simp [rowCost]

theorem rowCost_prime {p : ℕ} (hp : Nat.Prime p) (b : ℕ) :
    rowCost p b = if p ∣ b then (p : ℚ) / ↑(p-1) else 0 := by
  rw [rowCost,hp.divisors,kernelG_id_eq_totient,Nat.totient_prime hp]
  split <;> simp_all [hp.ne_one.symm,ArithmeticFunction.moebius_apply_prime hp]

theorem pair_divisors {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · intro hd
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd.1
    rcases hp.eq_one_or_self_of_dvd _ hi with rfl|rfl <;>
      rcases hq.eq_one_or_self_of_dvd _ hj with rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl) <;> simp [hp.ne_zero,hq.ne_zero]

theorem rowCost_two {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (b : ℕ) :
    rowCost (p*q) b =
      ((if p ∣ b then (p:ℚ) else 0) + (if q ∣ b then (q:ℚ) else 0) -
        (if p ∣ b ∧ q ∣ b then (p:ℚ)*q else 0)) / (↑(p-1) * ↑(q-1) : ℚ) := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hd : p*q ∣ b ↔ p ∣ b ∧ q ∣ b :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have h₁ := (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le).ne
  have h₂ := (show p < p*q by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos).ne
  have h₃ := (show q < p*q by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos).ne
  rw [rowCost,pair_divisors hp hq,kernelG_id_eq_totient,Nat.totient_mul hc,
    Nat.totient_prime hp,Nat.totient_prime hq,Nat.cast_mul]
  simp only [sum_insert, mem_insert, mem_singleton, hp.ne_one.symm,hq.ne_one.symm,hne,h₁,h₂,h₃,
    false_or, not_false_eq_true, sum_singleton,one_dvd, ite_true,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hp,ArithmeticFunction.moebius_apply_prime hq,
    ArithmeticFunction.moebius_apply_one, hd,Int.cast_mul,Int.cast_neg, Int.cast_one,
    Nat.cast_one, Nat.cast_mul]
  split_ifs <;> ring

/-- Once a column has both strikes its negative contribution consumes
at most half a unit per hit. This leaves room for two such columns. -/
theorem pair_cost_bounds {P : Finset ℕ} {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hne : p ≠ q) (hP : ∀ s ∈ P, Nat.Prime s ∧ 17 ≤ s) (b : ℕ) :
    -((P.filter (· ∣ b)).card : ℚ) / 2 ≤ rowCost (p*q) b ∧ rowCost (p*q) b ≤ 1/12 := by
  obtain ⟨h₁,hl⟩ := hP p hp
  obtain ⟨h₂,hr⟩ := hP q hq
  have ha : (17:ℚ) ≤ p := by exact_mod_cast hl
  have hc : (17:ℚ) ≤ q := by exact_mod_cast hr
  have he := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)
  have hd : (0:ℚ) < (p-1:ℚ)*(q-1:ℚ) := mul_pos (by linarith) (by linarith)
  have hu : (0:ℚ) ≤ ((P.filter (· ∣ b)).card : ℚ) := Nat.cast_nonneg _
  rw [rowCost_two h₁ h₂ hne,Nat.cast_sub h₁.pos,Nat.cast_sub h₂.pos,Nat.cast_one]
  by_cases h : p ∣ b ∧ q ∣ b
  · have hk : 2 ≤ (P.filter (· ∣ b)).card := by
      have hs : ({p,q} : Finset ℕ) ⊆ P.filter (· ∣ b) :=
        insert_subset (mem_filter.mpr ⟨hp,h.1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,h.2⟩))
      simpa [hne] using card_le_card hs
    have hk' : (2:ℚ) ≤ (P.filter (· ∣ b)).card := by exact_mod_cast hk
    rw [ite_eq_left h,ite_eq_left h.1,ite_eq_left h.2]
    refine ⟨le_trans (by linarith only [hk'] : _ ≤ (-1:ℚ)) ?_,?_⟩
    · rw [le_div_iff₀ hd]; linarith only
    · rw [div_le_iff₀ hd]; nlinarith only [ha,hc,he]
  · rw [ite_eq_right h]
    refine ⟨le_trans (by linarith only [hu] : _ ≤ (0:ℚ)) (div_nonneg ?_ hd.le),?_⟩
    · split_ifs <;> linarith only [ha,hc]
    · rw [div_le_iff₀ hd]
      split_ifs <;> first | exact (h ⟨by assumption,by assumption⟩).elim | nlinarith only [ha,hc,he]

theorem prime_cost_bounds {P : Finset ℕ} (hP : ∀ s ∈ P, Nat.Prime s ∧ 17 ≤ s) (b : ℕ) :
    let k := ((P.filter (· ∣ b)).card : ℚ)
    k ≤ ∑ p ∈ P, rowCost p b ∧ (∑ p ∈ P, rowCost p b) ≤ k * (17/16) := by
  have e : (∑ p ∈ P, rowCost p b) =
      ∑ p ∈ P.filter (· ∣ b), (p:ℚ) / ↑(p-1) := by
    rw [sum_filter]
    exact sum_congr rfl fun p hp => rowCost_prime (hP _ hp).1 b
  have step (p : ℕ) (hp : p ∈ P.filter (· ∣ b)) :
      1 ≤ (p:ℚ) / ↑(p-1) ∧ (p:ℚ) / ↑(p-1) ≤ 17/16 := by
    obtain ⟨h,hl⟩ := hP _ (mem_filter.mp hp).1
    have hh : (17:ℚ) ≤ p := by exact_mod_cast hl
    rw [Nat.cast_sub h.pos,Nat.cast_one,le_div_iff₀ (by linarith : (0:ℚ) < p-1),
      div_le_iff₀ (by linarith : (0:ℚ) < p-1)]
    constructor <;> linarith
  rw [e]
  constructor
  · simpa [nsmul_eq_mul] using sum_le_sum fun p hp => (step p hp).1
  · simpa [nsmul_eq_mul] using sum_le_sum fun p hp => (step p hp).2

theorem two_pair_columns {P H : Finset ℕ} (b : ℕ)
    (hP : ∀ s ∈ P, Nat.Prime s ∧ 17 ≤ s)
    (hH : ∀ m ∈ H, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ m = p*q)
    (hh : H.card ≤ 2) (hp : (P.filter (· ∣ b)).card ≤ 3) :
    let C := (∑ s ∈ P, rowCost s b) + ∑ m ∈ H, rowCost m b
    0 ≤ C ∧ C ≤ 3*(17/16)+2*(1/12) := by
  have ht : (H.card : ℚ) ≤ 2 := by exact_mod_cast hh
  have hk : ((P.filter (· ∣ b)).card : ℚ) ≤ 3 := by exact_mod_cast hp
  have ho : (0:ℚ) ≤ (P.filter (· ∣ b)).card := Nat.cast_nonneg _
  have step (m : ℕ) (hm : m ∈ H) :
      -((P.filter (· ∣ b)).card : ℚ) / 2 ≤ rowCost m b ∧ rowCost m b ≤ 1/12 := by
    obtain ⟨p,hl,q,hr,hne,rfl⟩ := hH m hm
    exact pair_cost_bounds hl hr hne hP b
  have hu := sum_le_sum fun m hm => (step m hm).2
  have hl := sum_le_sum fun m hm => (step m hm).1
  rw [sum_const,nsmul_eq_mul] at hu hl
  obtain ⟨ha,hc⟩ := prime_cost_bounds hP b
  dsimp only
  constructor
  · nlinarith only [ha,hl,mul_le_mul_of_nonneg_right ht ho]
  · linarith only [hu,hc,ht,hk]

end
end ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
