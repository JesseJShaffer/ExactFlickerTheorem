import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.ExtremisEvenGeodeOffDiagMajorant
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.limits.PrimeToPrimeComplementRelationships
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open Finset GoldbachO1GreedyDualOffDiag V331 GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
open ExactSpecies.RSC_canonicalDefinitions
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
open LegendreTail98LargeLcmAndBlockPure (cap2LcmImage lcm_fiber_sum)
noncomputable section

variable {E q r x y p : ℕ} {A D : Finset ℕ} {f : ArithmeticFunction ℚ}

def extremisPrimeBlock (E : ℕ) :=
  (Ico 7 (extremisP0 E ^ 2)).filter fun x => bilatHeadRough (icbrtNat E) x

def primeBlockA (E : ℕ) (A : Finset ℕ) :=
  (extremisPrimeBlock E).filter fun x => 2 ≤ E-x ∧ strikes A (E-x) = ∅

def primeArmCandidates (E q : ℕ) (A : Finset ℕ) :=
  armRightHits (primeBlockA E A) E q

def pairSlice (E : ℕ) (A : Finset ℕ) (q : ℕ) := (primeArmCandidates E q A).offDiag

def globalPairCand (E : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (extremisLateUnshieldedBank E).biUnion fun q => (pairSlice E A q).image (Prod.mk q)

theorem mem_global {v : ℕ × ℕ} : (q,v) ∈ globalPairCand E A ↔
    q ∈ extremisLateUnshieldedBank E ∧ v ∈ pairSlice E A q := by
  simp [globalPairCand, Prod.mk.injEq, and_left_comm]

theorem arm_data (hx : x ∈ primeArmCandidates E q A) :
    x < extremisP0 E ^ 2 ∧ x < E ∧ q ∣ E-x ∧ IsPurePk 1 x := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hb,hl,_⟩ := mem_filter.mp ha
  obtain ⟨hi,hc⟩ := mem_filter.mp hb
  obtain ⟨lo,hu⟩ := mem_Ico.mp hi
  have hp := (extremis_lower_prime_and_Lcd_eq_zero E).1 x (by linarith) hu hc
  exact ⟨hu,Nat.lt_of_sub_pos (by linarith),hd,indexed_singleton hp⟩

/-- Both late primes would divide the same nonzero gap strictly below the first pair birth. -/
theorem pairCand_unique_q_fiber (h : (q,x,y) ∈ globalPairCand E A)
    (k : (r,x,y) ∈ globalPairCand E A) : q = r := by
  obtain ⟨hq,hs⟩ := mem_global.mp h
  obtain ⟨hr,ht⟩ := mem_global.mp k
  obtain ⟨xq,yq,hn⟩ := mem_offDiag.mp hs
  obtain ⟨xr,yr,_⟩ := mem_offDiag.mp ht
  obtain ⟨l,a,d,_⟩ := arm_data xq
  obtain ⟨u,b,e,_⟩ := arm_data yq
  obtain ⟨pq,_,sq1,_⟩ := late_prime_bounds hq
  obtain ⟨pr,_,sr,_⟩ := late_prime_bounds hr
  by_contra ne
  have cp := (Nat.coprime_primes pq pr).mpr ne
  have dx := cp.mul_dvd_of_dvd_of_dvd d (arm_data xr).2.2.1
  have dy := cp.mul_dvd_of_dvd_of_dvd e (arm_data yr).2.2.1
  have hle : extremisP0 E ^ 2 ≤ q*r := by rw [sq]; exact Nat.mul_le_mul sq1 sr
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · have := Nat.le_of_dvd (show 0 < (E-x)-(E-y) by exact Nat.sub_pos_of_lt (Nat.sub_lt_sub_left a hlt)) (Nat.dvd_sub dx dy)
    have hu : (E-x)-(E-y) ≤ y := Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_sub_of_le (show y ≤ E from b.le)]; exact Nat.sub_le _ _)
    exact u.not_ge (hle.trans (this.trans hu))
  · have := Nat.le_of_dvd (show 0 < (E-y)-(E-x) by exact Nat.sub_pos_of_lt (Nat.sub_lt_sub_left b hlt)) (Nat.dvd_sub dy dx)
    have hu : (E-y)-(E-x) ≤ x := Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_sub_of_le (show x ≤ E from a.le)]; exact Nat.sub_le _ _)
    exact l.not_ge (hle.trans (this.trans hu))

theorem pair_sum (E : ℕ) (A : Finset ℕ) (F : ℕ × ℕ × ℕ → ℚ) :
    ∑ v ∈ globalPairCand E A, F v =
    ∑ q ∈ extremisLateUnshieldedBank E, ∑ v ∈ pairSlice E A q, F (q,v) := by
  unfold globalPairCand
  rw [sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
  intro a _ b _ hn
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  obtain ⟨w,_,h⟩ := mem_image.mp hw
  exact hn (Prod.mk.inj h).1.symm

structure OddSupport (D : Finset ℕ) : Prop where
  unit : 1 ∈ D
  closed : ∀ {a b : ℕ}, a ∣ b → b ∈ D → a ∈ D
  free : ∀ d ∈ D, Squarefree d
  odd : ∀ d ∈ D, ∀ p ∈ d.primeFactors, 3 ≤ p

structure PairPlan (E : ℕ) (A D : Finset ℕ) : Prop extends OddSupport D where
  head : headBank E A
  cut : ∀ d ∈ D, ∀ p ∈ d.primeFactors, p ≤ icbrtNat E

def sourceProduct (g : ℕ → ℚ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, g p, by simp⟩

theorem source_mult (g : ℕ → ℚ) : (sourceProduct g).IsMultiplicative := by
  have read (n : ℕ) : sourceProduct g n = if n = 0 then 0 else ∏ p ∈ n.primeFactors, g p := rfl
  refine ⟨by simp [read],?_⟩
  intro m n h
  by_cases a : m = 0
  · simp [a]
  by_cases b : n = 0
  · simp [b]
  simp only [read,ite_eq_right a,ite_eq_right b,ite_eq_right (mul_ne_zero a b),Nat.primeFactors_mul a b,
    prod_union h.disjoint_primeFactors]

theorem source_prime (g : ℕ → ℚ) (hp : p.Prime) : sourceProduct g p = g p := by
  change (if p = 0 then (0:ℚ) else ∏ s ∈ p.primeFactors, g s) = _
  simp [hp.ne_zero,hp.primeFactors]

theorem source_kernel (g : ℕ → ℚ) (hp : p.Prime) : kernelG (sourceProduct g) p = g p - 1 := by
  have h := kernel_sum (sourceProduct g) p
  rw [hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,source_prime g hp] at h
  have one : kernelG (sourceProduct g) 1 = 1 :=
    (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (source_mult g)).map_one
  rw [one] at h
  linarith

theorem source_quad (H : OddSupport D) (g : ℕ → ℚ)
    (hg : ∀ p : ℕ, 2 ≤ p → 0 < g p) (hh : ∀ p : ℕ, 3 ≤ p → 1 < g p) :
    QuadSupport D (sourceProduct g) := by
  refine ⟨H.unit,H.closed,H.free,source_mult g,?_,?_⟩
  · intro n hn
    change 0 < if n = 0 then (0:ℚ) else ∏ p ∈ n.primeFactors, g p
    rw [ite_eq_right hn.ne']
    exact prod_pos fun p hp => hg _ (Nat.prime_of_mem_primeFactors hp).two_le
  · intro d hd
    have hm : (kernelG (sourceProduct g)).IsMultiplicative :=
      ArithmeticFunction.isMultiplicative_moebius.intCast.mul (source_mult g)
    rw [← hm.prod_primeFactors (H.free d hd)]
    exact prod_pos fun p hp => by
      rw [source_kernel g (Nat.prime_of_mem_primeFactors hp)]
      exact sub_pos.mpr (hh _ (H.odd d hd p hp))

def pairDensity2P := sourceProduct fun p => ((p:ℚ)-1)^2 / (2*p-3)

theorem density_kernel (hp : p.Prime) : kernelG pairDensity2P p = ((p:ℚ)-2)^2/(2*p-3) := by
  have hl : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  rw [pairDensity2P,source_kernel _ hp]
  have hn : (0:ℚ) < 2*p-3 := by linarith
  rw [eq_div_iff hn.ne',sub_mul,div_mul_cancel₀ _ hn.ne']
  ring

theorem pairDensity2P_quadSupport (H : OddSupport D) : QuadSupport D pairDensity2P := by
  apply source_quad H
  · intro p hp
    have : (2:ℚ) ≤ p := by exact_mod_cast hp
    exact div_pos (pow_pos (by linarith) _) (by linarith)
  · intro p hp
    have : (3:ℚ) ≤ p := by exact_mod_cast hp
    rw [lt_div_iff₀ (by linarith : (0:ℚ) < 2*p-3)]
    nlinarith

def globalLcmImage := cap2LcmImage

def pairLambda2 (D : Finset ℕ) (f : ArithmeticFunction ℚ) (m : ℕ) : ℚ :=
  ∑ p ∈ (D ×ˢ D).filter (fun p => p.1.lcm p.2 = m), best D f p.1 * best D f p.2

theorem pairLambda_group (D : Finset ℕ) (f : ArithmeticFunction ℚ) (F : ℕ → ℚ) :
    (∑ m ∈ globalLcmImage D, pairLambda2 D f m * F m) =
      ∑ d ∈ D, ∑ e ∈ D, best D f d * best D f e * F (d.lcm e) := by
  refine Eq.trans ?_ (lcm_fiber_sum D
    (fun p => best D f p.1 * best D f p.2 * F (p.1.lcm p.2)))
  refine sum_congr rfl fun m _ => ?_
  rw [pairLambda2, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem pairLambda2_one_eq_one {D : Finset ℕ} (hs : QuadSupport D f) :
    pairLambda2 D f 1 = 1 := by
  have h : (D ×ˢ D).filter (fun p => p.1.lcm p.2 = 1) = {(1,1)} := by
    ext ⟨d,e⟩
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      change d.lcm e = 1 at h
      have h₁ := Nat.dvd_lcm_left d e
      have h₂ := Nat.dvd_lcm_right d e
      rw [h] at h₁ h₂
      exact Prod.ext (Nat.eq_one_of_dvd_one h₁) (Nat.eq_one_of_dvd_one h₂)
    · rintro he
      rw [he]
      simp [hs.unit]
  rw [pairLambda2,h,sum_singleton]
  simp [best_unit hs]

theorem lcm_prime_pairs {D : Finset ℕ} (hs : QuadSupport D f)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    (D ×ˢ D).filter (fun v => v.1.lcm v.2 = p) = {(1,p),(p,1),(p,p)} := by
  ext ⟨d,e⟩
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    have h₁ := Nat.dvd_lcm_left d e
    have h₂ := Nat.dvd_lcm_right d e
    rw [h] at h₁ h₂
    rcases (Nat.dvd_prime hp).mp h₁ with rfl|rfl <;>
      rcases (Nat.dvd_prime hp).mp h₂ with rfl|rfl <;> simp_all [hp.ne_one.symm]
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hs.unit,hD]

theorem pairLambda2_prime {D : Finset ℕ} (hs : QuadSupport D f)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    pairLambda2 D f p = 2 * best D f p + (best D f p)^2 := by
  rw [pairLambda2,lcm_prime_pairs hs hp hD]
  simp [hp.ne_one,hp.ne_one.symm,best_unit hs]
  ring

theorem pairLambda2_main_conservation {D : Finset ℕ} (hs : QuadSupport D f) :
    ∑ m ∈ globalLcmImage D, pairLambda2 D f m / f m = 1 / totalG D f := by
  have h := pairLambda_group D f (fun m => 1 / f m)
  simp only [mul_one_div] at h
  rw [h]
  exact (main_minimum hs (best_unit hs)).1

theorem best_at_prime_neg {D : Finset ℕ} (hs : QuadSupport D f)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) : best D f p < 0 := by
  rw [best,ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,neg_one_mul]
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (hs.pos p hp.pos) (totalG_pos hs)))
  refine sum_pos' (fun m hm => (one_div_pos.mpr (hs.good m (mem_filter.mp hm).1)).le) ?_
  exact ⟨p,mem_filter.mpr ⟨hD,dvd_refl _⟩,one_div_pos.mpr (hs.good p hD)⟩

def fiberTriangle (D : Finset ℕ) (f : ArithmeticFunction ℚ) (err : ℚ) (m : ℕ) : ℚ :=
  ∑ v ∈ (D ×ˢ D).filter (fun v => v.1.lcm v.2 = m),
    |best D f v.1 * best D f v.2 * err|

/-- At every prime the diagonal pays back precisely twice its absolute charge. -/
theorem pairLambda2_prime_collision_credit (err : ℚ) {D : Finset ℕ} (hs : QuadSupport D f)
    {p : ℕ} (hp : p.Prime) (hD : p ∈ D) :
    fiberTriangle D f err p = |pairLambda2 D f p * err| +
      2 * (best D f p)^2 * |err| := by
  have hn := best_at_prime_neg hs hp hD
  have hl := (abs_le.mp (best_abs_le_one hs hD)).1
  have hw : 2 * best D f p + (best D f p)^2 ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn.le
      (show 0 ≤ 2 + best D f p by linarith only [hl])]
  rw [fiberTriangle,lcm_prime_pairs hs hp hD, pairLambda2_prime hs hp hD]
  simp [hp.ne_one,hp.ne_one.symm,best_unit hs,abs_mul,abs_of_neg hn,abs_of_nonpos hw]
  ring

def strikeE (m b : ℕ) : ℚ := if m ∣ b then 1 else 0

theorem centered_read (hs : QuadSupport D f) (b : ℕ) :
    (scanWeight D (best D f) b)^2 - 1 / totalG D f =
    ∑ m ∈ globalLcmImage D, pairLambda2 D f m * (strikeE m b - 1 / f m) := by
  simp only [mul_sub,sum_sub_distrib,mul_one_div,pairLambda2_main_conservation hs]
  rw [pairLambda_group]
  have he := lcm_expansion D (best D f) {b} id
  exact congrArg (· - 1 / totalG D f) (by
    simpa [strikeE,lcmForm,filter_singleton,apply_ite,mul_ite] using he)

def globalN2 (E : ℕ) (A : Finset ℕ) : ℚ := ∑ v ∈ globalPairCand E A, (v.1:ℚ)
def globalPairCohErr (E : ℕ) (A D : Finset ℕ) :=
  ∑ v ∈ globalPairCand E A, (v.1:ℚ) *
    ((scanWeight D (best D pairDensity2P) ((E-v.2.1)*(E-v.2.2)))^2 - 1 / totalG D pairDensity2P)
def globalPairErr (E : ℕ) (A : Finset ℕ) (m : ℕ) :=
  ∑ v ∈ globalPairCand E A, (v.1:ℚ) *
    (strikeE m ((E-v.2.1)*(E-v.2.2)) - 1 / pairDensity2P m)
def globalPairGroupedTri (E : ℕ) (A D : Finset ℕ) :=
  ∑ m ∈ globalLcmImage D, |pairLambda2 D pairDensity2P m * globalPairErr E A m|

theorem globalPairCohErr_eq_lcm_grouped (E : ℕ) (A : Finset ℕ) (H : OddSupport D) :
    globalPairCohErr E A D =
    ∑ m ∈ globalLcmImage D, pairLambda2 D pairDensity2P m * globalPairErr E A m := by
  simp only [globalPairCohErr,centered_read (pairDensity2P_quadSupport H),globalPairErr,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def denom (E : ℕ) := ((extremisCarrierV E).card:ℚ)^2

theorem pairZero_signed (h : PairPlan E A D) :
    pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤
    (globalN2 E A / totalG D pairDensity2P + globalPairCohErr E A D) / denom E := by
  have hs := pairDensity2P_quadSupport h.toOddSupport
  have sub {q : ℕ} (x : ℕ) (hx : x ∈ armRightHits (extremisCarrierV E) E q) :
      x ∈ primeArmCandidates E q A := by
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨hi,hu,hl,hr⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hl⟩,hu,eq_empty_of_forall_notMem ?_⟩,hq⟩
    intro p hp
    obtain ⟨ha,hd⟩ := mem_filter.mp hp
    exact (bilatHeadRough_iff _ _).mp hr p (h.head p ha).1 (h.head p ha).2 hd
  unfold pairZero globalN2 globalPairCohErr
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_eq_mul_inv,sum_mul,← sum_add_distrib,pair_sum]
  refine sum_le_sum fun q _ => ?_
  let S := (armRightHits (extremisCarrierV E) E q).offDiag
  have hi : S ⊆ pairSlice E A q := fun v hv => by
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hv
    exact mem_offDiag.mpr ⟨sub _ ha,sub _ hb,hn⟩
  dsimp only
  simp only [mul_sub,one_div,add_sub_cancel]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => sq_nonneg _)
  have ones : (S.card:ℚ) = ∑ _ ∈ S, (1:ℚ) := by simp
  rw [ones]
  refine sum_le_sum fun v hv => ?_
  have clear : ∀ d ∈ D, d ≠ 1 → ¬d ∣ (E-v.1)*(E-v.2) := by
    intro d hd hn hdv
    have hp := Nat.minFac_prime hn
    have hc := h.cut d hd _ (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd d,(h.free d hd).ne_zero⟩)
    have no (x : ℕ) (hx : x ∈ armRightHits (extremisCarrierV E) E q) :=
      (bilatHeadRough_iff _ _).mp (mem_filter.mp (mem_filter.mp hx).1).2.2.2 _ hp hc
    exact (hp.dvd_mul.mp ((Nat.minFac_dvd d).trans hdv)).elim
      (no _ (mem_offDiag.mp hv).1) (no _ (mem_offDiag.mp hv).2.1)
  simpa only [ite_eq_left clear] using square_majorant hs.unit (best_unit hs) ((E-v.1)*(E-v.2))

theorem global_pairZero_le_main_add_groupedTri (h : PairPlan E A D) :
    pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤
    (globalN2 E A / totalG D pairDensity2P + globalPairGroupedTri E A D) / denom E := by
  refine (pairZero_signed h).trans (div_le_div_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _))
  rw [globalPairCohErr_eq_lcm_grouped E A h.toOddSupport]
  exact (le_abs_self _).trans (abs_sum_le_sum_abs _ _)

theorem binary_after_grouped (H : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M →
    let E := 2*M
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    2 < S.card ∧ ∃ (A D : Finset ℕ) (L : ℚ), PairPlan E A D ∧ linearZero S E Q ≤ L ∧
      pronicHarmonicUpper Q *
        (L + (globalN2 E A / totalG D pairDensity2P + globalPairGroupedTri E A D) / denom E) <
        (1-(2:ℚ)/S.card)^2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_alpha0_after_prefix
  intro M hm hr
  obtain ⟨hs,A,D,L,h,hl,hc⟩ := H M hm hr
  exact ⟨hs,L,_,hl,global_pairZero_le_main_add_groupedTri h,hc⟩

end
end ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
