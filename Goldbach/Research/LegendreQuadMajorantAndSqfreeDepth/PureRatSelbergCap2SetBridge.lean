import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Topologies.CoordinateGridTopology
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth

open Park01Legendre942
open Finset FirstWave LegendreM7 LegendreCubeLPFGeode LegendreHeadCapAndAdaptiveGeode
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

def cap2SetSelbergSupport (n D_cut : ℕ) : Finset ℕ :=
  (Icc 1 D_cut).filter fun d =>
    (∏ p ∈ d.primeFactors, p) = d ∧
      ∀ p ∈ d.primeFactors, genPrimeAt n < p ∧ p ≤ scanY n 2

abbrev idQ : ArithmeticFunction ℚ := ArithmeticFunction.id

theorem kernelG_id_eq_totient (d : ℕ) : kernelG idQ d = (d.totient : ℚ) := by
  rcases d.eq_zero_or_pos with rfl|hd
  · simp
  have h (v : ℕ) (_ : 0 < v) : (∑ i ∈ v.divisors, (i.totient : ℚ)) = idQ v := by
    rw [idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply,← Nat.cast_sum,Nat.sum_totient]
  rw [kernelG,ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply]
  exact ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h d hd

theorem cap2Set_quadSupport (n D_cut : ℕ) (hD : 1 ≤ D_cut) :
    QuadSupport (cap2SetSelbergSupport n D_cut) idQ := by
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hD⟩,by simp,by simp⟩,?_,
    fun d hd => (mem_filter.mp hd).2.1 ▸ Nat.squarefree_prod_primeFactors d,
    ArithmeticFunction.isMultiplicative_id.natCast,?_,?_⟩
  · intro d m h hm
    obtain ⟨hi,hs,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hmsf : Squarefree m := hs ▸ Nat.squarefree_prod_primeFactors m
    have hdsf : Squarefree d := hmsf.squarefree_of_dvd h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hl,(Nat.le_of_dvd hl h).trans hu⟩,
      Nat.prod_primeFactors_of_squarefree hdsf,
      fun p hpd => hp p (Nat.primeFactors_mono h (Nat.ne_of_gt hl) hpd)⟩
  · intro v hv
    simpa [idQ] using (Nat.cast_pos (α := ℚ)).mpr hv
  · intro d hd
    rw [kernelG_id_eq_totient,Nat.cast_pos,Nat.totient_pos]
    exact (mem_Icc.mp (mem_filter.mp hd).1).1

abbrev cap2Rows (n t : ℕ) :=
  Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2)

def cap2Card (n t : ℕ) := (cap2Rows n t).card
def cap2DivCount (n t d : ℕ) := ((cap2Rows n t).filter fun v => d ∣ v.2.2).card
def cap2Err (n t d : ℕ) : ℚ := cap2DivCount n t d - (cap2Card n t : ℚ) / d

def cap2Form (n t : ℕ) (D : Finset ℕ) (w : ℕ → ℚ) :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * (cap2DivCount n t (d.lcm e) : ℚ)

open Topologies.CoordinateGridTopology
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

/-- The divisibility test in each entry of the quadratic form is a third
coordinate on the same upper-endpoint grid. This also handles d = 1. -/
theorem cap2_address_lift {n t a p b d : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ cap2Rows n t) :
    let U := (t+2)*genPrimorial n-1
    let g := toGridCoord a ha U
    b = g.t_wave / p ∧
      (d ∣ b ↔ U % (d * (p*a)) = g.r_slot + a * (g.t_wave % p)) := by
  obtain ⟨hai,hr⟩ := mem_sigma.mp hx
  obtain ⟨hpi,hm⟩ := mem_sigma.mp hr
  have hs := (mem_filter.mp hpi).1
  have hp := (trimmed_prime hs).pos
  have hay := (mem_Ioc.mp (mem_filter.mp hai).1).1
  have hpu := (mem_filter.mp hs).2.1
  have eq := (scan_unitB_single_digit (n := n) (t := t) (h := 2) (by norm_num) hay hpu).2
  rw [eq] at hm
  split at hm
  · have he := mem_singleton.mp hm
    dsimp only [toGridCoord] at he ⊢
    refine ⟨he,?_⟩
    rw [lifted_remainder_eq _ _ _ (Nat.mul_pos hp ha) hd,lifted_quotient_eq _ _ _ ha hp,
      lifted_remainder_eq _ _ _ ha hp,← he,add_eq_left,mul_eq_zero,
      or_iff_right (Nat.mul_pos hp ha).ne',Nat.dvd_iff_mod_eq_zero]
  · exact (notMem_empty _ hm).elim

theorem cap2_projection (n t : ℕ) (D : Finset ℕ) (w : ℕ → ℚ) :
    ∑ v ∈ cap2Rows n t, (scanWeight D w v.2.2)^2 = cap2Form n t D w := by
  have hs (b : ℕ) : (scanWeight D w b)^2 =
      ∑ d ∈ D, ∑ e ∈ D, if d.lcm e ∣ b then w d*w e else 0 := by
    have h := lcm_expansion D w {b} id
    simpa [lcmForm,filter_singleton,apply_ite, mul_ite] using h
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem shieldSpill_le_selberg_cap2set_lcmForm {n t D_cut : ℕ} (hn : 2 ≤ n)
    (ht : t ∈ freshGaps n 2) (hD : 1 ≤ D_cut) {w : ℕ → ℚ} (hw : w 1 = 1) :
    (spill4 n 2 t : ℚ) ≤ cap2Form n t (cap2SetSelbergSupport n D_cut) w := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hbase := scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ))
  have hb (p : ℕ) (hp : p.Prime) (dv : p ∣ genPrimorial n) : p ≤ scanY n 2 :=
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp |>.mp dv).trans hbase
  have wh : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have hi : (spill4 n 2 t : ℤ) = ∑ v ∈ cap2Rows n t, if v.2.2.Prime then (1:ℤ) else 0 :=
    spill_indicator_sum wh hl hb hc
  have hq : (spill4 n 2 t : ℚ) = ∑ v ∈ cap2Rows n t, if v.2.2.Prime then (1:ℚ) else 0 := by
    exact_mod_cast hi
  rw [hq,← cap2_projection]
  refine sum_le_sum ?_
  rintro ⟨a,⟨p,b⟩⟩ hx
  obtain ⟨hlb,hy,hc',hup⟩ := cap_bounds hc hx
  change (if b.Prime then (1:ℚ) else 0) ≤ _
  split
  · rename_i hp
    have hz := (mid_bank_zero_iff_prime hc' hlb hy hup).mpr hp
    have hclear : ∀ d ∈ cap2SetSelbergSupport n D_cut, d ≠ 1 → ¬d ∣ b := by
      intro d hd h1 hdv
      have he := ((Nat.dvd_prime hp).mp hdv).resolve_left h1
      subst d
      have hr := (mem_filter.mp hd).2.2 b (Nat.mem_primeFactors.mpr ⟨hp,dvd_rfl,hp.ne_zero⟩)
      have hit : 0 < midBankOmega (genPrimeAt n) (scanY n 2) b :=
        by
          unfold midBankOmega bankOmega
          apply card_pos.mpr
          exact ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hr,hp⟩,dvd_rfl⟩⟩
      exact hit.ne' hz
    simpa only [ite_eq_left hclear] using square_majorant (cap2Set_quadSupport n D_cut hD).unit hw b
  · exact sq_nonneg _


def cap2CoherentErr (n t : ℕ) (D : Finset ℕ) :=
  ∑ d ∈ D, ∑ e ∈ D, best D idQ d * best D idQ e * cap2Err n t (d.lcm e)

def cap2WeightedTri (n t : ℕ) (D : Finset ℕ) :=
  ∑ d ∈ D, ∑ e ∈ D, |best D idQ d * best D idQ e * cap2Err n t (d.lcm e)|

theorem selberg_cap2set_main_plus_err_decomp (n t : ℕ) {D : Finset ℕ} (hs : QuadSupport D idQ) :
    cap2Form n t D (best D idQ) = (cap2Card n t : ℚ) / totalG D idQ + cap2CoherentErr n t D := by
  rw [← mul_one_div,← (main_minimum hs (best_unit hs)).1]
  unfold cap2Form mainForm cap2CoherentErr
  simp only [mul_sum,← sum_add_distrib,idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  unfold cap2Err
  ring

theorem cap2_weighted_tri_bounds (n t : ℕ) {D : Finset ℕ} (hs : QuadSupport D idQ) :
    |cap2CoherentErr n t D| ≤ cap2WeightedTri n t D ∧
    cap2WeightedTri n t D ≤ ∑ d ∈ D, ∑ e ∈ D, |cap2Err n t (d.lcm e)| := by
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  · refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
    rw [abs_mul,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (best_abs_le_one hs hd)).trans (best_abs_le_one hs he)

theorem selberg_cap2set_tri_bound {n t D_cut : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (hD : 1 ≤ D_cut) :
    let D := cap2SetSelbergSupport n D_cut
    (spill4 n 2 t : ℚ) ≤ (cap2Card n t : ℚ) / totalG D idQ +
      ∑ d ∈ D, ∑ e ∈ D, |cap2Err n t (d.lcm e)| := by
  have hs := cap2Set_quadSupport n D_cut hD
  have h := shieldSpill_le_selberg_cap2set_lcmForm hn ht hD (best_unit hs)
  rw [selberg_cap2set_main_plus_err_decomp n t hs] at h
  obtain ⟨h₁,h₂⟩ := cap2_weighted_tri_bounds n t hs
  exact h.trans (add_le_add_right ((le_abs_self _).trans (h₁.trans h₂)) _)

/-- The only strict comparison required. The support can vary along a stage. -/
def Cap2TroughBudget (n : ℕ) : Prop :=
  ∀ t ∈ freshGaps n 2, marginTrough (freshGaps n 2)
    (fun i => blockPure (genPrimorial n) i 2) (spill4 n 2) t →
    ∃ D_cut : ℕ, 1 ≤ D_cut ∧
      let D := cap2SetSelbergSupport n D_cut
      (cap2Card n t : ℚ) / totalG D idQ + cap2CoherentErr n t D <
        (blockPure (genPrimorial n) t 2 : ℚ)

theorem selberg_adaptive_shield_pass_receiver (n : ℕ) (hn : 2 ≤ n)
    (budget : Cap2TroughBudget n) : ShieldPass n 2 := by
  apply adaptive_even_geode_shield_pass_receiver depthSchedule n hn
  apply (depthSchedule_cap_iff n hn).mpr
  intro t ht hm
  obtain ⟨D,hD,hlt⟩ := budget t ht hm
  have hs := cap2Set_quadSupport n D hD
  have h := shieldSpill_le_selberg_cap2set_lcmForm hn ht hD (best_unit hs)
  rw [selberg_cap2set_main_plus_err_decomp n t hs] at h
  exact Nat.cast_lt.mp (lt_of_le_of_lt h hlt)

theorem legendre_v347b_selberg_relay_capstone (budget : ∀ n : ℕ, 3 ≤ n → Cap2TroughBudget n) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N :=
  shield_uniform_relay fun n hn =>
    selberg_adaptive_shield_pass_receiver n (le_trans (by norm_num) hn) (budget n hn)


/-- A finite multiplicative box, including the unit. No infinite sum is needed. -/
def factorBox (A : Finset ℕ) (D : ℕ) :=
  (Icc 1 D).filter fun m => m.primeFactors ⊆ A

def hMass (S : Finset ℕ) := ∑ m ∈ S, (1:ℚ) / m

theorem mass_mapped_div {T A : Finset ℕ} {D d : ℕ}
    (ht : T ⊆ factorBox A D) (dv : ∀ m ∈ T, d ∣ m) :
    hMass T ≤ hMass (factorBox A D) / d := by
  unfold hMass
  rw [qsum]
  apply sum_le_sum_of_injOn (fun m => m / d)
  · intro i hi j hj he
    exact (Nat.div_mul_cancel (dv i hi)).symm.trans
      ((congrArg (· * d) he).trans (Nat.div_mul_cancel (dv j hj)))
  · intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hi,hs⟩ := mem_filter.mp (ht hm)
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hv := dv m hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hv) (Nat.pos_of_dvd_of_pos hv hl),
      (Nat.div_le_self m d).trans hu⟩,(Nat.primeFactors_mono (Nat.div_dvd_of_dvd hv) (Nat.ne_of_gt hl)).trans hs⟩
  · intro m hm
    rw [div_div,← Nat.cast_mul,Nat.div_mul_cancel (dv m hm)]
  · intros
    positivity

theorem mass_box (A : Finset ℕ) (D : ℕ) (hp : ∀ p ∈ A, Nat.Prime p) :
    hMass (factorBox A D) * (∏ p ∈ A, ((p-1:ℕ) : ℚ)) ≤ ∏ p ∈ A, (p:ℚ) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,mul_one]
    have h : factorBox ∅ D ⊆ {1} := by
      intro m hm
      obtain ⟨hi,hs⟩ := mem_filter.mp hm
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp (subset_empty.mp hs)).resolve_left
        (Nat.ne_of_gt (mem_Icc.mp hi).1))
    exact (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1:ℚ)/m) h
      (by intros; positivity)).trans (by simp)
  | @insert p A ha ih =>
    have hprime := hp p (mem_insert_self ..)
    have hpq : 0 < (p:ℚ) := Nat.cast_pos.mpr hprime.pos
    have hprev := ih (fun _ h => hp _ (mem_insert_of_mem h))
    let T := factorBox (insert p A) D
    have pos := mass_mapped_div (T := T.filter (p ∣ ·)) (A := insert p A) (D := D)
      (d := p) (filter_subset _ _) fun _ h => (mem_filter.mp h).2
    have rest : T.filter (fun m => ¬p ∣ m) ⊆ factorBox A D := by
      intro m hm
      obtain ⟨ht,hn⟩ := mem_filter.mp hm
      obtain ⟨hi,hs⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨hi,fun w hw => (mem_insert.mp (hs hw)).resolve_left ?_⟩
      rintro rfl
      exact hn (Nat.dvd_of_mem_primeFactors hw)
    have neg : hMass (T.filter fun m => ¬p ∣ m) ≤ hMass (factorBox A D) :=
      sum_le_sum_of_subset_of_nonneg rest (by intros; positivity)
    have split : hMass (T.filter (p ∣ ·)) + hMass (T.filter fun m => ¬p ∣ m) = hMass T :=
      sum_filter_add_sum_filter_not T (p ∣ ·) _
    have rem : hMass T * ((p-1:ℕ):ℚ) ≤ (p:ℚ) * hMass (factorBox A D) := by
      rw [Nat.cast_sub hprime.pos,Nat.cast_one]
      change _ ≤ hMass T / (p:ℚ) at pos
      linarith only [(le_div_iff₀ hpq).mp pos,congrArg (· * (p:ℚ)) split,
        mul_le_mul_of_nonneg_right neg hpq.le]
    rw [prod_insert ha,prod_insert ha,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right rem (prod_nonneg (by intros; positivity))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprev hpq.le)

def primeRad (m : ℕ) := ∏ p ∈ m.primeFactors, p

theorem rad_support_eq (m : ℕ) : (primeRad m).primeFactors = m.primeFactors :=
  Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors h)

theorem selberg_totalG_ge_coprime_harmonic_sum (n D_cut : ℕ) (hh : D_cut ≤ scanY n 2) :
    (∑ m ∈ (Icc 1 D_cut).filter (fun m => m.Coprime (genPrimorial n)), (1:ℚ) / m) ≤
      totalG (cap2SetSelbergSupport n D_cut) idQ := by
  let T := (Icc 1 D_cut).filter (fun m => m.Coprime (genPrimorial n))
  have hm (m : ℕ) (h : m ∈ T) : primeRad m ∈ cap2SetSelbergSupport n D_cut := by
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have dv := Nat.prod_primeFactors_dvd m
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv hl,(Nat.le_of_dvd hl dv).trans hu⟩,
      by rw [rad_support_eq]; rfl, fun p hpm => ?_⟩
    rw [rad_support_eq] at hpm
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hd := Nat.dvd_of_mem_primeFactors hpm
    exact ⟨(genPrimeAt_and_genPrimorial_spec n).2.2.2.2.1.trans_le (next_prime_floor hc hp hd),
      (Nat.le_of_dvd hl hd).trans (hu.trans hh)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro d hd
  have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  let S := T.filter (fun m => primeRad m = d)
  have hs : S ⊆ factorBox d.primeFactors D_cut := by
    intro m h
    obtain ⟨ht,rfl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(rad_support_eq m).symm.subset⟩
  have dv (m : ℕ) (h : m ∈ S) : d ∣ m := (mem_filter.mp h).2 ▸ Nat.prod_primeFactors_dvd m
  refine (mass_mapped_div hs dv).trans ?_
  have hf : Squarefree d := (mem_filter.mp hd).2.1 ▸ Nat.squarefree_prod_primeFactors d
  have he := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hf,mul_comm d.totient] at he
  have heq := Nat.eq_of_mul_eq_mul_left hdpos he
  have hm' := mass_box d.primeFactors D_cut fun _ h => Nat.prime_of_mem_primeFactors h
  rw [← Nat.cast_prod,← Nat.cast_prod,← heq,Nat.prod_primeFactors_of_squarefree hf] at hm'
  rw [kernelG_id_eq_totient,div_le_div_iff₀ (Nat.cast_pos.mpr hdpos)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hdpos)),one_mul]
  exact hm'

end
end ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth
