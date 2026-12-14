import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.GreedyConservationDualLP
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.ExtremisEvenGeodeOffDiagMajorant
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag

section

open Finset ArithmeticFunction ArithmeticFunction.Moebius
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {D A : Finset ℕ} {f : ArithmeticFunction ℚ} {w : ℕ → ℚ} {d m : ℕ}

def scanWeight (D : Finset ℕ) (w : ℕ → ℚ) (n : ℕ) :=
  ∑ d ∈ D.filter (· ∣ n), w d

theorem square_majorant (h1 : 1 ∈ D) (hw : w 1 = 1) (n : ℕ) :
    (if ∀ d ∈ D, d ≠ 1 → ¬d ∣ n then (1:ℚ) else 0) ≤ (scanWeight D w n)^2 := by
  split
  · rename_i h
    have eq : D.filter (· ∣ n) = {1} := by
      ext d
      rw [mem_filter,mem_singleton]
      exact ⟨fun ⟨hd,hdiv⟩ => by_contra fun hn => h d hd hn hdiv, by rintro rfl; exact ⟨h1,one_dvd _⟩⟩
    simp [scanWeight,eq,hw]
  · exact sq_nonneg _

def lcmForm (D : Finset ℕ) (w : ℕ → ℚ) (A : Finset ℕ) (n : ℕ → ℕ) :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((A.filter fun x => d.lcm e ∣ n x).card : ℚ)

theorem lcm_expansion (D : Finset ℕ) (w : ℕ → ℚ) (A : Finset ℕ) (n : ℕ → ℕ) :
    ∑ x ∈ A, (scanWeight D w (n x))^2 = lcmForm D w A n := by
  unfold scanWeight lcmForm
  simp only [sum_filter,sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have eq : (∑ x ∈ A, (if d ∣ n x then w d else 0)*(if e ∣ n x then w e else 0)) =
      ∑ x ∈ A.filter (fun x => d.lcm e ∣ n x), w d*w e := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  rw [eq,sum_const,nsmul_eq_mul,mul_comm]

theorem carrier_majorant (h1 : 1 ∈ D) (hw : w 1 = 1) (A : Finset ℕ) (n : ℕ → ℕ) :
    ((A.filter fun x => ∀ d ∈ D, d ≠ 1 → ¬d ∣ n x).card : ℚ) ≤ lcmForm D w A n := by
  rw [← lcm_expansion]
  have h := sum_le_sum (s := A) fun x _ => square_majorant h1 hw (n x)
  rw [← sum_filter] at h
  simpa using h

theorem right_product_majorant {E q : ℕ} {B : Finset ℕ} (ha : headBank E A) (hb : headBank E B)
    (h1 : 1 ∈ D) (hw : w 1 = 1) (supp : ∀ d ∈ D, d ≠ 1 → ∃ p ∈ B, p ∣ d) :
    (armRightCount (extremisCarrierV E) E q : ℚ) ≤
      lcmForm D w (candidates E q A) (rightProduct E q) := by
  refine le_trans ?_ (carrier_majorant h1 hw _ _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨hits_subset ha hx,?_⟩
  intro d hd hn dv
  obtain ⟨p,hp,hpd⟩ := supp d hd hn
  have hm : p ∈ strikes B (rightProduct E q x) := mem_filter.mpr ⟨hp,hpd.trans dv⟩
  rw [clear_on_hits hb hx] at hm
  exact notMem_empty _ hm

/-- Each late source may use its own support and normalized rational weights. -/
theorem lcm_covers_arms {E : ℕ} {B : Finset ℕ} (ha : headBank E A) (hb : headBank E B)
    (T : ℕ → Finset ℕ) (v : ℕ → ℕ → ℚ)
    (support : ∀ q ∈ extremisLateUnshieldedBank E, 1 ∈ T q ∧ v q 1 = 1 ∧
      ∀ d ∈ T q, d ≠ 1 → ∃ p ∈ B, p ∣ d) :
    coversArms E (fun q => lcmForm (T q) (v q) (candidates E q A) (rightProduct E q)) := by
  intro q hq
  obtain ⟨h1,hw,hs⟩ := support q hq
  exact right_product_majorant ha hb h1 hw hs

theorem lcm_zero_fiber (W n d e : ℕ) (hw : 0 < W) (hd : 0 < d) (he : 0 < e) :
    ∃ u : WaveShearQuotientWitness, u.A = W ∧ u.d = d.lcm e ∧ u.cardinal = n ∧
      (u.isZeroFiberHit ↔ d ∣ n ∧ e ∣ n) := by
  obtain ⟨u,ha,hb,hc,_⟩ := mkWaveShearQuotientWitness W hw _ (Nat.lcm_pos hd he) n
  exact ⟨u,ha,hb,hc,by rw [zeroFiberHit_iff_dvd,hb,hc,Nat.lcm_dvd_iff]⟩

def kernelG (f : ArithmeticFunction ℚ) : ArithmeticFunction ℚ := (↑μ : ArithmeticFunction ℚ) * f

theorem kernel_expansion (f : ArithmeticFunction ℚ) (n : ℕ) :
    kernelG f n = ∑ d ∈ n.divisors, (μ (n/d):ℚ) * f d := by
  rw [kernelG,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => (↑μ : ArithmeticFunction ℚ) a * f b)]
  simp only [intCoe_apply]

theorem kernel_sum (f : ArithmeticFunction ℚ) (n : ℕ) :
    (∑ d ∈ n.divisors, kernelG f d) = f n := by
  rw [← coe_zeta_mul_apply,kernelG,← mul_assoc,coe_zeta_mul_coe_moebius,one_mul]

theorem mu_sum (n : ℕ) : (∑ d ∈ n.divisors, (μ d:ℚ)) = if n = 1 then 1 else 0 := by
  simp only [← intCoe_apply,← coe_zeta_mul_apply,coe_zeta_mul_coe_moebius,
    ArithmeticFunction.one_apply]

structure QuadSupport (D : Finset ℕ) (f : ArithmeticFunction ℚ) : Prop where
  unit : 1 ∈ D
  closed : ∀ {d m : ℕ}, d ∣ m → m ∈ D → d ∈ D
  free : ∀ d ∈ D, Squarefree d
  mult : f.IsMultiplicative
  pos : ∀ n : ℕ, 0 < n → 0 < f n
  good : ∀ d ∈ D, 0 < kernelG f d

def totalG (D : Finset ℕ) (f : ArithmeticFunction ℚ) := ∑ d ∈ D, 1 / kernelG f d
def mainForm (D : Finset ℕ) (f : ArithmeticFunction ℚ) (w : ℕ → ℚ) :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e / f (d.lcm e)
def column (D : Finset ℕ) (f : ArithmeticFunction ℚ) (w : ℕ → ℚ) (r : ℕ) :=
  ∑ d ∈ D, if r ∣ d then w d / f d else 0
def best (D : Finset ℕ) (f : ArithmeticFunction ℚ) (d : ℕ) :=
  (μ d:ℚ) * (f d / totalG D f) * ∑ m ∈ D.filter (d ∣ ·), 1 / kernelG f m

theorem qsum (s : Finset ℕ) (u : ℕ → ℚ) (c : ℚ) :
    (∑ i ∈ s, u i)/c = ∑ i ∈ s, u i/c := by simp only [div_eq_mul_inv,sum_mul]

variable (h : QuadSupport D f)
include h

theorem support_pos (hd : d ∈ D) : 0 < d := Nat.pos_of_ne_zero (h.free d hd).ne_zero
theorem totalG_pos : 0 < totalG D f :=
  sum_pos (fun d hd => one_div_pos.mpr (h.good d hd)) ⟨1,h.unit⟩


theorem kernel_diagonal (w : ℕ → ℚ) :
    mainForm D f w = ∑ r ∈ D, kernelG f r * (column D f w r)^2 := by
  unfold mainForm column
  simp only [sq,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have h₁ := support_pos h hd
  have h₂ := support_pos h he
  have h₃ := (h.pos _ (Nat.lcm_pos h₁ h₂)).ne'
  have hdv : D.filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
    ext r
    rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun H => ⟨H.2,(Nat.gcd_pos_of_pos_left _ h₁).ne'⟩, fun H =>
      ⟨h.closed H.1.1 hd,H.1⟩⟩
  calc
    _ = (∑ r ∈ (d.gcd e).divisors, kernelG f r) * (w d/f d * (w e/f e)) := by
      rw [kernel_sum,h.mult.map_gcd h₃]
      have pd := (h.pos _ h₁).ne'
      have pe := (h.pos _ h₂).ne'
      field_simp
    _ = _ := by
      rw [← hdv,sum_mul,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e <;> simp [hrd,hre]

theorem interval_mu (hm : m ∈ D) (d : ℕ) :
    (∑ k ∈ D, if d ∣ k ∧ k ∣ m then (μ k:ℚ) else 0) =
      if d = m then (μ d:ℚ) else 0 := by
  by_cases hd : d ∣ m
  · have hp := support_pos h (h.closed hd hm)
    have hm' := support_pos h hm
    have hdiv := Nat.mul_div_cancel' hd
    have cop := Nat.coprime_of_squarefree_mul (show Squarefree (d*(m/d)) by rw [hdiv]; exact h.free m hm)
    have eq : m/d = 1 ↔ d = m := by
      constructor
      · intro e; simpa [e] using hdiv
      · rintro rfl; exact Nat.div_self hp
    rw [← sum_filter]
    calc
      _ = ∑ i ∈ (m/d).divisors, (μ d:ℚ) * (μ i:ℚ) := by
        symm
        refine sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
        · intro i hi
          have dv := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.mem_divisors.mp hi).1
          exact mem_filter.mpr ⟨h.closed dv hm,dvd_mul_right _ _,dv⟩
        · intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_left hp he
        · intro k hk
          obtain ⟨_,dk,km⟩ := mem_filter.mp hk
          refine ⟨k/d,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ?_,
            (Nat.div_pos (Nat.le_of_dvd hm' hd) hp).ne'⟩,Nat.mul_div_cancel' dk⟩
          rwa [Nat.mul_div_cancel' dk]
        · intro i hi
          rw [isMultiplicative_moebius.map_mul_of_coprime
            (cop.of_dvd_right (Nat.mem_divisors.mp hi).1),Int.cast_mul]
      _ = _ := by rw [← mul_sum,mu_sum]; simp [eq]
  · rw [ite_eq_right (show d ≠ m from fun he => hd (he ▸ dvd_refl d))]
    exact sum_eq_zero fun k _ => ite_eq_right (fun hk => hd (hk.1.trans hk.2))

theorem normalized_columns (hw : w 1 = 1) :
    (∑ r ∈ D, (μ r:ℚ) * column D f w r) = 1 := by
  unfold column
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ D, (if 1 = m then (μ 1:ℚ) else 0) * (w m/f m) := by
      refine sum_congr rfl fun m hm => ?_
      rw [← interval_mu h hm 1,sum_mul]
      exact sum_congr rfl fun r _ => by by_cases hr : r ∣ m <;> simp [hr]
    _ = 1 := by
      rw [sum_eq_single_of_mem 1 h.unit]
      · simp [hw,h.mult.1]
      · intro m _ hn; simp [Ne.symm hn]

theorem best_unit : best D f 1 = 1 := by
  have hg := (totalG_pos h).ne'
  have eq : D.filter (1 ∣ ·) = D := filter_true_of_mem (fun _ _ => one_dvd _)
  rw [best,eq]
  change (μ 1:ℚ) * (f 1 / totalG D f) * totalG D f = 1
  rw [h.mult.1,mul_assoc,div_mul_cancel₀ _ hg]
  simp

theorem best_column (hd : d ∈ D) :
    column D f (best D f) d = (μ d:ℚ) / totalG D f / kernelG f d := by
  have hg := (totalG_pos h).ne'
  calc
    _ = ∑ k ∈ D, ∑ m ∈ D, (if d ∣ k ∧ k ∣ m then (μ k:ℚ) else 0) /
        totalG D f / kernelG f m := by
      refine sum_congr rfl fun k hk => ?_
      have hp := (h.pos _ (support_pos h hk)).ne'
      rw [best,sum_filter,mul_sum,qsum]
      by_cases hdk : d ∣ k
      · rw [ite_eq_left hdk]
        refine sum_congr rfl fun m hm => ?_
        have hm' := (h.good _ hm).ne'
        by_cases hkm : k ∣ m <;> simp only [hdk,hkm,and_true,true_and,ite_true,ite_false,mul_zero,zero_div]
        field_simp
      · simp [hdk]
    _ = _ := by
      rw [sum_comm]
      rw [sum_eq_single_of_mem d hd]
      · rw [← qsum,← qsum,interval_mu h hd,ite_eq_left rfl]
      · intro m hm hn
        rw [← qsum,← qsum,interval_mu h hm,ite_eq_right (Ne.symm hn),zero_div,zero_div]


theorem complete_squares (hw : w 1 = 1) :
    mainForm D f w = 1 / totalG D f +
      ∑ d ∈ D, kernelG f d * (column D f w d - column D f (best D f) d)^2 := by
  have hg := (totalG_pos h).ne'
  have eq : (∑ d ∈ D, kernelG f d * (column D f w d - column D f (best D f) d)^2) =
      ∑ d ∈ D, (kernelG f d * (column D f w d)^2 -
        2/totalG D f * ((μ d:ℚ) * column D f w d) + (1/kernelG f d)/(totalG D f)^2) := by
    refine sum_congr rfl fun d hd => ?_
    have hp := (h.good d hd).ne'
    have hu : (μ d:ℚ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (h.free d hd)
    rw [best_column h hd]
    field_simp
    nlinarith only [hu]
  rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,normalized_columns h hw,
    ← qsum,← kernel_diagonal h]
  change _ = _ + (_ + totalG D f / _)
  field_simp
  ring

theorem main_minimum (hw : w 1 = 1) :
    mainForm D f (best D f) = 1 / totalG D f ∧ 1 / totalG D f ≤ mainForm D f w := by
  constructor
  · rw [complete_squares h (best_unit h)]
    simp
  · rw [complete_squares h hw]
    exact le_add_of_nonneg_right (sum_nonneg fun d hd => mul_nonneg (h.good _ hd).le (sq_nonneg _))

theorem recover_multiple (hd : d ∣ m) (hm : m ∈ D) {k : ℕ} (hk : k ∣ d) :
    d.lcm (m/k) = m := by
  have dv := hk.trans hd
  have cp := Nat.coprime_of_squarefree_mul
    (show Squarefree (k*(m/k)) by rw [Nat.mul_div_cancel' dv]; exact h.free _ hm)
  apply Nat.dvd_antisymm (Nat.lcm_dvd hd (Nat.div_dvd_of_dvd dv))
  have hs := cp.mul_dvd_of_dvd_of_dvd (hk.trans (Nat.dvd_lcm_left d (m/k)))
    (Nat.dvd_lcm_right d (m/k))
  rwa [Nat.mul_div_cancel' dv] at hs

theorem column_mass (hd : d ∈ D) :
    f d * (∑ m ∈ D.filter (d ∣ ·), 1 / kernelG f m) ≤ totalG D f := by
  let S := (D.filter (d ∣ ·)) ×ˢ d.divisors
  let j := fun z : ℕ × ℕ => z.1/z.2
  have prop {z : ℕ × ℕ} (hz : z ∈ S) : z.1 ∈ D ∧ z.2 ∣ d ∧ d ∣ z.1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact ⟨(mem_filter.mp hx).1,(Nat.mem_divisors.mp hy).1,(mem_filter.mp hx).2⟩
  have sub : S.image j ⊆ D := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hk,dm⟩ := prop hz
    exact h.closed (Nat.div_dvd_of_dvd (hk.trans dm)) hm
  have inj : Set.InjOn j S := by
    rintro ⟨m,k⟩ hz ⟨n,l⟩ hw he
    obtain ⟨hm,hk,dm⟩ := prop hz
    obtain ⟨hn,hl,dn⟩ := prop hw
    change m/k = n/l at he
    have em : m = n := (recover_multiple h dm hm hk).symm.trans
      ((congrArg (Nat.lcm d) he).trans (recover_multiple h dn hn hl))
    subst n
    have hp := (support_pos h hm).ne'
    exact Prod.ext rfl ((Nat.div_div_self (hk.trans dm) hp).symm.trans
      ((congrArg (m / ·) he).trans (Nat.div_div_self (hl.trans dn) hp)))
  calc
    _ = ∑ n ∈ S.image j, 1 / kernelG f n := by
      rw [sum_image inj, mul_sum]
      unfold S
      rw [sum_product]
      refine sum_congr rfl fun m hm => ?_
      rw [← kernel_sum f d,sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have dv := (Nat.mem_divisors.mp hk).1
      have dm := (mem_filter.mp hm).2
      have km := dv.trans dm
      have cp := Nat.coprime_of_squarefree_mul (show Squarefree (k*(m/k)) by
        rw [Nat.mul_div_cancel' km]; exact h.free _ (mem_filter.mp hm).1)
      have mul : (kernelG f).IsMultiplicative := isMultiplicative_moebius.intCast.mul h.mult
      have eq := mul.map_mul_of_coprime cp
      rw [Nat.mul_div_cancel' km] at eq
      have pg := (h.good _ (h.closed dv hd)).ne'
      change _ = 1 / kernelG f (m/k)
      rw [eq]
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ hx _ =>
      (one_div_pos.mpr (h.good _ hx)).le

theorem best_abs_le_one (hd : d ∈ D) : |best D f d| ≤ 1 := by
  have hg := totalG_pos h
  have hp := h.pos _ (support_pos h hd)
  have hu : |(μ d:ℚ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree (h.free d hd)
  have hs : 0 ≤ ∑ m ∈ D.filter (d ∣ ·), 1 / kernelG f m :=
    sum_nonneg fun m hm => (one_div_pos.mpr (h.good _ (mem_filter.mp hm).1)).le
  rw [best,abs_mul,abs_mul,hu,one_mul,abs_of_pos (div_pos hp hg),abs_of_nonneg hs,
    div_mul_eq_mul_div]
  exact (div_le_one hg).mpr (column_mass h hd)


omit h in
theorem quad_form_2d_upper_majorant_pure_rat (h1 : 1 ∈ D) (hw : w 1 = 1) (A : Finset ℕ) :
    (∀ n : ℕ, (if ∀ d ∈ D, d ≠ 1 → ¬d ∣ n then (1:ℚ) else 0) ≤
      (∑ d ∈ D.filter (· ∣ n), w d)^2) ∧
    ((A.filter fun n => ∀ d ∈ D, d ≠ 1 → ¬d ∣ n).card:ℚ) ≤
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*((A.filter fun n => d.lcm e ∣ n).card:ℚ) ∧
    (∀ f : ArithmeticFunction ℚ, QuadSupport D f →
      best D f 1 = 1 ∧ mainForm D f (best D f) = 1 / totalG D f ∧
      1 / totalG D f ≤ mainForm D f w ∧ ∀ d ∈ D, |best D f d| ≤ 1) := by
  exact ⟨square_majorant h1 hw,carrier_majorant h1 hw A id,
    fun _ hs => ⟨best_unit hs,(main_minimum hs hw).1,(main_minimum hs hw).2,
      fun _ hd => best_abs_le_one hs hd⟩⟩

end
end ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
