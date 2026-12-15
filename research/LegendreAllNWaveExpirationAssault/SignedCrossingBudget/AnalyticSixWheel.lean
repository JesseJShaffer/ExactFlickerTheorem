import AnalyticSignedHead
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

variable {b d k : ℕ}

/-- Retain the two unit lanes and sum the two omitted power towers in full. -/
def sixPrefix (b : ℕ) := (Icc 1 b).filter fun d => ¬2 ∣ d ∧ ¬3 ∣ d

theorem six_wheel_gain (hb : 3 ≤ b) :
    3*(∑ d ∈ sixPrefix b, 1/(d:ℝ)) ≤ headGain b := by
  let A := ((pulseBank b).erase 2).erase 3
  have h2 : 2 ∈ pulseBank b :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by linarith⟩,Nat.prime_two⟩
  have h3 : 3 ∈ (pulseBank b).erase 2 :=
    mem_erase.mpr ⟨by norm_num,mem_filter.mpr ⟨mem_Icc.mpr ⟨by norm_num,hb⟩,Nat.prime_three⟩⟩
  have hi : ∀ d ∈ sixPrefix b, d.primeFactors ∈ A.powerset := by
    intro d hd
    obtain ⟨hi,h2,h3⟩ := mem_filter.mp hd
    refine mem_powerset.mpr fun p hp => ?_
    have hh := Nat.dvd_of_mem_primeFactors hp
    have ha := Nat.prime_of_mem_primeFactors hp
    exact mem_erase.mpr ⟨fun e => h3 (e ▸ hh), mem_erase.mpr ⟨fun e => h2 (e ▸ hh),
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.two_le,
        (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hi).2⟩,ha⟩⟩⟩
  have he : headGain b = 3 * ∏ p ∈ A, (1+(((p-1:ℕ):ℝ))⁻¹) := by
    let f := fun p : ℕ => (p:ℝ)/(p-1)
    have hf : (∏ p ∈ A, f p) = ∏ p ∈ A, (1+(((p-1:ℕ):ℝ))⁻¹) := by
      refine prod_congr rfl fun p hp => ?_
      have h := (mem_filter.mp (mem_erase.mp (mem_erase.mp hp).2).2).2
      have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
      rw [Nat.cast_sub h.one_le,Nat.cast_one]
      unfold f
      field_simp
      ring
    change (∏ p ∈ pulseBank b, f p) = _
    rw [← mul_prod_erase _ _ h2, ← mul_prod_erase _ _ h3,←hf,←mul_assoc]
    rw [show f 2*f 3 = 3 by norm_num [f]]
  rw [he,prod_one_add,←sum_fiberwise_of_maps_to hi]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => ?_) (by norm_num)
  have h := (radical_fiber_inv_sum_eq_inv_phi s
    (fun _ h => (mem_filter.mp (mem_erase.mp (mem_erase.mp
      (mem_powerset.mp hs h)).2).2).2) b).2
  refine le_trans (b := ∑ m ∈ Icc 1 b with m.primeFactors = s, 1/(m:ℝ)) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
      (fun _ _ _ => by positivity)
  rw [prod_inv_distrib]
  simpa only [phiProd,Rat.cast_sum,Rat.cast_inv,Rat.cast_div,Rat.cast_one,Rat.cast_prod,
    Rat.cast_natCast,one_div] using (Rat.cast_le (K := ℝ)).mpr h

theorem six_pair_insertion (k : ℕ) :
    3/((6:ℝ)*k+7)+3/(6*k+11)+3*(∑ d ∈ sixPrefix (6*k+5), 1/(d:ℝ)) ≤
      3*(∑ d ∈ sixPrefix (6*(k+1)+5), 1/(d:ℝ)) := by
  have h2 : 2 ∣ 6*k := dvd_mul_of_dvd_left (by norm_num) _
  have h3 : 3 ∣ 6*k := dvd_mul_of_dvd_left (by norm_num) _
  have ha : 6*k+7 ∉ sixPrefix (6*k+5) := fun h =>
    (by linarith [(mem_Icc.mp (mem_filter.mp h).1).2] : False)
  have hb : 6*k+11 ∉ insert (6*k+7) (sixPrefix (6*k+5)) := by
    intro h
    rcases mem_insert.mp h with h|h
    · linarith
    linarith [(mem_Icc.mp (mem_filter.mp h).1).2]
  have hs : insert (6*k+11) (insert (6*k+7) (sixPrefix (6*k+5))) ⊆
      sixPrefix (6*(k+1)+5) := by
    have hm (a : ℕ) (hl : 1 ≤ a) (hu : a ≤ 11) (ha : ¬2 ∣ a) (hb : ¬3 ∣ a) :
        6*k+a ∈ sixPrefix (6*(k+1)+5) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by linarith,by linarith⟩,
        mt (Nat.dvd_add_iff_right h2).mpr ha,mt (Nat.dvd_add_iff_right h3).mpr hb⟩
    refine insert_subset (hm 11 (by norm_num) le_rfl (by norm_num) (by norm_num))
      (insert_subset (hm 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl (by linarith))
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1/(d:ℝ)) hs
    (fun _ _ _ => by positivity)
  rw [sum_insert hb,sum_insert ha] at hu
  push_cast at hu
  simp only [div_eq_mul_inv] at hu ⊢
  linarith

theorem log_seventeen_limit : Real.log 17 ≤ 57/20 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<17)).mpr
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 57/5120+1)
    (Real.add_one_le_exp (57/5120)) 256
  rw [← Real.exp_natCast_mul, show (↑(256:ℕ):ℝ)*(57/5120)=57/20 by norm_num] at h
  exact le_trans (by norm_num) h

theorem six_prefix_log (hk : 1 ≤ k) :
    Real.log (6*(k:ℝ)+11) + 13/9 ≤ 3*(∑ d ∈ sixPrefix (6*k+5), 1/(d:ℝ)) := by
  induction k,hk using Nat.le_induction with
  | base =>
    have hs : ({1,5} : Finset ℕ) ⊆ sixPrefix (6*0+5) := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_) <;> norm_num [sixPrefix]
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1/(d:ℝ)) hs
      (fun _ _ _ => by positivity)
    have ht := six_pair_insertion 0
    norm_num at hu ht ⊢
    linarith only [hu,ht,log_seventeen_limit]
  | succ k _ ih =>
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (6*k+17)/(6*k+11) by positivity)
    rw [Real.log_div (by positivity) (by positivity),show ((6:ℝ)*k+17)/(6*k+11) =
      1+6/(6*k+11) by field_simp; ring] at h1
    have h2 := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 6*k+7)
      (show (6:ℝ)*k+7 ≤ 6*k+11 by linarith)
    rw [Nat.cast_succ,show (6:ℝ)*(k+1)+11 = 6*k+17 by ring]
    have h3 := six_pair_insertion k
    simp only [div_eq_mul_inv] at h1 h2 h3 ih ⊢
    linarith only [h1,h2,h3,ih]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
