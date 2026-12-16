import Goldbach.Research.LegendreContactSweep.AxisSupports
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {W R d n : ℕ}
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem anchor_inventory (n : ℕ) :
    Squarefree (genPrimorial n) ∧ (genPrimorial n).divisors.card = 2^(n+1) := by
  have h (p : ℕ) (hp : p.Prime) : Squarefree p ∧ p.divisors.card = 2 := by
    refine ⟨hp.prime.squarefree,?_⟩
    rw [hp.divisors]
    simp [hp.ne_one.symm]
  induction n with
  | zero => exact h 2 Nat.prime_two
  | succ n ih =>
    have p := genPrimeAt_prime (n+1)
    have hc := p.coprime_iff_not_dvd.mpr (mt
      ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ p).mp (genPrimeAt_step_lt n).not_ge)
    rw [genPrimorial_succ,Nat.squarefree_mul hc,hc.card_divisors_mul,(h _ p).2,
      ih.2,pow_succ' 2 (n+1)]
    exact ⟨⟨(h _ p).1,ih.1⟩,rfl⟩

theorem short_anchor (hf : Squarefree W) (hw : 0 < W) (R : ℕ) :
    axisSupport W R = W.divisors.filter (· ≤ R) := by
  ext d
  rw [axisSupport,mem_filter,mem_filter,mem_Icc,Nat.mem_divisors]
  refine ⟨fun h => ⟨⟨h.2.2,hw.ne'⟩,h.1.2⟩, fun h => ?_⟩
  exact ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hw,h.2⟩,
    Nat.prod_primeFactors_of_squarefree (hf.squarefree_of_dvd h.1.1),h.1.1⟩

/-- Read both divisor coordinates. Each omitted one costs at most W/R. -/
theorem anchor_reserve {K : ℕ} (hf : Squarefree W) (hw : 0 < W)
    (hk : 2 ≤ K) (hc : K*W.divisors.card ≤ R) :
    ((K:ℚ)-1)*W ≤ K*W.totient*totalG (axisSupport W R) idQ := by
  let A := W.divisors.filter (· ≤ R)
  let M := W.divisors.filter (fun d => ¬ d ≤ R)
  have hR : 0 < R := lt_of_lt_of_le (Nat.mul_pos (show 0 < K by linarith)
    (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hw.ne'⟩⟩)) hc
  have htot : (∑ d ∈ A, (W/d).totient) + (∑ d ∈ M, (W/d).totient) = W := by
    rw [sum_filter_add_sum_filter_not _ (· ≤ R) (fun d => (W/d).totient),
      Nat.sum_div_divisors,Nat.sum_totient]
  have hmiss : K*(∑ d ∈ M, (W/d).totient) ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      _ = K* ∑ d ∈ M, R*(W/d).totient := by rw [← mul_sum]; ring
      _ ≤ K*∑ _d ∈ M, W := by
        apply Nat.mul_le_mul_left
        exact sum_le_sum fun d hd => (Nat.mul_le_mul (le_of_not_ge (mem_filter.mp hd).2)
          (Nat.totient_le (W/d))).trans (Nat.mul_div_le _ _)
      _ ≤ R*W := by
        rw [sum_const,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left K
          (card_le_card (filter_subset _ _))).trans hc)
  have hkeep : K*W ≤ W + K*∑ d ∈ A, (W/d).totient := by
    linarith only [congrArg (K*·) htot,hmiss]
  have he (d : ℕ) (hd : d ∈ A) :
      ((W/d).totient:ℚ) = (W.totient:ℚ) * (1/kernelG idQ d) := by
    have hv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h0 : (d.totient:ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hv hw))).ne'
    have hm := Nat.mul_div_cancel' hv
    have hco := Nat.coprime_of_squarefree_mul (show Squarefree (d*(W/d)) by rwa [hm])
    have hmul := Nat.totient_mul hco
    rw [hm] at hmul
    rw [kernelG_id_eq_totient,mul_one_div,eq_div_iff h0,mul_comm]
    exact_mod_cast hmul.symm
  rw [short_anchor hf hw,totalG,mul_assoc,mul_sum,← sum_congr (s₁ := A) rfl he,← Nat.cast_sum]
  rw [sub_mul,one_mul,sub_le_iff_le_add',← Nat.cast_mul]
  exact_mod_cast hkeep

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
