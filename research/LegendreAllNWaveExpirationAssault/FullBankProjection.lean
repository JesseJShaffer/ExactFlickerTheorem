import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ArithmeticFunction ArithmeticFunction.Moebius
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Park01Legendre942 GoldbachO1GreedyDualOffDiag LegendreQuadMajorantAndSqfreeDepth
noncomputable section

/-- The last cut is legal for the slice budget. It is generally too large
for the separate cut-restricted floor. -/
def fullCut (n : ℕ) : ℕ :=
  ∏ p ∈ (Ioc (genPrimeAt n) (scanY n 2)).filter Nat.Prime, p

theorem fullCut_pos (n : ℕ) : 0 < fullCut n :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.pos

theorem fullCut_primes (n : ℕ) :
    (fullCut n).primeFactors = (Ioc (genPrimeAt n) (scanY n 2)).filter Nat.Prime :=
  Nat.primeFactors_prod fun _ hp => (mem_filter.mp hp).2

theorem complete_support (n : ℕ) :
    cap2SetSelbergSupport n (fullCut n) = (fullCut n).divisors := by
  have htop : fullCut n ∈ cap2SetSelbergSupport n (fullCut n) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨fullCut_pos n,le_rfl⟩,?_,?_⟩
    · rw [fullCut_primes]; rfl
    · rw [fullCut_primes]; exact fun _ h => mem_Ioc.mp (mem_filter.mp h).1
  ext d
  constructor
  · intro hd
    obtain ⟨_,he,hp⟩ := mem_filter.mp hd
    have hsub : d.primeFactors ⊆ (Ioc (genPrimeAt n) (scanY n 2)).filter Nat.Prime :=
      fun p h => mem_filter.mpr ⟨mem_Ioc.mpr (hp p h),(Nat.mem_primeFactors.mp h).1⟩
    refine Nat.mem_divisors.mpr ⟨?_,(fullCut_pos n).ne'⟩
    rw [← he]
    exact prod_dvd_prod_of_subset _ _ _ hsub
  · intro hd
    exact (cap2Set_quadSupport _ _ (fullCut_pos n)).closed (Nat.mem_divisors.mp hd).1 htop

/-- Reflect a divisor through the full bank. A multiple of d maps
bijectively to a divisor of C/d, carrying the complementary totient. -/
theorem reflected_column {C d : ℕ} (hs : QuadSupport C.divisors idQ)
    (hd : d ∣ C) :
    (∑ m ∈ C.divisors.filter (d ∣ ·), 1 / kernelG idQ m) =
      ((C / d : ℕ) : ℚ) / C.totient := by
  have hc := (Nat.mem_divisors.mp hs.unit).2
  have hc' := Nat.pos_of_ne_zero hc
  have hn := (Nat.div_pos (Nat.le_of_dvd hc' hd) (Nat.pos_of_dvd_of_pos hd hc')).ne'
  conv_rhs => rw [← Nat.sum_totient (C/d),Nat.cast_sum,qsum]
  refine sum_bij' (fun m _ => C/m) (fun k _ => C/k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    have dv := (Nat.mem_divisors.mp hm).1
    refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ?_,hn⟩
    simpa only [Nat.mul_div_cancel' dv] using Nat.mul_dvd_mul hm' (dvd_refl (C/m))
  · intro k hk
    have kv := (Nat.mem_divisors.mp hk).1
    have dv := kv.trans (Nat.div_dvd_of_dvd hd)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dv,hc⟩,?_⟩
    rw [Nat.dvd_div_iff_mul_dvd dv,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp kv
  · exact fun _ hm => Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hm).1).1 hc
  · exact fun _ hk => Nat.div_div_self
      ((Nat.mem_divisors.mp hk).1.trans (Nat.div_dvd_of_dvd hd)) hc
  · intro m hm
    have dv := (Nat.mem_divisors.mp (mem_filter.mp hm).1).1
    have cp := Nat.coprime_of_squarefree_mul (show Squarefree (m*(C/m)) by
      rw [Nat.mul_div_cancel' dv]; exact hs.free C (Nat.mem_divisors.mpr ⟨dvd_rfl,hc⟩))
    have e := Nat.totient_mul cp
    rw [Nat.mul_div_cancel' dv] at e
    have hp := (Nat.cast_pos (α := ℚ)).mpr (Nat.totient_pos.mpr
      (Nat.div_pos (Nat.le_of_dvd hc' dv) (Nat.pos_of_dvd_of_pos dv hc')))
    rw [kernelG_id_eq_totient,e,Nat.cast_mul]
    rw [mul_comm,← div_div,div_self hp.ne']

theorem reflected_total {C : ℕ} (hs : QuadSupport C.divisors idQ) :
    totalG C.divisors idQ = (C : ℚ) / C.totient := by
  simpa [totalG] using reflected_column hs (one_dvd C)

theorem reflected_weight {C d : ℕ} (hs : QuadSupport C.divisors idQ) (hd : d ∣ C) :
    best C.divisors idQ d = (μ d : ℚ) := by
  have hc := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs.unit).2
  have hp := Nat.totient_pos.mpr hc
  have he : (d:ℚ) * ↑(C/d) = C := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [best,reflected_column hs hd,reflected_total hs,
    show idQ d = (d:ℚ) by rw [idQ,natCoe_apply,id_apply]]
  field_simp
  linear_combination (μ d : ℚ) * he

theorem reflected_read {C : ℕ} (hs : QuadSupport C.divisors idQ) (b : ℕ) :
    scanWeight C.divisors (best C.divisors idQ) b =
      if C.Coprime b then 1 else 0 := by
  have hc := (Nat.mem_divisors.mp hs.unit).2
  have he : C.divisors.filter (· ∣ b) = (C.gcd b).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    simp [hc,Nat.gcd_ne_zero_left hc]
  simp only [scanWeight,he,Nat.coprime_iff_gcd_eq_one]
  rw [← mu_sum]
  exact sum_congr rfl fun d h =>
    reflected_weight hs ((Nat.mem_divisors.mp h).1.trans (Nat.gcd_dvd_left C b))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
