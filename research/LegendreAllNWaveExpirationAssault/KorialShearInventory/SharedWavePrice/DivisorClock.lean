import Goldbach.Research.LegendreStage5RowSpace.LegendreASliceRowSpaceDualAndMobiusCoprimeBridge
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreStage5RowSpaceAndStage3C11 LegendreQuadMajorantAndSqfreeDepth
open LegendreClosure.KorialFTDMFilterBank GoldbachO1GreedyDualOffDiag
open ArithmeticFunction ArithmeticFunction.Moebius
variable {n t p m c b : ℕ}

/-- The sign and height of every activated divisor are retained. -/
noncomputable def clockRead (m b : ℕ) : ℚ :=
  ∑ d ∈ m.divisors, if d ∣ b then (moebius d : ℚ)*d else 0

theorem clock_split_divisors (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0) :
    (p*m).divisors = m.divisors ∪ m.divisors.image (p*·) ∧
    Disjoint m.divisors (m.divisors.image (p*·)) := by
  have h0 := Nat.mul_ne_zero hp.ne_zero hm
  constructor
  · ext d
    rw [mem_union,Nat.mem_divisors]
    constructor
    · rintro ⟨hd,_⟩
      by_cases h : p ∣ d
      · obtain ⟨k,rfl⟩ := h
        exact .inr (mem_image.mpr ⟨k,Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hm⟩,rfl⟩)
      · exact .inl (Nat.mem_divisors.mpr
          ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd,hm⟩)
    · rintro (h|h)
      · exact ⟨(Nat.mem_divisors.mp h).1.trans (dvd_mul_left m p),h0⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hk).1,h0⟩
  · refine disjoint_left.mpr fun d hd he => ?_
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact hp.coprime_iff_not_dvd.mp hc ((dvd_mul_right p k).trans (Nat.mem_divisors.mp hd).1)

theorem clock_prime_step (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0) (b : ℕ) :
    clockRead (p*m) b = -(wOrthZ p b:ℚ) * clockRead m b := by
  obtain ⟨hi,hdis⟩ := clock_split_divisors hp hc hm
  rw [clockRead,hi,sum_union hdis,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e),
    ← sum_add_distrib,clockRead,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hc' := hc.of_dvd_right (Nat.mem_divisors.mp hd).1
  rw [wOrthZ_eq_ite_dvd,isMultiplicative_moebius.map_mul_of_coprime hc',
    moebius_apply_prime hp]
  by_cases h : p ∣ b
  · have hdiv : p*d ∣ b ↔ d ∣ b := ⟨fun h' => (dvd_mul_left _ _).trans h',
      hc'.mul_dvd_of_dvd_of_dvd h⟩
    simp only [hdiv,ite_eq_left h]
    split <;> push_cast <;> ring
  · have hx : ¬ p*d ∣ b := fun hh => h ((dvd_mul_right _ _).trans hh)
    simp [h,hx]

noncomputable def clockColumn (m b : ℕ) := clockRead m b / kernelG idQ m

theorem clock_projection {D : Finset ℕ} (hs : QuadSupport D idQ) (b : ℕ) :
    scanWeight D (best D idQ) b * totalG D idQ = ∑ m ∈ D, clockColumn m b := by
  rw [scaled_cost_sum hs,totalG,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [clockColumn,rowCost,clockRead,sub_div,sub_sub_cancel]

theorem clock_hit_turn (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0) (hb : p ∣ b) :
    clockColumn (p*m) b = -clockColumn m b := by
  rw [clockColumn,clockColumn,clock_prime_step hp hc hm,wOrthZ_eq_ite_dvd,ite_eq_left hb,
    kernelG_id_eq_totient,kernelG_id_eq_totient,Nat.totient_mul hc,Nat.totient_prime hp]
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  push_cast [Nat.cast_sub hp.one_le]
  have h1 : (p:ℚ)-1 ≠ 0 := (sub_pos.mpr h).ne'
  rw [neg_mul,neg_div, mul_div_mul_left _ _ h1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
