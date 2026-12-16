import WaveStageMass
import WaveUnitPromotion
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion LegendreQuadMajorantAndSqfreeDepth
open GoldbachO1GreedyDualOffDiag
variable {n c d r i : ℕ}

/-- Labels whose first successor multiple already goes past the chosen cutoff. -/
def waveTerminal (n c : ℕ) :=
  (cap2SetSelbergSupport n c).filter fun d => c < genPrimeAt (n+1)*d

theorem wave_terminal_coprime (hd : d ∈ cap2SetSelbergSupport n c)
    (hi : 0 < i) (hs : i < genPrimeAt (n+1)) : d.Coprime i := by
  have h1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  apply Nat.coprime_of_dvd
  intro p hp hdp hpi
  have hh := (mem_filter.mp hd).2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hdp,Nat.ne_of_gt h1⟩)
  exact (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 p hh.1
    ((Nat.le_of_dvd hi hpi).trans_lt hs) hp

theorem wave_terminal_single (hd : d ∈ waveTerminal n c) :
    (cap2SetSelbergSupport n c).filter (d ∣ ·) = {d} := by
  obtain ⟨hd,ht⟩ := mem_filter.mp hd
  have hv := mem_Icc.mp (mem_filter.mp hd).1
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hd,dvd_refl d⟩,?_⟩
  intro j hj
  obtain ⟨hj,hv'⟩ := mem_filter.mp hj
  have hs := cap2Set_quadSupport n c (hv.1.trans hv.2)
  have hk := hs.closed (Nat.div_dvd_of_dvd hv') hj
  have hl : j/d = 1 := (wave_support_pulse hk).2.resolve_right fun h =>
    ht.not_ge ((Nat.mul_le_mul_right _ h).trans (by
      rw [Nat.div_mul_cancel hv']
      exact (mem_Icc.mp (mem_filter.mp hj).1).2))
  exact (Nat.div_mul_cancel hv').symm.trans (by rw [hl,one_mul])

/-- At each fixed divisor r the occupied multiples d i map into distinct
    quotient positions d i / r. The number of positions is at most c / r. -/
theorem wave_terminal_slots (n c : ℕ) (hr : 0 < r) :
    ∑ d ∈ (waveTerminal n c).filter (r ∣ ·), c/d ≤ c/r := by
  let F := ((waveTerminal n c).filter (r ∣ ·)).sigma fun d => Icc 1 (c/d)
  have info {x : Σ _ : ℕ, ℕ} (hx : x ∈ F) :
      x.1 ∈ cap2SetSelbergSupport n c ∧ r ∣ x.1*x.2 ∧
      x.2 < genPrimeAt (n+1) ∧ 0 < x.2 ∧ 0 < x.1 ∧ x.1*x.2 ≤ c := by
    obtain ⟨hd,hj⟩ := mem_sigma.mp hx
    obtain ⟨hs,hrd⟩ := mem_filter.mp hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hs
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hl := (Nat.le_div_iff_mul_le hp).mp h2
    exact ⟨hd,dvd_mul_of_dvd_left hrd _,lt_of_not_ge (fun e =>
      ht.not_ge ((Nat.mul_le_mul_right _ e).trans hl)),h1,hp,(mul_comm ..).le.trans hl⟩
  have h : F.card ≤ (Icc 1 (c/r)).card := by
    apply card_le_card_of_injOn (fun x => x.1*x.2/r)
    · intro x hx
      obtain ⟨_,hd,_,ha,hb,he⟩ := info hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hb ha) hd) hr,
        Nat.div_le_div_right he⟩
    · intro x hx y hy he
      obtain ⟨hd,h1,hi,hp,hx0,_⟩ := info hx
      obtain ⟨hg,h2,hj,hq,_,_⟩ := info hy
      have hxy : x.1*x.2=y.1*y.2 := (Nat.div_mul_cancel h1).symm.trans
        ((congrArg (· * r) he).trans (Nat.div_mul_cancel h2))
      have e1 := (wave_terminal_coprime hd hq hj).dvd_of_dvd_mul_right
        (show x.1 ∣ y.1*y.2 from hxy ▸ dvd_mul_right _ _)
      have e2 := (wave_terminal_coprime hg hp hi).dvd_of_dvd_mul_right
        (show y.1 ∣ x.1*x.2 from hxy.symm ▸ dvd_mul_right _ _)
      have hfirst := Nat.dvd_antisymm e1 e2
      rw [← hfirst] at hxy
      exact Sigma.ext hfirst (heq_of_eq (Nat.eq_of_mul_eq_mul_left hx0 hxy))
  simpa [F,card_sigma,Nat.card_Icc] using h

theorem wave_terminal_reciprocal (n : ℕ) (hc : 0 < c) (hr : 0 < r) :
    ∑ d ∈ (waveTerminal n c).filter (r ∣ ·), (1:ℚ)/d ≤ 2/r := by
  have hc' : 0 < (c:ℚ) := by exact_mod_cast hc
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ hc'
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ (waveTerminal n c).filter (r ∣ ·), 2*((c/d:ℕ):ℚ) := by
      refine sum_le_sum fun d hd => ?_
      have hv := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      have h1 := Nat.lt_mul_div_succ c hv.1
      have h2 := Nat.div_pos hv.2 hv.1
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by exact_mod_cast hv.1 : 0 < (d:ℚ))]
      exact_mod_cast (show c ≤ 2*(c/d)*d by linarith only [h1,Nat.mul_le_mul_left d h2])
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum,div_mul_eq_mul_div,le_div_iff₀ hr']
      exact_mod_cast (show 2*(∑ d ∈ (waveTerminal n c).filter (r ∣ ·), c/d)*r ≤ 2*c by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hr).mp (wave_terminal_slots n c hr)))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
