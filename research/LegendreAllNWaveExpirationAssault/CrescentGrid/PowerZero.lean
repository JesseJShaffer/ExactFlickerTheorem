import PowerPhase
import PowerHalf
import PowerSubsets
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N : ℕ}

theorem signed_phase_even (hx : x ∈ shellSet N) (hw : 2 ≤ smallOmega x) :
    Even (∑ d ∈ unitaryDigits N x, phaseColumn N d) := by
  let V := unitaryDigits N x
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hw
  have hc : V.card = 2*2^k := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    rw [show V = unitaryDigits N x from rfl,unitary_grid_count hx,hk,pow_add]
    ring
  let W := V.filter (fun d => phaseColumn N d = -1)
  have he (d : ℕ) (_h : d ∈ V) : phaseColumn N d =
      (1:ℤ) - 2*(if phaseColumn N d = -1 then 1 else 0) := by
    rcases (show phaseColumn N d = 1 ∨ phaseColumn N d = -1 from
      neg_one_pow_eq_or ℤ _) with he|he <;> simp [he]
  refine ⟨(↑(2^k:ℕ):ℤ) - W.card,?_⟩
  rw [sum_congr rfl he,sum_sub_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,hc]
  unfold W
  push_cast
  ring

theorem single_source_column (hx : x ∈ shellSet N) (hw : smallOmega x = 1) :
    unitaryDigits N x = {1} := by
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    subst N
    simp at hu hl
    exact hl.not_ge hu.le
  have hc : (unitaryDigits N x).card = 1 := by
    have he := unitary_grid_count hx
    rw [hw,pow_one] at he
    linarith only [he]
  have hd : 1 ∈ unitaryDigits N x :=
    mem_filter.mpr ⟨(placed_digit_iff hx).mpr ⟨Nat.zero_lt_one,hn,one_dvd _⟩,Nat.coprime_one_left _⟩
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  rw [hv,mem_singleton] at hd
  rwa [hd]

theorem contrast_zero_iff_single_source (hx : x ∈ shellSet N) (h2 : 2 ≤ x) :
    powerContrast N x = 0 ↔ smallOmega x = 1 := by
  constructor
  · intro h
    have hp := clock_nonunit h2
    by_contra he
    have hh := signed_phase_even hx (lt_of_le_of_ne hp (Ne.symm he))
    rw [(sub_eq_zero.mp h).symm] at hh
    exact Int.not_even_one hh
  intro h
  have hh : primeDivisorSupport 1 = ∅ := by
    ext d
    rw [mem_primeDivisorSupport_iff le_rfl]
    exact iff_of_false (fun he => he.1.not_dvd_one he.2) (notMem_empty _)
  simp [powerContrast,single_source_column hx h,phaseColumn,lowPowers,hh]

theorem single_source_depth (hx : 2 ≤ x) (hw : smallOmega x = 1) :
    sourcePower x x.minFac = x ∧ x.minFac.Prime := by
  have hp := Nat.minFac_prime (show x ≠ 1 by linarith)
  have h0 : 1 ≤ x := by linarith
  obtain ⟨p,h⟩ := card_eq_one.mp (show (primeDivisorSupport x).card = 1 from hw)
  have he := (mem_primeDivisorSupport_iff h0).mpr ⟨hp,Nat.minFac_dvd x⟩
  rw [h,mem_singleton] at he
  have hs := source_product_all h0
  rw [sourceProduct,h,←he,prod_singleton] at hs
  exact ⟨hs,hp⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
