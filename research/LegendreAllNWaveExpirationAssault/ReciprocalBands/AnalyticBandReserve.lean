import ReciprocalSourceBands
import LegendreClosure.KorialFTDMFilterBank
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open LegendreClosure.KorialFTDMFilterBank
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N y z p : ℕ}

def priceBand (y N : ℕ) := (Ioc y N).filter Nat.Prime
def lateLow (y z x : ℕ) := (lowerBand z x).filter (y < ·)
def mixCredit (y z x : ℕ) : ℝ := ((lateLow y z x).card:ℝ) * (upperBand z x).card
def bandValue (y z x : ℕ) : ℝ :=
  (1 - ((lateLow y z x).card:ℝ)) * (1 - (upperBand z x).card)

theorem band_source_sum {x : ℕ} (hx : x ∈ shellSet N) (h : y ≤ z) :
    (lateLow y z x).card + (upperBand z x).card =
      ((priceBand y N).filter (· ∣ x)).card := by
  let A := (priceBand y N).filter (· ∣ x)
  have e : lateLow y z x = A.filter (· ≤ z) := by
    ext p
    simp only [A, priceBand, lateLow, lowerBand, mem_filter, mem_Ioc,proper_read_on_shell hx]
    tauto
  have f : upperBand z x = A.filter (fun p => ¬ p ≤ z) := by
    ext p
    simp only [A,priceBand,upperBand,mem_filter,mem_Ioc,proper_read_on_shell hx,not_le]
    exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨⟨⟨⟨h.trans_lt d,b⟩,a⟩,c⟩,d⟩,
      fun ⟨⟨⟨⟨_,b⟩,a⟩,c⟩,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩
  rw [e,f,card_filter_add_card_filter_not]

/-- One full shell, all four upper reciprocal bands, and the original mixed sign. -/
theorem band_supply_transpose (N : ℕ) (h : y ≤ z) :
    (∑ x ∈ shellSet N, bandValue y z x) + ∑ p ∈ priceBand y N,
      (channelHitCount (shellSet N) p : ℝ) =
    2*(N:ℝ) + ∑ x ∈ shellSet N, mixCredit y z x := by
  have hc : ∑ p ∈ priceBand y N, (channelHitCount (shellSet N) p : ℝ) =
      ∑ x ∈ shellSet N, (((priceBand y N).filter (· ∣ x)).card:ℝ) := by
    simp only [channelHitCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
  have hcard : ∑ _ ∈ shellSet N, (1:ℝ) = 2*N := by
    simp [shellSet,Nat.card_Ioc]
  rw [hc,← hcard,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← band_source_sum hx h,Nat.cast_add]
  unfold bandValue mixCredit
  ring

theorem shell_channel_cap (N : ℕ) (hp : 0 < p) :
    (channelHitCount (shellSet N) p:ℝ) ≤ 2*(N:ℝ)*(1/(p:ℝ)) + 1 := by
  let L := N*N
  let U := L+2*N
  have ht : (shellSet N).filter (p ∣ ·) ⊆
      (Ioc (L/p) (U/p)).image (fun a => p*a) := by
    intro x hx
    obtain ⟨hx,⟨a,rfl⟩⟩ := mem_filter.mp hx
    obtain ⟨l,u⟩ := mem_Ioc.mp hx
    refine mem_image.mpr ⟨a,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
    · exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
  have he : channelHitCount (shellSet N) p ≤ U/p - L/p := by
    simpa only [channelHitCount,Nat.card_Ioc] using (card_le_card ht).trans card_image_le
  have hf : channelHitCount (shellSet N) p + L/p ≤ U/p := by
    exact (Nat.add_le_add_right he _).trans_eq
      (Nat.sub_add_cancel (Nat.div_le_div_right (Nat.le_add_right L (2*N))))
  have hm := (Nat.mul_le_mul_right p hf).trans (Nat.div_mul_le_self _ _)
  have hg := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (L/p))
  rw [Nat.succ_mul] at hg
  rw [add_mul] at hm
  have hh : channelHitCount (shellSet N) p * p ≤ 2*N+p := by
    dsimp only [U] at hm
    linarith
  rw [mul_one_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity : (0:ℝ)<p)]
  have hk : (channelHitCount (shellSet N) p:ℝ) * p ≤ 2*(N:ℝ)+p := by exact_mod_cast hh
  linarith

theorem priceBand_card (hy : 2 ≤ y) (N : ℕ) :
    ((priceBand y N).card:ℝ) * Real.log y ≤ 2*(N:ℝ) := by
  have hs : priceBand y N ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hq.one_le,(mem_Ioc.mp hp).2⟩
  have hp (d : ℕ) : 0 ≤ mangoldtReal d := by
    unfold mangoldtReal
    split
    · rename_i hd
      exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime hd.ne_one).one_le)
    · exact le_rfl
  calc
    _ = ∑ _ ∈ priceBand y N, Real.log y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ priceBand y N, mangoldtReal d := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hi,hp⟩ := mem_filter.mp h
      rw [mangoldtReal, ite_eq_left hp.isPrimePow, hp.minFac_eq]
      exact Real.log_le_log (by exact_mod_cast (by linarith : 0 < y))
        (by exact_mod_cast (mem_Ioc.mp hi).1.le)
    _ ≤ chebyshevPsi N := sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hp d)
    _ ≤ _ := chebyshev_psi_le_two_mul N

/-- A uniform lower bound before removal of the early channels. The entire mixed
    credit remains in the lower bound, including rows hit more than once. -/
theorem full_shell_band_reserve (hy : 2 ≤ y) (h : y ≤ z) (hn : y ≤ N) :
    2*(N:ℝ)*(1 - Real.log (Real.log N / Real.log y) - 4/Real.log y) +
      (∑ x ∈ shellSet N, mixCredit y z x) ≤ ∑ x ∈ shellSet N, bandValue y z x := by
  have hl := Real.log_pos (show (1:ℝ) < y by exact_mod_cast (show 1 < y by linarith))
  have hc := (le_div_iff₀ hl).mpr (priceBand_card hy N)
  have hb := mul_le_mul_of_nonneg_left (reciprocal_prime_sum_elementary_bounds hy hn).2
    (by positivity : 0 ≤ 2*(N:ℝ))
  have hu := sum_le_sum (s := priceBand y N) fun p hp =>
    shell_channel_cap N (mem_filter.mp hp).2.pos
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hu
  change (∑ p ∈ priceBand y N, (channelHitCount (shellSet N) p:ℝ)) ≤
    2*(N:ℝ)*recipPrimeSum y N + _ at hu
  simp only [div_eq_mul_inv] at hb hc ⊢
  linarith only [hu,hb,hc,band_supply_transpose N h]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
