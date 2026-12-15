import ReversePrices
import PriceShift
import OwnerPrice
import OrderedPayments
import ExteriorGrid
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def sourceLevel (N i p : ℕ) :=
  crest30 (max 5 (min N ((shellTop N - i)/p)))

def ownerScore (N i p : ℕ) :=
  (ownerPrice p : ℤ)*(sourceLevel N i p - sourceLevel N (i+clipWidth N) p)

theorem clip_owners (N i : ℕ) :
    clipScore N i = ∑ p ∈ oldExterior N, ownerScore N i p := by
  unfold clipScore backwardValue priceTrace
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sub,sub_sub_sub_cancel_right]
  rfl

def clipActive (N i : ℕ) := (oldExterior N).filter fun p => ownerScore N i p ≠ 0

theorem active_slot {N i p : ℕ} (hp : p ∈ clipActive N i) :
    p*((shellTop N-i)/p) ∈ Ioc (shellTop N-(i+clipWidth N)) (shellTop N-i) := by
  obtain ⟨ha,hne⟩ := mem_filter.mp hp
  have h : (shellTop N-(i+clipWidth N))/p < (shellTop N-i)/p := by
    refine lt_of_le_of_ne (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.le_add_right _ _) _)) ?_
    intro heq
    exact hne (by rw [ownerScore,sourceLevel,sourceLevel,heq,sub_self,mul_zero])
  exact mem_Ioc.mpr ⟨by rw [mul_comm];exact (Nat.div_lt_iff_lt_mul
    (exterior_source ha).2.2.pos).mp h,Nat.mul_div_le _ _⟩

theorem clip_active_card (N i : ℕ) : (clipActive N i).card ≤ 2*N := by
  have hc : (Ioc (shellTop N-(i+clipWidth N)) (shellTop N-i)).card ≤ 2*N := by
    rw [Nat.card_Ioc,← Nat.sub_sub]
    rw [Nat.sub_le_iff_le_add,add_comm]
    have hw : clipWidth N ≤ 2*N := Nat.sub_le _ _
    rcases le_total (clipWidth N) (shellTop N-i) with h|h
    · linarith only [Nat.sub_add_cancel h,hw]
    · exact (h.trans hw).trans (Nat.le_add_left _ _)
  apply le_trans _ hc
  apply card_le_card_of_injOn (fun p => p*((shellTop N-i)/p)) (fun _ hp => active_slot hp)
  intro p hp q hq he
  obtain ⟨_,_,hp'⟩ := exterior_source (mem_filter.mp hp).1
  obtain ⟨hn,_,hq'⟩ := exterior_source (mem_filter.mp hq).1
  change p*((shellTop N-i)/p) = q*((shellTop N-i)/q) at he
  have h : q ∣ p*((shellTop N-i)/p) := he.symm ▸ (dvd_mul_right q _)
  rcases hq'.dvd_mul.mp h with h|h
  · exact (((Nat.dvd_prime hp').mp h).resolve_left hq'.ne_one).symm
  · have hm := (mem_Ioc.mp (active_slot hp)).1
    have hpos : 0 < (shellTop N-i)/p := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
    exact False.elim (hn.not_ge ((Nat.le_of_dvd hpos h).trans
      ((Nat.div_le_div_right (Nat.sub_le _ _)).trans (exterior_ceiling (mem_filter.mp hp).1).2)))

theorem clip_owner_variance {N : ℕ} (hn : 2 ≤ N) (i : ℕ) :
    (∑ p ∈ oldExterior N, (ownerScore N i p)^2) ≤ 3200*(N:ℤ)*(Nat.log 2 N : ℤ)^2 := by
  have hl : (∑ p ∈ oldExterior N, (ownerScore N i p)^2) =
      ∑ p ∈ clipActive N i, (ownerScore N i p)^2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    by_cases he : ownerScore N i p = 0
    · simp [he]
    exact False.elim (h (mem_filter.mpr ⟨hp,he⟩))
  rw [hl]
  calc
    _ ≤ ∑ _p ∈ clipActive N i, (40*(Nat.log 2 N : ℤ))^2 := by
      refine sum_le_sum fun p hp => ?_
      have hh : |sourceLevel N i p - sourceLevel N (i+clipWidth N) p| ≤ 1 := by
        unfold sourceLevel
        rcases crest_values (max 5 (min N ((shellTop N-i)/p))) with h|h <;>
          rcases crest_values (max 5 (min N ((shellTop N-(i+clipWidth N))/p))) with g|g <;>
          norm_num [h,g]
      rw [← sq_abs,ownerScore,abs_mul,Int.abs_natCast]
      apply pow_le_pow_left₀ (by positivity) _ 2
      apply (mul_le_of_le_one_right (Int.natCast_nonneg _) hh).trans
      exact_mod_cast price_height hn (mem_filter.mp hp).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he : ((clipActive N i).card : ℤ) ≤ 2*N := by exact_mod_cast clip_active_card N i
      linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (40*(Nat.log 2 N : ℤ)))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
