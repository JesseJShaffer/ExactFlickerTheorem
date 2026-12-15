import LagPeerCount
import LagOwner
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x M b p : ℕ} {A : Finset ℕ}

def lagDigit (x p y : ℕ) := (x-y)/(2*p)

theorem lag_clock_injection (ha : A ⊆ pulse1Survivors 2 N (icbrtNat (N*N+2*N)))
    (hx : x ∈ A) (hp : actualProperSources x = {p}) (hb : N < (b+1)^3) :
    let T := lagPeers A x
    (∀ y ∈ T, lagDigit x p y ∈ Icc 1 b ∧ p * lagDigit x p y < N ∧
      x = y + 2*(p * lagDigit x p y)) ∧ Set.InjOn (lagDigit x p) T := by
  intro T
  have h (y : ℕ) (hy : y ∈ T) : lagDigit x p y ∈ Icc 1 b ∧ p * lagDigit x p y < N ∧
      x = y + 2*(p * lagDigit x p y) := by
    obtain ⟨hy,hlt,hc⟩ := mem_filter.mp hy
    obtain ⟨hs,hr⟩ := mem_filter.mp (ha hx)
    obtain ⟨q,hq,_,k,hk,hN,he⟩ := lag_bounded_clock hs (mem_filter.mp (ha hy)).1 hr hb hlt hc
    have hq' := ((proper_read_on_shell (mem_filter.mp hs).1).mp hq).1.pos
    rw [hp,mem_singleton] at hq
    subst q
    have he' : lagDigit x p y = k := by
      rw [lagDigit,he,Nat.add_sub_cancel_left,←mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    rw [he']
    exact ⟨hk,hN,he⟩
  refine ⟨h,fun y hy z hz he => ?_⟩
  have hh := (h y hy).2.2
  rw [he] at hh
  exact Nat.add_right_cancel (hh.symm.trans (h z hz).2.2)

/-- A row with M earlier contacts has its unique owner below N/M.
    Both inequalities are proved on the same set of displacement digits. -/
theorem lag_heavy_owner (ha : A ⊆ pulse1Survivors 2 N (icbrtNat (N*N+2*N)))
    (hx : x ∈ A) (hb : N < (b+1)^3) (hm : 1 ≤ M) (hh : M ≤ (lagPeers A x).card) :
    ∃ p ∈ actualProperSources x, p*M < N ∧ M ≤ b := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (lagPeers A x).card from hm.trans hh)
  obtain ⟨hy,hlt,hc⟩ := mem_filter.mp hy
  obtain ⟨hs,hr⟩ := mem_filter.mp (ha hx)
  obtain ⟨p,hp,_⟩ := lag_common_owner hs (mem_filter.mp (ha hy)).1 hlt hc
  have hu := lag_owner_unique (mem_filter.mp hs).1 hr (icbrtNat_spec _).2 hp
  obtain ⟨h,hi⟩ := lag_clock_injection ha hx hu hb
  have bound (a : ℕ) (h0 : ∀ y ∈ lagPeers A x, lagDigit x p y ≤ a) : M ≤ a := by
    have hs' : (lagPeers A x).image (lagDigit x p) ⊆ Ioc 0 a := by
      intro d hd
      obtain ⟨u,hu',rfl⟩ := mem_image.mp hd
      exact mem_Ioc.mpr ⟨(mem_Icc.mp (h u hu').1).1,h0 u hu'⟩
    have h1 := card_le_card hs'
    rw [card_image_of_injOn hi,Nat.card_Ioc,Nat.sub_zero] at h1
    exact hh.trans h1
  refine ⟨p,hp,?_,bound b fun u hu' => (mem_Icc.mp (h u hu').1).2⟩
  by_contra! hf
  have hl := bound (M-1) fun u hu' => Nat.le_sub_one_of_lt
    (lt_of_mul_lt_mul_left ((h u hu').2.1.trans_le hf) (Nat.zero_le _))
  exact (Nat.sub_lt hm (by norm_num : 0 < 1)).not_ge hl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
