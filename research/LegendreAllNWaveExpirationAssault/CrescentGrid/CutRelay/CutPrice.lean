import TierProduct
import TierDigits
import CutMarks
import CutMovement
import CutThreshold
import MirrorDigits
import PowerSubsets
import PowerHalf
import PowerGuard
import TierShell

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}
variable {c d : ℕ}

def cutTotal (N b c : ℕ) : ℤ :=
  ∑ x ∈ tierCarrier N b, cutBalance N c x

def cutCount (N b c : ℕ) : ℕ :=
  ∑ x ∈ tierCarrier N b, cutBit N c x

def laterCount (N b c : ℕ) : ℕ :=
  ∑ x ∈ tierCarrier N b, (laterBlocks N c x).card

theorem later_short_count (hi : x ∈ shellSet N) :
    (laterBlocks N c x).card =
      ((unitaryDigits N x).filter fun d => c < d ∧ smallOmega d = 1).card := by
  have hv (p : ℕ) (hp : p ∈ laterBlocks N c x) :
      sourcePower x p ∈ unitaryDigits N x ∧ primeDivisorSupport (sourcePower x p) = {p} := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hh : ({p} : Finset ℕ) ∈ shortPowers N x :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simpa [sourceProduct]⟩
    simpa only [sourceProduct,prod_singleton] using unitary_address hi hh
  refine card_bij (fun p _ => sourcePower x p) ?_ ?_ ?_
  · exact fun p hp => mem_filter.mpr
      ⟨(hv p hp).1,(mem_filter.mp hp).2,by rw [smallOmega,(hv p hp).2,card_singleton]⟩
  · intro p hp q hq he
    have hm := (hv p hp).2
    rw [he,(hv q hq).2] at hm
    exact singleton_injective hm.symm
  intro d hd
  obtain ⟨ha,hc,hb⟩ := mem_filter.mp hd
  obtain ⟨ht,hu⟩ := unitary_source hi ha
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (primeDivisorSupport d).card = 1 from hb)
  rw [hp] at ht hu
  obtain ⟨hq,hr⟩ := mem_filter.mp ht
  rw [sourceProduct,prod_singleton] at hr hu
  exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr
    ⟨singleton_subset_iff.mp (mem_powerset.mp hq),hr⟩,hu.symm ▸ hc⟩,hu⟩

theorem cut_total_sub (N b c : ℕ) :
    cutTotal N b c = (cutCount N b c : ℤ) - laterCount N b c := by
  simp [cutTotal,cutCount,laterCount,cutBalance,sum_sub_distrib]

theorem cut_total_step (h : c ≤ d) :
    cutTotal N b c ≤ cutTotal N b d ∧ cutTotal N b d - cutTotal N b c ≤
      2 * ((laterCount N b c : ℤ) - laterCount N b d) := by
  have hg (x : ℕ) (hx : x ∈ tierCarrier N b) :=
    short_cut_gain (mem_filter.mp (mem_sdiff.mp hx).1).1 h
  refine ⟨sum_le_sum fun x hx => (hg x hx).1,?_⟩
  have ht := sum_le_sum fun x hx => (hg x hx).2
  simp only [sum_sub_distrib,←mul_sum] at ht
  simpa only [laterCount,cutTotal,Nat.cast_sum] using ht

theorem cut_prime_sum (hn : 1 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N) :
    (∑ x ∈ tierCarrier N b, (if smallOmega x = 1 then (1:ℤ) else 0)) =
      ((shellSet N).filter Nat.Prime).card := by
  rw [←tier_shell_count hn h1 h2]
  refine sum_congr rfl fun x hx => ?_
  rw [←tier_product_exact hn h1 (mem_sdiff.mp hx).1]
  exact prod_congr rfl fun _ _ =>
    (tier_digit_read (mem_filter.mp (mem_sdiff.mp hx).1).1).symm

theorem cut_prime_floor (hn : 1 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N) :
    cutTotal N b c ≤ (((shellSet N).filter Nat.Prime).card : ℤ) := by
  rw [←cut_prime_sum hn h1 h2]
  refine sum_le_sum fun x hx => ?_
  have hi := (mem_filter.mp (mem_sdiff.mp hx).1).1
  rw [←cut_reserve_identity (c:=c) hi (hn.trans_lt
    ((Nat.le_mul_self _).trans_lt (mem_Ioc.mp hi).1))]
  exact le_sub_iff_add_le.mpr (add_le_add_right (by exact_mod_cast crossed_le_later hi) _)

theorem cut_prime_exact (hn : 1 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hu : N*N+2*N < (c+1)^2*(b+1)) :
    cutTotal N b c = (((shellSet N).filter Nat.Prime).card : ℤ) := by
  rw [←cut_prime_sum hn h1 h2]
  refine sum_congr rfl fun x hx => ?_
  have ha := (mem_sdiff.mp hx).1
  exact cut_terminal ha (hn.trans_lt
    ((Nat.le_mul_self _).trans_lt (mem_Ioc.mp (mem_filter.mp ha).1).1)) hu


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
