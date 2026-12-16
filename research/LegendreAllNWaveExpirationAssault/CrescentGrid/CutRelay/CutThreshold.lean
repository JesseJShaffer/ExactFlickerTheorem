import CutMarks
import CutMovement
import PowerSubsets
import PowerHalf
import MirrorDigits
import PowerSlope

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}
variable {c d : ℕ}

theorem cut_pair_bounds (hx : x ∈ headRows N b) (hp : p ∈ laterBlocks N c x)
    (hq : q ∈ laterBlocks N c x) (hne : p ≠ q) :
    (c+1)^2 * (b+1) ≤ x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have h1 := Nat.one_le_of_lt hl
  obtain ⟨h1p,htp⟩ := mem_filter.mp hp
  obtain ⟨h1q,htq⟩ := mem_filter.mp hq
  obtain ⟨hap,hbp⟩ := mem_filter.mp h1p
  obtain ⟨haq,hbq⟩ := mem_filter.mp h1q
  let V := ({p,q} : Finset ℕ)
  have hs : V ⊆ primeDivisorSupport x := by
    intro r hr
    simp only [V,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  have he := (source_product_split h1 hs).1
  have hv : sourceProduct x V = sourcePower x p * sourcePower x q := prod_pair hne
  have hn : ¬primeDivisorSupport x ⊆ V := by
    intro h
    have hf := source_product_all h1
    rw [Subset.antisymm h hs,hv] at hf
    exact hl.not_ge (hf.ge.trans (Nat.mul_le_mul hbp hbq))
  obtain ⟨r,hr⟩ := sdiff_nonempty.mpr hn
  have hr1 := source_mono h1 (singleton_subset_iff.mpr hr) sdiff_subset
  rw [sourceProduct,prod_singleton] at hr1
  rw [hv] at he
  rw [pow_two]
  exact (Nat.mul_le_mul (Nat.mul_le_mul htp htq)
    ((source_power_gt hx (mem_sdiff.mp hr).1).trans_le hr1)).trans he.le

theorem cut_no_mixed (hx : x ∈ headRows N b) (ht : N < (c+1)*(b+1)) :
    (crossedMarks N c x).card = (laterBlocks N c x).card := by
  symm
  have hi := (mem_filter.mp hx).1
  refine card_bij (fun p _ => ({p} : Finset ℕ)) ?_ (fun _ _ _ _ he => singleton_injective he) ?_
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hs,hv⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hs),by simpa only [sourceProduct,prod_singleton]⟩,
        fun he => hb.not_ge (he p (mem_singleton_self _))⟩
  intro T hT
  obtain ⟨p,hp,he⟩ := later_witness hi hT
  obtain ⟨ha,hv⟩ := mem_filter.mp (mem_filter.mp hT).1
  have hs := mem_powerset.mp ha
  refine ⟨p,he,Subset.antisymm (singleton_subset_iff.mpr hp) ?_⟩
  intro q hq
  refine mem_singleton.mpr (by_contra fun hn => ?_)
  have hh : ({p,q} : Finset ℕ) ⊆ T := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  have h := (source_mono (Nat.one_le_of_lt (mem_Ioc.mp hi).1) hh hs).trans hv
  rw [sourceProduct,prod_pair (Ne.symm hn)] at h
  exact ht.not_ge ((Nat.mul_le_mul (mem_filter.mp he).2 (source_power_gt hx (hs hq))).trans h)

theorem cut_no_double (hx : x ∈ headRows N b) (hu : N*N+2*N < (c+1)^2*(b+1)) :
    (laterBlocks N c x).card ≤ 1 := by
  apply le_of_not_gt
  intro hh
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hh
  exact hu.not_ge ((cut_pair_bounds hx hp hq hne).trans (mem_Ioc.mp (mem_filter.mp hx).1).2)

/-- At this cut one upper source consumes exactly one mark. -/
theorem cut_terminal (hx : x ∈ headRows N b) (h2 : 2 ≤ x)
    (hu : N*N+2*N < (c+1)^2*(b+1)) :
    cutBalance N c x = if smallOmega x = 1 then 1 else 0 := by
  have ht : N < (c+1)*(b+1) := by
    by_contra! h
    have he := (Nat.le_mul_of_pos_right (c+1) (Nat.succ_pos b)).trans h
    apply hu.not_ge
    rw [sq,mul_assoc]
    exact (Nat.mul_le_mul he h).trans (Nat.le_add_right ..)
  have hl : (laterBlocks N c x).card < 2 := Nat.lt_succ_of_le (cut_no_double hx hu)
  have he := cut_reserve_identity (c:=c) (mem_filter.mp hx).1 h2
  rwa [crossedBit,cut_no_mixed hx ht,Nat.mod_eq_of_lt hl,add_sub_cancel_right] at he


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
