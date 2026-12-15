import ReciprocalSourceBands
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank

variable {N L r x A : ℕ}

def commonCore (N L : ℕ) := Ioc (N*N+L) (N*N+2*N-L)

theorem commonCore_subset (N L : ℕ) : commonCore N L ⊆ shellSet N := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
  exact mem_Ioc.mpr ⟨(Nat.le_add_right ..).trans_lt ha,hb.trans (Nat.sub_le ..)⟩

theorem shell_edges (hl : L ≤ N) : (shellSet N \ commonCore N L).card = 2*L := by
  rw [card_sdiff_of_subset (commonCore_subset N L),shellSet,commonCore,Nat.card_Ioc,Nat.card_Ioc,
    Nat.add_sub_cancel_left]
  have h : N*N+L ≤ N*N+2*N-L := by
    rw [Nat.le_sub_iff_add_le (by linarith [Nat.zero_le (N*N)] : L ≤ N*N+2*N)]
    linarith
  have hu := Nat.sub_add_cancel h
  have he := Nat.sub_add_cancel (by linarith [Nat.zero_le (N*N)] : L ≤ N*N+2*N)
  exact Nat.sub_eq_of_eq_add (by linarith)

theorem at_most_two_on_edge (hx : x ∈ shellSet N) (hc : x < (A+1)^3) :
    (((Ioc A N).filter Nat.Prime).filter (· ∣ x)).card ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,a,ha,hn,hn',hn''⟩ := two_lt_card.mp h
  obtain ⟨hp,hpd⟩ := mem_filter.mp hp
  obtain ⟨hq,hqd⟩ := mem_filter.mp hq
  obtain ⟨ha,had⟩ := mem_filter.mp ha
  obtain ⟨h1,hp⟩ := mem_filter.mp hp
  obtain ⟨h2,hq⟩ := mem_filter.mp hq
  obtain ⟨h3,ha⟩ := mem_filter.mp ha
  have hd := source_pair_divides hx
    ((proper_read_on_shell hx).mpr ⟨hp,(mem_Ioc.mp h1).2,hpd⟩)
    ((proper_read_on_shell hx).mpr ⟨hq,(mem_Ioc.mp h2).2,hqd⟩) hn
  have hf := ((Nat.coprime_primes hp ha).mpr hn').mul_left ((Nat.coprime_primes hq ha).mpr hn'')
  have hw := Nat.le_of_dvd (Nat.one_le_of_lt (mem_Ioc.mp hx).1) (hf.mul_dvd_of_dvd_of_dvd hd had)
  rw [pow_succ,sq] at hc
  exact hc.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul (mem_Ioc.mp h1).1
    (mem_Ioc.mp h2).1) (mem_Ioc.mp h3).1).trans hw)

theorem full_channel_edges (hl : L ≤ N) (hc : N*N+2*N < (A+1)^3) (r : ℕ) :
    ∑ p ∈ (Ioc A N).filter Nat.Prime,
      channelHitCount ((shellSet N).filter (isZRough r)) p ≤
    (∑ p ∈ (Ioc A N).filter Nat.Prime,
      channelHitCount ((commonCore N L).filter (isZRough r)) p) + 4*L := by
  let S := (Ioc A N).filter Nat.Prime
  let E := shellSet N \ commonCore N L
  have he : ∑ p ∈ S, channelHitCount E p ≤ 4*L := by
    simp only [channelHitCount,card_filter]
    rw [sum_comm]
    have hs : ∀ x ∈ E, ∑ p ∈ S, (if p ∣ x then 1 else 0 : ℕ) ≤ 2 := by
      intro x hx
      have h := (mem_sdiff.mp hx).1
      rw [←card_filter]
      exact at_most_two_on_edge h ((mem_Ioc.mp h).2.trans_lt hc)
    refine le_trans (sum_le_sum hs) ?_
    rw [sum_const,smul_eq_mul,show E.card = 2*L from shell_edges hl]
    exact le_of_eq (by ring)
  refine le_trans ?_ (Nat.add_le_add_left he _)
  rw [←sum_add_distrib]
  refine sum_le_sum fun p _ => le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hm,hd⟩ := mem_filter.mp hx
  obtain ⟨hx,hr⟩ := mem_filter.mp hm
  by_cases h : x ∈ commonCore N L
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hr⟩,hd⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,hd⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
