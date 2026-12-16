import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Topologies.Domains.ExactExponentDomains_PrimeEx
import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
variable {x k b N : ℕ}

theorem pure_support_read (hk : IsPurePk k x) :
    (primeDivisorSupport x).card = k ∧ ∏ p ∈ primeDivisorSupport x, p = x := by
  have hx := hk.1
  obtain ⟨hd,hv⟩ := (clock_pure_iff hx).mp hk
  have ha := (repeatIndexDelta_eq_zero_iff_all_exp_one hx).mp hd
  refine ⟨(le_antisymm (clock_bounds hx) (Nat.sub_eq_zero_iff_le.mp hd)).trans hv, ?_⟩
  have he : primeDivisorSupport x = x.primeFactors := by
    ext p
    rw [mem_primeDivisorSupport_iff hx, Nat.mem_primeFactors, and_iff_left (Nat.ne_of_gt hx)]
  rw [he]
  apply Nat.prod_primeFactors_of_squarefree
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => ?_
  have hm := ha p ((mem_primeDivisorSupport_iff hx).mpr ⟨hp,(dvd_mul_right p p).trans h⟩)
  have hv' := (depth_gate (k := 2) hp hx).mpr (by rwa [sq])
  rw [hm] at hv'
  exact absurd hv' (by norm_num)

theorem sorted_pair_inj {p q r s : ℕ} (h : p < q) (g : r < s)
    (e : ({p,q} : Finset ℕ) = {r,s}) : (p,q) = (r,s) := by
  have hp : p ∈ ({r,s} : Finset ℕ) := e ▸ (show p ∈ ({p,q} : Finset ℕ) by simp)
  have hq : q ∈ ({r,s} : Finset ℕ) := by rw [←e]; simp
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with h1|h1 <;> rcases hq with h2|h2
  · exact (h.ne (h1.trans h2.symm)).elim
  · exact Prod.ext h1 h2
  · exact (g.not_ge (by linarith)).elim
  · exact (h.ne (h1.trans h2.symm)).elim

/-- All short contacts use distinct prime coordinates, even at repeated addresses. -/
theorem short_edges_subset_read (hx : x ∈ headRows N b) (h1 : 1 ≤ x) :
    (shortEdges N b x).card =
    (((primeDivisorSupport x).powersetCard 2).filter fun t => ∏ p ∈ t, p ≤ N).card := by
  refine card_bij (fun e _ => {e.1,e.2}) ?_ ?_ ?_
  · rintro ⟨p,q⟩ ht
    obtain ⟨hm,he,hn⟩ := mem_filter.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    obtain ⟨pp,_,_,dp,_⟩ := digit_read hp
    obtain ⟨pq,_,_,dq,_⟩ := digit_read hq
    change p < q at he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,he.ne,rfl⟩⟩,?_⟩
    · exact insert_subset ((mem_primeDivisorSupport_iff h1).mpr ⟨pp,dp⟩)
        (singleton_subset_iff.mpr ((mem_primeDivisorSupport_iff h1).mpr ⟨pq,dq⟩))
    · simpa [prod_pair he.ne] using (show p*q ≤ N from hn)
  · rintro ⟨p,q⟩ he ⟨r,s⟩ hf e
    exact sorted_pair_inj (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1 e
  · have build (p q : ℕ) (h : p < q) (hs : ({p,q} : Finset ℕ) ⊆ primeDivisorSupport x)
        (hn : ∏ a ∈ ({p,q} : Finset ℕ), a ≤ N) : (p,q) ∈ shortEdges N b x := by
      rw [prod_pair h.ne] at hn
      obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff h1).mp (hs (by simp : p ∈ ({p,q} : Finset ℕ)))
      obtain ⟨pq,dq⟩ := (mem_primeDivisorSupport_iff h1).mp (hs (by simp : q ∈ ({p,q} : Finset ℕ)))
      have hr := above_bank_iff.mp (mem_filter.mp hx).2
      have hq := (Nat.le_mul_of_pos_left q pp.pos).trans hn
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr p pp dp,h.le.trans hq⟩,pp⟩,dp⟩,
         mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr q pq dq,hq⟩,pq⟩,dq⟩⟩,h,hn⟩
    intro t ht
    obtain ⟨hm,hn⟩ := mem_filter.mp ht
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hm
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp he
    rcases hpq.lt_or_gt with h|h
    · exact ⟨(p,q),build p q h hs hn,rfl⟩
    · rw [pair_comm] at hs hn ⊢
      exact ⟨(q,p),build q p h hs hn,rfl⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
