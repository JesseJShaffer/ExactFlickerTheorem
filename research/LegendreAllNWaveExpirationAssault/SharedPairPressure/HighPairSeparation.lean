import NetPairPacking
import NetPairRows
import PairExposure
import PairBalance
import ComplementLag
import LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b t p q x y : ℕ}

/-- A high shared source excludes every other shared source above the head. -/
theorem high_excludes_shared (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hp : p ∈ gapPrimes (gridRoot N) N) (hq : q ∈ gapPrimes b N)
    (hx : x ∈ headRows N b) (hy : y ∈ headRows N b) (he : x ≠ y)
    (px : p ∣ x) (py : p ∣ y) (qx : q ∣ x) (qy : q ∣ y) : p = q := by
  by_contra h
  obtain ⟨sp,pp⟩ := mem_filter.mp hp
  obtain ⟨sq,pq⟩ := mem_filter.mp hq
  have hc := (Nat.coprime_primes pq pp).mpr (Ne.symm h)
  have hbig := (paired_cube_cut hb).trans_le
    (Nat.mul_le_mul (mem_Ioc.mp sq).1 (mem_Ioc.mp sp).1)
  have aux {i j} (hi : i ∈ headRows N b) (hj : j ∈ headRows N b) (hij : i < j)
      (pa : p ∣ i) (pb : p ∣ j) (qa : q ∣ i) (qb : q ∣ j) : False := by
    obtain ⟨d,hd,hdn,rfl⟩ := short_half_distance h2 hi hj hij
    have ed : p ∣ d := (pp.dvd_mul.mp ((Nat.dvd_add_right pa).mp pb)).resolve_left
      (fun e => (h2.trans_lt (hs.trans_lt (mem_Ioc.mp sp).1)).not_ge
        (Nat.le_of_dvd (by norm_num) e))
    have fd : q ∣ d := (pq.dvd_mul.mp ((Nat.dvd_add_right qa).mp qb)).resolve_left
      (fun e => (h2.trans_lt (mem_Ioc.mp sq).1).not_ge (Nat.le_of_dvd (by norm_num) e))
    exact hbig.not_ge ((Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd fd ed)).trans hdn.le)
  rcases he.lt_or_gt with h|h
  · exact aux hx hy h px py qx qy
  exact aux hy hx h py px qy qx

theorem high_pair_exact (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (f : ℕ → ℤ) (hf : ∀ x, f x ≤ 1) :
    let A := headRows N b
    let H := gapPrimes (gridRoot N) N
    ownedExposure A H f = pairExposure A H f := by
  unfold ownedExposure pairExposure
  apply sum_congr rfl
  intro p hp
  have he : ownedPairs (headRows N b) (gapPrimes (gridRoot N) N) f p =
      (netRows (headRows N b) f p).offDiag := by
    apply filter_true_of_mem
    intro xy hxy q hq dx dy
    obtain ⟨a,c,e⟩ := mem_offDiag.mp hxy
    obtain ⟨u,up,_⟩ := net_row_mem a
    obtain ⟨v,vp,_⟩ := net_row_mem c
    obtain ⟨hh,qq⟩ := mem_filter.mp hq
    obtain ⟨h1,h2'⟩ := mem_Ioc.mp hh
    exact (high_excludes_shared hb h2 hs hp (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hs.trans_lt h1,h2'⟩,qq⟩) u v e up vp dx dy).ge
  rw [he,offDiag_card,net_row_count _ _ hf,Nat.mul_sub_one]

def uniqueExposure (N b t : ℕ) :=
  3 * ownedExposure (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) +
  5 * ownedExposure (headRows N b) (gapPrimes b t) (upperSign N)

theorem joint_pair_cost (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N) (ht : t ≤ N) :
    (jointExposure N b t:ℚ) ≤ uniqueExposure N b t + 40*(N:ℚ)^2/b := by
  have hex : gapPrimes b t ⊆ gapPrimes b N := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans ht⟩,hp⟩
  have hu := disjoint_pair_price h2 hex
    (f:=upperSign N) (fun _ => sub_le_self _ (Int.natCast_nonneg _))
  unfold jointExposure uniqueExposure
  rw [high_pair_exact hb h2 hs _ (fun _ => le_rfl)]
  push_cast
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
