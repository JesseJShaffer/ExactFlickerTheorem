import NetPairRows
import ComplementLag
import Goldbach.Research.LegendreReciprocalTurnover.TurnDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {d N b p x y : ℕ}

/-- The ceiling precedes the physical address test. -/
theorem lag_birth_ceiling {a k : ℕ} (hd : 0 < d) (hu : d < N)
    (hb : N < (b+1)^k) : (struckLabels (gapPrimes b a) d).card < k := by
  let S := struckLabels (gapPrimes b a) d
  have hs : S ⊆ d.primeFactors := by
    intro p h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2,hp,hd.ne'⟩
  have hprod : ∏ p ∈ S, p ∣ d :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have he : (b+1)^S.card ≤ ∏ p ∈ S, p := by
    simpa only [prod_const] using (prod_le_prod (s:=S) (f:=fun _ => b+1) (g:=fun i => i)
      fun i hi => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1)
  exact lt_of_not_ge (fun h => (hu.trans hb).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos b) h).trans (he.trans (Nat.le_of_dvd hd hprod))))

theorem lag_owner_split (hd : 0 < d) (hu : d < N) (hb : N < (b+1)^3) :
    (struckLabels (gapPrimes b N) d).card ≤ 2 ∧
    (struckLabels (gapPrimes b N.sqrt) d).card ≤ 2 ∧
    (struckLabels (gapPrimes N.sqrt N) d).card ≤ 1 := by
  have hs : N < (N.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  exact ⟨Nat.le_of_lt_succ (lag_birth_ceiling hd hu hb),
    Nat.le_of_lt_succ (lag_birth_ceiling hd hu hb),
    Nat.le_of_lt_succ (lag_birth_ceiling hd hu hs)⟩

theorem pair_lag_dvd (h2 : 2 ≤ b) (hp : p ∈ gapPrimes b N)
    (he : y = x + 2*d) (px : p ∣ x) (py : p ∣ y) :
    p ∈ struckLabels (gapPrimes b N) d := by
  have hp2 := h2.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  rw [he] at py
  exact mem_filter.mpr ⟨hp,((mem_filter.mp hp).2.dvd_mul.mp
    ((Nat.dvd_add_right px).mp py)).resolve_left
      (fun h => hp2.not_ge (Nat.le_of_dvd (by norm_num) h))⟩

/-- No loss on any net column above the square-root split, even on a mixed lag. -/
theorem large_net_kept (h2 : 2 ≤ b) {S : Finset ℕ}
    (hs : S ⊆ gapPrimes b N) (hp : p ∈ S) (hbig : N.sqrt < p) (f : ℕ → ℤ) :
    ownedPairs (headRows N b) S f p = (netRows (headRows N b) f p).offDiag := by
  have aux {i j q} (hi : i ∈ headRows N b) (hj : j ∈ headRows N b)
      (h : i < j) (hq : q ∈ S) (pi : p ∣ i) (pj : p ∣ j) (qi : q ∣ i) (qj : q ∣ j) :
      q ≤ p := by
    by_contra! hlt
    obtain ⟨d,hd,hu,he⟩ := short_half_distance h2 hi hj h
    have pd := (mem_filter.mp (pair_lag_dvd h2 (hs hp) he pi pj)).2
    have qd := (mem_filter.mp (pair_lag_dvd h2 (hs hq) he qi qj)).2
    have hc := (Nat.coprime_primes (mem_filter.mp (hs hp)).2 (mem_filter.mp (hs hq)).2).mpr hlt.ne
    have hh := Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd pd qd)
    exact (Nat.lt_succ_sqrt N).not_ge
      ((Nat.mul_le_mul hbig (hbig.trans hlt)).trans (hh.trans hu.le))
  apply filter_true_of_mem
  intro xy hxy q hq dx dy
  obtain ⟨a,c,e⟩ := mem_offDiag.mp hxy
  obtain ⟨u,up,_⟩ := net_row_mem a
  obtain ⟨v,vp,_⟩ := net_row_mem c
  rcases e.lt_or_gt with h|h
  · exact aux u v h hq up vp dx dy
  exact aux v u h hq vp up dy dx

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
