import LagPeerCount
import TurnLag
import TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {A : Finset ℕ} {N x y p z b : ℕ}

theorem lag_common_owner (hx : x ∈ unitShell 2 N) (hy : y ∈ unitShell 2 N)
    (hlt : y < x) (h : ¬ x.Coprime y) :
    ∃ p ∈ actualProperSources x, p ∣ y ∧ ∃ k, 1 ≤ k ∧ p*k < N ∧ x = y + 2*(p*k) := by
  obtain ⟨d,hd,he⟩ := lag_witness (dvd_refl 2) hy hx hlt
  obtain ⟨p,hp,hdx,hdy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpd : p ∣ d := by
    rw [he,Nat.dvd_add_right hdy] at hdx
    exact ((mem_filter.mp hy).2.of_dvd_left hdy).dvd_of_dvd_mul_left hdx
  have h0 := (mem_Ioc.mp hd).1
  have hN : d < N := by
    have hv := (mem_Ioc.mp (mem_filter.mp hy).1).1
    have hu := (mem_Ioc.mp (mem_filter.mp hx).1).2
    linarith only [he,hv,hu]
  have h1 := (Nat.le_of_dvd h0 hpd).trans hN.le
  obtain ⟨k,rfl⟩ := hpd
  exact ⟨p,(proper_read_on_shell (mem_filter.mp hx).1).mpr ⟨hp,h1,hdx⟩,hdy,k,
    Nat.pos_of_mul_pos_left h0,hN,he⟩

theorem lag_prime_no_peers (ha : A ⊆ unitShell 2 N) (hx : x ∈ A) (hp : x.Prime) :
    lagPeers A x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy,hl,hc⟩ := mem_filter.mp hy
  obtain ⟨p,hh,_⟩ := lag_common_owner (ha hx) (ha hy) hl hc
  rw [(actualProperSources_empty_iff_prime (shell_bounds (mem_filter.mp (ha hx)).1).1).mpr hp] at hh
  exact notMem_empty _ hh

theorem lag_owner_unique (hx : x ∈ shellSet N) (hr : isZRough z x)
    (hu : N*N+2*N < (z+1)^3) (hp : p ∈ actualProperSources x) :
    actualProperSources x = {p} := by
  have hq (a : ℕ) (ha : a ∈ actualProperSources x) : z < a := by
    obtain ⟨hh,_,hd⟩ := (proper_read_on_shell hx).mp ha
    exact above_bank_iff.mp hr a hh hd
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hp,fun q hh => ?_⟩
  by_contra hne
  have ht : 1 < (upperBand z x).card := one_lt_card.mpr
    ⟨q,mem_filter.mpr ⟨hh,hq q hh⟩,p,mem_filter.mpr ⟨hp,hq p hp⟩,hne⟩
  obtain ⟨a,ha⟩ := card_pos.mp (upper_pair_forces_lower hx ((mem_Ioc.mp hx).2.trans_lt hu) ht)
  exact (hq a (mem_filter.mp ha).1).not_ge (mem_filter.mp ha).2

theorem lag_column_read (ha : A ⊆ unitShell 2 N) (hx : x ∈ A)
    (hp : actualProperSources x = {p}) :
    lagPeers A x = (A.filter (p ∣ ·)).filter (· < x) := by
  have hh : p ∈ actualProperSources x := by rw [hp]; exact mem_singleton_self p
  obtain ⟨hpp,_,hd⟩ := (proper_read_on_shell (mem_filter.mp (ha hx)).1).mp hh
  refine Subset.antisymm ?_ (earlier_label_le_peers A hpp hd)
  intro y hy
  obtain ⟨hy,hl,hc⟩ := mem_filter.mp hy
  obtain ⟨q,hq,hdy,_⟩ := lag_common_owner (ha hx) (ha hy) hl hc
  rw [hp,mem_singleton] at hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hq ▸ hdy⟩,hl⟩

theorem lag_bounded_clock (hx : x ∈ unitShell 2 N) (hy : y ∈ unitShell 2 N)
    (hr : isZRough (icbrtNat (N*N+2*N)) x) (hb : N < (b+1)^3)
    (hlt : y < x) (h : ¬ x.Coprime y) :
    ∃ p ∈ actualProperSources x, p ∣ y ∧ ∃ k ∈ Icc 1 b, p*k < N ∧ x = y + 2*(p*k) := by
  obtain ⟨p,hp,hd,k,hk,hn,he⟩ := lag_common_owner hx hy hlt h
  obtain ⟨hh,_,hpx⟩ := (proper_read_on_shell (mem_filter.mp hx).1).mp hp
  have hc := above_bank_iff.mp hr p hh hpx
  refine ⟨p,hp,hd,k,mem_Icc.mpr ⟨hk,?_⟩,hn,he⟩
  exact le_of_not_gt fun ht => (paired_cube_cut hb).not_ge
    (by rw [mul_comm]; exact (Nat.mul_le_mul hc ht).trans hn.le)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
