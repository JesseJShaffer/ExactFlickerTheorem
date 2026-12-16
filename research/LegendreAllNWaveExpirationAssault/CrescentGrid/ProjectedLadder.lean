import ResidualRead
import ContactProjection
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x c : ℕ}

def earlyRows (N b : ℕ) := (headRows N b).filter fun x => 0 < earlyContacts N b x

theorem projected_row (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h1 : 1 ≤ b)
    (hx : x ∈ headRows N b) :
    (if 0 < gridCharge N x then 1 else 0 : ℕ) + (if x.Prime then 1 else 0) =
      (if shellBank N x = 1 then 1 else 0) + (if 0 < earlyContacts N b x then 1 else 0) := by
  have he := residual_read hb hz h1 hx
  by_cases hu : shellBank N x = 1
  · have h0 := early_vanishes_at_unit hb (h1.trans hz) hx hu
    simp only [ite_eq_left hu,h0,add_zero] at he
    simp only [ite_eq_left hu,h0,lt_self_iff_false,ite_false,add_zero]
    by_cases hg : gridCharge N x = 0
    · simpa [hg] using he
    rw [ite_eq_left (Nat.pos_of_ne_zero hg)]
    linarith only [he,Nat.pos_of_ne_zero hg,Nat.zero_le (if x.Prime then 1 else 0)]
  have hm := (mem_filter.mp hx).1
  have hp : ¬x.Prime := fun hp => hu ((unit_bank_rough hm).mpr
    (prime_clears_cut hm hp (grid_root_le N)))
  simp only [ite_eq_right hu,ite_eq_right hp,add_zero,zero_add] at he ⊢
  rw [he]

theorem projected_prime_balance (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h1 : 1 ≤ b) :
    (chargedRows N b).card + ((shellSet N).filter Nat.Prime).card =
      (headRows N (gridRoot N)).card + (earlyRows N b).card := by
  have he := sum_congr (s₁ := headRows N b) rfl (fun _ hx => projected_row hb hz h1 hx)
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at he
  have hp : (headRows N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [headRows,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,prime_clears_cut h.1 h.2 (hz.trans (grid_root_le N))⟩,h.2⟩⟩
  have hu : (headRows N b).filter (fun x => shellBank N x = 1) = headRows N (gridRoot N) := by
    ext x
    simp only [headRows,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,(unit_bank_rough h.1.1).mp h.2⟩
    rintro ⟨hm,hr⟩
    have hb' := PowerBitmapAndBackfillClock.above_bank_iff.mp hr
    exact ⟨⟨hm,PowerBitmapAndBackfillClock.above_bank_iff.mpr
      fun p h d => hz.trans_lt (hb' p h d)⟩,(unit_bank_rough hm).mpr hr⟩
  rw [hp,hu] at he
  exact he

theorem charged_rows_antitone (N : ℕ) : Antitone (chargedRows N) := by
  intro b c hbc x hx
  obtain ⟨hm,hg⟩ := mem_filter.mp hx
  obtain ⟨hi,hr⟩ := mem_filter.mp hm
  have he := PowerBitmapAndBackfillClock.above_bank_iff.mp hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,PowerBitmapAndBackfillClock.above_bank_iff.mpr
    fun p h d => hbc.trans_lt (he p h d)⟩,hg⟩

theorem projected_ladder_reduction
    (h : ∀ N : ℕ, 30 ≤ N → (chargedRows N (icbrtNat N)).card < (headRows N (gridRoot N)).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro n hn
  rcases lt_or_ge n 30 with hs | hs
  · exact FirstWave.first_thirty_shells hn hs
  have hz : icbrtNat n ≤ gridRoot n :=
    le_icbrtNat_of_cube_le ((icbrtNat_spec n).1.trans (by nlinarith))
  have h1 : 1 ≤ icbrtNat n := le_icbrtNat_of_cube_le (by rw [one_pow]; exact hn)
  have he := projected_prime_balance (icbrtNat_spec n).2 hz h1
  have hp : 0 < ((shellSet n).filter Nat.Prime).card := by
    linarith only [he,h n hs,Nat.zero_le (earlyRows n (icbrtNat n)).card]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨p,pp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
