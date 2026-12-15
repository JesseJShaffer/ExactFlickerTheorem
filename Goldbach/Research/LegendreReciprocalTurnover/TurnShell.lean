import Goldbach.Research.LegendreReciprocalTurnover.TurnMoments
import Goldbach.Research.LegendreReciprocalTurnover.TurnWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalWaveRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {W N b x t h : ℕ} {A K : Finset ℕ}

/-- This reads twice the terminal count. The two orderings of a distinct
    pair have the same sign. The two diagonal occurrences are merged. -/
def turnRead (N b : ℕ) (A : Finset ℕ) :=
  let B := A.filter (isZRough b)
  let S := gapPrimes b N.sqrt
  let f := tileValue N
  2*(∑ x ∈ B, f x) + strikeJoint f B S - 3*strikeLinear f B S

theorem turn_count (ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x)
    (hb : b ≤ N.sqrt) (ht : N < (b+1)^3) :
    turnRead N b A = 2*(((A.filter Nat.Prime).card):ℤ) := by
  let B := A.filter (isZRough b)
  let S := gapPrimes b N.sqrt
  have he : unstruck B S = A.filter (isZRough N.sqrt) := head_transfer A hb
  have hs : ∑ x ∈ unstruck B S, tileValue N x = ((A.filter Nat.Prime).card:ℤ) := by
    rw [he,sum_filter,←sum_boole]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hx,ho⟩ := ha u hu
    by_cases hr : isZRough N.sqrt u
    · rw [ite_eq_left hr,terminal_tile_read hx ho hr]
    have hn : ¬ u.Prime := by
      intro hp
      apply hr
      apply above_bank_iff.mpr
      intro p pp hd
      rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp hd]
      exact (Nat.sqrt_le_self N).trans_lt (lt_of_le_of_lt (by nlinarith) (mem_Ioc.mp hx).1)
    rw [ite_eq_right hr,ite_eq_right hn]
  have hh := quadratic_read (A := B) (S := S) (tileValue N)
    (fun u hu => tile_depth (ha u (mem_filter.mp hu).1).1 (Subset.refl _) ht)
  rw [hs] at hh
  change 2*(∑ u ∈ B, tileValue N u) + strikeJoint (tileValue N) B S -
    3*strikeLinear (tileValue N) B S = _
  linarith

theorem board_turn_read (hw : 0 < W) (hW : 2 ∣ W)
    (hf : board W t h ⊆ shellSet N) (hb : b ≤ N.sqrt) (ht : N < (b+1)^3) :
    turnRead N b (board W t h) = 2*(blockPure W t h : ℤ) := by
  rw [turn_count (N := N) (fun x hx => ⟨hf hx,
    Nat.coprime_two_right.mp ((mem_filter.mp hx).2.of_dvd_right hW)⟩) hb ht]
  have hr := screened_prime_read hw hf (Nat.zero_le N)
  have e : (board W t h).filter (isZRough 0) = board W t h :=
    filter_true_of_mem fun x _ => above_bank_iff.mpr (fun _ hp _ => hp.pos)
  rw [e] at hr
  rw [hr]

theorem cube_turn_count (hn : 2 ≤ N) :
    turnRead N (icbrtNat N) (unitShell 2 N) =
      2*(((shellSet N).filter Nat.Prime).card:ℤ) := by
  have h := icbrtNat_spec N
  have h1 : 1 ≤ icbrtNat N := le_icbrtNat_of_cube_le (by norm_num; linarith)
  have hl : icbrtNat N ≤ N.sqrt := Nat.le_sqrt.mpr
    (le_trans (by rw [pow_succ,sq]; exact Nat.le_mul_of_pos_right _ h1) h.1)
  rw [turn_count (N := N) (A := unitShell 2 N) (fun x hx => ⟨(mem_filter.mp hx).1,
    Nat.coprime_two_right.mp (mem_filter.mp hx).2⟩) hl h.2]
  have he : (unitShell 2 N).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext u
    simp only [unitShell,mem_filter]
    refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
    have hg := (mem_Ioc.mp e.1).1
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (e.2.eq_two_or_odd.resolve_left (by nlinarith)))
  rw [he]

theorem opposite_clocks (hn : 2 ≤ N) (hk : ∀ i ∈ K, 1 ≤ i) (hne : K.Nonempty) :
    2*(∑ i ∈ K, ((orderWindow N i).card:ℤ)) =
      2*((K.biUnion (orderWindow N)).card:ℤ) +
      ((K.card-1:ℕ):ℤ)*turnRead N (icbrtNat N) (unitShell 2 N) := by
  have he := congrArg (Nat.cast : ℕ → ℤ)
    (window_total (show 1 ≤ N by linarith) hk hne)
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_mul] at he
  rw [he,cube_turn_count hn]
  ring

theorem shell_turn_iff (hn : 2 ≤ N) :
    ShellPrime N ↔ 0 < turnRead N (icbrtNat N) (unitShell 2 N) := by
  rw [cube_turn_count hn, mul_pos_iff_of_pos_left (by norm_num : (0:ℤ) < 2),
    Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨p,hp,h1,h2⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,by nlinarith⟩,hp⟩⟩
  rintro ⟨p,hp⟩
  obtain ⟨hx,pp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  exact ⟨p,pp,hl,by nlinarith⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
