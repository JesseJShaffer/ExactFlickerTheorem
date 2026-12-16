import CutMarks
import PowerHalf
import MirrorDigits
import PowerSubsets

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}
variable {c d : ℕ}

theorem later_antitone (hcd : c ≤ d) : laterBlocks N d x ⊆ laterBlocks N c x := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ha,hcd.trans_lt hb⟩

theorem constant_cut (hi : x ∈ shellSet N) (hcd : c ≤ d)
    (he : laterBlocks N d x = laterBlocks N c x) : cutMarks N c x = cutMarks N d x := by
  ext T
  simp only [cutMarks,mem_filter]
  refine and_congr_right fun ht => ⟨fun h p hp => (h p hp).trans hcd, fun h p hp => ?_⟩
  apply le_of_not_gt
  intro hlt
  have hs : p ∈ laterBlocks N c x := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mp (mem_filter.mp ht).1 hp,source_at_most hi ht hp⟩,hlt⟩
  rw [←he] at hs
  exact (h p hp).not_gt (mem_filter.mp hs).2

theorem short_cut_gain (hi : x ∈ shellSet N) (hcd : c ≤ d) :
    cutBalance N c x ≤ cutBalance N d x ∧
    cutBalance N d x - cutBalance N c x ≤
      2 * (((laterBlocks N c x).card:ℤ) - (laterBlocks N d x).card) := by
  obtain he|he := (later_antitone (N:=N) (x:=x) hcd).eq_or_ssubset
  · simp [cutBalance,cutBit,constant_cut hi hcd he,he]
  have hs : ((laterBlocks N d x).card:ℤ)+1 ≤ (laterBlocks N c x).card :=
    by exact_mod_cast card_lt_card he
  have hh (t : ℕ) : cutBit N t x ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  unfold cutBalance
  constructor <;> linarith only [hs,hh c,hh d,Nat.zero_le (cutBit N c x),Nat.zero_le (cutBit N d x)]

theorem crossed_le_later (hi : x ∈ shellSet N) :
    crossedBit N c x ≤ (laterBlocks N c x).card := by
  rcases (crossedMarks N c x).eq_empty_or_nonempty with he|⟨T,ht⟩
  · simp [crossedBit,he]
  obtain ⟨p,_,hp⟩ := later_witness hi ht
  exact (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num : 0 < 2))).trans (card_pos.mpr ⟨_,hp⟩)

theorem cut_reserve_identity (hi : x ∈ shellSet N) (h2 : 2 ≤ x) :
    cutBalance N c x + ((laterBlocks N c x).card:ℤ) - crossedBit N c x =
      if smallOmega x = 1 then 1 else 0 := by
  rw [cutBalance,cut_bits_exact hi h2]
  push_cast
  split <;> ring


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
