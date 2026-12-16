import Goldbach.Research.LegendreShortGrid.ShortGridLadder
import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
variable {N b x : ℕ}

/-- Actual physical hits after removing the already-settled upper prime. -/
def netDivisors (N x : ℕ) :=
  if gridRoot N < shellBank N x then
    (squareRemovedAt N 0 x).filter (fun d => ¬d.Prime)
  else squareRemovedAt N 0 x

def netHits (N b : ℕ) :=
  (headRows N b).biUnion fun x => (netDivisors N x).image (Prod.mk x)

def chargedRows (N b : ℕ) := (headRows N b).filter fun x => 0 < gridCharge N x

def duplicateMarks (N b : ℕ) := ∑ x ∈ headRows N b, (gridCharge N x - 1)

theorem net_divisors_card (hx : x ∈ shellSet N) :
    (netDivisors N x).card = gridCharge N x := by
  have h := grid_charge_exact hx
  unfold netDivisors
  split
  · rename_i hg
    have hc := card_filter_add_card_filter_not (s := squareRemovedAt N 0 x) Nat.Prime
    rw [square_removed_primes (Nat.zero_le _),outer_digit_set hx,large_bank_clip hx hg] at hc
    linarith only [hc,h]
  rename_i hl
  have hn := (not_lt.mp hl).trans (grid_root_le N)
  simpa [residualInClip,hn.not_gt] using h.symm

theorem net_hit_read {d : ℕ} : (x,d) ∈ netHits N b ↔
    x ∈ headRows N b ∧ d ∈ netDivisors N x := by
  simp [netHits]

theorem net_hit_fiber (hx : x ∈ headRows N b) :
    ((netHits N b).filter fun e => e.1 = x).card = gridCharge N x := by
  have hf : ((netHits N b).filter fun e => e.1 = x) =
      (netDivisors N x).image (Prod.mk x) := by
    ext ⟨a,d⟩
    by_cases h : a = x
    · subst a
      simp [net_hit_read,hx]
    simp [h,Ne.symm h]
  rw [hf,card_image_of_injective _ (Prod.mk_right_injective x),net_divisors_card (mem_filter.mp hx).1]

theorem net_projection (N b : ℕ) : (netHits N b).image Prod.fst = chargedRows N b := by
  ext x
  rw [mem_image,chargedRows,mem_filter]
  constructor
  · rintro ⟨⟨y,d⟩,hd,rfl⟩
    obtain ⟨hy,hm⟩ := net_hit_read.mp hd
    exact ⟨hy,(card_pos.mpr ⟨_,hm⟩).trans_eq (net_divisors_card (mem_filter.mp hy).1)⟩
  rintro ⟨hx,hp⟩
  rw [←net_divisors_card (mem_filter.mp hx).1] at hp
  obtain ⟨d,hd⟩ := card_pos.mp hp
  exact ⟨(x,d),net_hit_read.mpr ⟨hx,hd⟩,rfl⟩

theorem projected_balance (N b : ℕ) :
    remainingGrid N b = (chargedRows N b).card + duplicateMarks N b := by
  have h := (source_multiplicity_balance (netHits N b) Prod.fst).2
  dsimp only at h
  rw [net_projection] at h
  have hv (x : ℕ) (hx : x ∈ chargedRows N b) := net_hit_fiber (mem_filter.mp hx).1
  rw [sum_congr rfl hv,sum_congr rfl (fun x hx => congrArg (· - 1) (hv x hx))] at h
  unfold chargedRows at h
  rw [sum_filter_of_ne (fun _ _ hh => Nat.pos_of_ne_zero hh),
    sum_filter_of_ne (fun _ _ hh => Nat.pos_of_ne_zero (fun he => hh (by rw [he]; rfl)))] at h
  exact h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
