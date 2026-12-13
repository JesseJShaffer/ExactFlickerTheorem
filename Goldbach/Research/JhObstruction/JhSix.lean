module

public import Goldbach.Research.JhObstruction.JhCapacity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

theorem six_floor : PrefixFloor 6 5 := by
  intro p hp hn
  by_contra h
  have hlt : p < 5 := lt_of_not_ge h
  have hlo := hp.two_le
  interval_cases p
  · exact hn (by norm_num)
  · exact hn (by norm_num)
  · norm_num at hp

theorem six_bank_below_square {p : ℕ} (hp : p ∈ sourceBank 5 120) :
    p = 5 ∨ p = 7 := by
  obtain ⟨ha,hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ha
  have hu' : p < 11 := by have := Nat.le_sqrt.mp hu; nlinarith
  interval_cases p <;> norm_num at hpr <;> norm_num

theorem six_lane_odd {x : ℕ} (hx : x.Coprime 6) : x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact False.elim (outside_prefix hx Nat.prime_two (Nat.dvd_of_mod_eq_zero h) (by norm_num))
  · exact h

/-- The only possible first-owner sevens before 90 are 7·7 and 7·11. -/
theorem six_early_shadow {t x : ℕ} (hx : x ∈ board 6 t 1)
    (hl : x < 90) (hc : IsProperComposite x) : 5 ∣ x ∨ x = 49 ∨ x = 77 := by
  have ha := (actual_owner (by norm_num : 0 < 6) six_floor hx hc
    (show x ≤ 120 by linarith)).1
  rcases six_bank_below_square ha with he | he
  · left
    rw [← he]
    exact Nat.minFac_dvd x
  · right
    have hprod := lpfOf_mul_lpfCofactor x
    have hlo := (composite_lpfOf_le_lpfCofactor hc).2.1
    rw [he] at hprod hlo
    have hcop : (lpfCofactor x).Coprime 6 :=
      Nat.Coprime.of_dvd_left ⟨7, by rw [mul_comm]; exact hprod.symm⟩ (Finset.mem_filter.mp hx).2
    generalize lpfCofactor x = u at *
    have hu : u ≤ 12 := by linarith
    interval_cases u
    · left; linarith
    · norm_num [Nat.Coprime] at hcop
    · norm_num [Nat.Coprime] at hcop
    · norm_num [Nat.Coprime] at hcop
    · right; linarith
    · norm_num [Nat.Coprime] at hcop

theorem six_live_before_fifteen (t : ℕ) (ht : 1 ≤ t) (hlt : t < 15) :
    ¬ Blocked 6 t 1 := by
  intro hb
  have h : ∀ x ∈ board 6 t 1, IsProperComposite x :=
    (blocked_iff_board (by norm_num) ht (.inl (by norm_num))).mp hb
  have h1 : t * 6 + 1 ∈ board 6 t 1 := by
    simpa using address_mem (t := t) (i := 0) (h := 1) (by norm_num)
      (one_mem_prefixCoset (A := 6) (by norm_num))
  have h5 : t * 6 + 5 ∈ board 6 t 1 := by
    simpa using address_mem (W := 6) (r := 5) (t := t) (i := 0) (h := 1) (by norm_num)
      (by norm_num [unitResidueFinset,Nat.Coprime])
  have hx := h _ h1
  have hy := h _ h5
  rcases six_early_shadow h1 (by linarith) hx with ha | ha | ha
  · rcases six_early_shadow h5 (by linarith) hy with hd | hd | hd
    · have he := Operations.OvercomingSelbergParity.osp02_preclipped_cell_transpose_cap
        (by norm_num : 5 % 2 = 1) (six_lane_odd (Finset.mem_filter.mp h1).2)
        (six_lane_odd (Finset.mem_filter.mp h5).2) ha hd (by linarith)
        (by rw [Nat.add_sub_add_left]; norm_num)
      linarith
    · have hh := congrArg (fun a => a % 6) hd
      norm_num [Nat.add_mod, Nat.mul_mod] at hh
    · apply hx.2
      change Nat.Prime (t * 6 + 1)
      rw [show t * 6 + 1 = 73 by linarith]
      norm_num
  · apply hy.2
    change Nat.Prime (t * 6 + 5)
    rw [show t * 6 + 5 = 53 by linarith]
    norm_num
  · have hh := congrArg (fun a => a % 6) ha
    norm_num [Nat.add_mod, Nat.mul_mod] at hh

/-- The two eligible slots 91 and 95 are 7·13 and 5·19. -/
theorem six_first_single : Jh 6 1 = 15 := by
  refine Jh_eq_of_first (by norm_num) (by norm_num) (by norm_num) ?_ six_live_before_fifteen
  intro x hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  interval_cases x <;> norm_num

def threeSlots (t : ℕ) : Finset ℕ := {t * 6 + 1, t * 6 + 5, t * 6 + 7}

theorem three_slots_card (t : ℕ) : (threeSlots t).card = 3 := by
  unfold threeSlots
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
  simp

theorem three_slots_in_board (t : ℕ) : threeSlots t ⊆ board 6 t 2 := by
  intro x hx
  simp only [threeSlots, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · simpa using address_mem (t := t) (i := 0) (h := 2) (by norm_num)
      (one_mem_prefixCoset (A := 6) (by norm_num))
  · simpa using address_mem (W := 6) (r := 5) (t := t) (i := 0) (h := 2) (by norm_num)
      (by norm_num [unitResidueFinset,Nat.Coprime])
  · rw [show t * 6 + 7 = (t + 1) * 6 + 1 by ring]
    exact address_mem (by norm_num) (one_mem_prefixCoset (by norm_num))

theorem three_slots_range {x t : ℕ} (hx : x ∈ threeSlots t) :
    t * 6 + 1 ≤ x ∧ x ≤ t * 6 + 7 := by
  simp only [threeSlots, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> constructor <;> linarith

/-- Before wave 19 the cross-boundary set of offsets 1,5,7 has three
addresses, two possible owners, and capacity one for each owner. -/
theorem six_live_pair_before_nineteen (t : ℕ) (ht : 1 ≤ t) (hlt : t < 19) :
    ¬ Blocked 6 t 2 := by
  have hs := three_slots_in_board t
  have hu : ∀ x ∈ threeSlots t, x ≤ 120 := by
    intro x hx
    linarith [(three_slots_range hx).2]
  apply deficit_survives (by norm_num) ht six_floor (by norm_num) hs hu (fun _ => 1)
  · intro p hp
    have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have ho : p % 2 = 1 :=
      Nat.odd_iff.mp ((Finset.mem_filter.mp hp).2.odd_of_ne_two (by linarith))
    apply narrow_owner_capacity ho (fun _ hx => six_lane_odd (Finset.mem_filter.mp (hs hx)).2)
    intro x hx y hy
    have hd : y ≤ x + 6 := by linarith [(three_slots_range hx).1,(three_slots_range hy).2]
    exact (Nat.sub_le_iff_le_add'.mpr hd).trans_lt (by linarith)
  · have hsub : sourceBank 5 120 ⊆ ({5,7} : Finset ℕ) := by
      intro p hp
      simpa only [Finset.mem_insert,Finset.mem_singleton] using six_bank_below_square hp
    have hs2 : (sourceBank 5 120).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by simp)
    rw [three_slots_card]
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => min_le_left _ _)) ?_
    simpa using Nat.lt_succ_of_le hs2

/-- The first pair begins at the odd wave index 19. Its four eligible
slots are 115, 119, 121 and 125, including the first 11-square. -/
theorem six_first_dual : Jh 6 2 = 19 := by
  refine Jh_eq_of_first (by norm_num) (by norm_num) (by norm_num) ?_ six_live_pair_before_nineteen
  intro x hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  interval_cases x <;> norm_num

end

end ExactFlickerTheorem.Research.FirstWave
