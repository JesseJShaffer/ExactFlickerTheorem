module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith.Frontend

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WaveSegmentDiscrepancyToPrimeFloor

@[expose] public section

def window (a L : ℕ) : Finset ℕ := (Finset.range (a + L)).filter (a ≤ ·)

def medium (a L : ℕ) : Finset ℕ :=
  (window a L).filter (fun v => v < v.minFac ^ 2 ∨ L < v.minFac)

noncomputable def tailBank (a L N h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun q => q.Prime ∧ L < q ∧
    ∃ v ∈ window a L, ∃ u : ℕ, v = q * u ∧ ∀ p : ℕ, p.Prime → p ≤ h → ¬ p ∣ u)

private theorem ordered_hit {a L q x y : ℕ} (ax : a ≤ x) (yt : y < a + L)
    (large : L < q) (qx : q ∣ x) (qy : q ∣ y) (xy : x ≤ y) : x = y := by
  by_contra h
  have gap : 0 < y - x := Nat.sub_pos_of_lt (lt_of_le_of_ne xy h)
  have lower := Nat.add_le_add_left (Nat.le_of_dvd gap (Nat.dvd_sub qy qx)) x
  have width : x + (y - x) = y := by rw [Nat.add_comm, Nat.sub_add_cancel xy]
  rw [width] at lower
  exact (Nat.not_le_of_gt (lt_of_lt_of_le yt (Nat.add_le_add ax large.le))) lower

private theorem win_bounds {a L v : ℕ} (hv : v ∈ window a L) : a ≤ v ∧ v < a + L :=
  ⟨(Finset.mem_filter.mp hv).2, Finset.mem_range.mp (Finset.mem_filter.mp hv).1⟩

private theorem owner_bounds {a L N v : ℕ} (ha : 2 ≤ a) (top : a+L ≤ (N+1)^2)
    (hv : v ∈ medium a L) (hc : ¬ v.Prime) :
    L < v.minFac ∧ v.minFac ≤ N := by
  obtain ⟨win, test⟩ := Finset.mem_filter.mp hv
  have sides := win_bounds win
  have sq := Nat.minFac_sq_le_self (lt_of_lt_of_le Nat.zero_lt_two (ha.trans sides.1)) hc
  refine ⟨test.resolve_left (not_lt.mpr sq), ?_⟩
  by_contra hn
  have power := Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_not_ge hn)) 2
  exact (not_lt.mpr power) (sq.trans_lt (sides.2.trans_le top))

theorem physical_budget (a L N h : ℕ) (ha : 2 ≤ a) (top : a+L ≤ (N+1)^2)
    (head : h ≤ L) :
    (medium a L).card ≤ ((window a L).filter Nat.Prime).card + (tailBank a L N h).card := by
  classical
  let C := (medium a L).filter (fun v => ¬ v.Prime)
  have incl : C.image Nat.minFac ⊆ tailBank a L N h := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hv
    have win := (Finset.mem_filter.mp hm).1
    obtain ⟨large, limit⟩ := owner_bounds ha top hm hc
    have vge := ha.trans (win_bounds win).1
    have vn : v ≠ 1 := ne_of_gt (lt_of_lt_of_le Nat.one_lt_two vge)
    obtain ⟨u, hu⟩ := Nat.minFac_dvd v
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le limit),
      Nat.minFac_prime vn, large, v, win, u, hu, ?_⟩
    intro p hp ph pd
    have uv : u ∣ v := ⟨v.minFac, hu.trans (Nat.mul_comm _ _)⟩
    have pv : p ∣ v := dvd_trans pd uv
    exact (not_le.mpr (lt_of_le_of_lt (ph.trans head) large)) (Nat.minFac_le_of_dvd hp.two_le pv)
  have inj : Set.InjOn Nat.minFac (C : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨xm, xc⟩ := Finset.mem_filter.mp hx
    obtain ⟨ym, _⟩ := Finset.mem_filter.mp hy
    have xs := win_bounds (Finset.mem_filter.mp xm).1
    have ys := win_bounds (Finset.mem_filter.mp ym).1
    have xl := (owner_bounds ha top xm xc).1
    have yd : x.minFac ∣ y := eq ▸ Nat.minFac_dvd y
    rcases le_total x y with hxy | hyx
    · exact ordered_hit xs.1 ys.2 xl (Nat.minFac_dvd x) yd hxy
    · exact (ordered_hit ys.1 xs.2 xl yd (Nat.minFac_dvd x) hyx).symm
  have cb : C.card ≤ (tailBank a L N h).card := calc
    C.card = (C.image Nat.minFac).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := Finset.card_le_card incl
  have primes : (medium a L).filter Nat.Prime ⊆ (window a L).filter Nat.Prime := by
    intro v hmem
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hp⟩
  calc
    (medium a L).card = ((medium a L).filter Nat.Prime).card + C.card :=
      (Finset.card_filter_add_card_filter_not (s := medium a L) Nat.Prime).symm
    _ ≤ _ := Nat.add_le_add (Finset.card_le_card primes) cb

theorem discrepancy_to_prime_floor (a L N h m : ℕ) (ha : 2 ≤ a)
    (top : a+L ≤ (N+1)^2) (head : h ≤ L)
    (r c dr dc : ℚ) (supply : ((medium a L).card : ℚ) = r + dr)
    (charge : ((tailBank a L N h).card : ℚ) = c + dc)
    (margin : (m : ℚ) + |dr| + |dc| ≤ r - c) :
    m ≤ ((window a L).filter Nat.Prime).card := by
  have budget := physical_budget a L N h ha top head
  have priced : ((medium a L).card : ℚ) ≤
      (((window a L).filter Nat.Prime).card : ℚ) + ((tailBank a L N h).card : ℚ) := by
    exact_mod_cast budget
  have result : (m : ℚ) ≤ (((window a L).filter Nat.Prime).card : ℚ) := by
    linarith only [priced, supply, charge, margin, neg_abs_le dr, le_abs_self dc]
  exact_mod_cast result

end

end ExactFlickerTheorem.RiemannHypothesis.Research.WaveSegmentDiscrepancyToPrimeFloor
