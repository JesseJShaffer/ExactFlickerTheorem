import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.Run42.PhysicalSupport

/-- The square horizon of a bank is not a pointwise strike. -/
def ProperFlicker (p x : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ p * p ≤ x

def HeadRough (q0 x : ℕ) : Prop :=
  ∀ t : ℕ, t.Prime → t ∣ x → q0 ≤ t

/-- A two-source intersection on a rough carrier requires a third prime factor,
    counted with multiplicity. No lower window boundary is needed. -/
theorem two_sources_force_cubic_onset {p q q0 x : ℕ}
    (hp : ProperFlicker p x) (hq : ProperFlicker q x) (hpq : p < q)
    (clear : HeadRough q0 x) : q * q0 * q0 ≤ x := by
  obtain ⟨v, hv⟩ := hp.2.1
  have hqv : q ∣ v := by
    have hd : q ∣ p * v := by rw [← hv]; exact hq.2.1
    rcases hq.1.dvd_mul.mp hd with h | h
    · exact False.elim (hpq.ne ((Nat.prime_dvd_prime_iff_eq hq.1 hp.1).mp h).symm)
    · exact h
  obtain ⟨u, hu⟩ := hqv
  have he : x = p * q * u := by rw [hv, hu, Nat.mul_assoc]
  have hu2 : 2 ≤ u := by
    by_contra h
    have hu1 : u ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
    have hx : x ≤ p * q := by
      rw [he]
      simpa using Nat.mul_le_mul_left (p * q) hu1
    exact (not_lt_of_ge (le_trans hq.2.2 hx)) (Nat.mul_lt_mul_of_pos_right hpq hq.1.pos)
  have hmin : u.minFac.Prime := Nat.minFac_prime (by linarith)
  have hdiv : u.minFac ∣ x := by
    rw [he]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd u) _
  have hqu : q0 ≤ u := le_trans (clear _ hmin hdiv) (Nat.minFac_le (by linarith))
  have hqp : q0 ≤ p := clear p hp.1 hp.2.1
  calc
    q * q0 * q0 = q0 * q * q0 := by ring
    _ ≤ p * q * u := Nat.mul_le_mul (Nat.mul_le_mul_right q hqp) hqu
    _ = x := he.symm

/-- Either member of a genuine intersection lies in the active cubic range. -/
theorem high_source_isolated {p q q0 x U : ℕ}
    (hp : ProperFlicker p x) (hq : ProperFlicker q x) (hne : p ≠ q)
    (clear : HeadRough q0 x) (top : x ≤ U) (high : U < p * q0 * q0) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hcap := two_sources_force_cubic_onset hp hq h clear
    have hmono := Nat.mul_le_mul_right q0 (Nat.mul_le_mul_right q0 (Nat.le_of_lt h))
    exact (not_lt_of_ge (le_trans hmono (le_trans hcap top))) high
  · exact (not_lt_of_ge (le_trans (two_sources_force_cubic_onset hq hp h clear) top)) high

/-- The surviving cofactor in an isolated source is prime. -/
theorem high_source_cofactor_prime {p u q0 U : ℕ}
    (hp : p.Prime) (onset : p ≤ u) (top : p * u ≤ U)
    (clear : HeadRough q0 (p * u)) (high : U < p * q0 * q0) : u.Prime := by
  have hu2 : 2 ≤ u := le_trans hp.two_le onset
  have hu : u < q0 * q0 := by
    by_contra h
    have hmul := Nat.mul_le_mul_left p (Nat.le_of_not_gt h)
    rw [← Nat.mul_assoc] at hmul
    exact (not_lt_of_ge (le_trans hmul top)) high
  by_contra hc
  have hmin : u.minFac.Prime := Nat.minFac_prime (by linarith)
  have hd : u.minFac ∣ p * u := dvd_mul_of_dvd_right (Nat.minFac_dvd u) p
  have hm := clear _ hmin hd
  have hs := Nat.minFac_sq_le_self (by linarith : 0 < u) hc
  rw [pow_two] at hs
  exact (not_lt_of_ge (le_trans (Nat.mul_le_mul hm hm) hs)) hu

/-- Masking a broad cover cannot charge positions outside the live carrier. -/
theorem masked_cover {α : Type} (R F V : Set α) (hf : F ⊆ V)
    (h : ∀ x ∈ R ∩ V, x ∈ F) : R ∩ V = R ∩ F := by
  ext x
  constructor
  · intro hx; exact ⟨hx.1, h x hx⟩
  · intro hx; exact ⟨hx.1, hf hx.2⟩

open scoped BigOperators

/-- Any explicit cut can upper-bound the unknown union. -/
theorem coupled_cut {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (I J : Finset ι) (T V : ι → Finset α) (k : ι → ℕ)
    (cover : ∀ i ∈ I, T i ⊆ V i) (cap : ∀ i ∈ I, (T i).card ≤ k i) :
    (I.biUnion T).card ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card := by
  have hs : I.biUnion T ⊆ (J.biUnion V) ∪ ((I \ J).biUnion T) := by
    intro x hx
    obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp hx
    apply Finset.mem_union.mpr
    by_cases hj : i ∈ J
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, hj, cover i hi hit⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hj⟩, hit⟩)
  calc
    (I.biUnion T).card ≤ ((J.biUnion V) ∪ ((I \ J).biUnion T)).card := Finset.card_le_card hs
    _ ≤ (J.biUnion V).card + ((I \ J).biUnion T).card := Finset.card_union_le _ _
    _ ≤ (J.biUnion V).card + ∑ i ∈ I \ J, (T i).card :=
      Nat.add_le_add_left (Finset.card_biUnion_le) _
    _ ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      exact le_min (cap i (Finset.mem_sdiff.mp hi).1)
        (Finset.card_le_card (cover i (Finset.mem_sdiff.mp hi).1))

/-- Four head-clear factors already exceed the upper wall. -/
theorem four_factor_exclusion (q0 a b c d u U : ℕ)
    (ha : q0 ≤ a) (hb : q0 ≤ b) (hc : q0 ≤ c) (hd : q0 ≤ d)
    (hu : 1 ≤ u) (wall : U < q0*q0*q0*q0) : U < a*b*c*d*u := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  have h' := Nat.mul_le_mul h hu
  exact lt_of_lt_of_le wall (by simpa using h')

/-- The high-source selector needs no multiplication by a zero polynomial. -/
def active (U b : ℕ) : ℕ := min 1 (U + 1 - b)

theorem active_before {U b : ℕ} (h : U < b) : active U b = 0 := by
  simp [active, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h)]

theorem active_after {U b : ℕ} (h : b ≤ U) : active U b = 1 := by
  have ht : 1 ≤ U + 1 - b := by
    have he : b + 1 ≤ U + 1 := Nat.add_le_add_right h 1
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using he)
  exact min_eq_left ht

/-- Algebra of a single balanced coalescence face. -/
theorem balanced_gap_energy (n r s : ℤ) :
    (n-r)*s*s + r*(s+1)*(s+1) = n*s*s + 2*r*s+r := by ring

end ExactFlickerTheorem.Research.Run42.PhysicalSupport
