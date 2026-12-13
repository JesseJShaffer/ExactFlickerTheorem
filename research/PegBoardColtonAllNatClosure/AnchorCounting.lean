module

public import RiemannHypothesis.Research.PegBoard.Oeis111291ColtonAsymptoticAndTail

public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open FlickerWaveform.EuclideanAnchorBridge

theorem bleV {x y : ℕ} : x.ble y = true ↔ x ≤ y := Iff.of_eq Nat.ble_eq

/-- Each leaf is one address. The tree combines adjoining anchor segments. -/
def anchorTree : ℕ → ℕ → ℕ → ℕ
  | 0,a,n => if n.beq 0 then 1 else a+1
  | h+1,a,n =>
    if n.ble 1 then if n.beq 0 then 1 else a+1 else
    Nat.lcm (anchorTree h a (n/2)) (anchorTree h (a+n/2) (n-n/2))

theorem half_room {n h : ℕ} (hn : n ≤ 2^(h+1)) :
    n/2 ≤ 2^h ∧ n-n/2 ≤ 2^h := by
  rw [pow_succ] at hn
  have hm := Nat.mod_add_div n 2
  have nn := Nat.zero_le (n%2)
  have hl := Nat.mod_lt n (by norm_num : 0 < 2)
  exact ⟨by linarith, Nat.sub_le_iff_le_add.mpr (by linarith)⟩

theorem anchor_tree_exact (h a n : ℕ) (hn : n ≤ 2^h) :
    Nat.lcm (lcmAnchorNat a) (anchorTree h a n) = lcmAnchorNat (a+n) := by
  induction h generalizing a n with
  | zero =>
    rw [pow_zero] at hn
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · simp [anchorTree]
    have : n = 1 := by linarith
    subst n
    rfl
  | succ h ih =>
    rw [anchorTree]
    split
    · rename_i hs
      rw [bleV] at hs
      rcases Nat.eq_zero_or_pos n with rfl|hp
      · simp
      have : n = 1 := by linarith
      subst n
      rfl
    · obtain ⟨hl,hr⟩ := half_room hn
      rw [← Nat.lcm_assoc, ih a _ hl, ih _ _ hr, add_assoc, Nat.add_sub_of_le (Nat.div_le_self n 2)]

theorem anchor_zero (h n : ℕ) (hn : n ≤ 2^h) : anchorTree h 0 n = lcmAnchorNat n := by
  simpa [lcmAnchorNat] using anchor_tree_exact h 0 n hn

theorem prime_above_anchor {p b : ℕ} (hp : p.Prime) (hb : b < p) : ¬p ∣ lcmAnchorNat b := by
  induction b with
  | zero => exact hp.not_dvd_one
  | succ b ih =>
    intro hd
    have h := dvd_trans hd (Nat.lcm_dvd_mul (lcmAnchorNat b) (b+1))
    rcases hp.dvd_mul.mp h with e | e
    · exact ih (by linarith) e
    exact hb.not_ge (Nat.le_of_dvd (Nat.succ_pos b) e)

theorem anchor_gate {p b : ℕ} (h : 1 < p) (hb : b < p) (hs : p ≤ b*b) :
    (p.gcd (lcmAnchorNat b)).beq 1 = true ↔ p.Prime := by
  rw [Nat.beq_eq]
  constructor
  · intro he
    by_contra hf
    have hm := Nat.minFac_sq_le_self (by linarith) hf
    have ht : p.minFac ≤ b := by nlinarith
    have hp := Nat.minFac_prime (show p ≠ 1 by linarith)
    have hdiv := Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_lcmAnchor_of_le hp.pos ht)
    rw [he] at hdiv
    exact hp.not_dvd_one hdiv
  · intro hp
    exact (hp.coprime_iff_not_dvd.mpr (prime_above_anchor hp hb)).gcd_eq_one

def gate (p : ℕ) : Bool :=
  if p.ble 2 then p.beq 2 else
  if p.ble 4 then (p.gcd 2).beq 1 else
  if p.ble 16 then (p.gcd 12).beq 1 else
  if p.ble 256 then (p.gcd 720720).beq 1 else
  if p.ble 65536 then (p.gcd (anchorTree 8 0 256)).beq 1 else
  (p.gcd (anchorTree 11 0 1027)).beq 1

theorem gate_read {p : ℕ} (hp : p ≤ 1054729) : gate p = true ↔ p.Prime := by
  unfold gate
  simp only [bleV]
  split
  · rw [Nat.beq_eq]
    exact ⟨fun he => he.symm ▸ Nat.prime_two, fun h => le_antisymm (by assumption) h.two_le⟩
  split
  · exact anchor_gate (b := 2) (by linarith) (by linarith) (by linarith)
  split
  · exact anchor_gate (b := 4) (by linarith) (by linarith) (by linarith)
  split
  · exact anchor_gate (b := 16) (by linarith) (by linarith) (by linarith)
  split
  · rw [anchor_zero 8 256 (by norm_num)]
    exact anchor_gate (by linarith) (by linarith) (by linarith)
  rw [anchor_zero 11 1027 (by norm_num)]
  exact anchor_gate (by linarith) (by linarith) (by linarith)

/-- Count only in the new segment (a,a+n]. -/
def primeBlock : ℕ → ℕ → ℕ → ℕ
  | 0,a,n => if n.beq 0 then 0 else if gate (a+1) then 1 else 0
  | h+1,a,n => if n.beq 0 then 0 else
    primeBlock h a (n/2) + primeBlock h (a+n/2) (n-n/2)

theorem prime_block_exact (h a n : ℕ) (hn : n ≤ 2^h) (hu : a+n ≤ 1054729) :
    a.primeCounting + primeBlock h a n = (a+n).primeCounting := by
  induction h generalizing a n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · simp [primeBlock]
    rw [pow_zero] at hn
    have : n = 1 := by linarith
    subst n
    have hs : a+1 ∉ a.primesLE := by simp [Nat.mem_primesLE]
    rw [primeBlock, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_succ]
    simp only [gate_read hu]
    rw [ite_eq_right (by simp : ¬ (1:ℕ).beq 0 = true)]
    split <;> simp [hs]
  | succ h ih =>
    rw [primeBlock]
    split
    · rename_i he
      rw [Nat.beq_eq] at he
      simp [he]
    obtain ⟨hl,hr⟩ := half_room hn
    have e : a+n/2+(n-n/2) = a+n := by
      rw [add_assoc, Nat.add_sub_of_le (Nat.div_le_self n 2)]
    rw [← add_assoc, ih a _ hl (by linarith [Nat.div_le_self n 2]), ih _ _ hr (by rwa [e]), e]

theorem count_ref_mono {a b : ℕ} (hab : a ≤ b) :
    countRefactorableNat a ≤ countRefactorableNat b :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hab))


end
end
end ExactFlickerTheorem.Research.PegBoard
