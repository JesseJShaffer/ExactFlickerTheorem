module

public import RiemannHypothesis.Research.ColtonClosure.AnchorCounting

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open FlickerWaveform.EuclideanAnchorBridge

def PsiBounds (x : ℝ) := 957/1000 * x - 4 ≤ ψ x ∧ ψ x ≤ 2087/2000 * x

def PsiPrefix (a u : ℕ) :=
  lcmAnchorNat a = u ∧ ∀ x : ℝ, 1 ≤ x → x < (a:ℝ)+1 → PsiBounds x

theorem initial_anchor : PsiPrefix 0 1 :=
  ⟨rfl, fun _ h k => False.elim (by push_cast at k; linarith)⟩


theorem lowBit {t k : ℕ} (ht : 0 < t) (h : 1 <<< k ≤ t*t) :
    693147 * (k : ℝ) ≤ 2000000*log (t:ℝ) := by
  rw [Nat.shiftLeft_eq,one_mul] at h
  have a := Real.log_le_log (by positivity)
    (show (2:ℝ)^k ≤ (t:ℝ)*t by exact_mod_cast h)
  rw [log_pow, log_mul (by positivity) (by positivity)] at a
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) k]

theorem highBit {t k : ℕ} (ht : 0 < t) (h : t*t ≤ 1 <<< k) :
    2000000*log (t:ℝ) ≤ 693148 * (k : ℝ) := by
  rw [Nat.shiftLeft_eq,one_mul] at h
  have a := Real.log_le_log (by positivity)
    (show (t:ℝ)*t ≤ 2^k by exact_mod_cast h)
  rw [log_pow, log_mul (by positivity) (by positivity)] at a
  nlinarith [log_two_lt_d9,Nat.cast_nonneg (α := ℝ) k]

def psiTest (a b u v k l : ℕ) : Bool :=
  let t := if b.beq (a+1) then v else u
  (a+1).ble b && (1914000*b).ble (693147*k+6000000) &&
    (693148*l).ble (2087000*(a+1)) && (1 <<< k).ble (t*t) && (v*v).ble (1 <<< l)

theorem psi_advance {a u : ℕ} (h : PsiPrefix a u) (b w k l : ℕ)
    (hw : (anchorTree 14 a (b-a)).beq w = true)
    (test : ((b-a).ble 16384 && psiTest a b u (Nat.lcm u w) k l) = true) :
    PsiPrefix b (Nat.lcm u w) := by
  rw [Nat.beq_eq] at hw
  simp only [Bool.and_eq_true,psiTest,bleV,Nat.beq_eq] at test
  obtain ⟨hs,⟨⟨⟨hab,hlo⟩,hhi⟩,h1⟩,h2⟩ := test
  have ha : a ≤ b := by linarith
  have hb := anchor_tree_exact 14 a (b-a) hs
  rw [Nat.add_sub_of_le ha, hw, h.1] at hb
  refine ⟨hb.symm,?_⟩
  intro x hx hx'
  rcases lt_or_ge x ((a:ℝ)+1) with he|he
  · exact h.2 x hx he
  have hu := lcmAnchorNat_pos a
  have hv := lcmAnchorNat_pos b
  rw [h.1] at hu
  rw [← hb] at hv
  have nf : ⌊x⌋₊ ≤ b := Nat.le_of_lt_succ (Nat.floor_lt (by linarith) |>.mpr (by simpa using hx'))
  have hn := Nat.floor_le (by linarith : 0 ≤ x)
  have hs' := Nat.lt_floor_add_one x
  have ht : a+1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using he)
  have lo : ∀ i t : ℕ, lcmAnchorNat i = t → i ≤ ⌊x⌋₊ → 0 < t →
      1 <<< k ≤ t*t → 957/1000 * x - 4 ≤ ψ x := by
    intro i t hk hkn htp hl
    have pm := psi_mono (show (i:ℝ) ≤ x from (Nat.cast_le.mpr hkn).trans hn)
    rw [chebyshev_psi_eq_log_lcmAnchor, lcmAnchor, hk] at pm
    have hh : 1914000*(b:ℝ) ≤ 693147*(k:ℝ)+6000000 := by exact_mod_cast hlo
    linarith [lowBit htp hl]
  constructor
  · split at h1
    · rename_i eq
      exact lo b _ hb.symm (le_trans eq.le ht) hv h1
    · exact lo a _ h.1 (by linarith) hu h1
  · have pm := psi_mono (Nat.cast_le (α := ℝ) |>.mpr nf)
    rw [← psi_eq_psi_coe_floor,chebyshev_psi_eq_log_lcmAnchor, lcmAnchor,← hb] at pm
    have hh : 693148*(l:ℝ) ≤ 2087000*((a:ℝ)+1) :=
      by exact_mod_cast hhi
    linarith [highBit hv h2]

end
end
end ExactFlickerTheorem.Research.PegBoard
