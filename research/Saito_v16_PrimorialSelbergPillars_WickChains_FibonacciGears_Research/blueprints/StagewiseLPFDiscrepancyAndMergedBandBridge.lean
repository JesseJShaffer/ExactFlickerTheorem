import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Saito.Run33.Owners

theorem phase_prior (r T C P B H S : ℤ) (t : T=P+H) (c : C=S+B) :
    (r*T-C)-(r*P-B)=r*H-S := by
  rw [t,c]
  ring

theorem stage (r S H after delta : ℤ)
    (hd : delta=r*H-S) (hs : after=S-H) :
    r*after=(r-1)*S-delta := by
  rw [hd,hs]
  ring

def survivors (s : ℤ) : List ℤ → ℤ
  | [] => s
  | h :: hs => survivors (s-h) hs

theorem telescope (s : ℤ) (hs : List ℤ) :
    survivors s hs + hs.sum = s := by
  induction hs generalizing s with
  | nil => simp [survivors]
  | cons h tail ih =>
    simp only [survivors,List.sum_cons]
    linarith [ih (s-h)]

theorem merged_cap {g₁ g₂ h₁ h₂ c : ℚ}
    (hL : g₁ ≤ c*h₁) (hR : g₂ ≤ c*h₂) :
    g₁+g₂ ≤ c*(h₁+h₂) := by
  rw [mul_add]
  exact add_le_add hL hR

theorem four_step_escape {a b q : ℕ} (cop : Nat.Coprime a b)
    (hp : q.Prime) (hn : q ≠ 2) (h : q ∣ a+2*b) :
    ¬ q ∣ 2*(a+3*b) := by
  intro endHit
  have htwo : ¬ q ∣ 2 := by
    intro hq
    exact hn (le_antisymm (Nat.le_of_dvd (by norm_num) hq) hp.two_le)
  have k := (hp.dvd_mul.mp endHit).resolve_left htwo
  have hz : (q:ℤ) ∣ (a:ℤ)+2*(b:ℤ) := by exact_mod_cast h
  have kz : (q:ℤ) ∣ (a:ℤ)+3*(b:ℤ) := by exact_mod_cast k
  have hbz : (q:ℤ) ∣ (b:ℤ) := by
    have sub := Int.dvd_sub kz hz
    convert sub using 1 <;> ring
  have h2bz : (q:ℤ) ∣ 2*(b:ℤ) := dvd_mul_of_dvd_right hbz 2
  have haz : (q:ℤ) ∣ (a:ℤ) := by
    have sub := Int.dvd_sub hz h2bz
    convert sub using 1 <;> ring
  have ha : q ∣ a := by exact_mod_cast haz
  have hb : q ∣ b := by exact_mod_cast hbz
  have o := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at o
  exact hp.not_dvd_one o

end Saito.Run33.Owners
