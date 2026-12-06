import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run34.SignedWick

theorem signed_wick_soundness (S T : Finset ℕ) (w a : ℕ → ℚ)
    (rough : ℕ → ℚ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (ht : ∀ m ∈ S, (∑ d ∈ T, if d ∣ m then a d else 0) ≤ rough m) :
    (∑ m ∈ S, w m * (∑ d ∈ T, if d ∣ m then a d else 0))
    ≤ ∑ m ∈ S, w m * rough m :=
  Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (ht m hm) (hw m hm)

private theorem subtract_seams (n t : ℕ) (seams : Finset ℕ)
    (hs : seams ⊆ Finset.Ioo (n^2) ((n+(t+1))^2)) (hc : seams.card = t) :
    ((Finset.Ioo (n^2) ((n+(t+1))^2)) \ seams).card = 2*(t+1)*n+(t+1)*t := by
  rw [Finset.card_sdiff_of_subset hs, hc, Nat.card_Ioo]
  have h : (n+(t+1))^2 = n^2 + ((2*(t+1)*n+(t+1)*t+t)+1) := by ring
  rw [h]
  simp

theorem multishell_seam_excision_count (n t : ℕ) :
    (Finset.Ioo (n^2) ((n+(t+1))^2) \
      (Finset.Ioo n (n+(t+1))).image (fun j => j^2)).card =
      2*(t+1)*n+(t+1)*t := by
  have mono : StrictMono (fun j : ℕ => j^2) := by
    intro a b h
    nlinarith [Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h)]
  apply subtract_seams
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hj
    exact Finset.mem_Ioo.mpr ⟨mono lo, mono hi⟩
  · rw [Finset.card_image_of_injective _ mono.injective, Nat.card_Ioo]
    simp

theorem pure_prime_chain_cutoff {m n M : ℕ} (hm : 2 ≤ m)
    (hu : m < (n+M)^2) (hr : ∀ p, p.Prime → p ∣ m → n+M < p) :
    m.Prime := by
  by_contra hn
  have hne : m ≠ 1 := by linarith
  have h := hr m.minFac (Nat.minFac_prime hne) (Nat.minFac_dvd m)
  have hs := Nat.minFac_sq_le_self (show 0 < m by linarith) hn
  nlinarith [Nat.mul_self_le_mul_self (Nat.le_of_lt h)]

theorem cube_cutoff_forces_prime_or_semiprime {m u z a b c : ℕ}
    (hm : m ≤ u) (hz : u < z^3) (ha : z < a) (hb : z < b) (hc : z < c) :
    m ≠ a*b*c := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) hc.le
  nlinarith

end Saito.Run34.SignedWick
