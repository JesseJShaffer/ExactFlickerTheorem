import ExteriorFloor
import SignedCrest
import ShellOctaves
import PowerChange
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Descending label transport with b unpaired debits. A credit at price
p can pay one debit at any price q ≤ p. A surplus travels to smaller labels. -/
theorem descending_product {S : Finset ℕ} {M b : ℕ} (f g : ℕ → ℕ)
    (hm : 0 < M) (hs : ∀ p ∈ S, 0 < p ∧ p ≤ M)
    (hh : ∀ p ∈ S, (∑ q ∈ S with p ≤ q, f q) ≤ (∑ q ∈ S with p ≤ q, g q) + b) :
    ∏ p ∈ S, p ^ f p ≤ M^b * ∏ p ∈ S, p ^ g p := by
  induction S using Finset.induction_on_max generalizing M b with
  | empty => simpa using (show 1 ≤ M^b from pow_pos hm b)
  | insert a S top ih =>
    have ha : a ∉ S := fun e => (top a e).false
    obtain ⟨hp,hu⟩ := hs a (mem_insert_self _ _)
    have hav (p : ℕ) : a ∉ S.filter (p ≤ ·) := fun h => ha (mem_filter.mp h).1
    have shift (p : ℕ) (hpa : p ≤ a) (h : p ∈ insert a S) :
        f a + (∑ q ∈ S with p ≤ q, f q) ≤
        g a + (∑ q ∈ S with p ≤ q, g q) + b := by
      have ht := hh p h
      rw [filter_insert,ite_eq_left hpa,sum_insert (hav p),sum_insert (hav p)] at ht
      exact ht
    have hfee : f a ≤ g a + b := by
      have he : S.filter (a ≤ ·) = ∅ :=
        eq_empty_of_forall_notMem fun _ h =>
          (top _ (mem_filter.mp h).1).not_ge (mem_filter.mp h).2
      simpa only [he,sum_empty,add_zero] using shift a le_rfl (mem_insert_self _ _)
    let c := g a + b - f a
    have hd : f a + c = g a + b := Nat.add_sub_of_le hfee
    have ht := ih (b := c) hp (fun p h => ⟨(hs p (mem_insert_of_mem h)).1,(top p h).le⟩)
      (fun p h => by linarith only [hd,shift p (top p h).le (mem_insert_of_mem h)])
    rw [prod_insert ha,prod_insert ha]
    calc
      _ ≤ a^(f a)*(a^c * ∏ p ∈ S, p^g p) := Nat.mul_le_mul_left _ ht
      _ = a^b * (a^(g a) * ∏ p ∈ S, p^g p) := by
        rw [← mul_assoc,← pow_add,hd,add_comm,pow_add,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu b)


/-- These are the first-power exterior columns. The upper cut is common
to both endpoints, so every comparison retains the same owner bank. -/
def oldExterior (N : ℕ) := (derivedGeneratorFinset (shellTop N/6)).filter (N < ·)

theorem prod_exterior (N x : ℕ) :
    exteriorPhase N x = ∏ p ∈ oldExterior N, p ^ firstMark x p := by
  rw [oldExterior,prod_filter,exteriorPhase,depthProduct]
  refine prod_congr rfl fun p _ => ?_
  split <;> simp

def prefixRoom (N : ℕ) := (N/5)/(2*(Nat.log 2 N+2))

theorem room_price {N : ℕ} (hN : 2^25 ≤ N) : (shellTop N)^(prefixRoom N) ≤ 2^(N/5) := by
  have h := (shell_heights (b := 0) hN (by simp)).1
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [← pow_mul,prefixRoom]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)

theorem exterior_threshold {N : ℕ} (hN : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    ∃ p ∈ oldExterior N,
      (∑ q ∈ oldExterior N with p ≤ q, firstMark (N*N) q) + prefixRoom N <
      ∑ q ∈ oldExterior N with p ≤ q, firstMark (shellTop N) q := by
  by_contra! hh
  have hs : ∀ p ∈ oldExterior N, 0 < p ∧ p ≤ shellTop N := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_derivedGeneratorFinset_iff_prime.mp (mem_filter.mp hp).1
    exact ⟨hb.pos,ha.trans (Nat.div_le_self _ _)⟩
  have ht : 0 < shellTop N := by
    have h : 0 < N := by linarith
    rw [shell_top_eval]; positivity
  have h := descending_product _ _ ht hs hh
  rw [← prod_exterior,← prod_exterior] at h
  exact (empty_shell_exterior hN hd).not_ge (h.trans (Nat.mul_le_mul_right _ (room_price hN)))
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
