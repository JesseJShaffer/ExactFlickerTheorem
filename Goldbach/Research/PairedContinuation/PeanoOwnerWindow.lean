import Goldbach.Research.PairedContinuation.CayleyPeanoPromotion

/-! Count distinct unresolved upper owners on a short sequence of Peano
positions. The same sequence can be a succession of targets at one lower
prime or the upper addresses at one prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.PairedFTDMWave (firstPulseOwner firstPulseOwner_eq)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- An odd source fires again at a fixed lower donor precisely on midpoint
strides divisible by the source. This includes a donor that crosses a reset. -/
theorem peano_source_return {q u h : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (hit : q ∣ u) :
    q ∣ u+2*h ↔ q ∣ h := by
  rw [Nat.dvd_add_right hit, hq.dvd_mul]
  exact or_iff_right (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

/-- The reflected endpoint of an earlier prime pair protects its lower donor
from q at the target when the midpoint shift returns on the q clock. -/
theorem predecessor_protects_source {q b h : ℕ} (hq : q.Prime) (hb : b.Prime)
    (hself : q ≠ b) (hreturns : q ∣ 2*h) : ¬ q ∣ b+2*h := by
  rw [Nat.dvd_add_left hreturns]
  exact fun hd => hself ((Nat.prime_dvd_prime_iff_eq hq hb).mp hd)

/-- On fewer than q midpoint steps a given odd source cannot fire twice. -/
theorem peano_source_spacing {q u j k : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hj : q ∣ u+2*j) (hk : q ∣ u+2*k) (hjk : j < k) : j+q ≤ k := by
  have hsub : k - j + j = k := Nat.sub_add_cancel (Nat.le_of_lt hjk)
  have eqn : u+2*k = (u+2*j) + 2*(k-j) := by linarith
  rw [eqn, peano_source_return hq hodd hj] at hk
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hjk) hk
  linarith

/-- Possible upper least owners on the square-root tail up to H. -/
def windowSources (z H : ℕ) : Finset ℕ := (Finset.Icc z H.sqrt).filter Nat.Prime

/-- Each surviving composite has its unique proper LPF in the finite
square-root tail. A square contributes exactly its source. -/
theorem window_source_of_composite {A z H n : ℕ} (hn : 2 ≤ n) (hH : n ≤ H)
    (head : earlierOwnersClear A z n) (hc : ¬ n.Prime) :
    firstPulseOwner A n ∈ windowSources z H ∧ firstPulseOwner A n ∣ n := by
  rw [earlierOwnersClear, firstPulseOwner_eq hn] at head
  rw [firstPulseOwner_eq hn]
  have hlow := head.resolve_left (fun he => hc (Nat.prime_def_minFac.mpr ⟨hn, he⟩))
  have hs := (Nat.minFac_sq_le_self (by linarith) hc).trans hH
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow, Nat.le_sqrt.mpr
    (by simpa only [sq] using hs)⟩, Nat.minFac_prime (by linarith)⟩, Nat.minFac_dvd n⟩

/-- At most one selected composite shift per eligible upper source, after
clipping to w odd positions. Q can incorporate source-specific protections. -/
theorem window_owner_budget {A u w : ℕ} (J Q : Finset ℕ)
    (clip : ∀ j ∈ J, j < w ∧ 2 ≤ u+2*j)
    (eligible : ∀ j ∈ J, ¬ (u+2*j).Prime → firstPulseOwner A (u+2*j) ∈ Q)
    (sources : ∀ q ∈ Q, w ≤ q ∧ q.Prime ∧ q ≠ 2) :
    J.card ≤ (J.filter fun j => (u+2*j).Prime).card + Q.card := by
  let bad := J.filter fun j => ¬ (u+2*j).Prime
  let owner := fun j => firstPulseOwner A (u+2*j)
  have facts {j : ℕ} (hj : j ∈ bad) : j < w ∧ owner j ∈ Q ∧ owner j ∣ u+2*j := by
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hj
    obtain ⟨hw, hn⟩ := clip j hmem
    exact ⟨hw, eligible j hmem hbad, by simp only [owner, firstPulseOwner_eq hn, Nat.minFac_dvd]⟩
  have noRepeat {j k : ℕ} (hj : j ∈ bad) (hk : k ∈ bad) (h : owner j = owner k) : ¬ j < k := by
    obtain ⟨_, hQ, hdj⟩ := facts hj
    obtain ⟨hkw, _, hdk⟩ := facts hk
    obtain ⟨hwq, hq, hodd⟩ := sources _ hQ
    intro hlt
    have dist := peano_source_spacing hq hodd hdj (h.symm ▸ hdk) hlt
    linarith
  have hbad : bad.card ≤ Q.card := Finset.card_le_card_of_injOn owner
    (fun _ hj => (facts hj).2.1) fun _ hj _ hk eqn =>
      le_antisymm (le_of_not_gt (noRepeat hk hj eqn.symm)) (le_of_not_gt (noRepeat hj hk eqn))
  have split := Finset.card_filter_add_card_filter_not (s := J) (fun j => (u+2*j).Prime)
  change (J.filter fun j => (u+2*j).Prime).card + bad.card = J.card at split
  linarith

/-- A floor for winners at one prescribed even target, obtained from the
lower prime records and the earlier upper pulses before the terminal read. -/
theorem prescribed_target_owner_budget {A E u z w H : ℕ} (J : Finset ℕ) (hA : 0 < A)
    (hz : 3 ≤ z) (hw : w ≤ z)
    (bank : ∀ j ∈ J, let n := u+2*j
      j < w ∧ 2 ≤ E-n ∧ E-n ≤ E/2 ∧ n ≤ E ∧ n ≤ H ∧
      (E-n).Prime ∧ earlierOwnersClear A z n) :
    J.card ≤ (J.filter fun j => E-(u+2*j) ∈ frameWinners A E).card + (windowSources z H).card := by
  have hn {j : ℕ} (hj : j ∈ J) : 2 ≤ u+2*j := by
    obtain ⟨_, hlo, hm, he, _⟩ := bank j hj
    linarith [Nat.sub_add_cancel he, Nat.mul_div_le E 2]
  have budget := window_owner_budget (A := A) (u := u) (w := w) J (windowSources z H)
    (fun j hj => ⟨(bank j hj).1, hn hj⟩)
    (fun j hj hc => (window_source_of_composite (hn hj) (bank j hj).2.2.2.2.1 (bank j hj).2.2.2.2.2.2 hc).1)
    (fun q hq => by
      obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq
      have hlow := (Finset.mem_Icc.mp hI).1
      exact ⟨hw.trans hlow, hp, by linarith⟩)
  have eqn : (J.filter fun j => E-(u+2*j) ∈ frameWinners A E) =
      J.filter fun j => (u+2*j).Prime := by
    apply Finset.filter_congr
    intro j hj
    obtain ⟨_, hlo, hm, he, _, hp, _⟩ := bank j hj
    rw [mem_frameWinners hA, Nat.sub_sub_self he]
    simp [hlo, hm, hp]
  rwa [eqn]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
