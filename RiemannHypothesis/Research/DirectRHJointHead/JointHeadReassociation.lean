module

public import Topologies.CoordinateGridTopology
public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHJointHead

@[expose] public section
open Finset DirectRHBlockGroupedAbel2 Topologies.CoordinateGridTopology
variable {R : Type*} [CommRing R] {B q₀ Q : ℕ}

/-- The prefix ends just before q₀. A one-knot partition is allowed at q₀ = Q. -/
def TailPartition (cut : Fin (B+1) → ℕ) (q₀ Q : ℕ) : Prop :=
  2 ≤ q₀ ∧ cut 0 = q₀ ∧ StrictMono cut ∧ cut (Fin.last B) = Q

theorem tail_at_two {cut : Fin (B+1) → ℕ} :
    TailPartition cut 2 Q ↔ KnotPartition cut Q :=
  ⟨And.right, fun h => ⟨le_rfl,h⟩⟩

theorem tail_order {cut : Fin (B+1) → ℕ} (hc : TailPartition cut q₀ Q) : q₀ ≤ Q := by
  obtain ⟨_,rfl,h,rfl⟩ := hc
  exact h.monotone (Fin.zero_le _)

def partialH (p : ℕ → R) (Q : ℕ) := ∑ q ∈ Icc 1 Q, p q
def tailD (I : Finset ℕ) (c w : ℕ → R) (q : ℕ) := ∑ d ∈ I, c d * w (q*d)
def defectG (I : Finset ℕ) (c w : ℕ → R) (q : ℕ) := tailD I c w 1 - tailD I c w q

def lowPart (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (Z target : R) :=
  (Z - tailD I c w 1)*target + (∑ q ∈ Icc 1 Q, p q * tailD I c w q) - 1

def saddleAll (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (Z target : R) :=
  (target - partialH p Q)*tailD I c w 1 + lowPart I c p w Q Z target

/-- Absorb the literal backward differences before any norm is taken. -/
def jointHead (I : Finset ℕ) (c p w : ℕ → R) (Q q₀ : ℕ) (Z target : R) :=
  let G := defectG I c w
  headP p Q * G 2 +
    (∑ q ∈ Ico 2 q₀, (headP p q - headP p Q) * (G q - G (q+1))) +
    saddleAll I c p w Q Z target

theorem prefix_eq (p : ℕ → R) (h : 2 ≤ q₀) :
    (∑ q ∈ prefixGridFinset q₀, p q) = p 1 + blockP p q₀ := by
  unfold prefixGridFinset blockP
  rw [← sum_Ico_consecutive p (show 1 ≤ 2 by norm_num) h, Nat.Ico_succ_singleton, sum_singleton]

theorem prefix_partial (p : ℕ → R) (h : 1 ≤ q₀) :
    partialH p (q₀-1) = ∑ q ∈ prefixGridFinset q₀, p q := by
  rw [partialH, ← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel h, prefixGridFinset]

theorem partial_head (p : ℕ → R) (h : 1 ≤ Q) :
    partialH p Q = p 1 + headP p Q := by
  simpa only [prefixGridFinset,blockP,Nat.succ_eq_add_one,Ico_add_one_right_eq_Icc,partialH,headP]
    using prefix_eq p (Nat.succ_le_succ h)

theorem jointHead_flux (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ)
    (h : 2 ≤ q₀) (Z target : R) :
    jointHead I c p w Q q₀ Z target =
      flux p (defectG I c w) Q q₀ + saddleAll I c p w Q Z target := by
  unfold jointHead
  dsimp only
  rw [← packet_backward p _ Q le_rfl h, packet_flux p _ Q le_rfl h]
  have h2 : flux p (defectG I c w) Q 2 = headP p Q * defectG I c w 2 := by
    simp [flux,blockP]
  rw [h2,add_sub_cancel]

/-- Both occurrences of H_Q D_1 cancel, even on a clipped support. -/
theorem jointHead_telescoped_exact (I : Finset ℕ) (c p w : ℕ → R)
    (h : 2 ≤ q₀) (hq : q₀ ≤ Q) (Z target : R) :
    jointHead I c p w Q q₀ Z target =
      (target * tailD I c w 1 - (∑ q ∈ prefixGridFinset q₀, p q * tailD I c w q) -
      (partialH p Q - partialH p (q₀-1)) * tailD I c w q₀) +
      lowPart I c p w Q Z target := by
  have hp : 1 ≤ q₀ := Nat.le_trans (by norm_num : 1 ≤ 2) h
  rw [jointHead_flux I c p w Q h, saddleAll, partial_head p (hp.trans hq),
    prefix_partial p hp, prefix_eq p h, prefix_eq (fun q => p q * tailD I c w q) h]
  simp only [flux,defectG,mul_sub,sum_sub_distrib,← sum_mul,blockP]
  ring

theorem jointHead_two (I : Finset ℕ) (c p w : ℕ → R)
    (h : 2 ≤ Q) (Z target : R) :
    jointHead I c p w Q 2 Z target =
      (target - p 1)*tailD I c w 1 - (partialH p Q - p 1)*tailD I c w 2 +
      lowPart I c p w Q Z target := by
  rw [jointHead_telescoped_exact I c p w le_rfl h]
  simp only [prefixGridFinset,Nat.Ico_succ_singleton,sum_singleton,partialH,
    show 2-1 = (1:ℕ) by norm_num,Icc_self,sub_mul]

theorem jointHead_terminal (I : Finset ℕ) (c p w : ℕ → R)
    (h : 2 ≤ Q) (Z target : R) :
    jointHead I c p w Q Q Z target = Z*target - 1 := by
  have hp : 1 ≤ Q := Nat.le_trans (by norm_num : 1 ≤ 2) h
  rw [jointHead_telescoped_exact I c p w h le_rfl, lowPart, prefix_partial p hp,
    prefixGridFinset, partialH, ← Ico_add_one_right_eq_Icc,
    sum_Ico_succ_top hp, sum_Ico_succ_top hp]
  ring

theorem jointHead_advance (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (Z target : R)
    {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) :
    jointHead I c p w Q r Z target = jointHead I c p w Q l Z target +
      packet p (defectG I c w) Q l r := by
  rw [jointHead_flux I c p w Q (hl.trans hr),jointHead_flux I c p w Q hl,
    packet_flux p _ Q hl hr]
  ring

theorem tail_packet_flux (p G : ℕ → R) {cut : Fin (B+1) → ℕ}
    (hc : TailPartition cut q₀ Q) :
    ∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ) =
      flux p G Q Q - flux p G Q q₀ := by
  obtain ⟨h,h0,hm,hQ⟩ := hc
  have ht := knot_telescope (fun i => flux p G Q (cut i))
  rw [h0,hQ] at ht
  rw [← ht]
  exact sum_congr rfl fun b _ => packet_flux _ _ _
    (h.trans (h0 ▸ hm.monotone (Fin.zero_le b.castSucc))) (hm Fin.castSucc_lt_succ).le

theorem jointHead_conservation (I : Finset ℕ) (c p w : ℕ → R) (Z target : R)
    {cut : Fin (B+1) → ℕ} (hc : TailPartition cut q₀ Q) :
    Z*target - 1 = jointHead I c p w Q q₀ Z target +
      ∑ b : Fin B, packet p (defectG I c w) Q (cut b.castSucc) (cut b.succ) := by
  have h := hc.1.trans (tail_order hc)
  rw [← jointHead_terminal I c p w h, jointHead_flux I c p w Q h,
      jointHead_flux I c p w Q hc.1, tail_packet_flux _ _ hc]
  ring

end
end ExactFlickerTheorem.Research.DirectRHJointHead
