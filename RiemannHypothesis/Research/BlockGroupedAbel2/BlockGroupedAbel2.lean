module

public import Topologies.CoordinateGridTopology
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2

@[expose] public section

open Finset Topologies.CoordinateGridTopology

variable {R : Type*} [CommRing R] {B Q : ℕ}

/-- The B differences live on [2,Q). The last coefficient belongs to the head. -/
def KnotPartition (cut : Fin (B+1) → ℕ) (Q : ℕ) : Prop :=
  cut 0 = 2 ∧ StrictMono cut ∧ cut (Fin.last B) = Q

/-- Clip the first and last grid cells without moving an interior wave boundary. -/
def waveCuts (W Q : ℕ) {n : ℕ} (i : Fin (n+1)) : ℕ :=
  if i = 0 then 2 else min (i.val * W) Q

theorem wave_partition {W n : ℕ} (hw : 2 < W) (hq : 2 < Q)
    (hlo : n*W < Q) (hhi : Q ≤ (n+1)*W) :
    KnotPartition (B := n+1) (waveCuts W Q) Q := by
  refine ⟨ite_eq_left rfl, ?_, ?_⟩
  · intro i j h
    have hv : i.val < j.val := h
    have hp : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hv
    have hj : j ≠ 0 := fun e => (Nat.ne_of_gt hp) (congrArg Fin.val e)
    rw [waveCuts, waveCuts, ite_eq_right hj]
    split
    · exact lt_min (hw.trans_le (Nat.le_mul_of_pos_left W hp)) hq
    · have hi : i.val ≤ n := Nat.le_of_lt_succ (hv.trans_le (Nat.le_of_lt_succ j.isLt))
      exact (min_le_left _ _).trans_lt (lt_min (Nat.mul_lt_mul_of_pos_right hv
        (Nat.zero_lt_of_lt hw)) ((Nat.mul_le_mul_right W hi).trans_lt hlo))
  · have h : Fin.last (n+1) ≠ 0 := fun e => Nat.succ_ne_zero n (congrArg Fin.val e)
    exact (ite_eq_right h).trans (min_eq_right hhi)

theorem wave_tile_grid {W q i : ℕ} (hw : 1 ≤ W) (hq : q ∈ waveGridFinset W i) :
    (toGridCoord W hw q).t_wave = i ∧ ofGridCoord (toGridCoord W hw q) = q :=
  ⟨Nat.div_eq_of_lt_le (mem_Ico.mp hq).1 (mem_Ico.mp hq).2, ofGridCoord_toGridCoord hw q⟩

def headP (p : ℕ → R) (Q : ℕ) := ∑ q ∈ Icc 2 Q, p q
def blockP (p : ℕ → R) (l : ℕ) := ∑ q ∈ Ico 2 l, p q
def macroDeltaG (G : ℕ → R) (l r : ℕ) := G l - G r
def innerDeltaG (G : ℕ → R) (r q : ℕ) := G q - G r

def outerStep (p G : ℕ → R) (Q l r : ℕ) :=
  (blockP p l - headP p Q) * macroDeltaG G l r

def innerTile (p G : ℕ → R) (l r : ℕ) :=
  ∑ q ∈ Ico l r, p q * innerDeltaG G r q

def packet (p G : ℕ → R) (Q l r : ℕ) :=
  outerStep p G Q l r + innerTile p G l r

def flux (p G : ℕ → R) (Q x : ℕ) :=
  (∑ q ∈ Ico 2 x, p q * G q) - (blockP p x - headP p Q) * G x

theorem packet_flux (p G : ℕ → R) (Q : ℕ) {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) :
    packet p G Q l r = flux p G Q r - flux p G Q l := by
  unfold packet outerStep innerTile flux blockP macroDeltaG innerDeltaG
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [← sum_Ico_consecutive (fun q => p q * G q) hl hr, ← sum_Ico_consecutive p hl hr]
  ring

/-- A packet is exactly the complex-phase-preserving sum used by the v3.31 replay. -/
theorem packet_backward (p G : ℕ → R) (Q : ℕ) {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) :
    packet p G Q l r =
      ∑ q ∈ Ico l r, (headP p q - headP p Q) * (G q - G (q+1)) := by
  rw [packet_flux _ _ _ hl hr, ← sum_Ico_sub (flux p G Q) hr]
  refine sum_congr rfl fun q hq => ?_
  have h := hl.trans (mem_Ico.mp hq).1
  unfold flux blockP headP
  rw [sum_Ico_succ_top h, sum_Ico_succ_top h, ← Ico_add_one_right_eq_Icc 2 q,
    sum_Ico_succ_top h]
  ring

theorem knot_telescope (f : Fin (B+1) → R) :
    ∑ b : Fin B, (f b.succ - f b.castSucc) = f (Fin.last B) - f 0 := by
  rw [sum_sub_distrib]
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [sub_eq_sub_iff_add_eq_add, add_comm, ← h, add_comm]

/-- Two levels of backward Abel summation. Empty partitions include Q=2. -/
theorem blockGrouped_abel2_exact (p G : ℕ → R) {cut : Fin (B+1) → ℕ}
    (hc : KnotPartition cut Q) :
    ∑ q ∈ Icc 2 Q, p q * G q = headP p Q * G 2 +
      ∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ) := by
  obtain ⟨h0,hm,hQ⟩ := hc
  have h : 2 ≤ Q := h0 ▸ hQ ▸ hm.monotone (Fin.zero_le (Fin.last B))
  have hs : (∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ)) =
      flux p G Q Q - flux p G Q 2 := by
    rw [← hQ]
    have ht := knot_telescope (fun i => flux p G (cut (Fin.last B)) (cut i))
    rw [h0] at ht
    rw [← ht]
    exact sum_congr rfl fun b _ => packet_flux _ _ _
      (h0 ▸ hm.monotone (Fin.zero_le b.castSucc)) (hm Fin.castSucc_lt_succ).le
  rw [hs]
  unfold flux blockP headP
  rw [Ico_self, sum_empty, sum_empty, ← Ico_add_one_right_eq_Icc 2 Q,
    sum_Ico_succ_top h, sum_Ico_succ_top h]
  ring

def unitCut (B : ℕ) (i : Fin (B+1)) := 2 + i.val

theorem unit_partition (B : ℕ) : KnotPartition (unitCut B) (2+B) :=
  ⟨rfl, fun _ _ h => Nat.add_lt_add_left h 2, rfl⟩

theorem unit_backward_abel2 (p G : ℕ → R) (B : ℕ) :
    ∑ q ∈ Icc 2 (2+B), p q * G q = headP p (2+B) * G 2 +
      ∑ q ∈ Ico 2 (2+B), (headP p q - headP p (2+B)) * (G q - G (q+1)) := by
  rw [blockGrouped_abel2_exact p G (unit_partition B), sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change packet p G (2+B) (2+i.val) ((2+i.val)+1) = _
  rw [packet_backward p G _ (Nat.le_add_right _ _) (Nat.le_succ _),
    Nat.Ico_succ_singleton, sum_singleton]

theorem separated_blocks_exact (p G : ℕ → R) {cut : Fin (B+1) → ℕ}
    (hc : KnotPartition cut Q) :
    ∑ q ∈ Icc 2 Q, p q * G q =
      (headP p Q * G 2 + ∑ b : Fin B, outerStep p G Q (cut b.castSucc) (cut b.succ)) +
      ∑ b : Fin B, innerTile p G (cut b.castSucc) (cut b.succ) := by
  rw [blockGrouped_abel2_exact p G hc, add_assoc, ← sum_add_distrib]
  rfl

end

end ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2
