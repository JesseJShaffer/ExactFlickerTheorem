import Goldbach.Research.MirroredMUR.ReceivedRadiusLedger
import Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

/-! The three carrier-specific counts at midpoint 18,754. Each count is
verified directly by balanced binary-tree kernel reduction. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def pairBit (r : ℕ) : Bool :=
  isPrimeSqrtExec (18754 - r) && isPrimeSqrtExec (18754 + r)

private theorem bit_prime {n : ℕ} : isPrimeSqrtExec n = true ↔ n.Prime :=
  isPrimeSqrtExec_eq_true_iff_prime n

private theorem reads {A : ℕ} (pos : 0<A) (D : Finset ℕ) (fit : ∀ r∈D, r≤18752) :
    receivedCell A 18754 D (.P_A,.P_A)=D.filter (fun r => pairBit r=true) := by
  rw [received_prime_radii pos (by norm_num) D fit]
  apply Finset.filter_congr
  intro r _
  simp [pairBit, bit_prime]

def predecessorBank18754 : Finset ℕ :=
  (Finset.Ico 1 6252).filter (fun r => (18754-r).Prime)

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private def match7 (i : ℕ) : Bool :=
  Nat.beq i 297 || Nat.beq i 315 || Nat.beq i 327 || Nat.beq i 387 ||
    Nat.beq i 453 || Nat.beq i 465 || Nat.beq i 555

private theorem match7_iff (i : ℕ) :
    match7 i = true ↔ i ∈ ({297, 315, 327, 387, 453, 465, 555} : Finset ℕ) := by
  simp only [match7, Bool.or_eq_true, Nat.beq_eq, Finset.mem_insert, Finset.mem_singleton, or_assoc]

private def horizonCheck (i : ℕ) : Bool := pairBit i == match7 i

private theorem hzn_0 : allTree horizonCheck 7 0 = true := rfl
private theorem hzn_1 : allTree horizonCheck 7 128 = true := rfl
private theorem hzn_2 : allTree horizonCheck 7 256 = true := rfl
private theorem hzn_3 : allTree horizonCheck 7 384 = true := rfl
private theorem hzn_4 : allTree horizonCheck 6 512 = true := rfl

private theorem horizonBits :
    (Finset.range 567).filter (fun r => pairBit r=true)={297,315,327,387,453,465,555} := by
  apply Finset.ext
  intro r
  by_cases h : r < 567
  · have hc : horizonCheck r = true := by
      rcases lt_or_ge r 128 with h1 | h1
      · exact allTree_sound horizonCheck 7 0 r hzn_0 (Nat.zero_le r) h1
      · rcases lt_or_ge r 256 with h2 | h2
        · exact allTree_sound horizonCheck 7 128 r hzn_1 h1 h2
        · rcases lt_or_ge r 384 with h3 | h3
          · exact allTree_sound horizonCheck 7 256 r hzn_2 h2 h3
          · rcases lt_or_ge r 512 with h4 | h4
            · exact allTree_sound horizonCheck 7 384 r hzn_3 h3 h4
            · exact allTree_sound horizonCheck 6 512 r hzn_4 h4 (by linarith)
    have heq : pairBit r = match7 r := beq_iff_eq.mp hc
    simp only [Finset.mem_filter, Finset.mem_range, h, true_and, heq, match7_iff]
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr; exact absurd hr.1 h
    · intro hr
      exfalso
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h (by norm_num)

private def countTree (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => if f s then 1 else 0
  | d + 1, s => countTree f d s + countTree f d (s + 2 ^ d)

private theorem countTree_eq_sum (f : ℕ → Bool) :
    ∀ d s : ℕ, countTree f d s = ∑ i ∈ Finset.Ico s (s + 2 ^ d), if f i then 1 else 0
  | 0, s => by simp only [countTree, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | d + 1, s => by
    simp only [countTree]
    rw [countTree_eq_sum f d s, countTree_eq_sum f d (s + 2 ^ d)]
    have hpow : s + 2 ^ (d + 1) = s + 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hsplit : Finset.Ico s (s + 2 ^ (d + 1)) =
        Finset.Ico s (s + 2 ^ d) ∪ Finset.Ico (s + 2 ^ d) (s + 2 ^ d + 2 ^ d) := by
      rw [hpow]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right s (2 ^ d))
        (Nat.le_add_right (s + 2 ^ d) (2 ^ d))).symm
    have hdisj : Disjoint (Finset.Ico s (s + 2 ^ d))
        (Finset.Ico (s + 2 ^ d) (s + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ico.mp hx1).2
      have h2 := (Finset.mem_Ico.mp hx2).1
      linarith
    rw [hsplit, Finset.sum_union hdisj]

private theorem countTree_split (f : ℕ → Bool) (d s s' : ℕ) (hs : s + 2 ^ d = s') :
    countTree f (d + 1) s = countTree f d s + countTree f d s' := by
  subst hs; rfl

private theorem countTree_zero (g : ℕ → Bool) (b : ℕ) :
    ∀ d s : ℕ, b ≤ s → countTree (fun i => Nat.blt i b && g i) d s = 0
  | 0, s, h => by
    have hblt : Nat.blt s b = false := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp (Nat.not_lt_of_ge h))
    simp [countTree, hblt]
  | d + 1, s, h => by
    simp only [countTree, countTree_zero g b d s h,
      countTree_zero g b d (s + 2 ^ d) (le_trans h (Nat.le_add_right _ _)), add_zero]

private theorem card_filter_Ico_eq_countTree (g : ℕ → Bool) {a b d : ℕ} (hb : b ≤ a + 2 ^ d) :
    ((Finset.Ico a b).filter (fun i => g i = true)).card =
      countTree (fun i => Nat.blt i b && g i) d a := by
  rw [countTree_eq_sum, ← Finset.sum_subset (Finset.Ico_subset_Ico_right hb)]
  · simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < b := (Finset.mem_Ico.mp hi).2
    have hblt : Nat.blt i b = true := Nat.blt_eq.mpr hi_lt
    simp only [hblt, Bool.true_and]
  · intro i hi hnot
    rw [Finset.mem_Ico] at hi hnot
    have hge : b ≤ i := by
      by_contra hlt
      exact hnot ⟨hi.1, Nat.lt_of_not_ge hlt⟩
    have hblt : Nat.blt i b = false := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp (Nat.not_lt_of_ge hge))
    simp [hblt]

private def clipFn (i : ℕ) : Bool := Nat.blt i 6252 && pairBit i
private theorem clip_0 : countTree clipFn 10 1 = 15 := rfl
private theorem clip_1 : countTree clipFn 10 1025 = 12 := rfl
private theorem clip_2 : countTree clipFn 10 2049 = 14 := rfl
private theorem clip_3 : countTree clipFn 10 3073 = 13 := rfl
private theorem clip_4 : countTree clipFn 10 4097 = 12 := rfl
private theorem clip_5 : countTree clipFn 10 5121 = 12 := rfl
private theorem clip_6 : countTree clipFn 7 6145 = 3 := rfl

private theorem clippedCount : ((Finset.Ico 1 6252).filter (fun r => pairBit r=true)).card=81 := by
  rw [card_filter_Ico_eq_countTree pairBit (d := 13) (by norm_num)]
  change countTree clipFn 13 1 = 81
  rw [countTree_split clipFn 12 1 4097 (by norm_num),
    countTree_split clipFn 11 1 2049 (by norm_num),
    countTree_split clipFn 11 4097 6145 (by norm_num),
    countTree_split clipFn 10 1 1025 (by norm_num),
    countTree_split clipFn 10 2049 3073 (by norm_num),
    countTree_split clipFn 10 4097 5121 (by norm_num),
    countTree_split clipFn 10 6145 7169 (by norm_num),
    countTree_split clipFn 9 6145 6657 (by norm_num),
    countTree_split clipFn 8 6145 6401 (by norm_num),
    countTree_split clipFn 7 6145 6273 (by norm_num),
    clip_0, clip_1, clip_2, clip_3, clip_4, clip_5, clip_6]
  have z1 := countTree_zero pairBit 6252 7 6273 (by norm_num)
  have z2 := countTree_zero pairBit 6252 8 6401 (by norm_num)
  have z3 := countTree_zero pairBit 6252 9 6657 (by norm_num)
  have z4 := countTree_zero pairBit 6252 10 7169 (by norm_num)
  change countTree clipFn 7 6273 = 0 at z1
  change countTree clipFn 8 6401 = 0 at z2
  change countTree clipFn 9 6657 = 0 at z3
  change countTree clipFn 10 7169 = 0 at z4
  rw [z1, z2, z3, z4]

private def fullFn (i : ℕ) : Bool := Nat.blt i 18753 && pairBit i
private theorem full_0 : countTree fullFn 11 0 = 27 := rfl
private theorem full_1 : countTree fullFn 11 2048 = 27 := rfl
private theorem full_2 : countTree fullFn 11 4096 = 24 := rfl
private theorem full_3 : countTree fullFn 11 6144 = 25 := rfl
private theorem full_4 : countTree fullFn 11 8192 = 30 := rfl
private theorem full_5 : countTree fullFn 11 10240 = 30 := rfl
private theorem full_6 : countTree fullFn 11 12288 = 31 := rfl
private theorem full_7 : countTree fullFn 11 14336 = 33 := rfl
private theorem full_8 : countTree fullFn 11 16384 = 39 := rfl
private theorem full_9 : countTree fullFn 9 18432 = 8 := rfl

private theorem fullCount : ((Finset.range 18753).filter (fun r => pairBit r=true)).card=274 := by
  rw [← Nat.Ico_zero_eq_range, card_filter_Ico_eq_countTree pairBit (d := 15) (by norm_num)]
  change countTree fullFn 15 0 = 274
  rw [countTree_split fullFn 14 0 16384 (by norm_num),
    countTree_split fullFn 13 0 8192 (by norm_num),
    countTree_split fullFn 13 16384 24576 (by norm_num),
    countTree_split fullFn 12 0 4096 (by norm_num),
    countTree_split fullFn 12 8192 12288 (by norm_num),
    countTree_split fullFn 12 16384 20480 (by norm_num),
    countTree_split fullFn 12 24576 28672 (by norm_num),
    countTree_split fullFn 11 0 2048 (by norm_num),
    countTree_split fullFn 11 4096 6144 (by norm_num),
    countTree_split fullFn 11 8192 10240 (by norm_num),
    countTree_split fullFn 11 12288 14336 (by norm_num),
    countTree_split fullFn 11 16384 18432 (by norm_num),
    countTree_split fullFn 11 24576 26624 (by norm_num),
    countTree_split fullFn 10 18432 19456 (by norm_num),
    countTree_split fullFn 9 18432 18944 (by norm_num),
    full_0, full_1, full_2, full_3, full_4, full_5, full_6, full_7, full_8, full_9]
  have z1 := countTree_zero pairBit 18753 9 18944 (by norm_num)
  have z2 := countTree_zero pairBit 18753 10 19456 (by norm_num)
  have z3 := countTree_zero pairBit 18753 12 20480 (by norm_num)
  have z4 := countTree_zero pairBit 18753 11 24576 (by norm_num)
  have z5 := countTree_zero pairBit 18753 11 26624 (by norm_num)
  have z6 := countTree_zero pairBit 18753 12 28672 (by norm_num)
  change countTree fullFn 9 18944 = 0 at z1
  change countTree fullFn 10 19456 = 0 at z2
  change countTree fullFn 12 20480 = 0 at z3
  change countTree fullFn 11 24576 = 0 at z4
  change countTree fullFn 11 26624 = 0 at z5
  change countTree fullFn 12 28672 = 0 at z6
  rw [z1, z2, z3, z4, z5, z6]

theorem three_carriers_at_18754 {A : ℕ} (pos : 0<A) :
    receivedCell A 18754 (Finset.range 567) (.P_A,.P_A)={297,315,327,387,453,465,555} ∧
    (receivedCell A 18754 predecessorBank18754 (.P_A,.P_A)).card=81 ∧
    (receivedCell A 18754 (Finset.range 18753) (.P_A,.P_A)).card=274 := by
  have horizon := reads pos (Finset.range 567) (fun r hr =>
    Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.mem_range.mp hr) (by norm_num)))
  have full := reads pos (Finset.range 18753) (fun r hr =>
    Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  have fit : ∀ r∈Finset.Ico 1 6252, r≤18752 := fun r hr =>
    le_trans (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2) (by norm_num)
  have clipped := received_prime_radii pos (by norm_num : 2≤18754) predecessorBank18754
    (fun r hr => fit r (Finset.mem_filter.mp hr).1)
  have exactClip : receivedCell A 18754 predecessorBank18754 (.P_A,.P_A)=
      receivedCell A 18754 (Finset.Ico 1 6252) (.P_A,.P_A) := by
    rw [clipped,received_prime_radii pos (by norm_num) _ fit]
    ext r
    rw [Finset.mem_filter, Finset.mem_filter, predecessorBank18754, Finset.mem_filter]
    exact ⟨fun ⟨⟨hr, _⟩, hp⟩ => ⟨hr, hp⟩, fun ⟨hr, hp⟩ => ⟨⟨hr, hp.1⟩, hp⟩⟩
  exact ⟨horizon.trans horizonBits,congrArg Finset.card (exactClip.trans (reads pos _ fit)) |>.trans clippedCount,
    (congrArg Finset.card full).trans fullCount⟩

private def oldKey (a : ℕ) : Bool :=
  Nat.blt a 18753 && isPrimeSqrtExec a && isPrimeSqrtExec (37506-a)

private def newKey (a : ℕ) : Bool := isPrimeSqrtExec a && isPrimeSqrtExec (37508-a)

private def clippedKeys := Finset.Ico 12503 18754

private def oldFn (i : ℕ) : Bool := Nat.blt i 18754 && oldKey i
private def bothFn (i : ℕ) : Bool := Nat.blt i 18754 && (newKey i && oldKey i)
private def newFn (i : ℕ) : Bool := Nat.blt i 18754 && newKey i

private theorem old_0 : countTree oldFn 10 12503 = 41 := rfl
private theorem old_1 : countTree oldFn 10 13527 = 39 := rfl
private theorem old_2 : countTree oldFn 10 14551 = 37 := rfl
private theorem old_3 : countTree oldFn 10 15575 = 32 := rfl
private theorem old_4 : countTree oldFn 10 16599 = 38 := rfl
private theorem old_5 : countTree oldFn 10 17623 = 29 := rfl
private theorem old_6 : countTree oldFn 7 18647 = 3 := rfl

private theorem both_0 : countTree bothFn 10 12503 = 3 := rfl
private theorem both_1 : countTree bothFn 10 13527 = 4 := rfl
private theorem both_2 : countTree bothFn 10 14551 = 5 := rfl
private theorem both_3 : countTree bothFn 10 15575 = 6 := rfl
private theorem both_4 : countTree bothFn 10 16599 = 4 := rfl
private theorem both_5 : countTree bothFn 10 17623 = 3 := rfl
private theorem both_6 : countTree bothFn 7 18647 = 0 := rfl

private theorem new_0 : countTree newFn 10 12503 = 12 := rfl
private theorem new_1 : countTree newFn 10 13527 = 15 := rfl
private theorem new_2 : countTree newFn 10 14551 = 11 := rfl
private theorem new_3 : countTree newFn 10 15575 = 14 := rfl
private theorem new_4 : countTree newFn 10 16599 = 13 := rfl
private theorem new_5 : countTree newFn 10 17623 = 16 := rfl
private theorem new_6 : countTree newFn 7 18647 = 0 := rfl

private theorem fold13_12503 (f : ℕ → Bool) :
    countTree f 13 12503 =
      ((countTree f 10 12503 + countTree f 10 13527) +
       (countTree f 10 14551 + countTree f 10 15575)) +
      ((countTree f 10 16599 + countTree f 10 17623) +
       ((countTree f 7 18647 + countTree f 7 18775) + countTree f 8 18903 +
        countTree f 9 19159 + countTree f 10 19671)) := by
  rw [countTree_split f 12 12503 16599 (by norm_num),
    countTree_split f 11 12503 14551 (by norm_num),
    countTree_split f 11 16599 18647 (by norm_num),
    countTree_split f 10 12503 13527 (by norm_num),
    countTree_split f 10 14551 15575 (by norm_num),
    countTree_split f 10 16599 17623 (by norm_num),
    countTree_split f 10 18647 19671 (by norm_num),
    countTree_split f 9 18647 19159 (by norm_num),
    countTree_split f 8 18647 18903 (by norm_num),
    countTree_split f 7 18647 18775 (by norm_num)]

private theorem turnoverTable :
    let V := clippedKeys.filter (fun a => oldKey a=true)
    let U := clippedKeys.filter (fun a => newKey a=true)
    V.card=219 ∧ (U∩V).card=25 ∧ (U\V).card=56 ∧ (V\U).card=194 ∧ U.card=81 := by
  intro V U
  have keep : U∩V=clippedKeys.filter (fun a => (newKey a && oldKey a)=true) := by
    ext a; simp [U,V]; tauto
  have hV : V.card = 219 := by
    rw [show V = clippedKeys.filter (fun a => oldKey a = true) from rfl,
      clippedKeys, card_filter_Ico_eq_countTree oldKey (d := 13) (by norm_num),
      show (fun i => Nat.blt i 18754 && oldKey i) = oldFn from rfl,
      fold13_12503 oldFn, old_0, old_1, old_2, old_3, old_4, old_5, old_6]
    have z1 : countTree oldFn 7 18775 = 0 := countTree_zero oldKey 18754 7 18775 (by norm_num)
    have z2 : countTree oldFn 8 18903 = 0 := countTree_zero oldKey 18754 8 18903 (by norm_num)
    have z3 : countTree oldFn 9 19159 = 0 := countTree_zero oldKey 18754 9 19159 (by norm_num)
    have z4 : countTree oldFn 10 19671 = 0 := countTree_zero oldKey 18754 10 19671 (by norm_num)
    rw [z1, z2, z3, z4]
  have hUV : (U ∩ V).card = 25 := by
    rw [keep, clippedKeys,
      card_filter_Ico_eq_countTree (fun a => newKey a && oldKey a) (d := 13) (by norm_num),
      show (fun i => Nat.blt i 18754 && (newKey i && oldKey i)) = bothFn from rfl,
      fold13_12503 bothFn, both_0, both_1, both_2, both_3, both_4, both_5, both_6]
    have z1 : countTree bothFn 7 18775 = 0 :=
      countTree_zero (fun a => newKey a && oldKey a) 18754 7 18775 (by norm_num)
    have z2 : countTree bothFn 8 18903 = 0 :=
      countTree_zero (fun a => newKey a && oldKey a) 18754 8 18903 (by norm_num)
    have z3 : countTree bothFn 9 19159 = 0 :=
      countTree_zero (fun a => newKey a && oldKey a) 18754 9 19159 (by norm_num)
    have z4 : countTree bothFn 10 19671 = 0 :=
      countTree_zero (fun a => newKey a && oldKey a) 18754 10 19671 (by norm_num)
    rw [z1, z2, z3, z4]
  have hU : U.card = 81 := by
    rw [show U = clippedKeys.filter (fun a => newKey a = true) from rfl,
      clippedKeys, card_filter_Ico_eq_countTree newKey (d := 13) (by norm_num),
      show (fun i => Nat.blt i 18754 && newKey i) = newFn from rfl,
      fold13_12503 newFn, new_0, new_1, new_2, new_3, new_4, new_5, new_6]
    have z1 : countTree newFn 7 18775 = 0 := countTree_zero newKey 18754 7 18775 (by norm_num)
    have z2 : countTree newFn 8 18903 = 0 := countTree_zero newKey 18754 8 18903 (by norm_num)
    have z3 : countTree newFn 9 19159 = 0 := countTree_zero newKey 18754 9 19159 (by norm_num)
    have z4 : countTree newFn 10 19671 = 0 := countTree_zero newKey 18754 10 19671 (by norm_num)
    rw [z1, z2, z3, z4]
  have hUsdiff : (U \ V).card + (U ∩ V).card = U.card := Finset.card_sdiff_add_card_inter U V
  have hVsdiff : (V \ U).card + (V ∩ U).card = V.card := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm] at hVsdiff
  exact ⟨hV, hUV, by linarith, by linarith, hU⟩

/-- Exact turnover on the archived lower addresses, read once at each target. -/
theorem predecessor_turnover_at_18754 {A : ℕ} (pos : 0<A) :
    let V := Finset.Ico 12503 18753 ∩ FlickerFTDMTransmission.frameWinners A 37506
    let U := Finset.Ico 12503 18754 ∩ FlickerFTDMTransmission.frameWinners A 37508
    V.card=219 ∧ (U∩V).card=25 ∧ (U\V).card=56 ∧ (V\U).card=194 ∧ U.card=81 := by
  intro V U
  have old : V=clippedKeys.filter (fun a => oldKey a=true) := by
    ext a
    simp only [V,clippedKeys,Finset.mem_inter,Finset.mem_Ico,Finset.mem_filter,oldKey,
      ForwardBitmapStepping.mem_frameWinners pos,Bool.and_eq_true,Nat.blt_eq,bit_prime]
    by_cases inside : 12503≤a ∧ a<18754
    · have ha2 : 2 ≤ a := le_trans (by norm_num) inside.1
      have ha_half : a ≤ 37506 / 2 := Nat.lt_succ_iff.mp inside.2
      constructor
      · rintro ⟨⟨_, hlt⟩, _, hp1, hp2⟩
        exact ⟨inside, ⟨⟨hlt, hp1⟩, hp2⟩⟩
      · rintro ⟨_, ⟨⟨hlt, hp1⟩, hp2⟩⟩
        exact ⟨⟨inside.1, hlt⟩, ⟨ha2, ha_half⟩, hp1, hp2⟩
    · constructor
      · rintro ⟨⟨h1, hlt⟩, _⟩
        exact absurd ⟨h1, lt_trans hlt (by norm_num)⟩ inside
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact absurd ⟨h1, h2⟩ inside
  have new : U=clippedKeys.filter (fun a => newKey a=true) := by
    ext a
    simp only [U,clippedKeys,Finset.mem_inter,Finset.mem_Ico,Finset.mem_filter,newKey,
      ForwardBitmapStepping.mem_frameWinners pos,Bool.and_eq_true,bit_prime]
    by_cases inside : 12503≤a ∧ a<18754
    · have ha2 : 2 ≤ a := le_trans (by norm_num) inside.1
      have ha_half : a ≤ 37508 / 2 := le_trans (Nat.le_of_lt inside.2) (by norm_num)
      constructor
      · rintro ⟨_, _, hp1, hp2⟩
        exact ⟨inside, hp1, hp2⟩
      · rintro ⟨_, hp1, hp2⟩
        exact ⟨inside, ⟨ha2, ha_half⟩, hp1, hp2⟩
    · constructor
      · intro h; exact absurd h.1 inside
      · intro h; exact absurd h.1 inside
  rw [old,new]
  exact turnoverTable

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
