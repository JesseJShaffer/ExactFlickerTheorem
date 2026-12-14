module

public import Goldbach.Research.Park01Legendre942.Park01SymmetricPrimeBridgeAndMod24Lock
public import Goldbach.Research.Park01Legendre942.Park01ErdosPowerfulFilters
public import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
public import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.Park01Legendre942

@[expose] public section

open Finset FirstWave LegendreM7 LegendreCubeLPFGeode

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

variable {n h x S C : ℕ}

def erdos942H (n : ℕ) : ℕ :=
  ((Ico (n^2) ((n+1)^2)).filter NatPowerful).card

theorem shape_bounds (hx : x ∈ Ico (n^2) ((n+1)^2)) (g : Shape x S C) :
    S ≤ n ∧ C < (n+1)^2 ∧ (C = 1 ↔ x = n^2) := by
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  have t : S^2 ≤ x := by
    rw [g.eqn]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 C g.hc)
  have sn : S ≤ n := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp (t.trans_lt u))
  have xp : 0 < x := lt_of_lt_of_le (Nat.one_le_pow 2 S g.hs) t
  refine ⟨sn,(Nat.le_of_dvd xp g.cd).trans_lt u,?_⟩
  constructor
  · intro c
    apply le_antisymm _ l
    simpa [g.eqn,c] using Nat.pow_le_pow_left sn 2
  · intro e
    have hn : 1 ≤ n := g.hs.trans sn
    exact (powerful_cube_core_unique g.hs hn g.sf squarefree_one
      (by simpa using g.eqn.symm.trans e)).1

theorem unique_square_in_legendre_shell (hn : 1 ≤ n) :
    (n^2 ∈ Ico (n^2) ((n+1)^2) ∧ NatPowerful (n^2) ∧ Shape (n^2) n 1) ∧
    (∀ x S C, x ∈ Ico (n^2) ((n+1)^2) → Shape x S C → (C = 1 ↔ x = n^2)) ∧
    (∀ x ∈ Ioo (n^2) ((n+1)^2), NatPowerful x → ∃ S C, Shape x S C ∧ 2 ≤ C) := by
  have hp : NatPowerful (n^2) := by simpa using powerful_doll n 1
  refine ⟨⟨mem_Ico.mpr ⟨le_rfl,by nlinarith⟩,hp,hn,le_rfl,squarefree_one,by simp⟩,
    fun _ _ _ hx g => (shape_bounds hx g).2.2,?_⟩
  intro x hx p
  obtain ⟨a,b⟩ := mem_Ioo.mp hx
  obtain ⟨s,c,g⟩ := get_shape (Nat.zero_le _ |>.trans_lt a) p
  have ne : c ≠ 1 := fun e => a.ne' ((shape_bounds (mem_Ico.mpr ⟨a.le,b⟩) g).2.2.mp e)
  exact ⟨s,c,g,lt_of_le_of_ne g.hc (Ne.symm ne)⟩

def cubeRows (n C : ℕ) :=
  (Icc 1 n).filter fun s => n^2 < s^2*C^3 ∧ s^2*C^3 < (n+1)^2

def cubeCores (n : ℕ) := (Ico 2 ((n+1)^2)).filter Squarefree

theorem cube_row_count (hn : 1 ≤ n) :
    ∑ c ∈ cubeCores n, (cubeRows n c).card =
      ((Ioo (n^2) ((n+1)^2)).filter NatPowerful).card := by
  rw [← card_sigma]
  refine card_bij (fun a _ => a.2^2*a.1^3) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_Ioo.mpr (mem_filter.mp (mem_sigma.mp ha).2).2,
      powerful_doll _ _⟩
  · rintro ⟨c,s⟩ hx ⟨d,t⟩ hy he
    obtain ⟨u,v⟩ := mem_sigma.mp hx
    obtain ⟨w,z⟩ := mem_sigma.mp hy
    obtain ⟨hc,hs⟩ : c = d ∧ s = t := powerful_cube_core_unique
      (mem_Icc.mp (mem_filter.mp v).1).1 (mem_Icc.mp (mem_filter.mp z).1).1
      (mem_filter.mp u).2 (mem_filter.mp w).2 he
    subst d; subst t; rfl
  · intro b hb
    obtain ⟨hi,hp⟩ := mem_filter.mp hb
    obtain ⟨s,c,g,hc⟩ := (unique_square_in_legendre_shell hn).2.2 b hi hp
    obtain ⟨l,u⟩ := mem_Ioo.mp hi
    obtain ⟨j,k,_⟩ := shape_bounds (mem_Ico.mpr ⟨l.le,u⟩) g
    refine ⟨⟨c,s⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hc,k⟩,g.sf⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨g.hs,j⟩,?_⟩⟩,g.eqn.symm⟩
    exact g.eqn ▸ (show n^2 < b ∧ b < (n+1)^2 from ⟨l,u⟩)

theorem erdos942H_eq_one_add_cube_shells (hn : 1 ≤ n) :
    erdos942H n = 1 + ∑ c ∈ (Ico 2 ((n+1)^2)).filter Squarefree,
      ((Icc 1 n).filter fun s => n^2 < s^2*c^3 ∧ s^2*c^3 < (n+1)^2).card := by
  have h := (unique_square_in_legendre_shell hn).1
  let s := (Ioo (n^2) ((n+1)^2)).filter NatPowerful
  have split : (Ico (n^2) ((n+1)^2)).filter NatPowerful = insert (n^2) s := by
    ext b
    simp only [s,mem_filter,mem_insert,mem_Ico,mem_Ioo]
    constructor
    · rintro ⟨⟨l,u⟩,p⟩
      exact (eq_or_lt_of_le l).elim (fun e => Or.inl e.symm) (fun t => Or.inr ⟨⟨t,u⟩,p⟩)
    · rintro (rfl|⟨⟨l,u⟩,p⟩)
      · exact ⟨mem_Ico.mp h.1,h.2.1⟩
      exact ⟨⟨l.le,u⟩,p⟩
  change erdos942H n = 1 + ∑ c ∈ cubeCores n, (cubeRows n c).card
  rw [erdos942H,split,card_insert_of_notMem (by simp [s]),cube_row_count hn,add_comm]

/-- A concrete half-open shell. Only the lower endpoint has unit cube core. -/
theorem eight_at_17329 : 8 ≤ erdos942H 17329 := by
  let marks : Finset ℕ := {300294241, 300295863, 300300075, 300304000,
    300306875, 300312500, 300321032, 300321637}
  have size : marks.card = 8 := by
    unfold marks
    repeat rw [card_insert_of_notMem (by norm_num)]
    rfl
  have hit {x : ℕ} (s c : ℕ) (he : x = s^2*c^3)
      (hi : 17329^2 ≤ x ∧ x < (17329+1)^2) :
      x ∈ (Ico (17329^2) ((17329+1)^2)).filter NatPowerful :=
    mem_filter.mpr ⟨mem_Ico.mpr hi,he.symm ▸ powerful_doll s c⟩
  rw [← size,erdos942H]
  apply card_le_card
  intro x hx
  simp only [marks,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hit 17329 1 (by norm_num) (by norm_num)
  · exact hit 7 183 (by norm_num) (by norm_num)
  · exact hit 3335 3 (by norm_num) (by norm_num)
  · exact hit 548 10 (by norm_num) (by norm_num)
  · exact hit 475 11 (by norm_num) (by norm_num)
  · exact hit 1550 5 (by norm_num) (by norm_num)
  · exact hit 6127 2 (by norm_num) (by norm_num)
  · exact hit 77 37 (by norm_num) (by norm_num)

def scanY (n h : ℕ) := yCubeAll (scanCut n h) (scanTop n h)

def scanFits (n h : ℕ) : Prop :=
  scanTop n h < (scanCut n h+1)*(3*(genPrimorial n).sqrt+1)^3

def spill4 (n h t : ℕ) :=
  shieldSpill (genPrimorial n) t h (genPrimeAt (n+1)) (scanCut n h) (scanY n h)

def score4 (n h t : ℕ) : ℤ :=
  ∑ v ∈ Cap2Set (genPrimorial n) t h (genPrimeAt (n+1)) (scanCut n h) (scanY n h),
    bonfPoly 4 (midBankOmega (genPrimeAt n) (scanY n h) v.2.2)

def Bonf4Cap (n h : ℕ) : Prop :=
  ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h)
    (fun i => blockPure (genPrimorial n) i h) (spill4 n h) t →
    score4 n h t < (blockPure (genPrimorial n) t h : ℤ)

theorem bonf4_pass (hn : 2 ≤ n) (hh : 1 ≤ h) (hs : scanFits n h)
    (hc : Bonf4Cap n h) : ShieldPass n h :=
  shield_pass_of_geode_majorant_lt_blockPure n h 2 hn hh hs hc

theorem bonf4_exact (hn : 2 ≤ n) (hh : 1 ≤ h) (hs : scanFits n h)
    (hd : (scanY n h+1)^2 ≤ genPrimeAt (n+1)^5) :
    ∀ t ∈ freshGaps n h, (spill4 n h t : ℤ) = score4 n h t := by
  intro t ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hc := (scan_head_admissible hs).2.2 t hu
  exact shieldSpill_eq_geode_of_depth (D := 4) hl (scan_covers_base hn hh) hc hd

/-- With depth certified, the integer test measures the actual shield margin
at every tested trough. No cancellation estimate is needed for this conversion. -/
theorem bonf4_trough_iff (hn : 2 ≤ n) (hh : 1 ≤ h) (hs : scanFits n h)
    (hd : (scanY n h+1)^2 ≤ genPrimeAt (n+1)^5) :
    Bonf4Cap n h ↔ ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h)
      (fun i => blockPure (genPrimorial n) i h) (spill4 n h) t →
      spill4 n h t < blockPure (genPrimorial n) t h := by
  constructor
  · intro cap t ht hm
    apply Int.ofNat_lt.mp
    rw [bonf4_exact hn hh hs hd t ht]
    exact cap t ht hm
  · intro exactCap t ht hm
    rw [← bonf4_exact hn hh hs hd t ht]
    exact Int.ofNat_lt.mpr (exactCap t ht hm)

theorem legendre_shell_powerful_partition_and_bonf4_bridge :
    (∀ n : ℕ, 1 ≤ n → erdos942H n = 1 + ∑ c ∈ cubeCores n, (cubeRows n c).card) ∧
    (∀ n h : ℕ, 2 ≤ n → 1 ≤ h → scanFits n h → Bonf4Cap n h → ShieldPass n h) ∧
    (∀ n h : ℕ, 2 ≤ n → 1 ≤ h → scanFits n h →
      (scanY n h+1)^2 ≤ genPrimeAt (n+1)^5 →
      ∀ t ∈ freshGaps n h, (spill4 n h t : ℤ) = score4 n h t) ∧
    ((∀ n : ℕ, 3 ≤ n → scanFits n 2 ∧ Bonf4Cap n 2) → ∀ N, 1 ≤ N → ShellPrime N) := by
  refine ⟨fun _ => erdos942H_eq_one_add_cube_shells,fun _ _ => bonf4_pass,
    fun _ _ => bonf4_exact,fun u => shield_uniform_relay fun n hn => ?_⟩
  exact bonf4_pass (by linarith) (by norm_num) (u n hn).1 (u n hn).2

end
end ExactFlickerTheorem.Research.Park01Legendre942
