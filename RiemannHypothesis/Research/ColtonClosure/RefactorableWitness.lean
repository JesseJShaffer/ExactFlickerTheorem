module

public import RiemannHypothesis.Research.ColtonClosure.AnchorCounting

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- The low word gives a prime and its multiplicity. A zero tail denotes
one or a final prime. A false factorization returns the failure value zero. -/
def tauRead : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | l+1,n,c =>
    if c.beq 0 then
      if n.beq 1 then 1 else if n.ble 1054729 && gate n then 2 else 0
    else
      let p := c%2048
      let e := c/2048%32
      let d := p^e
      if gate p && (n%d).beq 0 && (Nat.gcd p (n/d)).beq 1 then
        (e+1) * tauRead l (n/d) (c/65536)
      else 0

theorem tau_read_sound (l n c : ℕ) (hn : 0 < n) (h : 0 < tauRead l n c) :
    n.divisors.card = tauRead l n c := by
  induction l generalizing n c with
  | zero => simp [tauRead] at h
  | succ l ih =>
    rw [tauRead] at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hz
      rw [ite_eq_left hz] at h
      split
      · rename_i he
        rw [Nat.beq_eq] at he
        simp [he]
      split
      · rename_i hg
        rw [Bool.and_eq_true, bleV] at hg
        have hp := (gate_read hg.1).mp hg.2
        rw [hp.divisors]
        simp [hp.ne_one.symm]
      · split at h
        · rename_i he
          contradiction
        simp at h
    · rename_i hz
      rw [ite_eq_right hz] at h
      split
      · rename_i hg
        rw [ite_eq_left hg] at h
        simp only [Bool.and_eq_true,Nat.beq_eq] at hg
        let p := c%2048
        let e := c/2048%32
        have hp : p.Prime := (gate_read (show p ≤ 1054729 by
          exact (Nat.mod_lt c (by norm_num : 0 < 2048)).le.trans (by norm_num))).mp hg.1.1
        have hc : Nat.Coprime p (n/p^e) := hg.2
        have hd : p^e ∣ n := Nat.dvd_of_mod_eq_zero hg.1.2
        have he := Nat.mul_div_cancel' hd
        have ht := ih (n/p^e) (c/65536) (Nat.pos_of_mul_pos_left (he.symm ▸ hn))
          (Nat.pos_of_mul_pos_left h)
        calc
          _ = (p^e*(n/p^e)).divisors.card := congrArg (fun m : ℕ => m.divisors.card) he.symm
          _ = _ := by rw [(hc.pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp,
            card_map,card_range,ht]
      · split at h <;> contradiction

/-- On the square-limited terminal the unpeeled word has exactly two divisors. -/
theorem terminal_tau {p b : ℕ} (hb : 1 ≤ b) (hl : b < p) (hu : p ≤ b*b)
    (h : Nat.Coprime p (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat b)) :
    p.divisors.card = 2 := by
  have hp := (anchor_gate (by linarith : 1 < p) hl hu).mp (Nat.beq_eq.mpr h.gcd_eq_one)
  rw [hp.divisors]
  simp [hp.ne_one.symm]

theorem count_ref_step {a x b : ℕ} (ha : a < x) (hb : x ≤ b) (h : IsRefactorable x) :
    countRefactorableNat a + 1 ≤ countRefactorableNat b := by
  let s := (Icc 1 a).filter IsRefactorable
  have hx : x ∉ s := fun hf => ha.not_ge (mem_Icc.mp (mem_filter.mp hf).1).2
  change s.card + 1 ≤ _
  rw [← card_insert_of_notMem hx]
  apply card_le_card
  apply insert_subset
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by linarith,hb⟩,h⟩
  exact filter_subset_filter _ (Icc_subset_Icc_right (ha.le.trans hb))

def oneMark (a b r : ℕ) : Bool :=
  let n := r%2097152
  let t := tauRead 9 n (r/2097152)
  (a+1).ble n && n.ble b && (1:ℕ).ble t && (n%t).beq 0

theorem one_mark_sound {a b r : ℕ} (h : oneMark a b r = true) :
    countRefactorableNat a + 1 ≤ countRefactorableNat b := by
  simp only [oneMark,Bool.and_eq_true,bleV,Nat.beq_eq] at h
  have hn : 0 < r%2097152 := by linarith [h.1.1.1]
  refine count_ref_step h.1.1.1 h.1.1.2 ⟨hn.ne',?_⟩
  rw [tau_read_sound _ _ _ hn h.1.2]
  exact Nat.dvd_of_mod_eq_zero h.2

/-- Each leaf is a 128-bit record. Cutting just below the right-hand
median certifies that no address can be credited twice. -/
def marks : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,b,k,c => if k.beq 0 then a.ble b else oneMark a b c
  | h+1,a,b,k,c =>
    if k.ble 1 then (if k.beq 0 then a.ble b else oneMark a b c) else
      let v := 1 <<< (128*(k/2))
      let m := c/v%2097152 - 1
      marks h a m (k/2) (c%v) && marks h m b (k-k/2) (c/v)

theorem marks_base {a b k c : ℕ} (u : k ≤ 1) (v : (if k.beq 0 then a.ble b else oneMark a b c) = true) :
      countRefactorableNat a + k ≤ countRefactorableNat b := by
    rcases Nat.eq_zero_or_pos k with he | he
    · subst k
      simp at v
      exact count_ref_mono v
    have e : k = 1 := by linarith
    subst k
    exact one_mark_sound (r := c) v

theorem marks_sound (l a b k c : ℕ) (hk : k ≤ 2^l) (h : marks l a b k c = true) :
    countRefactorableNat a + k ≤ countRefactorableNat b := by
  induction l generalizing a b k c with
  | zero => exact marks_base (c := c) hk h
  | succ l ih =>
    rw [marks] at h
    split at h
    · rename_i hs
      exact marks_base (c := c) (bleV.mp hs) h
    · rw [Bool.and_eq_true] at h
      have u := ih _ _ _ _ (half_room hk).1 h.1
      have v := ih _ _ _ _ (half_room hk).2 h.2
      rw [← Nat.add_sub_of_le (Nat.div_le_self k 2), ← add_assoc]
      exact (Nat.add_le_add_right u _).trans v

theorem colton_monotone_block_interval (a b : ℕ) (_hab : a ≤ b)
    (h : Nat.primeCounting b ≤ 2 * countRefactorableNat a) :
    ∀ n : ℕ, a ≤ n → n ≤ b → Nat.primeCounting n ≤ 2 * countRefactorableNat n :=
  fun _ ha hb => (Nat.monotone_primeCounting hb).trans
    (h.trans (Nat.mul_le_mul_left 2 (count_ref_mono ha)))

def ColtonPrefix (b p t : ℕ) : Prop :=
  b.primeCounting = p ∧ t ≤ countRefactorableNat b ∧
    ∀ n ≤ b, Nat.primeCounting n ≤ 2 * countRefactorableNat n

theorem prefix_seed : ColtonPrefix 0 0 0 := by
  refine ⟨Nat.primeCounting_zero,Nat.zero_le _,?_⟩
  intro n hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.primeCounting_zero]
  exact Nat.zero_le _

def blockOK (a p t b i k c : ℕ) : Bool :=
  a.ble b && b.ble 1054729 && (b-a).ble 16384 && k.ble 1024 &&
    (p+i).ble (2*t) && (primeBlock 14 a (b-a)).beq i && marks 10 a b k c

theorem prefix_advance {a p t : ℕ} (ha : ColtonPrefix a p t) (b i k c : ℕ)
    (ok : blockOK a p t b i k c = true) : ColtonPrefix b (p+i) (t+k) := by
  simp only [blockOK,Bool.and_eq_true,bleV,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hab,hu⟩,hd⟩,hk⟩,hm⟩,he⟩,hf⟩ := ok
  have hx := prime_block_exact 14 a (b-a) hd (by rwa [Nat.add_sub_of_le hab])
  rw [Nat.add_sub_of_le hab,he,ha.1] at hx
  refine ⟨hx.symm,(Nat.add_le_add_right ha.2.1 _).trans (marks_sound 10 a b k c hk hf),?_⟩
  intro n hn
  rcases le_total n a with h|h
  · exact ha.2.2 n h
  exact colton_monotone_block_interval a b hab
    (hx.ge.trans (hm.trans (Nat.mul_le_mul_left _ ha.2.1))) n h hn

end
end
end ExactFlickerTheorem.Research.PegBoard
