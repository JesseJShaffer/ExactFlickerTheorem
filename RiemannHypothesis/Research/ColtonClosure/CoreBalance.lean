module

public import RiemannHypothesis.Research.ColtonClosure.CoreTableValues
public import RiemannHypothesis.Research.ColtonClosure.ThreeChannelDisjointGPFRefactorable
public import RiemannHypothesis.Research.ColtonClosure.DirectCorePaid
public import RiemannHypothesis.Research.ColtonClosure.AbelArmPaid

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def paidUnits (s : Band) :=
  CoreTree.add (directPaid s) cores2 + CoreTree.add (armPaid s) cores4

def selectedArm (s : Band) (d : ℕ) := armPrimes s (CoreTree.atKey d cores4)

theorem selected_cap {s : Band} {d p : ℕ} (hd : d ∈ cores4.keys) (hp : p ∈ selectedArm s d) :
    gpfOf d < p ∧ Fresh d p ∧ 50000 < d*p := by
  obtain ⟨_,_,e,g⟩ := CoreTree.read ok4 d hd
  have h := arm_fresh g hp
  rw [e] at h
  exact h

theorem scaled_total {t : CoreTree} {a b r : ℕ} (h : CoreTree.ok r a b t = true)
    (n : ℕ) (f : Entry → ℕ) (k : ℕ → ℕ)
    (hk : ∀ d ∈ t.keys, scaled (f (CoreTree.atKey d t)) ≤ pay n (k d)) :
    scaled (CoreTree.add f t) ≤ pay n (∑ d ∈ t.keys, k d) := by
  rw [CoreTree.sum h,scaled,Nat.cast_sum,sum_div,pay_sum]
  exact sum_le_sum hk

theorem cores_paid {s : Band} {n : ℕ} (o : OnBand s n) :
    scaled (paidUnits s) + pay n (∑ d ∈ cores3.keys, (squareEnds n d).card) ≤
      pay n (countRefactorableNat n) := by
  have a : ∀ d ∈ cores2.keys, Core d ∧ d ≤ 50000 := by
    intro d hd
    obtain ⟨l,h,e,g⟩ := CoreTree.read ok2 d hd
    have w := g.hit
    rw [e] at w
    exact ⟨⟨l,w⟩,h⟩
  have b : ∀ d ∈ cores3.keys, SquareCore d := by
    intro d hd
    obtain ⟨l,_,e,g⟩ := CoreTree.read ok3 d hd
    have w := g.hit
    rw [e] at w
    exact ⟨l,w⟩
  have c : ∀ d ∈ cores4.keys, Base d := by
    intro d hd
    obtain ⟨l,_,e,g⟩ := CoreTree.read ok4 d hd
    have w := g.hit
    rw [e] at w
    exact ⟨l,w⟩
  have t := three_channel_disjoint_refactorable_lower _ _ _ (selectedArm s) a b c
    (fun _ hd _ hp => (selected_cap hd hp).2) n
  have aa := scaled_total ok2 n (directPaid s) (fun d => (ends n d).card) (by
    intro d hd
    obtain ⟨_,_,e,g⟩ := CoreTree.read ok2 d hd
    have u := direct_paid o g
    rw [e] at u
    exact u)
  have bb := scaled_total ok4 n (armPaid s)
      (fun d => ∑ p ∈ selectedArm s d, (ends n (d*p)).card) (by
    intro d hd
    obtain ⟨_,_,e,g⟩ := CoreTree.read ok4 d hd
    have u := arm_paid o g
    rw [e] at u
    exact u)
  refine le_trans ?_ (pay_mono o t)
  unfold paidUnits
  have plus (x y : ℕ) : pay n (x+y) = pay n x + pay n y := by simp [pay,add_mul]
  have sc (x y : ℕ) : scaled (x+y) = scaled x + scaled y := by simp [scaled,add_div]
  rw [sc,plus,plus]
  linarith only [aa,bb]

def piBudget (s : Band) :=
  1043500*1000000 + 1340000*1000000000000/s.l + 1

def bandTest (s : Band) := bandOK s && (piBudget s).ble (2*paidUnits s)

theorem upper_budget {s : Band} {n : ℕ} (o : OnBand s n) :
    pay n n.primeCounting ≤ scaled (piBudget s) := by
  have e : pay n n.primeCounting ≤ 1.0435 + 1.34 / log n := by
    unfold pay
    have a := o.np
    have b := o.lp
    field_simp
    linarith [prime_upper_14 n o.large]
  refine le_trans e (le_trans (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) o.low o.lo) _) ?_)
  have l := o.low
  unfold gridScale at l
  have p : 0 < s.l := by exact_mod_cast (show 0 < (s.l:ℝ) by linarith)
  rw [scaled,piBudget,Nat.add_assoc,Nat.cast_add,add_div]
  apply add_le_add
  · norm_num
  · refine le_trans ?_ (div_le_div_of_nonneg_right (round_up p) (by norm_num))
    unfold gridScale
    push_cast
    apply le_of_eq; ring

theorem test_sound {s : Band} (h : bandTest s = true)
    (n : ℕ) (ha : s.a ≤ n) (hb : s.b ≠ 0 → n ≤ s.b) :
    n.primeCounting + 2*(∑ d ∈ cores3.keys, (squareEnds n d).card) ≤ 2*countRefactorableNat n := by
  rw [bandTest,Bool.and_eq_true,bleV] at h
  have o := band_sound h.1 ha hb
  have a := upper_budget o
  have b := cores_paid o
  have c : scaled (piBudget s) ≤ 2*scaled (paidUnits s) := by
    have u : (piBudget s:ℝ) ≤ 2 * paidUnits s := by exact_mod_cast h.2
    unfold scaled; linarith
  have u : pay n (n.primeCounting + 2*(∑ d ∈ cores3.keys, (squareEnds n d).card)) ≤
      pay n (2*countRefactorableNat n) := by
    unfold pay at a b ⊢
    push_cast
    push_cast at b
    linarith only [a,b,c]
  exact_mod_cast le_of_mul_le_mul_right u (div_pos o.lp o.np)

def ColtonFrom (a : ℕ) := ∀ n : ℕ, a ≤ n → n.primeCounting + 2*(∑ d ∈ cores3.keys, (squareEnds n d).card) ≤ 2*countRefactorableNat n

theorem cover_step {s : Band} (h : bandTest s = true) (tail : ColtonFrom s.b) :
    ColtonFrom s.a := by
  intro n hn
  exact (le_total n s.b).elim (fun le => test_sound h n hn (fun _ => le)) (tail n)

theorem cover_last {s : Band} (h : bandTest s = true) (hz : s.b = 0) :
    ColtonFrom s.a :=
  fun n hn => test_sound h n hn fun ne => (ne hz).elim

end
end
end ExactFlickerTheorem.Research.PegBoard
