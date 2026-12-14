module

public import Mathlib.Algebra.Order.Floor.Semifield
public import RiemannHypothesis.Research.ColtonClosure.PrimeBracketCheck
public import RiemannHypothesis.Research.ColtonClosure.PrimeBracketCases

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

structure Band where
  a : ℕ
  b : ℕ
  ka : ℕ
  l : ℕ
  h : ℕ
  kb : ℕ
  lb : ℕ
  u : ℕ

def bandOK (s : Band) : Bool :=
  (1053070:ℕ).ble s.a && (1:ℕ).ble s.l && logRead s.a s.ka s.l s.h &&
    (s.b.beq 0 || logRead s.b s.kb s.lb s.u)

structure OnBand (s : Band) (n : ℕ) : Prop where
  left : s.a ≤ n
  right : s.b ≠ 0 → n ≤ s.b
  start : 65536 ≤ s.a
  pos : 0 < (s.a:ℝ)
  large : 65536 ≤ n
  np : 0 < (n:ℝ)
  lp : 0 < log n
  low : 0 < gridScale s.l
  lo : gridScale s.l ≤ log n
  upper : s.b ≠ 0 → log n ≤ gridScale s.u
  loss : log n / n ≤ gridScale s.h / s.a

theorem band_sound {s : Band} {n : ℕ} (ok : bandOK s = true)
    (ha : s.a ≤ n) (hb : s.b ≠ 0 → n ≤ s.b) : OnBand s n := by
  simp only [bandOK,Bool.and_eq_true,Bool.or_eq_true,bleV,Nat.beq_eq] at ok
  obtain ⟨⟨⟨h,e⟩,g⟩,u⟩ := ok
  have l : 65536 ≤ s.a := by linarith
  have ap : (65536:ℝ) ≤ s.a := by exact_mod_cast l
  have an : (s.a:ℝ) ≤ n := by exact_mod_cast ha
  have p : 0 < (s.a:ℝ) := by linarith
  have z := log65536.1.trans_le (log_le_log (by norm_num) ap)
  have t := log_le_log p an
  have w := logRead_sound g
  refine ⟨ha,hb,l,p,l.trans ha,p.trans_le an,by linarith,?_,w.1.trans t,?_,?_⟩
  · have ep : 0 < (s.l:ℝ) := by exact_mod_cast e
    unfold gridScale; positivity
  · intro ne
    exact (log_le_log (p.trans_le an) (by exact_mod_cast hb ne : (n:ℝ) ≤ s.b)).trans
      (logRead_sound (u.resolve_left ne)).2
  · rw [div_le_div_iff₀ (p.trans_le an) p]
    nlinarith [log_tangent p (p.trans_le an),w.2]

def scaled (v : ℕ) : ℝ := v / 1000000000000
def pay (n v : ℕ) : ℝ := (v:ℝ) * (log n / n)

theorem pay_pos {s : Band} {n : ℕ} (o : OnBand s n) (v : ℕ) : 0 ≤ pay n v :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg o.lp.le o.np.le)

theorem pay_mono {s : Band} {n : ℕ} (o : OnBand s n) : Monotone (pay n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg o.lp.le o.np.le)

theorem pay_sum {n : ℕ} (t : Finset ℕ) (f : ℕ → ℕ) :
    pay n (∑ d ∈ t, f d) = ∑ d ∈ t, pay n (f d) := by
  simp [pay,sum_mul]

theorem pay_ends {n d g : ℕ} {s : Band} (o : OnBand s n) (h : gpfOf d ≤ g) :
    pay n (n/d).primeCounting ≤ pay n (ends n d).card + pay n g.primeCounting := by
  have u : (n/d).primesLE.card ≤ (ends n d).card + g.primesLE.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_le_card (Nat.primesLE_mono h)) _)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at u
  simpa only [pay,Nat.cast_add,add_mul] using pay_mono o u

theorem round_up {a b : ℕ} (hb : 0 < b) : (a:ℝ) / b ≤ ((a/b+1:ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le

theorem clipped_floor {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : scaled a ≤ x + scaled b) : scaled (a-b) ≤ x := by
  rcases le_total a b with he|he
  · simpa [scaled,Nat.sub_eq_zero_of_le he] using hx
  · unfold scaled at *
    rw [Nat.cast_sub he]; linarith

theorem scaled_div (a b : ℕ) :
    scaled (a/b) ≤ ((a:ℝ) / b) / 1000000000000 :=
  div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num)

theorem ratio_floor {n d : ℕ} {y : ℝ} (hp : 0 < (d:ℝ))
    (hn : 0 < (n:ℝ)) (hy : 0 < y) (hx : log ((n:ℝ)/d) = y)
    {c : ℝ} (h : PrimeLower ((n:ℝ)/d) c) :
    (0.957+c/y)*(log n/y)/d ≤ pay n (n/d).primeCounting := by
  unfold PrimeLower at h
  rw [Nat.floor_div_natCast,Nat.floor_natCast,hx] at h
  have hn' : 0 < n := by exact_mod_cast hn
  have z := mul_le_mul_of_nonneg_right h (log_nonneg (show (1:ℝ) ≤ n by
    exact_mod_cast (show 1 ≤ n from hn')))
  unfold pay
  field_simp at z ⊢
  linarith

theorem column_floor {s : Band} {n d : ℕ} (o : OnBand s n)
    (hd : 0 < (d:ℝ)) (hx : 17 ≤ (n:ℝ)/d)
    {c : ℝ} (hh : PrimeLower ((n:ℝ)/d) c) (hc : 0 ≤ c)
    {f : ℝ} (hf : 0 ≤ f) (hd' : f ≤ log d) (ne : s.b ≠ 0) :
    0 < gridScale s.u-f ∧
    (0.957+c/(gridScale s.u-f))*(gridScale s.u/(gridScale s.u-f))/d ≤
      pay n (n/d).primeCounting := by
  let y := log ((n:ℝ)/d)
  have ey : y = log n-log d := log_div o.np.ne' hd.ne'
  have hy : 0 < y := log_pos (by linarith)
  have hu := o.upper ne
  have ym : y ≤ gridScale s.u-f := by linarith
  have hm := hy.trans_le ym
  have hr : gridScale s.u/(gridScale s.u-f) ≤ log n/y := by
    rw [div_le_div_iff₀ hm hy]
    nlinarith [o.lp]
  have up : 0 < gridScale s.u := o.lp.trans_le hu
  have t := div_le_div_of_nonneg_left hc hy ym
  refine ⟨hm,le_trans ?_ (ratio_floor hd o.np hy rfl hh)⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) hr (div_nonneg up.le hm.le) (by positivity)) hd.le

theorem endless_floor {s : Band} {n d : ℕ} (o : OnBand s n)
    (hd : 1 ≤ (d:ℝ)) (hx : 17 ≤ (n:ℝ)/d) :
    0.957 / (d:ℝ) ≤ pay n (n/d).primeCounting := by
  have hy := log_pos (show 1 < (n:ℝ)/d by linarith)
  have hl : PrimeLower ((n:ℝ)/d) 0 := by
    unfold PrimeLower
    nlinarith [mul_le_mul_of_nonneg_right (prime_counting_lower _ hx) hy.le]
  have hr : 1 ≤ log n/log ((n:ℝ)/d) :=
    (one_le_div hy).mpr (log_le_log (by linarith) (div_le_self o.np.le hd))
  apply le_trans _ (ratio_floor (by linarith : 0 < (d:ℝ)) o.np hy rfl hl)
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ (d:ℝ))
  rw [zero_div,add_zero]
  linarith

end
end
end ExactFlickerTheorem.Research.PegBoard
