module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PrimitiveNormRailsPureZMod

@[expose] public section

local instance threePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem threeRoots {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    IsSquare (-3 : ZMod p) ↔ 3 ∣ p - 1 := by
  classical
  have nz (k : ℕ) (h : 0 < k) (lt : k < p) : (k : ZMod p) ≠ 0 :=
    fun e => (Nat.not_le_of_gt lt) (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff k p).mp e))
  have two : (2 : ZMod p) ≠ 0 := nz 2 (by norm_num) (lt_trans (by norm_num) hp)
  have three : (3 : ZMod p) ≠ 0 := nz 3 (by norm_num) hp
  constructor
  · rintro ⟨x,hx⟩
    let w := (x - 1) / 2
    have hw : 2*w = x-1 := by simpa [w, mul_comm] using div_mul_cancel₀ (x-1) two
    have hs : x^2 = -3 := by simpa [pow_two] using hx.symm
    have he : w^2+w+1=0 := by
      apply mul_left_cancel₀ (mul_ne_zero two two)
      calc
        (2*2)*(w^2+w+1) = (2*w)^2+2*(2*w)+4 := by ring
        _ = (x-1)^2+2*(x-1)+4 := by rw [hw]
        _ = x^2+3 := by ring
        _ = 0 := by rw [hs]; ring
        _ = (2*2)*0 := by simp
    have w0 : w ≠ 0 := by intro h; simp [h] at he
    have w1 : w ≠ 1 := by
      intro h
      apply three
      calc
        3 = (1 : ZMod p)^2+1+1 := by ring
        _ = 0 := by simpa only [h] using he
    have wh : w^3=1 := sub_eq_zero.mp (calc
      w^3-1 = (w-1)*(w^2+w+1) := by ring
      _ = 0 := by rw [he,mul_zero])
    let u := Units.mk0 w w0
    have hu : orderOf u = 3 := orderOf_eq_prime
      (Units.ext (by simpa [u] using wh))
      (fun h => w1 (congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) h))
    simpa only [hu] using ZMod.orderOf_units_dvd_card_sub_one u
  · intro h
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    have card : orderOf g = p-1 := by
      simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hg
    have g0 : orderOf g ≠ 0 := by rw [card]; exact Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_trans (by norm_num) hp))
    let u := g^(orderOf g/3)
    have hu : orderOf u = 3 := orderOf_pow_orderOf_div g0 (by simpa only [card] using h)
    obtain ⟨hc,hn⟩ := orderOf_eq_prime_iff.mp hu
    let w : ZMod p := u
    have w3 : w^3 = 1 := by simpa [w] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hc
    have w1 : w-1 ≠ 0 := fun h0 => hn (Units.ext (sub_eq_zero.mp h0))
    have eq : (w-1)*(w^2+w+1)=0 := calc
      _ = w^3-1 := by ring
      _ = 0 := by rw [w3,sub_self]
    have hw := (mul_eq_zero.mp eq).resolve_left w1
    refine ⟨2*w+1, ?_⟩
    calc
      -3 = 4*(w^2+w+1)-3 := by simp only [hw,mul_zero,zero_sub]
      _ = (2*w+1)*(2*w+1) := by ring

private theorem negOne {p : ℕ} [Fact p.Prime] (h : p%4=3) : legendreSym p (-1) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).2
  simpa only [Int.cast_neg,Int.cast_one] using
    (fun he : IsSquare (-1 : ZMod p) => (ZMod.exists_sq_eq_neg_one_iff.mp he) h)

private theorem residue {p r : ℕ} (hr : 0 < r) (h : p%12=r) :
    (p-1)%3=(r-1)%3 := by
  have H : p = 12*(p/12)+r := by simpa [h] using (Nat.div_add_mod p 12).symm
  calc
    _ = (12*(p/12)+(r-1))%3 := by conv_lhs => rw [H, Nat.add_sub_assoc hr]
    _ = _ := by simp [Nat.add_mod, Nat.mul_mod]

private theorem rail4 (p : ℕ) : p%4 = (p%12)%4 :=
  (Nat.mod_mod_of_dvd p (show 4 ∣ 12 from ⟨3,rfl⟩)).symm

private theorem eliminate {p : ℕ} [Fact p.Prime] {a k D : ℤ}
    (h : legendreSym p D = -1) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2-D*k^2 := fun hit => prim (legendreSym.prime_dvd_of_eq_neg_one h hit)

theorem gaussian {p : ℕ} [Fact p.Prime] {a k : ℤ}
    (rail : p%12=7 ∨ p%12=11) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2+k^2 := by
  have h4 : p%4=3 := by rcases rail with h|h <;> rw [rail4 p,h]
  simpa using eliminate (a:=a) (k:=k) (negOne h4) prim

private theorem inertThree {p : ℕ} [Fact p.Prime] (rail : p%12=5 ∨ p%12=11) :
    legendreSym p (-3) = -1 := by
  have hp : 3<p := lt_of_lt_of_le (by rcases rail with h|h <;> rw [h] <;> norm_num : 3<p%12) (Nat.mod_le p 12)
  have hn : ¬ 3 ∣ p-1 := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    rcases rail with h|h <;> rw [residue (by norm_num) h] at hz <;> norm_num at hz
  apply (legendreSym.eq_neg_one_iff p).2
  simpa using (fun h : IsSquare (-3 : ZMod p) => hn ((threeRoots hp).mp h))

theorem eisenstein {p : ℕ} [Fact p.Prime] {a k : ℤ}
    (rail : p%12=5 ∨ p%12=11) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2+3*k^2 := by
  simpa using eliminate (a:=a) (k:=k) (inertThree rail) prim

theorem real_norm {p : ℕ} [Fact p.Prime] {a k : ℤ}
    (rail : p%12=5 ∨ p%12=7) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2-3*k^2 := by
  have hm : legendreSym p (-3) = legendreSym p (-1)*legendreSym p 3 := by simpa only [neg_one_mul] using legendreSym.mul p (-1) 3
  apply eliminate _ prim
  rcases rail with h|h
  · have h4 : p%4≠3 := by rw [rail4 p,h] <;> norm_num
    have good : legendreSym p (-1)=1 := by
      apply (legendreSym.eq_one_iff p (a:= -1) (by simp)).2
      simpa using (ZMod.exists_sq_eq_neg_one_iff.mpr h4)
    simpa [good, inertThree (Or.inl h)] using hm.symm
  · have hp : 3<p := lt_of_lt_of_le (by rw [h] <;> norm_num : 3<p%12) (Nat.mod_le p 12)
    have hd : 3 ∣ p-1 := Nat.dvd_of_mod_eq_zero (residue (by norm_num) h)
    have nz : (3 : ZMod p) ≠ 0 := fun e => (Nat.not_le_of_gt hp)
      (Nat.le_of_dvd (by norm_num : 0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp e))
    have good : legendreSym p (-3)=1 := by
      apply (legendreSym.eq_one_iff p (a:= -3) (by simpa using nz)).2
      simpa using (threeRoots hp).mpr hd
    have h4 : p%4=3 := by rw [rail4 p,h]
    rw [good,negOne h4] at hm
    simpa using congrArg Neg.neg hm.symm

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PrimitiveNormRailsPureZMod
