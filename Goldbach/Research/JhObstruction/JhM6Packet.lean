module

public import Goldbach.Research.JhObstruction.JhBoard
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- One digit per start selects a physical address. The radix is the
    block length, so no digit can select outside its own block. -/
def packetProduct (a w code : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => ((a+i)*30 + (code / w^i) % w) * packetProduct a w code i

theorem packet_contains {i n : ℕ} (a w code : ℕ) (hi : i < n) :
    (a+i)*30 + (code / w^i) % w ∣ packetProduct a w code n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [packetProduct]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact dvd_mul_of_dvd_right (ih hl) _
    · exact dvd_mul_right _ _

def Covers30 (h a b : ℕ) : Prop := ∀ t, a ≤ t → t < b → ¬ Blocked 30 t h

theorem Covers30.join {h a b c : ℕ} (l : Covers30 h a b) (r : Covers30 h b c) :
    Covers30 h a c := by
  intro t ha hc
  exact (lt_or_ge t b).elim (l t ha) (fun hb => r t hb hc)

/-- One factorial-absorber test certifies all selected addresses.
    The multiplier is frozen strictly below each address. -/
theorem packet_cover (h a b m code : ℕ) {F : ℕ} (hf : F = m.factorial)
    (hh : 1 ≤ h) (ha : 1 ≤ a) (hu : (b+h-1)*30 ≤ (m+1)*(m+1))
    (hp : Nat.Coprime (packetProduct a (h*30) code (b-a)) F) :
    Covers30 h a b := by
  intro t ht hb hd
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
  let x := (a+i)*30 + (code / (h*30)^i) % (h*30)
  have hx : x ∈ spanW 30 (a+i) h := by
    have he := Nat.mod_lt (code / (h*30)^i) (show 0 < h*30 by linarith)
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,by unfold x; linarith⟩
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hx
  have hs : 1 < x := by linarith
  have hdv : x ∣ packetProduct a (h*30) code (b-a) :=
    packet_contains _ _ _ (by linarith [Nat.sub_add_cancel (show a ≤ b by linarith)])
  obtain ⟨_,he,hfct,hpr,_⟩ := minDiv_spec hs
  have hlt : minDiv x < x := lt_of_le_of_ne he (fun h => hd x hx (h ▸ hpr))
  have hsq := minDiv_sq_le_of_lt hs hlt
  have hm : minDiv x ≤ m := by
    have hx' : x < (m+1)*(m+1) := by linarith [Nat.sub_add_cancel (show 1 ≤ b+h by linarith)]
    exact le_of_not_gt fun h => hx'.not_ge ((Nat.mul_self_le_mul_self h).trans hsq)
  rw [hf] at hp
  exact hpr.ne_one (Nat.eq_one_of_dvd_coprimes hp (hfct.trans hdv)
    (Nat.dvd_factorial hpr.pos hm))

/-- Short products keep the kernel reductions within the default recursion limit. -/
def packetAnchor := Nat.factorial 62 * Nat.ascFactorial 63 61 * Nat.ascFactorial 124 61 *
  Nat.ascFactorial 185 61 * Nat.ascFactorial 246 61 * Nat.ascFactorial 307 61

theorem packet_anchor_eq : packetAnchor = Nat.factorial 367 := by
  unfold packetAnchor
  rw [Nat.factorial_mul_ascFactorial 62 61,Nat.factorial_mul_ascFactorial 123 61,
    Nat.factorial_mul_ascFactorial 184 61,Nat.factorial_mul_ascFactorial 245 61,
    Nat.factorial_mul_ascFactorial 306 61]
end

end ExactFlickerTheorem.Research.FirstWave
