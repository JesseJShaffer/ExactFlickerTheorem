module

public import ReciprocalPriceRungs

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eMaxExec)

@[expose] public section

set_option exponentiation.threshold 4096

/-- Every successor denominator at the chosen resolution divides this factorial. -/
def terminalScale : ℕ := Nat.factorial 1000

def markedProduct (S : Finset ℕ) (N : ℕ) : ℕ :=
  ∏ a ∈ S.filter (fun a => N^2 < a^25), a

def supportCredit (S : Finset ℕ) (N p : ℕ) : ℕ :=
  if ∀ a ∈ S.erase p, N < p*a then
    if S.card = 3 then 2872 else if S.card = 5 then 2640 else 0
  else 0

def lowerTerminalPrice (S : Finset ℕ) (N p : ℕ) : ℕ :=
  let K := ∏ a ∈ S.erase p, a
  let A := (markedProduct S N ^ 1500) ^ terminalScale
  let n := 2000 - successorBankTick N K 1000
  if K^1000 ≤ N^1280 then min A (((p^2000)^180)^(8*(terminalScale/n))) else A

theorem terminal_scale_exact {K N u : ℕ} (hN : 512 ≤ N) (hk : N < K)
    (hc : K^1000 ≤ N^1280) (hu : 1 ≤ u) (hh : K*u < (N+1)^2) :
    let n := 2000 - successorBankTick N K 1000
    721 ≤ n ∧ n ≤ 1000 ∧ n * (terminalScale/n) = terminalScale := by
  intro n
  have ht := reciprocal_price_tick_cap hN hk hc
  have h0 := (successor_bank_tick_range (by linarith : 1 ≤ N) hk hu
    (by norm_num : 0 < 1000) hh).1
  have he : n + successorBankTick N K 1000 = 2000 :=
    Nat.sub_add_cancel (by linarith)
  have hl : 721 ≤ n := by linarith
  have hm : n ≤ 1000 := by linarith
  exact ⟨hl,hm,Nat.mul_div_cancel' (Nat.dvd_factorial (by linarith) hm)⟩

theorem terminal_scale_paid {K N u : ℕ} (hN : 512 ≤ N)
    (hk : N < K) (hc : K^1000 ≤ N^1280) (hu : 1 ≤ u)
    (hl : N^2 < K*u) (hh : K*u < (N+1)^2) :
    N^(2872*terminalScale) ≤
      ((u^2000)^180)^(8*(terminalScale/(2000-successorBankTick N K 1000))) := by
  have ht := (terminal_scale_exact hN hk hc hu hh).2.2
  let n := 2000 - successorBankTick N K 1000
  have hx : 2872*terminalScale = 359*n*(8*(terminalScale/n)) := by
    calc
      _ = 2872*(n*(terminalScale/n)) := congrArg (2872*·) ht.symm
      _ = _ := by ring
  rw [hx,pow_mul N (359*n)]
  exact Nat.pow_le_pow_left (reciprocal_terminal_power hN hk hc hu hl hh).le _

theorem terminal_scale_unpaid {S : Finset ℕ} {N p : ℕ} (hN : 512 ≤ N)
    (hcard : S.card = 3 ∨ S.card = 5) (hp : ∀ a ∈ S, a ≤ N)
    (hl : N^2 < ∏ a ∈ S, a) :
    N^(supportCredit S N p * terminalScale) ≤ (markedProduct S N ^ 1500)^terminalScale := by
  have hc : S.card ≤ 5 := by rcases hcard with h|h <;> linarith
  have hv := (reciprocal_unpaid_power hN hc hp hl).2
  have hle : supportCredit S N p ≤ (54-2*S.card)*60 := by
    unfold supportCredit
    rcases hcard with h|h <;> rw [h] <;> split <;> norm_num
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ N^((54-2*S.card)*60) := Nat.pow_le_pow_right (by linarith) hle
    _ = (N^(54-2*S.card))^60 := pow_mul _ _ _
    _ ≤ (markedProduct S N ^ 25)^60 := Nat.pow_le_pow_left hv.le _
    _ = _ := (pow_mul _ 25 60).symm

/-- The lesser of the two physical prices pays the integer score without
testing membership in either of the original payment banks. -/
theorem terminal_scale_min {S : Finset ℕ} {N p : ℕ} (hN : 512 ≤ N)
    (hcard : S.card = 3 ∨ S.card = 5) (hp : ∀ a ∈ S, a ≤ N)
    (hm : p ∈ S) (hp0 : 1 ≤ p)
    (hl : N^2 < ∏ a ∈ S, a) (hh : (∏ a ∈ S, a) < (N+1)^2) :
    N^(supportCredit S N p * terminalScale) ≤ lowerTerminalPrice S N p := by
  let K := ∏ a ∈ S.erase p, a
  have he : K*p = ∏ a ∈ S, a := Finset.prod_erase_mul S id hm
  have hl' := hl.trans_eq he.symm
  have hk : N < K := by
    by_contra! hv
    rw [sq] at hl'
    exact hl'.not_ge (Nat.mul_le_mul hv (hp p hm))
  have hs : supportCredit S N p ≤ 2872 := by
    unfold supportCredit
    split_ifs <;> norm_num
  have hu := terminal_scale_unpaid (p:=p) hN hcard hp hl
  unfold lowerTerminalPrice
  dsimp only
  split
  next hc =>
    exact le_min hu ((Nat.pow_le_pow_right (by linarith : 0 < N)
      (Nat.mul_le_mul_right terminalScale hs)).trans
        (terminal_scale_paid hN hk hc hp0 hl' (he.trans_lt hh)))
  next => exact hu

/-- A debit removes the whole marked product, with the same common
denominator as the positive side. -/
theorem terminal_scale_debit {S : Finset ℕ} {N : ℕ} (hN : 512 ≤ N)
    (hpos : ∀ a ∈ S, 1 ≤ a) (hu : (∏ a ∈ S, a) < (N+1)^2) :
    (markedProduct S N ^ 1500)^terminalScale ≤ N^(3003*terminalScale) := by
  have h : markedProduct S N ≤ ∏ a ∈ S, a :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun _ _ => Nat.zero_le _) (fun a ha _ => hpos a ha)
  rw [pow_mul N]
  apply Nat.pow_le_pow_left
  have he := Nat.pow_le_pow_left (reciprocal_debit_power hN (h.trans_lt hu)).le 3
  rw [← pow_mul,← pow_mul] at he
  exact he

private theorem scale_sum_product (N : ℕ) (F : Finset ℕ) (a b : ℕ → ℕ) :
    N^((∑ i ∈ F, a i * b i) * terminalScale) =
      ∏ i ∈ F, (N^(a i * terminalScale))^(b i) := by
  simp only [Finset.sum_mul,← pow_mul,Finset.prod_pow_eq_pow_sum]
  apply congrArg (fun k : ℕ => N^k)
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- On arbitrary finite sets of physical addresses, price credits once
per shift and charge each debit according to its full multiplicity.
The bound holds without any lower hypothesis on the resulting surplus. -/
theorem integer_terminal_product {N : ℕ} (hN : 512 ≤ N) (C D : Finset ℕ)
    (S : ℕ → Finset ℕ) (p w v : ℕ → ℕ)
    (hC : ∀ x ∈ C, ((S x).card = 3 ∨ (S x).card = 5) ∧
      (∀ a ∈ S x, a ≤ N) ∧ p x ∈ S x ∧ 1 ≤ p x ∧
      N^2 < (∏ a ∈ S x, a) ∧ (∏ a ∈ S x, a) < (N+1)^2)
    (hD : ∀ x ∈ D, (∀ a ∈ S x, 1 ≤ a) ∧ (∏ a ∈ S x, a) < (N+1)^2) :
    N^((∑ x ∈ C, supportCredit (S x) N (p x) * w x) * terminalScale) *
      (∏ x ∈ D, ((markedProduct (S x) N ^ 1500)^terminalScale)^(v x)) ≤
    (∏ x ∈ C, lowerTerminalPrice (S x) N (p x) ^ (w x)) *
      N^((∑ x ∈ D, 3003 * v x) * terminalScale) := by
  rw [scale_sum_product N C (fun x => supportCredit (S x) N (p x)) w,
    scale_sum_product N D (fun _ => 3003) v]
  apply Nat.mul_le_mul
  · apply Finset.prod_le_prod
    intro x hx
    obtain ⟨hc,ha,hp,hp0,hl,hu⟩ := hC x hx
    exact Nat.pow_le_pow_left (terminal_scale_min hN hc ha hp hp0 hl hu) _
  · apply Finset.prod_le_prod
    intro x hx
    exact Nat.pow_le_pow_left (terminal_scale_debit hN (hD x hx).1 (hD x hx).2) _

/-- Debit and credit differences retain their signs even below break-even.
The positive exponent is paid in complete Newtonian binary rungs. -/
theorem binary_terminal_ratio {N a b U V : ℕ} (hN : 512 ≤ N)
    (h : N^(a*terminalScale)*V ≤ U*N^(b*terminalScale)) :
    2^(eMaxExec N 2 * ((a-b)*terminalScale))*V ≤ U*N^((b-a)*terminalScale) := by
  have h0 : 0 < N := by linarith
  have hw := (newton_height_anchor (by linarith : 2 ≤ N) (by norm_num : 2 ≤ 2)).2.1
  generalize terminalScale = m at h ⊢
  rw [pow_mul 2]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h0 (a*m))
  calc
    _ = N^(a*m)*V*N^((a-b)*m) := by ac_rfl
    _ ≤ U*N^(b*m)*N^((a-b)*m) := Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [mul_assoc,mul_assoc U (N^((b-a)*m)),← pow_add,← pow_add,
        ← Nat.add_mul,← Nat.add_mul]
      have he : b+(a-b) = b-a+a := by
        rcases le_total a b with he|he
        · rw [Nat.sub_eq_zero_of_le he,add_zero,Nat.sub_add_cancel he]
        · rw [Nat.sub_eq_zero_of_le he,zero_add,Nat.add_sub_of_le he]
      rw [he]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
