module

public import Topologies.Domains.PvenDomains
public import Topologies.ModularTopologies
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
@[expose] public section
open Topologies.Domains.PvenDomains FactorialPrimorialGeneratorSource PrimeWavePulseGeneratorSource
/-! # Module `#171` — `PrimePulseGenerator.RecursivePrimeWaveBankPromotion`
Constructive Stage-2 recursive Prime Wave Bank generator (`PG-REC-01`, `PGEN-GUARD-01..05`, `R2-PF02`).
All theorems are `Exact mathematical identity` (zero receipts, zero future-bank inputs, zero `Classical.choice`
on pure-`ℕ` arithmetic/constructive declarations). -/

-- 1. Constructive 0-Classical.choice Primality & Minimal-Divisor Core
private theorem two_le_of_mul_gt {p k : ℕ} (h : p < p * k) : 2 ≤ k := by
  cases k with
  | zero => rw [Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero p)
  | succ k' => cases k' with | zero => rw [Nat.mul_one] at h; exact absurd h (Nat.lt_irrefl p) | succ k'' => exact Nat.le_add_left 2 k''
private theorem not_dvd_mul_add_one {b m : ℕ} (hb : 2 ≤ b) (hbm : b ∣ m) : ¬ (b ∣ m + 1) := by
  rintro ⟨v, hv⟩; obtain ⟨u, hu⟩ := hbm
  have huv : u ≤ v := Nat.le_of_mul_le_mul_left (by rw [← hu, ← hv]; exact Nat.le_succ m) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hb)
  have h1 : b ∣ 1 := ⟨v - u, by
    have hmul : b * v = b * u + 1 := by rw [← hv, ← hu]
    exact (by rw [Nat.mul_sub_left_distrib, hmul, Nat.add_sub_cancel_left] : b * (v - u) = 1).symm⟩
  exact Nat.not_succ_le_self 1 (Nat.le_trans hb (Nat.le_of_dvd Nat.zero_lt_one h1))
private theorem not_le_two_mul_self {q : ℕ} (hq : Nat.Prime q) (hsq : q * q ≤ q) : False :=
  Nat.not_le_of_gt (Nat.lt_add_of_pos_left hq.pos) (Nat.le_trans ((Nat.two_mul q).symm ▸ Nat.mul_le_mul_right q hq.two_le) hsq)
/-- **Exact mathematical identity:** Primality from least-divisor exclusion (`0 Classical.choice`). -/
theorem prime_of_minimal_div {d : ℕ} (hd2 : 2 ≤ d) (hno : ∀ j : ℕ, 2 ≤ j → j < d → ¬ (j ∣ d)) : Nat.Prime d := by
  refine ⟨?_, ?_⟩
  · intro ⟨u, hu⟩
    exact Nat.not_succ_le_self 1 (Nat.le_trans hd2 (hu ▸ Nat.le_of_dvd Nat.zero_lt_one ⟨(u⁻¹ : ℕˣ), u.mul_inv.symm⟩))
  · intro a b hab; cases a with
    | zero => rw [Nat.zero_mul] at hab; exact absurd (hab ▸ hd2) (Nat.not_le_of_gt (Nat.succ_pos 1))
    | succ a' => cases a' with
      | zero => exact Or.inl ⟨1, rfl⟩
      | succ a'' => cases b with
        | zero => rw [Nat.mul_zero] at hab; exact absurd (hab ▸ hd2) (Nat.not_le_of_gt (Nat.succ_pos 1))
        | succ b' => cases b' with
          | zero => exact Or.inr ⟨1, rfl⟩
          | succ b'' =>
            have h2a : (a'' + 2) * 1 < (a'' + 2) * (b'' + 2) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ (Nat.succ_pos b'')) (Nat.succ_pos _)
            rw [Nat.mul_one, ← hab] at h2a; exact absurd ⟨b'' + 2, hab⟩ (hno (a'' + 2) (Nat.le_add_left 2 a'') h2a)
theorem constructive_prime_two : Nat.Prime 2 := prime_of_minimal_div (Nat.le_refl 2) (fun _ hj hlt _ => Nat.not_lt_of_ge hj hlt)
theorem constructive_prime_dvd_mul {p a b : ℕ} (hp : Nat.Prime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  (hp.eq_one_or_self_of_dvd (Nat.gcd p a) (Nat.gcd_dvd_left p a)).elim
    (fun h1 => Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 hd)) (fun hpeq => Or.inl (hpeq ▸ Nat.gcd_dvd_right p a))
theorem constructive_coprime_of_prime_not_dvd {p a : ℕ} (hp : Nat.Prime p) (hnd : ¬ (p ∣ a)) : Nat.Coprime p a :=
  (hp.eq_one_or_self_of_dvd (Nat.gcd p a) (Nat.gcd_dvd_left p a)).elim id (fun hpeq => absurd (hpeq ▸ Nat.gcd_dvd_right p a) hnd)
def firstDivUpTo (n k fuel : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => n) (fun _ rec j => if (n % j == 0) then j else rec (j + 1)) fuel k
def minDiv (n : ℕ) : ℕ := if n ≤ 1 then 1 else firstDivUpTo n 2 (n - 2)
private theorem firstDivUpTo_zero (n k : ℕ) : firstDivUpTo n k 0 = n := rfl
private theorem firstDivUpTo_succ (n k fuel : ℕ) :
    firstDivUpTo n k (fuel + 1) = if (n % k == 0) then k else firstDivUpTo n (k + 1) fuel := rfl
private theorem firstDivUpTo_spec : ∀ fuel n k : ℕ, 2 ≤ k → k + fuel = n →
    k ≤ firstDivUpTo n k fuel ∧ firstDivUpTo n k fuel ≤ n ∧ firstDivUpTo n k fuel ∣ n ∧ (∀ d : ℕ, k ≤ d → d < firstDivUpTo n k fuel → ¬ (d ∣ n))
  | 0, n, k, _, hsum => by rw [firstDivUpTo_zero]; subst hsum; exact ⟨Nat.le_refl k, Nat.le_refl k, dvd_refl k, fun _ hd hlt _ => Nat.not_lt_of_ge hd hlt⟩
  | fuel + 1, n, k, hk, hsum => by
    rw [firstDivUpTo_succ]; cases hmod : (n % k == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ (k ∣ n) := fun hd => by have hz := Nat.mod_eq_zero_of_dvd hd; rw [hz] at hmod; exact Bool.noConfusion hmod
      obtain ⟨h1, h2, h3, h4⟩ := firstDivUpTo_spec fuel n (k + 1) (Nat.le_trans hk (Nat.le_succ k)) (by rw [← hsum]; ring)
      exact ⟨Nat.le_trans (Nat.le_succ k) h1, h2, h3, fun d hd hlt => (Nat.eq_or_lt_of_le hd).elim (fun heq => heq ▸ hndvd) (fun hlt_d => h4 d hlt_d hlt)⟩
    · simp only [↓reduceIte]; exact ⟨Nat.le_refl k, hsum ▸ Nat.le_add_right k (fuel + 1), Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod), fun _ hd hlt _ => Nat.not_lt_of_ge hd hlt⟩
theorem minDiv_spec {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ minDiv n ∧ minDiv n ≤ n ∧ minDiv n ∣ n ∧ Nat.Prime (minDiv n) ∧ (∀ d : ℕ, 2 ≤ d → d < minDiv n → ¬ (d ∣ n)) := by
  unfold minDiv; simp only [Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn), ↓reduceIte]
  obtain ⟨h1, h2, h3, h4⟩ := firstDivUpTo_spec (n - 2) n 2 (Nat.le_refl 2) (Nat.add_sub_of_le hn)
  exact ⟨h1, h2, h3, prime_of_minimal_div h1 (fun j hj hlt hdvd_j => h4 j hj hlt (dvd_trans hdvd_j h3)), h4⟩
private theorem minDiv_lt_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) : minDiv n < n :=
  (Nat.eq_or_lt_of_le (minDiv_spec hn).2.1).elim (fun heq => absurd (heq ▸ (minDiv_spec hn).2.2.2.1) hnp) id
theorem minDiv_sq_le_of_lt {n : ℕ} (hn : 2 ≤ n) (hlt : minDiv n < n) : minDiv n * minDiv n ≤ n := by
  obtain ⟨_, _, hdvd, _, hno⟩ := minDiv_spec hn; obtain ⟨k, hk⟩ := hdvd
  obtain ⟨hk_d2, hdk, hk_dvd, _, _⟩ := minDiv_spec (two_le_of_mul_gt (by rw [← hk]; exact hlt))
  have hle_dk : minDiv n ≤ minDiv k := (Nat.lt_or_ge (minDiv k) (minDiv n)).elim
    (fun hlt_k => absurd (dvd_trans hk_dvd ⟨minDiv n, by rw [mul_comm, ← hk]⟩) (hno (minDiv k) hk_d2 hlt_k)) id
  have hle : minDiv n * minDiv n ≤ minDiv n * k := Nat.mul_le_mul_left (minDiv n) (Nat.le_trans hle_dk hdk)
  rwa [← hk] at hle

-- 2. Constructive Stage-2 Prime Enumerator (`genPrimeAt`, `genPrimorial`)
def minCoprimeInRange (W k fuel : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => W + 1) (fun _ rec j => if (Nat.gcd j W == 1) then j else rec (j + 1)) fuel k
def nextHeadCandidate (W : ℕ) : ℕ := minCoprimeInRange W 2 (W - 1)
def genPrimorial (n : ℕ) : ℕ := Nat.rec 2 (fun _ W => nextHeadCandidate W * W) n
def genPrimeAt (n : ℕ) : ℕ := Nat.rec 2 (fun m _ => nextHeadCandidate (genPrimorial m)) n

theorem genPrimeAt_zero : genPrimeAt 0 = 2 := rfl
theorem genPrimorial_zero : genPrimorial 0 = 2 := rfl
theorem genPrimorial_succ (n : ℕ) : genPrimorial (n + 1) = genPrimeAt (n + 1) * genPrimorial n := rfl
theorem genPrimeAt_small_values :
    genPrimeAt 1 = 3 ∧ genPrimeAt 2 = 5 ∧ genPrimeAt 3 = 7 ∧
    genPrimorial 1 = 6 ∧ genPrimorial 2 = 30 ∧ genPrimorial 3 = 210 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coprime_succ_self (W : ℕ) : Nat.Coprime (W + 1) W := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left W)
private theorem two_add_pred_eq_succ {W : ℕ} (h1 : 1 ≤ W) : 2 + (W - 1) = W + 1 := by
  have hsub : W - 1 + 1 = W := Nat.sub_add_cancel h1; rw [show 2 + (W - 1) = (W - 1 + 1) + 1 by ring, hsub]

private theorem minCoprimeInRange_zero (W k : ℕ) : minCoprimeInRange W k 0 = W + 1 := rfl
private theorem minCoprimeInRange_succ (W k fuel : ℕ) :
    minCoprimeInRange W k (fuel + 1) = if (Nat.gcd k W == 1) then k else minCoprimeInRange W (k + 1) fuel := rfl
private theorem minCoprimeInRange_spec : ∀ fuel W k : ℕ, 2 ≤ k → k + fuel = W + 1 →
    k ≤ minCoprimeInRange W k fuel ∧ minCoprimeInRange W k fuel ≤ W + 1 ∧ Nat.Coprime (minCoprimeInRange W k fuel) W ∧
    (∀ m : ℕ, k ≤ m → m < minCoprimeInRange W k fuel → ¬ Nat.Coprime m W)
  | 0, W, k, _, hsum => by
    rw [minCoprimeInRange_zero, Nat.add_zero] at *; subst hsum
    exact ⟨Nat.le_refl _, Nat.le_refl _, coprime_succ_self W, fun _ hm hlt _ => Nat.not_lt_of_ge hm hlt⟩
  | fuel + 1, W, k, hk, hsum => by
    rw [minCoprimeInRange_succ]; cases hgcd : (Nat.gcd k W == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnc : ¬ Nat.Coprime k W := fun hc => by have h1 : Nat.gcd k W = 1 := hc; rw [h1] at hgcd; exact Bool.noConfusion hgcd
      obtain ⟨h1, h2, h3, h4⟩ := minCoprimeInRange_spec fuel W (k + 1) (Nat.le_trans hk (Nat.le_succ k)) (by rw [← hsum]; ring)
      exact ⟨Nat.le_trans (Nat.le_succ k) h1, h2, h3, fun m hm hlt =>
        (Nat.eq_or_lt_of_le hm).elim (fun heq => heq ▸ hnc) (fun hlt_m => h4 m hlt_m hlt)⟩
    · simp only [↓reduceIte]
      exact ⟨Nat.le_refl k, hsum ▸ Nat.le_add_right k (fuel + 1), beq_iff_eq.mp hgcd, fun _ hm hlt _ => Nat.not_lt_of_ge hm hlt⟩

private theorem nextHeadCandidate_step {W p : ℕ} (hW2 : 2 ≤ W)
    (h_dvd : ∀ r : ℕ, Nat.Prime r → (r ∣ W ↔ r ≤ p)) :
    let q := nextHeadCandidate W
    p < q ∧ q ≤ W + 1 ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m → m < q → ¬ Nat.Prime m) ∧
    (∀ r : ℕ, Nat.Prime r → (r ∣ q * W ↔ r ≤ q)) := by
  dsimp only; have h1 : 1 ≤ W := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hW2
  obtain ⟨hq2, hq_le, hq_cop, hq_min⟩ := minCoprimeInRange_spec (W - 1) W 2 (Nat.le_refl 2) (two_add_pred_eq_succ h1)
  have hq_prime : Nat.Prime (nextHeadCandidate W) := by
    obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec hq2
    rcases Nat.eq_or_lt_of_le hd_le with heq | hlt
    · unfold nextHeadCandidate; rw [← heq]; exact hd_prime
    · have hndvd_W : ¬ (minDiv (nextHeadCandidate W) ∣ W) := fun hdW => by
        have hd1 : minDiv (minCoprimeInRange W 2 (W - 1)) ∣ Nat.gcd (minCoprimeInRange W 2 (W - 1)) W := Nat.dvd_gcd hd_dvd hdW
        rw [hq_cop.gcd_eq_one] at hd1; exact hd_prime.not_dvd_one hd1
      exact absurd (constructive_coprime_of_prime_not_dvd hd_prime hndvd_W) (hq_min _ hd2 hlt)
  have hq_ndvd : ¬ (nextHeadCandidate W ∣ W) := fun hdW => by
    have hd1 : minCoprimeInRange W 2 (W - 1) ∣ Nat.gcd (minCoprimeInRange W 2 (W - 1)) W := Nat.dvd_gcd (dvd_refl _) hdW
    rw [hq_cop.gcd_eq_one] at hd1; exact hq_prime.not_dvd_one hd1
  have hp_lt_q : p < nextHeadCandidate W :=
    (Nat.lt_or_ge p (nextHeadCandidate W)).elim id (fun hle => absurd ((h_dvd _ hq_prime).mpr hle) hq_ndvd)
  have h_no_mid : ∀ m : ℕ, p < m → m < nextHeadCandidate W → ¬ Nat.Prime m := fun m hpm hmq hm_prime =>
    hq_min m hm_prime.two_le hmq (constructive_coprime_of_prime_not_dvd hm_prime
      (fun hdW => Nat.not_lt_of_ge ((h_dvd m hm_prime).mp hdW) hpm))
  refine ⟨hp_lt_q, hq_le, hq_prime, h_no_mid, fun r hr => ⟨fun hr_dvd =>
    (constructive_prime_dvd_mul hr hr_dvd).elim (Nat.le_of_dvd hq_prime.pos)
      (fun hrW => Nat.le_trans ((h_dvd r hr).mp hrW) (Nat.le_of_lt hp_lt_q)), fun hrq =>
    (Nat.eq_or_lt_of_le hrq).elim (fun heq => heq ▸ dvd_mul_right _ W) (fun hlt =>
      (Nat.lt_or_ge p r).elim (fun hpr => absurd hr (h_no_mid r hpr hlt))
        (fun hrp => dvd_mul_of_dvd_right ((h_dvd r hr).mpr hrp) _))⟩⟩

theorem genPrimeAt_and_genPrimorial_spec (n : ℕ) :
    2 ≤ genPrimorial n ∧ Nat.Prime (genPrimeAt n) ∧ genPrimeAt n ≤ genPrimorial n ∧
    (∀ q : ℕ, Nat.Prime q → (q ∣ genPrimorial n ↔ q ≤ genPrimeAt n)) ∧
    genPrimeAt n < genPrimeAt (n + 1) ∧ (∀ m : ℕ, genPrimeAt n < m → m < genPrimeAt (n + 1) → ¬ Nat.Prime m) := by
  induction n with
  | zero =>
    have h_dvd2 : ∀ q : ℕ, Nat.Prime q → (q ∣ 2 ↔ q ≤ 2) := fun q hq =>
      ⟨fun hd => Nat.le_of_dvd (Nat.succ_pos 1) hd, fun hle => by rw [le_antisymm hle hq.two_le]⟩
    obtain ⟨hlt, _, _, hno, _⟩ := nextHeadCandidate_step (Nat.le_refl 2) h_dvd2
    exact ⟨Nat.le_refl 2, constructive_prime_two, Nat.le_refl 2, h_dvd2, hlt, hno⟩
  | succ m ih =>
    obtain ⟨hW2, _, _, h_dvd, _, _⟩ := ih
    obtain ⟨_, _, hq_prime, _, h_dvd'⟩ := nextHeadCandidate_step hW2 h_dvd
    have hW'_2 : 2 ≤ nextHeadCandidate (genPrimorial m) * genPrimorial m := Nat.le_trans hW2 (Nat.le_mul_of_pos_left _ hq_prime.pos)
    have hq_le_W' : nextHeadCandidate (genPrimorial m) ≤ nextHeadCandidate (genPrimorial m) * genPrimorial m :=
      Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hW2)
    obtain ⟨hlt', _, _, hno', _⟩ := nextHeadCandidate_step hW'_2 h_dvd'
    exact ⟨hW'_2, hq_prime, hq_le_W', h_dvd', hlt', hno'⟩
theorem genPrimeAt_prime (n : ℕ) : Nat.Prime (genPrimeAt n) := (genPrimeAt_and_genPrimorial_spec n).2.1
theorem genPrimeAt_step_lt (n : ℕ) : genPrimeAt n < genPrimeAt (n + 1) := (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.1
theorem genPrimorial_two_le (n : ℕ) : 2 ≤ genPrimorial n := (genPrimeAt_and_genPrimorial_spec n).1
theorem genPrimeAt_strictMono : StrictMono genPrimeAt := fun i j hij => by
  induction hij with | refl => exact genPrimeAt_step_lt i | @step m _ ih => exact Nat.lt_trans ih (genPrimeAt_step_lt m)
theorem genPrimeAt_le_genPrimorial_add_one (n : ℕ) : genPrimeAt (n + 1) ≤ genPrimorial n + 1 :=
  (nextHeadCandidate_step (genPrimorial_two_le n) (genPrimeAt_and_genPrimorial_spec n).2.2.2.1).2.1
theorem genPrimeAt_le_pred_of_gt_two {n : ℕ} (hW : 2 < genPrimorial n) : genPrimeAt (n + 1) ≤ genPrimorial n - 1 := by
  set W := genPrimorial n; have h1 : 1 ≤ W := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (genPrimorial_two_le n)
  have hcop_pred : Nat.Coprime (W - 1) W := ((Nat.sub_add_cancel h1) ▸ coprime_succ_self (W - 1)).symm
  have hmin := (minCoprimeInRange_spec (W - 1) W 2 (Nat.le_refl 2) (two_add_pred_eq_succ h1)).2.2.2 (W - 1) (Nat.le_sub_of_add_le hW)
  exact (Nat.lt_or_ge (W - 1) (nextHeadCandidate W)).elim (fun hgt => absurd hcop_pred (hmin hgt)) id
theorem genPrimorial_next_lt_sq (n : ℕ) : genPrimorial (n + 1) < (genPrimorial n + 1) * (genPrimorial n + 1) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (genPrimeAt_le_genPrimorial_add_one n))
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _))
-- 3. Authoritative Recursive Stage State, Bank Extension & Fast Path
def extendBankLead (H : Finset ℕ) (M T : ℕ) : Finset ℕ :=
  H ∪ (Finset.Ioc M T).filter (fun x => ∀ q ∈ H, ¬ (q * q ≤ x ∧ q ∣ x))
structure GeneratedStageState where
  stageIdx : ℕ
  current : ℕ
  head : Finset ℕ
  primorial : ℕ
  rawUnitCoset : Finset ℕ
  bankLead : ℕ
  bank : Finset ℕ
def generatedStageStep (S : GeneratedStageState) : GeneratedStageState :=
  let q := nextHeadCandidate S.primorial; let W' := q * S.primorial; let M' := max S.bankLead W'
  { stageIdx := S.stageIdx + 1, current := q, head := insert q S.head, primorial := W',
    rawUnitCoset := prefixSurvivors W', bankLead := M', bank := extendBankLead S.bank S.bankLead M' }
def generatedStage (n : ℕ) : GeneratedStageState :=
  Nat.rec { stageIdx := 0, current := 2, head := {2}, primorial := 2, rawUnitCoset := prefixSurvivors 2, bankLead := 2, bank := {2} }
    (fun _ S => generatedStageStep S) n
def fastHeadFromBank (B : Finset ℕ) (p : ℕ) : ℕ :=
  let C := B.filter (fun b => p < b); if h : C.Nonempty then C.min' h else p + 1
def IsCompleteBank (B : Finset ℕ) (M : ℕ) : Prop := ∀ x : ℕ, x ∈ B ↔ 2 ≤ x ∧ x ≤ M ∧ Nat.Prime x
def StageInvariant (n : ℕ) (S : GeneratedStageState) : Prop :=
  S.stageIdx = n ∧ S.current = genPrimeAt n ∧ S.primorial = genPrimorial n ∧
  S.rawUnitCoset = prefixSurvivors (genPrimorial n) ∧
  (∀ h : ℕ, h ∈ S.head ↔ ∃ k ≤ n, h = genPrimeAt k) ∧
  S.head.card = n + 1 ∧ ∏ h ∈ S.head, h = S.primorial ∧
  S.primorial ≤ S.bankLead ∧ IsCompleteBank S.bank S.bankLead

private theorem extendBankLead_complete_of_bound {B : Finset ℕ} {M T : ℕ}
    (hM2 : 2 ≤ M) (hB : IsCompleteBank B M) (hMT : M ≤ T) (h_sq_bound : ∀ d : ℕ, Nat.Prime d → d * d ≤ T → d ≤ M) :
    IsCompleteBank (extendBankLead B M T) T := by
  intro x; unfold extendBankLead; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]; rw [hB x]
  refine ⟨fun h => ?_, fun ⟨hx2, hxT, hxp⟩ => (Nat.lt_or_ge M x).elim
    (fun hMx => Or.inr ⟨⟨hMx, hxT⟩, fun q hq ⟨hq_sq, hqd⟩ =>
      have hqp := ((hB q).mp hq).2.2
      (hxp.eq_one_or_self_of_dvd q hqd).elim (fun h1 => hqp.ne_one h1) (fun hqx => not_le_two_mul_self hqp (hqx ▸ hq_sq))⟩)
    (fun hxM => Or.inl ⟨hx2, hxM, hxp⟩)⟩
  rcases h with ⟨hx2, hxM, hxp⟩ | ⟨⟨hMx, hxT⟩, hsurv⟩
  · exact ⟨hx2, Nat.le_trans hxM hMT, hxp⟩
  · have hx2 : 2 ≤ x := Nat.le_trans hM2 (Nat.le_of_lt hMx); refine ⟨hx2, hxT, ?_⟩
    obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec hx2
    exact (Nat.eq_or_lt_of_le hd_le).elim (fun heq => heq ▸ hd_prime) fun hlt =>
      have hsq := minDiv_sq_le_of_lt hx2 hlt
      absurd ⟨hsq, hd_dvd⟩ (hsurv (minDiv x) ((hB _).mpr ⟨hd2, h_sq_bound _ hd_prime (Nat.le_trans hsq hxT), hd_prime⟩))

theorem generatedBank_square_extension_exact {B : Finset ℕ} {M T : ℕ}
    (hM2 : 2 ≤ M) (hB : IsCompleteBank B M) (hMT : M ≤ T) (hT_sq : T < (M + 1) * (M + 1)) :
    IsCompleteBank (extendBankLead B M T) T ∧
    (∀ x ∈ Finset.Ioc M T, (x ∉ extendBankLead B M T ↔ ∃ q ∈ B, IsFirstOwner x q ∧ q * q ≤ x) ∧
      (¬ Nat.Prime x → minDiv x ∈ B ∧ minDiv x * minDiv x ≤ x)) := by
  have hbound : ∀ d : ℕ, Nat.Prime d → d * d ≤ T → d ≤ M := fun d _ hdsq =>
    (Nat.lt_or_ge M d).elim (fun hgt => absurd (Nat.le_trans (Nat.mul_le_mul hgt hgt) hdsq) (Nat.not_le_of_gt hT_sq)) id
  have hcomp := extendBankLead_complete_of_bound hM2 hB hMT hbound
  refine ⟨hcomp, fun x hx => ?_⟩
  obtain ⟨hMx, hxT⟩ := Finset.mem_Ioc.mp hx; have hx2 : 2 ≤ x := Nat.le_trans hM2 (Nat.le_of_lt hMx)
  have hnp_info : ¬ Nat.Prime x → minDiv x ∈ B ∧ IsFirstOwner x (minDiv x) ∧ minDiv x * minDiv x ≤ x := fun hnp => by
    obtain ⟨hd2, _, hd_dvd, hd_prime, hd_no⟩ := minDiv_spec hx2
    have hsq := minDiv_sq_le_of_lt hx2 (minDiv_lt_of_not_prime hx2 hnp)
    exact ⟨(hB _).mpr ⟨hd2, hbound _ hd_prime (Nat.le_trans hsq hxT), hd_prime⟩, ⟨hd2, hd_dvd, hd_no⟩, hsq⟩
  refine ⟨?_, fun hnp => ⟨(hnp_info hnp).1, (hnp_info hnp).2.2⟩⟩; rw [hcomp x]
  refine ⟨fun hnot => ?_, fun ⟨q, hq, ⟨_, hqd, _⟩, hsq⟩ ⟨_, _, hxp⟩ => ?_⟩
  · obtain ⟨hqB, hown, hsq⟩ := hnp_info (fun hp => hnot ⟨hx2, hxT, hp⟩); exact ⟨minDiv x, hqB, hown, hsq⟩
  · have hqp := ((hB q).mp hq).2.2
    exact (hxp.eq_one_or_self_of_dvd q hqd).elim (fun h1 => hqp.ne_one h1) (fun hqx => not_le_two_mul_self hqp (hqx ▸ hsq))
private theorem generatedStage_succ_def (m : ℕ) : generatedStage (m + 1) = generatedStageStep (generatedStage m) := rfl
theorem generatedStage_invariant (n : ℕ) : StageInvariant n (generatedStage n) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, Finset.prod_singleton _ 2, Nat.le_refl 2, ?_⟩
    · intro h; change h ∈ ({2} : Finset ℕ) ↔ _; rw [Finset.mem_singleton]
      exact ⟨fun heq => ⟨0, Nat.le_refl 0, heq⟩, fun ⟨k, hk, heq⟩ => heq ▸ (Nat.le_zero.mp hk) ▸ rfl⟩
    · intro x; change x ∈ ({2} : Finset ℕ) ↔ 2 ≤ x ∧ x ≤ 2 ∧ Nat.Prime x; rw [Finset.mem_singleton]
      exact ⟨fun heq => ⟨heq ▸ Nat.le_refl 2, heq ▸ Nat.le_refl 2, heq ▸ constructive_prime_two⟩, fun ⟨h2, hle, _⟩ => le_antisymm hle h2⟩
  | succ m ih =>
    obtain ⟨hidx, _, hW, _, hhead, hcard, hprod, hlead, hbank⟩ := ih
    rw [generatedStage_succ_def, generatedStageStep, hW]
    set q := nextHeadCandidate (genPrimorial m); set W' := q * genPrimorial m
    set M := (generatedStage m).bankLead; set M' := max M W'
    have hq_notin : q ∉ (generatedStage m).head := fun hmem => by
      obtain ⟨k, hk, hqk⟩ := (hhead q).mp hmem
      have hlt := genPrimeAt_strictMono (Nat.lt_succ_of_le hk); rw [← hqk] at hlt; exact Nat.lt_irrefl _ hlt
    have hhead' : ∀ h : ℕ, h ∈ insert q (generatedStage m).head ↔ ∃ k ≤ m + 1, h = genPrimeAt k := fun h => by
      rw [Finset.mem_insert, hhead]
      exact ⟨fun h1 => h1.elim (fun heq => ⟨m + 1, Nat.le_refl _, heq⟩) (fun ⟨k, hk, heq⟩ => ⟨k, Nat.le_trans hk (Nat.le_succ m), heq⟩),
             fun ⟨k, hk, heq⟩ => (Nat.eq_or_lt_of_le hk).elim (fun hk1 => Or.inl (heq ▸ hk1 ▸ rfl)) (fun hlt => Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, heq⟩)⟩
    have hM2 : 2 ≤ M := Nat.le_trans (genPrimorial_two_le m) (hW ▸ hlead)
    have hM'_lt_sq : M' < (M + 1) * (M + 1) := by
      rcases Nat.lt_or_ge M W' with hgt | hle
      · change max M W' < (M + 1) * (M + 1); rw [max_eq_right (Nat.le_of_lt hgt)]
        have hWM : genPrimorial m ≤ M := hW ▸ hlead
        exact Nat.lt_of_lt_of_le (genPrimorial_next_lt_sq m) (Nat.mul_le_mul (Nat.succ_le_succ hWM) (Nat.succ_le_succ hWM))
      · change max M W' < (M + 1) * (M + 1); rw [max_eq_left hle]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
    exact ⟨congrArg (· + 1) hidx, rfl, rfl, rfl, hhead',
      by rw [Finset.card_insert_of_notMem hq_notin, hcard],
      by rw [Finset.prod_insert hq_notin, hprod, hW],
      le_max_right M W', (generatedBank_square_extension_exact hM2 hbank (le_max_left M W') hM'_lt_sq).1⟩
theorem generatedStage_zero :
    (generatedStage 0).primorial = 2 ∧ (generatedStage 0).current = 2 ∧ (generatedStage 0).head = {2} ∧
    (generatedStage 0).head.card = 1 ∧ 2 ≤ (generatedStage 0).bankLead ∧ (generatedStage 0).bank = {2} := ⟨rfl, rfl, rfl, rfl, Nat.le_refl 2, rfl⟩
theorem generatedStage_head_card (n : ℕ) : (generatedStage n).head.card = n + 1 := (generatedStage_invariant n).2.2.2.2.2.1
theorem generatedStage_step_fields (n : ℕ) :
    (generatedStage (n + 1)).current = genPrimeAt (n + 1) ∧ (generatedStage (n + 2)).current = genPrimeAt (n + 2) ∧
    (generatedStage (n + 1)).primorial = genPrimeAt (n + 1) * (generatedStage n).primorial ∧
    (generatedStage (n + 1)).bankLead = max (generatedStage n).bankLead (generatedStage (n + 1)).primorial ∧
    (generatedStage n).primorial ≤ (generatedStage n).bankLead := by
  obtain ⟨_, _, hW1, _, _, _, _, hlead1, _⟩ := generatedStage_invariant n
  obtain ⟨_, hcur1, hW2, _, _, _, _, _, _⟩ := generatedStage_invariant (n + 1)
  obtain ⟨_, hcur2, _, _, _, _, _, _, _⟩ := generatedStage_invariant (n + 2)
  exact ⟨hcur1, hcur2, by rw [hW2, hW1, genPrimorial_succ], rfl, hlead1⟩
private theorem prime_mem_of_dvd_head_prod {T : Finset ℕ} {r : ℕ} (hr : Nat.Prime r)
    (hT : ∀ t ∈ T, Nat.Prime t) (hd : r ∣ ∏ t ∈ T, t) : r ∈ T := by
  induction T using Finset.induction_on with
  | empty => exact absurd hd hr.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    exact (constructive_prime_dvd_mul hr hd).elim
      (fun hra => ((hT a (Finset.mem_insert_self a s)).eq_one_or_self_of_dvd r hra).elim
        (fun h1 => absurd h1 hr.ne_one) (fun heq => heq ▸ Finset.mem_insert_self a s))
      (fun hrs => Finset.mem_insert_of_mem (ih (fun t ht => hT t (Finset.mem_insert_of_mem ht)) hrs))
theorem generatedHead_next_minimal_survivor (n : ℕ) :
    let S := generatedStage n; let surv := (Finset.Icc 2 (S.primorial + 1)).filter (fun x => ∀ h ∈ S.head, ¬ (h ∣ x))
    (∃ hne : surv.Nonempty, surv.min' hne = genPrimeAt (n + 1)) ∧
    (2 < S.primorial → genPrimeAt (n + 1) ∈ S.bank ∧ fastHeadFromBank S.bank S.current = genPrimeAt (n + 1)) ∧
    (generatedStage 0).primorial = 2 ∧ (generatedStage 1).current = 3 := by
  dsimp only; obtain ⟨_, hcur, hW, _, hhead, _, hprod, hlead, hbank⟩ := generatedStage_invariant n
  have hspec := genPrimeAt_and_genPrimorial_spec n
  set S := generatedStage n; set surv := (Finset.Icc 2 (S.primorial + 1)).filter (fun x => ∀ h ∈ S.head, ¬ (h ∣ x))
  have hq_mem : genPrimeAt (n + 1) ∈ surv := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨(genPrimeAt_prime (n + 1)).two_le, hW ▸ genPrimeAt_le_genPrimorial_add_one n⟩, fun h hh hdvd => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hhead h).mp hh
    exact ((genPrimeAt_prime (n + 1)).eq_one_or_self_of_dvd (genPrimeAt k) hdvd).elim
      (genPrimeAt_prime k).ne_one (fun heq => Nat.lt_irrefl _ (heq ▸ genPrimeAt_strictMono (Nat.lt_succ_of_le hk)))
  have hne : surv.Nonempty := ⟨genPrimeAt (n + 1), hq_mem⟩
  have hmin_eq : surv.min' hne = genPrimeAt (n + 1) := by
    apply le_antisymm (Finset.min'_le surv _ hq_mem)
    obtain ⟨hm_icc, hm_no⟩ := Finset.mem_filter.mp (Finset.min'_mem surv hne)
    obtain ⟨hm2, hm_hi⟩ := Finset.mem_Icc.mp hm_icc; set m := surv.min' hne
    have hm_prime : Nat.Prime m := by
      obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec hm2
      exact (Nat.eq_or_lt_of_le hd_le).elim (fun heq => by rw [← heq]; exact hd_prime) fun hlt =>
        absurd (Finset.min'_le surv (minDiv m) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd2, Nat.le_trans (Nat.le_of_lt hlt) hm_hi⟩, fun h hh hdvd_h => hm_no h hh (dvd_trans hdvd_h hd_dvd)⟩))
          (Nat.not_le_of_gt hlt)
    exact (Nat.lt_or_ge m (genPrimeAt (n + 1))).elim
      (fun hlt => (Nat.lt_or_ge (genPrimeAt n) m).elim (fun hpm => absurd hm_prime (hspec.2.2.2.2.2 m hpm hlt))
        fun hmp => absurd (dvd_refl m) (hm_no m (prime_mem_of_dvd_head_prod hm_prime
          (fun t ht => by obtain ⟨k, _, rfl⟩ := (hhead t).mp ht; exact genPrimeAt_prime k)
          (by rw [hprod, hW]; exact (hspec.2.2.2.1 m hm_prime).mpr hmp)))) id
  refine ⟨⟨hne, hmin_eq⟩, fun hW2 => ?_, rfl, rfl⟩
  have hq_le_M : genPrimeAt (n + 1) ≤ S.bankLead := Nat.le_trans
    (Nat.le_trans (hW ▸ genPrimeAt_le_pred_of_gt_two (hW ▸ hW2)) (Nat.sub_le S.primorial 1)) hlead
  have hq_bank : genPrimeAt (n + 1) ∈ S.bank :=
    (hbank _).mpr ⟨(genPrimeAt_prime (n + 1)).two_le, hq_le_M, genPrimeAt_prime (n + 1)⟩
  set C := S.bank.filter (fun b => S.current < b); have hq_C : genPrimeAt (n + 1) ∈ C := Finset.mem_filter.mpr ⟨hq_bank, hcur ▸ genPrimeAt_step_lt n⟩
  have hC_ne : C.Nonempty := ⟨genPrimeAt (n + 1), hq_C⟩
  have hfast : fastHeadFromBank S.bank S.current = genPrimeAt (n + 1) := by
    unfold fastHeadFromBank; change (if h : C.Nonempty then C.min' h else S.current + 1) = genPrimeAt (n + 1)
    simp only [hC_ne, ↓reduceDIte]; apply le_antisymm (Finset.min'_le C _ hq_C)
    have hm := Finset.mem_filter.mp (Finset.min'_mem C hC_ne)
    exact (Nat.lt_or_ge (C.min' hC_ne) (genPrimeAt (n + 1))).elim
      (fun hlt => absurd ((hbank _).mp hm.1).2.2 (hspec.2.2.2.2.2 _ (hcur ▸ hm.2) hlt)) id
  exact ⟨hq_bank, hfast⟩
theorem fullBankLead_square_frontier {B : Finset ℕ} {M : ℕ} (hM2 : 2 ≤ M) (hB : IsCompleteBank B M) :
    let E := M * (∏ b ∈ B, b) + 1; let P := (∏ b ∈ B, b) + 1; let C := (Finset.Ioc M E).filter (fun x => ∀ b ∈ B, ¬ (b ∣ x))
    M < P ∧ P ≤ E ∧ (∀ b ∈ B, ¬ (b ∣ E)) ∧ (∀ b ∈ B, ¬ (b ∣ P)) ∧ ∃ hne : C.Nonempty, let r := C.min' hne
      M < r ∧ r ≤ P ∧ r ≤ E ∧ Nat.Prime r ∧ (∀ m : ℕ, M < m → m < r → ¬ Nat.Prime m) ∧
      (∀ T : ℕ, M ≤ T → T < r * r → IsCompleteBank (extendBankLead B M T) T) ∧ (∀ b ∈ B, ¬ (b ∣ r * r)) := by
  dsimp only; set prodB := ∏ b ∈ B, b; set E := M * prodB + 1; set P := prodB + 1; set C := (Finset.Ioc M E).filter (fun x => ∀ b ∈ B, ¬ (b ∣ x))
  have hprod_pos : 1 ≤ prodB := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun b hb => ((hB b).mp hb).2.2.ne_zero)
  have hP_le_E : P ≤ E := Nat.succ_le_succ (Nat.le_mul_of_pos_left prodB (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hM2))
  have hM_lt_P : M < P := (Nat.lt_or_ge prodB M).elim (fun hlt =>
    have hs := minDiv_spec (Nat.succ_le_succ hprod_pos)
    absurd hs.2.2.1 (not_dvd_mul_add_one hs.1 (Finset.dvd_prod_of_mem _ ((hB _).mpr ⟨hs.1, Nat.le_trans hs.2.1 hlt, hs.2.2.2.1⟩)))) Nat.lt_succ_of_le
  have hndvd_E : ∀ b ∈ B, ¬ (b ∣ E) := fun b hb => not_dvd_mul_add_one ((hB b).mp hb).2.2.two_le (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hb) M)
  have hndvd_P : ∀ b ∈ B, ¬ (b ∣ P) := fun b hb => not_dvd_mul_add_one ((hB b).mp hb).2.2.two_le (Finset.dvd_prod_of_mem _ hb)
  have hP_mem : P ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM_lt_P, hP_le_E⟩, hndvd_P⟩
  have hne : C.Nonempty := ⟨P, hP_mem⟩; set r := C.min' hne
  have hr_mem := Finset.mem_filter.mp (Finset.min'_mem C hne); obtain ⟨hrM, hrE⟩ := Finset.mem_Ioc.mp hr_mem.1; have hr_no := hr_mem.2
  have hr_prime : Nat.Prime r := by
    obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec (Nat.le_trans hM2 (Nat.le_of_lt hrM))
    exact (Nat.eq_or_lt_of_le hd_le).elim (fun heq => by dsimp only [r]; rw [← heq]; exact hd_prime) fun hlt =>
      have hM_lt_d : M < minDiv r := (Nat.lt_or_ge M (minDiv r)).elim id (fun h2 => absurd hd_dvd (hr_no (minDiv r) ((hB _).mpr ⟨hd2, h2, hd_prime⟩)))
      absurd (Finset.min'_le C (minDiv r) (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM_lt_d, Nat.le_trans (Nat.le_of_lt hlt) hrE⟩, fun b hb hbd => hr_no b hb (dvd_trans hbd hd_dvd)⟩)) (Nat.not_le_of_gt hlt)
  have hno_mid : ∀ m : ℕ, M < m → m < r → ¬ Nat.Prime m := fun m hMm hmr hm_prime =>
    Nat.not_lt_of_ge (Finset.min'_le C m (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hMm, Nat.le_trans (Nat.le_of_lt hmr) hrE⟩,
      fun b hb hbm => (hm_prime.eq_one_or_self_of_dvd b hbm).elim (fun h1 => ((hB b).mp hb).2.2.ne_one h1) (fun heq => Nat.not_lt_of_ge (heq ▸ ((hB b).mp hb).2.1) hMm)⟩)) hmr
  refine ⟨hM_lt_P, hP_le_E, hndvd_E, hndvd_P, hne, hrM, Finset.min'_le C P hP_mem, hrE, hr_prime, hno_mid, ?_, ?_⟩
  · intro T hMT hT_r2; refine extendBankLead_complete_of_bound hM2 hB hMT (fun d hd hdsq => ?_)
    have hdr : d < r := (Nat.lt_or_ge d r).elim id (fun h2 => absurd (Nat.le_trans (Nat.mul_le_mul h2 h2) hdsq) (Nat.not_le_of_gt hT_r2))
    exact (Nat.lt_or_ge M d).elim (fun h1 => absurd hd (hno_mid d h1 hdr)) id
  · intro b hb hdvd; exact (constructive_prime_dvd_mul ((hB b).mp hb).2.2 hdvd).elim (hr_no b hb) (hr_no b hb)
-- 4. Primorial & Factorial Promotion and Old-State Preservation
private theorem primorial_rawOwner_population_conservation {W : ℕ} (hW1 : 1 ≤ W) :
    Nat.totient W + ∑ q ∈ (Finset.Icc 2 W).filter (fun q => Nat.Prime q ∧ q ∣ W), (primorialRawOwnerFiber W q).card = W := by
  set P_W := (Finset.Icc 2 W).filter (fun q => Nat.Prime q ∧ q ∣ W)
  set N_W := (Finset.range W).filter (fun x => ¬ Nat.Coprime W x)
  have h_tot_split : Nat.totient W + N_W.card = W := by
    unfold Nat.totient N_W
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range W) (fun x => W.Coprime x) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hsum; exact hsum
  have h_pw_biu : P_W.biUnion (primorialRawOwnerFiber W) = N_W := by
    ext x; simp only [Finset.mem_biUnion]
    refine ⟨fun ⟨_, _, hx⟩ => (Finset.mem_filter.mp hx).1, fun hx => ?_⟩
    have hq_prime : Nat.Prime (rawPrimorialOwner W x) := Nat.minFac_prime (Finset.mem_filter.mp hx).2
    have hq_dvd_W : rawPrimorialOwner W x ∣ W := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left W x)
    exact ⟨rawPrimorialOwner W x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.two_le, Nat.le_of_dvd hW1 hq_dvd_W⟩, hq_prime, hq_dvd_W⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have h_pdisj : Set.PairwiseDisjoint (↑P_W : Set ℕ) (primorialRawOwnerFiber W) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.card_biUnion h_pdisj, h_pw_biu, h_tot_split]
theorem primorialPromotion_with_old_complete_bank (n : ℕ) :
    let S := generatedStage n; let S' := generatedStage (n + 1); let q := genPrimeAt (n + 1)
    S'.primorial = q * S.primorial ∧ S'.primorial < (S.primorial + 1) * (S.primorial + 1) ∧
    S'.bankLead = max S.bankLead S'.primorial ∧ IsCompleteBank S'.bank S'.bankLead ∧
    (Z_poly S.primorial q = (P_poly S.primorial).comp ((Polynomial.X : Polynomial ℤ) ^ q) ∧
     P_poly S'.primorial = P_poly S.primorial * R_poly S.primorial q - Z_poly S.primorial q) ∧
    (Nat.totient S'.primorial + ∑ p ∈ (Finset.Icc 2 S'.primorial).filter (fun p => Nat.Prime p ∧ p ∣ S'.primorial),
      (primorialRawOwnerFiber S'.primorial p).card = S'.primorial) := by
  dsimp only
  obtain ⟨_, _, hW1, _, _, _, _, _, _⟩ := generatedStage_invariant n
  obtain ⟨_, _, hW2, _, _, _, _, _, hbank2⟩ := generatedStage_invariant (n + 1)
  have hW_pos : 0 < (generatedStage n).primorial := Nat.lt_of_lt_of_le (Nat.succ_pos 1) (hW1 ▸ genPrimorial_two_le n)
  have hq_ndvd : ¬ (genPrimeAt (n + 1) ∣ (generatedStage n).primorial) := fun hd =>
    Nat.not_lt_of_ge (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ (genPrimeAt_prime (n + 1))).mp (hW1 ▸ hd)) (genPrimeAt_step_lt n)
  have hrec := prefix_wave_next_prime_recurrence hW_pos (genPrimeAt_prime (n + 1)) hq_ndvd
  have hcons := primorial_rawOwner_population_conservation (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (hW2 ▸ genPrimorial_two_le (n + 1)))
  have hW'_eq : (generatedStage (n + 1)).primorial = genPrimeAt (n + 1) * (generatedStage n).primorial := by rw [hW2, hW1, genPrimorial_succ]
  exact ⟨hW'_eq, by rw [hW2, hW1]; exact genPrimorial_next_lt_sq n, rfl, hbank2, ⟨hrec.1, hW'_eq ▸ hrec.2.1⟩, hcons⟩
theorem factorialExec_eq_nat_factorial (n : ℕ) : factorialExec n = Nat.factorial n := by
  induction n with | zero => rfl | succ m ih => unfold factorialExec Nat.factorial; rw [ih]
theorem factorial_ge_self_and_succ_lt_sq {N : ℕ} (_hN2 : 2 ≤ N) :
    N ≤ factorialExec N ∧ factorialExec (N + 1) < (factorialExec N + 1) * (factorialExec N + 1) := by
  have hN_le : N ≤ factorialExec N := factorialExec_eq_nat_factorial N ▸ Nat.self_le_factorial N
  exact ⟨hN_le, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_succ hN_le))
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _))⟩
theorem genPrimorial_dvd_factorialExec (n : ℕ) : genPrimorial n ∣ factorialExec (genPrimeAt n) := by
  induction n with
  | zero => exact dvd_refl 2
  | succ m ih =>
    have hfac_dvd : factorialExec (genPrimeAt m) ∣ factorialExec (genPrimeAt (m + 1) - 1) := by
      rw [factorialExec_eq_nat_factorial, factorialExec_eq_nat_factorial]
      exact Nat.factorial_dvd_factorial (Nat.le_sub_of_add_le (genPrimeAt_step_lt m))
    have hsucc : (genPrimeAt (m + 1) - 1) + 1 = genPrimeAt (m + 1) := Nat.sub_add_cancel (genPrimeAt_prime (m + 1)).pos
    rw [← hsucc, factorialExec, hsucc, genPrimorial_succ]
    exact Nat.mul_dvd_mul_left (genPrimeAt (m + 1)) (dvd_trans ih hfac_dvd)
def factorialBank (n : ℕ) : Finset ℕ :=
  Nat.rec ∅ (fun k prev => if k = 0 then ∅ else if k = 1 then {2} else extendBankLead prev (factorialExec k) (factorialExec (k + 1))) n
def iteratedExtendBank (B : Finset ℕ) (M k : ℕ) : Finset ℕ × ℕ :=
  Nat.rec (B, M) (fun _ res => let M' := (res.2 + 1) * (res.2 + 1) - 1; (extendBankLead res.1 res.2 M', M')) k
private theorem factorialBank_complete (k : ℕ) : IsCompleteBank (factorialBank (k + 2)) (factorialExec (k + 2)) := by
  induction k with
  | zero =>
    intro x; change x ∈ ({2} : Finset ℕ) ↔ 2 ≤ x ∧ x ≤ 2 ∧ Nat.Prime x; rw [Finset.mem_singleton]
    exact ⟨fun heq => ⟨heq ▸ Nat.le_refl 2, heq ▸ Nat.le_refl 2, heq ▸ constructive_prime_two⟩, fun ⟨h2, hle, _⟩ => le_antisymm hle h2⟩
  | succ k ih =>
    have hk2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
    have hM2 : 2 ≤ factorialExec (k + 2) := Nat.le_trans hk2 (factorial_ge_self_and_succ_lt_sq hk2).1
    have h_le : factorialExec (k + 2) ≤ factorialExec (k + 3) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hstep : factorialBank (k + 3) = extendBankLead (factorialBank (k + 2)) (factorialExec (k + 2)) (factorialExec (k + 3)) := by
      change (if k + 2 = 0 then ∅ else if k + 2 = 1 then {2} else extendBankLead (factorialBank (k + 2)) (factorialExec (k + 2)) (factorialExec (k + 3))) = _
      have hne0 : k + 2 ≠ 0 := Nat.succ_ne_zero _; have hne1 : k + 2 ≠ 1 := fun h => Nat.succ_ne_zero k (Nat.succ.inj h)
      simp only [hne0, hne1, ↓reduceIte]
    rw [hstep]
    exact (generatedBank_square_extension_exact hM2 ih h_le (factorial_ge_self_and_succ_lt_sq hk2).2).1

theorem factorialPromotion_with_old_complete_bank :
    (∀ N : ℕ, 2 ≤ N → IsCompleteBank (factorialBank N) (factorialExec N)) ∧
    (∀ p q : ℕ, p < q → factorialExec q = q * factorialExec p * ∏ k ∈ Finset.Ioo p q, k) ∧
    (7 * factorialExec 5 = 840 ∧ factorialExec 7 = 5040 ∧ 7 * factorialExec 5 ≠ factorialExec 7) ∧
    (∀ (B : Finset ℕ) (M k : ℕ), 2 ≤ M → IsCompleteBank B M → let res := iteratedExtendBank B M k; M + k ≤ res.2 ∧ IsCompleteBank res.1 res.2) := by
  refine ⟨fun N hN => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN; exact factorialBank_complete k, ?_,
    ⟨rfl, rfl, by change (840 : ℕ) ≠ 5040; norm_num⟩, ?_⟩
  · intro p q hpq; induction q generalizing p with
    | zero => exact absurd hpq (Nat.not_lt_zero p)
    | succ q' ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hpq) with h_eq | hlt
      · have hemp : Finset.Ioo p (q' + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hx; exact Nat.not_lt_of_ge (Nat.succ_le_of_lt (h_eq ▸ h1)) h2
        rw [hemp, Finset.prod_empty, mul_one, h_eq, factorialExec]
      · have hIoo : Finset.Ioo p (q' + 1) = insert q' (Finset.Ioo p q') := by
          ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]
          exact ⟨fun ⟨hpx, hx_lt⟩ => (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hx_lt)).elim Or.inl (fun hx_q => Or.inr ⟨hpx, hx_q⟩),
            fun h => h.elim (fun heq => ⟨heq ▸ hlt, heq ▸ Nat.lt_succ_self _⟩) (fun ⟨hpx, hx_q⟩ => ⟨hpx, Nat.lt_trans hx_q (Nat.lt_succ_self _)⟩)⟩
        rw [hIoo, Finset.prod_insert (fun hm => Nat.lt_irrefl _ (Finset.mem_Ioo.mp hm).2), factorialExec, ih p hlt]; ring
  · intro B M k hM2 hB; induction k with
    | zero => exact ⟨Nat.le_refl M, hB⟩
    | succ k' ih =>
      obtain ⟨hMk, hBc⟩ := ih; set res := iteratedExtendBank B M k'
      have hres2 : 2 ≤ res.2 := Nat.le_trans hM2 (Nat.le_trans (Nat.le_add_right M k') hMk)
      set M' := (res.2 + 1) * (res.2 + 1) - 1
      have hM_lt_M' : res.2 < M' := by
        have h1 : 2 ≤ res.2 + 1 := Nat.succ_le_succ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hres2)
        have h3 : (res.2 + 1) + 1 ≤ (res.2 + 1) * (res.2 + 1) := Nat.le_trans
          ((Nat.two_mul (res.2 + 1)).symm ▸ Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) h1) _) (Nat.mul_le_mul_right _ h1)
        exact Nat.lt_of_succ_le (Nat.le_sub_of_add_le (Nat.add_comm 1 (res.2 + 1) ▸ h3))
      have hM'_lt_sq : M' < (res.2 + 1) * (res.2 + 1) := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos 0)
      exact ⟨Nat.le_trans (Nat.succ_le_succ hMk) hM_lt_M',
        (generatedBank_square_extension_exact hres2 hBc (Nat.le_of_lt hM_lt_M') hM'_lt_sq).1⟩
theorem generatedBank_promotion_preserves_old_state (n : ℕ) :
    let S := generatedStage n; let S' := generatedStage (n + 1)
    S.head ⊆ S'.head ∧ S.primorial ∣ S'.primorial ∧ S.bankLead ≤ S'.bankLead ∧
    S.bank ⊆ S'.bank ∧ S'.bank.filter (fun x => x ≤ S.bankLead) = S.bank ∧
    (∀ x : ℕ, ¬ (Nat.Prime x ∧ (¬ Nat.Prime x ∧ 2 ≤ x)) ∧ ¬ (x = 1 ∧ Nat.Prime x)) := by
  dsimp only
  obtain ⟨_, _, hW1, _, _, _, _, _, hbank1⟩ := generatedStage_invariant n
  obtain ⟨_, _, hW2, _, _, _, _, _, hbank2⟩ := generatedStage_invariant (n + 1)
  refine ⟨Finset.subset_insert _ _, ⟨genPrimeAt (n + 1), ?_⟩, le_max_left _ _, Finset.subset_union_left, ?_,
    fun x => ⟨fun ⟨hp, hnp, _⟩ => hnp hp, fun ⟨h1x, hp⟩ => hp.ne_one h1x⟩⟩
  · rw [hW2, hW1, genPrimorial_succ, mul_comm]
  · ext x; rw [Finset.mem_filter, hbank2, hbank1]
    exact ⟨fun ⟨⟨hx2, _, hxp⟩, hxM⟩ => ⟨hx2, hxM, hxp⟩, fun ⟨hx2, hxM, hxp⟩ => ⟨⟨hx2, Nat.le_trans hxM (le_max_left _ _), hxp⟩, hxM⟩⟩
-- 5. Staggered Species-Birth Register (`R2-PF02`, 0 Classical.choice)
private theorem not_dvd_prime_of_lt {p j : ℕ} (hp : Nat.Prime p) (hj2 : 2 ≤ j) (hjp : j < p) (hd : j ∣ p) : False := by
  obtain ⟨_, hd_le, hd_dvd, hd_p, _⟩ := minDiv_spec hj2
  exact (hp.eq_one_or_self_of_dvd (minDiv j) (dvd_trans hd_dvd hd)).elim hd_p.ne_one (fun heq => Nat.not_lt_of_ge (heq ▸ hd_le) hjp)
theorem first_p_owned_composite_eq_sq {p : ℕ} (hp : Nat.Prime p) :
    IsFirstOwner (p * p) p ∧ p < p * p ∧ (∀ m : ℕ, p < m → IsFirstOwner m p → p * p ≤ m) := by
  have hp2 : p < p * p := by have h := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos; rwa [mul_one] at h
  refine ⟨⟨hp.two_le, dvd_mul_right p p, fun j hj2 hjp hdvd => ?_⟩, hp2, ?_⟩
  · obtain ⟨hd2, hd_le, hd_dvd, hd_p, _⟩ := minDiv_spec hj2
    exact (constructive_prime_dvd_mul hd_p (dvd_trans hd_dvd hdvd)).elim (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp)) (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp))
  · rintro m hpm ⟨_, ⟨k, hk⟩, hno⟩; obtain ⟨hd2, hd_le, hd_dvd, _, _⟩ := minDiv_spec (two_le_of_mul_gt (hk ▸ hpm))
    have hp_le_d : p ≤ minDiv k := (Nat.lt_or_ge (minDiv k) p).elim (fun hlt => absurd (hk ▸ dvd_mul_of_dvd_right hd_dvd p) (hno (minDiv k) hd2 hlt)) id
    exact hk ▸ Nat.mul_le_mul_left p (Nat.le_trans hp_le_d hd_le)
theorem first_p_owned_mixed_semiprime_eq_mul {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) :
    IsFirstOwner (p * q) p ∧ p * p < p * q ∧
    (∀ m : ℕ, p < m → IsFirstOwner m p → ¬ (p * p ∣ m) → (∀ r : ℕ, Nat.Prime r → p < r → q ≤ r) → p * q ≤ m) := by
  refine ⟨⟨hp.two_le, dvd_mul_right p q, fun j hj2 hjp hdvd => ?_⟩, Nat.mul_lt_mul_of_pos_left hpq hp.pos, ?_⟩
  · obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec hj2
    exact (constructive_prime_dvd_mul hd_prime (dvd_trans hd_dvd hdvd)).elim (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp)) (not_dvd_prime_of_lt hq hd2 (Nat.lt_trans (Nat.lt_of_le_of_lt hd_le hjp) hpq))
  · rintro m hpm ⟨_, ⟨k, hk⟩, hno⟩ hnp2 hq_min; obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec (two_le_of_mul_gt (hk ▸ hpm))
    have hp_lt_d : p < minDiv k := (Nat.lt_or_ge p (minDiv k)).elim id fun hle => (Nat.eq_or_lt_of_le hle).elim (fun heq => absurd (hk ▸ Nat.mul_dvd_mul_left p (heq ▸ hd_dvd)) hnp2) (fun hlt2 => absurd (hk ▸ dvd_mul_of_dvd_right hd_dvd p) (hno (minDiv k) hd2 hlt2))
    exact hk ▸ Nat.mul_le_mul_left p (Nat.le_trans (hq_min (minDiv k) hd_prime hp_lt_d) hd_le)
theorem first_p_owned_after_sq_eq_min_mul_cube {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) (hq_min : ∀ r : ℕ, Nat.Prime r → p < r → q ≤ r) :
    IsFirstOwner (min (p * q) (p ^ 3)) p ∧ p * p < min (p * q) (p ^ 3) ∧
    (∀ m : ℕ, p * p < m → IsFirstOwner m p → min (p * q) (p ^ 3) ≤ m) ∧
    (min (2 * 3) (2 ^ 3) = 6 ∧ (2 ^ 3 : ℕ) < 2 * 5 ∧ min (3 * 5) (3 ^ 3) = 15) := by
  have hcube_own : IsFirstOwner (p ^ 3) p := by
    refine ⟨hp.two_le, ⟨p * p, by ring⟩, fun j hj2 hjp hdvd => ?_⟩
    obtain ⟨hd2, hd_le, hd_dvd, hd_prime, _⟩ := minDiv_spec hj2
    exact (constructive_prime_dvd_mul hd_prime ((show p ^ 3 = p * (p * p) by ring) ▸ dvd_trans hd_dvd hdvd)).elim (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp)) fun hdpp => (constructive_prime_dvd_mul hd_prime hdpp).elim (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp)) (not_dvd_prime_of_lt hp hd2 (Nat.lt_of_le_of_lt hd_le hjp))
  have hmix := first_p_owned_mixed_semiprime_eq_mul hp hq hpq
  have hcube_gt : p * p < p ^ 3 := by have h1 := Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos hp.pos hp.pos); rwa [mul_one, ← (show p ^ 3 = p * p * p by ring)] at h1
  refine ⟨(Nat.le_total (p * q) (p ^ 3)).elim (fun hle => (min_eq_left hle).symm ▸ hmix.1) (fun hge => (min_eq_right hge).symm ▸ hcube_own),
    lt_min hmix.2.1 hcube_gt, fun m hm_gt hm_own => ?_, ⟨rfl, Nat.lt_succ_of_lt (Nat.lt_succ_self 8), rfl⟩⟩
  have hp_lt_m : p < m := Nat.lt_trans (first_p_owned_composite_eq_sq hp).2.1 hm_gt
  refine (Nat.lt_or_ge m (p ^ 3)).elim (fun hlt_cube => Nat.le_trans (min_le_left _ _) (hmix.2.2 m hp_lt_m hm_own (fun ⟨t, ht⟩ => by
    have ht_lt : t < p := (Nat.lt_or_ge t p).elim id fun h2 => absurd (Nat.mul_le_mul_left (p * p) h2) (Nat.not_le_of_gt (ht ▸ (show p ^ 3 = (p * p) * p by ring) ▸ hlt_cube))
    obtain ⟨hd2, hd_le, hd_dvd, _, _⟩ := minDiv_spec (two_le_of_mul_gt (ht ▸ hm_gt))
    exact hm_own.2.2 (minDiv t) hd2 (Nat.lt_of_le_of_lt hd_le ht_lt) (ht ▸ dvd_mul_of_dvd_right hd_dvd (p * p))) hq_min)) (fun hle_cube => Nat.le_trans (min_le_right _ _) hle_cube)
end
end ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
