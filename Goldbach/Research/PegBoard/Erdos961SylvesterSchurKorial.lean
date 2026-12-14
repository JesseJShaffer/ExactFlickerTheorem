module

public import Goldbach.Research.PegBoard.Erdos961PrimePowerBounds
public import LegendreClosure.KorialFTDMFilterBank
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Factorization

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoardErdos939And961
@[expose] public section
open Finset
open LegendreClosure.KorialFTDMFilterBank
open LimitsAndBounds.PrimeProgressionPnPlusOneRules

def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

theorem erdos961_iff (k n : ℕ) : Erdos961Prop k n ↔
    ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ (i ≠ 0 ∧ ∀ p ∈ i.primeFactorsList, p < k + 1) := by
  simp only [Erdos961Prop,Nat.mem_smoothNumbers]

noncomputable def erdos961F (k : ℕ) : ℕ :=
  if 0 < k then sInf {n | Erdos961Prop k n} else 0

variable {m n a b k p : ℕ}

theorem korial_choose (hm : 1 ≤ m) (a : ℕ) :
    korial m a = a.factorial * (m+a-1).choose a := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction a with
  | zero => simp [korial]
  | succ a ih =>
    have e : m+a-1+1 = m+a := Nat.sub_add_cancel (by linarith)
    unfold korial at ih ⊢
    rw [prod_range_succ,ih,show m+(a+1)-1 = m+a-1+1 by
      rw [← add_assoc,Nat.add_sub_cancel,e],Nat.succ_descFactorial_succ,e,mul_comm]

theorem korial_source (hp : Nat.Prime p) (h : p ∣ korial m a) :
    ∃ i ∈ Set.Ico m (m+a), p ∣ i := by
  induction a with
  | zero => simp [korial,hp.not_dvd_one] at h
  | succ a ih =>
    unfold korial at h
    rw [prod_range_succ] at h
    rcases hp.dvd_mul.mp h with d|d
    · obtain ⟨i,⟨l,r⟩,hi⟩ := ih d
      exact ⟨i,⟨l,by linarith⟩,hi⟩
    exact ⟨m+a,⟨by linarith,by linarith⟩,d⟩

theorem smooth_support (hm : k+1 ≤ m)
    (h : ∀ i ∈ Set.Ico m (m+a), i ∈ Nat.smoothNumbers (k+1)) :
    ((m+a-1).choose a).primeFactors ⊆ k.primesLE := by
  intro p hc
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hc
  obtain ⟨i,hi,di⟩ := korial_source hp (a := a) (m := m) (by
    rw [korial_choose (by linarith)]; exact dvd_mul_of_dvd_right hd _)
  obtain ⟨ne,f⟩ := Nat.mem_smoothNumbers.mp (h i hi)
  exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ
    (f p ((Nat.mem_primeFactorsList ne).mpr ⟨hp,di⟩)),hp⟩

theorem support_power (hn : 0 < n) (hk : k ≤ n)
    (s : (n.choose k).primeFactors ⊆ b.primesLE) :
    n.choose k ≤ n^b.primesLE.card := by
  calc
    n.choose k = ∏ p ∈ (n.choose k).primeFactors, p^(n.choose k).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne'
    _ ≤ n^(n.choose k).primeFactors.card := prod_le_pow_card _ _ _ fun _ _ =>
      Nat.pow_factorization_choose_le hn
    _ ≤ _ := Nat.pow_le_pow_right hn (card_le_card s)

/-- At the short end each source beyond the square frontier has only one layer. -/
theorem support_primorial (hn : 0 < n) (hk : k ≤ n)
    (s : (n.choose k).primeFactors ⊆ b.primesLE) :
    n.choose k ≤ primorial b*n^n.sqrt.primesLE.card := by
  let T := (n.choose k).primeFactors
  have price : (∏ p ∈ T, p) ≤ primorial b := by
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le s fun _ hp _ => (Nat.mem_primesLE.mp hp).2.pos
  calc
    n.choose k = ∏ p ∈ T, p^(n.choose k).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne'
    _ ≤ ∏ p ∈ T, p * (if p ∈ n.sqrt.primesLE then n else 1) := by
      apply prod_le_prod
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      split
      next => exact (Nat.pow_factorization_choose_le hn).trans (Nat.le_mul_of_pos_left _ pr.pos)
      next hh =>
        have gt : n.sqrt < p := lt_of_not_ge fun he => hh (Nat.mem_primesLE.mpr ⟨he,pr⟩)
        have h : n < p^2 := by rw [sq]; exact Nat.sqrt_lt.mp gt
        simpa using Nat.pow_le_pow_right pr.pos (Nat.factorization_choose_le_one (k := k) h)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_ite_mem T n.sqrt.primesLE (fun _ => n),prod_const]
      exact Nat.mul_le_mul price (Nat.pow_le_pow_right hn (card_le_card inter_subset_right))

theorem support_frontier (hn : 0 < n) (hk : k ≤ n)
    (s : (n.choose k).primeFactors ⊆ b.primesLE) :
    n.choose k ≤ 4^b*n^n.sqrt.primesLE.card :=
  (support_primorial hn hk s).trans (Nat.mul_le_mul_right _ (primorial_le_four_pow b))

theorem no_support (l : 1 ≤ b) (c : b ≤ k) (h3 : 3*b ≤ n) (h2 : 2*k ≤ n)
    (h5 : b = 5 → 16 ≤ n) (h7 : b = 7 → 24 ≤ n)
    (s : (n.choose k).primeFactors ⊆ b.primesLE) : False := by
  have hn : 0 < n := by linarith
  have hk : k ≤ n := by linarith
  have grow (a : ℕ) (ha : b ≤ a) (u : a ≤ k) : n.choose b ≤ n.choose a := by
    induction a, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ a _ ih =>
      have h : k ≤ n/2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      exact (ih (by linarith)).trans (Nat.choose_le_succ_of_lt_half_left (by linarith))
  have e := grow k c le_rfl
  have up := e.trans (support_power hn hk s)
  rcases le_or_gt b 18 with h|h
  · exact (small_growth l h h3 h5 h7).not_ge up
  rcases le_or_gt b 1023 with h'|h'
  · exact (lower_at l (by linarith) h3 ((finite_growth h h').trans (six_growth h))).not_ge up
  apply (choose_big h h3).not_ge
  rcases le_or_gt (b*b) (64*n) with hf|hf
  · exact (Nat.mul_le_mul_left _ up).trans (far_bound h' hf)
  have c1 : 12 ≤ n.sqrt := Nat.le_sqrt.mpr (by linarith)
  have c2 : 8*n.sqrt ≤ b := by nlinarith [Nat.sqrt_le n]
  have c3 : 2*n.sqrt.primesLE.card ≤ n.sqrt := by
    linarith [rail_cap (show 3 ≤ n.sqrt by linarith)]
  have d := near_bound (by linarith : 0 < n.sqrt) c2 h3 (Nat.sqrt_le n) c3
  calc
    b^b*n.choose b ≤ b^b*(4^b*n^n.sqrt.primesLE.card) :=
      Nat.mul_le_mul_left _ (e.trans (support_frontier hn hk s))
    _ = 2^b*((2*b)^b*n^n.sqrt.primesLE.card) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_pow,show b*4 = 2*(2*b) by ring]
    _ ≤ (2*n)^b := by rw [mul_pow 2 n]; exact Nat.mul_le_mul_left _ d.le

theorem erdos_961_sylvester_schur : ∀ k : ℕ, 0 < k → Erdos961Prop k k := by
  intro k hk m hm
  by_contra miss
  have allSmall (i : ℕ) (hi : i ∈ Set.Ico m (m+k)) : i ∈ Nat.smoothNumbers (k+1) :=
    by_contra fun hn => miss ⟨i,hi,hn⟩
  have hpr (p : ℕ) (hp : p.Prime) (l : m ≤ p) (u : p < m+k) : False := by
    have d := (Nat.mem_smoothNumbers.mp (allSmall _ ⟨l,u⟩)).2 p
      ((Nat.mem_primeFactorsList hp.ne_zero).mpr ⟨hp,dvd_refl _⟩)
    linarith
  have k2 : 2 ≤ k := by
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by linarith : m ≠ 1)
    obtain ⟨ne,f⟩ := Nat.mem_smoothNumbers.mp (allSmall m ⟨le_rfl,by linarith⟩)
    exact hp.two_le.trans (Nat.le_of_lt_succ (f p ((Nat.mem_primeFactorsList ne).mpr ⟨hp,d⟩)))
  let n := m+k-1
  have hi : n+1 = m+k := Nat.sub_add_cancel (by linarith)
  have n2 : 2*k ≤ n := by linarith
  rcases n2.eq_or_lt with e|e
  · obtain ⟨p,hp,l,u⟩ := (kummer_centralBinomial_bertrand_witness (q := 2) hk).2
    exact hpr p hp (by linarith) (by linarith)
  have n6 : 6 ≤ n := by
    by_contra small
    exact hpr 5 (by norm_num) (by linarith) (by linarith)
  let b := min k (n/3)
  have bk : b ≤ k := min_le_left _ _
  have b3 : 3*b ≤ n := by linarith [show b ≤ n/3 from min_le_right _ _,Nat.div_mul_le_self n 3]
  have hb : 1 ≤ b := le_min hk ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))
  apply no_support hb bk b3 n2
  · intro e5
    by_contra small
    exact hpr 13 (by norm_num) (by linarith) (by linarith)
  · intro e7
    by_contra small
    exact hpr 19 (by norm_num) (by linarith) (by linarith)
  intro p h
  obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp h
  have pk := (Nat.mem_primesLE.mp (smooth_support hm allSmall h)).1
  refine Nat.mem_primesLE.mpr ⟨le_min pk ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_),pr⟩
  by_contra big
  have z := Nat.factorization_choose_of_lt_three_mul (show p ≠ 2 by intro z; subst p; linarith)
    pk (show p ≤ n-k by linarith [Nat.sub_add_cancel (show k ≤ n by linarith)])
    (by linarith)
  exact (pr.factorization_pos_of_dvd ne d).ne' z

theorem erdos_961_well_defined (k : ℕ) (hk : 0 < k) : ∃ n, Erdos961Prop k n :=
  ⟨k,erdos_961_sylvester_schur k hk⟩

end
end ExactFlickerTheorem.Research.PegBoardErdos939And961
