import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhM6Frontier

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth

open Finset ArithmeticFunction ArithmeticFunction.Moebius LegendreCubeLPFGeode
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreHeadCapAndAdaptiveGeode Park01Legendre942 FirstWave
noncomputable section

local instance instDecidableNatOdd (n : ℕ) : Decidable (Odd n) :=
  decidable_of_iff (n % 2 = 1) Nat.odd_iff.symm

def downPrefix (s : Finset ℕ) (q : ℕ) := s.filter (q ≤ ·)

def oddStepSupport (gate : Finset ℕ → ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, Odd (downPrefix s q).card → gate (downPrefix s q) q

instance instDecidableOddStepSupport (gate : Finset ℕ → ℕ → Prop)
    [∀ s p, Decidable (gate s p)] (s : Finset ℕ) : Decidable (oddStepSupport gate s) := by
  unfold oddStepSupport
  infer_instance

def oddStepLimit (L : ℕ) (front : Finset ℕ) (p : ℕ) : Prop :=
  (∏ q ∈ front, q) * p ≤ L

instance instDecidableOddStepLimit (L : ℕ) (front : Finset ℕ) (p : ℕ) :
    Decidable (oddStepLimit L front p) := by
  unfold oddStepLimit
  infer_instance

def markProduct (s : Finset ℕ) := ∏ p ∈ s, p

def oddStepDivisors (B : Finset ℕ) (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] :=
  (B.powerset.filter (oddStepSupport gate)).image markProduct

theorem prime_marks {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    (markProduct s).primeFactors = s ∧ μ (markProduct s) = (-1:ℤ)^s.card := by
  refine ⟨Nat.primeFactors_prod hp,?_⟩
  induction s using Finset.induction_on with
  | empty => simp [markProduct]
  | @insert p s hn ih =>
    have hsp : ∀ q ∈ s, Nat.Prime q := fun _ h => hp _ (mem_insert_of_mem h)
    have hpp := hp p (mem_insert_self ..)
    have hcop : p.Coprime (markProduct s) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro dv
      have hs : 0 < markProduct s := prod_pos (fun q h => (hsp q h).pos)
      have hm := Nat.mem_primeFactors.mpr ⟨hpp,dv,hs.ne'⟩
      unfold markProduct at hm
      rw [Nat.primeFactors_prod hsp] at hm
      exact hn hm
    rw [show markProduct (insert p s) = p * markProduct s from prod_insert hn,
      isMultiplicative_moebius.map_mul_of_coprime hcop,moebius_apply_prime hpp,ih hsp,
      card_insert_of_notMem hn,pow_succ,mul_comm]

theorem descending_step (gate : Finset ℕ → ℕ → Prop) {s : Finset ℕ} {p : ℕ}
    (hl : ∀ q ∈ s, p < q) :
    oddStepSupport gate (insert p s) ↔ oddStepSupport gate s ∧
      (Odd (s.card+1) → gate (insert p s) p) := by
  have hn : p ∉ s := fun h => (hl p h).false
  have hp : downPrefix (insert p s) p = insert p s := by
    apply filter_eq_self.mpr
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact le_rfl
    exact (hl q h).le
  have hq (q : ℕ) (h : q ∈ s) : downPrefix (insert p s) q = downPrefix s q := by
    simp [downPrefix,filter_insert,(hl q h).not_ge]
  constructor
  · intro h
    refine ⟨fun q hm => ?_,?_⟩
    · simpa only [hq q hm] using h q (mem_insert_of_mem hm)
    · simpa only [hp,card_insert_of_notMem hn] using h p (mem_insert_self ..)
  · rintro ⟨h,hm⟩ q hi
    rcases mem_insert.mp hi with rfl|h'
    · rw [hp,card_insert_of_notMem hn]
      exact hm
    · rw [hq q h']
      exact h q h'

def oddRead (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] (s : Finset ℕ) : ℤ :=
  if oddStepSupport gate s then (-1:ℤ)^s.card else 0

theorem odd_step_pair (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] {s : Finset ℕ} {p : ℕ}
    (hl : ∀ q ∈ s, p < q) : 0 ≤ oddRead gate s + oddRead gate (insert p s) := by
  have hn : p ∉ s := fun h => (hl p h).false
  unfold oddRead
  rw [card_insert_of_notMem hn,pow_succ]
  by_cases hs : oddStepSupport gate s
  · rw [ite_eq_left hs]
    split
    · simp
    · rename_i h
      have he : Even s.card := Nat.not_odd_iff_even.mp fun ho =>
        h ((descending_step gate hl).mpr ⟨hs,fun h' => (Nat.odd_add_one.mp h' ho).elim⟩)
      simp [he.neg_one_pow]
  · have he := fun h => hs ((descending_step gate hl).mp h).1
    rw [ite_eq_right hs,ite_eq_right he,add_zero]

theorem odd_read_floor (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] (T : Finset ℕ) :
    (if T.card = 0 then (1:ℤ) else 0) ≤ ∑ s ∈ T.powerset, oddRead gate s := by
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h,oddRead,oddStepSupport]
  let p := T.min' h
  have hp : p ∈ T := min'_mem T h
  rw [ite_eq_right (card_pos.mpr h).ne']
  conv_rhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p T),← sum_add_distrib]
  apply sum_nonneg
  intro s hs
  refine odd_step_pair gate fun q hq => ?_
  obtain ⟨hne,hm⟩ := mem_erase.mp (mem_powerset.mp hs hq)
  exact lt_of_le_of_ne (min'_le T q hm) hne.symm

theorem mark_dvd_iff {s : Finset ℕ} {b : ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    markProduct s ∣ b ↔ ∀ p ∈ s, p ∣ b := by
  refine ⟨fun h p hm => (dvd_prod_of_mem (fun i : ℕ => i) hm).trans h,fun h => ?_⟩
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  have h' := Nat.prod_primeFactors_dvd_iff (n := markProduct s) hb
  rw [(prime_marks hp).1] at h'
  exact h'.mpr (fun p hm => Nat.mem_primeFactors.mpr ⟨hp p hm,h p hm,hb⟩)

theorem odd_step_expansion (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] (B : Finset ℕ)
    (hp : ∀ p ∈ B, Nat.Prime p) (b : ℕ) :
    ∑ d ∈ (oddStepDivisors B gate).filter (· ∣ b), μ d =
      ∑ s ∈ (B.filter (· ∣ b)).powerset, oddRead gate s := by
  have hs {s : Finset ℕ} (h : s ∈ B.powerset) : ∀ p ∈ s, Nat.Prime p :=
    fun p hm => hp p (mem_powerset.mp h hm)
  have inj : Set.InjOn markProduct ↑(B.powerset.filter (oddStepSupport gate)) := by
    intro s h t k he
    exact (prime_marks (hs (mem_filter.mp h).1)).1.symm.trans
      ((congrArg Nat.primeFactors he).trans (prime_marks (hs (mem_filter.mp k).1)).1)
  have eq : (B.powerset.filter (oddStepSupport gate)).filter (fun s => markProduct s ∣ b) =
      (B.filter (· ∣ b)).powerset.filter (oddStepSupport gate) := by
    ext s
    rw [mem_filter,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨h,g⟩,dv⟩
      exact ⟨mem_powerset.mpr fun p hm =>
        mem_filter.mpr ⟨mem_powerset.mp h hm,(mark_dvd_iff (hs h)).mp dv p hm⟩,g⟩
    · rintro ⟨h,g⟩
      have h' := mem_powerset.mpr ((mem_powerset.mp h).trans (filter_subset _ _))
      exact ⟨⟨h',g⟩,(mark_dvd_iff (hs h')).mpr fun _ hm => (mem_filter.mp (mem_powerset.mp h hm)).2⟩
  rw [oddStepDivisors,filter_image,sum_image (inj.mono (coe_subset.mpr (filter_subset _ _))),eq]
  unfold oddRead
  rw [← sum_filter]
  refine sum_congr rfl fun s h => (prime_marks ?_).2
  exact fun p hm => hp p (mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hm)).1

theorem sound_odd_step_mobius_upper_majorant (base y b : ℕ)
    (gate : Finset ℕ → ℕ → Prop) [∀ s p, Decidable (gate s p)] :
    let D_plus := oddStepDivisors ((Ioc base y).filter Nat.Prime) gate
    (if midBankOmega base y b = 0 then (1:ℤ) else 0) ≤ ∑ d ∈ D_plus.filter (· ∣ b), μ d := by
  dsimp only
  rw [odd_step_expansion gate _ (fun _ h => (mem_filter.mp h).2)]
  exact odd_read_floor gate _


theorem spill_le_odd_step_sum {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (L : ℕ) :
    let D := oddStepDivisors ((Ioc (genPrimeAt n) (scanY n 2)).filter Nat.Prime) (oddStepLimit L)
    (spill4 n 2 t : ℤ) ≤ ∑ v ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1))
      (scanCut n 2) (scanY n 2), ∑ d ∈ D.filter (· ∣ v.2.2), μ d := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hbase := scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ))
  have hb (p : ℕ) (hp : p.Prime) (dv : p ∣ genPrimorial n) : p ≤ scanY n 2 :=
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp |>.mp dv).trans hbase
  have wh : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  dsimp only
  unfold spill4
  rw [spill_indicator_sum wh hl hb hc]
  refine sum_le_sum ?_
  rintro ⟨a,⟨p,b⟩⟩ hx
  obtain ⟨hb',hy,hw,hup⟩ := cap_bounds hc hx
  have eq : midBankOmega (genPrimeAt n) (scanY n 2) b = 0 ↔ b.Prime :=
    mid_bank_zero_iff_prime hw hb' hy hup
  simpa only [eq] using sound_odd_step_mobius_upper_majorant
    (genPrimeAt n) (scanY n 2) b (oddStepLimit L)

theorem odd_step_limit_bound {L : ℕ} (hL : 1 ≤ L) (s : Finset ℕ)
    (hp : ∀ q ∈ s, Nat.Prime q) (hg : oddStepSupport (oddStepLimit L) s) :
    markProduct s ≤ L := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simpa [he,markProduct] using hL
  let p := s.min' hs
  have hm := min'_mem s hs
  have hfront {T : Finset ℕ} (q : ℕ) (hq : ∀ v ∈ T, q ≤ v) : downPrefix T q = T :=
    filter_eq_self.mpr hq
  by_cases ho : Odd s.card
  · have g := hg p hm
    rw [hfront p fun v hv => min'_le s v hv] at g
    exact (Nat.le_mul_of_pos_right _ (hp p hm).pos).trans (g ho)
  have heq := card_erase_add_one hm
  have hod : Odd (s.erase p).card := Nat.not_even_iff_odd.mp fun h =>
    ho (heq ▸ (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr h)))
  have hne : (s.erase p).Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_ne_zero fun h => by rw [h] at hod; simp at hod
  let q := (s.erase p).min' hne
  have hq : q ∈ s.erase p := min'_mem _ _
  have hlt : p < q := lt_of_le_of_ne (min'_le s q (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm
  have hsub := ((descending_step (oddStepLimit L) (s := s.erase p) (p := p) (by
    intro v hv
    exact hlt.trans_le (min'_le _ v hv))).mp (by rwa [insert_erase hm])).1
  have g := hsub q hq
  rw [hfront q fun v hv => min'_le _ v hv] at g
  unfold markProduct
  rw [← prod_erase_mul _ _ hm]
  exact (Nat.mul_le_mul_left _ hlt.le).trans (g hod)

theorem scalar_window :
    (Nat.divisors 20677).filter (· ≤ 700) = {1,23,29,31,667} := by
  have p : Nat.Prime 23 := by norm_num
  have q : Nat.Prime 29 := by norm_num
  have r : Nat.Prime 31 := by norm_num
  ext d
  constructor
  · intro hd
    obtain ⟨hm,hl⟩ := mem_filter.mp hd
    have h : d ∣ (23*29)*31 := (Nat.mem_divisors.mp hm).1
    obtain ⟨w,c,hw,hc,rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hw
    rcases (Nat.dvd_prime p).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime q).mp hb with rfl|rfl <;>
      rcases (Nat.dvd_prime r).mp hc with rfl|rfl <;> norm_num at hl <;> norm_num
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> rw [mem_filter,Nat.mem_divisors] <;> norm_num

theorem naive_scalar_cutoff_unsound_witness :
    let v := ∑ d ∈ (Nat.divisors 20677).filter (· ≤ 700), μ d
    v = -1 ∧ v < 0 := by
  have p : Nat.Prime 23 := by norm_num
  have q : Nat.Prime 29 := by norm_num
  have r : Nat.Prime 31 := by norm_num
  have h : μ 667 = 1 := by
    change μ (23 * 29) = 1
    rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes p q).mpr (by norm_num)),
      moebius_apply_prime p,moebius_apply_prime q]
    norm_num
  dsimp only
  rw [scalar_window]
  norm_num [sum_insert,moebius_apply_prime p,moebius_apply_prime q,moebius_apply_prime r,h]

end
end ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth
