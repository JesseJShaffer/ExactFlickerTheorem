module

public import FoldedRetainedFloor
public import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Central

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def collarBand (Y Z : ℕ) : Finset ℕ := (Finset.Ioc Y Z).filter Nat.Prime

def bandReciprocals (P : Finset ℕ) : ℚ := ∑ p ∈ P,(1:ℚ) / p

theorem collar_octave_count (b : ℕ) :
    b * (collarBand (2^b) (2^(b+1))).card ≤ 2*2^b := by
  let M := 2^b
  let S := collarBand M (2^(b+1))
  have h (p : ℕ) (hp : p ∈ S) : p.Prime ∧ M < p ∧ p ≤ M+M := by
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp he
    exact ⟨hp,hl,by simpa [pow_succ,M,mul_two] using hu⟩
  have sub : S ⊆ M.centralBinom.primeFactors := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := h _ hp
    exact (Nat.mem_primeFactors_of_ne_zero (Nat.centralBinom_pos M).ne').mpr
      ⟨hpr,by rw [Nat.centralBinom,two_mul]; exact hpr.dvd_choose_add hl hl hu⟩
  have hd := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have hh : (2:ℕ)^(b*S.card) ≤ 2^(2*M) := by
    rw [pow_mul,pow_mul,show (2:ℕ)^2=4 by norm_num,← Finset.prod_const]
    exact (Finset.prod_le_prod fun p hp => (h p hp).2.1.le).trans
      ((Nat.le_of_dvd (Nat.centralBinom_pos _) hd).trans (Nat.centralBinom_le_four_pow _))
  exact le_of_not_gt fun hg => hh.not_gt (Nat.pow_lt_pow_right (by norm_num) hg)

theorem collar_octave_harmonic (b : ℕ) (hb : 0 < b) :
    bandReciprocals (collarBand (2^b) (2^(b+1))) ≤ 2 / b := by
  let S := collarBand (2^b) (2^(b+1))
  have hp : (0:ℚ) < ((2:ℕ)^b:ℕ) := by positivity
  calc
    _ ≤ ∑ _p ∈ S, (1:ℚ)/((2:ℕ)^b : ℕ) := by
      apply Finset.sum_le_sum
      intro p h
      exact one_div_le_one_div_of_le hp (by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ hp (by positivity : (0:ℚ) < b)).mpr
      rw [mul_comm]
      exact_mod_cast collar_octave_count b

theorem collar_band_mass (b c : ℕ) (hb : 0 < b) :
    bandReciprocals (collarBand (2^b) (2^(b+c))) ≤ 2*c / (b:ℚ) := by
  induction c with
  | zero => simp [bandReciprocals,collarBand]
  | succ i ih =>
    let P := collarBand (2^b) (2^(b+i))
    let Q := collarBand (2^(b+i)) (2^(b+i+1))
    have he : collarBand (2^b) (2^(b+(i+1))) = P ∪ Q := by
      ext p
      simp only [P,Q,collarBand,Finset.mem_union,Finset.mem_filter,Finset.mem_Ioc,
        ← Nat.add_assoc]
      have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_add_right b i)
      have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ (b+i))
      constructor
      · rintro ⟨⟨h,h'⟩,hp⟩
        rcases le_or_gt p (2^(b+i)) with hg|hg
        · exact .inl ⟨⟨h,hg⟩,hp⟩
        · exact .inr ⟨⟨hg,h'⟩,hp⟩
      · rintro (⟨⟨h,h'⟩,hp⟩|⟨⟨h,h'⟩,hp⟩)
        · exact ⟨⟨h,h'.trans h2⟩,hp⟩
        · exact ⟨⟨h1.trans_lt h,h'⟩,hp⟩
    have hd : Disjoint P Q := Finset.disjoint_left.mpr fun _ hp hq =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1.not_ge
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hq := (collar_octave_harmonic (b+i) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (show (b:ℚ) ≤ (↑(b+i:ℕ):ℚ) by
        exact_mod_cast Nat.le_add_right b i))
    rw [he,bandReciprocals,Finset.sum_union hd]
    refine (add_le_add ih hq).trans_eq ?_
    push_cast
    ring



theorem collar_harmonic_octaves (a : ℕ) : 1 + a/(2:ℚ) ≤ harmonicQ (2^a) := by
  unfold harmonicQ
  induction a with
  | zero => simp
  | succ i ih =>
    let M := (2:ℕ)^i
    have hm : 1 ≤ M := Nat.one_le_pow i 2 (by norm_num)
    have hsplit : Finset.Icc 1 (2^(i+1)) = Finset.Icc 1 M ∪ Finset.Ioc M (M+M) := by
      ext n
      rw [pow_succ,mul_two,Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]
      change 1 ≤ n ∧ n ≤ M+M ↔ _
      constructor
      · intro hg
        exact (le_or_gt n M).imp (fun h => ⟨hg.1,h⟩) (fun h => ⟨h,hg.2⟩)
      · rintro (h|h)
        · exact ⟨h.1,h.2.trans (Nat.le_add_right M M)⟩
        · exact ⟨hm.trans h.1.le,h.2⟩
    have hd : Disjoint (Finset.Icc 1 M) (Finset.Ioc M (M+M)) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_Ioc.mp h').1.not_ge (Finset.mem_Icc.mp h).2
    have hg : (1:ℚ)/2 ≤ ∑ n ∈ Finset.Ioc M (M+M),(1:ℚ)/n := by
      have hp : (0:ℚ) < M := by exact_mod_cast hm
      calc
        _ = ∑ _n ∈ Finset.Ioc M (M+M),(1:ℚ)/(M+M : ℕ) := by
          rw [Finset.sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul,Nat.cast_add]
          field_simp
          ring
        _ ≤ _ := Finset.sum_le_sum fun n h => one_div_le_one_div_of_le
          (by exact_mod_cast (hm.trans (Finset.mem_Ioc.mp h).1.le : 1 ≤ n))
          (by exact_mod_cast (Finset.mem_Ioc.mp h).2)
    rw [hsplit,Finset.sum_union hd]
    refine le_trans (le_of_eq ?_) (add_le_add ih hg)
    push_cast
    ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
