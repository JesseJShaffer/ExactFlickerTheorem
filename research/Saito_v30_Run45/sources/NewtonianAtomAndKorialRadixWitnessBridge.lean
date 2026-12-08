module

public import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
public import Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Mathlib.Combinatorics.Enumerative.Stirling

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge

open Topologies.Domains.ExactExponentDomains_PrimeEx
open Topologies.EuclideanFractionSignatures
open HalfSumAdditiveRootAndCardanoBandBridge
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open LegendreShadowStepAndVariationalCofactorBridge (previous_prefix_on_shell)
open KFlexpCrossoversAndKlein4Mod12Bridge (kFlexp kFlexp_one_eq mur_allRadius_korial_prod_nat)
open ZeroOracleShadowWeaveAndKorialCalculusBridge
  (korial korial_eq_factorial_mul_choose b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd)
open OperationalWaveSumCommRingAndWalkBridge (sHat)

@[expose] public section

/-!
# `25-M4a` — Newtonian Atom & Korial Radix Witness Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5`):
1. Newtonian `additiveRung` threshold ladder (`additiveRung_eq_radix`, `additiveRung_step`, `atom_pulse_iff`),
   stride/depth valuation readouts (`atom_stride_sum`, `atom_depth_sum`, `sixth_atom_readout`,
   `sixth_atom_absorber`, `atom_korial_sum`, `atom_factorial_sum`), and `4*m` shell threshold counts;
2. Anchored cubic offset register stepping (`anchoredOffset`, `cubic_register_step`,
   `anchored_cardano_band_odd`, `anchored_cardano_band_even`, `anchored_cubic_blocks`, `prime_at_offset`);
3. Korial radix Stirling expansion (`radix_falling_korial`, `radix_stirling_expansion`), bracket overlap,
   decimal depth minimum (`decimal_depth_eq_min`), and centered odd-power expansion (`centeredBank`,
   `centeredCoeff`, `centered_bank_step`, `centered_odd_expansion`).
-/

/-- The kernel's summation ladder builds the physical threshold for any positive base. -/
def additiveRung (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => 2 * halfSumB (e+1) b + b

theorem additiveRung_eq_radix (b : ℕ) (hb : 1 ≤ b) (j : ℕ) :
    additiveRung b j = (radixAnchor b hb).prod j := by
  rw [radixAnchor_prod]
  cases j with
  | zero => rfl
  | succ e => exact two_mul_halfSumB_add_self (Nat.succ_pos e) hb

theorem additiveRung_step (b : ℕ) (hb : 1 ≤ b) (j : ℕ) :
    additiveRung b (j+1) = additiveRung b j + (kFlexp b 1 / b) * additiveRung b j := by
  simp only [additiveRung_eq_radix b hb, radixAnchor_prod, kFlexp_one_eq hb, Nat.mul_div_cancel _ hb, pow_succ]
  have sub := Nat.sub_add_cancel hb
  nlinarith [congrArg (fun t : ℕ => b^j * t) sub]

/-- The atom with all threshold pulses carries exactly the kernel's exponent register. -/
theorem atom_pulse_iff {x p : ℕ} (hx : 1 ≤ x) (hp : 2 ≤ p) (j : ℕ) :
    b_pulse_z x (additiveRung p j) = 1 ↔ j ≤ eDepthExec x p := by
  have pp : 1 ≤ p := Nat.le_trans (by norm_num) hp
  rw [additiveRung_eq_radix p pp, radixAnchor_prod, b_pulse_z_eq_one_iff_dvd hx (Nat.pow_pos pp)]
  obtain ⟨yes, no⟩ := eDepthExec_spec hx hp
  constructor
  · intro d
    by_contra! h
    exact no (dvd_trans (pow_dvd_pow p h) d)
  · exact fun h => dvd_trans (pow_dvd_pow p h) yes

private theorem atom_indicator {x p : ℕ} (hx : 1 ≤ x) (hp : 2 ≤ p) (j : ℕ) :
    b_pulse_z x (additiveRung p j) = if j ≤ eDepthExec x p then 1 else 0 := by
  by_cases h : j ≤ eDepthExec x p
  · rw [ite_eq_left h]
    exact (atom_pulse_iff hx hp j).mpr h
  · have pp : 1 ≤ p := le_trans (by norm_num) hp
    have pos : 1 ≤ additiveRung p j := by
      rw [additiveRung_eq_radix p pp, radixAnchor_prod]
      exact Nat.pow_pos pp
    rw [ite_eq_right h, b_pulse_z_eq_zero_iff_not_dvd hx pos]
    exact fun d => h ((atom_pulse_iff hx hp j).mp ((b_pulse_z_eq_one_iff_dvd hx pos).mpr d))

/-- Reading every s-th Newtonian threshold gives the truncated quotient of the true depth. -/
theorem atom_stride_sum {x p s : ℕ} (hx : 1 ≤ x) (hp : 2 ≤ p) (hs : 0 < s) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, b_pulse_z x (additiveRung p (s*j))) =
      (min K (eDepthExec x p / s) : ℕ) := by
  have mark (j : ℕ) : b_pulse_z x (additiveRung p (s*j)) =
      if j ≤ eDepthExec x p / s then 1 else 0 := by
    simp only [atom_indicator hx hp, Nat.le_div_iff_mul_le hs, Nat.mul_comm j s]
  have sets : (Finset.Icc 1 K).filter (fun j => j ≤ eDepthExec x p / s) =
      Finset.Icc 1 (min K (eDepthExec x p / s)) := by
    ext j
    simp [le_min_iff, and_assoc]
  simp only [mark, Finset.sum_boole, sets, Nat.card_Icc, Nat.add_sub_cancel]

theorem atom_depth_sum {x p : ℕ} (hx : 1 ≤ x) (hp : 2 ≤ p) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, b_pulse_z x (additiveRung p j)) = (min K (eDepthExec x p) : ℕ) := by
  simpa only [Nat.one_mul, Nat.div_one] using atom_stride_sum hx hp Nat.one_pos K

/-- x is an inclusive cutoff for the sixth-rung pulses at the physical address x. -/
def sixthAtomQuotient (x p : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 x, b_pulse_z x (additiveRung p (6*j))

theorem sixth_atom_readout {x p : ℕ} (hx : 1 ≤ x) (hp : 2 ≤ p) :
    let e := eDepthExec x p
    sixthAtomQuotient x p = (e/6 : ℕ) ∧
    e-6*(sixthAtomQuotient x p).toNat = e%6 ∧ e%6 ≤ 5 := by
  intro e
  have power : p^e ≤ x := Nat.le_of_dvd hx (eDepthExec_spec hx hp).1
  have he : e ≤ x := (Nat.lt_pow_self hp).le.trans power
  have q : e/6 ≤ x := (Nat.div_le_self _ _).trans he
  have read : sixthAtomQuotient x p = (e/6 : ℕ) := by
    rw [sixthAtomQuotient, atom_stride_sum hx hp (by norm_num), min_eq_right q]
  refine ⟨read, ?_, Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))⟩
  rw [read, Int.toNat_natCast]
  calc
    e-6*(e/6) = (6*(e/6)+e%6)-6*(e/6) := congrArg (· - 6*(e/6)) (Nat.div_add_mod e 6).symm
    _ = e%6 := Nat.add_sub_cancel_left _ _

/-- The sixth-rung pulse register constructs a global T⁶ absorber and its depth-five remainder. -/
theorem sixth_atom_absorber {x : ℕ} (hx : 1 ≤ x) :
    let S := primeDivisorSupport x
    let T := ∏ p ∈ S, additiveRung p (sixthAtomQuotient x p).toNat
    let D := ∏ p ∈ S, additiveRung p (eDepthExec x p % 6)
    T^6 * D = x := by
  intro S T D
  dsimp only [T, D]
  calc
    _ = ∏ p ∈ S, p ^ eDepthExec x p := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pr := ((mem_primeDivisorSupport_iff hx).mp hp).1
      have read := (sixth_atom_readout hx pr.two_le).1
      rw [read, Int.toNat_natCast, additiveRung_eq_radix _ pr.one_le,
        additiveRung_eq_radix _ pr.one_le, radixAnchor_prod, radixAnchor_prod, ← pow_mul, ← pow_add,
        Nat.mul_comm _ 6, Nat.div_add_mod]
    _ = x := LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hx

/-- Accumulating the atom on an arbitrary positive K-orial segment gives its exact valuation. -/
theorem atom_korial_sum {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (length : ℕ) :
    eDepthExec (korial a length) p = ∑ i ∈ Finset.range length, eDepthExec (a+i) p := by
  induction length with
  | zero =>
    have hz : eDepthExec 1 p = 0 := by
      by_contra ne
      have := (atom_pulse_iff (by norm_num : 1 ≤ 1) hp.two_le 1).mpr (Nat.pos_of_ne_zero ne)
      rw [additiveRung_eq_radix p hp.one_le, radixAnchor_prod, pow_one,
        b_pulse_z_eq_one_iff_dvd (by norm_num) hp.one_le] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    simpa [korial] using hz
  | succ l ih =>
    have step : korial a (l+1) = korial a l * (a+l) := Finset.prod_range_succ _ _
    have pos : 0 < korial a l := Finset.prod_pos (fun i _ => show 0 < a+i by linarith)
    rw [step, eDepthExec_mul pos (by linarith) hp, Finset.sum_range_succ, ih]

/-- This specializes the physical segment to 1,...,X. -/
theorem atom_factorial_sum {p : ℕ} (hp : p.Prime) (X : ℕ) :
    eDepthExec X.factorial p = ∑ i ∈ Finset.range X, eDepthExec (1+i) p := by
  have kr : korial 1 X = X.factorial := by
    rw [korial_eq_factorial_mul_choose (by norm_num : 1 ≤ 1)]
    simp [Nat.add_comm 1 X]
  rw [← kr, atom_korial_sum hp (by norm_num)]

/-- The square and cube divisibility pulses of 2 both have linear mass on this shell family. -/
theorem four_m_shell_threshold_counts (m : ℕ) :
    let N := 4*m
    ((N*N+2*N)/4 - (N*N)/4 = 2*m) ∧ ((N*N+2*N)/8 - (N*N)/8 = m) := by
  dsimp
  constructor
  · rw [show 4*m*(4*m)+2*(4*m) = (4*m*m+2*m)*4 by ring,
      show 4*m*(4*m) = (4*m*m)*4 by ring, Nat.mul_div_cancel _ (by norm_num),
      Nat.mul_div_cancel _ (by norm_num)]
    exact Nat.add_sub_cancel_left _ _
  · rw [show 4*m*(4*m)+2*(4*m) = (2*m*m+m)*8 by ring,
      show 4*m*(4*m) = (2*m*m)*8 by ring, Nat.mul_div_cancel _ (by norm_num),
      Nat.mul_div_cancel _ (by norm_num)]
    exact Nat.add_sub_cancel_left _ _

/-- Integer offsets refer to a specified rung of any kernel anchor sequence. -/
def anchoredOffset (A : AnchorSeq) (level : ℕ) (offset : ℤ) : ℤ := (A.prod level : ℤ) + offset

theorem pulse_at_offset {A : AnchorSeq} {level : ℕ} {modulus delta : ℤ}
    (aligned : modulus ∣ (A.prod level : ℤ)) :
    modulus ∣ anchoredOffset A level delta ↔ modulus ∣ delta := by
  change modulus ∣ (A.prod level : ℤ) + delta ↔ _
  exact dvd_add_right aligned

theorem decimal_rung (e : ℕ) : additiveRung 10 e = additiveRung 2 e * additiveRung 5 e := by
  simp only [additiveRung_eq_radix _ (by norm_num : 1 ≤ 10),
    additiveRung_eq_radix _ (by norm_num : 1 ≤ 2), additiveRung_eq_radix _ (by norm_num : 1 ≤ 5),
    radixAnchor_prod]
  rw [← mul_pow]
  norm_num

def cubicValue (b c d x : ℤ) : ℤ := x*x*x + b*x*x + c*x + d
def cubicFirst (b c x : ℤ) : ℤ := 3*x*x + (3+2*b)*x + 1+b+c
def cubicSecond (b x : ℤ) : ℤ := 6*x+6+2*b

/-- An offset step updates three integer registers by addition, in either direction. -/
theorem cubic_register_step (b c d x : ℤ) :
    cubicValue b c d (x+1) = cubicValue b c d x + cubicFirst b c x ∧
    cubicFirst b c (x+1) = cubicFirst b c x + cubicSecond b x ∧
    cubicSecond b (x+1) = cubicSecond b x + 6 := by
  constructor
  · unfold cubicValue cubicFirst; ring
  · constructor <;> simp only [cubicFirst, cubicSecond] <;> ring

theorem anchored_cardano_band_odd (A : AnchorSeq) (level : ℕ) (delta b c d s : ℤ)
    (hs : 2*s = c-b+1) :
    let x := anchoredOffset A level delta
    cubicValue b c d x = 0 ↔ sHat (halfSumZ x+s) (halfSumZ x+s+x+b-1) = b*c-d := by
  intro x
  simpa only [cubicValue, pow_two, pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using
    (cardano_band_collapse_odd_parity_iff (X := x) (d := d) hs)

theorem anchored_cardano_band_even (A : AnchorSeq) (level : ℕ) (delta b c d s : ℤ)
    (hs : 2*s = c-b) :
    let x := anchoredOffset A level delta
    cubicValue b c d x = 0 ↔ sHat (halfSumZ x+s) (halfSumZ x+s+x+b-1) + x = b*(c-1)-d := by
  intro x
  rw [cardano_band_collapse_even_parity (X := x) hs]
  unfold cubicValue
  constructor <;> intro h <;> linear_combination h

/-- Three independently supplied blocks give an exact receiver, with repeated roots allowed. -/
theorem anchored_cubic_blocks (A : AnchorSeq) (level : ℕ) (delta u v w : ℤ) :
    let x := anchoredOffset A level delta
    cubicValue (-(u+v+w)) (u*v+u*w+v*w) (-(u*v*w)) x = 0 ↔ x = u ∨ x = v ∨ x = w := by
  intro x
  have eq : cubicValue (-(u+v+w)) (u*v+u*w+v*w) (-(u*v*w)) x = (x-u)*(x-v)*(x-w) := by
    unfold cubicValue; ring
  rw [eq]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- A clipped signed address with all square-cutoff sources clear gives the prescribed witness. -/
theorem prime_at_offset {A : AnchorSeq} {level M x : ℕ} {delta : ℤ} (hm : 3 ≤ M)
    (addr : (x : ℤ) = anchoredOffset A level delta) (win : x ∈ shellIoc M)
    (clear : headClearPred M x) :
    ∃ p ∈ shellIoc M, (p : ℤ) = anchoredOffset A level delta ∧ p.Prime := by
  have prev : headClearPred (M-1) x := fun q pr le => clear q pr (le_trans le (Nat.sub_le _ _))
  rcases (previous_prefix_on_shell hm win).mp prev with pr | ⟨pr, _, eq⟩
  · exact ⟨x, win, addr, pr⟩
  · exact False.elim (clear M pr (le_refl _) ⟨M+2, eq⟩)

private theorem zero_start {j : ℕ} (hj : 0 < j) : korial 0 j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hj) rfl

theorem radix_falling_korial (b j : ℕ) : korial (b+1-j) j = b.descFactorial j := by
  by_cases h : j ≤ b
  · have pos : 1 ≤ b+1-j := Nat.le_sub_of_add_le (by linarith)
    rw [korial_eq_factorial_mul_choose pos, Nat.descFactorial_eq_factorial_mul_choose,
      show b+1-j+j-1=b by
        rw [Nat.sub_add_cancel (le_trans h (Nat.le_succ b))]
        exact Nat.succ_sub_one b]
  · have lt : b < j := by linarith
    rw [Nat.sub_eq_zero_of_le (by linarith : b+1 ≤ j), zero_start (by linarith), Nat.descFactorial_of_lt lt]

theorem radix_stirling_expansion (b e : ℕ) :
    b^e = ∑ j ∈ Finset.range (e+1), Nat.stirlingSecond e j * korial (b+1-j) j := by
  simpa only [radix_falling_korial] using Nat.pow_eq_sum_stirlingSecond_mul_descFactorial b e

theorem radix_brackets_overlap {a b c d : ℕ} (ha : a < b) (hc : c < d) :
    (∃ x : ℕ, a ≤ x ∧ x < b ∧ c ≤ x ∧ x < d) ↔ a < d ∧ c < b := by
  constructor
  · rintro ⟨x, a₀, b₀, c₀, d₀⟩
    exact ⟨lt_of_le_of_lt a₀ d₀, lt_of_le_of_lt c₀ b₀⟩
  · rintro ⟨ad, cb⟩
    exact ⟨max a c, le_max_left _ _, max_lt ha cb, le_max_right _ _, max_lt ad hc⟩

theorem decimal_depth_eq_min {x : ℕ} (hx : 1 ≤ x) :
    eDepthExec x 10 = min (eDepthExec x 2) (eDepthExec x 5) := by
  have dvd (p k : ℕ) (hp : 2 ≤ p) : additiveRung p k ∣ x ↔ k ≤ eDepthExec x p := by
    have pp : 1 ≤ p := by linarith
    have pos : 1 ≤ additiveRung p k := by
      rw [additiveRung_eq_radix p pp, radixAnchor_prod]
      exact Nat.pow_pos pp
    exact (b_pulse_z_eq_one_iff_dvd hx pos).symm.trans (atom_pulse_iff hx hp k)
  have both (k : ℕ) : k ≤ eDepthExec x 10 ↔ k ≤ min (eDepthExec x 2) (eDepthExec x 5) := by
    rw [← dvd 10 k (by norm_num), le_min_iff, ← dvd 2 k (by norm_num), ← dvd 5 k (by norm_num), decimal_rung]
    constructor
    · exact fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩
    · rintro ⟨a, b⟩
      have cop : (additiveRung 2 k).Coprime (additiveRung 5 k) := by
        rw [additiveRung_eq_radix 2 (by norm_num), additiveRung_eq_radix 5 (by norm_num),
          radixAnchor_prod, radixAnchor_prod]
        exact Nat.Coprime.pow k k (by norm_num)
      exact cop.mul_dvd_of_dvd_of_dvd a b
  exact le_antisymm ((both _).mp (le_refl _)) ((both _).mpr (le_refl _))

def centeredBank (M j : ℕ) : ℕ := korial (M-j) (2*j+1)

private theorem centered_zero {M j : ℕ} (h : M ≤ j) : centeredBank M j = 0 := by
  rw [centeredBank, Nat.sub_eq_zero_of_le h, zero_start (by linarith)]

theorem centered_bank_step (M j : ℕ) :
    M^2 * centeredBank M j = centeredBank M (j+1) + (j+1)^2 * centeredBank M j := by
  by_cases hj : j+1 < M
  · have prior : j < M := by linarith
    have hs := Nat.sub_add_cancel (Nat.pow_le_pow_left (le_of_lt hj) 2)
    have inc : centeredBank M (j+1) = centeredBank M j * (M^2-(j+1)^2) := by
      rw [centeredBank, mur_allRadius_korial_prod_nat hj, centeredBank, mur_allRadius_korial_prod_nat prior,
        Finset.prod_Icc_succ_top (by linarith)]
      ring
    rw [inc]
    nlinarith [congrArg (fun t : ℕ => t * centeredBank M j) hs]
  · by_cases eq : j+1 = M
    · rw [centered_zero (by linarith : M ≤ j+1), eq, zero_add]
    · have below : M < j+1 := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm eq)
      rw [centered_zero (Nat.le_of_lt_succ below), centered_zero below.le]
      simp

def centeredCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | r+1, j+1 => centeredCoeff r j + (j+2)^2 * centeredCoeff r (j+1)

private theorem centeredCoeff_zero (r : ℕ) : centeredCoeff r 0 = 1 := by cases r <;> rfl

private theorem centeredCoeff_outside {r j : ℕ} (h : r < j) : centeredCoeff r j = 0 := by
  induction r generalizing j with
  | zero => cases j with
    | zero => linarith
    | succ j => rfl
  | succ r ih => cases j with
    | zero => linarith
    | succ j => simp [centeredCoeff, ih (by linarith : r < j), ih (by linarith : r < j+1)]

private def previous (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => centeredCoeff r j

private theorem coeff_step (r j : ℕ) :
    centeredCoeff (r+1) j = previous r j + (j+1)^2 * centeredCoeff r j := by
  cases j with
  | zero => simp [previous, centeredCoeff_zero]
  | succ j => rfl

theorem centered_odd_expansion (M r : ℕ) :
    M^(2*r+1) = ∑ j ∈ Finset.range (r+1), centeredCoeff r j * centeredBank M j := by
  induction r with
  | zero => simp [centeredCoeff, centeredBank, korial]
  | succ r ih =>
    have shift : (∑ j ∈ Finset.range (r+2), previous r j * centeredBank M j) =
        ∑ j ∈ Finset.range (r+1), centeredCoeff r j * centeredBank M (j+1) := by
      rw [Finset.sum_range_succ']
      simp [previous]
    have stay : (∑ j ∈ Finset.range (r+2), (j+1)^2 * centeredCoeff r j * centeredBank M j) =
        ∑ j ∈ Finset.range (r+1), (j+1)^2 * centeredCoeff r j * centeredBank M j := by
      rw [Finset.sum_range_succ, centeredCoeff_outside (Nat.lt_succ_self r)]
      simp
    rw [show 2*(r+1)+1=2*r+1+2 by ring, pow_add, ih, Finset.sum_mul]
    simp only [coeff_step, Nat.add_mul, Finset.sum_add_distrib]
    rw [shift, stay, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun t : ℕ => centeredCoeff r j * t) (centered_bank_step M j)
    nlinarith

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
