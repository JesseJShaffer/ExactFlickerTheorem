module

public import Topologies.Domains.PvenDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx

@[expose] public section

/-- Vertical exponent stack `V_N(b) = {e ∈ [1, N] | b^e ∣ N}` and horizontal base layer `L_e(N) = {b ∈ [2, N] | b^e ∣ N}` (`C14`). -/
def verticalExponentFiber (N b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun e => b ^ e ∣ N)

def horizontalPowerLayer (e N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun b => b ^ e ∣ N)

/-- Fuel-bounded exact base-power divisibility depth `eDepthExec n x = max {e : x^e ∣ n}` (`PEX7`/`PEX8`, valid for prime OR composite `x ≥ 2`). -/
def eDepthAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 then 1 + eDepthAux p fuel (m / p) else 0

def eDepthExec (n p : ℕ) : ℕ := eDepthAux p n n

/-- Fuel-bounded integer logarithmic height ceiling `eMaxExec n x = ⌊log_x n⌋` (`PEX7`/`PEX8`, distinct from `eDepthExec`: e.g. `eDepthExec 360 2 = 3` vs. `eMaxExec 360 2 = 8`). -/
def eMaxAux (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if 2 ≤ x ∧ x ≤ m then 1 + eMaxAux x fuel (m / x) else 0

def eMaxExec (n x : ℕ) : ℕ := eMaxAux x n n

def eDepthOpt (n x : ℕ) : Option ℕ :=
  if n == 0 || x < 2 then none else some (eDepthExec n x)

def eMaxOpt (n x : ℕ) : Option ℕ :=
  if n == 0 || x < 2 then none else some (eMaxExec n x)

/-- **Canonical `PEX1` 4-Field (`Q, r, eQ, er`) & `PEX7`/`PEX8` 6-Field `(Q, r, eQ, er, eDepth, eMax)` PrimeEX Coordinates (`2 ≤ x` prime or composite):** -/
structure PrimeEXCoord4 where
  Q : ℕ
  r : ℕ
  eQ : ℕ
  er : ℕ
  deriving DecidableEq, Repr

structure PrimeEXSixField where
  Q : ℕ
  r : ℕ
  eQ : ℕ
  er : ℕ
  eDepth : Option ℕ
  eMax : Option ℕ
  deriving DecidableEq, Repr

def encodePrimeEX4 (N x : ℕ) : PrimeEXCoord4 :=
  ⟨N / x, N % x, (N / x) / x, (N / x) % x⟩

def encodePrimeEX6 (N x : ℕ) : PrimeEXSixField :=
  ⟨N / x, N % x, (N / x) / x, (N / x) % x, eDepthOpt N x, eMaxOpt N x⟩

/-- PrimeEX Quotient–Residual–Valuation 3D chart `(⌊n/p⌋, n mod p, v_p(n))` (`Step72` Class 6). -/
def primeEXChart (n p : ℕ) : ℕ × ℕ × ℕ := (n / p, n % p, eDepthExec n p)

/-- Combined horizontal-owner + vertical-exponent fiber `{(m, b, e) | IsFirstOwner m d ∧ b^e ∣ m}` (`Native Prime Gen` §11). -/
def ownerExponentFiberFinset (N d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ Finset.Icc 1 N)).filter
    (fun mbe => PvenDomains.IsFirstOwner mbe.1 d ∧ (mbe.2.1 ^ mbe.2.2) ∣ mbe.1)

/-- Computable prime divisor support `{p ∈ [2, n] | detectionZeroSupport p = ∅ ∧ p ∣ n}` (`C04` prime-free V4 detector). -/
def primeDivisorSupport (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun p => (PvenDomains.detectionZeroSupport p == ∅) && (n % p == 0))

/-- **`OmegaProcession` (`#7` in 5UP Registry) & Canonical Factor-State `(Ω, ω, Δ, τ, λ)` (`2026-10-05` §2 & §7):** -/
def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ primeDivisorSupport n, eDepthExec n p

def smallOmega (n : ℕ) : ℕ :=
  (primeDivisorSupport n).card

def repeatIndexDelta (n : ℕ) : ℕ :=
  bigOmega n - smallOmega n

def divisorCountTau (n : ℕ) : ℕ :=
  ∏ p ∈ primeDivisorSupport n, (eDepthExec n p + 1)

/-- Descending-sorted exponent partition `λ(n) = (e_1 ≥ e_2 ≥ ... ≥ e_r)` separating `p^2 q^2 ↦ [2,2]` from `p^3 q ↦ [3,1]`. -/
def exponentPartitionLambda (n : ℕ) : List ℕ :=
  ((((primeDivisorSupport n).sort (· ≤ ·)).map (fun p => eDepthExec n p)).mergeSort (· ≤ ·)).reverse

def omegaProcessionChart (n : ℕ) : ℕ × ℕ × ℕ :=
  (n, bigOmega n, smallOmega n)

theorem mem_primeDivisorSupport_iff {n p : ℕ} (hn : 1 ≤ n) :
    p ∈ primeDivisorSupport n ↔ Nat.Prime p ∧ p ∣ n := by
  unfold primeDivisorSupport
  simp only [Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨hp2, _⟩, hemp, hdvd⟩
    exact ⟨(PvenDomains.c04_prime_iff_unit_terminal hp2).1.mpr hemp, hdvd⟩
  · rintro ⟨hp, hdvd⟩
    have hp2 : 2 ≤ p := hp.two_le
    exact ⟨⟨hp2, Nat.le_of_dvd hn hdvd⟩, (PvenDomains.c04_prime_iff_unit_terminal hp2).1.mp hp, hdvd⟩

theorem c14_vertical_iff_horizontal_power_incidence {N b e : ℕ}
    (hb : 2 ≤ b) (hbN : b ≤ N) (he1 : 1 ≤ e) (heN : e ≤ N) :
    e ∈ verticalExponentFiber N b ↔ b ∈ horizontalPowerLayer e N := by
  simp [verticalExponentFiber, horizontalPowerLayer, hb, hbN, he1, heN]

private theorem eDepthAux_spec {p fuel m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hfuel : m ≤ fuel) :
    p ^ eDepthAux p fuel m ∣ m ∧ ¬ (p ^ (eDepthAux p fuel m + 1) ∣ m) := by
  induction fuel generalizing m with
  | zero => linarith
  | succ fuel ih =>
    unfold eDepthAux
    by_cases hdiv : m % p = 0
    · simp only [hp, hm, hdiv, and_self, ↓reduceIte]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      have hq1 : 1 ≤ m / p := by
        by_contra hq0
        have hq_eq : m / p = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hq_eq, mul_zero] at hmul
        linarith
      have hq_fuel : m / p ≤ fuel := by
        have h2q : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right (m / p) hp
        linarith
      obtain ⟨hd1, hd2⟩ := ih hq1 hq_fuel
      have hp_ne0 : p ≠ 0 := by linarith
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm 1 _, pow_succ']
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left p hd1
      · intro hbad
        have hpow : p ^ (1 + eDepthAux p fuel (m / p) + 1) =
            p * p ^ (eDepthAux p fuel (m / p) + 1) := by ring
        rw [hpow] at hbad
        conv_rhs at hbad => rw [← hmul]
        exact hd2 ((mul_dvd_mul_iff_left hp_ne0).mp hbad)
    · simp only [hdiv, and_false, ↓reduceIte]
      refine ⟨by simp, ?_⟩
      simp only [zero_add, pow_one]
      exact fun hdvd => hdiv (Nat.mod_eq_zero_of_dvd hdvd)

theorem eDepthExec_spec {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    p ^ eDepthExec n p ∣ n ∧ ¬ (p ^ (eDepthExec n p + 1) ∣ n) :=
  eDepthAux_spec hp hn le_rfl

private theorem eq_eDepthExec_of_dvd_and_not_succ {n p e : ℕ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hdvd : p ^ e ∣ n) (hnot : ¬ (p ^ (e + 1) ∣ n)) :
    eDepthExec n p = e := by
  obtain ⟨hd0, hnot0⟩ := eDepthExec_spec hn hp
  apply le_antisymm
  · by_contra hgt
    have hle : e + 1 ≤ eDepthExec n p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    exact hnot (dvd_trans (pow_dvd_pow p hle) hd0)
  · by_contra hgt
    have hle : eDepthExec n p + 1 ≤ e := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    exact hnot0 (dvd_trans (pow_dvd_pow p hle) hdvd)

theorem eDepthExec_mul {x y p : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : Nat.Prime p) :
    eDepthExec (x * y) p = eDepthExec x p + eDepthExec y p := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hdx, hnx⟩ := eDepthExec_spec hx hp2
  obtain ⟨hdy, hny⟩ := eDepthExec_spec hy hp2
  apply eq_eDepthExec_of_dvd_and_not_succ (by nlinarith) hp2
  · rw [pow_add]
    exact mul_dvd_mul hdx hdy
  · intro hbad
    obtain ⟨ux, hux⟩ := hdx
    obtain ⟨uy, huy⟩ := hdy
    have hux_ndvd : ¬ (p ∣ ux) := by
      intro hpu
      apply hnx
      rw [pow_succ]
      conv_rhs => rw [hux]
      exact mul_dvd_mul_left (p ^ eDepthExec x p) hpu
    have huy_ndvd : ¬ (p ∣ uy) := by
      intro hpu
      apply hny
      rw [pow_succ]
      conv_rhs => rw [huy]
      exact mul_dvd_mul_left (p ^ eDepthExec y p) hpu
    have hprod_eq :
        x * y = p ^ (eDepthExec x p + eDepthExec y p) * (ux * uy) := by
      conv_lhs => rw [hux, huy]
      ring
    have hpow_eq :
        p ^ (eDepthExec x p + eDepthExec y p + 1) =
          p ^ (eDepthExec x p + eDepthExec y p) * p := by ring
    rw [hpow_eq] at hbad
    conv_rhs at hbad => rw [hprod_eq]
    have hne0 : p ^ (eDepthExec x p + eDepthExec y p) ≠ 0 :=
      Nat.ne_of_gt (pow_pos hp.pos _)
    have hp_dvd_prod : p ∣ ux * uy := (mul_dvd_mul_iff_left hne0).mp hbad
    rcases hp.dvd_mul.mp hp_dvd_prod with h1 | h2
    · exact hux_ndvd h1
    · exact huy_ndvd h2

private theorem eDepthExec_pos_of_mem_support {n p : ℕ} (hn : 1 ≤ n)
    (hp_mem : p ∈ primeDivisorSupport n) : 1 ≤ eDepthExec n p := by
  obtain ⟨hp, hdvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp_mem
  obtain ⟨_, hnot⟩ := eDepthExec_spec hn hp.two_le
  by_contra h0
  have he0 : eDepthExec n p = 0 := Nat.eq_zero_of_not_pos h0
  rw [he0, zero_add, pow_one] at hnot
  exact hnot hdvd

/-- `T5`: Multiplicity-support excess identity `Ω(n) - ω(n) = ∑_{p ∣ n} (v_p(n) - 1)`. -/
theorem t5_repeatIndexDelta_eq_sum_pred_eDepth {n : ℕ} (hn : 1 ≤ n) :
    repeatIndexDelta n = ∑ p ∈ primeDivisorSupport n, (eDepthExec n p - 1) := by
  unfold repeatIndexDelta bigOmega smallOmega
  have hsum :
      ∑ p ∈ primeDivisorSupport n, eDepthExec n p =
        (∑ p ∈ primeDivisorSupport n, (eDepthExec n p - 1)) + (primeDivisorSupport n).card := by
    calc
      ∑ p ∈ primeDivisorSupport n, eDepthExec n p
          = ∑ p ∈ primeDivisorSupport n, ((eDepthExec n p - 1) + 1) := by
              refine Finset.sum_congr rfl ?_
              intro p hp
              exact (Nat.sub_add_cancel (eDepthExec_pos_of_mem_support hn hp)).symm
      _ = (∑ p ∈ primeDivisorSupport n, (eDepthExec n p - 1)) + ∑ _p ∈ primeDivisorSupport n, 1 :=
            Finset.sum_add_distrib
      _ = (∑ p ∈ primeDivisorSupport n, (eDepthExec n p - 1)) + (primeDivisorSupport n).card := by
            simp
  rw [hsum, Nat.add_sub_cancel]

theorem repeatIndexDelta_eq_zero_iff_all_exp_one {n : ℕ} (hn : 1 ≤ n) :
    repeatIndexDelta n = 0 ↔ ∀ p ∈ primeDivisorSupport n, eDepthExec n p = 1 := by
  rw [t5_repeatIndexDelta_eq_sum_pred_eDepth hn, Finset.sum_eq_zero_iff]
  refine forall₂_congr fun p hp => ?_
  have hpos := eDepthExec_pos_of_mem_support hn hp
  constructor
  · intro h
    have hsub := Nat.sub_add_cancel hpos
    linarith
  · intro h
    rw [h]
    norm_num

private theorem primeDivisorSupport_eq_two_three {n : ℕ}
    (hn : 1 ≤ n) (h2 : 2 ∣ n) (h3 : 3 ∣ n)
    (honly : ∀ p : ℕ, Nat.Prime p → p ∣ n → p = 2 ∨ p = 3) :
    primeDivisorSupport n = {2, 3} := by
  ext p
  rw [mem_primeDivisorSupport_iff hn]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact honly p hp hdvd
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, h2⟩
    · exact ⟨by norm_num, h3⟩

private theorem sort_two_three : ({2, 3} : Finset ℕ).sort (· ≤ ·) = [2, 3] := by
  rw [Finset.sort_insert (· ≤ ·) (by simp) (by norm_num), Finset.sort_singleton]

theorem exponentPartitionLambda_separates_36_and_24 :
    bigOmega 36 = 4 ∧ smallOmega 36 = 2 ∧ exponentPartitionLambda 36 = [2, 2] ∧
    bigOmega 24 = 4 ∧ smallOmega 24 = 2 ∧ exponentPartitionLambda 24 = [3, 1] := by
  have hsupp36 : primeDivisorSupport 36 = {2, 3} := by
    refine primeDivisorSupport_eq_two_three (by norm_num) (by norm_num) (by norm_num) ?_
    intro p hp hdvd
    have h36 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [h36] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
  have hsupp24 : primeDivisorSupport 24 = {2, 3} := by
    refine primeDivisorSupport_eq_two_three (by norm_num) (by norm_num) (by norm_num) ?_
    intro p hp hdvd
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [h24] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
  have he36_2 : eDepthExec 36 2 = 2 :=
    eq_eDepthExec_of_dvd_and_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he36_3 : eDepthExec 36 3 = 2 :=
    eq_eDepthExec_of_dvd_and_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he24_2 : eDepthExec 24 2 = 3 :=
    eq_eDepthExec_of_dvd_and_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he24_3 : eDepthExec 24 3 = 1 :=
    eq_eDepthExec_of_dvd_and_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : (2 : ℕ) ≠ 3 := by norm_num
  have hbo36 : bigOmega 36 = 4 := by
    unfold bigOmega
    rw [hsupp36, Finset.sum_pair hne, he36_2, he36_3]
  have hso36 : smallOmega 36 = 2 := by
    unfold smallOmega
    rw [hsupp36, Finset.card_pair hne]
  have hlam36 : exponentPartitionLambda 36 = [2, 2] := by
    unfold exponentPartitionLambda
    rw [hsupp36, sort_two_three]
    simp [he36_2, he36_3]
  have hbo24 : bigOmega 24 = 4 := by
    unfold bigOmega
    rw [hsupp24, Finset.sum_pair hne, he24_2, he24_3]
  have hso24 : smallOmega 24 = 2 := by
    unfold smallOmega
    rw [hsupp24, Finset.card_pair hne]
  have hlam24 : exponentPartitionLambda 24 = [3, 1] := by
    unfold exponentPartitionLambda
    rw [hsupp24, sort_two_three]
    simp [he24_2, he24_3]
  exact ⟨hbo36, hso36, hlam36, hbo24, hso24, hlam24⟩

private theorem eMaxAux_spec {x fuel m : ℕ} (hx : 2 ≤ x) (hm : 1 ≤ m) (hfuel : m ≤ fuel) :
    x ^ eMaxAux x fuel m ≤ m ∧ m < x ^ (eMaxAux x fuel m + 1) := by
  induction fuel generalizing m with
  | zero => linarith
  | succ fuel ih =>
    unfold eMaxAux
    by_cases hxm : x ≤ m
    · simp only [hx, hxm, and_self, ↓reduceIte]
      have hdm : x * (m / x) + m % x = m := Nat.div_add_mod m x
      have hrem_le : m % x + 1 ≤ x := Nat.succ_le_of_lt (Nat.mod_lt m (by linarith))
      have hq1 : 1 ≤ m / x := Nat.div_pos hxm (by linarith)
      have hxm_div_le : x * (m / x) ≤ m := Nat.mul_div_le m x
      have hq_fuel : m / x ≤ fuel := by
        have h2q : 2 * (m / x) ≤ x * (m / x) := Nat.mul_le_mul_right (m / x) hx
        linarith
      obtain ⟨hlo, hhi⟩ := ih hq1 hq_fuel
      have hp1 : x ^ (1 + eMaxAux x fuel (m / x)) = x * x ^ eMaxAux x fuel (m / x) := by ring
      have hp2 : x ^ (1 + eMaxAux x fuel (m / x) + 1) =
          x * x ^ (eMaxAux x fuel (m / x) + 1) := by ring
      rw [hp1, hp2]
      constructor
      · exact (Nat.mul_le_mul_left x hlo).trans hxm_div_le
      · have hq_le : m / x + 1 ≤ x ^ (eMaxAux x fuel (m / x) + 1) := Nat.succ_le_of_lt hhi
        have hmul_le : x * (m / x + 1) ≤ x * x ^ (eMaxAux x fuel (m / x) + 1) :=
          Nat.mul_le_mul_left x hq_le
        exact Nat.lt_of_succ_le (by linarith)
    · simp only [hxm, and_false, ↓reduceIte, pow_zero, zero_add, pow_one]
      exact ⟨hm, Nat.lt_of_not_ge hxm⟩

private theorem eDepthExec_pow {x j p : ℕ} (hx : 1 ≤ x) (hp : Nat.Prime p) :
    eDepthExec (x ^ j) p = j * eDepthExec x p := by
  induction j with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact eq_eDepthExec_of_dvd_and_not_succ (by norm_num) hp.two_le (by simp) (by
      simp only [zero_add, pow_one]
      exact hp.not_dvd_one)
  | succ j ih =>
    rw [pow_succ', eDepthExec_mul hx (Nat.one_le_pow j x hx) hp, ih]
    ring

private theorem prod_primePower_eq_self :
    ∀ m : ℕ, 1 ≤ m → ∏ p ∈ primeDivisorSupport m, p ^ eDepthExec m p = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · have hemp : primeDivisorSupport 1 = ∅ := by
        ext p
        rw [mem_primeDivisorSupport_iff le_rfl]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hp hdvd
        exact absurd hdvd hp.not_dvd_one
      rw [hemp, Finset.prod_empty]
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      obtain ⟨hpe_dvd, hpe_not⟩ := eDepthExec_spec hm1 hp.two_le
      set u := m / p ^ eDepthExec m p
      have hmul : p ^ eDepthExec m p * u = m := Nat.mul_div_cancel' hpe_dvd
      have hp_mem : p ∈ primeDivisorSupport m :=
        (mem_primeDivisorSupport_iff hm1).mpr ⟨hp, Nat.minFac_dvd m⟩
      have he_pos : 1 ≤ eDepthExec m p := eDepthExec_pos_of_mem_support hm1 hp_mem
      have hpe_ge2 : 2 ≤ p ^ eDepthExec m p := by
        calc
          2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ eDepthExec m p := Nat.pow_le_pow_right hp.pos he_pos
      have hu1 : 1 ≤ u := by
        by_contra hu0
        have hu_eq : u = 0 := Nat.eq_zero_of_not_pos hu0
        rw [hu_eq, mul_zero] at hmul
        linarith
      have hu_lt : u < m := by
        have h2u : 2 * u ≤ p ^ eDepthExec m p * u := Nat.mul_le_mul_right u hpe_ge2
        exact Nat.lt_of_succ_le (by linarith)
      have hp_not_dvd_u : ¬ (p ∣ u) := by
        intro hpu
        apply hpe_not
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul_left (p ^ eDepthExec m p) hpu
      have hsupp_eq : primeDivisorSupport m = insert p (primeDivisorSupport u) := by
        ext q
        rw [mem_primeDivisorSupport_iff hm1, Finset.mem_insert, mem_primeDivisorSupport_iff hu1]
        constructor
        · rintro ⟨hq, hqm⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right
            refine ⟨hq, ?_⟩
            rw [← hmul] at hqm
            rcases hq.dvd_mul.mp hqm with hq_pow | hqu
            · exfalso
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_pow))
            · exact hqu
        · rintro (rfl | ⟨hq, hqu⟩)
          · exact ⟨hp, Nat.minFac_dvd m⟩
          · exact ⟨hq, dvd_trans hqu ⟨p ^ eDepthExec m p, by linarith⟩⟩
      have hp_notin_u : p ∉ primeDivisorSupport u := by
        rw [mem_primeDivisorSupport_iff hu1]
        exact fun h => hp_not_dvd_u h.2
      rw [hsupp_eq, Finset.prod_insert hp_notin_u]
      have hprod_congr :
          ∏ q ∈ primeDivisorSupport u, q ^ eDepthExec m q =
            ∏ q ∈ primeDivisorSupport u, q ^ eDepthExec u q := by
        refine Finset.prod_congr rfl ?_
        intro q hqu_mem
        obtain ⟨hq, _⟩ := (mem_primeDivisorSupport_iff hu1).mp hqu_mem
        have hqp : q ≠ p := fun h => hp_notin_u (h ▸ hqu_mem)
        have he_pow_q : eDepthExec (p ^ eDepthExec m p) q = 0 := by
          rw [eDepthExec_pow hp.pos hq]
          have he0 : eDepthExec p q = 0 := by
            refine eq_eDepthExec_of_dvd_and_not_succ hp.pos hq.two_le (by simp) ?_
            simp only [zero_add, pow_one]
            exact fun hqp_dvd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd)
          rw [he0, mul_zero]
        have heq_m : eDepthExec m q = eDepthExec (p ^ eDepthExec m p * u) q :=
          congrArg (fun z => eDepthExec z q) hmul.symm
        rw [heq_m, eDepthExec_mul (Nat.one_le_pow _ p hp.pos) hu1 hq, he_pow_q, zero_add]
      rw [hprod_congr, ih u hu_lt hu1, hmul]

/-- **`PEX1`–`PEX8` Six-Field Reconstruction, Depth vs. Height Bracket, Composite-Base Valuation Minimum & Owner-Exponent Fiber Laws:** -/
theorem pex_sixField_reconstruct_compositeBase_and_ownerExpFiber
    {N x d : ℕ} (hN1 : 1 ≤ N) (hx2 : 2 ≤ x) (hd2 : 2 ≤ d) (hdN : d ≤ N) :
    let c := encodePrimeEX6 N x
    x ^ 2 * c.eQ + x * c.er + c.r = N ∧
    (c.r = 0 ↔ x ∣ N) ∧
    (c.r = 0 ∧ c.er = 0 ↔ x ^ 2 ∣ N) ∧
    c.eDepth = some (eDepthExec N x) ∧
    c.eMax = some (eMaxExec N x) ∧
    x ^ eDepthExec N x ≤ N ∧
    x ^ eMaxExec N x ≤ N ∧ N < x ^ (eMaxExec N x + 1) ∧
    eDepthExec N x ≤ eMaxExec N x ∧
    (∀ j : ℕ, x ^ j ∣ N ↔
      ∀ p ∈ primeDivisorSupport x, j * eDepthExec x p ≤ eDepthExec N p) ∧
    (PvenDomains.firstOwnerLayerFinset N d).card ≤ (ownerExponentFiberFinset N d).card ∧
    ((ownerExponentFiberFinset N d).Nonempty ↔ Nat.Prime d) := by
  dsimp only [encodePrimeEX6]
  have hdiv1 : x * (N / x) + N % x = N := Nat.div_add_mod N x
  have hdiv2 : x * ((N / x) / x) + (N / x) % x = N / x := Nat.div_add_mod (N / x) x
  have hrec : x ^ 2 * ((N / x) / x) + x * ((N / x) % x) + N % x = N := by
    calc
      x ^ 2 * ((N / x) / x) + x * ((N / x) % x) + N % x
          = x * (x * ((N / x) / x) + (N / x) % x) + N % x := by ring
      _ = x * (N / x) + N % x := by rw [hdiv2]
      _ = N := hdiv1
  have hr_dvd : N % x = 0 ↔ x ∣ N := Nat.dvd_iff_mod_eq_zero.symm
  have hx_pos : 0 < x := by linarith
  have hsq_dvd : N % x = 0 ∧ (N / x) % x = 0 ↔ x ^ 2 ∣ N := by
    constructor
    · rintro ⟨hr0, her0⟩
      have hrec0 := hrec
      rw [hr0, her0, mul_zero, add_zero, add_zero] at hrec0
      exact ⟨(N / x) / x, hrec0.symm⟩
    · rintro ⟨q, hNq⟩
      have hr_le : N % x + 1 ≤ x := Nat.succ_le_of_lt (Nat.mod_lt N hx_pos)
      have her_le : (N / x) % x + 1 ≤ x := Nat.succ_le_of_lt (Nat.mod_lt (N / x) hx_pos)
      have hmul_le : x * ((N / x) % x + 1) ≤ x * x := Nat.mul_le_mul_left x her_le
      have hlow_lt : x * ((N / x) % x) + N % x < x ^ 2 :=
        Nat.lt_of_succ_le (by nlinarith)
      have hmod_sq : (x ^ 2 * ((N / x) / x) + (x * ((N / x) % x) + N % x)) % (x ^ 2) = 0 := by
        have heq : x ^ 2 * ((N / x) / x) + (x * ((N / x) % x) + N % x) = x ^ 2 * q := by linarith
        rw [heq, Nat.mul_mod_right]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt] at hmod_sq
      obtain ⟨hmul0, hr0⟩ := Nat.add_eq_zero_iff.mp hmod_sq
      have her0 : (N / x) % x = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (Nat.ne_of_gt hx_pos)
      exact ⟨hr0, her0⟩
  have hed_opt : eDepthOpt N x = some (eDepthExec N x) := by
    unfold eDepthOpt
    simp only [Bool.or_eq_true, beq_iff_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_or]
    exact ⟨by linarith, fun h => (Nat.not_le_of_gt (by simpa using h)) hx2⟩
  have hem_opt : eMaxOpt N x = some (eMaxExec N x) := by
    unfold eMaxOpt
    simp only [Bool.or_eq_true, beq_iff_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_or]
    exact ⟨by linarith, fun h => (Nat.not_le_of_gt (by simpa using h)) hx2⟩
  have hed_le_N : x ^ eDepthExec N x ≤ N :=
    Nat.le_of_dvd hN1 (eDepthExec_spec hN1 hx2).1
  obtain ⟨hem_lo, hem_hi⟩ := eMaxAux_spec hx2 hN1 le_rfl
  have hed_le_em : eDepthExec N x ≤ eMaxExec N x := by
    by_contra hgt
    have hle : eMaxExec N x + 1 ≤ eDepthExec N x := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hpow : x ^ (eMaxExec N x + 1) ≤ x ^ eDepthExec N x :=
      Nat.pow_le_pow_right hx_pos hle
    exact (Nat.not_lt_of_ge (hpow.trans hed_le_N)) hem_hi
  have hcomp_val :
      ∀ j : ℕ, x ^ j ∣ N ↔ ∀ p ∈ primeDivisorSupport x, j * eDepthExec x p ≤ eDepthExec N p := by
    intro j
    have hx1 : 1 ≤ x := by linarith
    constructor
    · rintro ⟨k, hNk⟩ p hp_mem
      obtain ⟨hp, _⟩ := (mem_primeDivisorSupport_iff hx1).mp hp_mem
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_eq, mul_zero] at hNk
        linarith
      rw [hNk, eDepthExec_mul (Nat.one_le_pow j x hx1) hk1 hp, eDepthExec_pow hx1 hp]
      exact Nat.le_add_right _ _
    · intro hall
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · rw [pow_zero]
        exact one_dvd N
      · have hj1_le : 1 ≤ j := Nat.succ_le_of_lt hj_pos
        have hsub : primeDivisorSupport x ⊆ primeDivisorSupport N := by
          intro p hp_mem
          obtain ⟨hp, _⟩ := (mem_primeDivisorSupport_iff hx1).mp hp_mem
          have h1 : 1 ≤ eDepthExec x p := eDepthExec_pos_of_mem_support hx1 hp_mem
          have hj1 : 1 ≤ j * eDepthExec x p := Nat.mul_pos hj1_le h1
          have heN_pos : 1 ≤ eDepthExec N p := hj1.trans (hall p hp_mem)
          have hp_dvd_N : p ∣ N :=
            dvd_trans (dvd_pow_self p (Nat.ne_of_gt heN_pos))
              (eDepthExec_spec hN1 hp.two_le).1
          exact (mem_primeDivisorSupport_iff hN1).mpr ⟨hp, hp_dvd_N⟩
        have hxj : x ^ j = ∏ p ∈ primeDivisorSupport x, p ^ (j * eDepthExec x p) := by
          calc
            x ^ j = (∏ p ∈ primeDivisorSupport x, p ^ eDepthExec x p) ^ j := by
              rw [prod_primePower_eq_self x hx1]
            _ = ∏ p ∈ primeDivisorSupport x, (p ^ eDepthExec x p) ^ j :=
              (Finset.prod_pow _ j _).symm
            _ = ∏ p ∈ primeDivisorSupport x, p ^ (j * eDepthExec x p) := by
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [← pow_mul, mul_comm]
        have hdvd1 :
            (∏ p ∈ primeDivisorSupport x, p ^ (j * eDepthExec x p)) ∣
              ∏ p ∈ primeDivisorSupport x, p ^ eDepthExec N p :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp_mem => pow_dvd_pow p (hall p hp_mem)
        have hdvd2 :
            (∏ p ∈ primeDivisorSupport x, p ^ eDepthExec N p) ∣
              ∏ p ∈ primeDivisorSupport N, p ^ eDepthExec N p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        rw [hxj, ← prod_primePower_eq_self N hN1]
        exact dvd_trans hdvd1 hdvd2
  have hcard_le :
      (PvenDomains.firstOwnerLayerFinset N d).card ≤ (ownerExponentFiberFinset N d).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m, m, 1)) ?_ ?_
    · intro m hm
      unfold PvenDomains.firstOwnerLayerFinset at hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      unfold ownerExponentFiberFinset
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, pow_one]
      exact ⟨⟨hm.1, hm.1, ⟨le_rfl, by linarith⟩⟩, hm.2, dvd_refl m⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  have hnonempty : (ownerExponentFiberFinset N d).Nonempty ↔ Nat.Prime d := by
    have h_layer := (PvenDomains.c08_c10_ownerLayer_laws (j := d) (m := 2) hd2 hdN le_rfl).2.2
    constructor
    · rintro ⟨⟨m, b, e⟩, hmbe⟩
      unfold ownerExponentFiberFinset at hmbe
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmbe
      apply h_layer.mp
      refine ⟨m, ?_⟩
      unfold PvenDomains.firstOwnerLayerFinset
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hmbe.1.1, hmbe.2.1⟩
    · intro hdp
      obtain ⟨m, hm⟩ := h_layer.mpr hdp
      have hpos : 0 < (PvenDomains.firstOwnerLayerFinset N d).card :=
        Finset.card_pos.mpr ⟨m, hm⟩
      exact Finset.card_pos.mp (lt_of_lt_of_le hpos hcard_le)
  exact ⟨hrec, hr_dvd, hsq_dvd, hed_opt, hem_opt, hed_le_N, hem_lo, hem_hi,
    hed_le_em, hcomp_val, hcard_le, hnonempty⟩

end

end ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
