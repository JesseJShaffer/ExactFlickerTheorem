module

public import Operations.ReciprocityRules.ReciprocityRules
public import Topologies.ModularTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.Topologies.ModularTopologies
  (QRCoordinate qrEncode qrDecode qrAdd qrSubBorrow qrDecode_qrEncode qrDecode_qrAdd)

def targetComplement (E x : ℕ) : ℕ := E - x
def midpointPair (M r : ℕ) : ℕ × ℕ := (M - r, M + r)

/-- **Complementary-Defect Coordinate `omcDefect N m = (m - N % m) % m = (-N) mod m` (`Complementary-Defect OMC` §1):** -/
def omcDefect (N m : ℕ) : ℕ := (m - (N % m)) % m

def omcDefectCoord (N m : ℕ) : Topologies.ModularTopologies.QRCoordinate :=
  (N / m, omcDefect N m)

/-- Lossless `(Q, d) ↦ N = m * (Q + ε) - d` reconstruction (`ε = 0` if `d = 0`, `1` if `0 < d < m`). -/
def omcDefectDecode (m : ℕ) (qd : Topologies.ModularTopologies.QRCoordinate) : ℕ :=
  if qd.2 == 0 then m * qd.1 else m * (qd.1 + 1) - qd.2

/-- **Second-Level PrimeEX Complementary Carry Pair `(κ_0, κ_1)` (`OMC` §7):** -/
def primeEXCarryPair (d a b : ℕ) : ℕ × ℕ :=
  let κ₀ := (a % d + b % d) / d
  let κ₁ := ((a / d) % d + (b / d) % d + κ₀) / d
  (κ₀, κ₁)

/-- **One-Cell Rational-Mirror Anchors `A_{k,m}(N) = ⌊kN/m⌋`, `B_{k,m}(N) = ⌊(m-k)N/m⌋` & Defect `ε_{k,m}(N) ∈ {0, 1}` (`Complementary-Defect OMC` §7):** -/
def rationalMirrorFloorA (k m N : ℕ) : ℕ := (k * N) / m
def rationalMirrorFloorB (k m N : ℕ) : ℕ := ((m - k) * N) / m
def oneCellReflectionDefect (k m N : ℕ) : ℕ := if (k * N) % m == 0 then 0 else 1

/-- **Midpoint Lower Borrow `b_d(M, R)`, Upper Carry `c_d(M, R)` & Additive Carry Cocycle (`PrimeEX Complementary Carries` §§2–4, 23):** -/
def midpointLowerBorrow (M R d : ℕ) : ℤ := if M % d < R % d then 1 else 0
def midpointUpperCarry (M R d : ℕ) : ℤ := if d ≤ M % d + R % d then 1 else 0
def qrAddCarry (d a b : ℕ) : ℕ := (a % d + b % d) / d

theorem targetComplement_involutive {E x : ℕ} (hx : x ≤ E) :
    targetComplement E (targetComplement E x) = x :=
  Nat.sub_sub_self hx

theorem dvd_targetComplement_iff_of_dvd_target {E x d : ℕ} (hx : x ≤ E) (hdE : d ∣ E) :
    d ∣ x ↔ d ∣ targetComplement E x := by
  unfold targetComplement
  refine ⟨fun hdx => Nat.dvd_sub hdE hdx, fun hdsub => ?_⟩
  have hsub := Nat.sub_sub_self hx
  rw [← hsub]
  exact Nat.dvd_sub hdE hdsub

theorem midpointPair_sum {M r : ℕ} (hr : r ≤ M) :
    (midpointPair M r).1 + (midpointPair M r).2 = 2 * M := by
  unfold midpointPair
  have := Nat.sub_add_cancel hr
  dsimp only
  linarith

theorem midpointPair_coprime_transfer {M r : ℕ} (hr : r ≤ M) :
    Nat.Coprime (M - r) M ↔ Nat.Coprime M r := by
  have hgcd : Nat.gcd (M - r) M = Nat.gcd M r := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right (M - r) M) ?_
      have hsub : M - (M - r) = r := Nat.sub_sub_self hr
      conv_rhs => rw [← hsub]
      exact Nat.dvd_sub (Nat.gcd_dvd_right (M - r) M) (Nat.gcd_dvd_left (M - r) M)
    · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left M r) (Nat.gcd_dvd_right M r))
        (Nat.gcd_dvd_left M r)
  simp only [Nat.Coprime, hgcd]

private theorem natMin_eq_min_local (x y : ℕ) : natMin x y = min x y := by
  unfold natMin
  rcases le_total x y with hxy | hyx
  · rw [Nat.sub_eq_zero_of_le hxy, Nat.sub_zero, min_eq_left hxy]
  · rw [Nat.sub_sub_self hyx, min_eq_right hyx]

private theorem dvd_sub_of_mod_eq {x y d : ℕ} (hxy : x ≤ y) (hmod : x % d = y % d) :
    d ∣ y - x := by
  refine ⟨y / d - x / d, ?_⟩
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.div_add_mod y d
  have hq : x / d ≤ y / d := Nat.div_le_div_right hxy
  rw [Nat.mul_sub_left_distrib]
  apply Nat.sub_eq_of_eq_add
  have h3 := Nat.sub_add_cancel (Nat.mul_le_mul_left d hq)
  rw [hmod] at h1
  linarith

private theorem eDepthExec_pow_self {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    eDepthExec (p ^ a) p = a := by
  induction a with
  | zero =>
    rw [pow_zero]
    by_contra hne
    have hpos : 1 ≤ eDepthExec 1 p := Nat.pos_of_ne_zero hne
    obtain ⟨hd, _⟩ := eDepthExec_spec (le_rfl : 1 ≤ 1) hp.two_le
    have hp_le : p ≤ p ^ eDepthExec 1 p := (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hpos)
    have hle1 : p ^ eDepthExec 1 p ≤ 1 := Nat.le_of_dvd zero_lt_one hd
    linarith [hp.two_le]
  | succ k ih =>
    rw [pow_succ', eDepthExec_mul hp.pos (pow_pos hp.pos k) hp,
      LimitsAndBounds.GPFownershipRules.eDepthExec_prime_eq hp hp, ite_eq_left rfl, ih, add_comm]

private theorem omcDefect_cases {N m : ℕ} (hm : 1 ≤ m) :
    (N % m = 0 ∧ omcDefect N m = 0) ∨
    (0 < N % m ∧ omcDefect N m = m - N % m ∧ 0 < omcDefect N m ∧ omcDefect N m < m) := by
  rcases eq_or_lt_of_le (Nat.zero_le (N % m)) with hz | hpos
  · left
    refine ⟨hz.symm, ?_⟩
    unfold omcDefect
    rw [← hz, Nat.sub_zero, Nat.mod_self]
  · right
    have hlt : N % m < m := Nat.mod_lt N hm
    have hd_lt : m - N % m < m := Nat.sub_lt hm hpos
    have hd_pos : 0 < m - N % m := Nat.sub_pos_of_lt hlt
    have heq : omcDefect N m = m - N % m := by
      unfold omcDefect; exact Nat.mod_eq_of_lt hd_lt
    exact ⟨hpos, heq, heq ▸ hd_pos, heq ▸ hd_lt⟩

private theorem omcDefect_lt {N m : ℕ} (hm : 1 ≤ m) : omcDefect N m < m :=
  Nat.mod_lt _ hm

private theorem add_omcDefect_mod {N m : ℕ} (hm : 1 ≤ m) :
    (N + omcDefect N m) % m = 0 := by
  rcases omcDefect_cases (N := N) hm with ⟨hz, h0⟩ | ⟨_, heq, _, hlt⟩
  · rw [h0, add_zero, hz]
  · have hlt' : m - N % m < m := heq ▸ hlt
    conv_lhs => rw [heq]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt', Nat.add_sub_of_le (Nat.mod_lt N hm).le, Nat.mod_self]

private theorem eq_omcDefect_of_lt_add_mod {x m d : ℕ}
    (hm : 1 ≤ m) (hd_lt : d < m) (hmod : (x + d) % m = 0) :
    d = omcDefect x m := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt] at hmod
  rcases eq_or_lt_of_le (Nat.zero_le (x % m)) with hz | hpos
  · rw [← hz, zero_add, Nat.mod_eq_of_lt hd_lt] at hmod
    rcases omcDefect_cases (N := x) hm with ⟨_, h0⟩ | ⟨hp, _⟩
    · rw [hmod, h0]
    · linarith
  · have hr_lt : x % m < m := Nat.mod_lt x hm
    have hsum_lt : x % m + d < 2 * m := by linarith
    have hsum_ge : m ≤ x % m + d := by
      by_contra hlt_m
      rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_m)] at hmod
      linarith
    have hsum_eq : x % m + d = m := by
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
      rcases k with _ | _ | k2
      · linarith
      · linarith
      · nlinarith
    rcases omcDefect_cases (N := x) hm with ⟨hz0, _⟩ | ⟨_, heq, _⟩
    · linarith
    · rw [heq]; exact Nat.eq_sub_of_add_eq' hsum_eq

private theorem sum_range_linear (m : ℕ) :
    2 * (∑ x ∈ Finset.range m, x) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ k' =>
      have h0 : k' + 1 - 1 = k' := rfl
      have h1 : k' + 1 + 1 - 1 = k' + 1 := rfl
      rw [h0]; ring

private theorem sum_range_sq (m : ℕ) :
    6 * (∑ x ∈ Finset.range m, x ^ 2) = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : k' + 1 - 1 = k' := rfl
      have h2 : 2 * (k' + 1) - 1 = 2 * k' + 1 := Nat.sub_eq_of_eq_add (by ring)
      have h3 : 2 * (k' + 1 + 1) - 1 = 2 * k' + 3 := Nat.sub_eq_of_eq_add (by ring)
      rw [h1, h2, h3]
      ring

/-- **Lossless Complementary-Defect Reconstruction, Zero-Distance, Algebra, Reciprocity & Period Moments (`Complementary-Defect OMC` §§1–6, §11.2, §13.6):** -/
theorem omcDefect_reconstruct_algebra_reciprocity_and_moments
    {N m a b : ℕ} (S : Finset ℕ) (hm : 1 ≤ m) :
    omcDefectDecode m (omcDefectCoord N m) = N ∧
    (N % m + omcDefect N m) % m = 0 ∧
    (omcDefect N m = 0 ↔ m ∣ N) ∧
    omcDefect (N + 1) m = (omcDefect N m + m - 1) % m ∧
    omcDefect (a + b) m = (omcDefect a m + omcDefect b m) % m ∧
    omcDefect (a * b) m = (m - (omcDefect a m * omcDefect b m) % m) % m ∧
    (∑ x ∈ S, omcDefect x m) % m = omcDefect (∑ x ∈ S, x) m ∧
    (m * m ≤ N → 0 < N % m → omcDefect N (N / m) - omcDefect N m = N / m - m) ∧
    2 * (∑ x ∈ Finset.range m, omcDefect x m) = m * (m - 1) ∧
    6 * (∑ x ∈ Finset.range m, (omcDefect x m) ^ 2) = m * (m - 1) * (2 * m - 1) := by
  have hrec : omcDefectDecode m (omcDefectCoord N m) = N := by
    unfold omcDefectDecode omcDefectCoord
    dsimp only
    rcases omcDefect_cases (N := N) hm with ⟨hz, h0⟩ | ⟨_, heq, hd_pos, _⟩
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
      have hdm := Nat.div_add_mod N m
      rw [hz, add_zero] at hdm; exact hdm
    · have hne : (omcDefect N m == 0) = false := beq_eq_false_iff_ne.mpr hd_pos.ne'
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, heq]
      have hdm := Nat.div_add_mod N m
      have hlt : N % m ≤ m := (Nat.mod_lt N hm).le
      have hexp : m * (N / m + 1) = m * (N / m) + (N % m + (m - N % m)) := by
        rw [Nat.add_sub_of_le hlt]; ring
      rw [hexp]
      exact Nat.sub_eq_of_eq_add (by linarith)
  have hmod0 : (N % m + omcDefect N m) % m = 0 := by
    have h := add_omcDefect_mod (N := N) hm
    rw [Nat.add_mod (N % m), Nat.mod_mod, ← Nat.add_mod]
    exact h
  have hdvd_iff : omcDefect N m = 0 ↔ m ∣ N := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases omcDefect_cases (N := N) hm with ⟨hz, h0⟩ | ⟨hpos, _, hd_pos, _⟩
    · exact ⟨fun _ => hz, fun _ => h0⟩
    · exact ⟨fun h => absurd h hd_pos.ne', fun h => absurd h hpos.ne'⟩
  have hstep : omcDefect (N + 1) m = (omcDefect N m + m - 1) % m := by
    symm
    apply eq_omcDefect_of_lt_add_mod hm (Nat.mod_lt _ hm)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsub : N + 1 + (omcDefect N m + m - 1) = (N + omcDefect N m) + 1 * m := by
      have : 1 ≤ omcDefect N m + m := by linarith
      have := Nat.sub_add_cancel this; linarith
    rw [hsub, Nat.add_mul_mod_self_right, add_omcDefect_mod hm]
  have hadd_ab : ∀ u v : ℕ, omcDefect (u + v) m = (omcDefect u m + omcDefect v m) % m := fun u v => by
    symm
    apply eq_omcDefect_of_lt_add_mod hm (Nat.mod_lt _ hm)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hrew : u + v + (omcDefect u m + omcDefect v m) = (u + omcDefect u m) + (v + omcDefect v m) := by ring
    rw [hrew, Nat.add_mod, add_omcDefect_mod hm, add_omcDefect_mod hm]; simp
  have hmul : omcDefect (a * b) m = (m - (omcDefect a m * omcDefect b m) % m) % m := by
    have hprod_mod : (a * b) % m = (omcDefect a m * omcDefect b m) % m := by
      set da := omcDefect a m
      set db := omcDefect b m
      obtain ⟨ka, hka⟩ := Nat.dvd_of_mod_eq_zero (add_omcDefect_mod (N := a) hm)
      obtain ⟨kb, hkb⟩ := Nat.dvd_of_mod_eq_zero (add_omcDefect_mod (N := b) hm)
      change a + da = m * ka at hka
      change b + db = m * kb at hkb
      have h1 : a * b + (ka * db) * m = da * db + (a * kb) * m := by
        calc a * b + (ka * db) * m = a * b + (m * ka) * db := by ring
          _ = a * b + (a + da) * db := by rw [← hka]
          _ = a * (b + db) + da * db := by ring
          _ = a * (m * kb) + da * db := by rw [hkb]
          _ = da * db + (a * kb) * m := by ring
      have hm1 := congrArg (· % m) h1
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm1
    change (m - (a * b) % m) % m = _
    rw [hprod_mod]
  have hsum_S : (∑ x ∈ S, omcDefect x m) % m = omcDefect (∑ x ∈ S, x) m := by
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, Nat.zero_mod]
      unfold omcDefect; simp
    | cons x s hxs ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hadd_ab, ← ih]
      conv_lhs => rw [Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  have hrecip : m * m ≤ N → 0 < N % m → omcDefect N (N / m) - omcDefect N m = N / m - m := by
    intro hmm hr_pos
    set Q := N / m
    have hmQ : m ≤ Q := (Nat.le_div_iff_mul_le hm).mpr hmm
    have hQ1 : 1 ≤ Q := hm.trans hmQ
    have hr_lt_m : N % m < m := Nat.mod_lt N hm
    have hr_lt_Q : N % m < Q := lt_of_lt_of_le hr_lt_m hmQ
    have hN_mod_Q : N % Q = N % m := by
      have hdm : N = N % m + m * Q := by
        have h := Nat.div_add_mod N m; change m * Q + N % m = N at h; linarith
      conv_lhs => rw [hdm]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_Q]
    have hd_m : omcDefect N m = m - N % m := by
      unfold omcDefect; exact Nat.mod_eq_of_lt (Nat.sub_lt hm hr_pos)
    have hd_Q : omcDefect N (N / m) = N / m - N % m := by
      unfold omcDefect; rw [hN_mod_Q]; exact Nat.mod_eq_of_lt (Nat.sub_lt hQ1 hr_pos)
    rw [hd_Q, hd_m]
    exact Nat.sub_eq_of_eq_add (by
      have h1 := Nat.sub_add_cancel hr_lt_Q.le
      have h2 := Nat.sub_add_cancel hr_lt_m.le
      have h3 := Nat.sub_add_cancel hmQ
      linarith)
  have hbij_sum : ∀ f : ℕ → ℕ, (∑ x ∈ Finset.range m, f (omcDefect x m)) = ∑ y ∈ Finset.range m, f y := by
    intro f
    refine Finset.sum_bij (fun x _ => omcDefect x m) (fun x _ => Finset.mem_range.mpr (omcDefect_lt hm))
      (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun y hy => ?_) (fun _ _ => rfl)
    · have hx1_lt := Finset.mem_range.mp hx₁
      have hx2_lt := Finset.mem_range.mp hx₂
      rcases eq_or_lt_of_le (Nat.zero_le x₁) with rfl | hx1_pos
      · have h0 : omcDefect 0 m = 0 := by unfold omcDefect; simp
        rw [h0] at heq
        have hdvd2 : m ∣ x₂ := (by
          rw [Nat.dvd_iff_mod_eq_zero]
          rcases omcDefect_cases (N := x₂) hm with ⟨hz, _⟩ | ⟨_, _, hdp, _⟩
          · exact hz
          · linarith)
        exact (Nat.eq_zero_of_dvd_of_lt hdvd2 hx2_lt).symm
      · rcases eq_or_lt_of_le (Nat.zero_le x₂) with rfl | hx2_pos
        · have h0 : omcDefect 0 m = 0 := by unfold omcDefect; simp
          rw [h0] at heq
          rcases omcDefect_cases (N := x₁) hm with ⟨hz, _⟩ | ⟨_, _, hdp, _⟩
          · rw [Nat.mod_eq_of_lt hx1_lt] at hz; linarith
          · linarith
        · have hd1 : omcDefect x₁ m = m - x₁ := by
            unfold omcDefect; rw [Nat.mod_eq_of_lt hx1_lt, Nat.mod_eq_of_lt (Nat.sub_lt hm hx1_pos)]
          have hd2 : omcDefect x₂ m = m - x₂ := by
            unfold omcDefect; rw [Nat.mod_eq_of_lt hx2_lt, Nat.mod_eq_of_lt (Nat.sub_lt hm hx2_pos)]
          rw [hd1, hd2] at heq
          have := Nat.sub_add_cancel hx1_lt.le
          have := Nat.sub_add_cancel hx2_lt.le
          linarith
    · have hy_lt := Finset.mem_range.mp hy
      rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy_pos
      · refine ⟨0, Finset.mem_range.mpr hm, ?_⟩
        unfold omcDefect; simp
      · refine ⟨m - y, Finset.mem_range.mpr (Nat.sub_lt hm hy_pos), ?_⟩
        unfold omcDefect
        have hlt_sub : m - y < m := Nat.sub_lt hm hy_pos
        rw [Nat.mod_eq_of_lt hlt_sub, Nat.sub_sub_self hy_lt.le, Nat.mod_eq_of_lt hy_lt]
  refine ⟨hrec, hmod0, hdvd_iff, hstep, hadd_ab a b, hmul, hsum_S, hrecip, ?_, ?_⟩
  · rw [hbij_sum (fun y => y)]; exact sum_range_linear m
  · rw [hbij_sum (· ^ 2)]; exact sum_range_sq m

/-- **Full `QRCoordinate` Carry/Borrow, 2-Level PrimeEX Carry Transport & Complementary Valuation Law (`OMC` §§6.2–6.3, §6.10, §7):** -/
theorem qrComplement_carry_borrow_primeEX_and_valuation
    {a b E d q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = E) (hd : 2 ≤ d) (hq : Nat.Prime q) :
    let (κ₀, κ₁) := primeEXCarryPair d a b
    let va := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a q
    let vb := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec b q
    let vE := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q
    Topologies.ModularTopologies.qrEncode E d =
      Topologies.ModularTopologies.qrAdd d
        (Topologies.ModularTopologies.qrEncode a d)
        (Topologies.ModularTopologies.qrEncode b d) ∧
    Topologies.ModularTopologies.qrEncode b d =
      Topologies.ModularTopologies.qrSubBorrow d
        (Topologies.ModularTopologies.qrEncode E d)
        (Topologies.ModularTopologies.qrEncode a d) ∧
    (E / d) / d = (a / d) / d + (b / d) / d + κ₁ ∧
    (E / d) % d = ((a / d) % d + (b / d) % d + κ₀) % d ∧
    Nat.gcd a b = Nat.gcd a E ∧ Nat.gcd a E = Nat.gcd b E ∧
    (va ≠ vb → vE = Topologies.Domains.NaturalNumbers.natMin va vb) ∧
    (va = vb → va ≤ vE) := by
  dsimp only [primeEXCarryPair]
  have hd_pos : 0 < d := by linarith
  have hE_pos : 1 ≤ E := by linarith
  set κ₀ := (a % d + b % d) / d
  set κ₁ := ((a / d) % d + (b / d) % d + κ₀) / d
  have hEd_div : E / d = a / d + b / d + κ₀ := by
    have hdma := Nat.div_add_mod a d
    have hdmb := Nat.div_add_mod b d
    have hdmr := Nat.div_add_mod (a % d + b % d) d
    have hE_eq : E = (a % d + b % d) % d + (a / d + b / d + κ₀) * d := by
      dsimp only [κ₀]; linarith
    conv_lhs => rw [hE_eq]
    rw [Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt _ hd_pos)), zero_add]
  have hE_mod : E % d = (a % d + b % d) % d := by
    rw [← hsum, Nat.add_mod]
  have hqr_add : qrEncode E d = qrAdd d (qrEncode a d) (qrEncode b d) := by
    unfold qrEncode qrAdd; exact Prod.ext hEd_div hE_mod
  have hqr_sub : qrEncode b d = qrSubBorrow d (qrEncode E d) (qrEncode a d) := by
    unfold qrEncode qrSubBorrow; dsimp only
    have hra_lt : a % d < d := Nat.mod_lt a hd_pos
    have hrb_lt : b % d < d := Nat.mod_lt b hd_pos
    by_cases hle : a % d ≤ E % d
    · rw [ite_eq_left hle]
      have hκ0_zero : κ₀ = 0 := by
        by_contra hne
        have hge1 : 1 ≤ κ₀ := Nat.pos_of_ne_zero hne
        have hdmr := Nat.div_add_mod (a % d + b % d) d
        have : d * 1 ≤ d * κ₀ := Nat.mul_le_mul_left d hge1
        rw [← hE_mod] at hdmr; dsimp only [κ₀] at this; linarith
      rw [hEd_div, hκ0_zero, add_zero]
      have hrem_eq : a % d + b % d = E % d := by
        have hdmr := Nat.div_add_mod (a % d + b % d) d
        change d * κ₀ + _ = _ at hdmr
        rw [hκ0_zero, mul_zero, zero_add, ← hE_mod] at hdmr; exact hdmr.symm
      exact Prod.ext (by dsimp only; exact (Nat.add_sub_cancel_left _ _).symm)
        (by dsimp only; exact Nat.eq_sub_of_add_eq' hrem_eq)
    · rw [ite_eq_right hle]
      have hgt : E % d < a % d := Nat.lt_of_not_ge hle
      have hκ0_one : κ₀ = 1 := by
        have hge_d : d ≤ a % d + b % d := by
          by_contra hlt_d
          have hmod_lt := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_d)
          rw [← hE_mod] at hmod_lt
          have := Nat.zero_le (b % d); linarith
        have hlt_2d : a % d + b % d < 2 * d := by linarith
        have h1 : 1 ≤ κ₀ := Nat.div_pos hge_d hd_pos
        have h2 : κ₀ < 2 := (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt_2d
        linarith
      rw [hEd_div, hκ0_one]
      have hrem_eq : E % d + d = a % d + b % d := by
        have hdmr := Nat.div_add_mod (a % d + b % d) d
        change d * κ₀ + _ = _ at hdmr
        rw [hκ0_one, mul_one, ← hE_mod] at hdmr; linarith
      exact Prod.ext
        (by dsimp only; rw [Nat.sub_sub, show a / d + b / d + 1 = b / d + (a / d + 1) by ring, Nat.add_sub_cancel])
        (by dsimp only; exact Nat.eq_sub_of_add_eq' hrem_eq.symm)
  have hEd2_div : (E / d) / d = (a / d) / d + (b / d) / d + κ₁ := by
    have hd1 := Nat.div_add_mod (a / d) d
    have hd2 := Nat.div_add_mod (b / d) d
    have hd3 := Nat.div_add_mod ((a / d) % d + (b / d) % d + κ₀) d
    have hEd_eq : E / d = ((a / d) % d + (b / d) % d + κ₀) % d + ((a / d) / d + (b / d) / d + κ₁) * d := by
      dsimp only [κ₁]; linarith
    conv_lhs => rw [hEd_eq]
    rw [Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt _ hd_pos)), zero_add]
  have hEd2_mod : (E / d) % d = ((a / d) % d + (b / d) % d + κ₀) % d := by
    rw [hEd_div]
    conv_lhs => rw [Nat.add_mod, Nat.add_mod (a / d)]
    conv_rhs => rw [Nat.add_mod, Nat.add_mod ((a / d) % d), Nat.mod_mod, Nat.mod_mod]
  have hgcd1 : Nat.gcd a b = Nat.gcd a E := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left a b) (hsum ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left a E) ?_
      have hb_eq : b = E - a := Nat.eq_sub_of_add_eq' hsum
      rw [hb_eq]; exact Nat.dvd_sub (Nat.gcd_dvd_right a E) (Nat.gcd_dvd_left a E)
  have hgcd2 : Nat.gcd a E = Nat.gcd b E := by
    rw [← hgcd1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right a b) (hsum ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left b E)
      have ha_eq : a = E - b := Nat.eq_sub_of_add_eq hsum
      rw [ha_eq]; exact Nat.dvd_sub (Nat.gcd_dvd_right b E) (Nat.gcd_dvd_left b E)
  set va := eDepthExec a q
  set vb := eDepthExec b q
  set vE := eDepthExec E q
  obtain ⟨hqa_dvd, hqa_ndvd⟩ := eDepthExec_spec ha hq.two_le
  obtain ⟨hqb_dvd, hqb_ndvd⟩ := eDepthExec_spec hb hq.two_le
  obtain ⟨hqE_dvd, hqE_ndvd⟩ := eDepthExec_spec hE_pos hq.two_le
  have hdvd_imp_le : ∀ {k : ℕ}, q ^ k ∣ E → k ≤ vE := fun {k} hdk => by
    by_contra hgt
    exact hqE_ndvd ((Nat.pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))).trans hdk)
  refine ⟨hqr_add, hqr_sub, hEd2_div, hEd2_mod, hgcd1, hgcd2, ?_, ?_⟩
  · intro hne
    rw [natMin_eq_min_local]
    rcases lt_trichotomy va vb with hlt | heq | hgt
    · rw [min_eq_left hlt.le]
      have hqb_va1 : q ^ (va + 1) ∣ b := (Nat.pow_dvd_pow q (Nat.succ_le_of_lt hlt)).trans hqb_dvd
      have hqb_va : q ^ va ∣ b := (Nat.pow_dvd_pow q hlt.le).trans hqb_dvd
      have hlo : va ≤ vE := hdvd_imp_le (hsum ▸ dvd_add hqa_dvd hqb_va)
      apply le_antisymm _ hlo
      by_contra hgtE
      have hqE_va1 : q ^ (va + 1) ∣ E := (Nat.pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgtE))).trans hqE_dvd
      have ha_sub : a = E - b := Nat.eq_sub_of_add_eq hsum
      have hd_sub : q ^ (va + 1) ∣ E - b := Nat.dvd_sub hqE_va1 hqb_va1
      rw [← ha_sub] at hd_sub
      exact hqa_ndvd hd_sub
    · exact absurd heq hne
    · rw [min_eq_right hgt.le]
      have hqa_vb1 : q ^ (vb + 1) ∣ a := (Nat.pow_dvd_pow q (Nat.succ_le_of_lt hgt)).trans hqa_dvd
      have hqa_vb : q ^ vb ∣ a := (Nat.pow_dvd_pow q hgt.le).trans hqa_dvd
      have hlo : vb ≤ vE := hdvd_imp_le (hsum ▸ dvd_add hqa_vb hqb_dvd)
      apply le_antisymm _ hlo
      by_contra hgtE
      have hqE_vb1 : q ^ (vb + 1) ∣ E := (Nat.pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgtE))).trans hqE_dvd
      have hb_sub : b = E - a := Nat.eq_sub_of_add_eq' hsum
      have hd_sub : q ^ (vb + 1) ∣ E - a := Nat.dvd_sub hqE_vb1 hqa_vb1
      rw [← hb_sub] at hd_sub
      exact hqb_ndvd hd_sub
  · intro heq
    exact hdvd_imp_le (hsum ▸ dvd_add hqa_dvd (heq ▸ hqb_dvd))

/-- **Universal One-Cell Rational-Mirror Reflection, Prime-Fraction Fan & 2nd-Order `mod p^2` Anchor Phase (`Complementary-Defect OMC` §§7.1–7.7):** -/
theorem oneCell_rational_mirror_and_prime_fan_identities
    {N m k p kp t r : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k ∧ k < m)
    (hp : Nat.Prime p) (hkp : 1 ≤ kp ∧ kp < p) (hr : r < p) :
    rationalMirrorFloorA k m N + rationalMirrorFloorB k m N + oneCellReflectionDefect k m N = N ∧
    m * oneCellReflectionDefect k m N = (k * N) % m + omcDefect (k * N) m ∧
    oneCellReflectionDefect kp p N = (if p ∣ N then 0 else 1) ∧
    (¬ (p ∣ N) → 2 * (∑ j ∈ Finset.Icc 1 (p - 1), omcDefect (j * N) p) = p * (p - 1)) ∧
    2 * (∑ j ∈ Finset.Icc 1 (p - 1), rationalMirrorFloorA j p N) =
      (if p ∣ N then (p - 1) * N else (p - 1) * (N - 1)) ∧
    rationalMirrorFloorA kp p (p * t + r) = kp * t + (kp * r) / p := by
  have _ := hr
  have hm_pos : 0 < m := by linarith
  have h_oneCell : ∀ {d_m u : ℕ}, 2 ≤ d_m → 1 ≤ u → u < d_m → ∀ X : ℕ,
      rationalMirrorFloorA u d_m X + rationalMirrorFloorB u d_m X + oneCellReflectionDefect u d_m X = X := by
    intro d_m u _ _ hum X
    have hd_pos : 0 < d_m := by linarith
    unfold rationalMirrorFloorA rationalMirrorFloorB oneCellReflectionDefect
    set qX := (u * X) / d_m
    set rX := (u * X) % d_m
    have hdm : d_m * qX + rX = u * X := Nat.div_add_mod (u * X) d_m
    have hmk : (d_m - u) * X = d_m * X - u * X := Nat.sub_mul d_m u X
    have huX_le : u * X ≤ d_m * X := Nat.mul_le_mul_right X hum.le
    rcases eq_or_lt_of_le (Nat.zero_le rX) with hz | hpos
    · rw [← hz]; simp only [beq_self_eq_true, ↓reduceIte, add_zero]
      rw [← hz, add_zero] at hdm
      have hq_le : qX ≤ X := le_of_mul_le_mul_left (hdm.trans_le huX_le) hd_pos
      have hsub_m : d_m * X - u * X = (X - qX) * d_m := by
        conv_lhs => rw [← hdm]
        rw [← Nat.mul_sub_left_distrib, mul_comm]
      rw [hmk, hsub_m, Nat.mul_div_cancel _ hd_pos, Nat.add_sub_of_le hq_le]
    · have hne : (rX == 0) = false := beq_eq_false_iff_ne.mpr hpos.ne'
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_lt : rX < d_m := Nat.mod_lt _ hd_pos
      have hq1_le : qX + 1 ≤ X := Nat.succ_le_of_lt (by
        by_contra hge
        have : d_m * X ≤ d_m * qX := Nat.mul_le_mul_left d_m (Nat.le_of_not_lt hge)
        linarith)
      have hsub_m : (d_m - u) * X = (d_m - rX) + (X - qX - 1) * d_m := by
        rw [hmk]; apply Nat.sub_eq_of_eq_add
        have h1 : (X - qX - 1) + (qX + 1) = X := by rw [Nat.sub_sub, Nat.sub_add_cancel hq1_le]
        have h2 : d_m - rX + rX = d_m := Nat.sub_add_cancel hr_lt.le
        nlinarith
      have hrem_lt : d_m - rX < d_m := Nat.sub_lt hd_pos hpos
      rw [hsub_m, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]
      rw [Nat.sub_sub]; have := Nat.sub_add_cancel hq1_le; linarith
  have h_def_bridge : m * oneCellReflectionDefect k m N = (k * N) % m + omcDefect (k * N) m := by
    unfold oneCellReflectionDefect
    rcases omcDefect_cases (N := k * N) (by linarith : 1 ≤ m) with ⟨hz, h0⟩ | ⟨hpos, heq, _⟩
    · rw [hz, h0]; simp
    · rw [beq_eq_false_iff_ne.mpr hpos.ne']; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, heq]
      exact (Nat.add_sub_of_le (Nat.mod_lt _ hm_pos).le).symm
  have h_prime_eps : ∀ {u : ℕ}, 1 ≤ u → u < p → oneCellReflectionDefect u p N = (if p ∣ N then 0 else 1) := by
    intro u hu1 hup
    unfold oneCellReflectionDefect
    have hdvd_iff : (u * N) % p = 0 ↔ p ∣ N := by
      rw [← Nat.dvd_iff_mod_eq_zero]
      refine ⟨fun hd => ?_, fun hd => dvd_mul_of_dvd_right hd u⟩
      rcases hp.dvd_mul.mp hd with hdu | hdN
      · exfalso; have := Nat.le_of_dvd hu1 hdu; linarith
      · exact hdN
    by_cases hpN : p ∣ N
    · rw [ite_eq_left hpN, beq_iff_eq.mpr (hdvd_iff.mpr hpN)]; simp
    · rw [ite_eq_right hpN, beq_eq_false_iff_ne.mpr (mt hdvd_iff.mp hpN)]; simp
  have h_fan_def : ¬ (p ∣ N) → 2 * (∑ j ∈ Finset.Icc 1 (p - 1), omcDefect (j * N) p) = p * (p - 1) := by
    intro hnpN
    have hinj : Set.InjOn (fun j => omcDefect (j * N) p) (↑(Finset.Icc 1 (p - 1))) := by
      intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hj1_lo, hj1_hi⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)
      obtain ⟨hj2_lo, hj2_hi⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)
      have hj1_lt : j₁ < p := lt_of_le_of_lt hj1_hi (Nat.sub_lt hp.pos (by norm_num))
      have hj2_lt : j₂ < p := lt_of_le_of_lt hj2_hi (Nat.sub_lt hp.pos (by norm_num))
      have hd1 : omcDefect (j₁ * N) p = p - (j₁ * N) % p := by
        rcases omcDefect_cases (N := j₁ * N) hp.pos with ⟨hz, _⟩ | ⟨_, h, _⟩
        · exfalso; rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with hdj | hdN
          · exact not_le_of_gt hj1_lt (Nat.le_of_dvd hj1_lo hdj)
          · exact hnpN hdN
        · exact h
      have hd2 : omcDefect (j₂ * N) p = p - (j₂ * N) % p := by
        rcases omcDefect_cases (N := j₂ * N) hp.pos with ⟨hz, _⟩ | ⟨_, h, _⟩
        · exfalso; rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with hdj | hdN
          · exact not_le_of_gt hj2_lt (Nat.le_of_dvd hj2_lo hdj)
          · exact hnpN hdN
        · exact h
      dsimp only at heq
      rw [hd1, hd2] at heq
      have hmod_eq : (j₁ * N) % p = (j₂ * N) % p := by
        have := Nat.sub_add_cancel (Nat.mod_lt (j₁ * N) hp.pos).le
        have := Nat.sub_add_cancel (Nat.mod_lt (j₂ * N) hp.pos).le
        linarith
      rcases le_total j₁ j₂ with hle | hge
      · have hsub_dvd : p ∣ (j₂ - j₁) * N := by
          rw [Nat.sub_mul]
          exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right N hle) hmod_eq
        rcases hp.dvd_mul.mp hsub_dvd with hdj | hdN
        · exact le_antisymm hle (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdj (lt_of_le_of_lt (Nat.sub_le _ _) hj2_lt)))
        · exact absurd hdN hnpN
      · have hsub_dvd : p ∣ (j₁ - j₂) * N := by
          rw [Nat.sub_mul]
          exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right N hge) hmod_eq.symm
        rcases hp.dvd_mul.mp hsub_dvd with hdj | hdN
        · exact le_antisymm (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdj (lt_of_le_of_lt (Nat.sub_le _ _) hj1_lt))) hge
        · exact absurd hdN hnpN
    have hsub_im : (Finset.Icc 1 (p - 1)).image (fun j => omcDefect (j * N) p) ⊆ Finset.Icc 1 (p - 1) := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
      have hlt_p : j < p := lt_of_le_of_lt hjp (Nat.sub_lt hp.pos (by norm_num))
      rcases omcDefect_cases (N := j * N) hp.pos with ⟨hz, _⟩ | ⟨_, _, hd_pos, hd_lt⟩
      · exfalso; rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with hdj | hdN
        · exact not_le_of_gt hlt_p (Nat.le_of_dvd hj1 hdj)
        · exact hnpN hdN
      · exact Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_sub_one_of_lt hd_lt⟩
    have him_eq : (Finset.Icc 1 (p - 1)).image (fun j => omcDefect (j * N) p) = Finset.Icc 1 (p - 1) :=
      Finset.eq_of_subset_of_card_le hsub_im (Finset.card_image_of_injOn hinj).ge
    have hbij : ∑ j ∈ Finset.Icc 1 (p - 1), omcDefect (j * N) p = ∑ y ∈ Finset.Icc 1 (p - 1), y := by
      conv_rhs => rw [← him_eq]
      exact (Finset.sum_image (f := fun y => y) hinj).symm
    rw [hbij]
    have hrange : ∑ y ∈ Finset.Icc 1 (p - 1), y = ∑ y ∈ Finset.range p, y := by
      have heq_s : insert 0 (Finset.Icc 1 (p - 1)) = Finset.range p := by
        ext y; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
        rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy1
        · exact ⟨fun _ => hp.pos, fun _ => Or.inl rfl⟩
        · exact ⟨fun h => h.elim (fun h0 => h0 ▸ hp.pos) (fun ⟨_, hle⟩ => lt_of_le_of_lt hle (Nat.sub_lt hp.pos (by norm_num))),
                 fun hlt => Or.inr ⟨hy1, Nat.le_sub_one_of_lt hlt⟩⟩
      rw [← heq_s, Finset.sum_insert (by simp), zero_add]
    rw [hrange]; exact sum_range_linear p
  have h_fan_floor : 2 * (∑ j ∈ Finset.Icc 1 (p - 1), rationalMirrorFloorA j p N) =
      (if p ∣ N then (p - 1) * N else (p - 1) * (N - 1)) := by
    have hrefl_sum : ∑ j ∈ Finset.Icc 1 (p - 1), rationalMirrorFloorB j p N =
        ∑ j ∈ Finset.Icc 1 (p - 1), rationalMirrorFloorA j p N := by
      unfold rationalMirrorFloorB rationalMirrorFloorA
      refine Finset.sum_bij (fun j _ => p - j)
        (fun j hj => by
          obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
          have hlt : j < p := lt_of_le_of_lt hjp (Nat.sub_lt hp.pos (by norm_num))
          exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, Nat.sub_le_sub_left hj1 p⟩)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have h1 : j₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj₁).2 (Nat.sub_lt hp.pos (by norm_num))
          have h2 : j₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj₂).2 (Nat.sub_lt hp.pos (by norm_num))
          have := Nat.sub_add_cancel h1.le; have := Nat.sub_add_cancel h2.le; linarith)
        (fun y hy => by
          obtain ⟨hy1, hyp⟩ := Finset.mem_Icc.mp hy
          have hlt : y < p := lt_of_le_of_lt hyp (Nat.sub_lt hp.pos (by norm_num))
          exact ⟨p - y, Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, Nat.sub_le_sub_left hy1 p⟩, Nat.sub_sub_self hlt.le⟩)
        (fun _ _ => rfl)
    have hsum_cells : ∑ j ∈ Finset.Icc 1 (p - 1),
        (rationalMirrorFloorA j p N + rationalMirrorFloorB j p N + oneCellReflectionDefect j p N) =
        ∑ _j ∈ Finset.Icc 1 (p - 1), N := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
      exact h_oneCell hp.two_le hj1 (lt_of_le_of_lt hjp (Nat.sub_lt hp.pos (by norm_num))) N
    have hsum_eps : ∑ j ∈ Finset.Icc 1 (p - 1), oneCellReflectionDefect j p N =
        (p - 1) * (if p ∣ N then 0 else 1) := by
      trans (∑ _j ∈ Finset.Icc 1 (p - 1), (if p ∣ N then 0 else 1))
      · refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
        exact h_prime_eps hj1 (lt_of_le_of_lt hjp (Nat.sub_lt hp.pos (by norm_num)))
      · rw [Finset.sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 from rfl, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl_sum, hsum_eps,
      Finset.sum_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 from rfl, smul_eq_mul] at hsum_cells
    by_cases hpN : p ∣ N
    · rw [ite_eq_left hpN] at hsum_cells ⊢; linarith
    · rw [ite_eq_right hpN] at hsum_cells ⊢
      rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
      · exfalso; exact hpN (dvd_zero p)
      · rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.eq_sub_of_add_eq (by linarith)
  have h_anchor2 : rationalMirrorFloorA kp p (p * t + r) = kp * t + (kp * r) / p := by
    unfold rationalMirrorFloorA
    have hexp : kp * (p * t + r) = kp * r + (kp * t) * p := by ring
    rw [hexp, Nat.add_mul_div_right _ _ hp.pos, add_comm]
  exact ⟨h_oneCell hm hk.1 hk.2 N, h_def_bridge, h_prime_eps hkp.1 hkp.2, h_fan_def, h_fan_floor, h_anchor2⟩

/-- **Midpoint Borrow/Carry Conservation, Equal-Depth `p`-adic Valuation Promotion, Carry Cocycle & Target-Divisor Law:** -/
theorem midpoint_carry_conservation_equalDepth_valuation_and_cocycle
    {M R d L U E x y z p q_p r_p : ℕ}
    (hd1 : 1 ≤ d) (hRM : R ≤ M) (hL1 : 1 ≤ L) (hU1 : 1 ≤ U) (hsum : L + U = E)
    (hp : Nat.Prime p) (hqp : Nat.Prime q_p) (hrp : Nat.Prime r_p) :
    let b_d := midpointLowerBorrow M R d
    let c_d := midpointUpperCarry M R d
    let a_v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E p
    ((M - R) / d : ℤ) + ((M + R) / d : ℤ) = 2 * (M / d : ℤ) + c_d - b_d ∧
    ((M - R) % d : ℤ) + ((M + R) % d : ℤ) = 2 * (M % d : ℤ) + (d : ℤ) * (b_d - c_d) ∧
    (d : ℤ) * (c_d - b_d) + (((M - R) % d : ℤ) + ((M + R) % d : ℤ) - 2 * (M % d : ℤ)) = 0 ∧
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec L p = a_v →
      L / (p ^ a_v) < E / (p ^ a_v) ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec U p =
        a_v + Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (E / (p ^ a_v) - L / (p ^ a_v)) p) ∧
    qrAddCarry d x y + qrAddCarry d ((x + y) % d) z =
      qrAddCarry d y z + qrAddCarry d x ((y + z) % d) ∧
    (p ∣ (p + q_p * r_p) ↔ (p = q_p ∨ p = r_p)) := by
  dsimp only
  set qM := M / d; set rM := M % d
  set qR := R / d; set rR := R % d
  have hM_dm : d * qM + rM = M := Nat.div_add_mod M d
  have hR_dm : d * qR + rR = R := Nat.div_add_mod R d
  have hrM_lt : rM < d := Nat.mod_lt M hd1
  have hrR_lt : rR < d := Nat.mod_lt R hd1
  -- Lower midpoint (M - R) quotient and remainder in ℤ:
  have h_low : (((M - R : ℕ) / d : ℕ) : ℤ) = (qM : ℤ) - (qR : ℤ) - midpointLowerBorrow M R d ∧
      (((M - R : ℕ) % d : ℕ) : ℤ) = (rM : ℤ) - (rR : ℤ) + (d : ℤ) * midpointLowerBorrow M R d := by
    unfold midpointLowerBorrow
    change _ = _ - _ - (if rM < rR then 1 else 0) ∧ _ = _ - _ + _ * (if rM < rR then 1 else 0)
    by_cases hlt : rM < rR
    · rw [ite_eq_left hlt]
      have hq_lt : qR < qM := by
        by_contra hge
        have : d * qM ≤ d * qR := Nat.mul_le_mul_left d (Nat.le_of_not_lt hge)
        linarith
      have hq1_le : qR + 1 ≤ qM := Nat.succ_le_of_lt hq_lt
      have hrR_le_add : rR ≤ rM + d := Nat.le_add_left_of_le hrR_lt.le
      have hsub_eq : M - R = (rM + d - rR) + (qM - qR - 1) * d := by
        apply Nat.sub_eq_of_eq_add
        have h1 : (qM - qR - 1) + (qR + 1) = qM := by rw [Nat.sub_sub, Nat.sub_add_cancel hq1_le]
        have h2 : rM + d - rR + rR = rM + d := Nat.sub_add_cancel hrR_le_add
        nlinarith
      have hrem_lt : rM + d - rR < d := Nat.sub_lt_left_of_lt_add hrR_le_add (by linarith)
      have hdiv : (M - R) / d = qM - qR - 1 := by
        rw [hsub_eq, Nat.add_mul_div_right _ _ hd1, Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]
      have hmod : (M - R) % d = rM + d - rR := by
        rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv, hmod, Nat.sub_sub, Nat.cast_sub hq1_le, Nat.cast_sub hrR_le_add]
      push_cast; exact ⟨by ring, by ring⟩
    · rw [ite_eq_right hlt]
      have hle : rR ≤ rM := Nat.le_of_not_lt hlt
      have hq_le : qR ≤ qM := by
        by_contra hgt
        have hmul : d * (qM + 1) ≤ d * qR := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
        have hexp : d * (qM + 1) = d * qM + d := by ring
        linarith
      have hsub_eq : M - R = (rM - rR) + (qM - qR) * d := by
        apply Nat.sub_eq_of_eq_add
        have h1 := Nat.sub_add_cancel hq_le
        have h2 := Nat.sub_add_cancel hle
        nlinarith
      have hrem_lt : rM - rR < d := lt_of_le_of_lt (Nat.sub_le _ _) hrM_lt
      have hdiv : (M - R) / d = qM - qR := by
        rw [hsub_eq, Nat.add_mul_div_right _ _ hd1, Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]
      have hmod : (M - R) % d = rM - rR := by
        rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv, hmod, Nat.cast_sub hq_le, Nat.cast_sub hle]
      exact ⟨by ring, by ring⟩
  -- Upper midpoint (M + R) quotient and remainder in ℤ:
  have h_high : (((M + R : ℕ) / d : ℕ) : ℤ) = (qM : ℤ) + (qR : ℤ) + midpointUpperCarry M R d ∧
      (((M + R : ℕ) % d : ℕ) : ℤ) = (rM : ℤ) + (rR : ℤ) - (d : ℤ) * midpointUpperCarry M R d := by
    unfold midpointUpperCarry
    change _ = _ + _ + (if d ≤ rM + rR then 1 else 0) ∧ _ = _ + _ - _ * (if d ≤ rM + rR then 1 else 0)
    by_cases hge : d ≤ rM + rR
    · rw [ite_eq_left hge]
      have hrem_lt : rM + rR - d < d := Nat.sub_lt_left_of_lt_add hge (by linarith)
      have hadd_eq : M + R = (rM + rR - d) + (qM + qR + 1) * d := by
        have := Nat.sub_add_cancel hge; nlinarith
      have hdiv : (M + R) / d = qM + qR + 1 := by
        rw [hadd_eq, Nat.add_mul_div_right _ _ hd1, Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]
      have hmod : (M + R) % d = rM + rR - d := by
        rw [hadd_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv, hmod, Nat.cast_sub hge]; push_cast; exact ⟨by ring, by ring⟩
    · rw [ite_eq_right hge]
      have hlt : rM + rR < d := Nat.lt_of_not_ge hge
      have hadd_eq : M + R = (rM + rR) + (qM + qR) * d := by nlinarith
      have hdiv : (M + R) / d = qM + qR := by
        rw [hadd_eq, Nat.add_mul_div_right _ _ hd1, Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]
      have hmod : (M + R) % d = rM + rR := by
        rw [hadd_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]; push_cast; exact ⟨by ring, by ring⟩
  have h_eq_depth : eDepthExec L p = eDepthExec E p →
      L / (p ^ eDepthExec E p) < E / (p ^ eDepthExec E p) ∧
      eDepthExec U p = eDepthExec E p + eDepthExec (E / (p ^ eDepthExec E p) - L / (p ^ eDepthExec E p)) p := by
    intro hLa
    set a_v := eDepthExec E p
    have hE1 : 1 ≤ E := by linarith
    have hp_pow_pos : 0 < p ^ a_v := pow_pos hp.pos a_v
    obtain ⟨hdE, _⟩ := eDepthExec_spec hE1 hp.two_le
    obtain ⟨hdL_raw, _⟩ := eDepthExec_spec hL1 hp.two_le
    have hdL : p ^ a_v ∣ L := hLa ▸ hdL_raw
    have hL_mul : p ^ a_v * (L / p ^ a_v) = L := Nat.mul_div_cancel' hdL
    have hE_mul : p ^ a_v * (E / p ^ a_v) = E := Nat.mul_div_cancel' hdE
    have hlt_LE : L < E := by linarith
    have hlt_div : L / p ^ a_v < E / p ^ a_v := by
      by_contra hge
      have := Nat.mul_le_mul_left (p ^ a_v) (Nat.le_of_not_lt hge)
      linarith
    have hU_eq : U = p ^ a_v * (E / p ^ a_v - L / p ^ a_v) := by
      have hsub : U = E - L := Nat.eq_sub_of_add_eq' hsum
      conv_lhs => rw [hsub, ← hE_mul, ← hL_mul]
      exact (Nat.mul_sub_left_distrib _ _ _).symm
    have hdiff_pos : 1 ≤ E / p ^ a_v - L / p ^ a_v := Nat.sub_pos_of_lt hlt_div
    have hpow_depth : eDepthExec (p ^ a_v) p = a_v := eDepthExec_pow_self hp a_v
    refine ⟨hlt_div, ?_⟩
    rw [hU_eq, eDepthExec_mul hp_pow_pos hdiff_pos hp, hpow_depth]
  have h_cocycle : qrAddCarry d x y + qrAddCarry d ((x + y) % d) z =
      qrAddCarry d y z + qrAddCarry d x ((y + z) % d) := by
    unfold qrAddCarry
    set rx := x % d; set ry := y % d; set rz := z % d
    have hxy_mod : (x + y) % d % d = (rx + ry) % d := by rw [Nat.mod_mod, Nat.add_mod]
    have hyz_mod : (y + z) % d % d = (ry + rz) % d := by rw [Nat.mod_mod, Nat.add_mod]
    rw [hxy_mod, hyz_mod]
    have h1 : (rx + ry + rz) / d = (rx + ry) / d + ((rx + ry) % d + rz) / d := by
      have hdm := Nat.div_add_mod (rx + ry) d
      have hexp : rx + ry + rz = ((rx + ry) % d + rz) + ((rx + ry) / d) * d := by linarith
      rw [hexp, Nat.add_mul_div_right _ _ hd1, add_comm]
    have h2 : (rx + ry + rz) / d = (ry + rz) / d + (rx + (ry + rz) % d) / d := by
      have hdm := Nat.div_add_mod (ry + rz) d
      have hexp : rx + ry + rz = (rx + (ry + rz) % d) + ((ry + rz) / d) * d := by linarith
      rw [hexp, Nat.add_mul_div_right _ _ hd1, add_comm]
    exact h1.symm.trans h2
  have h_p_dvd : p ∣ (p + q_p * r_p) ↔ (p = q_p ∨ p = r_p) := by
    rw [Nat.dvd_add_right (dvd_refl p), hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp hqp, Nat.prime_dvd_prime_iff_eq hp hrp]
  have hZ_sub_div : ((M : ℤ) - (R : ℤ)) / (d : ℤ) = (((M - R : ℕ) / d : ℕ) : ℤ) := by
    rw [← Nat.cast_sub hRM, ← Int.natCast_ediv]
  have hZ_add_div : ((M : ℤ) + (R : ℤ)) / (d : ℤ) = (((M + R : ℕ) / d : ℕ) : ℤ) := by
    rw [← Nat.cast_add, ← Int.natCast_ediv]
  have hZ_M_div : (M : ℤ) / (d : ℤ) = (qM : ℤ) := (Int.natCast_ediv M d).symm
  have hZ_sub_mod : ((M : ℤ) - (R : ℤ)) % (d : ℤ) = (((M - R : ℕ) % d : ℕ) : ℤ) := by
    rw [← Nat.cast_sub hRM, ← Int.natCast_emod]
  have hZ_add_mod : ((M : ℤ) + (R : ℤ)) % (d : ℤ) = (((M + R : ℕ) % d : ℕ) : ℤ) := by
    rw [← Nat.cast_add, ← Int.natCast_emod]
  have hZ_M_mod : (M : ℤ) % (d : ℤ) = (rM : ℤ) := (Int.natCast_emod M d).symm
  refine ⟨?_, ?_, ?_, h_eq_depth, h_cocycle, h_p_dvd⟩
  · rw [hZ_sub_div, hZ_add_div, hZ_M_div]; linarith [h_low.1, h_high.1]
  · rw [hZ_sub_mod, hZ_add_mod, hZ_M_mod]; linarith [h_low.2, h_high.2]
  · rw [hZ_sub_mod, hZ_add_mod, hZ_M_mod]; linarith [h_low.2, h_high.2]

end

end ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules
