module

public import Topologies.PureBaseN
public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.GeometricTopologies

@[expose] public section

/-- **Prime-Free V4 `SquaresProcession` (`Procession of Squares`, `#2` in 5UP Registry):**
    Selects the factor pair `(A(n), B(n)) = (squareYV4 n, squareZV4 n)` closest to the `√n` boundary
    using `insert 1 (detectionZeroSupport n)` (zero prime list required!). -/
def squareDivisorSet (n : ℕ) : Finset ℕ :=
  insert 1 (Domains.PvenDomains.detectionZeroSupport n)

def squareYV4 (n : ℕ) : ℕ :=
  if n == 0 then 0
  else (squareDivisorSet n).max' (Finset.insert_nonempty 1 _)

def squareZV4 (n : ℕ) : ℕ := if n == 0 then 0 else n / squareYV4 n

def squaresProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, squareYV4 n, squareZV4 n)

/-- Derived Procession-of-Squares balance coordinates `S_gap = B - A` and `S_ratio = B / A ∈ ℚ` (`2026-10-05` §10). -/
def squareGap (n : ℕ) : ℕ := squareZV4 n - squareYV4 n
def squareRatioQ (n : ℕ) : ℚ := (squareZV4 n : ℚ) / (squareYV4 n : ℚ)

/-- Square-shell coordinates `k = ⌊√n⌋`, shell `[k^2, (k + 1)^2)` of width `2k + 1`, and offset `s(n) = n - k^2` (`2026-10-05` §11). -/
def squareShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (k * k) ((k + 1) * (k + 1))
def squareShellOffset (n : ℕ) : ℕ :=
  let k := Domains.NaturalNumbers.isqrtExec n
  n - k * k

def cubeShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (k ^ 3) ((k + 1) ^ 3)

structure HyperbolaDivisorPair (n : ℕ) where
  d : ℕ
  u : ℕ
  h_prod : d * u = n
  h_le : d ≤ u

theorem lt_of_mul_self_lt_mul_self {a b : ℕ} (h : a * a < b * b) : a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_gt hge
  have hmul : b * b ≤ a * a := Nat.mul_le_mul hle hle
  exact (Nat.not_lt_of_ge hmul) h

private theorem le_isqrtExec_of_sq_le_geom {d n : ℕ} (h : d * d ≤ n) :
    d ≤ Domains.NaturalNumbers.isqrtExec n := by
  have hhi := (Domains.NaturalNumbers.isqrtExec_spec n).2
  by_contra hgt
  have hle : Domains.NaturalNumbers.isqrtExec n + 1 ≤ d :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hsq := Nat.mul_le_mul hle hle
  exact (Nat.not_lt_of_ge (hsq.trans h)) hhi

/-- `C06`: `squareYV4 n` divides `n`, is `≤ ⌊√n⌋`, and is maximal among all divisors `≤ ⌊√n⌋`. -/
theorem c06_squareYV4_greatest_le_sqrt {n : ℕ} (hn : 2 ≤ n) :
    squareYV4 n ∣ n ∧
    squareYV4 n ≤ Domains.NaturalNumbers.isqrtExec n ∧
    squareYV4 n ≤ squareZV4 n ∧
    squareYV4 n * squareZV4 n = n ∧
    (∀ d : ℕ, 1 ≤ d → d ∣ n → d ≤ Domains.NaturalNumbers.isqrtExec n → d ≤ squareYV4 n) := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
  have hy_eq : squareYV4 n = (squareDivisorSet n).max' (Finset.insert_nonempty 1 _) := by
    unfold squareYV4
    rw [hn0]
    rfl
  have hz_eq : squareZV4 n = n / squareYV4 n := by
    unfold squareZV4
    rw [hn0]
    rfl
  have hmem : squareYV4 n ∈ squareDivisorSet n := by
    rw [hy_eq]
    exact Finset.max'_mem _ _
  have hdvd_and_le : squareYV4 n ∣ n ∧ squareYV4 n ≤ Domains.NaturalNumbers.isqrtExec n := by
    unfold squareDivisorSet at hmem
    rcases Finset.mem_insert.mp hmem with h1 | hdet
    · rw [h1]
      exact ⟨one_dvd n, le_isqrtExec_of_sq_le_geom (by linarith)⟩
    · obtain ⟨_, hle, hdvd⟩ := Domains.PvenDomains.mem_detectionZeroSupport_iff.mp hdet
      exact ⟨hdvd, hle⟩
  obtain ⟨hdvd, hle_sqrt⟩ := hdvd_and_le
  have hprod : squareYV4 n * squareZV4 n = n := by
    rw [hz_eq]
    exact Nat.mul_div_cancel' hdvd
  have hy_pos : 1 ≤ squareYV4 n := by
    rw [hy_eq]
    exact Finset.le_max' _ 1 (Finset.mem_insert_self 1 _)
  have hy_le_z : squareYV4 n ≤ squareZV4 n := by
    have hsq_le : squareYV4 n * squareYV4 n ≤ squareYV4 n * squareZV4 n := by
      calc
        squareYV4 n * squareYV4 n
            ≤ Domains.NaturalNumbers.isqrtExec n * Domains.NaturalNumbers.isqrtExec n :=
              Nat.mul_le_mul hle_sqrt hle_sqrt
        _ ≤ n := (Domains.NaturalNumbers.isqrtExec_spec n).1
        _ = squareYV4 n * squareZV4 n := hprod.symm
    exact le_of_mul_le_mul_left hsq_le (by linarith)
  refine ⟨hdvd, hle_sqrt, hy_le_z, hprod, ?_⟩
  intro d hd1 hd_dvd hd_sqrt
  rw [hy_eq]
  apply Finset.le_max'
  unfold squareDivisorSet
  rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
  · exact Finset.mem_insert_self 1 _
  · exact Finset.mem_insert_of_mem
      (Domains.PvenDomains.mem_detectionZeroSupport_iff.mpr ⟨hd_gt1, hd_sqrt, hd_dvd⟩)

/-- `C07`: Procession of Squares hits the diagonal `Y_□ = Z_□` (`squareGap = 0`) iff `n = t^2` (`t ≥ 2`),
    and hits a prime diagonal iff `n = p^2` (distinguishing `36 ↦ (36,6,6)` vs. Unit `(36,2,18)`). -/
theorem c07_square_diagonal_iff_square {n : ℕ} (hn : 2 ≤ n) :
    (squareYV4 n = squareZV4 n ↔ ∃ t : ℕ, 2 ≤ t ∧ n = t ^ 2) ∧
    ((squareYV4 n = squareZV4 n ∧ Nat.Prime (squareYV4 n)) ↔
      ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2) := by
  have h1 : squareYV4 n = squareZV4 n ↔ ∃ t : ℕ, 2 ≤ t ∧ n = t ^ 2 := by
    constructor
    · intro hdiag
      obtain ⟨hdvd, _, _, hprod, _⟩ := c06_squareYV4_greatest_le_sqrt hn
      rw [← hdiag] at hprod
      refine ⟨squareYV4 n, ?_, by rw [sq, hprod]⟩
      by_contra hlt2
      have hle1 : squareYV4 n ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt2)
      have hy_le : squareYV4 n * squareYV4 n ≤ 1 := Nat.mul_le_mul hle1 hle1
      linarith
    · rintro ⟨t, ht2, rfl⟩
      have ht_sq2 : 2 ≤ t ^ 2 := by
        calc
          2 ≤ 2 * 2 := by norm_num
          _ ≤ t * t := Nat.mul_le_mul ht2 ht2
          _ = t ^ 2 := (sq t).symm
      obtain ⟨_, hle_sqrt, _, hprod, hmax⟩ := c06_squareYV4_greatest_le_sqrt ht_sq2
      have hisqrt : Domains.NaturalNumbers.isqrtExec (t ^ 2) = t := by
        obtain ⟨hlo, _⟩ := Domains.NaturalNumbers.isqrtExec_spec (t ^ 2)
        apply le_antisymm
        · by_contra hgt
          have hle : t + 1 ≤ Domains.NaturalNumbers.isqrtExec (t ^ 2) :=
            Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          have hmul := (Nat.mul_le_mul hle hle).trans hlo
          have hexp : (t + 1) * (t + 1) = t ^ 2 + 2 * t + 1 := by ring
          rw [hexp] at hmul
          linarith
        · exact le_isqrtExec_of_sq_le_geom (by rw [sq])
      have ht_le_y : t ≤ squareYV4 (t ^ 2) :=
        hmax t (by linarith) ⟨t, by ring⟩ (by rw [hisqrt])
      have hy_eq_t : squareYV4 (t ^ 2) = t :=
        le_antisymm (hle_sqrt.trans (le_of_eq hisqrt)) ht_le_y
      rw [hy_eq_t] at hprod ⊢
      exact (Nat.eq_of_mul_eq_mul_left (by linarith : 0 < t) (hprod.trans (sq t))).symm
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨hdiag, hp⟩
    obtain ⟨_, _, _, hprod, _⟩ := c06_squareYV4_greatest_le_sqrt hn
    rw [← hdiag] at hprod
    exact ⟨squareYV4 n, hp, by rw [sq, hprod]⟩
  · rintro ⟨p, hp, rfl⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hdiag : squareYV4 (p ^ 2) = squareZV4 (p ^ 2) := h1.mpr ⟨p, hp2, rfl⟩
    have hp_sq2 : 2 ≤ p ^ 2 := by
      calc
        2 ≤ 2 * 2 := by norm_num
        _ ≤ p * p := Nat.mul_le_mul hp2 hp2
        _ = p ^ 2 := (sq p).symm
    obtain ⟨_, _, _, hprod, _⟩ := c06_squareYV4_greatest_le_sqrt hp_sq2
    rw [← hdiag] at hprod
    have hy_eq_p : squareYV4 (p ^ 2) = p := by
      apply le_antisymm
      · by_contra hgt
        have hlt_sq := lt_of_mul_self_lt_mul_self
          (by
            have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
            have hmul := Nat.mul_le_mul hle hle
            rw [hprod, sq] at hmul
            have hexp : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
            rw [hexp] at hmul
            linarith : p * p < p * p)
        exact lt_irrefl p hlt_sq
      · by_contra hlt
        have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
        have hmul := Nat.mul_le_mul hle hle
        have hy_sq : squareYV4 (p ^ 2) * squareYV4 (p ^ 2) = p * p := hprod.trans (sq p)
        have hexp : (squareYV4 (p ^ 2) + 1) * (squareYV4 (p ^ 2) + 1) =
            squareYV4 (p ^ 2) * squareYV4 (p ^ 2) + 2 * squareYV4 (p ^ 2) + 1 := by ring
        rw [hexp, hy_sq] at hmul
        linarith
    refine ⟨hdiag, ?_⟩
    rw [hy_eq_p]
    exact hp

/-- `T9`: Exact Prime-Power Procession-of-Squares Ladder (`2026-10-05` §10.1 & §20):
    `A(p^k) = p^{⌊k/2⌋}` and `B(p^k) = p^{⌈k/2⌉} = p^{(k + 1)/2}`. -/
theorem t9_primePower_squaresProcession_ladder {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    squareYV4 (p ^ k) = p ^ (k / 2) ∧ squareZV4 (p ^ k) = p ^ ((k + 1) / 2) := by
  have hpk2 : 2 ≤ p ^ k := by
    calc
      2 ≤ p ^ 1 := by simp [hp.two_le]
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  obtain ⟨hdvd, hle_sqrt, _, hprod, hmax⟩ := c06_squareYV4_greatest_le_sqrt hpk2
  have h2_le : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hpk_sq : p ^ (k / 2) * p ^ (k / 2) ≤ p ^ k := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right hp.pos h2_le
  have hlo : p ^ (k / 2) ≤ squareYV4 (p ^ k) :=
    hmax (p ^ (k / 2)) (pow_pos hp.pos _) (pow_dvd_pow p (by linarith))
      (le_isqrtExec_of_sq_le_geom hpk_sq)
  obtain ⟨i, _, hy_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hy_sq_le : squareYV4 (p ^ k) * squareYV4 (p ^ k) ≤ p ^ k :=
    (Nat.mul_le_mul hle_sqrt hle_sqrt).trans (Domains.NaturalNumbers.isqrtExec_spec (p ^ k)).1
  rw [hy_eq, ← pow_add, ← two_mul] at hy_sq_le
  have h2i_le : 2 * i ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp hy_sq_le
  have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hrem_le : k % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))
  have hi_div : i ≤ k / 2 := by
    by_contra hgt
    have hge : k / 2 + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    linarith
  have hhi : squareYV4 (p ^ k) ≤ p ^ (k / 2) := by
    rw [hy_eq]
    exact Nat.pow_le_pow_right hp.pos hi_div
  have hy : squareYV4 (p ^ k) = p ^ (k / 2) := le_antisymm hhi hlo
  have hsum_halves : k / 2 + (k + 1) / 2 = k := by
    rcases eq_or_lt_of_le (Nat.zero_le (k % 2)) with hr0 | hr_pos
    · have hk_eq : k = (k / 2) * 2 := by linarith
      have hdiv2 : (k + 1) / 2 = k / 2 := by
        rw [hk_eq, Nat.add_comm, Nat.add_mul_div_right 1 (k / 2) (by norm_num)]
        norm_num
      linarith
    · have hr1 : k % 2 = 1 := le_antisymm hrem_le (Nat.succ_le_of_lt hr_pos)
      have hk1_eq : k + 1 = (k / 2 + 1) * 2 := by linarith
      have hdiv2 : (k + 1) / 2 = k / 2 + 1 := by
        rw [hk1_eq, Nat.mul_div_cancel _ (by norm_num)]
      linarith
  have hz : squareZV4 (p ^ k) = p ^ ((k + 1) / 2) := by
    rw [hy] at hprod
    have hpow_split : p ^ k = p ^ (k / 2) * p ^ ((k + 1) / 2) := by
      rw [← pow_add, hsum_halves]
    conv_rhs at hprod => rw [hpow_split]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hprod
  exact ⟨hy, hz⟩

theorem squareShell_card_and_offset {k n : ℕ} :
    (squareShellFinset k).card = 2 * k + 1 ∧
    (n ∈ squareShellFinset k ↔ Domains.NaturalNumbers.isqrtExec n = k) ∧
    squareShellOffset n < 2 * Domains.NaturalNumbers.isqrtExec n + 1 := by
  unfold squareShellFinset squareShellOffset
  have hcard : (Finset.Ico (k * k) ((k + 1) * (k + 1))).card = 2 * k + 1 := by
    rw [Nat.card_Ico]
    have hstep : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    rw [hstep, Nat.add_sub_cancel_left]
  obtain ⟨hlo, hhi⟩ := Domains.NaturalNumbers.isqrtExec_spec n
  refine ⟨hcard, ?_, ?_⟩
  · simp only [Finset.mem_Ico]
    constructor
    · rintro ⟨hk_lo, hk_hi⟩
      apply le_antisymm
      · by_contra hgt
        have hle : k + 1 ≤ Domains.NaturalNumbers.isqrtExec n :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hmul := Nat.mul_le_mul hle hle
        exact (Nat.not_lt_of_ge (hmul.trans hlo)) hk_hi
      · exact le_isqrtExec_of_sq_le_geom hk_lo
    · rintro rfl
      exact ⟨hlo, hhi⟩
  · have hexp :
        (Domains.NaturalNumbers.isqrtExec n + 1) * (Domains.NaturalNumbers.isqrtExec n + 1) =
          Domains.NaturalNumbers.isqrtExec n * Domains.NaturalNumbers.isqrtExec n +
            (2 * Domains.NaturalNumbers.isqrtExec n + 1) := by ring
    exact Nat.sub_lt_left_of_lt_add hlo (hexp ▸ hhi)

theorem composite_minFac_le_isqrtExec {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    n.minFac * n.minFac ≤ n ∧ n.minFac ≤ Domains.NaturalNumbers.isqrtExec n := by
  obtain ⟨hy_eq, _, _⟩ := Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  have hne : (Domains.PvenDomains.detectionZeroSupport n).Nonempty :=
    (Domains.PvenDomains.c01_detectionZeroSupport_nonempty_iff_composite hn).mpr hnp
  have hn_not1 : ¬ n ≤ 1 := by linarith
  have hy_min : Domains.PvenDomains.unitYV4 n =
      (Domains.PvenDomains.detectionZeroSupport n).min' hne := by
    unfold Domains.PvenDomains.unitYV4
    simp only [hn_not1, hne, ↓reduceIte, ↓reduceDIte]
  have hmem := Finset.min'_mem (Domains.PvenDomains.detectionZeroSupport n) hne
  obtain ⟨_, hle_sqrt, _⟩ := Domains.PvenDomains.mem_detectionZeroSupport_iff.mp hmem
  have hmin_le : n.minFac ≤ Domains.NaturalNumbers.isqrtExec n := by
    rwa [← hy_eq, hy_min]
  exact ⟨(Nat.mul_le_mul hmin_le hmin_le).trans (Domains.NaturalNumbers.isqrtExec_spec n).1,
    hmin_le⟩

end

end ExactFlickerTheorem.Topologies.GeometricTopologies
