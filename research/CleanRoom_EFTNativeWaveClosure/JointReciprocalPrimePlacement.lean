module

public import ReciprocalSelectivePivot
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_remainder_eq)

/-- Above the cubic wall a nonempty short arm has one or two labels. -/
theorem backfill_short_arm_rank {S : Finset ℕ} {N r : ℕ}
    (hS : S.Nonempty) (hr : 1 ≤ r) (hw : N < r ^ 3)
    (hhead : ∀ p ∈ S, r ≤ p) (hcut : (∏ p ∈ S, p) ≤ N) :
    S.card = 1 ∨ S.card = 2 := by
  have hpow : r ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hhead
  have hsmall : S.card < 3 := by
    by_contra! h
    exact (not_le_of_gt hw) (((Nat.pow_le_pow_right hr h).trans hpow).trans hcut)
  have hlarge := Finset.one_le_card.mpr hS
  interval_cases S.card <;> simp

/-- The complementary products determine the signed quintet coefficient
from the four smaller labels. The largest label remains on its original slot. -/
theorem joint_quintet_four_source_flags {N q r a b p x : ℕ}
    (hrs : r ≤ a) (hab : a ≤ b) (hbp : b ≤ p)
    (hx : x = q * r * a * b * p) (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    let flag (P : Prop) [Decidable P] : ℤ := if P then 1 else 0
    flag (r * p ≤ N ∧ a * b ≤ N) +
      flag (r * b ≤ N ∧ a * p ≤ N) +
      flag (r * a ≤ N ∧ b * p ≤ N) - flag (N < q * p) =
    flag (N < q * a * b ∧ a * b ≤ N) +
      flag (N < q * r * b) +
      flag (N < q * r * a) - flag (r * a * b ≤ N) := by
  dsimp only
  have hqp : x = (q * p) * (r * a * b) := by rw [hx]; ring
  have hrp : x = (q * a * b) * (r * p) := by rw [hx]; ring
  have hap : x = (q * r * b) * (a * p) := by rw [hx]; ring
  have hbp' : x = (q * r * a) * (b * p) := by rw [hx]; ring
  have h1 := square_shell_cofactor_gate (hqp ▸ hlo) (hqp ▸ hhi)
  have h2 := square_shell_cofactor_gate (hrp ▸ hlo) (hrp ▸ hhi)
  have h3 := square_shell_cofactor_gate (hap ▸ hlo) (hap ▸ hhi)
  have h4 := square_shell_cofactor_gate (hbp' ▸ hlo) (hbp' ▸ hhi)
  have h3' : (r * b ≤ N ∧ a * p ≤ N) ↔ a * p ≤ N :=
    ⟨And.right, fun h => ⟨(Nat.mul_le_mul hrs hbp).trans h, h⟩⟩
  have h4' : (r * a ≤ N ∧ b * p ≤ N) ↔ b * p ≤ N :=
    ⟨And.right, fun h => ⟨(Nat.mul_le_mul (hrs.trans hab) (hab.trans hbp)).trans h, h⟩⟩
  simp only [h3', h4']
  simp only [h1, h2, h3, h4]

/-- Each paired quintet has the greatest label below the corresponding
second-source hyperbola. Its other four labels already exceed that modulus. -/
theorem positive_quintet_outer_product {N q r a b p x : ℕ}
    (hrb : r ≤ b) (hra : r ≤ a)
    (hx : x = q * r * a * b * p) (hlo : N * N < x)
    (hpair : r * p ≤ N ∨ a * p ≤ N ∨ b * p ≤ N) :
    r * p ≤ N ∧ N * r < q * r * a * b := by
  have hshort : r * p ≤ N := by
    rcases hpair with h | h | h
    · exact h
    · exact (Nat.mul_le_mul_right p hra).trans h
    · exact (Nat.mul_le_mul_right p hrb).trans h
  refine ⟨hshort, ?_⟩
  by_contra! h
  have hcap := calc
    q * r * a * b * p ≤ N * r * p := Nat.mul_le_mul_right p h
    _ = N * (r * p) := by ring
    _ ≤ N * N := Nat.mul_le_mul_left _ hshort
  exact (not_le_of_gt hlo) (hx ▸ hcap)

/-- On the negative branch the three larger known labels form the largest
short axis among divisors of the known four-label product. -/
theorem negative_quintet_largest_short_axis {N q B p x P : ℕ}
    (hq : 0 < q) (hB : 0 < B) (hp : p ≤ N) (hP : P ≤ N)
    (hx : x = (q * B) * p) (hlo : N * N < x) (hdvd : P ∣ q * B)
    (hleast : ∀ d : ℕ, d.Prime → d ∣ q * B → q ≤ d) :
    P ≤ B := by
  have hbig : N < q * B := by
    by_contra! h
    exact (not_le_of_gt hlo) (hx ▸ Nat.mul_le_mul h hp)
  obtain ⟨c, hc⟩ := hdvd
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hc
    exact (ne_of_gt (Nat.mul_pos hq hB)) hc
  have hcne : c ≠ 1 := fun h => by
    rw [h, mul_one] at hc
    exact (not_le_of_gt hbig) (hc.symm ▸ hP)
  have hcdiv : c ∣ q * B := ⟨P, hc.trans (Nat.mul_comm P c)⟩
  have hqc : q ≤ c :=
    (hleast c.minFac (Nat.minFac_prime hcne) ((Nat.minFac_dvd c).trans hcdiv)).trans
      (Nat.le_of_dvd hcpos (Nat.minFac_dvd c))
  have hmul : q * P ≤ q * B := by
    rw [hc, Nat.mul_comm q P]
    exact Nat.mul_le_mul_left _ hqc
  exact Nat.le_of_mul_le_mul_left hmul hq

/-- Each small divisor of the final factor lifts the same prime-side
address. The residual quotient is the remaining complementary factor. -/
theorem negative_quintet_type_one_lift {W t slot q B d u x Y : ℕ}
    (hd : 0 < d) (hK : 0 < q * B)
    (hw : x = W * t + slot) (hx : x = (q * B * d) * u) (hpos : 0 < x) :
    bPulse (q * B * d) (W * t) slot = 1 ∧
      x / (q * B * d) = u ∧ x % (q * B * d) = 0 ∧
      Y % (q * B * d) = Y % (q * B) + (q * B) * ((Y / (q * B)) % d) := by
  have hmod : 0 < q * B * d := Nat.mul_pos hK hd
  have hdiv : q * B * d ∣ x := ⟨u, hx⟩
  refine ⟨(PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_one_iff_dvd
    hmod (hw ▸ hpos)).mpr (hw ▸ hdiv), ?_, Nat.mod_eq_zero_of_dvd hdiv, ?_⟩
  · rw [hx, Nat.mul_div_cancel_left _ hmod]
  · simpa only [Nat.mul_comm d (q * B)] using lifted_remainder_eq Y (q * B) d hK hd

theorem negative_quintet_prefix_reserve {a d k : ℚ}
    (ha : a ≤ 1 / 5) (hd : d ≤ 9 / 100) (hk : 149 / 500 ≤ k) :
    (1 : ℚ) / 125 ≤ k - a - d := by
  linarith

/-- On a squarefree final factor, large divisor terms can be evaluated on
their complementary divisors with one common sign. -/
theorem prime_side_mobius_tail {S : Finset ℕ} (D : ℕ) (f : ℕ → ℚ) :
    (∑ T ∈ S.powerset,
      if D < (∏ p ∈ T, p) then (-1 : ℚ) ^ T.card * f (∏ p ∈ S \ T, p) else 0) =
      (-1 : ℚ) ^ S.card *
        ∑ T ∈ S.powerset,
          if D < (∏ p ∈ S \ T, p) then (-1 : ℚ) ^ T.card * f (∏ p ∈ T, p) else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T hT V hV h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hV)] using congrArg (fun U => S \ U) h
  · intro T hT
    exact ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)]
    by_cases h : D < ∏ p ∈ T, p
    · rw [ite_eq_left h, ite_eq_left h]
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT)
      have hsquare : (-1 : ℚ) ^ (S \ T).card * (-1 : ℚ) ^ (S \ T).card = 1 := by
        rw [← mul_pow]
        norm_num
      rw [← hcard, pow_add]
      calc
        _ = ((-1 : ℚ) ^ T.card * f (∏ p ∈ S \ T, p)) *
            ((-1 : ℚ) ^ (S \ T).card * (-1 : ℚ) ^ (S \ T).card) := by rw [hsquare, mul_one]
        _ = _ := by ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- A finite cut on the same arithmetic coefficient. -/
def primeSidePrefix (D : ℕ) (f : ArithmeticFunction ℚ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n ≤ D then f n else 0, by simp⟩

/-- Both supported terms use the product of two finite cuts. The
remaining convolution has both marked divisor sources beyond their cuts. -/
theorem prime_side_vaughan_identity (f : ArithmeticFunction ℚ) (A B : ℕ) :
    let m := (ArithmeticFunction.moebius : ArithmeticFunction ℚ)
    let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℚ)
    let ma := primeSidePrefix A m
    let fb := primeSidePrefix B f
    f = ma * (f * Z) - ma * fb * Z + fb + (m - ma) * (f - fb) * Z := by
  let m := (ArithmeticFunction.moebius : ArithmeticFunction ℚ)
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℚ)
  let ma := primeSidePrefix A m
  let fb := primeSidePrefix B f
  change f = ma * (f * Z) - ma * fb * Z + fb + (m - ma) * (f - fb) * Z
  have h : m * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    f = (m * Z) * f := by rw [h, one_mul]
    _ = ma * (f * Z) - ma * fb * Z + (m * Z) * fb + (m - ma) * (f - fb) * Z := by ring
    _ = _ := by rw [h, one_mul]

theorem prime_side_prefix_above {D n : ℕ} (f : ArithmeticFunction ℚ) (h : D < n) :
    primeSidePrefix D f n = 0 := by
  simp [primeSidePrefix, not_le_of_gt h]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
