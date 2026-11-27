module

public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (signedLighthouseWaveBlock)

@[expose] public section

/-!
# Package 4A Archive Import (`GRH13`): Signed `β(s)` `p = 5` Octupole Continuation (`Re(s) > -2`)

`LAW-5`-clean (`< 900` lines, strictly quarantined inside `RiemannHypothesis/Research/`, zero
forbidden tactics/overrides) formalization imported from `PartialResearchData/MD-TXT/`:
1. Exact `χ_4` mirror vanishing (`M_0 = M_2 = 0` for `4 ∣ A`) and prime-factor Euler-lift
   recursion proving `M_1 = 0` for every `A` divisible by `4 * p` (`p ≡ 1 mod 4` prime) —
   in particular every `20 ∣ A` (all factorials `N!` for `N ≥ 5`).
2. Elementary 3-step MVT octupole decay `O(j^{-(σ+3)})` and analytic-continuation summability
   on the entire half-plane **`-2 < s.re`**, extending `#121 LighthouseQuadrupoleContinuation`.
-/

-- ============================================================================
-- Section 1: Exact `χ_4` Mirror & Prime-Factor Euler-Lift Vanishing (`M_0 = M_1 = M_2 = 0`)
-- ============================================================================

/-- Mod-4 Dirichlet character `χ_{-4}(n) ∈ {-1, 0, 1}`. -/
def chi4Z (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem chi4Z_add_mul_four {B q r : ℕ} (h4 : 4 ∣ B) :
    chi4Z (q * B + r) = chi4Z r := by
  obtain ⟨k, rfl⟩ := h4
  unfold chi4Z
  have hmod : (q * (4 * k) + r) % 4 = r % 4 := by
    have : q * (4 * k) + r = r + 4 * (q * k) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [hmod]

theorem chi4Z_mul (a b : ℕ) : chi4Z (a * b) = chi4Z a * chi4Z b := by
  unfold chi4Z
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by lia
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by lia
  rw [Nat.mul_mod]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

theorem chi4Z_mirror_of_four_dvd {A u : ℕ} (h4 : 4 ∣ A) (hu : u ≤ A) :
    chi4Z (A - u) = -chi4Z u := by
  obtain ⟨k, rfl⟩ := h4
  unfold chi4Z
  have hm : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by lia
  rcases hm with h0 | h1 | h2 | h3
  · have hsub : (4 * k - u) % 4 = 0 := by lia
    simp [h0, hsub]
  · have hsub : (4 * k - u) % 4 = 3 := by lia
    simp [h1, hsub]
  · have hsub : (4 * k - u) % 4 = 2 := by lia
    simp [h2, hsub]
  · have hsub : (4 * k - u) % 4 = 1 := by lia
    simp [h3, hsub]

private theorem mem_slots_mirror {A u : ℕ} (hu : u ∈ lighthouseCoprimeSlots A) :
    A - u ∈ lighthouseCoprimeSlots A := by
  obtain ⟨hioo, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huA⟩ := Finset.mem_Ioo.mp hioo
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt huA, Nat.sub_lt (by lia) hu0⟩, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hsum : (A - u) + u = A := Nat.sub_add_cancel huA.le
  have hgcd : Nat.gcd (A - u) A = Nat.gcd u A := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (A - u) A)
      have hd1 : Nat.gcd (A - u) A ∣ A - u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (A - u) A ∣ (A - u) + u := by rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u A)
      have hd1 : Nat.gcd u A ∣ u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u A ∣ (A - u) + u := by rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_left hd1).mp hd2
  rw [hgcd, hcop]

private theorem sum_slots_mirror_int {A : ℕ} (f : ℕ → ℤ) :
    (∑ u ∈ lighthouseCoprimeSlots A, f (A - u)) = ∑ u ∈ lighthouseCoprimeSlots A, f u := by
  refine Finset.sum_bij (fun u _ => A - u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_slots_mirror hu
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
    lia
  · intro v hv
    exact ⟨A - v, mem_slots_mirror hv,
      Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2.le⟩
  · intro _ _; rfl

/-- Exact mirror vanishing of `M_0^{(β)} = 0` and `M_2^{(β)} = 0` for EVERY `A` divisible by `4`. -/
theorem beta_M0_and_M2_vanish_of_four_dvd {A : ℕ} (h4 : 4 ∣ A) :
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) = 0 := by
  constructor
  · have hneg : (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) =
        -(∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) := by
      calc (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u)
          = ∑ u ∈ lighthouseCoprimeSlots A, chi4Z (A - u) := (sum_slots_mirror_int chi4Z).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -chi4Z u := by
            refine Finset.sum_congr rfl fun u hu =>
              chi4Z_mirror_of_four_dvd h4 (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
        _ = -(∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) := by rw [Finset.sum_neg_distrib]
    linarith
  · have hneg : (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) =
        -(∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) := by
      calc (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2)
          = ∑ u ∈ lighthouseCoprimeSlots A, chi4Z (A - u) * (2 * ((A - u : ℕ) : ℤ) - (A : ℤ)) ^ 2 :=
            (sum_slots_mirror_int _).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -(chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hle : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
            rw [chi4Z_mirror_of_four_dvd h4 hle, Nat.cast_sub hle]
            ring
        _ = -(∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) := by
            rw [Finset.sum_neg_distrib]
    linarith

/-- Helper: lifting `(q, r) ↦ q * B + r` bijects `Finset.range p ×ˢ P_B` onto `{u ∈ (0, p*B) : gcd(u, B) = 1}`. -/
private theorem sum_lift_coprime_B {B p : ℕ} (h4 : 4 ∣ B) (hB : 1 ≤ B) :
    (∑ u ∈ (Finset.Ioo 0 (p * B)).filter (fun u => Nat.Coprime u B), chi4Z u * (u : ℤ)) =
      (p : ℤ) * (∑ r ∈ lighthouseCoprimeSlots B, chi4Z r * (r : ℤ)) := by
  have hbij : (∑ u ∈ (Finset.Ioo 0 (p * B)).filter (fun u => Nat.Coprime u B), chi4Z u * (u : ℤ)) =
      ∑ qr ∈ Finset.range p ×ˢ lighthouseCoprimeSlots B,
        chi4Z (qr.1 * B + qr.2) * ((qr.1 * B + qr.2 : ℕ) : ℤ) := by
    symm
    refine Finset.sum_bij (fun qr _ => qr.1 * B + qr.2) ?_ ?_ ?_ ?_
    · intro qr hqr
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
      obtain ⟨hrIoo, hrcop⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr0, hrB⟩ := Finset.mem_Ioo.mp hrIoo
      have hq_lt : qr.1 < p := Finset.mem_range.mp hq
      have hhi : qr.1 * B + qr.2 < p * B := by
        have hq1 : qr.1 + 1 ≤ p := hq_lt
        have : (qr.1 + 1) * B ≤ p * B := Nat.mul_le_mul_right B hq1
        linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by lia, hhi⟩, ?_⟩
      simpa [Nat.coprime_mul_left_add_right] using hrcop
    · intro qr₁ hqr₁ qr₂ hqr₂ heq
      have hr₁ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqr₁).2).1
      have hr₂ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqr₂).2).1
      have hmod : qr₁.2 = qr₂.2 := by
        have h1 : (qr₁.1 * B + qr₁.2) % B = qr₁.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁.2]
        have h2 : (qr₂.1 * B + qr₂.2) % B = qr₂.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂.2]
        rw [← h1, ← h2, heq]
      have hdiv : qr₁.1 = qr₂.1 := by
        have : qr₁.1 * B = qr₂.1 * B := by lia
        exact mul_right_cancel₀ (by lia : B ≠ 0) this
      exact Prod.ext hdiv hmod
    · intro u hu
      obtain ⟨huIoo, hucop⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu0, huPB⟩ := Finset.mem_Ioo.mp huIoo
      have hr_pos : 0 < u % B := by
        by_contra h0
        have hmod0 : u % B = 0 := by lia
        have hBdvd : B ∣ u := Nat.dvd_of_mod_eq_zero hmod0
        have h1 : B ∣ 1 := by
          have : B ∣ Nat.gcd u B := Nat.dvd_gcd hBdvd (dvd_refl B)
          rwa [hucop.gcd_eq_one] at this
        have hB4 : 4 ≤ B := Nat.le_of_dvd (by lia) h4
        have : B ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        lia
      have hq_lt : u / B < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_cop : Nat.Coprime (u % B) B := by
        have hdiv_mod : B * (u / B) + u % B = u := Nat.div_add_mod u B
        have : Nat.Coprime ((u / B) * B + u % B) B := by rwa [mul_comm, hdiv_mod]
        simpa [Nat.coprime_mul_left_add_right] using this
      refine ⟨(u / B, u % B), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr_pos, Nat.mod_lt u (by lia)⟩, hr_cop⟩⟩, ?_⟩
      change (u / B) * B + u % B = u
      rw [mul_comm]; exact Nat.div_add_mod u B
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  have hM0 : ∑ r ∈ lighthouseCoprimeSlots B, chi4Z r = 0 := (beta_M0_and_M2_vanish_of_four_dvd h4).1
  have hinner : ∀ q ∈ Finset.range p,
      ∑ r ∈ lighthouseCoprimeSlots B, chi4Z (q * B + r) * ((q * B + r : ℕ) : ℤ) =
        ∑ r ∈ lighthouseCoprimeSlots B, chi4Z r * (r : ℤ) := by
    intro q _
    have hpt : ∀ r ∈ lighthouseCoprimeSlots B,
        chi4Z (q * B + r) * ((q * B + r : ℕ) : ℤ) =
          (q : ℤ) * (B : ℤ) * chi4Z r + chi4Z r * (r : ℤ) := by
      intro r _
      rw [chi4Z_add_mul_four h4]; push_cast; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hM0, mul_zero, zero_add]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Euler-Factor Recursion for `M_1^{(β)}` (Coprime Prime Lift):**
    For `4 ∣ B` (`1 ≤ B`) and prime `p ∤ B`:
    `∑_{u ∈ P_{p*B}} χ_4(u) * u = p * (1 - χ_4(p)) * ∑_{r ∈ P_B} χ_4(r) * r`! -/
theorem beta_M1_euler_lift_coprime {B p : ℕ} (h4 : 4 ∣ B) (hB : 1 ≤ B)
    (hp_pr : p.Prime) (hpB : ¬ p ∣ B) :
    (∑ u ∈ lighthouseCoprimeSlots (p * B), chi4Z u * (u : ℤ)) =
      (p : ℤ) * (1 - chi4Z p) * (∑ r ∈ lighthouseCoprimeSlots B, chi4Z r * (r : ℤ)) := by
  have hcop_pB : Nat.Coprime p B := hp_pr.coprime_iff_not_dvd.mpr hpB
  set S_all := (Finset.Ioo 0 (p * B)).filter fun u => Nat.Coprime u B
  set S_div := S_all.filter fun u => p ∣ u
  have hpart : S_all.filter (fun u => ¬ p ∣ u) = lighthouseCoprimeSlots (p * B) := by
    ext u
    simp only [S_all, lighthouseCoprimeSlots, Finset.mem_filter]
    constructor
    · intro ⟨⟨hIoo, hcopB⟩, hndvd⟩
      refine ⟨hIoo, Nat.Coprime.mul_right ?_ hcopB⟩
      exact (hp_pr.coprime_iff_not_dvd.mpr hndvd).symm
    · intro ⟨hIoo, hcopPB⟩
      have hcopP : Nat.Coprime u p := hcopPB.coprime_mul_right_right
      have hcopB : Nat.Coprime u B := hcopPB.coprime_mul_left_right
      exact ⟨⟨hIoo, hcopB⟩, hp_pr.coprime_iff_not_dvd.mp hcopP.symm⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not S_all (fun u => p ∣ u) (fun u => chi4Z u * (u : ℤ))
  rw [hpart] at hsplit
  have hSdiv : (∑ u ∈ S_div, chi4Z u * (u : ℤ)) =
      (p : ℤ) * chi4Z p * (∑ r ∈ lighthouseCoprimeSlots B, chi4Z r * (r : ℤ)) := by
    have hbij : (∑ u ∈ S_div, chi4Z u * (u : ℤ)) =
        ∑ r ∈ lighthouseCoprimeSlots B, chi4Z (p * r) * ((p * r : ℕ) : ℤ) := by
      symm
      refine Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrIoo, hrcop⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr0, hrB⟩ := Finset.mem_Ioo.mp hrIoo
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
          ⟨Nat.mul_pos hp_pr.pos hr0, Nat.mul_lt_mul_of_pos_left hrB hp_pr.pos⟩,
          hcop_pB.mul_left hrcop⟩, dvd_mul_right p r⟩
      · intro r₁ _ r₂ _ heq
        exact mul_left_cancel₀ hp_pr.ne_zero heq
      · intro u hu
        obtain ⟨huAll, hp_dvd⟩ := Finset.mem_filter.mp hu
        obtain ⟨huIoo, hucopB⟩ := Finset.mem_filter.mp huAll
        obtain ⟨r, rfl⟩ := hp_dvd
        obtain ⟨hpr0, hprB⟩ := Finset.mem_Ioo.mp huIoo
        have hr0 : 0 < r := Nat.pos_of_mul_pos_left hpr0
        have hrB : r < B := Nat.lt_of_mul_lt_mul_left hprB
        have hrcop : Nat.Coprime r B := hucopB.coprime_mul_left
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr0, hrB⟩, hrcop⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [chi4Z_mul]; push_cast; ring
  have hSall := sum_lift_coprime_B (p := p) h4 hB
  change (∑ u ∈ S_div, chi4Z u * (u : ℤ)) +
    (∑ u ∈ lighthouseCoprimeSlots (p * B), chi4Z u * (u : ℤ)) =
    ∑ u ∈ S_all, chi4Z u * (u : ℤ) at hsplit
  rw [hSdiv, hSall] at hsplit
  linarith

/-- **Euler-Factor Recursion for `M_1^{(β)}` (Already-Dividing Factor Lift):**
    For `4 ∣ B` (`1 ≤ B`) and any divisor `p ∣ B`:
    `∑_{u ∈ P_{p*B}} χ_4(u) * u = p * ∑_{r ∈ P_B} χ_4(r) * r`! -/
theorem beta_M1_euler_lift_dvd {B p : ℕ} (h4 : 4 ∣ B) (hB : 1 ≤ B) (hpB : p ∣ B) :
    (∑ u ∈ lighthouseCoprimeSlots (p * B), chi4Z u * (u : ℤ)) =
      (p : ℤ) * (∑ r ∈ lighthouseCoprimeSlots B, chi4Z r * (r : ℤ)) := by
  have heq : lighthouseCoprimeSlots (p * B) =
      (Finset.Ioo 0 (p * B)).filter fun u => Nat.Coprime u B := by
    ext u
    simp only [lighthouseCoprimeSlots, Finset.mem_filter]
    constructor
    · intro ⟨hIoo, hcop⟩; exact ⟨hIoo, hcop.coprime_mul_left_right⟩
    · intro ⟨hIoo, hcopB⟩
      refine ⟨hIoo, Nat.Coprime.mul_right ?_ hcopB⟩
      exact Nat.Coprime.coprime_dvd_right hpB hcopB
  rw [heq]
  exact sum_lift_coprime_B (p := p) h4 hB

/-- **`GRH13` Universal Vanishing of `M_1^{(β)}` for EVERY `A` Divisible by `4 * p` (`p ≡ 1 mod 4` prime):**
    Because `1 - χ_4(p) = 1 - 1 = 0`, EVERY anchor `A` with `4 ∣ A` and `p ∣ A` (`p` prime, `p % 4 = 1`)
    — in particular **EVERY multiple of `20`**, hence **ALL factorials `N!` for `N ≥ 5`** —
    satisfies `M_0 = M_1 = M_2 = 0` IDENTICALLY! -/
theorem beta_M1_vanishes_of_prime_one_mod_four_dvd {A p : ℕ}
    (hA : 1 ≤ A) (h4 : 4 ∣ A) (hp_pr : p.Prime) (hp1 : p % 4 = 1) (hpA : p ∣ A) :
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (u : ℤ)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ))) = 0 := by
  have hsum_u : (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (u : ℤ)) = 0 := by
    induction A using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨B, rfl⟩ := hpA
      have hB_pos : 1 ≤ B := by
        by_contra h0
        have : B = 0 := by lia
        rw [this, mul_zero] at hA; lia
      have hcop_p4 : Nat.Coprime p 4 := by
        have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp_pr Nat.prime_two).mpr (by lia)
        simpa using h2.mul_right h2
      have h4B : 4 ∣ B := hcop_p4.symm.dvd_of_dvd_mul_left h4
      by_cases hpB : p ∣ B
      · rw [beta_M1_euler_lift_dvd h4B hB_pos hpB]
        have hBlt : B < p * B := by nlinarith [hp_pr.two_le]
        rw [ih B hBlt hB_pos h4B hpB, mul_zero]
      · rw [beta_M1_euler_lift_coprime h4B hB_pos hp_pr hpB]
        have hchi : chi4Z p = 1 := by unfold chi4Z; simp [hp1]
        rw [hchi]; ring
  refine ⟨hsum_u, ?_⟩
  have hM0 : (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) = 0 := (beta_M0_and_M2_vanish_of_four_dvd h4).1
  have hlin : ∀ u ∈ lighthouseCoprimeSlots A,
      chi4Z u * (2 * (u : ℤ) - (A : ℤ)) = 2 * (chi4Z u * (u : ℤ)) - (A : ℤ) * chi4Z u := fun _ _ => by ring
  rw [Finset.sum_congr rfl hlin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_u, hM0]
  ring

/-- Immediate corollary for EVERY anchor divisible by `20` (all factorials `N!` for `N ≥ 5`, etc.). -/
theorem beta_M0_M1_M2_vanish_of_twenty_dvd {A : ℕ} (hA : 1 ≤ A) (h20 : 20 ∣ A) :
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ))) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots A, chi4Z u * (2 * (u : ℤ) - (A : ℤ)) ^ 2) = 0 := by
  have h4 : 4 ∣ A := dvd_trans (by norm_num : 4 ∣ 20) h20
  have h5 : 5 ∣ A := dvd_trans (by norm_num : 5 ∣ 20) h20
  have h02 := beta_M0_and_M2_vanish_of_four_dvd h4
  have h1 := (beta_M1_vanishes_of_prime_one_mod_four_dvd hA h4 (by norm_num) (by norm_num) h5).2
  exact ⟨h02.1, h1, h02.2⟩

-- ============================================================================
-- Section 2: 3-Step MVT Octupole `O(j^{-(σ+3)})` Decay & `Re(s) > -2` Continuation
-- ============================================================================

private theorem hasDerivAt_one_add_cpow (α : ℂ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α))
      (α * (((1 + x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 + x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) (1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 + x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) + (x : ℂ)) := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) + z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]; convert h3 using 1; ring

private theorem hasDerivAt_one_sub_cpow (α : ℂ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α))
      (-α * (((1 - x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 - x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 - x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) - (x : ℂ)) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) - z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]; convert h3 using 1; ring

private theorem norm_cpow_le_half_three_halves (α : ℂ) (u : ℝ)
    (hu_lo : (1 / 2 : ℝ) ≤ u) (hu_hi : u ≤ 3 / 2) :
    ‖((u : ℝ) : ℂ) ^ α‖ ≤ max ((1 / 2 : ℝ) ^ α.re) ((3 / 2 : ℝ) ^ α.re) := by
  have hu_pos : 0 < u := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  by_cases hre : 0 ≤ α.re
  · exact (Real.rpow_le_rpow hu_pos.le hu_hi hre).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hu_lo
      (le_of_not_ge hre)).trans (le_max_left _ _)

/-- **Elementary 3-Step MVT Octupole Remainder Bound (`|x| ≤ 1/2`):**
    `‖((1 + x)^(-s) - (1 - x)^(-s)) + 2 * s * x‖ ≤ M_3(s) * |x|^3`! -/
theorem antisymm_cpow_octupole_bound (s : ℂ) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖(((1 + x : ℝ) : ℂ) ^ (-s)) - (((1 - x : ℝ) : ℂ) ^ (-s)) + 2 * s * (x : ℂ)‖ ≤
        M₃ * |x| ^ 3 := by
  let B3 : ℝ := max ((1 / 2 : ℝ) ^ ((-s - 3).re)) ((3 / 2 : ℝ) ^ ((-s - 3).re))
  let M₃ : ℝ := 2 * ‖s * (s + 1) * (s + 2)‖ * B3
  have hB3_nn : 0 ≤ B3 := (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  have hM₃_nn : 0 ≤ M₃ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hB3_nn
  refine ⟨M₃, hM₃_nn, fun x hx => ?_⟩
  let g0 : ℝ → ℂ := fun y => (((1 + y : ℝ) : ℂ) ^ (-s)) - (((1 - y : ℝ) : ℂ) ^ (-s)) + 2 * s * (y : ℂ)
  let g1 : ℝ → ℂ := fun y => (-s) * ((((1 + y : ℝ) : ℂ) ^ (-s - 1)) + (((1 - y : ℝ) : ℂ) ^ (-s - 1)) - 2)
  let g2 : ℝ → ℂ := fun y => (s * (s + 1)) * ((((1 + y : ℝ) : ℂ) ^ (-s - 2)) - (((1 - y : ℝ) : ℂ) ^ (-s - 2)))
  let g3 : ℝ → ℂ := fun y => (-s * (s + 1) * (s + 2)) * ((((1 + y : ℝ) : ℂ) ^ (-s - 3)) + (((1 - y : ℝ) : ℂ) ^ (-s - 3)))
  have hg2_deriv : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt g2 (g3 y) (Set.Icc (-(1 / 2)) (1 / 2)) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_one_add_cpow (-s - 2) (by linarith)
    have h2 := hasDerivAt_one_sub_cpow (-s - 2) (by linarith)
    have hsub := (h1.sub h2).const_mul (s * (s + 1))
    have hrew : (s * (s + 1)) * ((-s - 2) * ((1 + y : ℝ) : ℂ) ^ (-s - 2 - 1) -
        -(-s - 2) * ((1 - y : ℝ) : ℂ) ^ (-s - 2 - 1)) = g3 y := by
      dsimp only [g3]
      have he : (-s - 2 - 1 : ℂ) = -s - 3 := by ring
      rw [he]; ring
    rw [hrew] at hsub
    exact hsub.hasDerivWithinAt
  have hg3_bound : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖g3 y‖ ≤ M₃ := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := norm_cpow_le_half_three_halves (-s - 3) (1 + y) (by linarith) (by linarith)
    have h2 := norm_cpow_le_half_three_halves (-s - 3) (1 - y) (by linarith) (by linarith)
    have hneg : ‖-s * (s + 1) * (s + 2)‖ = ‖s * (s + 1) * (s + 2)‖ := by
      have : -s * (s + 1) * (s + 2) = -(s * (s + 1) * (s + 2)) := by ring
      rw [this, norm_neg]
    calc ‖g3 y‖ = ‖-s * (s + 1) * (s + 2)‖ *
            ‖(((1 + y : ℝ) : ℂ) ^ (-s - 3)) + (((1 - y : ℝ) : ℂ) ^ (-s - 3))‖ := norm_mul _ _
      _ ≤ ‖s * (s + 1) * (s + 2)‖ * (B3 + B3) := by
            rw [hneg]; exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
      _ = M₃ := by dsimp only [M₃]; ring
  have hg2_bound : ∀ y ∈ Set.Icc (-|x|) |x|, ‖g2 y‖ ≤ M₃ * |x| := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h0_in : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hy_in : y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg2_deriv hg3_bound
      (convex_Icc (-(1 / 2)) (1 / 2)) h0_in hy_in
    have hg20 : g2 0 = 0 := by simp [g2]
    rw [hg20, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy1, hy2⟩) hM₃_nn)
  have hg1_deriv : ∀ y ∈ Set.Icc (-|x|) |x|,
      HasDerivWithinAt g1 (g2 y) (Set.Icc (-|x|) |x|) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_one_add_cpow (-s - 1) (by linarith)
    have h2 := hasDerivAt_one_sub_cpow (-s - 1) (by linarith)
    have hadd := ((h1.add h2).sub_const (2 : ℂ)).const_mul (-s)
    have hadd' : HasDerivAt g1 (g2 y) y := by
      convert hadd using 1
      dsimp only [g2]
      have he : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
      rw [he]; ring
    exact hadd'.hasDerivWithinAt
  have hg1_bound : ∀ y ∈ Set.Icc (-|x|) |x|, ‖g1 y‖ ≤ M₃ * |x| ^ 2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h0_in : (0 : ℝ) ∈ Set.Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg1_deriv hg2_bound
      (convex_Icc (-|x|) |x|) h0_in hy
    have hg10 : g1 0 = 0 := by dsimp only [g1]; norm_num
    rw [hg10, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc ‖g1 y‖ ≤ (M₃ * |x|) * |y| := hmv
      _ ≤ (M₃ * |x|) * |x| := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy1, hy2⟩) (mul_nonneg hM₃_nn (abs_nonneg x))
      _ = M₃ * |x| ^ 2 := by ring
  have hg0_deriv : ∀ y ∈ Set.Icc (-|x|) |x|,
      HasDerivWithinAt g0 (g1 y) (Set.Icc (-|x|) |x|) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_one_add_cpow (-s) (by linarith)
    have h2 := hasDerivAt_one_sub_cpow (-s) (by linarith)
    have hlin : HasDerivAt (fun z : ℝ => 2 * s * (z : ℂ)) (2 * s) y := by
      have hid := Complex.ofRealCLM.hasDerivAt (x := y)
      simpa using hid.const_mul (2 * s)
    have hall : HasDerivAt g0 (g1 y) y := by
      convert (h1.sub h2).add hlin using 1
      dsimp only [g1]; ring
    exact hall.hasDerivWithinAt
  have h0_in : (0 : ℝ) ∈ Set.Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hx_in : x ∈ Set.Icc (-|x|) |x| := abs_le.mp (le_refl |x|)
  have hmv3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg0_deriv hg1_bound
    (convex_Icc (-|x|) |x|) h0_in hx_in
  have hg00 : g0 0 = 0 := by simp [g0]
  rw [hg00, sub_zero, sub_zero, Real.norm_eq_abs] at hmv3
  calc ‖g0 x‖ ≤ (M₃ * |x| ^ 2) * |x| := hmv3
    _ = M₃ * |x| ^ 3 := by ring

/-- **`GRH13` Signed `β(s)` Octupole `O(j^{-(σ+3)})` Decay for ALL `20 ∣ A` (`N ≥ 5`):**
    Mirror-pairing + `M_1^{(β)}(A) = 0` annihilates monopole (`j^{-σ}`), dipole (`j^{-(σ+1)}`), AND
    quadrupole (`j^{-(σ+2)}`) simultaneously, leaving pure Octupole decay `O(j^{-(σ+3)})`! -/
theorem signedLighthouseWaveBlock_octupole_decay {A : ℕ} (hA : 1 ≤ A) (h20 : 20 ∣ A) (s : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖signedLighthouseWaveBlock A j chi4Z s‖ ≤ C * (j : ℝ) ^ (-(s.re + 3)) := by
  have h4 : 4 ∣ A := dvd_trans (by norm_num : 4 ∣ 20) h20
  obtain ⟨_, hM1, _⟩ := beta_M0_M1_M2_vanish_of_twenty_dvd hA h20
  obtain ⟨M₃, hM₃_nn, hoct⟩ := antisymm_cpow_octupole_bound s
  let B0 : ℝ := max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re))
  have hB0_nn : 0 ≤ B0 := (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (A : ℝ)) _).trans (le_max_left _ _)
  let C : ℝ := ((lighthouseCoprimeSlots A).card : ℝ) * B0 * M₃
  refine ⟨C, by positivity, fun j hj => ?_⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by lia : 0 < A)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by lia : 0 < j)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  let cR : ℝ := ((j : ℝ) + 1 / 2) * (A : ℝ)
  have hc_pos : 0 < cR := by positivity
  -- Rewrite `2 * signedLighthouseWaveBlock` as mirror-paired octupole residuals (since `M_1 = 0`!)
  have hpair : (2 : ℂ) * signedLighthouseWaveBlock A j chi4Z s =
      ∑ u ∈ lighthouseCoprimeSlots A,
        (chi4Z u : ℂ) * ((cR : ℂ) ^ (-s)) *
          ((((1 + ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) -
           (((1 - ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) +
           2 * s * ((((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ)) := by
    have hM1C : ∑ u ∈ lighthouseCoprimeSlots A,
        (chi4Z u : ℂ) * ((cR : ℂ) ^ (-s)) * (2 * s * ((((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ)) = 0 := by
      have hfactor : ∀ u ∈ lighthouseCoprimeSlots A,
          (chi4Z u : ℂ) * ((cR : ℂ) ^ (-s)) * (2 * s * ((((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ)) =
            (((cR : ℂ) ^ (-s)) * s / (cR : ℂ)) * ((chi4Z u * (2 * (u : ℤ) - (A : ℤ)) : ℤ) : ℂ) := by
        intro u _
        push_cast
        have hc0 : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        field_simp [hc0]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Int.cast_sum, hM1, Int.cast_zero, mul_zero]
    have hmirror : signedLighthouseWaveBlock A j chi4Z s =
        - ∑ u ∈ lighthouseCoprimeSlots A, (chi4Z u : ℂ) * ((j * A + (A - u) : ℕ) : ℂ) ^ (-s) := by
      unfold signedLighthouseWaveBlock
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun u _ => A - u) (fun u hu => mem_slots_mirror hu) ?_ ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
        have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
        lia
      · intro v hv
        exact ⟨A - v, mem_slots_mirror hv,
          Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2.le⟩
      · intro u hu
        have hle : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
        rw [chi4Z_mirror_of_four_dvd h4 hle, Int.cast_neg]
        ring
    have h2sum : (2 : ℂ) * signedLighthouseWaveBlock A j chi4Z s =
        ∑ u ∈ lighthouseCoprimeSlots A,
          (chi4Z u : ℂ) * (((j * A + u : ℕ) : ℂ) ^ (-s) - ((j * A + (A - u) : ℕ) : ℂ) ^ (-s)) := by
      calc (2 : ℂ) * signedLighthouseWaveBlock A j chi4Z s
          = signedLighthouseWaveBlock A j chi4Z s + signedLighthouseWaveBlock A j chi4Z s := by ring
        _ = (∑ u ∈ lighthouseCoprimeSlots A, (chi4Z u : ℂ) * ((j * A + u : ℕ) : ℂ) ^ (-s)) -
            (∑ u ∈ lighthouseCoprimeSlots A, (chi4Z u : ℂ) * ((j * A + (A - u) : ℕ) : ℂ) ^ (-s)) := by
            conv_lhs => arg 2; rw [hmirror]
            unfold signedLighthouseWaveBlock
            rw [← sub_eq_add_neg]
        _ = ∑ u ∈ lighthouseCoprimeSlots A,
              (chi4Z u : ℂ) * (((j * A + u : ℕ) : ℂ) ^ (-s) - ((j * A + (A - u) : ℕ) : ℂ) ^ (-s)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
    rw [h2sum, ← add_zero (∑ u ∈ lighthouseCoprimeSlots A, _), ← hM1C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hle : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
    have heq1 : ((j * A + u : ℕ) : ℂ) ^ (-s) =
        ((cR : ℂ) ^ (-s)) * (((1 + ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) := by
      have hmul : ((j * A + u : ℕ) : ℝ) = cR * (1 + ((u : ℝ) - (A : ℝ) / 2) / cR) := by
        push_cast; dsimp only [cR]; field_simp [hc_pos.ne']; ring
      have hC : ((j * A + u : ℕ) : ℂ) = (cR : ℂ) * ((1 + ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) := by
        exact_mod_cast hmul
      rw [hC, Complex.ofReal_mul_cpow hc_pos.le]
    have heq2 : ((j * A + (A - u) : ℕ) : ℂ) ^ (-s) =
        ((cR : ℂ) ^ (-s)) * (((1 - ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) := by
      have hmul : ((j * A + (A - u) : ℕ) : ℝ) = cR * (1 - ((u : ℝ) - (A : ℝ) / 2) / cR) := by
        push_cast; rw [Nat.cast_sub hle]; dsimp only [cR]; field_simp [hc_pos.ne']; ring
      have hC : ((j * A + (A - u) : ℕ) : ℂ) = (cR : ℂ) * ((1 - ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) := by
        exact_mod_cast hmul
      rw [hC, Complex.ofReal_mul_cpow hc_pos.le]
    rw [heq1, heq2]; ring
  have hc_norm : ‖(cR : ℂ) ^ (-s)‖ ≤ B0 * (j : ℝ) ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, Complex.neg_re]
    have hlo : (j : ℝ) * (A : ℝ) ≤ cR := by dsimp only [cR]; nlinarith
    have hhi : cR ≤ (j : ℝ) * (2 * (A : ℝ)) := by dsimp only [cR]; nlinarith
    by_cases hre : 0 ≤ -s.re
    · calc cR ^ (-s.re) ≤ ((j : ℝ) * (2 * (A : ℝ))) ^ (-s.re) := Real.rpow_le_rpow hc_pos.le hhi hre
        _ = (2 * (A : ℝ)) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by rw [Real.mul_rpow hj_pos.le (by positivity), mul_comm]
        _ ≤ B0 * (j : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj_pos.le _)
    · calc cR ^ (-s.re) ≤ ((j : ℝ) * (A : ℝ)) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hj_pos hA_pos) hlo (le_of_not_ge hre)
        _ = (A : ℝ) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by rw [Real.mul_rpow hj_pos.le hA_pos.le, mul_comm]
        _ ≤ B0 * (j : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj_pos.le _)
  have hnorm2 : 2 * ‖signedLighthouseWaveBlock A j chi4Z s‖ ≤ 2 * (C * (j : ℝ) ^ (-(s.re + 3))) := by
    have hlhs : 2 * ‖signedLighthouseWaveBlock A j chi4Z s‖ = ‖(2 : ℂ) * signedLighthouseWaveBlock A j chi4Z s‖ := by
      rw [norm_mul]; norm_num
    rw [hlhs, hpair]
    calc ‖∑ u ∈ lighthouseCoprimeSlots A, _‖
        ≤ ∑ u ∈ lighthouseCoprimeSlots A,
            ‖(chi4Z u : ℂ) * ((cR : ℂ) ^ (-s)) *
              ((((1 + ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) -
               (((1 - ((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) +
               2 * s * ((((u : ℝ) - (A : ℝ) / 2) / cR : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ lighthouseCoprimeSlots A, B0 * (j : ℝ) ^ (-s.re) * (M₃ * (j : ℝ) ^ (-3 : ℝ)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huA : (u : ℝ) ≤ (A : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
            have hchi_le : ‖(chi4Z u : ℂ)‖ ≤ 1 := by
              unfold chi4Z; split_ifs <;> norm_num
            have hx_le : |((u : ℝ) - (A : ℝ) / 2) / cR| ≤ 1 / (2 * (j : ℝ)) := by
              rw [abs_div, abs_of_pos hc_pos, div_le_div_iff₀ hc_pos (by positivity)]
              have habs : |(u : ℝ) - (A : ℝ) / 2| ≤ (A : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              dsimp only [cR]; nlinarith
            have hx_half : |((u : ℝ) - (A : ℝ) / 2) / cR| ≤ 1 / 2 := by
              refine hx_le.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have hcube : |((u : ℝ) - (A : ℝ) / 2) / cR| ^ 3 ≤ (j : ℝ) ^ (-3 : ℝ) := by
              have hinv : (1 / (2 * (j : ℝ))) ^ 3 ≤ (j : ℝ) ^ (-3 : ℝ) := by
                have hrp : (j : ℝ) ^ (-3 : ℝ) = ((j : ℝ) ^ (3 : ℕ))⁻¹ := by
                  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj_pos.le, Real.rpow_natCast]
                rw [hrp, one_div, inv_pow, mul_pow]
                have h8 : (j : ℝ) ^ 3 ≤ 2 ^ 3 * (j : ℝ) ^ 3 := by nlinarith [pow_pos hj_pos 3]
                exact inv_anti₀ (pow_pos hj_pos 3) h8
              exact (pow_le_pow_left₀ (abs_nonneg _) hx_le 3).trans hinv
            rw [norm_mul, norm_mul]
            calc ‖(chi4Z u : ℂ)‖ * ‖(cR : ℂ) ^ (-s)‖ * ‖_‖
                ≤ 1 * (B0 * (j : ℝ) ^ (-s.re)) * (M₃ * |((u : ℝ) - (A : ℝ) / 2) / cR| ^ 3) := by
                  refine mul_le_mul (mul_le_mul hchi_le hc_norm (norm_nonneg _) (by norm_num))
                    (hoct _ hx_half) (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hB0_nn (Real.rpow_nonneg hj_pos.le _)))
              _ ≤ B0 * (j : ℝ) ^ (-s.re) * (M₃ * (j : ℝ) ^ (-3 : ℝ)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube hM₃_nn)
                    (mul_nonneg hB0_nn (Real.rpow_nonneg hj_pos.le _))
      _ = C * ((j : ℝ) ^ (-s.re) * (j : ℝ) ^ (-3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]; ring
      _ = C * (j : ℝ) ^ (-(s.re + 3)) := by
            rw [← Real.rpow_add hj_pos]; congr 2; ring
      _ ≤ 2 * (C * (j : ℝ) ^ (-(s.re + 3))) := by
            have : 0 ≤ C * (j : ℝ) ^ (-(s.re + 3)) := mul_nonneg (by positivity) (Real.rpow_nonneg hj_pos.le _)
            linarith
  linarith

/-- **`GRH13` Analytic Continuation of Signed `β(s)` Wave Blocks to ALL `Re(s) > -2`:**
    Strictly extends `#121 LighthouseQuadrupoleContinuation` by a full strip unit (`-2 < s.re`)! -/
theorem signedLighthouseWaveBlock_summable_of_neg_two_lt_re {A : ℕ}
    (hA : 1 ≤ A) (h20 : 20 ∣ A) {s : ℂ} (hs : -2 < s.re) :
    Summable (fun j : ℕ => signedLighthouseWaveBlock A (j + 1) chi4Z s) := by
  obtain ⟨C, hC_nn, hdec⟩ := signedLighthouseWaveBlock_octupole_decay hA h20 s
  have hp : 1 < s.re + 3 := by linarith
  have hps : Summable (fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (s.re + 3))⁻¹) := by
    have hbase : Summable (fun j : ℕ => ((j : ℝ) ^ (s.re + 3))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    exact ((summable_nat_add_iff 1).mpr hbase).mul_left C
  refine Summable.of_norm_bounded (g := fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (s.re + 3))⁻¹) hps fun j => ?_
  have h1 := hdec (j + 1) (Nat.succ_pos j)
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rwa [Real.rpow_neg hpos.le] at h1


end

#print axioms beta_M0_and_M2_vanish_of_four_dvd
#print axioms beta_M1_euler_lift_coprime
#print axioms beta_M1_euler_lift_dvd
#print axioms beta_M1_vanishes_of_prime_one_mod_four_dvd
#print axioms beta_M0_M1_M2_vanish_of_twenty_dvd
#print axioms antisymm_cpow_octupole_bound
#print axioms signedLighthouseWaveBlock_octupole_decay
#print axioms signedLighthouseWaveBlock_summable_of_neg_two_lt_re

end ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
