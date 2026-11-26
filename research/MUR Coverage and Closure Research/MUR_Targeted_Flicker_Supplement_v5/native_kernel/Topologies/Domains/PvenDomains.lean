module

public import Topologies.Domains.NaturalNumbers
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.Domains.PvenDomains

@[expose] public section

/-- Primitive quotient/remainder coordinate `(⌊n / d⌋, n mod d)` (`FactorialModularZeroSupport`). -/
def modularCoordinate (n d : ℕ) : ℕ × ℕ := (n / d, n % d)

/-- All nonunit integer moduli `[2, n]` (including terminal modulus `n`) and √`n` detection domain `[2, isqrtExec n]`. -/
def fullModularDomain (n : ℕ) : Finset ℕ := Finset.Icc 2 n
def detectionDomain (n : ℕ) : Finset ℕ := Finset.Icc 2 (NaturalNumbers.isqrtExec n)

/-- All-integer zero-residual supports (constructed with **zero** prime list or `Nat.Prime` presupposition). -/
def fullZeroSupport (n : ℕ) : Finset ℕ :=
  (fullModularDomain n).filter (fun d => (modularCoordinate n d).2 == 0)

def detectionZeroSupport (n : ℕ) : Finset ℕ :=
  (detectionDomain n).filter (fun d => (modularCoordinate n d).2 == 0)

/-- **Prime-Free V4 `UnitProcession` (`#1` in 5UP Registry):**
    `unitYV4 n = min(detectionZeroSupport n)` if nonempty else `n` (with `1 ↦ 1`), `unitZV4 n = n / unitYV4 n`. -/
def unitYV4 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if h : (detectionZeroSupport n).Nonempty then (detectionZeroSupport n).min' h else n

def unitZV4 (n : ℕ) : ℕ := if n == 0 then 0 else n / unitYV4 n

def unitProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, unitYV4 n, unitZV4 n)

/-- **Prime-Free V4 `InverseProcession` (`#3` in 5UP Registry, LPF-Floor Spatial Orientation):**
    `inverseYV4 n = n / lpf(n)` (remaining/greatest factor), `inverseZV4 n = lpf(n)` (structural Z-floor). -/
def inverseYV4 (n : ℕ) : ℕ := unitZV4 n
def inverseZV4 (n : ℕ) : ℕ := unitYV4 n

def inverseProcessionChart (n : ℕ) : ℕ × ℕ × ℕ := (n, inverseYV4 n, inverseZV4 n)

/-- Relational first-owner predicate, full owner layers `E_d(n)`, √`n` bounded extraction `X_det(n)`,
    high-prime survivors `S_surv(n)`, and raw P-ven divisibility rays `P_d`. -/
def IsFirstOwner (m d : ℕ) : Prop :=
  2 ≤ d ∧ d ∣ m ∧ ∀ j : ℕ, 2 ≤ j → j < d → ¬ (j ∣ m)

instance instDecidableIsFirstOwner (m d : ℕ) : Decidable (IsFirstOwner m d) :=
  decidable_of_iff
    (2 ≤ d ∧ d ∣ m ∧ ∀ j ∈ Finset.Ico 2 d, ¬ (j ∣ m))
    ⟨fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j h2 hlt => hj j (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩,
     fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j hmem =>
       hj j (Finset.mem_Ico.mp hmem).1 (Finset.mem_Ico.mp hmem).2⟩⟩

def firstOwnerLayerFinset (n d : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun m => IsFirstOwner m d)

def extractedCompositeSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (NaturalNumbers.isqrtExec n)).biUnion (firstOwnerLayerFinset n)

def highStageSurvivorSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n) \ extractedCompositeSet n

def pvenRaySet (d : ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ d ∣ m}

theorem mem_detectionZeroSupport_iff {n d : ℕ} :
    d ∈ detectionZeroSupport n ↔ 2 ≤ d ∧ d ≤ NaturalNumbers.isqrtExec n ∧ d ∣ n := by
  simp [detectionZeroSupport, detectionDomain, modularCoordinate, Nat.dvd_iff_mod_eq_zero, and_assoc]

private theorem le_isqrtExec_of_sq_le {d n : ℕ} (h : d * d ≤ n) :
    d ≤ NaturalNumbers.isqrtExec n := by
  have hhi := (NaturalNumbers.isqrtExec_spec n).2
  by_contra h_gt
  have hle : NaturalNumbers.isqrtExec n + 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge h_gt)
  have hsq : (NaturalNumbers.isqrtExec n + 1) * (NaturalNumbers.isqrtExec n + 1) ≤ d * d :=
    Nat.mul_le_mul hle hle
  exact (Nat.not_lt_of_ge (hsq.trans h)) hhi

private theorem minFac_sq_le_of_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    n.minFac * n.minFac ≤ n := by
  have hn1 : n ≠ 1 := by linarith
  have hp : Nat.Prime n.minFac := Nat.minFac_prime hn1
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  set q := n / n.minFac
  have hmul : n.minFac * q = n := Nat.mul_div_cancel' hp_dvd
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, mul_zero] at hmul
    linarith
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hmul
    exact hnp (hmul ▸ hp)
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne hq_pos hq_ne1.symm)
  have hqm_prime : Nat.Prime q.minFac := Nat.minFac_prime (by linarith)
  have hqm_dvd_n : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨n.minFac, by linarith⟩
  have hmin_le_qm : n.minFac ≤ q.minFac := Nat.minFac_le_of_dvd hqm_prime.two_le hqm_dvd_n
  have hqm_le_q : q.minFac ≤ q := Nat.minFac_le (by linarith)
  have hmin_le_q : n.minFac ≤ q := hmin_le_qm.trans hqm_le_q
  calc
    n.minFac * n.minFac ≤ n.minFac * q := Nat.mul_le_mul_left n.minFac hmin_le_q
    _ = n := hmul

/-- `C01`: Detection zero support is nonempty iff `n ≥ 2` is composite. -/
theorem c01_detectionZeroSupport_nonempty_iff_composite {n : ℕ} (hn : 2 ≤ n) :
    (detectionZeroSupport n).Nonempty ↔ ¬ Nat.Prime n := by
  constructor
  · rintro ⟨d, hd⟩ hp
    obtain ⟨hd2, hd_le, hdvd⟩ := mem_detectionZeroSupport_iff.mp hd
    have hsq : d * d ≤ n :=
      (Nat.mul_le_mul hd_le hd_le).trans (NaturalNumbers.isqrtExec_spec n).1
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · linarith
    · have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
      linarith
  · intro hnp
    have hn1 : n ≠ 1 := by linarith
    have hp : Nat.Prime n.minFac := Nat.minFac_prime hn1
    refine ⟨n.minFac, mem_detectionZeroSupport_iff.mpr ⟨hp.two_le, ?_, Nat.minFac_dvd n⟩⟩
    exact le_isqrtExec_of_sq_le (minFac_sq_le_of_composite hn hnp)

/-- `C02` & `C03`: Prime-free `unitYV4` equals the unique first owner AND `Nat.minFac` (`C15` adapter). -/
theorem c03_unitYV4_eq_minFac_and_unitZV4_eq_div {n : ℕ} (hn : 2 ≤ n) :
    unitYV4 n = n.minFac ∧ unitZV4 n = n / n.minFac ∧ unitYV4 n * unitZV4 n = n := by
  have hy : unitYV4 n = n.minFac := by
    unfold unitYV4
    have hn_not1 : ¬ n ≤ 1 := by linarith
    simp only [hn_not1, ↓reduceIte]
    by_cases hne : (detectionZeroSupport n).Nonempty
    · simp only [hne, ↓reduceDIte]
      have hnp : ¬ Nat.Prime n := (c01_detectionZeroSupport_nonempty_iff_composite hn).mp hne
      have hmem_min : (detectionZeroSupport n).min' hne ∈ detectionZeroSupport n :=
        Finset.min'_mem _ hne
      obtain ⟨hd2, _, hdvd⟩ := mem_detectionZeroSupport_iff.mp hmem_min
      have h1 : n.minFac ≤ (detectionZeroSupport n).min' hne := Nat.minFac_le_of_dvd hd2 hdvd
      have hp : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
      have hmin_in : n.minFac ∈ detectionZeroSupport n :=
        mem_detectionZeroSupport_iff.mpr
          ⟨hp.two_le, le_isqrtExec_of_sq_le (minFac_sq_le_of_composite hn hnp), Nat.minFac_dvd n⟩
      have h2 : (detectionZeroSupport n).min' hne ≤ n.minFac := Finset.min'_le _ _ hmin_in
      exact le_antisymm h2 h1
    · simp only [hne, ↓reduceDIte]
      have hp : Nat.Prime n := by
        by_contra hnp
        exact hne ((c01_detectionZeroSupport_nonempty_iff_composite hn).mpr hnp)
      exact hp.minFac_eq.symm
  have hz : unitZV4 n = n / n.minFac := by
    unfold unitZV4
    have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
    rw [hn0]
    simp [hy]
  refine ⟨hy, hz, ?_⟩
  rw [hy, hz]
  exact Nat.mul_div_cancel' (Nat.minFac_dvd n)

/-- `C04`: Prime terminal equivalences across detection support, Unit Y, and Unit Z. -/
theorem c04_prime_iff_unit_terminal {n : ℕ} (hn : 2 ≤ n) :
    (Nat.Prime n ↔ detectionZeroSupport n = ∅) ∧
    (detectionZeroSupport n = ∅ ↔ unitYV4 n = n) ∧
    (unitYV4 n = n ↔ unitZV4 n = 1) := by
  obtain ⟨hy, _, hprod⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  have hc01 := c01_detectionZeroSupport_nonempty_iff_composite hn
  have h1 : Nat.Prime n ↔ detectionZeroSupport n = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty, hc01, not_not]
  have h2 : detectionZeroSupport n = ∅ ↔ unitYV4 n = n := by
    rw [← h1, hy]
    refine ⟨fun hp => hp.minFac_eq, fun hmin => ?_⟩
    by_contra hnp
    have hsq := minFac_sq_le_of_composite hn hnp
    rw [hmin] at hsq
    have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    linarith
  have h3 : unitYV4 n = n ↔ unitZV4 n = 1 := by
    constructor
    · intro hyn
      rw [hyn] at hprod
      exact Nat.eq_of_mul_eq_mul_left (by linarith : 0 < n) (hprod.trans (mul_one n).symm)
    · intro hz1
      rw [hz1, mul_one] at hprod
      exact hprod
  exact ⟨h1, h2, h3⟩

/-- `C05`: Inverse Procession compatibility & Geometric Truncation Lemma (`InverseProcession.lean`). -/
theorem c05_inverseProcession_truncation {n : ℕ} (hn : 2 ≤ n) (h_comp : 2 ≤ inverseYV4 n) :
    inverseZV4 n ≤ (inverseYV4 n).minFac := by
  obtain ⟨hy, _, hprod⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  unfold inverseYV4 at h_comp
  unfold inverseZV4 inverseYV4
  set p := (unitZV4 n).minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hp_dvd_z : p ∣ unitZV4 n := Nat.minFac_dvd (unitZV4 n)
  have hz_dvd_n : unitZV4 n ∣ n := ⟨unitYV4 n, by linarith⟩
  have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_z hz_dvd_n
  rw [hy]
  exact Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd_n

private theorem isFirstOwner_iff_unitYV4 {m d : ℕ} (hm2 : 2 ≤ m) :
    IsFirstOwner m d ↔ unitYV4 m = d := by
  obtain ⟨hym, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hm2
  rw [hym]
  constructor
  · rintro ⟨hd2, hd_dvd, hmin⟩
    have hle : m.minFac ≤ d := Nat.minFac_le_of_dvd hd2 hd_dvd
    by_contra hne
    have hlt : m.minFac < d := lt_of_le_of_ne hle hne
    have hp : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
    exact hmin m.minFac hp.two_le hlt (Nat.minFac_dvd m)
  · rintro rfl
    have hp : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
    refine ⟨hp.two_le, Nat.minFac_dvd m, ?_⟩
    intro j hj2 hj_lt hj_dvd
    exact (Nat.not_le_of_gt hj_lt) (Nat.minFac_le_of_dvd hj2 hj_dvd)

/-- `C08`–`C10`: Full owner layer correspondence, pairwise disjointness, and prime-stage nonemptiness. -/
theorem c08_c10_ownerLayer_laws {n d j m : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (hm2 : 2 ≤ m) :
    (m ∈ firstOwnerLayerFinset n d ↔ m ≤ n ∧ unitYV4 m = d) ∧
    (d ≠ j → Disjoint (firstOwnerLayerFinset n d) (firstOwnerLayerFinset n j)) ∧
    ((firstOwnerLayerFinset n d).Nonempty ↔ Nat.Prime d) := by
  have h_mem : ∀ {x k : ℕ}, x ∈ firstOwnerLayerFinset n k ↔ 2 ≤ x ∧ x ≤ n ∧ unitYV4 x = k := by
    intro x k
    unfold firstOwnerLayerFinset
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hx2, hxn⟩, hown⟩
      exact ⟨hx2, hxn, (isFirstOwner_iff_unitYV4 hx2).mp hown⟩
    · rintro ⟨hx2, hxn, hy⟩
      exact ⟨⟨hx2, hxn⟩, (isFirstOwner_iff_unitYV4 hx2).mpr hy⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h_mem]
    exact ⟨fun ⟨_, hmn, hy⟩ => ⟨hmn, hy⟩, fun ⟨hmn, hy⟩ => ⟨hm2, hmn, hy⟩⟩
  · intro hdj
    rw [Finset.disjoint_left]
    intro x hxd hxj
    obtain ⟨_, _, hyd⟩ := h_mem.mp hxd
    obtain ⟨_, _, hyj⟩ := h_mem.mp hxj
    exact hdj (hyd.symm.trans hyj)
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hx2, _, rfl⟩ := h_mem.mp hx
      obtain ⟨hyx, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2
      rw [hyx]
      exact Nat.minFac_prime (by linarith)
    · intro hdp
      refine ⟨d, h_mem.mpr ⟨hd2, hdn, ?_⟩⟩
      obtain ⟨hyd, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hd2
      rw [hyd, hdp.minFac_eq]

/-- `C11`–`C12`: √`n` extraction covers all composites, leaving strictly primes `⌊√n⌋ < p ≤ n`. -/
theorem c12_highStageSurvivorSet_eq_primes_above_sqrt (n : ℕ) :
    highStageSurvivorSet n =
      (Finset.Icc 2 n).filter (fun p => NaturalNumbers.isqrtExec n < p ∧ Nat.Prime p) := by
  ext p
  unfold highStageSurvivorSet extractedCompositeSet
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp2, hpn⟩, hnot⟩
    obtain ⟨hyp, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hp2
    have hhp : Nat.Prime p := by
      by_contra hnp
      have hsq : p.minFac * p.minFac ≤ n := (minFac_sq_le_of_composite hp2 hnp).trans hpn
      have hle_sqrt : p.minFac ≤ NaturalNumbers.isqrtExec n := le_isqrtExec_of_sq_le hsq
      have hmin2 : 2 ≤ p.minFac := (Nat.minFac_prime (by linarith)).two_le
      apply hnot
      refine ⟨p.minFac, ⟨hmin2, hle_sqrt⟩, ?_⟩
      unfold firstOwnerLayerFinset
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp2, hpn⟩, (isFirstOwner_iff_unitYV4 hp2).mpr hyp⟩
    have hgt : NaturalNumbers.isqrtExec n < p := by
      by_contra hle
      have hp_le : p ≤ NaturalNumbers.isqrtExec n := Nat.le_of_not_gt hle
      apply hnot
      refine ⟨p, ⟨hp2, hp_le⟩, ?_⟩
      unfold firstOwnerLayerFinset
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp2, hpn⟩, (isFirstOwner_iff_unitYV4 hp2).mpr (hyp.trans hhp.minFac_eq)⟩
    exact ⟨⟨hp2, hpn⟩, hgt, hhp⟩
  · rintro ⟨⟨hp2, hpn⟩, hgt, hhp⟩
    refine ⟨⟨hp2, hpn⟩, ?_⟩
    rintro ⟨d, ⟨_, hd_sqrt⟩, hmem⟩
    unfold firstOwnerLayerFinset at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    have hy : unitYV4 p = d := (isFirstOwner_iff_unitYV4 hp2).mp hmem.2
    obtain ⟨hyp, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hp2
    have hd_eq : d = p := hy.symm.trans (hyp.trans hhp.minFac_eq)
    exact (Nat.not_le_of_gt hgt) (hd_eq ▸ hd_sqrt)

end

end ExactFlickerTheorem.Topologies.Domains.PvenDomains
