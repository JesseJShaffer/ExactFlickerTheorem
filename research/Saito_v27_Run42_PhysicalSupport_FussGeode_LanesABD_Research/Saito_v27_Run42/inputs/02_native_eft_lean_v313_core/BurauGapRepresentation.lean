module

public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

@[expose] public section

/-- Signed integer threshold pulse `D_{p,e}(x) ∈ {0, 1}` (`1` iff `p^e ∣ x`). -/
def depthPulse (p e : ℕ) (x : ℤ) : ℤ :=
  if (p : ℤ) ^ e ∣ x then 1 else 0

/-- Orthogonal exponent-depth band `B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x) = H_{p, k+1}(x)` (`F7`, `Step229`). -/
def depthBand (p k : ℕ) (x : ℤ) : ℤ :=
  (p : ℤ) * depthPulse p (k + 1) x - depthPulse p k x

/-- Integral pulse reconstruction numerator `1 + ∑_{k < e} p^k * B_{p,k}(x) = p^e * D_{p,e}(x)` (`F9`). -/
def reconstructedPulseNumerator (p e : ℕ) (x : ℤ) : ℤ :=
  1 + ∑ k ∈ Finset.range e, (p : ℤ) ^ k * depthBand p k x

/-- **TDM Quotient/Phase Timing State `(zExp := n / m, phase := n % m)` & Carry Step (`Step183`, `Step229`, `Gear` §6):** -/
structure TDMBurauState where
  zExp : ℕ
  phase : ℕ
  deriving DecidableEq, Repr

def readTDMBurauState (m n : ℕ) : TDMBurauState :=
  { zExp := n / m, phase := n % m }

def stepTDMBurauState (m h : ℕ) (st : TDMBurauState) : TDMBurauState :=
  { zExp := st.zExp + (st.phase + h) / m, phase := (st.phase + h) % m }

/-- **List-Level Reduced Burau Operator `B_t = [[1,1,0],[0,-t,0],[0,t,1]]` (`BurauMultiStrandBraidAndEnergy_v1`):**
    `(d₁, d₂, d₃) ↦ (d₁ + d₂, -t * d₂, t * d₂ + d₃)` preserving `d₁ + d₂ + d₃`. -/
def burauHead3 {R : Type*} [CommRing R] (t : R) : List R → List R
  | d₁ :: d₂ :: d₃ :: rest => (d₁ + d₂) :: (-t * d₂) :: (t * d₂ + d₃) :: rest
  | ds => ds

def burauAt {R : Type*} [CommRing R] (t : R) : ℕ → List R → List R
  | 0, ds => burauHead3 t ds
  | _ + 1, [] => []
  | k + 1, d :: rest => d :: burauAt t k rest

def burauBraidWord {R : Type*} [CommRing R] (t : R) (word : List ℕ) (ds : List R) : List R :=
  word.foldl (fun acc k => burauAt t k acc) ds

/-- **Quadratic Gap Energy, Crossing Dissipation & Strike Coalescence (`BurauMultiStrandBraidAndEnergy_v1`):** -/
def listQuadraticEnergy {R : Type*} [CommRing R] (ds : List R) : R :=
  (ds.map (fun d => d ^ 2)).sum

def localBurauEnergyDelta {R : Type*} [CommRing R] : ℕ → List R → R
  | 0, d₁ :: d₂ :: d₃ :: _ => 2 * d₂ * (d₁ + d₂ + d₃)
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, _ :: rest => localBurauEnergyDelta k rest

def braidWordEnergyDelta {R : Type*} [CommRing R] : List ℕ → List R → R
  | [], _ => 0
  | k :: ks, ds => localBurauEnergyDelta k ds + braidWordEnergyDelta ks (burauAt (1 : R) k ds)

def coalesceAt {R : Type*} [Add R] : ℕ → List R → List R
  | 0, d₁ :: d₂ :: rest => (d₁ + d₂) :: rest
  | 0, ds => ds
  | _ + 1, [] => []
  | k + 1, d :: rest => d :: coalesceAt k rest

def localCoalesceEnergyGain {R : Type*} [CommRing R] : ℕ → List R → R
  | 0, d₁ :: d₂ :: _ => 2 * d₁ * d₂
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, _ :: rest => localCoalesceEnergyGain k rest

/-- **`P_n+1` Part II Version 14 (`Step22` & `Step24` Part 1): Primorial-Burau Gap Replication, Coalescence Schedule & Cyclic Boundary Wrap-Around:** -/
def repeatStepList {R : Type*} : ℕ → List R → List R
  | 0, _ => []
  | q + 1, ds => ds ++ repeatStepList q ds

def coalesceSchedule {R : Type*} [Add R] (indices : List ℕ) (ds : List R) : List R :=
  indices.foldl (fun acc k => coalesceAt k acc) ds

def coalesceScheduleEnergyGain {R : Type*} [CommRing R] : List ℕ → List R → R
  | [], _ => 0
  | k :: ks, ds => localCoalesceEnergyGain k ds + coalesceScheduleEnergyGain ks (coalesceAt k ds)

def coalesceCyclicHead {R : Type*} [Add R] : List R → List R
  | d₀ :: d_last :: rest => (d₀ + d_last) :: rest
  | ds => ds

def primorialBurauStage {R : Type*} [CommRing R]
    (t : R) (q : ℕ) (braidWord strikeIndices : List ℕ) (ds : List R) : List R :=
  coalesceSchedule strikeIndices (burauBraidWord t braidWord (repeatStepList q ds))

structure PrimorialStageSpec where
  q : ℕ
  braidWord : List ℕ
  strikeIndices : List ℕ

def runPrimorialTower {R : Type*} [CommRing R] (t : R) : List PrimorialStageSpec → List R → List R
  | [], ds => ds
  | s :: rest, ds => runPrimorialTower t rest (primorialBurauStage t s.q s.braidWord s.strikeIndices ds)

/-- Clock-selected vs. TDM-phase-selected exact-depth Flicker positions & open-gap signatures (`Step229` lines 478–500). -/
def tdmExactFlickerPositions (A p e a lo hi : ℕ) : Finset ℕ :=
  ((Finset.Icc lo hi).filter (fun t =>
    (readTDMBurauState (p ^ e) (A * t + a)).phase = 0 ∧
    (readTDMBurauState (p ^ (e + 1)) (A * t + a)).phase ≠ 0)).image (fun t => A * t + a)

private theorem depthPulse_mul_of_le (p : ℕ) (x : ℤ) {e f : ℕ} (hef : e ≤ f) :
    depthPulse p e x * depthPulse p f x = depthPulse p f x := by
  by_cases hf : (p : ℤ) ^ f ∣ x
  · have he := (pow_dvd_pow (p : ℤ) hef).trans hf
    simp [depthPulse, he, hf]
  · simp [depthPulse, hf]

theorem depthBand_mul_of_lt (p : ℕ) (x : ℤ) {k l : ℕ} (hkl : k < l) :
    depthBand p k x * depthBand p l x = ((p : ℤ) - 1) * depthBand p l x := by
  have h₁ : k + 1 ≤ l := Nat.succ_le_of_lt hkl
  have h₂ : k + 1 ≤ l + 1 := Nat.le_succ_of_le h₁
  have h₃ : k ≤ l := hkl.le
  have h₄ : k ≤ l + 1 := Nat.le_succ_of_le h₃
  calc
    _ = (p : ℤ) ^ 2 * (depthPulse p (k + 1) x * depthPulse p (l + 1) x) -
        (p : ℤ) * (depthPulse p (k + 1) x * depthPulse p l x) -
        (p : ℤ) * (depthPulse p k x * depthPulse p (l + 1) x) +
        depthPulse p k x * depthPulse p l x := by unfold depthBand; ring
    _ = _ := by
      rw [depthPulse_mul_of_le p x h₂, depthPulse_mul_of_le p x h₁,
        depthPulse_mul_of_le p x h₄, depthPulse_mul_of_le p x h₃]
      unfold depthBand; ring

theorem depthBand_sq (p k : ℕ) (x : ℤ) :
    depthBand p k x ^ 2 = (p : ℤ) * ((p : ℤ) - 2) * depthPulse p (k + 1) x + depthPulse p k x := by
  calc
    _ = (p : ℤ) ^ 2 * (depthPulse p (k + 1) x * depthPulse p (k + 1) x) -
        2 * (p : ℤ) * (depthPulse p k x * depthPulse p (k + 1) x) +
        depthPulse p k x * depthPulse p k x := by unfold depthBand; ring
    _ = _ := by
      rw [depthPulse_mul_of_le p x (le_refl (k + 1)),
        depthPulse_mul_of_le p x (Nat.le_succ k), depthPulse_mul_of_le p x (le_refl k)]
      ring

theorem reconstructedPulseNumerator_eq (p e : ℕ) (x : ℤ) :
    reconstructedPulseNumerator p e x = (p : ℤ) ^ e * depthPulse p e x := by
  induction e with
  | zero => simp [reconstructedPulseNumerator, depthPulse]
  | succ e ih =>
    unfold reconstructedPulseNumerator at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ih, depthBand, pow_succ]
    ring

private theorem sum_depthPulse_complete {p D e : ℕ} (hp : 0 < p) (he : e ≤ D) :
    (∑ n ∈ Finset.range (p ^ D), depthPulse p e (n : ℤ)) = (p : ℤ) ^ (D - e) := by
  have hPow : p ^ D = p ^ e * p ^ (D - e) := by
    rw [← pow_add, Nat.add_sub_of_le he]
  have hCarrier : (Finset.range (p ^ D)).filter (fun n => p ^ e ∣ n) =
      (Finset.range (p ^ (D - e))).image (fun q => p ^ e * q) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hLt, q, rfl⟩
      rw [hPow, Nat.mul_lt_mul_left (pow_pos hp e)] at hLt
      exact ⟨q, hLt, rfl⟩
    · rintro ⟨q, hLt, rfl⟩
      rw [hPow, Nat.mul_lt_mul_left (pow_pos hp e)]
      exact ⟨hLt, dvd_mul_right _ _⟩
  calc
    _ = (((Finset.range (p ^ D)).filter (fun n => p ^ e ∣ n)).card : ℤ) := by
      simp only [depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [hCarrier, Finset.card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp e) h), Finset.card_range, Int.natCast_pow]

private theorem sub_depth_succ {D k : ℕ} (hk : k + 1 ≤ D) :
    D - k = D - (k + 1) + 1 := by
  apply Nat.add_right_cancel (m := k)
  rw [Nat.sub_add_cancel (Nat.le_of_succ_le hk), Nat.add_assoc, Nat.add_comm 1 k,
    Nat.sub_add_cancel hk]

private theorem sum_depthBand_complete {p D k : ℕ} (hp : 0 < p) (hk : k + 1 ≤ D) :
    (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ)) = 0 := by
  unfold depthBand
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_depthPulse_complete hp hk,
    sum_depthPulse_complete hp (Nat.le_of_succ_le hk), sub_depth_succ hk, pow_succ', sub_self]

theorem complete_depthBand_orthogonal {p D k l : ℕ} (hp : 0 < p)
    (hk : k + 1 ≤ D) (hl : l + 1 ≤ D) (hne : k ≠ l) :
    (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ) * depthBand p l (n : ℤ)) = 0 := by
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · simp_rw [depthBand_mul_of_lt _ _ hkl]
    rw [← Finset.mul_sum, sum_depthBand_complete hp hl, mul_zero]
  · simp_rw [mul_comm (depthBand p k _) (depthBand p l _), depthBand_mul_of_lt _ _ hlk]
    rw [← Finset.mul_sum, sum_depthBand_complete hp hk, mul_zero]

theorem complete_depthBand_sq {p D k : ℕ} (hp : 0 < p) (hk : k + 1 ≤ D) :
    (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ) ^ 2) =
      ((p : ℤ) - 1) * (p : ℤ) ^ (D - k) := by
  simp_rw [depthBand_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_depthPulse_complete hp hk,
    sum_depthPulse_complete hp (Nat.le_of_succ_le hk), sub_depth_succ hk, pow_succ']
  ring

private theorem sum_depthPulse_affine_Ico {p : ℕ} (hp : 0 < p) (A e t_0 J : ℕ) (u : ℤ) :
    (∑ t ∈ Finset.Ico t_0 (t_0 + J), depthPulse p e ((A : ℤ) * (t : ℤ) + u)) =
      (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ e) t_0 J u : ℤ) := by
  calc
    _ = (((Finset.Ico t_0 (t_0 + J)).filter
          (fun (t : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + u)).card : ℤ) := by
      simp only [depthPulse, ← Int.natCast_pow, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      exact congrArg (fun n : ℕ => (n : ℤ))
        (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card
          u (pow_pos hp e)).2.symm

/-- **`F11` & `F12` (`IdeasConvoContinued.pdf` p. 2 & p. 9 — Localized Clipped Affine Gram Diagonal & Cross-Term):**
    For `k < l`, `∑_{t ∈ [t_0, t_0+J)} B_{p,k}(At+u) B_{p,l}(At+u) = (p - 1)(p C_{p^{l+1}} - C_{p^l})`,
    explicitly retaining incomplete-frame leakage when `p^{l+1} ∤ A * J`! -/
theorem f11_f12_localized_affine_depthBand_gram {p : ℕ} (hp : 0 < p)
    (A t_0 J : ℕ) (u : ℤ) {k l : ℕ} (hkl : k < l) :
    (∑ t ∈ Finset.Ico t_0 (t_0 + J), depthBand p k ((A : ℤ) * (t : ℤ) + u) ^ 2) =
      (p : ℤ) * ((p : ℤ) - 2) *
        (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (k + 1)) t_0 J u : ℤ) +
        (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ k) t_0 J u : ℤ) ∧
    (∑ t ∈ Finset.Ico t_0 (t_0 + J),
      depthBand p k ((A : ℤ) * (t : ℤ) + u) * depthBand p l ((A : ℤ) * (t : ℤ) + u)) =
      ((p : ℤ) - 1) *
        ((p : ℤ) * (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (l + 1)) t_0 J u : ℤ) -
          (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ l) t_0 J u : ℤ)) := by
  refine ⟨?_, ?_⟩
  · simp_rw [depthBand_sq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_depthPulse_affine_Ico hp A (k + 1) t_0 J u,
      sum_depthPulse_affine_Ico hp A k t_0 J u]
  · simp_rw [depthBand_mul_of_lt _ _ hkl]
    rw [← Finset.mul_sum]
    unfold depthBand
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_depthPulse_affine_Ico hp A (l + 1) t_0 J u,
      sum_depthPulse_affine_Ico hp A l t_0 J u]

private theorem burauAt_length {R : Type*} [CommRing R] (t : R) :
    ∀ (k : ℕ) (ds : List R), (burauAt t k ds).length = ds.length
  | 0, ds => by rcases ds with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  | _ + 1, [] => rfl
  | k + 1, d :: rest => by simp only [burauAt, List.length_cons, burauAt_length t k rest]

private theorem burauAt_sum_invariant {R : Type*} [CommRing R] (t : R) :
    ∀ (k : ℕ) (ds : List R), (burauAt t k ds).sum = ds.sum
  | 0, ds => by
    rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp only [burauAt, burauHead3, List.sum_cons]; ring
  | _ + 1, [] => rfl
  | k + 1, d :: rest => by simp only [burauAt, List.sum_cons, burauAt_sum_invariant t k rest]

/-- **Multi-Strand Burau Braid Conservation, Involution, Yang–Baxter & Far Commutativity:** -/
theorem burauBraidWord_length_and_span_invariant {R : Type*} [CommRing R]
    (t : R) (word : List ℕ) (ds : List R) :
    (burauBraidWord t word ds).length = ds.length ∧
    (burauBraidWord t word ds).sum = ds.sum := by
  induction word generalizing ds with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨hlen, hsum⟩ := ih (burauAt t k ds)
    simp only [burauBraidWord, List.foldl_cons] at hlen hsum ⊢
    exact ⟨hlen.trans (burauAt_length t k ds), hsum.trans (burauAt_sum_invariant t k ds)⟩

private theorem burauAt_one_involution {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (ds : List R), burauAt (1 : R) k (burauAt (1 : R) k ds) = ds
  | 0, ds => by
    rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp only [burauAt, burauHead3]
      refine congrArg₂ List.cons (by ring)
        (congrArg₂ List.cons (by ring) (congrArg₂ List.cons (by ring) rfl))
  | _ + 1, [] => rfl
  | k + 1, d :: rest => by simp only [burauAt, burauAt_one_involution k rest]

private theorem burauAt_zero_comm_two_add {R : Type*} [CommRing R]
    (t : R) (m : ℕ) (ds : List R) :
    burauAt t 0 (burauAt t (m + 2) ds) = burauAt t (m + 2) (burauAt t 0 ds) := by
  rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, rest⟩⟩⟩
  · rfl
  · rfl
  · cases m <;> rfl
  · cases m with
    | zero =>
      rcases rest with _ | ⟨d₄, _ | ⟨d₅, tail⟩⟩
      · rfl
      · rfl
      · simp only [burauAt, burauHead3]
        refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons (by ring) rfl))
    | succ _ => rfl

private theorem burauAt_comm_of_dist_ge_two {R : Type*} [CommRing R] (t : R) :
    ∀ (k m : ℕ) (ds : List R),
      burauAt t k (burauAt t (k + (m + 2)) ds) = burauAt t (k + (m + 2)) (burauAt t k ds)
  | 0, m, ds => by rw [Nat.zero_add]; exact burauAt_zero_comm_two_add t m ds
  | _ + 1, _, [] => rfl
  | k + 1, m, d :: rest => by
    have h_idx : k + 1 + (m + 2) = (k + (m + 2)) + 1 := by ring
    rw [h_idx]
    simp only [burauAt]
    exact congrArg (d :: ·) (burauAt_comm_of_dist_ge_two t k m rest)

private theorem burauAt_yang_baxter {R : Type*} [CommRing R] (t : R) :
    ∀ (k : ℕ) (ds : List R),
      k + 4 ≤ ds.length →
      burauAt t k (burauAt t (k + 1) (burauAt t k ds)) =
        burauAt t (k + 1) (burauAt t k (burauAt t (k + 1) ds))
  | 0, d₁ :: d₂ :: d₃ :: d₄ :: rest, _ => by
    simp only [burauAt, burauHead3]
    refine congrArg₂ List.cons (by ring)
      (congrArg₂ List.cons (by ring)
        (congrArg₂ List.cons (by ring)
          (congrArg₂ List.cons (by ring) rfl)))
  | 0, [], h | 0, [_], h | 0, [_, _], h | 0, [_, _, _], h => by
    simp only [List.length_cons, List.length_nil] at h; linarith
  | _ + 1, [], h => by
    simp only [List.length_nil] at h; linarith
  | k + 1, d :: rest, h => by
    simp only [List.length_cons] at h
    simp only [burauAt]
    exact congrArg (d :: ·) (burauAt_yang_baxter t k rest (by linarith))

theorem burauAt_involution_yang_baxter_and_far_comm {R : Type*} [CommRing R]
    (t : R) (k m : ℕ) (ds : List R) :
    burauAt (1 : R) k (burauAt (1 : R) k ds) = ds ∧
    burauAt t k (burauAt t (k + (m + 2)) ds) = burauAt t (k + (m + 2)) (burauAt t k ds) ∧
    (k + 4 ≤ ds.length →
      burauAt t k (burauAt t (k + 1) (burauAt t k ds)) =
        burauAt t (k + 1) (burauAt t k (burauAt t (k + 1) ds))) :=
  ⟨burauAt_one_involution k ds,
   burauAt_comm_of_dist_ge_two t k m ds,
   burauAt_yang_baxter t k ds⟩

private theorem listQuadraticEnergy_burauAt_one {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (ds : List R),
      listQuadraticEnergy (burauAt (1 : R) k ds) =
        listQuadraticEnergy ds + localBurauEnergyDelta k ds
  | 0, ds => by
    rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, rest⟩⟩⟩
    · simp [burauAt, burauHead3, listQuadraticEnergy, localBurauEnergyDelta]
    · simp [burauAt, burauHead3, listQuadraticEnergy, localBurauEnergyDelta]
    · simp [burauAt, burauHead3, listQuadraticEnergy, localBurauEnergyDelta]
    · simp only [burauAt, burauHead3, listQuadraticEnergy, localBurauEnergyDelta,
        List.map_cons, List.sum_cons]; ring
  | _ + 1, [] => by simp [burauAt, listQuadraticEnergy, localBurauEnergyDelta]
  | k + 1, d :: rest => by
    have ih := listQuadraticEnergy_burauAt_one k rest
    unfold listQuadraticEnergy at ih ⊢
    simp only [burauAt, localBurauEnergyDelta, List.map_cons, List.sum_cons]
    rw [ih]; ring

private theorem listQuadraticEnergy_burauBraidWord_one {R : Type*} [CommRing R]
    (word : List ℕ) (ds : List R) :
    listQuadraticEnergy (burauBraidWord (1 : R) word ds) =
      listQuadraticEnergy ds + braidWordEnergyDelta word ds := by
  induction word generalizing ds with
  | nil => simp [burauBraidWord, braidWordEnergyDelta]
  | cons k ks ih =>
    simp only [burauBraidWord, List.foldl_cons, braidWordEnergyDelta] at ih ⊢
    rw [ih (burauAt (1 : R) k ds), listQuadraticEnergy_burauAt_one k ds]; ring

private theorem coalesceAt_sum_and_quadratic_energy {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (ds : List R),
      (coalesceAt k ds).sum = ds.sum ∧
      listQuadraticEnergy (coalesceAt k ds) =
        listQuadraticEnergy ds + localCoalesceEnergyGain k ds
  | 0, ds => by
    rcases ds with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
    · simp [coalesceAt, listQuadraticEnergy, localCoalesceEnergyGain]
    · simp [coalesceAt, listQuadraticEnergy, localCoalesceEnergyGain]
    · simp only [coalesceAt, listQuadraticEnergy, localCoalesceEnergyGain,
        List.sum_cons, List.map_cons]; exact ⟨by ring, by ring⟩
  | _ + 1, [] => by simp [coalesceAt, listQuadraticEnergy, localCoalesceEnergyGain]
  | k + 1, d :: rest => by
    obtain ⟨h_sum, h_energy⟩ := coalesceAt_sum_and_quadratic_energy k rest
    unfold listQuadraticEnergy at h_energy ⊢
    simp only [coalesceAt, localCoalesceEnergyGain, List.sum_cons, List.map_cons]
    rw [h_sum, h_energy]; exact ⟨rfl, by ring⟩

private theorem X_pow_deriv2_add_deriv1_eval_one (d : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ d).derivative.derivative.eval 1 +
    ((Polynomial.X : Polynomial ℤ) ^ d).derivative.eval 1 = (d : ℤ) ^ 2 := by
  rcases d with _ | _ | n
  · simp
  · simp
  · simp only [Polynomial.derivative_X_pow_succ, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    push_cast; ring

private theorem listQuadraticEnergy_cons {R : Type*} [CommRing R] (x : R) (xs : List R) :
    listQuadraticEnergy (x :: xs) = x ^ 2 + listQuadraticEnergy xs :=
  rfl

private theorem adjacentStepList_quadraticEnergy_eq_gapStepPolyG_deriv :
    ∀ xs : List ℕ,
      listQuadraticEnergy (List.map (fun d : ℕ => (d : ℤ))
        (ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList xs)) =
        (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.derivative.eval 1 +
        (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.eval 1
  | [] => by simp [ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList,
      ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG, listQuadraticEnergy]
  | [_] => by simp [ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList,
      ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG, listQuadraticEnergy]
  | x :: y :: xs => by
    have ih := adjacentStepList_quadraticEnergy_eq_gapStepPolyG_deriv (y :: xs)
    simp only [ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList,
      ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG,
      List.map_cons, listQuadraticEnergy_cons, Polynomial.derivative_add, Polynomial.eval_add]
    rw [ih, ← X_pow_deriv2_add_deriv1_eval_one (y - x)]
    ring

/-- **Quadratic Energy Crossing Law, Coalescence Gain & Polynomial Derivative Bridge (`Step231`):** -/
theorem burau_energy_crossing_coalescence_and_derivative_bridge
    (word : List ℕ) (k : ℕ) (ds : List ℤ) (xs : List ℕ) :
    listQuadraticEnergy (burauBraidWord (1 : ℤ) word ds) =
      listQuadraticEnergy ds + braidWordEnergyDelta word ds ∧
    listQuadraticEnergy (coalesceAt k ds) =
      listQuadraticEnergy ds + localCoalesceEnergyGain k ds ∧
    listQuadraticEnergy ((ExactSpecies.ExactSpecies_canonicalDefinitions.adjacentStepList xs).map (fun d => (d : ℤ))) =
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.derivative.eval 1 +
      (ExactSpecies.ExactSpecies_canonicalDefinitions.gapStepPolyG xs).derivative.eval 1 := by
  have hcast : ∀ L : List ℕ, (L.map (fun d => (d : ℤ))) = List.map (fun d : ℕ => (d : ℤ)) L := by
    intro L; induction L with | nil => rfl | cons _ tl ih => exact congrArg _ ih
  refine ⟨listQuadraticEnergy_burauBraidWord_one word ds,
    (coalesceAt_sum_and_quadratic_energy k ds).2, ?_⟩
  rw [hcast]
  exact adjacentStepList_quadraticEnergy_eq_gapStepPolyG_deriv xs

private theorem repeatStepList_sum_and_energy (q : ℕ) (ds : List ℤ) :
    (repeatStepList q ds).sum = (q : ℤ) * ds.sum ∧
    listQuadraticEnergy (repeatStepList q ds) = (q : ℤ) * listQuadraticEnergy ds := by
  induction q with
  | zero => simp [repeatStepList, listQuadraticEnergy]
  | succ k ih =>
    unfold listQuadraticEnergy at ih ⊢
    simp only [repeatStepList, List.sum_append, List.map_append, ih.1, ih.2]
    push_cast; exact ⟨by ring, by ring⟩

private theorem coalesceSchedule_sum_and_energy (indices : List ℕ) (ds : List ℤ) :
    (coalesceSchedule indices ds).sum = ds.sum ∧
    listQuadraticEnergy (coalesceSchedule indices ds) =
      listQuadraticEnergy ds + coalesceScheduleEnergyGain indices ds := by
  induction indices generalizing ds with
  | nil => simp [coalesceSchedule, coalesceScheduleEnergyGain]
  | cons k ks ih =>
    obtain ⟨hs, he⟩ := ih (coalesceAt k ds)
    obtain ⟨hc_s, hc_e⟩ := coalesceAt_sum_and_quadratic_energy k ds
    simp only [coalesceSchedule, List.foldl_cons, coalesceScheduleEnergyGain] at hs he ⊢
    rw [hs, hc_s, he, hc_e]
    exact ⟨rfl, by ring⟩

/-- **`P_n+1` Part II Version 14 (`Step22` & `Step24` Part 1): Unbounded `W_n → P_{n+1} * W_n` Primorial-Burau Span & Energy Laws:** -/
theorem primorialBurauStage_tower_and_cyclic_energy_laws
    (t : ℤ) (q : ℕ) (braidWord strikeIndices : List ℕ)
    (stages : List PrimorialStageSpec) (d₀ d_last d : ℤ) (ds rest : List ℤ) :
    (primorialBurauStage t q braidWord strikeIndices ds).sum = (q : ℤ) * ds.sum ∧
    listQuadraticEnergy (primorialBurauStage 1 q braidWord strikeIndices ds) =
      (q : ℤ) * listQuadraticEnergy ds +
      braidWordEnergyDelta braidWord (repeatStepList q ds) +
      coalesceScheduleEnergyGain strikeIndices (burauBraidWord 1 braidWord (repeatStepList q ds)) ∧
    (coalesceCyclicHead (d₀ :: d_last :: rest)).sum = (d₀ :: d_last :: rest).sum ∧
    listQuadraticEnergy (coalesceCyclicHead (d₀ :: d_last :: rest)) =
      listQuadraticEnergy (d₀ :: d_last :: rest) + 2 * d₀ * d_last ∧
    (runPrimorialTower t stages ds).sum = (stages.map (fun s => (s.q : ℤ))).prod * ds.sum ∧
    (d ∈ ds → d ^ 2 ≤ listQuadraticEnergy ds) := by
  have hstage_sum : ∀ (t' : ℤ) (q' : ℕ) (bw si : List ℕ) (xs : List ℤ),
      (primorialBurauStage t' q' bw si xs).sum = (q' : ℤ) * xs.sum := by
    intro t' q' bw si xs
    unfold primorialBurauStage
    rw [(coalesceSchedule_sum_and_energy si _).1,
      (burauBraidWord_length_and_span_invariant t' bw _).2,
      (repeatStepList_sum_and_energy q' xs).1]
  refine ⟨hstage_sum t q braidWord strikeIndices ds, ?_, ?_, ?_, ?_, ?_⟩
  · unfold primorialBurauStage
    rw [(coalesceSchedule_sum_and_energy strikeIndices _).2,
      listQuadraticEnergy_burauBraidWord_one braidWord (repeatStepList q ds),
      (repeatStepList_sum_and_energy q ds).2]
  · simp only [coalesceCyclicHead, List.sum_cons]; ring
  · unfold listQuadraticEnergy
    simp only [coalesceCyclicHead, List.map_cons, List.sum_cons]; ring
  · induction stages generalizing ds with
    | nil => simp [runPrimorialTower]
    | cons s rs ih =>
      simp only [runPrimorialTower, List.map_cons, List.prod_cons]
      rw [ih, hstage_sum]; ring
  · intro hd
    have hnonneg : ∀ xs : List ℤ, 0 ≤ listQuadraticEnergy xs := by
      intro xs
      induction xs with
      | nil => simp [listQuadraticEnergy]
      | cons x xs' ihx =>
        rw [listQuadraticEnergy_cons]
        linarith [sq_nonneg x]
    induction ds with
    | nil => cases hd
    | cons x xs' ihx =>
      rw [listQuadraticEnergy_cons]
      rcases List.mem_cons.mp hd with rfl | hmem
      · linarith [hnonneg xs']
      · linarith [ihx hmem, sq_nonneg x]

private theorem stepTDMBurauState_read {m : ℕ} (hm : 0 < m) (x h : ℕ) :
    stepTDMBurauState m h (readTDMBurauState m x) = readTDMBurauState m (x + h) := by
  unfold stepTDMBurauState readTDMBurauState
  dsimp only
  set q' := x / m + (x % m + h) / m
  set r' := (x % m + h) % m
  have hr'_lt : r' < m := Nat.mod_lt _ hm
  have hxh : x + h = r' + m * q' := by
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod (x % m + h) m
    dsimp only [q', r']
    linarith [mul_add m (x / m) ((x % m + h) / m)]
  have hdiv : (x + h) / m = q' := by
    rw [hxh, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_zero_iff.mpr (Or.inr hr'_lt), zero_add]
  have hmod : (x + h) % m = r' := by
    rw [hxh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr'_lt]
  rw [hdiv, hmod]

/-- **TDM Carry Chain & Fibonacci Shell Offset Transport (`Step229.tdmCarry_chain` & `Step231.reflectedShift_tdmCarry`):** -/
theorem tdmCarry_chain_and_fibShell_shift {m F s a x : ℕ} (hm : 0 < m) (ha : a ≤ 2 * F) (steps : List ℕ) :
    steps.foldl (fun st h => stepTDMBurauState m h st) (readTDMBurauState m x) =
      readTDMBurauState m (x + steps.sum) ∧
    stepTDMBurauState m (2 * s) (readTDMBurauState m (2 * F - a)) =
      readTDMBurauState m (2 * (F + s) - a) := by
  refine ⟨?_, ?_⟩
  · induction steps generalizing x with
    | nil => simp
    | cons h rs ih =>
      rw [List.foldl_cons, stepTDMBurauState_read hm x h, ih, List.sum_cons, Nat.add_assoc]
  · rw [stepTDMBurauState_read hm (2 * F - a) (2 * s)]
    congr 1
    rw [← Nat.sub_add_comm ha, mul_add]

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
