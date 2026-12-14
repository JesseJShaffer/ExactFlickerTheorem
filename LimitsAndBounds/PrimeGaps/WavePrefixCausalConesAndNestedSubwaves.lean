module

public import FlickerWaveform.WaveSegmentDefinition
public import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves

@[expose] public section

open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules (lpfOf lpfCofactor)
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource (uniqueStruckCopyMod)

/-! ### Part 1: `Wave 0 = Prefix` & All Four Universal Causal Interference Cones -/

/-- `0`-indexed (`[wA, (w+1)A)`) and `1`-indexed (`[wA+1, (w+1)A]`) wave coordinates (`Wave 0 = Prefix`),
    plus the leaky `1`-based prefix indexing (`W2W-GUARD-01`). -/
def waveIndex0 (A x : ℕ) : ℕ := x / A
def waveIndex1 (A x : ℕ) : ℕ := (x - 1) / A
def waveGridFinset1 (A w : ℕ) : Finset ℕ := Finset.Icc (w * A + 1) ((w + 1) * A)
def waveIndex1BasedPrefix (A x : ℕ) : ℕ := (x - 1) / A + 1

theorem wave0_is_prefix_iff {A x : ℕ} (hA : 0 < A) :
    (waveIndex0 A x = 0 ↔ x < A) ∧ (1 ≤ x → (waveIndex1 A x = 0 ↔ x ≤ A)) := by
  unfold waveIndex0 waveIndex1
  refine ⟨by rw [Nat.div_eq_zero_iff]; exact ⟨fun h => h.resolve_left (by linarith), Or.inr⟩, fun hx1 => ?_⟩
  rw [Nat.div_eq_zero_iff]; have hsub := Nat.sub_add_cancel hx1
  exact ⟨fun h => by have := h.resolve_left (by linarith); linarith, fun _ => Or.inr (by linarith)⟩

theorem mem_waveGridFinset_iff_waveIndex {A w x : ℕ} (hA : 0 < A) :
    (x ∈ waveGridFinset A w ↔ waveIndex0 A x = w) ∧
    (1 ≤ x → (x ∈ waveGridFinset1 A w ↔ waveIndex1 A x = w)) := by
  have h0 : ∀ y : ℕ, y ∈ waveGridFinset A w ↔ waveIndex0 A y = w := fun y => by
    unfold waveGridFinset waveIndex0; rw [Finset.mem_Ico]
    refine ⟨fun ⟨hlo, hhi⟩ => ?_, fun hw => ?_⟩
    · have h1 := (Nat.le_div_iff_mul_le hA).mpr hlo; have h2 := (Nat.div_lt_iff_lt_mul hA).mpr hhi; linarith
    · have hdm : w * A + y % A = y := by rw [mul_comm, ← hw]; exact Nat.div_add_mod y A
      have hlt := Nat.mod_lt y hA; have hexp : (w + 1) * A = w * A + A := by ring
      exact ⟨Nat.le.intro hdm, by linarith⟩
  refine ⟨h0 x, fun hx1 => ?_⟩
  have hsub := Nat.sub_add_cancel hx1; have hy := h0 (x - 1)
  unfold waveGridFinset waveIndex0 at hy; unfold waveGridFinset1 waveIndex1
  rw [Finset.mem_Ico] at hy; rw [Finset.mem_Icc, ← hy]
  exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩

/-- General `0`-indexed multiplicative causal cone (`w ↦ [k * w, k * (w + 1) - 1]`). -/
theorem multiplicative_cone_waveIndex0 {A w k x : ℕ}
    (hA : 0 < A) (hk : 0 < k) (hlo : w * A ≤ x) (hhi : x < (w + 1) * A) :
    k * w ≤ waveIndex0 A (k * x) ∧ waveIndex0 A (k * x) ≤ k * (w + 1) - 1 := by
  unfold waveIndex0
  have hlo' : (k * w) * A ≤ k * x := by rw [mul_assoc]; exact Nat.mul_le_mul_left k hlo
  have hhi' : k * x < (k * (w + 1)) * A := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hhi hk
  have hlt := (Nat.div_lt_iff_lt_mul hA).mpr hhi'
  have hsub := Nat.sub_add_cancel (show 1 ≤ k * (w + 1) by nlinarith)
  exact ⟨(Nat.le_div_iff_mul_le hA).mpr hlo', by linarith⟩

/-- General `1`-indexed multiplicative causal cone (`w ↦ [k * w, k * (w + 1) - 1]`). -/
theorem multiplicative_cone_waveIndex1 {A w k x : ℕ}
    (hA : 0 < A) (hk : 0 < k) (hlo : w * A + 1 ≤ x) (hhi : x ≤ (w + 1) * A) :
    k * w ≤ waveIndex1 A (k * x) ∧ waveIndex1 A (k * x) ≤ k * (w + 1) - 1 := by
  unfold waveIndex1
  have hlo' : (k * w) * A + 1 ≤ k * x := by have := Nat.mul_le_mul_left k hlo; nlinarith
  have hkx_sub := Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 _) hlo')
  have hhi' : k * x ≤ (k * (w + 1)) * A := by rw [mul_assoc]; exact Nat.mul_le_mul_left k hhi
  have hlt := (Nat.div_lt_iff_lt_mul hA).mpr (by linarith : k * x - 1 < (k * (w + 1)) * A)
  have hsub := Nat.sub_add_cancel (show 1 ≤ k * (w + 1) by nlinarith)
  exact ⟨(Nat.le_div_iff_mul_le hA).mpr (by linarith), by linarith⟩

/-- Cone 1 (`k = 2` Doubling): `w ↦ {2w, 2w + 1}`, so `Wave 2 → {4, 5}` with zero hits on `Wave 3`. -/
theorem doubling_cone_and_wave2_misses_wave3 {A w x : ℕ} (hA : 0 < A) :
    (w * A ≤ x → x < (w + 1) * A → waveIndex0 A (2 * x) = 2 * w ∨ waveIndex0 A (2 * x) = 2 * w + 1) ∧
    (w * A + 1 ≤ x → x ≤ (w + 1) * A → waveIndex1 A (2 * x) = 2 * w ∨ waveIndex1 A (2 * x) = 2 * w + 1) ∧
    (2 * A ≤ x → x < 3 * A → (waveIndex0 A (2 * x) = 4 ∨ waveIndex0 A (2 * x) = 5) ∧ waveIndex0 A (2 * x) ≠ 3) ∧
    (2 * A + 1 ≤ x → x ≤ 3 * A → (waveIndex1 A (2 * x) = 4 ∨ waveIndex1 A (2 * x) = 5) ∧ waveIndex1 A (2 * x) ≠ 3) := by
  have hpair : ∀ v y : ℕ, 2 * v ≤ y ∧ y ≤ 2 * (v + 1) - 1 → y = 2 * v ∨ y = 2 * v + 1 := fun v y ⟨h1, h2⟩ => by
    rw [show 2 * (v + 1) - 1 = 2 * v + 1 by rw [show 2 * (v + 1) = (2 * v + 1) + 1 by ring, Nat.add_sub_cancel]] at h2
    exact (eq_or_lt_of_le h1).elim (fun e => Or.inl e.symm) (fun h => Or.inr (by linarith))
  have h0 : ∀ v : ℕ, v * A ≤ x → x < (v + 1) * A → waveIndex0 A (2 * x) = 2 * v ∨ waveIndex0 A (2 * x) = 2 * v + 1 :=
    fun v a b => hpair v _ (multiplicative_cone_waveIndex0 hA (by norm_num : 0 < 2) a b)
  have h1 : ∀ v : ℕ, v * A + 1 ≤ x → x ≤ (v + 1) * A → waveIndex1 A (2 * x) = 2 * v ∨ waveIndex1 A (2 * x) = 2 * v + 1 :=
    fun v a b => hpair v _ (multiplicative_cone_waveIndex1 hA (by norm_num : 0 < 2) a b)
  exact ⟨h0 w, h1 w,
    fun a b => let h := h0 2 a (by linarith); ⟨by simpa using h, by rcases h with h | h <;> linarith⟩,
    fun a b => let h := h1 2 a (by linarith); ⟨by simpa using h, by rcases h with h | h <;> linarith⟩⟩

/-- `W2W-GUARD-01`: Under `1`-based prefix indexing (`A = 6`), `x = 7 ∈ Wave_2 = [7, 12]`
    maps to `2 * 7 = 14 ∈ Wave_3 = [13, 18]`, proving `1`-based prefix breaks `Wave 2 ↛ Wave 3`. -/
theorem one_based_prefix_leak_counterexample :
    7 ∈ Finset.Icc ((2 - 1) * 6 + 1) (2 * 6) ∧ waveIndex1BasedPrefix 6 7 = 2 ∧
    2 * 7 ∈ Finset.Icc ((3 - 1) * 6 + 1) (3 * 6) ∧ waveIndex1BasedPrefix 6 (2 * 7) = 3 :=
  ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, rfl, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Cone 2 (Odd `k = 3`): `w ↦ [3 * w, 3 * w + 2]` on both `0`-indexed and `1`-indexed waves. -/
theorem odd_tripling_cone {A w x : ℕ} (hA : 0 < A) :
    (w * A ≤ x → x < (w + 1) * A → 3 * w ≤ waveIndex0 A (3 * x) ∧ waveIndex0 A (3 * x) ≤ 3 * w + 2) ∧
    (w * A + 1 ≤ x → x ≤ (w + 1) * A → 3 * w ≤ waveIndex1 A (3 * x) ∧ waveIndex1 A (3 * x) ≤ 3 * w + 2) := by
  have hsub : 3 * (w + 1) - 1 = 3 * w + 2 := by
    rw [show 3 * (w + 1) = (3 * w + 2) + 1 by ring, Nat.add_sub_cancel]
  exact ⟨fun a b => by simpa [hsub] using multiplicative_cone_waveIndex0 hA (by norm_num : 0 < 3) a b,
    fun a b => by simpa [hsub] using multiplicative_cone_waveIndex1 hA (by norm_num : 0 < 3) a b⟩

/-- Cone 3 (Rough `k = q_next`): `w ↦ [q_next * w, q_next * (w + 1) - 1]`. -/
theorem rough_multiplier_cone {A w q_next x : ℕ} (hA : 0 < A) (hq : 0 < q_next) :
    (w * A ≤ x → x < (w + 1) * A → q_next * w ≤ waveIndex0 A (q_next * x) ∧ waveIndex0 A (q_next * x) ≤ q_next * (w + 1) - 1) ∧
    (w * A + 1 ≤ x → x ≤ (w + 1) * A → q_next * w ≤ waveIndex1 A (q_next * x) ∧ waveIndex1 A (q_next * x) ≤ q_next * (w + 1) - 1) :=
  ⟨multiplicative_cone_waveIndex0 hA hq, multiplicative_cone_waveIndex1 hA hq⟩

/-- Cone 4 (Quadratic Square-Cutoff LPF Silence Cone) on `0`-indexed and `1`-indexed waves. -/
theorem quadratic_lpf_silence_cone {A w p m : ℕ} (hA : 0 < A) (hw : 1 ≤ w) :
    (w * A ≤ p → p ≤ m → w * w * A ≤ waveIndex0 A (p * m) ∧ A ≤ waveIndex0 A (p * m)) ∧
    (w * A + 1 ≤ p → p ≤ m → w * w * A + 2 * w ≤ waveIndex1 A (p * m) ∧ A + 2 ≤ waveIndex1 A (p * m)) := by
  have hww : 1 ≤ w * w := Nat.mul_pos hw hw
  refine ⟨fun hp hpm => ?_, fun hp hpm => ?_⟩
  · have hge := (Nat.le_div_iff_mul_le hA).mpr
      ((show (w * w * A) * A = (w * A) * (w * A) by ring) ▸ Nat.mul_le_mul hp (hp.trans hpm))
    exact ⟨hge, (Nat.le_mul_of_pos_left A hww).trans hge⟩
  · have hmul : (w * w * A + 2 * w) * A + 1 ≤ p * m :=
      (show (w * w * A + 2 * w) * A + 1 = (w * A + 1) * (w * A + 1) by ring) ▸ Nat.mul_le_mul hp (hp.trans hpm)
    have hsub := Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 _) hmul)
    have hge := (Nat.le_div_iff_mul_le hA).mpr (by linarith : (w * w * A + 2 * w) * A ≤ p * m - 1)
    have hA2 : A + 2 ≤ w * w * A + 2 * w := by have := Nat.le_mul_of_pos_left A hww; linarith
    exact ⟨hge, hA2.trans hge⟩

/-- Every composite in `Wave 1 .. Wave (A - 1)` has `LPF(n) < A` (`Wave 0`-only!). -/
theorem composite_in_waves_1_to_A_sub_1_lpf_lt_A {A n : ℕ}
    (hA : 2 ≤ A) (hlo : 1 ≤ waveIndex0 A n) (hhi : waveIndex0 A n ≤ A - 1) (hnp : ¬ Nat.Prime n) :
    lpfOf n < A ∧ waveIndex0 A (lpfOf n) = 0 := by
  have hA_pos : 0 < A := by linarith
  have hAn : A ≤ n := by have := (Nat.le_div_iff_mul_le hA_pos).mp hlo; linarith
  obtain ⟨_, hp_le_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor ⟨hA.trans hAn, hnp⟩
  have hlt : lpfOf n < A := by
    by_contra hge
    have hcone := (quadratic_lpf_silence_cone hA_pos le_rfl).1
      (by linarith [Nat.le_of_not_gt hge] : 1 * A ≤ lpfOf n) hp_le_cof
    rw [LPFownershipRules.lpfOf_mul_lpfCofactor] at hcone
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ A); linarith [hcone.2]
  exact ⟨hlt, (wave0_is_prefix_iff hA_pos).1.mpr hlt⟩

/-- Every composite in `Wave m` has LPF source-wave `w_src` obeying
    `w_src * w_src * A ≤ m` and `w_src ≤ Nat.sqrt (m / A)`. -/
theorem composite_in_wave_m_lpf_source_wave_bound {A m n : ℕ}
    (hA : 0 < A) (hn2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (hm : waveIndex0 A n = m) :
    let w_src := waveIndex0 A (lpfOf n)
    w_src * w_src * A ≤ m ∧ w_src ≤ Nat.sqrt (m / A) := by
  dsimp only; set w_src := waveIndex0 A (lpfOf n)
  obtain ⟨_, hp_le_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor ⟨hn2, hnp⟩
  have hwA_le : w_src * A ≤ lpfOf n := by simpa [w_src, waveIndex0, mul_comm] using Nat.mul_div_le (lpfOf n) A
  have hmul : (w_src * w_src * A) * A ≤ n :=
    (show (w_src * w_src * A) * A = (w_src * A) * (w_src * A) by ring) ▸
      (Nat.mul_le_mul hwA_le (hwA_le.trans hp_le_cof)).trans (LPFownershipRules.lpfOf_mul_lpfCofactor n).le
  have hle_m : w_src * w_src * A ≤ m := hm ▸ (Nat.le_div_iff_mul_le hA).mpr hmul
  exact ⟨hle_m, Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hA).mpr hle_m)⟩

/-! ### Part 2: Exact 3-Regime Phase-Straddle & Offset-Spectrum Identity (`R39A-LEAN-01`) -/

/-- Exact count of offset framings `δ ∈ [0, A)` fitting a full wave inside `(p1, p1 + Δ)`. -/
def offsetObstructedCount (A Δ : ℕ) : ℕ := min A (Δ - A)

private theorem dvd_sub_of_mod_eq {m x y : ℕ} (hle : x ≤ y) (heq : x % m = y % m) : m ∣ y - x := by
  have h1 := Nat.div_add_mod x m; have h2 := Nat.div_add_mod y m; have hs := Nat.sub_add_cancel hle
  have hq : m * (y / m - x / m) + m * (x / m) = m * (y / m) := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_div_right hle)]
  exact ⟨y / m - x / m, by linarith⟩

theorem offsetWaveFitsInGap_bounded_iff {A p1 Δ δ : ℕ} (hA : 0 < A) :
    (∃ t ≤ (p1 + Δ) / A, p1 < t * A + δ + 1 ∧ t * A + δ + A < p1 + Δ) ↔
      (∃ t : ℕ, p1 < t * A + δ + 1 ∧ t * A + δ + A < p1 + Δ) :=
  ⟨fun ⟨t, _, h1, h2⟩ => ⟨t, h1, h2⟩,
   fun ⟨t, h1, h2⟩ => ⟨t, (Nat.le_div_iff_mul_le hA).mpr (by linarith), h1, h2⟩⟩

private theorem mod_injOn_Ico {A p1 k : ℕ} (hk : k ≤ A) :
    Set.InjOn (fun m => m % A) (↑(Finset.Ico p1 (p1 + k)) : Set ℕ) := by
  intro m1 hm1 m2 hm2 heq; rw [Finset.mem_coe, Finset.mem_Ico] at hm1 hm2
  wlog hle : m1 ≤ m2 generalizing m1 m2
  · exact (this hm2 hm1 heq.symm (Nat.le_of_not_ge hle)).symm
  have hs := Nat.sub_add_cancel hle; have hdvd := dvd_sub_of_mod_eq hle heq
  have hz : m2 - m1 = 0 := by
    by_contra hne
    exact (Nat.not_le_of_gt (by linarith : m2 - m1 < A)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
  linarith

/-- Exact constructive offset-spectrum count identity (`R39A-LEAN-01`, fully constructive). -/
theorem card_offsetObstructed_eq_min {A p1 Δ : ℕ} (hA : 0 < A) :
    ((Finset.range A).filter (fun δ =>
      ∃ t ≤ (p1 + Δ) / A, p1 < t * A + δ + 1 ∧ t * A + δ + A < p1 + Δ)).card =
      offsetObstructedCount A Δ := by
  have hF_eq : (Finset.range A).filter (fun δ =>
      ∃ t ≤ (p1 + Δ) / A, p1 < t * A + δ + 1 ∧ t * A + δ + A < p1 + Δ) =
      (Finset.Ico p1 (p1 + (Δ - A))).image (fun m => m % A) := by
    ext δ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
    refine ⟨fun ⟨hδA, t, _, hlo, hhi⟩ => ?_, fun ⟨m, ⟨hm_lo, hm_hi⟩, hm_eq⟩ => ?_⟩
    · have hsub := Nat.sub_add_cancel (by linarith : A ≤ Δ)
      exact ⟨t * A + δ, ⟨by linarith, by linarith⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hδA]⟩
    · subst hm_eq
      have hA_lt : A < Δ := by
        by_contra hle; rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hle), add_zero] at hm_hi; linarith
      have hsub := Nat.sub_add_cancel (le_of_lt hA_lt)
      have hdm : (m / A) * A + m % A = m := by rw [mul_comm]; exact Nat.div_add_mod m A
      exact ⟨Nat.mod_lt m hA, m / A, Nat.div_le_div_right (by linarith), by linarith, by linarith⟩
  rw [hF_eq]; unfold offsetObstructedCount
  rcases le_total A (Δ - A) with hle | hle
  · rw [min_eq_left hle]
    have hsub_rng : ∀ s : Finset ℕ, s.image (fun m => m % A) ⊆ Finset.range A := fun s r hr => by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (Nat.mod_lt m hA)
    have hA_eq := Finset.eq_of_subset_of_card_le (hsub_rng (Finset.Ico p1 (p1 + A)))
      (by rw [Finset.card_image_of_injOn (mod_injOn_Ico le_rfl), Nat.card_Ico, Nat.add_sub_cancel_left, Finset.card_range])
    have hsub_img := Finset.image_subset_image (f := fun m => m % A)
      (Finset.Ico_subset_Ico_right (a := p1) (Nat.add_le_add_left hle p1))
    rw [Finset.Subset.antisymm (hsub_rng _) (hA_eq ▸ hsub_img), Finset.card_range]
  · rw [min_eq_right hle, Finset.card_image_of_injOn (mod_injOn_Ico hle), Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Exact 3-regime trichotomy for `offsetObstructedCount A Δ`. -/
theorem offsetObstructedCount_three_regimes (A Δ : ℕ) :
    (Δ ≤ A → offsetObstructedCount A Δ = 0) ∧
    (A < Δ → Δ < 2 * A → offsetObstructedCount A Δ = Δ - A ∧ 0 < offsetObstructedCount A Δ ∧
      offsetObstructedCount A Δ < A) ∧
    (2 * A ≤ Δ → offsetObstructedCount A Δ = A) := by
  unfold offsetObstructedCount
  refine ⟨fun hle => by rw [Nat.sub_eq_zero_of_le hle, min_eq_right (Nat.zero_le A)],
    fun hlo hhi => ?_, fun hge => by have := Nat.sub_add_cancel (by linarith : A ≤ Δ); exact min_eq_left (by linarith)⟩
  have hsub := Nat.sub_add_cancel (le_of_lt hlo); have hlt : Δ - A < A := by linarith
  rw [min_eq_right (le_of_lt hlt)]; exact ⟨rfl, by linarith, hlt⟩

/-- Composite-anchor `0`-indexed vs `1`-indexed dead-wave equivalence. -/
theorem composite_anchor_dead_wave_0_iff_1 {A t : ℕ}
    (hA4 : 4 ≤ A) (hnpA : ¬ Nat.Prime A) (ht : 1 ≤ t) :
    (∀ x ∈ Finset.Ico (t * A) ((t + 1) * A), ¬ Nat.Prime x) ↔
      (∀ x ∈ Finset.Icc (t * A + 1) ((t + 1) * A), ¬ Nat.Prime x) := by
  have hmul_np : ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (k * A) := fun k _ hp =>
    (hp.eq_one_or_self_of_dvd A (dvd_mul_left A k)).elim (fun h1 => by linarith) (fun hs => hnpA (hs ▸ hp))
  refine ⟨fun h0 x hx => ?_, fun h1 x hx => ?_⟩
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
    exact (eq_or_lt_of_le hhi).elim (fun e => e ▸ hmul_np (t + 1) (by linarith))
      (fun hlt => h0 x (Finset.mem_Ico.mpr ⟨by linarith, hlt⟩))
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    exact (eq_or_lt_of_le hlo).elim (fun e => e ▸ hmul_np t ht)
      (fun hgt => h1 x (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hgt, le_of_lt hhi⟩))

/-! ### Part 3: Nested Subwave Equivalence (`W ∣ A`) & `#019` Exact 2-Copy Twin Erasure -/

def macroWaveDead (A j : ℕ) : Prop := ∀ x ∈ Finset.Ico (j * A) ((j + 1) * A), ¬ Nat.Prime x
def subWaveDead (W u : ℕ) : Prop := ∀ x ∈ Finset.Ico (u * W) ((u + 1) * W), ¬ Nat.Prime x
def deadSubwaveCount (A W j : ℕ) : ℕ :=
  ((Finset.range (A / W)).filter (fun c =>
    ((Finset.Ico ((j * (A / W) + c) * W) ((j * (A / W) + c + 1) * W)).filter Nat.Prime).card = 0)).card

/-- Constructive `(bestRun, curRun)` fold for maximal consecutive `true` run on `0 .. n - 1`. -/
def maxConsecRunAux (f : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => let st := maxConsecRunAux f n; if f n then (max st.1 (st.2 + 1), st.2 + 1) else (st.1, 0)

def maxConsecDeadRun (A W j : ℕ) : ℕ :=
  (maxConsecRunAux
    (fun c => ((Finset.Ico ((j * (A / W) + c) * W) ((j * (A / W) + c + 1) * W)).filter Nat.Prime).card == 0)
    (A / W)).1

private theorem maxConsecRunAux_spec (f : ℕ → Bool) :
    ∀ n : ℕ, (maxConsecRunAux f n).2 ≤ (maxConsecRunAux f n).1 ∧ (maxConsecRunAux f n).1 ≤ n ∧
      ((maxConsecRunAux f n).2 = n ↔ ∀ c < n, f c = true) ∧
      ((maxConsecRunAux f n).1 = n ↔ ∀ c < n, f c = true) := by
  intro n; induction n with
  | zero => exact ⟨le_rfl, le_rfl, ⟨fun _ c h => absurd h (Nat.not_lt_zero c), fun _ => rfl⟩,
      ⟨fun _ c h => absurd h (Nat.not_lt_zero c), fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨hc_le, hb_le, hc_iff, _⟩ := ih; dsimp only [maxConsecRunAux]
    cases hfn : f n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (∀ c < n + 1, f c = true) := fun h => by
        have := h n (Nat.lt_succ_self n); rw [hfn] at this; exact absurd this (by norm_num)
      exact ⟨Nat.zero_le _, Nat.le_succ_of_le hb_le, ⟨fun h => by linarith, fun h => absurd h hnot⟩,
        ⟨fun h => by linarith, fun h => absurd h hnot⟩⟩
    | true =>
      simp only [↓reduceIte]
      have hall : (∀ c < n, f c = true) ↔ (∀ c < n + 1, f c = true) :=
        ⟨fun h c hc => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hc)).elim (fun e => e ▸ hfn) (h c),
         fun h c hc => h c (Nat.lt_succ_of_lt hc)⟩
      refine ⟨le_max_right _ _, max_le (Nat.le_succ_of_le hb_le) (Nat.succ_le_succ (hc_le.trans hb_le)),
        by rw [← hall, ← hc_iff]; exact ⟨Nat.succ.inj, congrArg Nat.succ⟩,
        by rw [← hall, ← hc_iff]; refine ⟨fun hmax => ?_, fun hc => by rw [hc, max_eq_right (Nat.le_succ_of_le hb_le)]⟩
           rcases le_total (maxConsecRunAux f n).1 ((maxConsecRunAux f n).2 + 1) with hle | hge
           · rw [max_eq_right hle] at hmax; exact Nat.succ.inj hmax
           · rw [max_eq_left hge] at hmax; linarith⟩

/-- Exact nested subwave equivalence (`W ∣ A`, `Γ = A / W`):
    a macro-wave is prime-free iff all `Γ` subwaves are dead iff `maxConsecDeadRun = Γ`. -/
theorem nested_subwave_dead_equivalence {A W j : ℕ} (hW : 0 < W) (hdvd : W ∣ A) :
    (macroWaveDead A j ↔ deadSubwaveCount A W j = A / W) ∧
    (macroWaveDead A j ↔ maxConsecDeadRun A W j = A / W) := by
  set Γ := A / W; have hΓW : Γ * W = A := Nat.div_mul_cancel hdvd
  have hsub_iff : ∀ c : ℕ, subWaveDead W (j * Γ + c) ↔
      ((Finset.Ico ((j * Γ + c) * W) ((j * Γ + c + 1) * W)).filter Nat.Prime).card = 0 := fun c => by
    unfold subWaveDead; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hmacro_iff : macroWaveDead A j ↔ ∀ c < Γ, subWaveDead W (j * Γ + c) := by
    unfold macroWaveDead subWaveDead
    refine ⟨fun hdead c hc x hx => ?_, fun hsub x hx => ?_⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
      have h1 : j * A = (j * Γ) * W := by rw [← hΓW]; ring
      have h2 : (j + 1) * A = (j * Γ + Γ) * W := by rw [← hΓW]; ring
      have h3 := Nat.mul_le_mul_right W (by linarith : j * Γ + c + 1 ≤ j * Γ + Γ)
      exact hdead x (Finset.mem_Ico.mpr ⟨by nlinarith, by linarith⟩)
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx; set d := x - j * A
      have hd_eq := Nat.add_sub_of_le hlo
      have hc_lt : d / W < Γ := (Nat.div_lt_iff_lt_mul hW).mpr (by rw [hΓW]; linarith)
      have hdm : (d / W) * W + d % W = d := by rw [mul_comm]; exact Nat.div_add_mod d W
      have hrem := Nat.mod_lt d hW; have hjA : j * A = (j * Γ) * W := by rw [← hΓW]; ring
      have hlo' : (j * Γ + d / W) * W = j * A + (d / W) * W := by rw [add_mul, hjA]
      have hhi' : (j * Γ + d / W + 1) * W = j * A + (d / W) * W + W := by rw [add_mul, add_mul, one_mul, hjA]
      exact hsub (d / W) hc_lt x (Finset.mem_Ico.mpr ⟨by linarith [Nat.zero_le (d % W)], by linarith⟩)
  have hcount_iff : deadSubwaveCount A W j = Γ ↔
      ∀ c < Γ, ((Finset.Ico ((j * Γ + c) * W) ((j * Γ + c + 1) * W)).filter Nat.Prime).card = 0 := by
    have h := Finset.card_filter_eq_iff (s := Finset.range Γ) (p := fun c =>
      ((Finset.Ico ((j * Γ + c) * W) ((j * Γ + c + 1) * W)).filter Nat.Prime).card = 0)
    rw [Finset.card_range] at h; unfold deadSubwaveCount; rw [h]
    exact ⟨fun f c hc => f c (Finset.mem_range.mpr hc), fun f c hc => f c (Finset.mem_range.mp hc)⟩
  refine ⟨by rw [hmacro_iff, hcount_iff]; exact ⟨fun h c hc => (hsub_iff c).mp (h c hc),
      fun h c hc => (hsub_iff c).mpr (h c hc)⟩, ?_⟩
  unfold maxConsecDeadRun; rw [hmacro_iff, (maxConsecRunAux_spec _ Γ).2.2.2]
  exact ⟨fun h c hc => beq_iff_eq.mpr ((hsub_iff c).mp (h c hc)),
    fun h c hc => (hsub_iff c).mpr (beq_iff_eq.mp (h c hc))⟩

private theorem uniqueStruckCopyMod_spec_coprime {W p : ℕ}
    (hp : Nat.Prime p) (hcop : Nat.Coprime W p) (a : ℕ) :
    uniqueStruckCopyMod W p a < p ∧ p ∣ (a + uniqueStruckCopyMod W p a * W) ∧
    (∀ c : ℕ, c < p → p ∣ (a + c * W) → c = uniqueStruckCopyMod W p a) := by
  have h_inj : Set.InjOn (fun c => (a + c * W) % p) (↑(Finset.range p) : Set ℕ) := by
    intro c1 hc1 c2 hc2 heq; rw [Finset.mem_coe, Finset.mem_range] at hc1 hc2
    wlog hle : c1 ≤ c2 generalizing c1 c2
    · exact (this hc2 hc1 heq.symm (Nat.le_of_not_ge hle)).symm
    have hsub := Nat.sub_add_cancel hle
    have hdiff : (a + c2 * W) - (a + c1 * W) = (c2 - c1) * W := by
      have hw : (c2 - c1) * W + c1 * W = c2 * W := by rw [← add_mul, hsub]
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hdvd : p ∣ c2 - c1 := hcop.symm.dvd_of_dvd_mul_right
      (hdiff ▸ dvd_sub_of_mod_eq (Nat.add_le_add_left (Nat.mul_le_mul_right W hle) a) heq)
    have hz : c2 - c1 = 0 := by
      by_contra hne
      exact (Nat.not_le_of_gt (lt_of_le_of_lt (Nat.sub_le c2 c1) hc2))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
    linarith
  have h_sub : (Finset.range p).image (fun c => (a + c * W) % p) ⊆ Finset.range p := fun r hr => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have h_eq := Finset.eq_of_subset_of_card_le h_sub (by rw [Finset.card_image_of_injOn h_inj])
  obtain ⟨c_ex, hc_ex_mem, hc_ex_mod⟩ := Finset.mem_image.mp
    (show 0 ∈ (Finset.range p).image (fun c => (a + c * W) % p) by rw [h_eq]; exact Finset.mem_range.mpr hp.pos)
  unfold uniqueStruckCopyMod
  cases hopt : (List.range p).find? (fun c => (a + c * W) % p == 0) with
  | none =>
    have hnone := List.find?_eq_none.mp hopt c_ex (List.mem_range.mpr (Finset.mem_range.mp hc_ex_mem))
    simp [hc_ex_mod] at hnone
  | some c0 =>
    simp only [Option.getD_some]
    have hc0_lt : c0 < p := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
    have hc0_true := List.find?_some hopt
    have hc0_mod : (a + c0 * W) % p = 0 := beq_iff_eq.mp hc0_true
    exact ⟨hc0_lt, Nat.dvd_of_mod_eq_zero hc0_mod, fun c hc_lt hcdvd =>
      h_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hc_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hc0_lt)) ((Nat.mod_eq_zero_of_dvd hcdvd).trans hc0_mod.symm)⟩

/-- **Promoted-Prime `#019` Exact 2-Copy Twin Erasure (`(p - 2) / p`):**
    For prime `p ≥ 5` with `Coprime W p` and any `r : ℕ`, the two `#019` struck-copy indices
    are distinct and leave identically `p - 2` twin-surviving lifted copies out of `p`. -/
theorem promoted_prime_twin_two_copy_erasure {W p : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hcop : Nat.Coprime W p) (r : ℕ) :
    let c₁ := uniqueStruckCopyMod W p r
    let c₂ := uniqueStruckCopyMod W p (r + 2)
    (c₁ ∈ Finset.range p ∧ p ∣ (r + c₁ * W) ∧ ∀ c ∈ Finset.range p, p ∣ (r + c * W) → c = c₁) ∧
    (c₂ ∈ Finset.range p ∧ p ∣ (r + c₂ * W + 2) ∧ ∀ c ∈ Finset.range p, p ∣ (r + c * W + 2) → c = c₂) ∧
    c₁ ≠ c₂ ∧
    ((Finset.range p).filter (fun c => (r + c * W) % p ≠ 0 ∧ (r + c * W + 2) % p ≠ 0)).card = p - 2 := by
  dsimp only; set c₁ := uniqueStruckCopyMod W p r; set c₂ := uniqueStruckCopyMod W p (r + 2)
  obtain ⟨hc₁_lt, hc₁_dvd, hc₁_uniq⟩ := uniqueStruckCopyMod_spec_coprime hp hcop r
  obtain ⟨hc₂_lt, hc₂_dvd_raw, hc₂_uniq_raw⟩ := uniqueStruckCopyMod_spec_coprime hp hcop (r + 2)
  have hcomm : ∀ c : ℕ, (r + 2) + c * W = r + c * W + 2 := fun c => by ring
  have hc₂_dvd : p ∣ (r + c₂ * W + 2) := (hcomm c₂) ▸ hc₂_dvd_raw
  have hc₂_uniq : ∀ c ∈ Finset.range p, p ∣ (r + c * W + 2) → c = c₂ := fun c hc h =>
    hc₂_uniq_raw c (Finset.mem_range.mp hc) ((hcomm c).symm ▸ h)
  have hne : c₁ ≠ c₂ := fun heq => by
    rw [← heq] at hc₂_dvd
    have hle2 := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right hc₁_dvd).mp hc₂_dvd); linarith
  have hfilt : (Finset.range p).filter (fun c => (r + c * W) % p ≠ 0 ∧ (r + c * W + 2) % p ≠ 0) =
      ((Finset.range p).erase c₁).erase c₂ := by
    ext c; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ⟨hc_lt, hnd1, hnd2⟩ => ⟨fun h => hnd2 (h ▸ hc₂_dvd), fun h => hnd1 (h ▸ hc₁_dvd), hc_lt⟩,
      fun ⟨hne2, hne1, hc_lt⟩ => ⟨hc_lt, fun h => hne1 (hc₁_uniq c hc_lt h),
        fun h => hne2 (hc₂_uniq c (Finset.mem_range.mpr hc_lt) h)⟩⟩
  have hcard : (((Finset.range p).erase c₁).erase c₂).card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hc₂_lt⟩),
      Finset.card_erase_of_mem (Finset.mem_range.mpr hc₁_lt), Finset.card_range, Nat.sub_sub]
  exact ⟨⟨Finset.mem_range.mpr hc₁_lt, hc₁_dvd, fun c hc => hc₁_uniq c (Finset.mem_range.mp hc)⟩,
    ⟨Finset.mem_range.mpr hc₂_lt, hc₂_dvd, hc₂_uniq⟩, hne, hfilt ▸ hcard⟩

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
