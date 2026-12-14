module

public import TwinPrimes.Research.WakeBitmap.TwinStaticBitmapRails
public import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
public import TwinPrimes.Research.WakeBitmap.UniversalWOrthLaplaceNegativity
public import TwinPrimes.Research.TwinPhiBetaSuperSolutionAndTier1ClosureBridge
public import TwinPrimes.TwinSegmentRelayAndBisection
public import TwinPrimes.TwinWaveFunctions
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import FlickerWaveform.WaveSegmentDefinition

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns

@[expose] public section

open TwinPrimes.TwinWaveFunctions TwinPrimes.TwinSegmentRelayAndBisection
open TwinPrimes.Research.TwinPhiBetaSuperSolutionAndTier1ClosureBridge
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FlickerWaveform.WaveSegmentDefinition
open Finset

/-- Cyclic gap data. Each weight is a rational first difference at the given tilt. -/
structure GapCycle where
  count : ℕ
  K : ℕ
  gap : ℕ → ℕ
  w : ℚ → ℕ → ℚ
  pos : 0 < count
  covers : ∀ i < count, 1 ≤ gap i ∧ gap i ≤ K
  rising : ∀ l, 0 ≤ l → ∀ a, 0 ≤ w l a

def tailAt (D : GapCycle) (l : ℚ) (a i : ℕ) : ℚ :=
  if a < D.gap (i%D.count) then D.w l a else 0

def gain (D : GapCycle) (l : ℚ) (i : ℕ) := ∑ a ∈ range D.K, tailAt D l a i

def moment (D : GapCycle) (l : ℚ) : ℚ := 1 + (∑ i ∈ range D.count, gain D l i) / D.count

def adjacent (n : ℕ) (f g : ℕ → ℚ) : ℚ :=
  ((n:ℚ)*(∑ i ∈ range n, f i*g (i+1)) -
   (∑ i ∈ range n, f i)*(∑ i ∈ range n, g (i+1))) / (n:ℚ)^2

def gapCov (D : GapCycle) (l : ℚ) := adjacent D.count (gain D l) (gain D l)

def cell (D : GapCycle) (l : ℚ) (a b : ℕ) := adjacent D.count (tailAt D l a) (tailAt D l b)

theorem survival_tail_abel (D : GapCycle) (l : ℚ) :
    gapCov D l = ∑ a ∈ range D.K, ∑ b ∈ range D.K, cell D l a b := by
  unfold gapCov adjacent gain cell
  simp only [adjacent, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum]
  congr 2
  · congr 1
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  · rw [sum_comm, sum_comm (s := range D.count) (t := range D.K)]

def betaPart (D : GapCycle) (l : ℚ) (f : ℚ → ℚ) : ℚ :=
  (∑ a ∈ range D.K, ∑ b ∈ range D.K, f (cell D l a b)) / (moment D l-1)^2

def betaEff (D : GapCycle) (l : ℚ) := gapCov D l / (moment D l-1)^2

theorem beta_eff_split (D : GapCycle) (l : ℚ) :
    betaEff D l = betaPart D l (min 0) + betaPart D l (max 0) := by
  unfold betaEff betaPart
  rw [survival_tail_abel, ← add_div]
  simp only [← sum_add_distrib, min_add_max, zero_add]

theorem signed_budget_iff (D : GapCycle) (l β : ℚ) (hm : moment D l ≠ 1) :
    gapCov D l ≤ β * (moment D l-1)^2 ↔
    betaPart D l (max 0) ≤ β - betaPart D l (min 0) := by
  rw [← div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hm)), le_sub_iff_add_le',
    ← beta_eff_split]
  rfl

def TwinSeamCNegativeAssocPass (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l * μ n ≤ 13/20 →
    gapCov (D n) l ≤ β * (moment (D n) l - 1)^2

/-- A sufficient signed transfer. The majorization is the open input, including
    every resonant cell. No division by a vanishing moment increment. -/
theorem pass_of_weighted_transfer {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ} {β : ℚ}
    (hp : ∀ n, n₀ ≤ n → 5 ≤ genPrimeAt (n+1))
    (transfer : ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l * μ n ≤ 13/20 →
      let p := genPrimeAt (n+1)
      ∃ (u v : ℕ) (a b r : ℚ), 0 ≤ a ∧ 0 ≤ b ∧ 0 < r ∧ r < 1 ∧
        (b = 0 ∨ (0 < u ∧ 0 < v ∧ u+v < twinArcA p)) ∧
        (∑ i ∈ range (D n).K, ∑ j ∈ range (D n).K, cell (D n) l i j) ≤
          β * (moment (D n) l - 1)^2 + a*(finiteF p p r/(1-r^p)) + b*shortCov p u v) :
    TwinSeamCNegativeAssocPass n₀ D μ β := by
  intro n hn l hl ht
  obtain ⟨u,v,a,b,r,ha,hb,hr,hr1,hs,he⟩ := transfer n hn l hl ht
  have hq := genPrimeAt_prime (n+1)
  have hF := (universal_w_orth_laplace_negativity hq (hp n hn) hr hr1).2
  have hc : b*shortCov (genPrimeAt (n+1)) u v ≤ 0 := by
    rcases hs with h | ⟨hu,hv,h⟩
    · rw [h,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hb (short_pair_laws hq (hp n hn) hu hv h).2.1.le
  rw [survival_tail_abel]
  exact he.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos ha hF.le])

def operating (β : ℚ) := (3/4 : ℚ)/(1+β)

theorem operating_range {β : ℚ} (hb : 2/13 ≤ β) :
    0 < operating β ∧ operating β ≤ 13/20 ∧ (1+β)*operating β < 1 ∧
    phiBeta β (operating β) ≤ 4 := by
  obtain ⟨⟨h1,h2,_,h4⟩,_⟩ := phiBeta_operating_point_cap_le_four β (by linarith)
  exact ⟨h1, (div_le_iff₀ (by linarith : 0 < 1+β)).mpr (by linarith), h2,h4⟩


/-- The supplied step data separate the span and chain costs from the covariance. -/
structure WakeEvolution (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop where
  scale : 2/13 ≤ β
  stage : ∀ n, n₀ ≤ n → 5 ≤ genPrimeAt (n+1)
  pos : ∀ n, n₀ ≤ n → 0 < μ n
  next : ∀ n, n₀ ≤ n → μ n = (1 - 2/(genPrimeAt (n+1) : ℚ))*μ (n+1)
  base : ∀ l : ℚ, 0 ≤ l → l*μ n₀ ≤ operating β → moment (D n₀) l ≤ phiBeta β (l*μ n₀)
  step : ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l*μ (n+1) ≤ operating β →
    let p : ℚ := genPrimeAt (n+1)
    let M := moment (D n) l
    ∃ a b c : ℚ, moment (D (n+1)) l ≤ directMasterM p M (gapCov (D n) l) a b c ∧
      a/(p-2)+b+c ≤ dPureCushion p M + max 0 (deltaPhiBeta β p (l*μ (n+1)))

variable {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ} {β : ℚ}

theorem gain_nonneg (X : GapCycle) {l : ℚ} (hl : 0 ≤ l) (i : ℕ) : 0 ≤ gain X l i := by
  unfold gain tailAt
  exact sum_nonneg fun a _ => by split; exact X.rising l hl a; exact le_rfl

theorem zero_gain_cov (X : GapCycle) {l : ℚ} (hl : 0 ≤ l) (hm : moment X l = 1) :
    gapCov X l = 0 := by
  have h : (∑ i ∈ range X.count, gain X l i)/X.count = 0 := by unfold moment at hm; linarith
  have hs := (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast X.pos.ne')
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => gain_nonneg X hl i)).mp hs
  have he : (∑ i ∈ range X.count, gain X l i * gain X l (i+1)) = 0 :=
    sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
  unfold gapCov adjacent
  rw [he,hs,mul_zero,zero_mul,sub_zero,zero_div]

theorem phi_preserved (H : WakeEvolution n₀ D μ β) (C : TwinSeamCNegativeAssocPass n₀ D μ β)
    (n : ℕ) (hn : n₀ ≤ n) (l : ℚ) (hl : 0 ≤ l) (ht : l*μ n ≤ operating β) :
    moment (D n) l ≤ phiBeta β (l*μ n) := by
  induction n,hn using Nat.le_induction with
  | base => exact H.base l hl ht
  | succ n hn ih =>
    let p : ℚ := genPrimeAt (n+1)
    have hp : 5 ≤ p := by dsimp [p]; exact_mod_cast H.stage n hn
    have hb : 0 < β := by linarith [H.scale]
    have h0 := mul_nonneg hl (H.pos (n+1) (Nat.le_succ_of_le hn)).le
    obtain ⟨_,h65,hdom,_⟩ := operating_range H.scale
    have hd : (1+β)*(l*μ (n+1)) < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ht (by linarith)) hdom
    have he : l*μ n = (1-2/p)*(l*μ (n+1)) := by rw [H.next n hn]; dsimp [p]; ring
    have hv : l*μ n ≤ operating β := by
      rw [he]
      have hdv : (0 : ℚ) ≤ 2/p := div_nonneg (by norm_num) (by linarith)
      exact (mul_le_of_le_one_left h0 (sub_le_self 1 hdv)).trans ht
    have hM := ih hv
    rw [he] at hM
    have h1 : 1 ≤ moment (D n) l := le_add_of_nonneg_right
      (div_nonneg (sum_nonneg fun i _ => gain_nonneg _ hl i) (by positivity))
    have hδ : 0 ≤ deltaPhiBeta β p (l*μ (n+1)) := by
      rcases h0.eq_or_lt with h | h
      · exact (deltaPhiBeta_nonneg_of_nonneg β p _ hb hp h.le hd).2.2
      exact (phiBeta_discrete_super_solution_exact_and_pos β p _ hb hp h hd).2.2.2.le
    obtain ⟨a,b,c,hs,ha⟩ := H.step n hn l hl ht
    rw [max_eq_right hδ] at ha
    exact hs.trans ((t1_direct_four_line_master_contraction_identity p _ _ a b c).2
      β _ hb hp h0 hd h1 hM (C n hn l hl (hv.trans h65)) ha)

/-- Finite count-to-maximum conversion. The gap and moment use the same cycle. -/
theorem cap_excludes_large_gain (X : GapCycle) {l : ℚ} (hl : 0 ≤ l)
    (hm : moment X l ≤ 4) (i : ℕ) (hi : i < X.count) : gain X l i ≤ 3*X.count := by
  have hp : (0:ℚ) < X.count := by exact_mod_cast X.pos
  have he : (∑ j ∈ range X.count, gain X l j) / X.count ≤ 3 := by unfold moment at hm; linarith
  exact (single_le_sum (fun j _ => gain_nonneg X hl j) (mem_range.mpr hi)).trans
    ((div_le_iff₀ hp).mp he)

def WindowReadout (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  ∀ K : ℕ, ∃ (n : ℕ) (A : ConsecutivePrimeSegmentAnchor) (lo W : ℕ), n₀ ≤ n ∧ K ≤ lo ∧
    A.p_curr = genPrimeAt n ∧
    (∀ j < W, InFirstWaveSegment A (lo+j)) ∧
    (∀ start, ∃ i < (D n).count, ∃ j < (D n).gap i, ¬ ObstructedByActiveWave A.p_curr (start+j)) ∧
    (∀ i < (D n).count, W < (D n).gap i →
      3*((D n).count:ℚ) < gain (D n) (operating β / μ n) i)

theorem twin_wake_phi_beta_capstone (H : WakeEvolution n₀ D μ β)
    (C : TwinSeamCNegativeAssocPass n₀ D μ β) (A0 : WindowReadout n₀ D μ β) :
    ∀ K : ℕ, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k ∧ Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  intro K
  obtain ⟨n,A,lo,W,hn,hlo,_,hw,hs,hg⟩ := A0 K
  obtain ⟨ht,_,_,hc⟩ := operating_range H.scale
  have hm := H.pos n hn
  have hl := (div_pos ht hm).le
  have he := div_mul_cancel₀ (operating β) hm.ne'
  have hb := phi_preserved H C n hn _ hl he.le
  rw [he] at hb
  have hh (i : ℕ) (hi : i < (D n).count) : (D n).gap i ≤ W :=
    le_of_not_gt fun h => (hg i hi h).not_ge (cap_excludes_large_gain _ hl (hb.trans hc) i hi)
  have hv : MaxObstructedRunBound A.p_curr (W-1) := by
    intro s
    obtain ⟨i,hi,j,hj,h⟩ := hs s
    exact ⟨j,Nat.le_sub_one_of_lt (hj.trans_le (hh i hi)),h⟩
  have hW : W-1 < W :=
    Nat.sub_lt (((D n).covers 0 (D n).pos).1.trans (hh _ (D n).pos)) zero_lt_one
  have hf : FlickerWindowSurvival A K :=
    flicker_survival_of_max_void_lt_window A hlo hw hv hW
  obtain ⟨k,hk,⟨hk1,hlow,hhigh⟩,hclear⟩ := hf
  have hsmall := (Nat.le_mul_of_pos_right A.p_curr A.h_curr_prime.pos).trans_lt hlow
  obtain ⟨hc',hp⟩ := bitmap_frame_read hk1 A.h_adjacent hsmall hhigh hclear
  exact ⟨k,hk,hp,hc'⟩

theorem twin_unbounded_of_pass (H : WakeEvolution n₀ D μ β)
    (C : TwinSeamCNegativeAssocPass n₀ D μ β) (A0 : WindowReadout n₀ D μ β) :
    ∀ K, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k := by
  intro K
  obtain ⟨k,hk,ht,_⟩ := twin_wake_phi_beta_capstone H C A0 K
  exact ⟨k,hk,ht⟩

end

end ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns
