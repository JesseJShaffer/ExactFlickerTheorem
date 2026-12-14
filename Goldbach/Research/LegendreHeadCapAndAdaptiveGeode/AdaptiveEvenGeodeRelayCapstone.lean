module

public import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
public import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
public import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
public import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode

@[expose] public section

open Finset FirstWave LegendreM7 LegendreCubeLPFGeode Park01Legendre942
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- m returns the half-degree. The same strict head and the same physical
troughs as in the fixed-degree test are used at every stage. -/
def adaptiveScore (m : ℕ → ℕ) (n h t : ℕ) : ℤ :=
  ∑ v ∈ Cap2Set (genPrimorial n) t h (genPrimeAt (n+1)) (scanCut n h) (scanY n h),
    bonfPoly (2*m n) (midBankOmega (genPrimeAt n) (scanY n h) v.2.2)

def AdaptiveGeodeCap (m : ℕ → ℕ) (n h : ℕ) : Prop :=
  ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h)
    (fun i => blockPure (genPrimorial n) i h) (spill4 n h) t →
    adaptiveScore m n h t < (blockPure (genPrimorial n) t h : ℤ)

theorem fixed_four_cap (n h : ℕ) :
    AdaptiveGeodeCap (fun _ => 2) n h ↔ Bonf4Cap n h := Iff.rfl

theorem adaptive_even_geode_shield_pass_receiver (m : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : AdaptiveGeodeCap m n 2) : ShieldPass n 2 :=
  shield_pass_of_geode_majorant_lt_blockPure n 2 (m n) hn (by norm_num)
    (scan_head_cap_unconditional_all_n_ge_2 n hn) hc

theorem adaptive_excess (m : ℕ → ℕ) {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let r := fun v : Σ _ : ℕ, Σ _ : ℕ, ℕ => midBankOmega (genPrimeAt n) (scanY n 2) v.2.2
    adaptiveScore m n 2 t = (spill4 n 2 t : ℤ) +
      ∑ v ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2),
        if r v = 0 then 0 else (Nat.choose (r v - 1) (2*m n) : ℤ) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have head := scan_head_cap_unconditional_all_n_ge_2 n hn
  exact even_geode_excess hl (scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ)))
    ((scan_head_admissible head).2.2 t hu) (m n)

/-- Round the largest possible base-q power below the strict ceiling up to
an even degree. This is the least half-degree passing the depth test. -/
def depthSchedule (n : ℕ) : ℕ :=
  (Nat.log (genPrimeAt (n+1)) ((scanY n 2+1)^2-1) + 1) / 2

theorem depthSchedule_iff {n d : ℕ} (hn : 2 ≤ n) :
    depthSchedule n ≤ d ↔ (scanY n 2+1)^2 ≤ genPrimeAt (n+1)^(2*d+1) := by
  have hy : 2 ≤ scanY n 2 :=
    (genPrimeAt_prime n).two_le.trans (scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ)))
  have hp : 1 < (scanY n 2+1)^2 := by nlinarith
  have hq : 1 < genPrimeAt (n+1) := (genPrimeAt_prime (n+1)).two_le
  have hne : (scanY n 2+1)^2-1 ≠ 0 := (Nat.sub_pos_of_lt hp).ne'
  rw [depthSchedule,← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
  have hlog := Nat.log_lt_iff_lt_pow (x := 2*d+1) hq hne
  have hs := Nat.sub_add_cancel (le_of_lt hp)
  constructor
  · intro h
    have h' := hlog.mp (by linarith only [h])
    linarith only [h',hs]
  · intro h
    have h' := hlog.mpr (by linarith only [h,hs])
    linarith only [h']

theorem adaptive_exact {m : ℕ → ℕ} {n t : ℕ} (hn : 2 ≤ n)
    (hd : depthSchedule n ≤ m n) (ht : t ∈ freshGaps n 2) :
    (spill4 n 2 t : ℤ) = adaptiveScore m n 2 t := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have head := scan_head_cap_unconditional_all_n_ge_2 n hn
  exact shieldSpill_eq_geode_of_depth hl (scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ)))
    ((scan_head_admissible head).2.2 t hu) ((depthSchedule_iff hn).mp hd)

theorem depthSchedule_cap_iff (n : ℕ) (hn : 2 ≤ n) :
    AdaptiveGeodeCap depthSchedule n 2 ↔
    ∀ t ∈ freshGaps n 2, marginTrough (freshGaps n 2)
      (fun i => blockPure (genPrimorial n) i 2) (spill4 n 2) t →
      spill4 n 2 t < blockPure (genPrimorial n) t 2 := by
  unfold AdaptiveGeodeCap
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [← adaptive_exact (m := depthSchedule) hn le_rfl ht,Int.ofNat_lt]

/-- The exact schedule minimizes the score on every fresh block. Any
schedule that clears all troughs can be replaced by this explicit one. -/
theorem depthSchedule_optimal (m : ℕ → ℕ) {n t : ℕ} (hn : 2 ≤ n)
    (ht : t ∈ freshGaps n 2) :
    adaptiveScore depthSchedule n 2 t ≤ adaptiveScore m n 2 t := by
  rw [← adaptive_exact (m := depthSchedule) hn le_rfl ht, adaptive_excess m hn ht]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro v _
  split <;> positivity

theorem depthSchedule_cap_of_any (m : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : AdaptiveGeodeCap m n 2) : AdaptiveGeodeCap depthSchedule n 2 :=
  fun t ht hm => lt_of_le_of_lt (depthSchedule_optimal m hn ht) (hc t ht hm)

/-- Check both nested cube roots with integer endpoints. -/
theorem head_values (n z y : ℕ)
    (zl : z^3 ≤ scanTop n 2) (zu : scanTop n 2 < (z+1)^3)
    (yl : y^3 ≤ scanTop n 2 / (z+1)) (yu : scanTop n 2 / (z+1) < (y+1)^3) :
    scanCut n 2 = z ∧ scanY n 2 = y := by
  have e : scanCut n 2 = z := icbrtNat_eq_of_bounds zl zu
  refine ⟨e,?_⟩
  rw [scanY,yCubeAll,e]
  exact icbrtNat_eq_of_bounds yl yu

theorem head_stage_2 : scanCut 2 2 = 46 ∧ scanY 2 2 = 12 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem head_stage_3 : scanCut 3 2 = 228 ∧ scanY 3 2 = 37 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem head_stage_4 : scanCut 4 2 = 1265 ∧ scanY 4 2 = 117 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem head_stage_5 : scanCut 5 2 = 8370 ∧ scanY 5 2 = 412 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem head_stage_6 : scanCut 6 2 = 59598 ∧ scanY 6 2 = 1525 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem head_stage_7 : scanCut 7 2 = 482004 ∧ scanY 7 2 = 6147 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem bonf4_exact_through_n6 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 6) :
    (yCubeAll (scanCut n 2) (scanTop n 2)+1)^2 ≤ genPrimeAt (n+1)^5 := by
  change (scanY n 2+1)^2 ≤ _
  interval_cases n
  · rw [head_stage_2.2]; exact Nat.le_of_ble_eq_true rfl
  · rw [head_stage_3.2]; exact Nat.le_of_ble_eq_true rfl
  · rw [head_stage_4.2]; exact Nat.le_of_ble_eq_true rfl
  · rw [head_stage_5.2]; exact Nat.le_of_ble_eq_true rfl
  · rw [head_stage_6.2]; exact Nat.le_of_ble_eq_true rfl

theorem bonf4_first_breaks_at_n7 :
    genPrimeAt 8^5 < (yCubeAll (scanCut 7 2) (scanTop 7 2)+1)^2 := by
  have h := head_stage_7.2
  unfold scanY at h
  rw [h]
  exact Nat.le_of_ble_eq_true rfl

theorem bonf4_score_exact_through_n6 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 6) :
    ∀ t ∈ freshGaps n 2, (spill4 n 2 t : ℤ) = score4 n 2 t :=
  bonf4_exact lo (by norm_num) (scanFits_unconditional_all_n_ge_2 n lo)
    (bonf4_exact_through_n6 n lo hi)

/-- A genuine overcount requires a struck candidate above the chosen degree. -/
theorem score_strict_of_rank (m : ℕ → ℕ) {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    {v : Σ _ : ℕ, Σ _ : ℕ, ℕ}
    (hv : v ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2))
    (hr : 2*m n < midBankOmega (genPrimeAt n) (scanY n 2) v.2.2) :
    (spill4 n 2 t : ℤ) < adaptiveScore m n 2 t := by
  rw [adaptive_excess m hn ht]
  apply lt_add_of_pos_right
  refine sum_pos' (fun i _ => ?_) ⟨v,hv,?_⟩
  · split <;> positivity
  · have hpos := (Nat.zero_le _).trans_lt hr
    rw [ite_eq_right hpos.ne']
    exact Int.ofNat_lt.mpr (Nat.choose_pos (Nat.le_sub_of_add_le hr))

theorem stage_seven_gap : 9587896482 ∈ freshGaps 7 2 := by
  have w : genPrimorial 7 = 9699690 := rfl
  have hs : Nat.sqrt (9587896482*9699690) = 304958396 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (Nat.le_of_ble_eq_true rfl)))
      (Nat.le_sqrt.mpr (Nat.le_of_ble_eq_true rfl))
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl⟩,
    Nat.le_of_ble_eq_true rfl,?_⟩
  rw [w,SquareGap]
  rw [hs]
  exact ⟨Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl⟩

theorem cell_from_marks {W t h q z y a p b : ℕ}
    (ha : a.Prime) (hp : p.Prime) (hay : y < a)
    (hza : a*a ≤ ((t+h)*W-1)/(z+1)) (hq : q ≤ p) (hpU : p*p ≤ (t+h)*W-1)
    (hz : z < p) (hmax : p * max (2*p) ((y+1)^2) ≤ (t+h)*W-1)
    (hpa : p ≤ ((t+h)*W-1)/a^2)
    (hl : t*W ≤ p*a*b) (hu : p*a*b ≤ (t+h)*W-1)
    (ho : a ≤ b) (hd : 2*p ≤ a*b) (hc : b.Coprime W) :
    (⟨a,⟨p,b⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ Cap2Set W t h q z y := by
  unfold Cap2Set aShell pShell trimmedSources sourceBank
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hay,Nat.le_sqrt.mpr hza⟩,ha⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq,Nat.le_sqrt.mpr hpU⟩,hp⟩,hz,hmax⟩,hpa⟩,
      (mem_unitB ha.pos hp.pos).mpr ⟨⟨hl,hu⟩,⟨ho,hd⟩,hc⟩⟩⟩

theorem stage_seven_rank : 5 ≤ midBankOmega 19 6147 31367009 := by
  let B : Finset ℕ := {23,29,31,37,41}
  have hB : B.card = 5 := by unfold B; norm_num
  rw [← hB]
  unfold midBankOmega bankOmega
  apply card_le_card
  intro d hd
  simp only [B,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;>
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by norm_num,by norm_num⟩,
      by norm_num⟩,by norm_num⟩

theorem overcount_at_marks (m : ℕ → ℕ) {n t a p b W q z y : ℕ}
    (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (hw : genPrimorial n = W) (he : genPrimeAt (n+1) = q)
    (hcut : scanCut n 2 = z) (hhead : scanY n 2 = y)
    (ha : a.Prime) (hp : p.Prime) (hay : y < a)
    (hza : a*a ≤ ((t+2)*W-1)/(z+1)) (hq : q ≤ p) (hpU : p*p ≤ (t+2)*W-1)
    (hz : z < p) (hmax : p * max (2*p) ((y+1)^2) ≤ (t+2)*W-1)
    (hpa : p ≤ ((t+2)*W-1)/a^2)
    (hl : t*W ≤ p*a*b) (hu : p*a*b ≤ (t+2)*W-1)
    (ho : a ≤ b) (hd : 2*p ≤ a*b) (hc : b.Coprime W)
    (hr : 2*m n < midBankOmega (genPrimeAt n) y b) :
    (spill4 n 2 t : ℤ) < adaptiveScore m n 2 t := by
  subst W q z y
  exact score_strict_of_rank m hn ht (v := ⟨a,⟨p,b⟩⟩)
    (cell_from_marks ha hp hay hza hq hpU hz hmax hpa hl hu ho hd hc) hr

theorem low_degree_overcount_stage_seven (m : ℕ → ℕ) (hm : m 7 ≤ 2) :
    (spill4 7 2 9587896482 : ℤ) < adaptiveScore m 7 2 9587896482 := by
  have ha : Nat.Prime 6151 := by norm_num
  have hp : Nat.Prime 482017 := by norm_num
  have hr : 5 ≤ midBankOmega (genPrimeAt 7) 6147 31367009 := by
    rw [show genPrimeAt 7 = 19 by rfl]
    exact stage_seven_rank
  have rank : 2*m 7 < midBankOmega (genPrimeAt 7) 6147 31367009 :=
    lt_of_lt_of_le (by linarith only [hm]) hr
  refine overcount_at_marks m (W := 9699690) (q := 23) (b := 31367009)
    (by norm_num) stage_seven_gap rfl rfl head_stage_7.1 head_stage_7.2 ha hp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rank <;>
    exact Nat.le_of_ble_eq_true rfl

theorem bonf4_overcount_stage_seven :
    (spill4 7 2 9587896482 : ℤ) < score4 7 2 9587896482 :=
  low_degree_overcount_stage_seven (fun _ => 2) le_rfl

theorem stage_seven_minimal_depth : depthSchedule 7 = 3 := by
  have test (d : ℕ) := depthSchedule_iff (n := 7) (d := d) (by norm_num)
  apply le_antisymm
  · apply (test 3).mpr
    rw [head_stage_7.2]
    exact Nat.le_of_ble_eq_true rfl
  · apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    have bad := (test 2).mp h
    rw [head_stage_7.2] at bad
    exact (show ¬ ((6147:ℕ)+1)^2 ≤ genPrimeAt (7+1)^(2*2+1) from
      Nat.not_le_of_lt (Nat.le_of_ble_eq_true rfl)) bad

/-- Exact on the entire fresh set, with a witness against each smaller
even degree. No assertion that this particular start is a margin trough. -/
theorem stage_seven_exact_iff (m : ℕ → ℕ) :
    (∀ t ∈ freshGaps 7 2, (spill4 7 2 t : ℤ) = adaptiveScore m 7 2 t) ↔ 3 ≤ m 7 := by
  constructor
  · intro h
    exact Nat.succ_le_of_lt (lt_of_not_ge fun hm =>
      (low_degree_overcount_stage_seven m hm).ne (h _ stage_seven_gap))
  · intro h t ht
    exact adaptive_exact (by norm_num) (stage_seven_minimal_depth.le.trans h) ht

theorem legendre_v343b_headcap_free_relay_capstone (m : ℕ → ℕ)
    (hcap : ∀ n : ℕ, 3 ≤ n → AdaptiveGeodeCap m n 2) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N :=
  shield_uniform_relay fun n hn =>
    adaptive_even_geode_shield_pass_receiver m n (by linarith) (hcap n hn)

end
end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
