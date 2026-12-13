module

public import RotationDoubleMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

def turnTerminal (N Y x : ℕ) := slotTerminal N N x ∧ Y < x.minFac
instance turnTerminalTest (N Y x : ℕ) : Decidable (turnTerminal N Y x) := by
  unfold turnTerminal
  infer_instance

def turnRows (N L Y : ℕ) := (Finset.Ioc L (L+N)).filter (turnTerminal N Y)

theorem turn_terminal_count {N D Y : ℕ} (L : ℕ) (hd : 1 ≤ D) (hy : D ≤ Y) (hn : Y ≤ N) :
    ((turnRows N L Y).card:ℚ) ≤ nearSourcePhaseEnvelope L (L+N) Y N (rungPrimes D) (turnMask D) := by
  let A := turnRows N L Y
  let F := (Finset.Ioc Y N).sigma (fun p => Finset.Ioc (L/p) ((L+N)/p))
  let g : ℕ → Sigma (fun _ : ℕ => ℕ) := fun x => ⟨x.minFac,x/x.minFac⟩
  let w := divisorEnvelope (rungPrimes D) (turnMask D)
  let f : Sigma (fun _ : ℕ => ℕ) → ℚ := fun u => w u.1 * w u.2
  have hm : A.image g ⊆ F := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hx
    have hp := (Finset.mem_filter.mp h2.1).2
    have hr := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2.1).1).2
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp h1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨h3,hr⟩,Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [Nat.div_mul_cancel (Nat.minFac_dvd x)]; exact ha),
        Nat.div_le_div_right hb⟩⟩
  have hi : Set.InjOn g ↑A := by
    intro x _ y _ he
    have h := congrArg (fun v : Sigma (fun _ : ℕ => ℕ) => v.1 * v.2) he
    simpa [g,Nat.mul_div_cancel' (Nat.minFac_dvd x),Nat.mul_div_cancel' (Nat.minFac_dvd y)] using h
  have hp {r : ℕ} (hr : r.Prime) (h : Y < r) : ∀ p ∈ rungPrimes D, ¬p ∣ r := by
    intro p hh he
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hh
    exact ((Finset.mem_Icc.mp hs).2.trans hy).not_gt
      ((Nat.prime_dvd_prime_iff_eq ht hr).mp he ▸ h)
  have hs (x : ℕ) (hx : x ∈ A) : 1 ≤ f (g x) := by
    obtain ⟨_,ht,hq⟩ := Finset.mem_filter.mp hx
    have he := two_axis_selberg_domination (rungPrimes D) (turnMask D) (turn_mask_unit hd) x.minFac (x/x.minFac)
    rw [ite_eq_left (And.intro (hp (Finset.mem_filter.mp ht.1).2 hq)
      (hp ht.2.2 (hn.trans_lt ht.2.1)))] at he
    exact he
  change (A.card:ℚ) ≤ _
  unfold nearSourcePhaseEnvelope
  rw [Finset.sum_sigma']
  change _ ≤ ∑ i ∈ F, f i
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hm (f:=f)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Finset.sum_image hi]
  simpa using Finset.sum_le_sum hs

def turnPrice (N Y x : ℕ) : ℚ := if turnTerminal N Y x then slotCenter N x.minFac else 0

theorem turn_price {N D Y L : ℕ} (hD : 1 ≤ D) (hN : D^64 ≤ N)
    (hY : N ≤ Y*D) (hy : Y ≤ N) (hDY : D ≤ Y)
    (hl : N*N ≤ L) (hu : L+N ≤ 2*(N*N)) :
    (∑ x ∈ Finset.Ioc L (L+N),turnPrice N Y x) ≤
      (N*(slotH N-slotH Y)/(slotH D)^2 + 60*N/(D:ℚ))*slotH N := by
  have hn := lt_of_lt_of_le (Nat.pow_pos (n:=64) (show 0<D from hD)) hN
  have hpos : 0 ≤ slotH N := Finset.sum_nonneg fun _ _ => by positivity
  have hh := (turn_terminal_count L hD hDY hy).trans (turn_double_price hD hN hY hy hl hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hpos)
  unfold turnPrice
  rw [← Finset.sum_filter]
  have hm (x : ℕ) (hx : x ∈ turnRows N L Y) : slotCenter N x.minFac ≤ slotH N := by
    have hp := Finset.mem_filter.mp (Finset.mem_filter.mp hx).2.1.1
    exact (cube_center_H hn hp.2.pos).trans (slotH_mono (Finset.mem_Icc.mp hp.1).2)
  simpa only [turnRows,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hm


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
