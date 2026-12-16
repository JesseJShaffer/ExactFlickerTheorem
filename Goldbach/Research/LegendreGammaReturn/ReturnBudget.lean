import Goldbach.Research.LegendreGammaReturn.ReturnLedger
import Goldbach.Research.LegendreGammaReturn.ReturnInject
import Goldbach.Research.LegendreGammaReturn.ScaleHead
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N r : ℕ}

theorem scale_prime_budget (hN : 2 ≤ N) (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    FirstWave.ShellPrime N ↔ (offPrime N r).card < (markedSingles N r).card := by
  rw [←single_return_balance hN hn hr,lt_add_iff_pos_left,card_pos]
  constructor
  · rintro ⟨x,hp,hl,hu⟩
    exact ⟨x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by nlinarith⟩,hp⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨hm,hp⟩ := mem_filter.mp hx
  exact ⟨x,hp,(mem_Ioc.mp hm).1,by nlinarith [(mem_Ioc.mp hm).2]⟩

theorem fourth_price (hn : N < (r+1)^2) :
    (offPrime N r).card ≤ (pulseBank N).card := by
  apply card_le_card
  intro v hv
  obtain ⟨hi,hp⟩ := mem_filter.mp (mem_inter.mp hv).2
  have h1 : (N*N+2*N)/(r+1)^2 < N+1 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact lt_of_lt_of_le (by nlinarith : N*N+2*N < (N+1)*(N+1)) (Nat.mul_le_mul_left _ hn)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
    Nat.le_of_lt_succ ((mem_Icc.mp hi).2.trans_lt h1)⟩,hp⟩

theorem cube_price (hu : N*N+2*N < (r+1)^3) :
    (offPrime N r).card ≤ (pulseBank r).card := by
  apply card_le_card
  intro v hv
  obtain ⟨hi,hp⟩ := mem_filter.mp (mem_inter.mp hv).2
  rw [pow_succ'] at hu
  have h1 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (r+1)^2)).mpr hu
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
    Nat.le_of_lt_succ ((mem_Icc.mp hi).2.trans_lt h1)⟩,hp⟩

theorem shell_scale_band (hN : 30 ≤ N) :
    3 ≤ N.sqrt ∧ N.sqrt ≤ icbrtNat (N*N+2*N) := by
  have h1 : 3 ≤ N.sqrt := (Nat.le_sqrt).mpr (by linarith)
  have h2 := Nat.sqrt_le N
  have h3 : N.sqrt ≤ N := (Nat.le_mul_self N.sqrt).trans h2
  exact ⟨h1,le_icbrtNat_of_cube_le (by
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul h2 h3).trans (Nat.le_add_right ..))⟩

/-- One quantitative target with no prime labels in the upper shell. -/
theorem small_ruler_reduction
    (h : ∀ N : ℕ, 30 ≤ N → ∀ r, r = icbrtNat (N*N+2*N) →
      (pulseBank r).card < (markedSingles N r).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hN
  rcases lt_or_ge N 30 with hl|hl
  · exact FirstWave.first_thirty_shells hN hl
  obtain ⟨ha,hb⟩ := shell_scale_band hl
  exact (scale_prime_budget (by linarith) ((Nat.lt_succ_sqrt' N).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 2)) (ha.trans hb)).mpr
    ((cube_price (icbrtNat_spec _).2).trans_lt (h N hl _ rfl))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
