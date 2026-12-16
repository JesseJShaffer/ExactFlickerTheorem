import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import WaveUnitClip
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion LegendreTail98LargeLcmAndBlockPure
variable {n t m : ℕ}

theorem wave_unit_step {p a b : ℕ} (hn : 256 ≤ n) (hp : p.Prime) (hl : p ≤ 251)
    (h : a ∣ genPrimorial n ∧ a.totient = b) (hu : p.gcd a = 1) :
    p*a ∣ genPrimorial n ∧ (p*a).totient = (p-1)*b := by
  have hd := ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mpr
    (hl.trans ((show 251 ≤ n by linarith only [hn]).trans (genPrimeAt_strictMono.id_le _)))
  have hf := Nat.coprime_iff_gcd_eq_one.mpr hu
  exact ⟨hf.mul_dvd_of_dvd_of_dvd hd h.1,by rw [Nat.totient_mul hf,h.2,Nat.totient_prime hp]⟩

theorem wave_six_prefix (hn : 256 ≤ n) :
    30030 ∣ genPrimorial n ∧ Nat.totient 30030 = 5760 := by
  have h0 : (1:ℕ) ∣ genPrimorial n ∧ Nat.totient 1 = 1 := ⟨one_dvd _,Nat.totient_one⟩
  have h1 := wave_unit_step hn (by norm_num : Nat.Prime 2) (by norm_num) h0 rfl
  have h2 := wave_unit_step hn (by norm_num : Nat.Prime 3) (by norm_num) h1 rfl
  have h3 := wave_unit_step hn (by norm_num : Nat.Prime 5) (by norm_num) h2 rfl
  have h4 := wave_unit_step hn (by norm_num : Nat.Prime 7) (by norm_num) h3 rfl
  have h5 := wave_unit_step hn (by norm_num : Nat.Prime 11) (by norm_num) h4 rfl
  exact wave_unit_step hn (by norm_num : Nat.Prime 13) (by norm_num) h5 rfl

theorem wave_zero_six (hn : 256 ≤ n) (hm : 0 < m) (hs : 3003000*m ≤ genPrimorial n) :
    100*(m*(cap2ZeroFiber n t m).card) ≤ 41*genPrimorial n := by
  obtain ⟨hd,hf⟩ := wave_six_prefix hn
  have he := wave_zero_clip (t := t) hm (by norm_num) hd
  rw [hf] at he
  linarith only [he,hs,Nat.zero_le (genPrimorial n)]

/-- The fixed prefix is certified by individual prime membership and multiplicative steps. -/
theorem wave_inner_ruler (hn : 256 ≤ n) :
    ∃ P : ℕ, 0 < P ∧ P ≤ 32^67 ∧ P ∣ genPrimorial n ∧ 1000*P.totient ≤ 101*P := by
  have h6 := wave_six_prefix hn
  have h7 := wave_unit_step hn (by norm_num : Nat.Prime 17) (by norm_num) h6 rfl
  have h8 := wave_unit_step hn (by norm_num : Nat.Prime 19) (by norm_num) h7 rfl
  have h9 := wave_unit_step hn (by norm_num : Nat.Prime 23) (by norm_num) h8 rfl
  have h10 : 6469693230 ∣ genPrimorial n ∧
      Nat.totient 6469693230 = 1021870080
      := wave_unit_step hn (by norm_num : Nat.Prime 29) (by norm_num) h9 rfl
  have h11 := wave_unit_step hn (by norm_num : Nat.Prime 31) (by norm_num) h10 rfl
  have h12 := wave_unit_step hn (by norm_num : Nat.Prime 37) (by norm_num) h11 rfl
  have h13 := wave_unit_step hn (by norm_num : Nat.Prime 41) (by norm_num) h12 rfl
  have h14 := wave_unit_step hn (by norm_num : Nat.Prime 43) (by norm_num) h13 rfl
  have h15 := wave_unit_step hn (by norm_num : Nat.Prime 47) (by norm_num) h14 rfl
  have h16 := wave_unit_step hn (by norm_num : Nat.Prime 53) (by norm_num) h15 rfl
  have h17 := wave_unit_step hn (by norm_num : Nat.Prime 59) (by norm_num) h16 rfl
  have h18 := wave_unit_step hn (by norm_num : Nat.Prime 61) (by norm_num) h17 rfl
  have h19 := wave_unit_step hn (by norm_num : Nat.Prime 67) (by norm_num) h18 rfl
  have h20 : 557940830126698960967415390 ∣ genPrimorial n ∧
      Nat.totient 557940830126698960967415390 = 71303543877206959718400000
      := wave_unit_step hn (by norm_num : Nat.Prime 71) (by norm_num) h19 rfl
  have h21 := wave_unit_step hn (by norm_num : Nat.Prime 73) (by norm_num) h20 rfl
  have h22 := wave_unit_step hn (by norm_num : Nat.Prime 79) (by norm_num) h21 rfl
  have h23 := wave_unit_step hn (by norm_num : Nat.Prime 83) (by norm_num) h22 rfl
  have h24 := wave_unit_step hn (by norm_num : Nat.Prime 89) (by norm_num) h23 rfl
  have h25 := wave_unit_step hn (by norm_num : Nat.Prime 97) (by norm_num) h24 rfl
  have h26 := wave_unit_step hn (by norm_num : Nat.Prime 101) (by norm_num) h25 rfl
  have h27 := wave_unit_step hn (by norm_num : Nat.Prime 103) (by norm_num) h26 rfl
  have h28 := wave_unit_step hn (by norm_num : Nat.Prime 107) (by norm_num) h27 rfl
  have h29 := wave_unit_step hn (by norm_num : Nat.Prime 109) (by norm_num) h28 rfl
  have h30 : 31610054640417607788145206291543662493274686990 ∣ genPrimorial n ∧
      Nat.totient 31610054640417607788145206291543662493274686990 = 3627887299833526965332723467399389511680000000
      := wave_unit_step hn (by norm_num : Nat.Prime 113) (by norm_num) h29 rfl
  have h31 := wave_unit_step hn (by norm_num : Nat.Prime 127) (by norm_num) h30 rfl
  have h32 := wave_unit_step hn (by norm_num : Nat.Prime 131) (by norm_num) h31 rfl
  have h33 := wave_unit_step hn (by norm_num : Nat.Prime 137) (by norm_num) h32 rfl
  have h34 := wave_unit_step hn (by norm_num : Nat.Prime 139) (by norm_num) h33 rfl
  have h35 := wave_unit_step hn (by norm_num : Nat.Prime 149) (by norm_num) h34 rfl
  have h36 := wave_unit_step hn (by norm_num : Nat.Prime 151) (by norm_num) h35 rfl
  have h37 := wave_unit_step hn (by norm_num : Nat.Prime 157) (by norm_num) h36 rfl
  have h38 := wave_unit_step hn (by norm_num : Nat.Prime 163) (by norm_num) h37 rfl
  have h39 := wave_unit_step hn (by norm_num : Nat.Prime 167) (by norm_num) h38 rfl
  have h40 : 166589903787325219380851695350896256250980509594874862046961683989710 ∣ genPrimorial n ∧
      Nat.totient 166589903787325219380851695350896256250980509594874862046961683989710 = 17865484634710670556331582530428203339811345838393954140160000000000
      := wave_unit_step hn (by norm_num : Nat.Prime 173) (by norm_num) h39 rfl
  have h41 := wave_unit_step hn (by norm_num : Nat.Prime 179) (by norm_num) h40 rfl
  have h42 := wave_unit_step hn (by norm_num : Nat.Prime 181) (by norm_num) h41 rfl
  have h43 := wave_unit_step hn (by norm_num : Nat.Prime 191) (by norm_num) h42 rfl
  have h44 := wave_unit_step hn (by norm_num : Nat.Prime 193) (by norm_num) h43 rfl
  have h45 := wave_unit_step hn (by norm_num : Nat.Prime 197) (by norm_num) h44 rfl
  have h46 := wave_unit_step hn (by norm_num : Nat.Prime 199) (by norm_num) h45 rfl
  have h47 := wave_unit_step hn (by norm_num : Nat.Prime 211) (by norm_num) h46 rfl
  have h48 := wave_unit_step hn (by norm_num : Nat.Prime 223) (by norm_num) h47 rfl
  have h49 := wave_unit_step hn (by norm_num : Nat.Prime 227) (by norm_num) h48 rfl
  have h50 : 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 ∣ genPrimorial n ∧
      Nat.totient 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 = 1946699672286660883074110229749944389299280936506452093361428109791929418383360000000000000
      := wave_unit_step hn (by norm_num : Nat.Prime 229) (by norm_num) h49 rfl
  have h51 := wave_unit_step hn (by norm_num : Nat.Prime 233) (by norm_num) h50 rfl
  have h52 := wave_unit_step hn (by norm_num : Nat.Prime 239) (by norm_num) h51 rfl
  have h53 := wave_unit_step hn (by norm_num : Nat.Prime 241) (by norm_num) h52 rfl
  have h54 : 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 ∣ genPrimorial n ∧
      Nat.totient 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 = 6449338146298816039189204226752375763972945771408415527222676870616270485927336345600000000000000000
      := wave_unit_step hn (by norm_num : Nat.Prime 251) (by norm_num) h53 rfl
  refine ⟨_,?_,?_,h54.1,?_⟩
  · norm_num
  · norm_num
  · rw [h54.2]
    norm_num

theorem wave_zero_inner (hn : 256 ≤ n) (hm : 0 < m)
    (hl : 1000*m*32^67 ≤ genPrimorial n) :
    1000*(m*(cap2ZeroFiber n t m).card) ≤ 203*genPrimorial n := by
  obtain ⟨P,hp,hb,hd,hr⟩ := wave_inner_ruler hn
  have he := wave_zero_clip (t := t) hm hp hd
  have hs := (Nat.mul_le_mul_left (1000*m) hb).trans hl
  apply Nat.le_of_mul_le_mul_right _ hp
  have hu := Nat.mul_le_mul_left (2*genPrimorial n+2*m*P) hr
  have hx := Nat.mul_le_mul_right P hs
  linarith only [he,hu,hx,Nat.zero_le (genPrimorial n * P)]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
