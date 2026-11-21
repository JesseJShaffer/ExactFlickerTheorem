import Goldbach.Research.PairedFTDMWave

/-! Produce the endpoint ledger for the GSR TEST-02 screen at 3, 5 and 7.
Run with lake env lean --run Goldbach/Research/Reports/SpeciesCensus.lean followed by even targets.
Each input target uses the complete odd lower half and includes its midpoint once when eligible. -/

namespace GoldbachResearch.SpeciesCensus

open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave (clockPulse sampleFromPulses)

private def columns := ["lpf", "gpf", "lpf_cofactor", "gpf_cofactor", "big_omega", "small_omega",
  "R", "S", "C", "exact_species", "pseudo_species", "prime_subfamily"]

private def label (r : String) : String := (r.splitOn ".").getLast!

private def fields (n : ℕ) : String × Bool :=
  let s := sampleFromPulses 30 n
  let prime := s.species14 == .P_A
  let family := if prime then (s.primeSubfamily.map (fun p => label (reprStr p))).getD "" else ""
  (String.intercalate "," [toString s.lpfDivisor, toString s.gpfDivisor, toString s.lpfCofactor,
    toString s.gpfCofactor, toString s.bigOmega, toString s.smallOmega, toString s.oscRSC.1,
    toString s.oscRSC.2.1, toString s.oscRSC.2.2, label (reprStr s.species14),
    label (reprStr s.pseudo9), family], prime)

private def cachedFields (cache : Std.HashMap ℕ (String × Bool)) (n : ℕ) : String × Bool :=
  match cache[n]? with
  | some value => value
  | none => fields n

/-- A dividing source retains its prime seed. -/
private def admitted (n : ℕ) : Bool :=
  [3, 5, 7].all fun q => n == q || clockPulse 30 q 1 n != 1

def writeTargets (targets : List ℕ) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (String.intercalate "," (["E","E_mod12","M","radius","lower","upper"] ++
    columns.map ("lower_" ++ ·) ++ columns.map ("upper_" ++ ·) ++ ["winner","diagonal"]))
  let mut cache : Std.HashMap ℕ (String × Bool) := {}
  for e in targets do
    let m := e/2
    for j in [0:(m-3)/2+1] do
      let a := 3+2*j
      let b := e-a
      if admitted a && admitted b then
        let lo := cachedFields cache a
        cache := cache.insert a lo
        let hi := cachedFields cache b
        cache := cache.insert b hi
        out.putStrLn (String.intercalate "," [toString e, toString (e%12), toString m,
          toString (m-a), toString a, toString b, lo.1, hi.1, toString ((lo.2 && hi.2).toNat),
          toString ((a == b).toNat)])

end GoldbachResearch.SpeciesCensus

def main (args : List String) : IO UInt32 := do
  let some targets := args.mapM String.toNat? | IO.eprintln "Expected even integer targets."; return 1
  if targets.isEmpty || targets.any (fun e => e < 6 || e % 2 != 0) then
    IO.eprintln "Supply at least one even target of 6 or greater."
    return 1
  GoldbachResearch.SpeciesCensus.writeTargets targets
  return 0
