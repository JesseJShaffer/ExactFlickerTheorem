"""Deterministic writer of disjoint sorted witness lists. All claims checked in Lean."""
from pathlib import Path
from bisect import bisect_right
import json
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "v3_41A_PegBoard_Colton_And_OEIS_Lab" / "receipt_pegboard_v341a.json"
R = json.loads(SRC.read_bytes())["probe_1_colton_oeis_111291"]
proof = 'by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))'
begin = """module

public import RefactorableWitness

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section

"""
finish = """
end
end ExactFlickerTheorem.Research.PegBoard
"""

def pulse(d, x):
    return x // d - (x - 1) // d


def square_bank(limit):
    """#171 extendBankLead. Only the preceding complete bank tests the next square."""
    ps, horizon = [2], 2
    while horizon < limit:
        stop = min(horizon*horizon, limit)
        active = [p for p in ps if p*p <= stop]
        ps.extend(x for x in range(horizon+1, stop+1)
                  if not any(p*p <= x and pulse(p, x) for p in active))
        horizon = stop
    return ps


def flicker(w, t, r, sources):
    """Read one positive slot, retaining every prime and depth."""
    x = u = w*t+r
    out = []
    for p in sources:
        if p*p > u:
            break
        if pulse(p, u):
            d, e = p, 0
            while pulse(d, x):
                u //= p
                d *= p
                e += 1
            out.append((p,e))
    if u > 1:
        out.append((u,1))
    return out


def bank(m):
    from math import isqrt
    primes, hits, rows = [], [], {}
    sources = square_bank(isqrt(m))
    for n in range(1,m+1):
        t,r = divmod(n,2310)
        places = flicker(2310,t,r,sources)
        tau, last, word = 1, 1, 0
        for p,e in places:
            tau *= e+1
            last = p
        if tau == 2:
            primes.append(n)
        if pulse(tau,n):
            for j,(p,e) in enumerate(places):
                if e > 1 or p < last:
                    assert p < 2048
                    word += (e*2048+p) << (16*j)
            assert word.bit_length() + 21 <= 128
            hits.append(n)
            rows[n] = (tau,last,word)
    return primes,hits,rows


def generate():
    ref = R["monotone_step_certificate"]["chain"][:74]
    upper = ref[-1]["a"]
    ps,hs,rows = bank(upper)
    stops=[0]
    while stops[-1]<500:
        x = stops[-1]
        stops.append(min(ps[2*bisect_right(hs,x)]-1,500))
        assert stops[-1]>x
    for r in ref[1:]:
        b=r['a']
        assert r['pi']==bisect_right(ps,b) and r['T']==bisect_right(hs,b)
        while b-stops[-1]>16384:
            stops.append(stops[-1]+16384)
        stops.append(b)
    out = [begin]
    prev="prefix_seed"
    for j,(a,b) in enumerate(zip(stops,stops[1:])):
        p,t=bisect_right(ps,a),bisect_right(hs,a)
        i,k=bisect_right(ps,b)-p,bisect_right(hs,b)-t
        assert p+i<=2*t and k<=1024
        c=sum((n+(rows[n][2]<<21))<<(128*l) for l,n in enumerate(hs[t:t+k]))
        name=f"upTo{b}"
        out.append(f"theorem {name} : ColtonPrefix {b} {p+i} {t+k} :=\n  prefix_advance {prev} {b} {i} {k} {hex(c)} ({proof})\n")
        prev=name
    out.append(f"""theorem colton_prefix_1053070 :
    ∀ n ≤ 1053070, Nat.primeCounting n ≤ 2 * countRefactorableNat n :=
  {prev}.2.2

/-- The top block's prime count as a single anchor signature. -/
theorem prefix_signature_count (u b : ℕ) (he : 1027 ≤ u) (hl : u ≤ b)
    (hu : b ≤ u*u) :
    ((Finset.Icc (u+1) b).filter fun p =>
      Nat.Coprime p (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat u)).card +
        u.primeCounting = b.primeCounting := by
  have e : ((Finset.Icc (u+1) b).filter fun p =>
      Nat.Coprime p (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat u)) =
      b.primesLE \\ u.primesLE := by
    ext p
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨a,v⟩,h⟩
      have hp := (anchor_gate (by linarith : 1 < p) (show u < p from a)
        (v.trans hu)).mp (Nat.beq_eq.mpr h.gcd_eq_one)
      exact ⟨⟨v,hp⟩,fun k => (show u < p from a).not_ge k.1⟩
    · rintro ⟨⟨a,h⟩,v⟩
      have hp : u < p := lt_of_not_ge (fun l => v ⟨l,h⟩)
      exact ⟨⟨hp,a⟩,h.coprime_iff_not_dvd.mpr (prime_above_anchor h hp)⟩
  rw [e,← Nat.primesLE_card_eq_primeCounting,Finset.card_sdiff_add_card_eq_card
    (Nat.primesLE_mono hl),Nat.primesLE_card_eq_primeCounting]

theorem top_signature :
    ((Finset.Icc (1027+1) 1053070).filter fun p =>
      Nat.Coprime p (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat 1027)).card +
        (1027:ℕ).primeCounting = 82340 :=
  (prefix_signature_count 1027 1053070 (by norm_num) (by norm_num) (by norm_num)).trans {prev}.1
""")
    (HERE/"ColtonFinitePrefix.lean").write_text("\n".join(out)+finish)
    print(len(stops)-1,upper,len(ps),len(hs))

if __name__ == '__main__':
    generate()
