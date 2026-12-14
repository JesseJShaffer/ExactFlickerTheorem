from schedule import run,scales
from make_prefix import HERE,begin,proof,finish

def intervals():
    a=1053070
    while run(a,0)[0]<0:
        b=a
        for m in (10000000,100000,1000,100,50,20,5,1):
            while run(a,b+b*m//100)[0]>=100000000:
                b += b*m//100
        assert a<b
        yield a,b
        a=b
    yield a,0

def write():
    data=list(intervals())
    out=[begin.replace('RefactorableWitness','CoreBalance'),'open LimitsAndBounds.GPFownershipRules']
    for i,(a,b) in enumerate(data):
        fields=(a,b,*scales(a),*(scales(b) if b else (0,0,0)))
        out.append(f"def interval{i} : Band := ⟨{','.join(map(str,fields))}⟩")
        out.append(f"theorem tested{i} : bandTest interval{i} = true := {proof}")
    for i,(a,b) in reversed(list(enumerate(data))):
        term=f"cover_step tested{i} fromBand{i+1}" if b else f"cover_last tested{i} rfl"
        out.append(f"theorem fromBand{i} : ColtonFrom {a} := {term}")
    out.append(r"""
theorem colton_tail_with_square_saving (n : ℕ) (hn : 1053070 ≤ n) :
    n.primeCounting + 2 * (∑ d ∈ cores3.keys,
      ((n/d).sqrt.primesLE \ (gpfOf d).primesLE).card) ≤ 2 * countRefactorableNat n :=
  fromBand0 n hn
""")
    (HERE/'ColtonIntervalCover.lean').write_text('\n'.join(out)+finish)
if __name__=='__main__': write()
