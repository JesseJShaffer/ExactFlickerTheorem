"""Independent coefficient recovery by integer forward differences of physical moments."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "TwinZeroTailAndTwoMergeLocks"
SOURCE = OLD / "receipt_zerotail.json"
CHANNELS = ("noTail", "sink", "negative_cov")
FLOORS = (625,800,100)
COST = Q(1,400000)
LABELS = ("17->19","19->23","23->29","29->31","31->37")
SCALE = int("1"+"0"*40)


def pulse(q,x):
    return x//q - (x-1)//q


def strike(q,k):
    return pulse(q,6*k-1) or pulse(q,6*k+1)


def masks(X,p,W):
    """#163. Each relative row is also a physical W-copy at every left phase."""
    assert len({j*W%p for j in range(p)})==p
    h = [{j for j in range(p) if strike(p,p+j+d)} for d in range(p)]
    assert all(len(a)==2 for a in h)
    assert h[0]=={(p+1)//6,p-(p+1)//6}
    two, ch2, unchanged = Counter(), Counter(), Counter()
    for (a,b),n in X.items():
        A,B,C = h[0],h[a%p],h[(a+b)%p]
        two[a,b] = n*len(B-A-C)
        ch2[a,b] = n*len((A&C)-B)
        unchanged[a,b] = n*(p-len(A|B|C))
        assert len(B-A-C) == sum(not strike(p,p+j-a) and not strike(p,p+j+b)
                                 for j in A)
    return two,ch2,unchanged


def evaluate(X,cols,two,p,g):
    # g[x] is an arbitrary scaled gain. All products retain the common square scale.
    nx = sum(X.values())
    ny = nx*(p-2)
    a = sum(n*g[x] for (x,_),n in X.items())
    b = sum(n*g[x] for h in cols for (x,_),n in h.items())
    cx = nx*sum(n*g[x]*g[y] for (x,y),n in X.items())-a*a
    cy = ny*sum(n*g[x]*g[y] for h in cols for (x,y),n in h.items())-b*b
    v = 2*a+sum(n*(g[x+y]-g[x]-g[y]) for (x,y),n in two.items())
    c = [nx*t-a for t in g]
    o = [sum(n*c[x]*c[y] for (x,y),n in h.items()) for h in cols]
    assert cy*nx*nx == ny*sum(o)-(nx*b-ny*a)*(nx*b-ny*a)
    de = ny*(ny*(p-2)*(p-2)*cx-p*p*(o[0]+o[1]))
    se = nx*nx*v*v-ny*(o[2]+o[3])
    return [(de,p*p*nx*nx*b*b),(se,nx*nx*b*b),(-cy,b*b)],(a,b,cx,cy,v,o)


def interpolate(vals):
    # For a polynomial over the integers, the i-th difference at 0 is divisible by i!.
    out = [0]*len(vals)
    falling = [1]
    fact = 1
    for j in range(len(vals)):
        coeff,rem = divmod(vals[0],fact)
        assert rem==0
        for k,r in enumerate(falling):
            out[k] += coeff*r
        falling = [u-j*v for u,v in zip([0]+falling,falling+[0])]
        vals = [v-u for u,v in zip(vals,vals[1:])]
        fact *= j+1
    assert out[:2]==[0,0]
    return out[2:]


def basis(coeffs,endpoint):
    # t = b*s/(c*(1+s)). Expand after multiplying through by (c*(1+s))^degree.
    b,c = endpoint.as_integer_ratio()
    n = len(coeffs)-1
    factors = [1]
    for _ in range(n):
        factors.append(c*factors[-1])
    power = 1
    a = []
    for j,e in enumerate(coeffs):
        a.append(e*power*factors[n-j])
        power *= b
    return [sum(comb(n-j,k-j)*a[j] for j in range(k+1)) for k in range(n+1)]


def as_rows(poly,endpoint):
    rows = list(zip(*(basis(f,endpoint) for f in poly)))
    assert all(d>0 for _,d in rows)
    return rows


def minimum(rows):
    return min(Q(a,b) for a,b in rows)


def bitmax(rows):
    return max(v.bit_length() for pair in rows for v in pair)


def unpack(data):
    result=[]
    for h in data["child_histograms"]:
        pairs=Counter({(x,y):n for x,y,n in h})
        assert len(pairs)==len(h) and min(pairs.values())>0
        result.append(pairs)
    return result


def build_one(d,i):
    label=LABELS[i]
    p=int(label.split('>')[1])
    src=d["counts"][label]
    h=src["interval"]
    old=LABELS[i-1] if i else "13->17"
    X=sum(unpack(d["counts"][old]),Counter())
    cols=unpack(src)
    lift=next(v for v in d["lifts"] if v["p"]==p)
    two,ch2,unchanged=masks(X,p,lift["old_period"])
    assert unchanged==cols[0] and sum(ch2.values())==sum(cols[2].values())==src["Ch2"]
    assert sum(two.values())==src["isolated"] and sum(X.values())==src["parent_count"]
    n=sum(sum(col.values()) for col in cols)
    assert n==(p-2)*sum(X.values())
    w=max(max(x+y for x,y in X),max(x for col in cols for x,y in col))
    end=Q(13*n,20*lift["period"]-13*n)
    assert w==h["width"] and end==Q(*h["max_t"])
    cap=Q(0)
    for _ in range(w):
        cap=1+(1+end)*cap
    error=20*Q(w,int("1"+"0"*20))*cap*cap
    assert error==Q(*h["error"]) and error<COST
    assert cap<=350000 and w<=88
    table=[]
    for t in range(2*w+1):
        g=[0]
        for _ in range(w):
            g.append(g[-1]*(1+t)+t)
        table.append(evaluate(X,cols,two,p,g)[0])
    boxes=[]
    for j,k in enumerate(CHANNELS):
        ref=h["margins"][k]
        assert ref["degree"]==2*w-2
        poly=[interpolate([r[j][side] for r in table]) for side in (0,1)]
        initial=as_rows(poly,end)
        assert [a for a,_ in initial]==ref["numerators"]
        assert [b for _,b in initial]==ref["denominators"]
        assert minimum(initial)==Q(*ref["lower_over_EY"])
        choices=[]
        for den in range(2,106):
            num=(end.numerator*den+end.denominator-1)//end.denominator
            cover=Q(num,den)
            if cover.denominator!=den:
                continue
            rows=as_rows(poly,cover)
            if minimum(rows)>COST+Q(1,FLOORS[j]):
                choices.append((cover,rows))
                break
        cover,rows=choices[0]
        assert cover>=end
        # Independent point checks of compressed homogeneous interpolation.
        for a in (Q(1,1000),end,cover):
            g=[0]
            for _ in range(w):
                g.append(g[-1]*(1+a)+a)
            direct=evaluate(X,cols,two,p,g)[0][j]
            A,B=0,0
            scale=1
            for m,l in reversed(rows):
                A,B=A*a+scale*m,B*a+scale*l
                scale*=cover-a
            assert A*direct[1]==B*direct[0]
        boxes.append(dict(channel=k,degree=len(rows)-1,cover=cover,rows=rows,
            floor=minimum(rows),net=minimum(rows)-COST,original_floor=minimum(initial),
            original_bits=bitmax(initial),bits=bitmax(rows)))
    return dict(p=p,label=label,period=lift["period"],count=n,width=w,max_t=end,
                cap=cap,error=error,boxes=boxes,isolated=src["isolated"],Ch2=src["Ch2"]), (X,cols,two)


def load():
    return json.loads(SOURCE.read_text(),parse_float=lambda s: (_ for _ in ()).throw(ValueError(s)))


def lean_table(lifts):
    ns="ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts"
    out=["import TwinContinuousTiltPolyCertVerifier","import PrimePulseGenerator.RecursivePrimeWaveBankPromotion","","set_option autoImplicit false",
         "namespace "+ns,"","/-- Ascending coefficients reconstructed by twin_replay.py. -/"]
    names=[]
    for r in lifts:
        parent=int(r["label"].split('-')[0])
        key="lift"+str(r["p"])
        names.append(key)
        for k in r["boxes"]:
            assert k["cover"].numerator==1
            if k["channel"]!="noTail":
                assert k["cover"]==Q(1,2)
            a=k["rows"]
            name=key+k["channel"].replace("_","")
            out.append(f'def {name} : List (ℤ × ℤ) := [')
            for j in range(0,len(a),8):
                out.append("  "+",".join(f"({x},{y})" for x,y in a[j:j+8])+("," if j+8<len(a) else "]"))
            out.append("")
        out.extend([f'def {key} : TiltLift :=',
           f'  ⟨{parent},{r["p"]},{r["count"]},{r["period"]},{r["width"]},{r["boxes"][0]["cover"].denominator},',
           f'   {key}noTail,{key}sink,{key}negativecov⟩',
           f'theorem {key}_checked : checkLift {key} = true := by rfl',""])
    out.extend(["def post17 : List TiltLift := ["+",".join(names)+"]","",
      """theorem post17_checked {r : TiltLift} (hr : r ∈ post17) : checkLift r = true := by
  simp only [post17,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact lift19_checked
  · exact lift23_checked
  · exact lift29_checked
  · exact lift31_checked
  · exact lift37_checked

theorem post17_continuous_tilt_certificates :
    ∀ r ∈ post17, ∀ t : ℚ, 0 ≤ t → t ≤ maxTilt r →
      1/625 < noRatio r t - tiltCost r ∧ 1/800 < sinkRatio r t - tiltCost r ∧
      1/100 < negRatio r t - tiltCost r :=
  fun _ hr => lift_bounds (post17_checked hr)

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem five_generated_lifts (n : ℕ) (hl : 6 ≤ n) (hu : n ≤ 10) :
    ∃ r ∈ post17, r.parent = genPrimeAt n ∧ r.prime = genPrimeAt (n+1) ∧
      6*r.period = genPrimorial (n+1) ∧ r.count = generatedCount (n+1) := by
  interval_cases n
  · exact ⟨lift19,by simp [post17],rfl,rfl,rfl,rfl⟩
  · exact ⟨lift23,by simp [post17],rfl,rfl,rfl,rfl⟩
  · exact ⟨lift29,by simp [post17],rfl,rfl,rfl,rfl⟩
  · exact ⟨lift31,by simp [post17],rfl,rfl,rfl,rfl⟩
  · exact ⟨lift37,by simp [post17],rfl,rfl,rfl,rfl⟩
""","end "+ns,""])
    assert len("\n".join(out).splitlines())<400
    return "\n".join(out)


if __name__=="__main__":
    assert __debug__
    data=load()
    print(lean_table([build_one(data,i)[0] for i in range(5)]),end="")
