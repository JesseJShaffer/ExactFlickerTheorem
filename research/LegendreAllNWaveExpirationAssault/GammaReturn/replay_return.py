"""From a smaller denominator to the physical shell, checked against both coordinate sweeps."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"GammaCrossing"))
import replay_gamma as sector
from replay_powers import pulse,frozen,cube_root,towers,LARGE
sector.replay_fold.HERE=HERE

KEYS="N s z P F R bare As Az Ds Dz Js Jz deleteS deleteZ evenS evenZ lossS lossZ cells".split()


def allowed(v,g):
    """#023 primeSupportFinset and the two signed Gamma shifts."""
    a,b=g%4==1,g%3==1
    return a==b if v%12==11 else b if v%12==7 else a


def primitive(v,src):
    """The prime status here is independently reconstructed through the lower scale."""
    f=towers(v,src)
    return all(allowed(v,p) for p,_ in f),f==[(v,v)]


def direct_cell(n,ops):
    src=frozen(n)
    U=n*n+2*n
    lanes=defaultdict(Fraction)
    for x,cells in sector.direct(n).items():
        F,P=primitive(x,src)
        seen=set()
        for a,b in cells:
            v=Fraction(2*a*b,x).denominator
            g=isqrt(U//v)
            h,t=divmod(n,g)
            assert g*g*v==x and h==isqrt(v)
            assert g*(a//g)==a and g*(b//g)==b
            assert Fraction(2*(a//g)*(b//g),v).denominator==v
            assert t*(2*g*h+t)+(x-n*n)==g*g*(v-h*h)
            assert primitive(v,src)[0]
            assert all((n*n<r*r*v)==(g<=r) for r in (1,2,3,5,7,isqrt(n),cube_root(U)))
            if len(cells)==1:assert primitive(v,src)[1]
            seen.add(v)
            ops["gamma_decode"]+=1
            ops["parent_phase"]+=1
        assert F==(x in seen)
        sign=1 if x%4==1 else -1
        lanes[sign,'reference']+=Fraction(sign*P,x*x)
        lanes[sign,'cells']+=Fraction(sign*(len(cells)==1 and F),x*x)
    for sign in [1,-1]:assert lanes[sign,'reference']==lanes[sign,'cells']
    ops["two_catalan_lanes"]+=1


def phases(ops):
    for p in frozen(1300)[2:]:
        squares={i*i%p for i in range(1,p//2+1)}
        for v,k in [(1,1),(5,1),(7,3),(11,-3)]:
            assert allowed(v,p)==((-k)%p in squares)
            ops["phase_allow_iff"]+=1
    src=frozen(32)
    for x in range(5,951):
        if x%12 not in (1,5,7,11):continue
        k=-3 if x%12==11 else 3 if x%12==7 else 1
        assert primitive(x,src)[0]==any((j*j+k)%x==0 for j in range(x))
        ops["slope_shear_step"]+=1


def inverse(n,src,ops,examples):
    """No upper-shell cells or prime labels are read by this function."""
    L=n*n; U=L+2*n
    s=isqrt(n); z=cube_root(U)
    seed=src[:bisect_right(src,s)]
    result={}
    for v in range(1,U//(s+1)**2+1):
        if v%12 not in (1,5,7,11):continue
        g=isqrt(U//v)
        x=g*g*v
        if x<=L: continue
        assert g>s and g<=n and v<(s+1)**2
        if any(pulse(p,g) for p in seed):continue
        assert x%12==v%12 and v<=n
        F,P=primitive(v,seed)
        if not F:continue
        ops["small_parent_inj"]+=1
        if allowed(v,g):continue
        assert x not in result
        result[x]=(g,int(P),int(g>z))
        ops["off_parent_image"]+=1
        if g>z:
            assert v<=z
            ops["cube_price_hits"]+=1
        if n in (33,88,510510,2000000) and (n<=88 or g>z):
            h,t=divmod(n,g)
            assert isqrt(v)==h
            parent=sector.direct(h)[v] if h<130 else []
            examples[x]=dict(N=n,offset=x-L,wave_slot30=divmod(x,30),source=g,
                quotient_remainder=divmod(x,g),parent_shell=h,phase=t,denominator=v,
                parent_coordinates=parent,lifted=[(g*a,g*b) for a,b in parent],
                parent_is_prime=P,kind='single' if P else 'repeat',
                directions=(g%4==1,g%3==1),rail=v%12)
    return result


def run(raw):
    totals=Counter()
    ops=Counter()
    tests=Counter()
    minima={}
    examples={}
    phases(ops)
    early=json.loads((HERE.parent/"GammaCrossing"/"receipt_gamma.json").read_text())
    samples={}
    src=frozen(cube_root(2000000**2+4000000))
    events={}
    tested=[]
    for line in raw.splitlines():
        key,*fields=line.split()
        if key==b'e':
            x,g,Q,Z,D=map(int,fields)
            assert x not in events and (not Q or D==3)
            events[x]=(g,Q,Z)
            continue
        assert key==b'n'
        m=dict(zip(KEYS,map(int,fields),strict=True))
        n,s,z,P=(m[k] for k in ('N','s','z','P'))
        assert s==isqrt(n) and z==cube_root(n*n+2*n)
        tested.append(n)
        if n<=120 or n==210:direct_cell(n,ops)
        expected=inverse(n,src,ops,examples)
        assert events==expected,(n,events,expected)
        for band,R in [('s',s),('z',z)]:
            leads=[Q for g,Q,Z in expected.values() if g>R]
            singles=sum(leads)
            repeats=len(leads)-singles
            bank=bisect_right(src,(n*n+2*n)//(R+1)**2)
            assert m['A'+band]==m['F']+len(leads)
            assert m['J'+band]==P+singles
            assert P+m['D'+band]==m['F']+repeats
            assert m['delete'+band.upper()]==singles
            assert m['even'+band.upper()]==0 and m['loss'+band.upper()]<=0
            assert m['J'+band]-singles==P and singles<=bank
            tests['uncorrected_positive_after_deletion_'+band]+=singles>0
            tests['corrected_positive_'+band]+=m['J'+band]-singles>0
            tests['corrected_positive_deleted_'+band]+=m['delete'+band.upper()]-singles>0
            tests['corrected_positive_even_'+band]+=m['even'+band.upper()]>0
            tests['unpriced_repeat_cost_positive_'+band]+=P>repeats
            tests['whole_small_bank_paid_'+band]+=m['J'+band]>bank
            ops['single_return_balance']+=1
            ops['double_return_balance']+=1
            for name,val in [('single_correction',singles),('repeat_correction',repeats),('whole_bank',bank)]:
                m[name+'_'+band]=val
            for name,val in [('bank',m['J'+band]-bank),('exact',P),('repeat_floor',P-repeats)]:
                label=name+'_'+band
                minima[label]=min((val,n),minima.get(label,(10**9,0)))
        events={}
        if str(n) in early['samples']:
            q=early['samples'][str(n)]
            assert [P,m['F'],m['R'],m['bare'],m['cells']]==[q['P'],q['full'],q['repeated'],P+q['off_fp'],q['cells']]
            for r in ('s','z'):assert m['F']-m['D'+r]==q['bounded_'+r]
            ops['two_sweep_match']+=1
        if n in [30,33,36,88,210,540,2310,3500,*LARGE]:samples[n]=m
        totals.update(m)
    assert tested==list(range(30,3501))+LARGE and not events
    return dict(all_checks_ok=True,carrier="Full open N square shell, 30..3500 consecutive plus nine samples",extras=LARGE,
        forward="C++ #171 quotient pulse, whole towers, coordinate sweep on a. Leg filter on the actual two coordinates.",
        backward="Python Crescent decoder applied to each possible lower denominator. The inverse does not inspect the forward labels.",
        ablation="OFF charges repeated addresses unconditionally within the head or admits uncorrected singles. ON restores each signed correction via smaller shells only.",
        deletion="The same physical weights are used at the recovered address. Every false single has depth three. Doubling even depths needs no single correction.",
        samples=samples,examples=examples,totals=totals,tests=tests,minima=minima,
        native_operator_receipts=ops,shells=len(tested),sweep_sha256=sha256(raw).hexdigest(),
        sources={a:sha256((HERE/a).read_bytes()).hexdigest() for a in
          ['return_scan.cpp','../GammaCrossing/replay_gamma.py','../GammaCrossing/receipt_gamma.json',
           '../CrescentGrid/pulse_bank.hpp','../CrescentGrid/replay_powers.py','../FoldedWindows/replay_fold.py','../replay.py']})

if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(sector.replay_fold.sweep('return_scan.cpp')),sort_keys=True,separators=(',',':')))
