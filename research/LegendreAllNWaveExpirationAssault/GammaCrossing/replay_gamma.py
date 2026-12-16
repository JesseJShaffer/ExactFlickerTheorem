"""Two norm products, four physical rails, two reciprocal slots. Exact arithmetic only."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod, factorial
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"FoldedWindows"))
import replay_fold
replay_fold.HERE=HERE
from replay_powers import pulse, frozen, towers, cube_root, LARGE

KEYS=("N P cells primitive covered full repeated on bounded_s bounded_z "
      "linear off_fp deleted twice twice_off P1 P5 P7 P11 tips exact_deleted "
      "exact_twice twice_primitive_single").split()


def direct(n):
    """Exhaust every b. Solve for a at each x by integer inversion."""
    result=defaultdict(list)
    for x in range(n*n+1,n*n+2*n+1):
        r=x%12
        if r not in (1,5,7,11):continue
        for b in range(1,n+1):
            t={11:3*b*b-x,7:x-3*b*b}.get(r,x-b*b)
            if t<=0:continue
            a=isqrt(t)
            if a*a==t and a<=n and (a<b or r==7):
                result[x].append((a,b))
    return result


def oppose(n,x,a,b,d,cells,ops,examples):
    u=x//d
    assert pulse(d,x) and d*u==x and d>1 and u>1
    seen={}
    for t in range((n+1)**2):
        i,j=divmod(t,n+1)
        key=(divmod(b*i+a*(n-j),d)[1],divmod(b*i+a*j,u)[1])
        if key not in seen:
            seen[key]=(i,j)
            continue
        I,J=seen[key]
        A,B=abs(i-I),abs(j-J)
        if x%12==11:
            alt=(A,B) if A<B else (3*B-2*A,2*B-A)
        elif x%12==7:
            alt=(A,B) if A*A+3*B*B==x else (B,A//3)
        else:
            alt=tuple(sorted((A,B)))
        assert alt!=(a,b) and alt in cells,(n,x,a,b,d,u,A,B,alt)
        ops["opposite_norm_grid"]+=1
        if Fraction(d,u).denominator!=u:ops["grid_shared_factor"]+=1
        if x in (1331,1067) and str(x) not in examples:
            examples[str(x)]=dict(N=n,x=x,offset=x-n*n,wave_slot_30=divmod(x,30),
                cell=(a,b),source=d,cofactor=u,source_signature=divmod(x,d),
                points=[[I,J],[i,j]],slots=key,return_cell=alt,entry=str(Fraction(2*a*b,x)))
        return
    raise AssertionError(x)


def small(n,ops,examples):
    table=direct(n)
    src=frozen(n)
    z=cube_root(n*n+2*n)
    s=isqrt(n)
    scores=Counter(N=n)
    lanes=defaultdict(Fraction)
    for x in range(n*n+1,n*n+2*n+1):
        roots=towers(x,src)
        P=roots==[(x,x)]
        cells=table[x]
        f=0
        cut=0
        for a,b in cells:
            unit=Fraction(2*a*b,x).denominator==x
            if x<1400:
                H=Fraction(1,factorial(x-1))
                assert 2*a*b*Fraction(1,factorial(x))/H==Fraction(2*a*b,x)
                ops["gamma_entry_read"]+=1
            for t in (2,3,5,7):
                assert Fraction(2*t*a*t*b,x*t*t)==Fraction(2*a*b,x)
                ops["gamma_entry_scale"]+=1
            c=min((p for p,_ in roots if pulse(p,a) and pulse(p,b)),default=n+1)
            assert unit==(c>n)
            cut=max(c,cut)
            f+=unit
            if unit and not P and n<=85:
                for d in range(2,n+1):
                    if pulse(d,x):oppose(n,x,a,b,d,cells,ops,examples)
        m=len(cells)
        F=f>0
        D=m>1
        assert P==(F and not D)
        assert f==0 or f==2**(len(roots)-1)
        if n<=75 and x%2:
            sign=1 if x%4==1 else -1
            lanes[sign,"grid"]+=Fraction(sign*(F and not D),x*x)
            lanes[sign,"pulse"]+=Fraction(sign*P,x*x)
            ops["chi4_catalan_projection"]+=1
        even=prod([-1 for p,v in roots for _ in range(next(k for k in range(1,x.bit_length()+1) if p**k==v))])==1
        wt=2*int(even)
        scores.update(P=P,cells=m,primitive=f,covered=m>0,full=F,repeated=D,on=F-D,
            bounded_s=F-(D and cut>s),bounded_z=F-(D and cut>z),
            linear=F*(2-m),off_fp=m==1 and not F,deleted=(1-P)*(F-D),twice=wt*(F-D),
            twice_off=wt*(m==1),tips=F and len(roots)==1 and not P,
            exact_deleted=0,exact_twice=wt*P,twice_primitive_single=wt*(f==1))
        if P:scores['P'+str(x%12)]+=1
        ops['rail_cell_read']+=1
    for sign in (1,-1):assert lanes[sign,"grid"]==lanes[sign,"pulse"]
    return {k:scores[k] for k in KEYS}


def norm_index(bound):
    vis=[{},{}]
    src=frozen(isqrt(3*bound*bound))
    for s in range(1,bound+1):
        for a,b in [(s,i) for i in range(-s,s+1)]:
            for c in (0,1):
                value=a*a+c*a*b+b*b
                for p,_ in towers(value,src):
                    vis[c].setdefault(p,(a,b,value))
    return vis


def earlier(ops,examples):
    A,B=norm_index(cube_root(1000**2+2000))
    hist=Counter()
    for n in range(30,1001):
        s=isqrt(n)
        z=cube_root(n*n+2*n)
        src=frozen(n)
        for x in range(n*n+1,n*n+2*n+1):
            r=x%12
            if r not in (1,5,7,11):continue
            f=towers(x,src)
            P=f==[(x,x)]
            p,q=f[0][0],f[-1][0]
            g=[i for i,_ in f if i in A and A[i][0]<=z]
            e=[i for i,_ in f if i in B and B[i][0]<=z]
            if r in (7,11):assert P==(not g)
            if r in (5,11):assert P==(not e)
            if not P:assert (not g and not e)==(p>z and p%12==q%12==11)
            ops['dual_norm_read']+=1
            if all(A[i][0]>s for i in g) and all(B[i][0]>s for i in e):
                assert all(i>s and i%12==11 for i,_ in f if i<=n)
                ops['norm_slot_head']+=1
            if p<=z or P:continue
            assert p*q==x and p<=n<q<(z+1)**2
            hist['rail_'+str(r)]+=1
            if not g and not e:hist['inert_pair']+=1
            if r==11:
                hist['same' if g==e else 'crossed']+=1
                if A[g[0]][0]>s and B[e[0]][0]>s:hist['both_late']+=1
                if x==1067: examples["norm1067"]=[f,A[g[0]],B[e[0]]]
                ops['crossed_r11_read']+=1
        if n<=100:
            W=prod(frozen(s))
            fact=factorial(s)
            assert fact<=factorial(s+1)-1 and W<W*next(p for p in src if p>s)
            for x in range(n*n+1,n*n+2*n+1):
                assert (Fraction(x,fact).denominator==fact)==all(not pulse(p,x) for p in frozen(s))
                ops["gamma_scale_unit"]+=1
    return hist


def run(raw):
    rows=[dict(zip(KEYS,map(int,line.split()),strict=True)) for line in raw.splitlines()]
    assert [row['N'] for row in rows]==list(range(30,3501))+LARGE
    ops=Counter()
    examples={}
    totals=Counter()
    tests=Counter()
    first={}
    samples={}
    mins={}
    for row in rows:
        n=row['N']
        if n<=150 or n in (210,568):
            assert small(n,ops,examples)==row
            ops["independent_shell"]+=1
        assert row['P']==sum(row['P'+str(r)] for r in (1,5,7,11))
        assert row['linear']<=row['P']
        assert row['on']<=row['bounded_s']<=row['bounded_z']<=row['P']
        assert row['on']==row['full']-row['repeated']
        assert row['P']==row['covered']-row['repeated']-row['off_fp']
        assert row['exact_deleted']==row['exact_twice']==0
        assert row['twice']<=0 and row['deleted']<=0
        ops['crossover_balance']+=1
        for k in ('on','bounded_s','bounded_z','linear','P1','P5','P7','P11'):
            if row[k]<=0:first.setdefault(k,n)
            tests[k]+=row[k]>0
            mins[k]=min((Fraction(row[k],row['P']),n),mins.get(k,(100,0)))
        if n in (30,32,36,41,42,210,568,1358,1600,2310,3500,*LARGE):samples[n]=row
        tests['off_false_after_deletion']+=row['off_fp']>0
        tests['fully_screened_exact']+=row['P']==row['bounded_z']
        totals.update(row)
    assert examples["1331"]["return_cell"]==(11,22)
    return dict(all_checks_ok=True,native_operator_receipts=ops,
       carrier="Each full open shell N=30..3500 and the listed extras, no mixing between shells.",
       extras=LARGE,shells=len(rows),samples=samples,totals=totals,
       positives=tests,first_failure=first,min_ratio_to_P={k:[str(v),n] for k,(v,n) in mins.items()},
       norm_30_to_1000=earlier(ops,examples),examples=examples,
       producer="gamma_scan.cpp b sweeps versus #171 through-N source intervals, powers retained. ON = full minus repeated. S and Z require at least one cell with no joint source through sqrt N or cube root U to charge a repeat.",
       controls="OFF accepts any single cell. Linear prices every excess cell on each full address. Deleted sets weights of P-1s to zero. Twice gives weight two to even multiplicity, zero otherwise. Weights multiply address scores without changing fibers.",
       independent="Python inverts x,b; Fraction checks 2ab/x; #010 opposite shears on all proper short splits through N=85. Catalan projections checked per sign through N=75. Norm products indexed by source first occurrence on a signed grid.",
       sweep_sha256=sha256(raw).hexdigest(),sources={k:sha256((HERE/k).read_bytes()).hexdigest() for k in
       ["gamma_scan.cpp","../CrescentGrid/pulse_bank.hpp","../CrescentGrid/replay_powers.py","../FoldedWindows/replay_fold.py","../CrescentGrid/replay_crescent.py"]})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(replay_fold.sweep("gamma_scan.cpp")),sort_keys=True,separators=(",",":")))
