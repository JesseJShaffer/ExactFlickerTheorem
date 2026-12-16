"""Exact column and address replay. Binary words are little-endian, offset 1 at bit 0."""
from collections import Counter, defaultdict
from hashlib import sha256
from fractions import Fraction
from math import isqrt, prod
from io import BytesIO
from pathlib import Path
import sys
import json

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"FoldedWindows"))
import replay_fold
replay_fold.HERE=HERE
from replay_fold import sweep, frozen, pulse, cube_root, towers, subsets, LARGE

def root(u,k):
    assert u>=1 and k>=1
    a,b=1,u+1
    for _ in range(u.bit_length()+1):
        if b-a<=1:break
        m=(a+b)//2
        if m**k>u:b=m
        else:a=m
    assert a**k<=u<(a+1)**k
    return a

def roots(n):
    l=n*n
    u=l+2*n
    k=u.bit_length()-1
    prime=frozen(k)
    all_odd=defaultdict(list)
    bare=defaultdict(list)
    for j in range(3,k+1,2):
        a=root(u,j)
        r=2 if j==3 else 3
        assert root(root(u,j),r)==root(u,j*r)
        assert root(u//(a**(j-2)),2)>=a
        if j==11:
            assert a<=root(u//((a*a)**3),5)
            if ((a+1)**2)**3<=u:
                assert a+1>root(u//(((a+1)**2)**3),5)
        x=a**j
        if x>l:
            all_odd[x-l-1].append(j)
            if j in prime:bare[x-l-1].append(j)
    assert set(bare)==set(all_odd)
    return bare,all_odd

def project(word,lags):
    for h in lags:word^=word>>h
    return word

def response(n,s,rays,cube,high,full,large,raw,tips,prime):
    H=2*n
    lags=range(s+1,2*s+1)
    span=sum(lags)
    w=H-span
    mask=(1<<w)-1
    assert w>cube_root(n*n+H)>=len(rays)
    # e^2*d is the period. Every low column is killed, independently of phase.
    poly=1
    for h in lags:poly^=poly<<h
    assert poly.bit_length()==span+1 and poly&1
    def apply(word):return project(word,lags)&mask
    def column(j):
        a=j-span
        return (poly<<a if a>=0 else poly>>-a)&mask
    def image(js):
        a=0
        for j in js:a^=column(j)
        return a
    V={}
    covered=0
    whole=0
    for j in sorted(rays):
        a=column(j)
        covered|=a
        if j>=span:
            whole|=((1<<(span+1))-1)<<(j-span)
        else:whole|=(1<<(j+1))-1
        for _ in range(len(rays)+1):
            if not a:break
            k=a.bit_length()
            if k not in V:
                V[k]=a
                break
            a^=V[k]
    def rem(word):
        for k in sorted(V,reverse=True):
            if word>>(k-1)&1:word^=V[k]
        return word
    y=apply(high)
    f=apply(large)
    assert y==apply(cube) and f==apply(full)
    if n<=150:
        for k in range(1,2*s+1):
            assert pulse(k, k*(s//k+1)) and k*(s//k+1) in lags
        assert y==image(i for i in range(H) if high>>i&1)
        # Triangular rank on the first w inputs, no projected rank assumed.
        assert all(column(i).bit_length()==i+1 for i in range(w))
    corr=image(tips)
    assert corr==apply(full&sum(1<<i for i in tips))
    t=f^corr
    deleted=apply(cube^prime)
    full_deleted=apply(full^prime)
    assert not rem(deleted) and full_deleted==corr
    assert t==apply(prime) and rem(y)==rem(t)
    assert not (high&prime or large&prime)
    # On a deleted carrier, the low m=1 column has holes. Include the defect.
    assert apply(high)^apply(prime)==deleted and apply(large)^apply(prime)==full_deleted
    # Doubling any retained subset, including the even ranks, gives an all-even word.
    doubled=apply((cube^cube)&((1<<H)-1))
    assert doubled==0
    return dict(cube_defect=rem(deleted).bit_count(),full_defect=(full_deleted^corr).bit_count(),
                doubled_defect=doubled.bit_count(),W=w,rank=len(V),odd=y.bit_count(),span_support=poly.bit_count(),
                free=(mask^covered).bit_count(),naive=(y&~whole).bit_count(),
                outside=(y&~covered).bit_count(),reduced=rem(y).bit_count(),
                full=t.bit_count(),off_delete=rem(apply(raw^prime)).bit_count(),
                invalid_delete=rem(apply(high&~prime)).bit_count())

def independent(n,words,checks,examples):
    L=n*n
    U=L+2*n
    s=isqrt(n)
    z=cube_root(U)
    src=frozen(n)
    check=[0]*7
    weights=[Fraction(),Fraction()]
    control=[Fraction(),Fraction()]
    bare,_=roots(n)
    seen=set()
    for i,x in enumerate(range(L+1,U+1)):
        F=towers(x,src)
        P=len(F)==1 and F[0][0]==x
        A=[(p,sum(pulse(p**j,v) for j in range(1,v.bit_length()+1))) for p,v in F]
        T=prod(p**(j//2) for p,j in A)
        D=prod(p for p,j in A if j%2)
        assert D*T*T==x and D>1 and D not in seen
        seen.add(D)
        vals={}
        for S in subsets([p for p,j in A if j>=2]):
            e=prod(S)
            tau=prod(j+1-2*int(p in S) for p,j in A)
            assert tau%2==0
            vals[e]=tau//2
        bits=[sum(a for e,a in vals.items() if e<=z)%2,0,sum(vals.values())%2,
              0,vals[1]%2,0,int(not P)]
        assert bits[2]==(len(F)==1)
        q=[]
        for e,a in vals.items():
            if n>150 and (n,x)!=(210,44149):
                if e*e>2*s:continue
                upto=min(n//e,2*s//(e*e))
            else:upto=n//e
            marks=[d for d in range(1,upto+1) if pulse(e*e*d,x)]
            if upto==n//e:assert len(marks)==a
            if (n,x) in [(11,125),(18,343),(34,1183),(210,44149),(6,48),(45,2048),(181,32768)]:
                q.extend([[e,d,e*e*d,x//(e*e*d)] for d in marks])
            for cutoff,key in [(2*s,1),(2*s,3),(s,5)]:
                if e<=z or key==3:
                    bits[key]^=sum(e*e*d<=cutoff for d in marks)%2
        bits[1]^=bits[0]
        bits[3]^=bits[2]
        bits[5]^=bits[0]
        for j,bit in enumerate(bits):check[j]|=bit<<i
        if not P:
            for c in sorted({1,s,z,n,*vals}):
                f=sum(a for e,a in vals.items() if e<=c)%2
                if c>=T:assert f==(len(F)==1)
                if f:
                    assert any(p==D for p,v in F)
                    if c**3<=U:assert D<=U//c**2
                    if len(F)>1:assert T>c and D<=U//(c+1)**2
                    checks["excess_bound"]+=1
        if x%2:
            lane=(x%4)//2
            weight=Fraction((-1)**lane,x*x)
            weights[lane]+=weight*(bits[2] and i not in bare)
            control[lane]+=weight*P
        if q:
            examples[str(x)]=dict(n=n,wave30=x//30,slot30=x%30,offset=i+1,
                factors=A,kernel=D,amplitude=T,half_counts=vals,marks=q,readings=bits)
        checks["square_source_iff"]+=1
        checks["amplitude_rebase"]+=1
        checks["amplitude_rank_iff"]+=1
    assert weights==control
    checks["dual_chiral_comparison"]+=1
    if words is not None:assert words==check,(n,check,words)
    return check

def run(raw):
    data=BytesIO(raw)
    checks=Counter()
    examples={}
    summary=Counter()
    few={}
    samples={}
    failed=defaultdict(list)
    for n in [6,11,18]:
        a=independent(n,None,checks,examples)
        assert a[2]&~sum(1<<i for i in roots(n)[0])==((1<<(2*n))-1)^a[6]
    leak=examples['48']
    assert 48==3*2**4 and root(48//16,1)==3 and sum(leak['half_counts'].values())==8
    # Including the non-squarefree scale 4 contributes an extra mark at 48.
    assert [d for d in range(1,6//4+1) if pulse(4*4*d,48)]==[1]
    for n in list(range(30,3501))+LARGE:
        L=n*n
        U=L+2*n
        s=isqrt(n)
        z=cube_root(U)
        size=(2*n+7)//8
        words=[int.from_bytes(data.read(size),'little') for _ in range(7)]
        cube,high,full,large,raw1,half,composite=words
        prime=((1<<(2*n))-1)^composite
        bare,all_odd=roots(n)
        candidates=sum(1<<i for i in bare)
        tips=[i for i in bare if full>>i&1]
        assert full&~candidates==prime and prime&~cube==0 and not prime&candidates
        rays={v*isqrt(U//v)**2-L-1 for v in range(1,z+1) if v*isqrt(U//v)**2>L}
        assert (cube&composite)&~sum(1<<i for i in rays)==0
        assert set(bare)<=rays
        if n<=230 or n in [568,1326,2310]:
            independent(n,words,checks,examples)
            summary['independent_shells']+=1
        t=response(n,s,rays,cube,high,full,large,raw1,tips,prime)
        if n<=150:
            assert project(cube^half,range(s//2+1,s+1))&((1<<(2*n-sum(range(s//2+1,s+1))))-1)==0
        if n in [30,34,36,45,90,181,210,568,2310,3500,*LARGE]:
            samples[n]=dict(t,prime=prime.bit_count(),z=z,s=s,tips=bare,rays=len(rays),
                            lit_tips=len(tips),cube_surplus=cube.bit_count()-prime.bit_count())
        for key in ['naive','outside','reduced','full']:
            if t[key]==0:failed[key].append(n)
            few[key]=min((t[key],n),few.get(key,(t[key],n)))
        checks.update(shift_surplus=1,upper_projects=2,period_necessity=1,
            root_slots_sound=1,exact_excess_slots=1,tip_root_slots=1,cube_response_count=1)
        summary.update(shells=1,primes=prime.bit_count(),tips=len(bare),active_tips=len(tips),
            odd_exponent_visits=sum(map(len,all_odd.values())),prime_exponent_visits=sum(map(len,bare.values())),
            rank_loss=len(rays)-t['rank'],zero_free=t['free']==0,
            off_scale1_deletion_false=t['off_delete']!=0,invalid_low_deletion_false=t['invalid_delete']!=0,
            cube_forward=t['reduced']>0,full_forward=t['full']>0,
            cube_and_full_delete_false=t["cube_defect"]+t["full_defect"],doubled_even_false=t["doubled_defect"])
    assert not data.read(1)
    assert examples["125"]["readings"][2] and examples["2048"]["readings"][2]
    assert samples[181]["tips"][6]==[3,5]
    return dict(all_checks_ok=True,summary=summary,
        carrier="N=30..3500 plus extras. Lower square excluded, upper square excluded, all intervening addresses.",
        extras=LARGE,examples=examples,native_operator_receipts=checks,
        producer="period_trace.cpp. Recursively generated square bank, quotient intervals on e^2*d, no label on x. Two annihilated upper words and independent through-N classification.",
        independent="Python reconstructs Newton and whole-tower support and all scales from exact factors on the small subset. Separate Catalan projections on the two odd lanes.",
        controls="Off e=1 leaks on deletion. Using just the high columns after deleting primes ignores a defect in the low constant column. Correct weighted deletion keeps the defect. Doubled support vanishes termwise.",
        failure_counts={k:[len(v),v[:12]] for k,v in failed.items()},minimum_count_N=few,
        sample=samples,sweep_sha256=sha256(raw).hexdigest(),sources={p:sha256((HERE/p).read_bytes()).hexdigest()
        for p in ["period_trace.cpp","../CrescentGrid/pulse_bank.hpp","../CrescentGrid/replay_powers.py",
                  "../FoldedWindows/replay_fold.py","../CrescentGrid/replay_crescent.py"]})

if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(sweep("period_trace.cpp")),sort_keys=True,separators=(",",":")))
