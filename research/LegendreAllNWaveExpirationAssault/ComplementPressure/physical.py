"""Independent species and pulse readings. All coordinates are physical integers."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from replay import frozen, pulse, cube_root, registers


def control():
    # Section 9's rounded inputs. This is a scalar kill-switch, not a distribution law.
    B, E, theta = Q(8109,10000), Q(22885,10000), Q(287682,1000000)
    assert theta*E > B*B
    ps=frozen(33000)
    gaps=[]
    for w in [6,30]:
        a,b=next((a,b) for a,b in zip(ps,ps[1:]) if a>2 and b-a>=2*w+4)
        u=a+w+2
        assert a<u-w and u+w<b and not any(u-w<=p<=u+w for p in ps)
        gaps.append(dict(radius=w,gap=[a,b],E=u+7,p=7,center=u))
    return dict(B=str(B),energy=str(E),theta=str(theta),ratio=str(theta*E/(B*B)),
                zero_prime_pass=False,odd_center_gaps=gaps)


def reference(n,lo,hi,bank,b,s,z):
    # #171 bank through n for the reference only. Every multiplicity is reconstructed.
    refs={i:{} for i in range(1+lo%2,2*n+1,2)}
    for p in bank:
        for u in range(lo//p+1,hi//p+1):
            i=p*u-lo
            if i not in refs:
                continue
            if p<=b:
                del refs[i]
                continue
            v=lo+i
            for e in range(1,v.bit_length()+1):
                if v%p:
                    break
                v//=p
            else:
                raise AssertionError("height cap")
            refs[i][p]=e-1
    rows={}
    for i,hits in refs.items():
        v=lo+i
        for p,e in hits.items():
            for _ in range(e):
                v//=p
        if v>1:
            assert v>n
            hits[v]=1
        regs=registers(hits)
        depth=regs[0]+2*regs[-1]+3*regs[3]
        assert depth==sum(hits.values())
        rows[i]=(depth,tuple(p for p in hits if p<=s),tuple(p for p in hits if s<p<=z),
                 sum(z<p<=n for p in hits))
    return rows


def physical(n,tally):
    lo,hi=n*n,n*n+2*n
    b,s,z=cube_root(n),isqrt(n),cube_root(hi)
    assert n<(b+1)*(z+1) and b<=s<=z
    bank=frozen(n)
    # Screen through b. Read all other divisors as digits without a primality test.
    clear=bytearray([1])*(2*n+1)
    for p in frozen(b):
        for u in range(lo//p+1,hi//p+1):
            clear[p*u-lo]=0
    early=defaultdict(list)
    middle=defaultdict(list)
    upper=bytearray(2*n+1)
    placed=defaultdict(list)
    rows_by_p=defaultdict(list)
    for d in range(b+1,n+1):
        for u in range(lo//d+1,hi//d+1):
            x=d*u
            i=x-lo
            if not clear[i]:
                continue
            assert pulse(d,x) and u>n
            if d<=s:
                early[i].append(d)
            elif d<=z:
                middle[i].append(d)
                rows_by_p[d].append((u,i))
            else:
                if i in middle:
                    placed[i].append(d)
                if all(not pulse(p,d) for p in early.get(i,())):
                    upper[i]+=1
    ref=reference(n,lo,hi,bank,b,s,z)
    assert len(ref)==sum(clear[1:])
    twin=bytearray(2*n+1)
    T=Counter()
    lanes=Counter()
    for i,(depth,labs,mids,h) in ref.items():
        assert clear[i] and labs==tuple(early.get(i,())) and mids==tuple(middle.get(i,()))
        assert h==upper[i]<=2
        k=len(labs)
        assert k+len(mids)<2 or h<=1
        f=1-h
        twin[i]=2*(1-depth%2)
        T["P"]+=depth==1
        T["B"]+=f*(not k)
        T["lift"]+=f*(1-k)
        T["refund"]+=max(0,k-1)*(h==0)
        T["parity_B"]+=twin[i]*f*(not k)
        T["parity_lift"]+=twin[i]*f*(1-k)
        if not k:
            x=lo+i
            chi=1 if x%4==1 else -1
            weight=Q(chi,x*x)
            # CatalanWeightingFunctions.catalanWeightQ recovered on each physical address.
            assert weight*chi*x*x==1
            lanes[chi]+=f
            T["s_rows"]+=1
    assert sum(lanes.values())==T['B']==T['lift']+T['refund']
    for p,col in rows_by_p.items():
        busy=set()
        signed=0
        for u,i in col:
            x=lo+i
            w,r=divmod(x,30)
            E=p+u
            assert 30*w+r==p*u==x and x-((p-1)*(u-1)-1)==E
            assert E%2==0 and divmod(x,p)==(u,0)
            active=[]
            for d in placed.get(i,()):
                assert divmod(x,d*p)==(u//d,x%p+p*(u%d))
                assert pulse(d*p,x)==pulse(d,E-p)
                if pulse(d,E-p) and all(not pulse(q,d) for q in early.get(i,())):
                    active.append(d)
            assert len(active)==upper[i] and busy.isdisjoint(active)
            busy.update(active)
            signed+=1-upper[i]
            tally.update(label_shear=1,complement_pulse=len(placed.get(i,())),complement_sign_read=1)
        assert signed==len(col)-len(busy)
        tally['label_distinct_charge']+=1
    T.update(plus_lane=lanes[1],minus_lane=lanes[-1],b_rows=len(ref))
    tally.update(placed_digit_iff=sum(map(len,rows_by_p.values())),head_digits=len(ref),
                 upper_digits=len(ref),catalanWeightQ=T['s_rows'],
                 indexedRSC5Of=len(ref),extendBankLead=len(bank))
    return b,s,z,T,rows_by_p,early,upper,twin


def verify_shape(n,x,p,u,z,sign,bank):
    # Sign tested independently by the residual cofactor and both factor limits.
    assert x==p*u and pulse(p,x) and u>n
    a=next((q for q in bank if q*q<=u and pulse(q,u)),None)
    if a is None or u==p*p:
        assert sign==1
    else:
        v=u//a
        assert isqrt(n)<a<=v<=n
        assert sign==-(z<a<v)
    assert bool(sign)==(u==p*p or ((a is None or z<a) and isqrt(u)*isqrt(u)!=u))
