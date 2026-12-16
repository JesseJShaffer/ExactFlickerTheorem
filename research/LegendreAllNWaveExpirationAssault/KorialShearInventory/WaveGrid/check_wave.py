"""Physical PrimeEX/RSC and a second, independent #163 rectangular walk."""
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
assert sha256((HERE.parents[1]/"replay.py").read_bytes()).hexdigest() == "873febf556b5e7fe80916cedfbd3371fc5cf8e19f0c7088b68b98c92d3631931"
from replay import Stage, registers, pulse


def gate(d):
    """waveGate after the y screen. Code 0 means square, 1 twin, 2 passes."""
    if isqrt(d)**2 == d:
        return 0
    return 1 if d > 3 and isqrt(d+1)**2 == d+1 else 2


def prime_ex(s,start,stop):
    """#171 square horizon with the #026 vertical powers retained, on physical unit lanes."""
    lo,hi=start*s.W,stop*s.W-1
    register={w*s.W+r:[] for w in range(start,stop) for r in s.slots}
    for p in s.ps[len(s.head):]:
        if p*p>hi:
            break
        for u in range((lo-1)//p+1,hi//p+1):
            x=p*u
            if x not in register:
                continue
            assert pulse(p,x)
            power=p
            for _ in range(hi.bit_length()):
                register[x].append(p)
                power*=p
                if not pulse(power,x):
                    break
    for x,f in register.items():
        terminal=x//prod(f)
        if terminal>1:
            assert terminal*terminal>hi
            f.append(terminal)
        assert prod(f)==x
    return register


def rectangular(s,i,j):
    """Read through z only. Include every wave i..j and a boundary wave."""
    W,z,y=s.W,s.z,s.y
    L,U=i*W,(j+2)*W-1
    bank=[p for p in s.ps if p<=z]
    assert isqrt(U//(z+1))<=z
    medium=bank[len(s.head):]
    A=bytearray(U-L+1)
    for w in range(i,j+2):
        for r in s.slots:
            x=w*W+r
            A[x-L]=all(not pulse(p,x) for p in medium)
    V={d for d in range(z+1,isqrt(U)+1) if d%W in s.units
       and all(not pulse(p,d) for p in s.bank)}
    exterior=bytearray(U-L+1)
    surface=bytearray(U-L+1)
    twin=bytearray(U-L+1)
    @lru_cache(maxsize=65536)
    def passes(u):
        return u%W in s.units and all(not pulse(p,u) for p in medium)
    for d in range(z+1,isqrt(U)+1):
        if d not in V or not (code:=gate(d)):
            continue
        for u in range(max(d,(L-1)//d+1),U//d+1):
            if passes(u):
                k=d*u-L
                assert not exterior[k]
                exterior[k]=code
    for a in bank:
        if a<=y or a*a*(z+1)>U:
            continue
        wave,slot=divmod(U,a)
        for d in range(z+1,min(wave//a,isqrt(U//2))+1):
            if d not in V or not (code:=gate(d)):
                continue
            assert 2*W < a*d
            for b in range(max(a,(L-1)//(a*d)+1,(2*d-1)//a+1),wave//d+1):
                if b%W not in s.units:
                    continue
                k=d*a*b-L
                # Rebase to the first 2-wave window holding the hit in this strip.
                right=min((i+k//W+2)*W-1,U)
                w,r=divmod(right,a)
                assert w//d==b and r+a*(w%d)==right-(k+L)<2*W
                assert not exterior[k]
                if code==2:
                    surface[k]+=1
                else:
                    twin[k]+=1
    return A,exterior,surface,twin


def compare(s,i,j):
    W,y,z=s.W,s.y,s.z
    L,U=i*W,(j+2)*W-1
    A,E,C,T=rectangular(s,i,j)
    counts=[]
    for w in range(j-i+2):
        if w%256==0:
            packet=prime_ex(s,w+i,min(w+i+256,j+2))
        n=Counter()
        window=slice(W*w,W*(w+1))
        n['A']=sum(A[window])
        n['E']=E[window].count(2)
        n['E0']=n['E']+E[window].count(1)
        n['C']=sum(C[window])
        n['C0']=n['C']+sum(T[window])
        for r in s.slots:
            k=w*W+r
            x=L+k
            f=packet[x]
            assert bool(A[k])==(z<f[0])
            if len(f)==1:
                assert not E[k] and not C[k] and not T[k]
                n['P']+=1
                continue
            true=Counter(f)
            tags=registers(true)
            assert tags[0]+2*tags[6]+3*tags[3]==len(f)
            primary=removable=spill=0
            # A d through the square boundary only has prime or two-prime shapes.
            # Use factor order rather than a square test to reconstruct R=0 and R=1.
            es=cs=tw=0
            for idx,p in enumerate(f):
                if idx and f[idx-1]==p:
                    continue
                candidates=[]
                if z<p and p*p<=x:
                    candidates.append((p,2))
                if y<p:
                    candidates.extend((p*q,1 if q==p+2 else 2)
                        for q in sorted(set(f[idx+1:])) if p<q and z<p*q and (p*q)**2<=x)
                for d,rad in candidates:
                    u=x//d
                    g=f.copy()
                    g.remove(p)
                    if p<d:
                        g.remove(d//p)
                    assert g and u==prod(g)
                    if g[0]>z:
                        assert len(g)==1 and es==0
                        es=rad
                        if d>p:
                            n['ext_extra' if rad==2 else 'ext_twin']+=1
                    if u<2*d:
                        continue
                    for a in sorted(set(g)):
                        if a<=y or a*a>u:
                            continue
                        b=u//a
                        cs+=int(rad==2)
                        tw+=int(rad==1)
                        if d==p:
                            primary+=1
                            removable+=pulse(s.q,b)
                            spill+=int(g[0]>y and len(g)==2)
                        if not pulse(s.q,b):
                            n['Cq0']+=1
                            if rad==2:
                                n['Cq']+=1
                            if p<d:
                                n['cap_extra' if rad==2 else 'cap_twin']+=1
            assert (es,cs,tw)==(E[k],C[k],T[k])
            assert not (es and (cs or tw))
            assert bool(A[k])==(es==2 and len(f)==2)
            n['trueC']+=primary
            n['trueD']+=removable
            n['spill']+=spill
            # Delete prime rows or double all even-depth rows.
            for name,mult in [('del',1),('even',2*int(len(f)%2==0))]:
                n[name]+=mult*(A[k]-(es==2))
            n['Eseen']+=int(es==2)
            n['Cseen']+=cs
        assert n['Cseen']==n['C'] and n['Eseen']==n['E']
        assert n['A']+n['ext_extra']==n['P']+n['E'],(w,n)
        assert n['Cq']==n['trueC']-n['trueD']+n['cap_extra']
        assert n['del']<=0 and n['even']<=0
        counts.append(n)
    return counts


def test(n,width):
    s=Stage(n)
    i,j=(s.prev//s.head[-1]+1,s.end) if not width else (s.end-width+1,s.end)
    waves=compare(s,i,j)
    H=sum((Fraction(1,d) for d in range(1,s.y+1) if d%s.W in s.units),Fraction())
    root=isqrt(s.top)
    radius=(root//(s.y+1)+1-s.y)//2
    assert root<=(s.y+1)*(s.y+1+2*radius)
    assert s.q<=s.y<=s.z and root<(s.y+1)**3
    assert all((d in s.members)==(all(not pulse(p,d) for p in s.bank)
        and d%s.W in s.units and all(isqrt(d+r*r)**2!=d+r*r
            for r in range(radius+1) if 2*r+1<d)) for d in range(s.z+1,root+1))
    old=Fraction(0)
    promotions=[]
    for ix,p in enumerate(s.head):
        prefix=s.head[:ix]
        def before_step(k):
            return all(not pulse(h,k) for h in prefix)
        before=sum(Fraction(1,k) for k in range(1,s.y+1) if before_step(k))
        short=sum(Fraction(1,k) for k in range(1,s.y//p+1) if before_step(k))
        after=sum(Fraction(1,k) for k in range(1,s.y+1) if before_step(k) and not pulse(p,k))
        assert p*after+short==p*before and (not old or old==before)
        promotions.append([p,str(before),str(short),str(after)])
        old=after
    assert old==H and s.phi*sum(Fraction(1,k) for k in range(1,s.y+1))<=s.W*H
    rows={}
    for t in range(i,j+1):
        if not s.fresh(t):
            continue
        v=waves[t-i].copy()
        v.update(waves[t-i+1])
        v['true']=v['P']-v['trueC']+v['trueD']
        v['no_q']=v['A']-v['E']-v['C']
        v['off']=v['A']-v['E0']-v['Cq0']
        v['on']=v['A']-v['E']-v['Cq']
        v['harmonic']=H.numerator*(v['A']-v['E'])-2*H.denominator*v['C']
        assert v['on']==v['true']-v['ext_extra']-v['cap_extra']
        assert v['off']==v['on']-v['ext_twin']-v['cap_twin']
        rows[t]=v
    debt={t:v['P']-v['spill'] for t,v in rows.items()}
    cuts=[t for t in debt if i<t<j or not width]
    cuts=[t for t in cuts if (t-1 not in debt or debt[t]<debt[t-1]) and (t+1 not in debt or debt[t]<=debt[t+1])]
    def profile(T):
        return dict(count=len(T),metrics={key:dict(positive=sum(rows[t][key]>0 for t in T),
            minimum=min((rows[t][key],t) for t in T),maximum=max((rows[t][key],t) for t in T))
            for key in ('true','no_q','off','on','harmonic','del','even','ext_extra','cap_extra')})
    data=dict(n=n,W=s.W,phi=s.phi,q=s.q,z=s.z,y=s.y,U=s.top,first=i,last=j,H=str(H),exact_radius=radius,promotion=promotions,
              all=profile(rows),troughs=profile(cuts) if cuts else None,
              witnesses={t:dict(rows[t]) for t in set([min(rows,key=lambda t: rows[t]['on'])]+
              ([44713,53872,54924,55568] if n==3 else []))},
              hash=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest())
    if n==3:
        assert len(cuts)==14294 and len(rows)==50336
        assert [t for t in rows if rows[t]['off']<=0]==[55568]
        assert all(v['on']>0 for v in rows.values())
        assert 55568*s.W+17==41*43*6619 and 41*43==42**2-1
        assert rows[55568]['ext_twin']==1
    print(n,len(rows),len(cuts),[(k,r['positive'],r['minimum'][0]) for k,r in data['all']['metrics'].items()],flush=True)
    return data


if __name__=='__main__':
    assert __debug__
    results=[test(n,w) for n,w in [(3,0),(4,120),(5,20)]]
    out=dict(all_checks_ok=True,stages=results,native_operator_receipts={
        'dual_blocks':sum(r['all']['count'] for r in results),
        'promotion_steps':sum(len(r['promotion']) for r in results),
        'indexed_rows':sum((r['last']-r['first']+2)*r['phi'] for r in results)},operators={
        'rectangular':'#163 unitB_single_digit on every incidence after #171 and waveGate',
        'independent':'#026 indexedRSC5Of on both physical waves via exact prime powers',
        'address':'55568 * 210 + 17 = 41 * 43 * 6619. At R=1, 1763 + 1 = 42^2 removes the extra exterior digit.',
        'ablations':'R=0 versus R=1 at q. no_q leaves the final digit unfiltered.',
        'promotion':'PrefixCoset_Definition / waveH_promotion exact on every preceding ruler',
        'controls':'del removes prime addresses. even doubles the even total-depth rows only. Both test the supply less exterior charge before the nonnegative cap.'})
    (HERE/'receipt_wave.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
