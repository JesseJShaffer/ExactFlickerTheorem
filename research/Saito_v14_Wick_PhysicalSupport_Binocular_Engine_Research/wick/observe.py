"""Independent post-stage first-owner, direct-rank and connected-pulse verification."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt,prod
import json
from model import HERE,PRIMES,FACES,face_value,windows,encode

def convolution_box(values,r):
    acc=0;out=[]
    for j in range(len(values)+r-1):
        if j<len(values):acc+=values[j]
        if j>=r:acc-=values[j-r]
        out.append(acc)
    return out

def verify_window(name,w,n,track):
    J=len(w)
    if name.startswith('bspline'):
        box=[1];r=J//4
        for _ in range(4):box=convolution_box(box,r)
        shifted=[0,0]+box+[0]
        assert len(shifted)==J
        want=shifted if name=='bspline_cubic' else [a+b for a,b in zip(shifted,shifted[1:]+shifted[:1])]
        assert want==w
    if name=='tri_centered':
        # Convolution of two unequal boxes gives the two central maximum sites.
        assert convolution_box([1]*(J//2),J//2+1)==w
    if name=='cyc_unshifted' or name=='tri_literal_autocorrelation':
        r=J//3 if name=='cyc_unshifted' else J//2
        for x in (0,1,J//2-1,J//2,J//2+1,J-1):
            j=x if name=='cyc_unshifted' else (x-J//2)%J
            assert sum(1 for i in range(r) if (i-j)%J<r)==w[x]

def actual_primes(n):
    L=n*n;U=L+2*n
    bank=bytearray(b'\1')*(n+1);bank[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if bank[p]:bank[p*p::p]=bytes((n-p*p)//p+1)
    slots=bytearray(b'\1')*(2*n)
    for p,valid in enumerate(bank):
        if not valid:continue
        m=((L+p)//p)*p
        if m<=U:slots[m-L-1::p]=bytes((U-m)//p+1)
    assert isqrt(U)==n
    return sum(slots)

def pulse_check(phys,ps,w):
    D=prod(ps);W=sum(w)
    live=[0]*len(phys);moment=0
    for p in ps:
        for i,m in enumerate(phys):
            if m%p==0:live[i]|=1<<ps.index(p)
    price=[prod(p-1 if m>>i&1 else -1 for i,p in enumerate(ps)) for m in range(1<<len(ps))]
    direct=sum(x*price[b] for x,b in zip(w,live))
    for mask in range(1<<len(ps)):
        d=prod(p for i,p in enumerate(ps) if mask>>i&1)
        hits=sum(x for x,b in zip(w,live) if b&mask==mask)
        moment+=(-1)**(len(ps)-mask.bit_count())*(d*hits-W)
    assert moment==direct
    return str(F(direct,W*D))

def case(n,track,group):
    L=n*n;J=n if track=='A' else 2*n;step=2 if track=='A' else 1
    physical=range(L+1,L+2*n+1,step)
    ps=PRIMES[1:] if track=='A' else PRIMES
    ranks=[];owners={};part={}
    for m in physical:
        factors=tuple(p for p in ps if m%p==0);ranks.append(len(factors))
        q=factors[0] if factors else 0;owners[q]=owners.get(q,0)+1
        split=(('lower' if m<n*(n+1) else 'upper' if m>n*(n+1) else 'seam'),m%4)
        part[split]=part.get(split,0)+1
    assert sum(owners.values())==sum(part.values())==J
    result=[]
    for name,w in windows(n,track).items():
        verify_window(name,w,n,track);weight=sum(w);p=group[name]
        rank_mass=[0]*(max(ranks)+1)
        for r,v in zip(ranks,w):rank_mass[r]+=v
        scores={}
        for fn,roots in FACES.items():
            score=F(sum(total*face_value(roots,r) for r,total in enumerate(rank_mass)),weight*face_value(roots,0))
            row=p['faces'][fn]
            assert F(row['wick']['signed_value'])==score==F(row['raw']['signed_value'])
            assert score<=F(rank_mass[0],weight)
            assert F(row['wick']['count_lower'])<=owners.get(0,0) and F(row['raw']['count_lower'])<=owners.get(0,0)
            scores[fn]=str(score)
        checksets=[(ps[0],ps[-1]),tuple(ps[1:5])]
        if n in (128,32768):checksets.append(tuple(ps[-7:]))
        pulse=[{'head':list(s),'value':pulse_check(physical,s,w)} for s in checksets]
        result.append(dict(window=name,scores=scores,rank_mass=rank_mass,connected_direct=pulse))
    return {'n':n,'track':track,'first_owner':[[p,a] for p,a in sorted(owners.items())],
        'chiral_pronic':[[s,c,a] for (s,c),a in sorted(part.items())],'windows':result}

def run():
    data=(HERE/'prospective.json').read_bytes();p=json.loads(data);result=[];prime_rows=[]
    for row in p['source_only_dyadic']:
        n=row['n'];pi=actual_primes(n);assert row['count_interval_exact_product']==[pi,pi]
        prime_rows.append([n,pi])
        for track in ('A','B'):
            group={v['window']:v for v in p['rows'] if (v['n'],v['track'])==(n,track)}
            result.append(case(n,track,group))
    return dict(evidence_class='CERTIFIED_FINITE',forecast_sha256=sha256(data).hexdigest(),direct_rank=result,physical_prime_counts=prime_rows)
if __name__=='__main__':(HERE/'receipt.json').write_bytes(encode(run()))
