"""Independent per-source congruence repricer, native proper-source witnesses and Lucas proof checker."""
import csv
from math import gcd,isqrt
from functools import lru_cache
import numpy as np

@lru_cache(maxsize=16)
def primes(m):
    if m<2:return []
    slots=bytearray([1])*(m+1)
    slots[:2]=bytes(2)
    for i in range(2,isqrt(m)+1):
        if slots[i]:slots[i*i::i]=bytes((m-i*i)//i+1)
    return [i for i in range(2,m+1) if slots[i]]

def onset_audit(W,M,head,path):
    rows=list(csv.DictReader(path.open()))
    pos={}
    for r in rows:pos.setdefault(int(r['r']),{})[int(r['k'])]=int(r['first_censored_at_M'])
    hi=(M+1)*W+2048
    ps=np.array([p for p in primes(isqrt(hi)) if p>head],dtype=np.int64)
    inv=np.array([pow(W,-1,int(p)) for p in ps],dtype=np.int64)
    reports=[]
    for r,expected in pos.items():
        seq=[];d=r
        while len(seq)<32:
            if gcd(d,W)==1:seq.append(d)
            d+=2
        owners=[]
        for a in seq:
            qphase=(-a*inv)%ps
            birth=np.maximum(0,(ps*ps-a+W-1)//W)
            first=birth+(qphase-birth)%ps
            label=np.zeros(M,dtype=np.int64)
            for j in np.flatnonzero(first<M)[::-1]:
                p=int(ps[j]);w=int(first[j]);label[w::p]=p
            owners.append(label)
        lane=np.ones(M,dtype=bool);observed=[];witness=[]
        for j,(a,labs) in enumerate(zip(seq,owners),1):
            lane &= labs>0
            if j not in expected:continue
            hit=np.flatnonzero(lane);w=int(hit[0]) if len(hit) else M
            assert w==expected[j],(W,M,r,j,w,expected[j])
            observed.append([j,w])
            if w<M:
                # Keep every factor placement of this strict synchronized block.
                members=[]
                for aa,lb in zip(seq[:j],owners[:j]):
                    n=w*W+aa;q=int(lb[w]);u,rem=divmod(n,q)
                    assert q>head and q<=u and rem==0 and q<=isqrt(n)
                    t,rr=divmod(n,W);members.append([t,rr,q,u,rem])
                witness.append([j,w,members])
        reports.append(dict(r=r,onsets=observed,located_blocks=witness))
    return reports

def direct_small(csvname):
    # New physical census (no source congruences or Boolean word ops) on a small wheel.
    W=30030;M=3;head=13
    good=bytearray([1])*((M+1)*W)
    good[0:2]=bytes(2)
    for p in range(2,isqrt(len(good)-1)+1):
        if good[p]:good[p*p::p]=bytes((len(good)-1-p*p)//p+1)
    unit=[a for a in range(1,W,2) if gcd(a,W)==1];rr=unit+[W+x for x in unit]
    first={k:[] for k in [1,2,4,8,16,32]}
    for j in range(len(unit)):
        runs=[]
        for t in range(M):
            ct=0
            while ct<32 and t*W+rr[j+ct]>1 and not good[t*W+rr[j+ct]]:ct+=1
            runs.append(ct)
        for k in first:first[k].append(next((t for t,c in enumerate(runs) if c>=k),M))
    actual={int(r['g']):r for r in csv.DictReader(csvname.open())}
    for g in [2,4,20,50,154,282,540,1586]:
        truth={k:[] for k in first}
        for i,a in enumerate(unit):
            if gcd(a+g,W)>1:continue
            from bisect import bisect_left
            j=bisect_left(rr,a+g);assert rr[j]==a+g
            need=int(a<=head)
            for k,values in first.items():
                for b in range(i+1,j-k+1):
                    carry,index=divmod(b,len(unit))
                    need=max(need,values[index]-carry)
                t=need
                for _ in range(3):
                    c,at=divmod(j,len(unit))
                    if not ((first[1][i]<M and t==first[1][i]) or (first[1][at]<M and t+c==first[1][at])):break
                    t+=1
                truth[k].append(t*W+a)
        early=[p for p,q in zip(primes(23),primes(23)[1:]) if p<=head and q-p==g]
        for k,vals in truth.items():assert min(vals+early)==int(actual[g][f'K{k}'])
    return 48

def factors(n,ps):
    d=n;out=[]
    for p in ps:
        if p*p>d:break
        if d%p:continue
        e=0
        while d%p==0:d//=p;e+=1
        out.append([p,e])
    if d>1:out.append([d,1])
    return out

def proofs(gaps):
    ps=primes(isqrt(max(x+g for g,x in gaps))+1)
    nodes={}
    def add(n):
        if n in nodes:return
        if n==2:nodes[n]={'fac':[],'a':None};return
        fx=factors(n-1,ps)
        for q,_ in fx:add(q)
        for a in range(2,n):
            if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,_ in fx):break
        else:raise ValueError(f'no order witness for {n}')
        nodes[n]=dict(fac=fx,a=a)
    cert=[]
    for g,x in sorted(gaps):
        add(x);add(x+g)
        entries=[]
        if x!=2:
            for n in range(x+2,x+g,2):
                for q in ps:
                    if n%q==0:break
                else:raise ValueError(f'no proper factor {n}')
                assert 1<q<n and n%q==0
                entries.append(q)
        else:assert g==1
        cert.append({'g':g,'left':x,'right':x+g,'consecutive_odd_interior_divisors':entries})
    out=dict(evidence_class='POST_OPENING_CERTIFIED_ENDPOINT_AND_INTERIOR',node_method='full n-1 factorization with Lucas order test; terminal node 2',even_interior='every positive even interior value exceeds 2 and has proper factor 2',prime_nodes=nodes,certificates=cert)
    verify_proofs(out)
    return out

def verify_proofs(out):
    nodes={int(k):v for k,v in out['prime_nodes'].items()}
    accepted=set()
    for n,row in sorted(nodes.items()):
        if n==2:assert row==dict(fac=[],a=None);accepted.add(n);continue
        fac=row['fac'];a=row['a'];prod=1
        assert 1<a<n and pow(a,n-1,n)==1
        assert [p for p,e in fac]==sorted(set(p for p,e in fac))
        for p,e in fac:
            assert p in accepted and e>=1
            prod*=p**e
            assert gcd(pow(a,(n-1)//p,n)-1,n)==1
        assert n-1==prod;accepted.add(n)
    for row in out['certificates']:
        p,q=row['left'],row['right'];assert p in accepted and q in accepted and q-p==row['g']
        ix=[x for x in range(p+1,q) if x%2]
        assert all(x>2 for x in range(p+1,q) if x%2==0)
        div=row['consecutive_odd_interior_divisors'];assert len(ix)==len(div)
        for n,d in zip(ix,div):assert 1<d<n and n%d==0
    return len(accepted)
