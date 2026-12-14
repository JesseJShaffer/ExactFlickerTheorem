"""Physical owner carries, depth-band Gram norms and square/cube core extraction."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path
import json, struct
from stride import audit_sources
from roots import quartic_root,ternary_root

HERE=Path(__file__).resolve().parent
GRID=(128,256,512,1024,2048,4096,8192,16384)
CHANNELS=((3,1),(3,2),(5,1),(5,2),(7,1),(7,2))


def primes(n):
    a=bytearray([1])*(n+1);a[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
    return [k for k in range(2,n+1) if a[k]]


def cutoff(n):
    # Head/owner partition only. The factor bank is always the full square cutoff.
    u=n*n+2*n;lo,hi=0,n+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m*m*m<=u:lo=m
        else:hi=m
    return lo


def factor_shell(n):
    l=n*n;u=l+2*n
    rem=list(range(l+1,u+1));out=[{} for _ in rem]
    for p in primes(isqrt(u)):
        for i in range((-l-1)%p,len(rem),p):
            e=0
            while rem[i]%p==0:rem[i]//=p;e+=1
            if e:out[i][p]=e
    for i,(fs,t) in enumerate(zip(out,rem)):
        if t>1:fs[t]=fs.get(t,0)+1
        assert prod(q**e for q,e in fs.items())==l+i+1
    return out


def subsets(ps):
    pairs=[(1,1)]
    for p in ps:pairs.extend([(d*p,-s) for d,s in pairs])
    return pairs


def core(fs):
    r=prod(q for q,e in fs.items() if e==1)
    c=prod(q for q,e in fs.items() if e>=3 and e%2)
    s=prod(q**((e-(3 if e>=3 and e%2 else e%2))//2) for q,e in fs.items())
    return r,s,c


def geode(d,r):
    t=comb(d+1,2)
    return sum((-1)**k*comb(r,k)*(t if k<d-1 else t-1 if k==d-1 else t-d) for k in range(d+1))


def determinant(a):
    if not a:return 1
    a=[row.copy() for row in a];previous=1
    for k in range(len(a)-1):
        pivot=a[k][k]
        if not pivot:return 0  # Here every input is a positive semidefinite Gram.
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                num=a[i][j]*pivot-a[i][k]*a[k][j]
                a[i][j],rem=divmod(num,previous);assert rem==0
        previous=pivot
    return a[-1][-1]


def solve(a,b):
    tab=[[F(x) for x in row]+[F(v)] for row,v in zip(a,b)]
    for k in range(len(tab)):
        p=tab[k][k];assert p
        tab[k]=[v/p for v in tab[k]]
        for j in range(len(tab)):
            if j!=k:
                v=tab[j][k];tab[j]=[x-v*y for x,y in zip(tab[j],tab[k])]
    return [row[-1] for row in tab]


def dot(a,b):return sum(x*y for x,y in zip(a,b))


def gram(rows):
    cols=list(zip(*rows));return [[dot(x,y) for y in cols] for x in cols]


def measurement(rows,values):
    mat=gram(rows);k=len(mat)
    pivots=[]
    for i in range(k):
        idx=pivots+[i];m=[[mat[u][v] for v in idx] for u in idx]
        if determinant(m)>0:pivots=idx
    sub=[[mat[i][j] for j in pivots] for i in pivots]
    sums=[sum(r[i] for r in rows) for i in pivots]
    corr=[sum(r[i]*v for r,v in zip(rows,values)) for i in pivots]
    u=solve(sub,sums);v=solve(sub,corr)
    c=dot(sums,v);a=len(rows)-dot(sums,u);b=dot(values,values)-dot(corr,v)
    assert min(a,b)>=0 and (sum(values)-c)**2<=a*b
    # floor(c + sqrt(a*b)) by exact comparison with integer candidates.
    rad=a*b
    guess=c//1+isqrt(rad.numerator//rad.denominator)
    while guess+1<=c or (guess+1-c)**2<=rad:guess+=1
    assert guess>=sum(values)
    return dict(G=mat,leading_minors=[determinant([row[:i] for row in mat[:i]]) for i in range(1,k+1)],
                independent_columns=pivots,PD=len(pivots)==k,observations=len(rows),dot_mean_projection=str(c),
                remaining_constant_norm_squared=str(a),remaining_residual_norm_squared=str(b),
                raw_cs_squared=len(rows)*dot(values,values),projected_CS_upper_integer=guess)


def phase_columns(records):
    # F7--F9 differences of divisibility indicators at quotient residue x.
    v=[0]*len(CHANNELS);raw=[0]*(len(CHANNELS)*2)
    for x in records:
        for i,(q,e) in enumerate(CHANNELS):
            hi=int(x%q**e==0);lo=int(x%q**(e-1)==0)
            v[i]+=q*hi-lo;raw[2*i]+=hi;raw[2*i+1]+=lo
    return v,raw


def snap(n,factors,mode,z):
    l=n*n;w=2*n;u=l+w
    samples=[];events={};source=Counter();G=defaultdict(Counter)
    histogram=Counter();corehist=Counter();state=Counter();witness=[];sc_extract=0;digest=sha256();sc_digest=sha256(); lower_samples=[]; physical_ranks=Counter()
    for idx,fs in enumerate(factors):
        m=l+idx+1
        if mode!='owner' and not m%2:continue
        head=[q for q in fs if q<=(z if mode!='complete' else n) and (mode=='owner' or q!=2)]
        owners=[q for q in fs if z<q<=n] if mode=='owner' else [1]
        ds=subsets(head);terms=[];rawphase=[];lowphase=[];rank=len(head)
        physical_ranks[sum(q<=n for q in fs)]+=1
        if not head:state['clear']+=1
        if len(fs)==1 and next(iter(fs.values()))==1:state['P']+=1
        for p in owners:
            if mode=='owner':
                source[p]+=int(not head)
                G[p][rank]+=1
            for d,s in ds:
                k=p*d
                if k<=w:state['short']+=s;continue
                if mode=='owner':owner=p
                else:owner=next(q for q in head if d%q==0)
                coface=k//owner;qt,rt=divmod(l,coface);qp,rp=divmod(qt,owner)
                assert (qp,coface*rp+rt)==divmod(l,k)
                quot,rem=divmod(m,k);assert rem==0 and m==(qp+1)*k and u//k==qp+1
                assert ((-l)%k-(2*n+1))%k==(-(n+1)**2)%k
                terms.append(s);rawphase.append(quot%owner);lowphase.append(qp%owner)
                events[(p,d)]=(s,quot%owner,qp%owner,rp)
                state['raw_positive' if s>0 else 'raw_negative']+=1
                t,r=divmod(m,30030);cof,rr=divmod(m,owner)
                assert t*30030+r==cof*owner+rr==m and rr==0
                if len(witness)<8:
                    witness.append([m,t,r,owner,cof,rr,k,quot,quot%owner,rp,coface*rp+rt])
        val=sum(terms)
        v,raw=phase_columns(rawphase)
        if mode=='owner':
            samples.append((v,raw,val));lower_samples.append((phase_columns(lowphase)[0],val))
        if val:
            r,s,c=core(fs);assert r*s*s*c*c*c==m
            if s>1 or c>1:
                sc_extract+=1;sc_digest.update(struct.pack('<Qq',m,val))
                if s>1:assert quartic_root(m//(r*c**3),2)==s
                if c>1:assert quartic_root(m//(r*s*s),3)==ternary_root(m//(r*s*s))==c
            corehist[(s>1,c>1)]+=1;histogram[(rank,val)]+=1
            digest.update(struct.pack('<6q',m,r,s,c,rank,val))
            state['l1']+=abs(val);state['net']+=val;state['addresses']+=1
    s=dict(state);s.update(z=z,mode=mode,rank_signed_histogram=[[a,b,c] for (a,b),c in sorted(histogram.items())],
         core_histogram=[[int(a),int(b),c] for (a,b),c in sorted(corehist.items())],
         SC_addresses=sc_extract,SC_sha256=sc_digest.hexdigest(),physical_core_rows_sha256=digest.hexdigest(),witnesses=witness)
    if mode=='owner':
        assert sum(source.values())+s['P']==s['clear'] and s['short']+s['net']==sum(source.values())
        rr=[a for a,b,v in samples if v];ys=[v for a,b,v in samples if v]
        cr=measurement(rr,ys);entire=measurement([a for a,b,v in samples],[v for a,b,v in samples])
        raw=gram([b for a,b,v in samples if v])
        for i,(p,e) in enumerate(CHANNELS):
            for j,(q,f) in enumerate(CHANNELS):
                assert cr['G'][i][j]==p*q*raw[2*i][2*j]-p*raw[2*i][2*j+1]-q*raw[2*i+1][2*j]+raw[2*i+1][2*j+1]
        pre=s['clear']-s['short']
        cap=0;odd_low=0;maxb=0;model={}
        for p,h in G.items():
            num=sum(geode(6,r)*c for r,c in h.items());low=sum(geode(5,r)*c for r,c in h.items())
            cap+=num//21;odd_low+=-(-low//15)
            assert -(-low//15)<=source[p]<=num//21
            maxb=max(maxb,h[5])
        debit={}
        for d in (3,5,7):
            td=comb(d+1,2)
            lower=-(-sum(geode(d,r)*c for r,c in physical_ranks.items())//td)
            debit[str(d)]=sum(physical_ranks.values())-lower
            assert debit[str(d)]>=len(factors)-s['P']
        faces={}
        for m in (1,2):
            lower=-(-sum(comb(r,m)*geode(5,r-m)*c for r,c in physical_ranks.items() if r>=m)//15)
            assert lower<=physical_ranks[m]
            faces[str(m)]={'lower':lower,'physical_count':physical_ranks[m]}
        s.update(full_shell_odd_degree_D_L=debit,shift_lift_rank_faces=faces,
                 lower_wall_phase_gram_nonzero=measurement([r for r,v in lower_samples if v],ys),
                 lower_wall_phase_gram_all=measurement([r for r,v in lower_samples],[v for r,v in lower_samples]),
                 phase_gram_nonzero_residuals=cr,phase_gram_all_addresses=entire,
                 strict_max_upper_debit_for_positive_floor=pre-1,
                 projected_CS_prime_floor=pre-cr['projected_CS_upper_integer'],
                 source_G5_lower=odd_low,source_U6_upper=cap,source_U6_prime_floor=s['clear']-cap,
                 max_rank5_per_owner=maxb,exact_owner_count=sum(source.values()))
    return s,events


def fullphase(n,z,factors,old):
    # k>2(N+1) common period support; identical cuts at the two shells.
    nf=factor_shell(n+1);l=n*n
    next_hits={};wide=2*(n+1)
    for i,fs in enumerate(nf):
        x=(n+1)**2+i+1
        for p in fs:
            if z<p<=n:
                for d,s in subsets([q for q in fs if q<=z]):
                    k=p*d
                    if k>wide:next_hits[(p,d)]=(s,(x//k)%p)
    keys={key for key in old if prod(key)>wide}|set(next_hits)
    # For all other fixed-bank periods both hit indicators are zero.
    counts=Counter();trans=[[0]*4 for _ in range(4)];check=sha256()
    for p,d in sorted(keys):
        k=p*d;sign=old[(p,d)][0] if (p,d) in old else next_hits[p,d][0]
        qr=[]
        for j in (n,n+1):
            lo=j*j;u=lo+2*j;qh,rm=divmod(lo,d);Q,Rq=divmod(qh,p)
            Q2,R2=divmod(lo,k);assert Q2==Q and R2==rm+d*Rq
            hit=u//k-Q
            assert hit==int((p,d) in (old if j==n else next_hits))
            if hit:assert (Q+1)%p==(old if j==n else next_hits)[p,d][1]
            qr.extend((hit,hit*(Q%p)))
        assert ((-l)%k-(2*n+1))%k==(-(n+1)**2)%k
        counts[(qr[0],qr[2])]+=1
        for i in range(4):
            for j in range(4):trans[i][j]+=qr[i]*qr[j]
        check.update(struct.pack('<6Q',p,d,*qr))
    return dict(columns=['I_N','I_N*(Q_lower mod p)','I_next','I_next*(Q_lower mod p)'],
                gram=trans,determinant=determinant(trans),active_periods=len(keys),
                occupancies=[[a,b,c] for (a,b),c in sorted(counts.items())],
                physical_phase_rows_sha256=check.hexdigest())


def run():
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from intake import check
    check()
    rows=[];records=[]
    for n in GRID:
        fs=factor_shell(n);z=cutoff(n)
        owner,ev=snap(n,fs,'owner',z);head,_=snap(n,fs,'head',z);full,_=snap(n,fs,'complete',n)
        pair=fullphase(n,z,fs,ev)
        stride=audit_sources(n,z,primes(n),{s['mode']:s['SC_sha256'] for s in (owner,head,full)})
        rows.append(dict(N=n,square_stride_audit=stride,owner=owner,odd_head=head,odd_square_bank=full,adjacent=pair))
    row=next(r for r in rows if r['N']==1024);o=row['owner'];h=row['odd_head']
    hist={(a,b):c for a,b,c in h['rank_signed_histogram']}
    assert (o['raw_positive'],o['raw_negative'],o['l1'],o['net'])==(1073,1060,269,13)
    assert (hist[2,1],hist[3,-1],h['SC_addresses'],h['addresses'])==(10,33,17,65)
    out=dict(channels=CHANNELS,grid=GRID,rows=rows)
    (HERE/'results.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print('W2 phase: eight dyadic shells, three different period families, exact sign pincers and two-shell phase Grams.')
if __name__=='__main__':run()
