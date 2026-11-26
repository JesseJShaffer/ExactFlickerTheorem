"""NSC-18. Discrete pincer, exact Newton runs and fraction signatures."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
import heapq
from math import comb, factorial, gcd, isqrt

import numpy as np

from batch_common import (COUPLINGS,FAMILIES,SOURCE,WHEELS,audit_sieve,donors,ray,run_topic,source_fields)

K=1<<72
KEYS=('Burau','QM','CM','F3')


def energy(M, left, right, points):
    rr=[left,*[int(x) for x in points],right]
    a,b,c,f=[],[],[],[]
    lower=0
    for x,y in zip(rr,rr[1:]):
        d=(y-x)**2; t=(x+y)**2
        a.append(d)
        b.append(d*(4*M*M+t))
        f.append(d*(4*M*M+2*t))
        v,r=divmod(K*4*M*M*d,(M*M+x*x)*(M*M+y*y))
        c.append(v+bool(r))
        lower+=v
    return (a,b,c,f), lower


def greedy_capacity(deficit, edges):
    if deficit<=0:
        return 0
    h=[(-Fraction(e,2),e,1) for e in edges if e]
    heapq.heapify(h)
    used=0; cover=Fraction(0)
    while cover<deficit:
        gain,e,k=heapq.heappop(h)
        cover-=gain
        used+=1; k+=1
        heapq.heappush(h,(-Fraction(e,k*(k+1)),e,k))
    return used


def cell_metrics(M,L,H,R,S):
    er,_=energy(M,L,H,R)
    es,cs_low=energy(M,L,H,S)
    r=[sum(x) for x in er]
    s=[sum(x) for x in es]
    s[2]=cs_low
    old=(max(er[0])<max(es[0])) or (r[0]<max(es[0]))
    tests={'count':len(R)>len(S),'oldB':old,'totB':r[0]<s[0],
           'QM':r[1]<s[1],'CM':r[2]<s[2],'F3':r[3]<s[3]}
    tests['union']=any(tests[k] for k in ('oldB','totB','QM','CM','F3'))
    cardinal=max(max(0,len(R)-len(S)),int(old),
                 *(greedy_capacity(s[i]-r[i],es[i]) for i in range(4)))
    return tests,cardinal,r[0],s[0]


def clip_catalog(M,lo,hi,F, wheel=210):
    # Only light sources screen the upper clip. High cofactors come from
    # a native factor alphabet bounded by 2*M/q, never from labels of b.
    cut=isqrt(M)
    E=2*M
    b_lo,b_hi=E-hi,E-lo
    start=b_lo|1
    early=np.ones((b_hi-start)//2+1,dtype=bool)
    for q in SOURCE(cut):
        if q>2:
            early[ray(start,b_hi,q,q*q)]=False
    a=F[(F>=lo)&(F<=hi)]
    b=E-a
    R=a[early[(b-start)//2]& (np.gcd(a,M)==1)]
    roots=np.asarray(SOURCE(b_hi//(cut+1)),dtype=np.int64)
    parts=[]
    for q in SOURCE(isqrt(b_hi)):
        if q<=cut:
            continue
        small=max(q,-(-b_lo//q))
        m=roots[(roots>=small)&(roots<=b_hi//q)]
        if len(m):
            parts.append(E-q*m)
    pool=np.unique(np.concatenate(parts)) if parts else np.array([],dtype=np.int64)
    seed_membership=np.isin(pool,[p for p in SOURCE(17) if wheel%p==0])
    S=pool[((np.gcd(pool,wheel)==1)|seed_membership)&(np.gcd(pool,M)==1)]
    return R,S


def evaluate_tiles(label,pivot,range_lo,range_hi,R,S,wheel,tiles,family):
    coords=np.array([range_lo+(i*(range_hi-range_lo+1))//tiles for i in range(tiles+1)])
    ri=np.searchsorted(R,coords); si=np.searchsorted(S,coords)
    agg=Counter(); cm=Fraction(); audit_rows=[]
    for i in range(tiles):
        rr=R[ri[i]:ri[i+1]]; ss=S[si[i]:si[i+1]]
        low,high=int(coords[i]),int(coords[i+1])
        if not len(rr):
            continue
        tests,floor,eR,eS=cell_metrics(pivot,low,high,rr,ss)
        assert floor<=len(rr)
        agg['cells']+=1
        agg['donors']+=len(rr)
        agg['catalog_sites']+=len(ss)
        agg['witness_floor']+=floor
        agg['count_inconclusive']+=not tests['count']
        for key,yes in tests.items():
            agg[key]+=int(yes)
            if not tests['count'] and key!='count':
                agg[f'{key}_rescue']+=int(yes)
        agg['union_gain_over_oldB']+=int(tests['union'] and not tests['oldB'] and not tests['count'])
        if len(rr)==len(ss) and len(ss):
            agg['matched_count']+=1
            agg['matched_E_R']+=eR; agg['matched_E_S']+=eS
            cm+=Fraction(sum(map(int,rr))-sum(map(int,ss)),len(rr))
        audit_rows.append((rr,floor))
    return {'experiment':'pincer','domain':label,'pivot':pivot,'family':family,
            'coupling':COUPLINGS[int(family[1:])%6] if family.startswith('E') else None,
            'wheel':wheel,'tiles':tiles,'matched_com_bias_sum':str(cm),
            'matched_energy_ratio':str(Fraction(agg['matched_E_R'],agg['matched_E_S'])) if agg['matched_E_S'] else None,
            **agg},audit_rows


def pincer(config,F):
    rows=[]; checks=[]
    for base in config['midpoints']:
        for M in range(base,base+6):
            E=2*M; fam=f'E{E%12:02d}'
            for wheel in WHEELS:
                rr,ss=clip_catalog(M,5,M-1,F,wheel)
                rr=np.sort(M-rr); ss=np.sort(M-ss)
                for tiles in (16,64,128,256):
                    row,a=evaluate_tiles('Goldbach',M,1,M-5,rr,ss,wheel,tiles,fam)
                    rows.append(row);checks.append((row,M,a,rr,ss))
        print(f'T3 geometry M={base} complete',flush=True)
    for S in config['shells']:
        lo,hi=S*S+1,(S+1)**2-1
        mid=S*S+S
        z=isqrt(isqrt(hi))
        start,rough,_,_,owner=source_fields(lo,hi,z,owners=True)
        xx=np.arange(start,hi+1,2)
        for r in (1,5,7,11,'all'):
            mask=rough if r=='all' else rough&(xx%12==r)
            rr=xx[mask]-mid; ss=xx[mask&(owner>0)]-mid
            for tiles in (16,64,128,256):
                row,a=evaluate_tiles('Legendre',S,-S+1,S-1,rr,ss,None,tiles,f'R{r}')
                rows.append(row);checks.append((row,mid,a,rr,ss))
    return rows,checks


def qm_polynomial_value(M,points,anchors):
    rr=[anchors[0],*[M-x for x in reversed(points)],anchors[1]]
    return sum((y-x)**2*(4*M*M+(x+y)**2) for x,y in zip(rr,rr[1:]))


def bernstein(samples, span):
    degree=len(samples)-1
    current=list(samples); newton=[]
    while current:
        newton.append(current[0])
        current=[y-x for x,y in zip(current,current[1:])]
    power=[Fraction(0)]*(degree+1); falling=[1]
    for j,coef in enumerate(newton):
        for i,x in enumerate(falling):
            power[i]+=Fraction(coef*x,factorial(j))
        new=[0]*(len(falling)+1)
        for i,x in enumerate(falling):
            new[i]-=j*x; new[i+1]+=x
        falling=new
    return [sum((power[i]*span**i*Fraction(comb(k,i),comb(degree,i)) for i in range(k+1)),Fraction())
            for k in range(degree+1)]


def newton_case(base,step,width,count,F):
    lo=max(5,base//2-width//2); hi=min(base-1,lo+width-1)
    rows=[]
    prior=None
    moves=Counter()
    for k in range(count):
        M=base+step*k
        R,S=clip_catalog(M,lo,hi,F)
        key=(tuple(map(int,R)),tuple(map(int,S)))
        if prior is not None and key!=prior:
            for name,old,new in zip(('R','S'),prior,key):
                n=len(set(old)^set(new))
                moves[f'{name}_membership_changes']+=n
                moves[f'{name}_breakpoints']+=n>0
        if key==prior:
            rows[-1][1]+=1
        else:
            rows.append([k,1,key])
        prior=key
    win=Counter(); lengths=Counter()
    families={f'E{r:02d}':Counter() for r in FAMILIES}
    checks=[]
    for start,size,(R,S) in rows:
        M0=base+step*start
        span=step*(size-1)
        lengths[size]+=1
        physical=tuple(M0+step*k for k in range(size))
        for m in physical:
            label=f'E{2*m%12:02d}'
            families[label]['lags']+=1
            families[label]['in_multi_run']+=size>=2
        for cast,degree in ((False,2),(True,4)):
            anchors=(M0-hi,M0+span-lo)
            if cast and anchors[1]>M0:
                continue
            vals=[]
            for j in range(degree+2):
                M=M0+j
                aa=anchors if cast else (M-hi,M-lo)
                vals.append(qm_polynomial_value(M,S,aa)-qm_polynomial_value(M,R,aa))
            delta=sum((-1)**(degree+1-i)*comb(degree+1,i)*v for i,v in enumerate(vals))
            assert delta==0
            if min(bernstein(vals[:-1],span))>0:
                tag='anchored' if cast else 'intrinsic'
                win[tag]+=size
                if size>=2:
                    win[tag+'_multi']+=size
                checks.append((physical,R))
                for m in physical:
                    families[f'E{2*m%12:02d}'][tag]+=1
    return {'experiment':'newton','base':base,'step':step,'width':width,
            'tile':[lo,hi],'run_lengths':dict(lengths),
            'longest_run':max(lengths),'stable_transitions':count-len(rows),
            'tested_steps':count,'families':families,**moves,**win},checks


@lru_cache(maxsize=80_000)
def factor(n):
    factors=[]
    for p in SOURCE_ROOTS:
        if p*p>n:
            break
        if n%p==0:
            e=0
            while n%p==0:
                n//=p;e+=1
            factors.append((p,e))
    if n>1:
        factors.append((n,1))
    return tuple(factors)


def kempner(factors):
    out=0
    for p,e in factors:
        lo,hi=0,p*e
        while lo<hi:
            m=(lo+hi)//2; q=m; count=0
            while q:
                q//=p
                count+=q
            if count>=e:
                hi=m
            else:
                lo=m+1
        out=max(out,lo)
    return out


def fraction_signature(u,v):
    g=gcd(u,v); u//=g;v//=g
    a,b=u,v; chain=[]
    while b:
        q,r=divmod(a,b);chain.append(q);a,b=b,r
    a,b=1,0
    for q in reversed(chain):
        a,b=q*a+b,a
    assert a==u and b==v
    digs=[]
    for factors in ((2,3,5,7,11,13,17,19),(4,9,25,49,121,169,289,361),tuple(range(2,10))):
        start,res=divmod(u,v); prod=1; rr=[]
        for f in factors:
            t,res=divmod(res*f,v)
            start=start*f+t;prod*=f
            assert start*v+res==u*prod and 0<=t<f
            rr.append(t)
        digs.append(rr)
    fs=factor(v)
    exp=max((e for _,e in fs),default=0)
    return exp,kempner(fs),chain,digs


def lighthouse(config,F):
    global SOURCE_ROOTS
    midpoints=config['fractions']
    SOURCE_ROOTS=SOURCE(isqrt(2*max(midpoints)**2)+1)
    poles=[q for q in SOURCE(97) if q>2]
    pole_roots={q:{u for u in range(q) if (u*u+1)%q==0} for q in poles}
    cnt=Counter(); examples={}; audit_rows=[]; h=hashlib.sha256()
    for M in midpoints:
        E=2*M; family=f'E{E%12:02d}'
        for a0 in F[F<=M]:
            a=int(a0); b=E-a; r=M-a
            H=Fraction(2*a*b,E)
            assert Fraction(E,a*b)==Fraction(1,a)+Fraction(1,b)==2/H
            entries=((E,a*b),(r,b),(r,a),(a*b,M*M+r*r),(2*M*r,M*M+r*r))
            sig=[fraction_signature(u,v) for u,v in entries]
            _,depth,_,_=sig[0]
            bf=factor(b); depth_b=max(e for _,e in bf)
            assert sig[0][0]==depth_b
            species=('one_factor' if len(bf)==1 and depth_b==1 else
                     'square' if len(bf)==1 and depth_b==2 else
                     'cube' if len(bf)==1 and depth_b==3 else
                     'squarefree' if depth_b==1 else 'mixed_or_higher')
            record=(M,a,depth,tuple(x[0] for x in sig))
            h.update(repr((record,sig)).encode())
            cnt[family,'pairs']+=1
            cnt[family,species]+=1
            cnt[family,'harmonic_'+str(min(3,sig[0][0]))]+=1
            for k,entry in enumerate(sig):
                cnt[family,f'signature{k}_primorial_terminates']+= entry[0]<=1
                cnt[family,f'signature{k}_squarorial_terminates']+=entry[0]<=2
            gpf=max(a,bf[-1][0])
            cnt[family,'K_gt_gpf_ab']+=depth>gpf
            cnt[family,'K_eq_gpf_ab']+=depth==gpf
            if depth>gpf:
                examples.setdefault('K_gt_gpf_ab',[M,a,b,depth,gpf])
            for k in (1,2,3,4):
                cnt[family,f'signature{k}_depth_disagrees']+=sig[k][0]!=depth_b
            if species in ('square','cube') and sig[1][0]!=depth_b:
                examples.setdefault('slope_cancellation',[M,a,b,list(record[-1])])
            if species not in ('one_factor',) and depth>=b:
                examples.setdefault('factorial_tie',[M,a,b,depth])
            active=[]
            for q in poles:
                if M%q==0:
                    continue
                # No inverse search is needed for the exact Gaussian pole test.
                val=(M*M+r*r)%q==0
                assert val==any((r-u*M)%q==0 for u in pole_roots[q])
                if val:
                    active.append(q)
                    cnt[family,'pole_events']+=1
            audit_rows.append((M,a,b,depth,species,active))
    rows=[]
    for f in FAMILIES:
        fam=f'E{f:02d}'
        rows.append({'experiment':'lighthouse','family':fam,'coupling':COUPLINGS[f%6],
                     **{k:v for (label,k),v in cnt.items() if label==fam}})
    return {'counts':rows,'examples':examples,'trace_sha256':h.hexdigest(),
            'pole_roots':{q:sorted(s) for q,s in pole_roots.items()}},audit_rows


def build(config):
    largest=max(config['midpoints']+[x+1 for x in config['newton_base']]+config['fractions'])+6
    F=donors(5,largest)
    rows,pcs=pincer(config,F)
    net=[]; nc=[]
    for base in config['newton_base']:
        for step in (1,3,105):
            for width in (500,2310,10000):
                for offset in range(1 if step==1 else 3):
                    r,c=newton_case(base+offset,step,width,config['steps'],F)
                    net.append(r);nc.extend(c)
        print(f'T3 Newton M={base} complete',flush=True)
    lights, lc=lighthouse(config,F)
    return {'pincer':rows,'newton':net,'lighthouse':lights},rows+net+lights['counts'],(pcs,nc,lc)


def audit(inputs,result):
    cached={}; counts=Counter()
    yield_rows=[]
    def oracle_block(lo,hi):
        key=(lo,hi)
        if key not in cached:
            cached[key]=audit_sieve(lo,hi)
        return cached[key]
    for row,pivot,cells,R,S in inputs[0]:
        # For Goldbach the radius base is M, for Legendre it is S^2+S.
        if len(R)==0:
            continue
        mirrors=pivot+R
        lo,hi=int(min(mirrors.min(),pivot)),int(mirrors.max())
        ok=oracle_block(lo,hi)
        blocked=R[~ok[mirrors-lo]]
        assert np.isin(blocked,S).all()
        actual_total=0
        for rr,floor in cells:
            actual=int(ok[pivot+rr-lo].sum())
            assert floor<=actual
            actual_total+=actual
            counts['pincer_cells']+=1
            counts['pincer_audited_witnesses_with_overlapping_configs']+=actual
        yield_rows.append({key:row[key] for key in ('domain','pivot','family','coupling','wheel','tiles','witness_floor')}|
                          {'actual_witnesses':actual_total})
        if len(cached)>30:
            cached.clear()
    for targets,R in inputs[1]:
        if not R:
            raise AssertionError('empty donor set in positive Newton certificate')
        F=np.array(R)
        for M in targets:
            b=2*M-F; lo,hi=int(b.min()),int(b.max())
            assert oracle_block(lo,hi)[b-lo].any()
            counts['newton_certified_lag_cells']+=1
            if len(cached)>30:
                cached.clear()
    q=oracle_block(0,max(b for _,_,b,_,_,_ in inputs[2]))
    pole_example=None
    for M,a,b,K0,species,poles in inputs[2]:
        assert q[a] and (species=='one_factor')==bool(q[b])
        if q[b]:
            assert K0==b
            counts['true_pair_gaussian_poles']+=len(poles)
            counts[f'E{2*M%12:02d}_prime_pair_pole_events']+=len(poles)
            if poles and pole_example is None:
                pole_example={'M':M,'a':a,'b':b,'poles':poles}
        counts['lighthouse_pairs']+=1
    return {'soundness_violations':0,'prime_pair_pole_counterexample':pole_example,
            'yield_audit_rows':yield_rows,**counts}


if __name__=='__main__':
    run_topic('t3',build,audit,
              {'midpoints':[100000,500000,1000000],'shells':[10000,50000,100000],
               'newton_base':[10000,100000,1000000],'steps':100,
               'fractions':list(range(1000,1061))+list(range(10000,10021))},
              {'midpoints':[10000],'shells':[10000],'newton_base':[10000],
               'steps':10,'fractions':list(range(1000,1006))})
