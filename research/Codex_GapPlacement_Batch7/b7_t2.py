"""G2.39 CRT contraction, exact signed coset renewal, and 8! stress."""
import csv
from fractions import Fraction
from math import factorial,isqrt
from time import perf_counter

import numpy as np

from b7_common import ROOT,array,band_geometry, i64,native,packed,rail,root,run,unpack
from b7_exact_log import Q,ceiling
from b7_goldbach import OMC,conductors,digest,interval_ca
from b7_t1 import local_owner
from b7_t2_reserve_metrics import centers

RAILS=(1,5,7,11)
PREFERRED={0:5,2:7,4:5,6:7,8:1,10:5}
COS_OMC=OMC+['W_no_R1','W_preferred','chi4_no_R1','chi4_preferred']
COS_COLUMNS=['C','LF','LR','X','W','a_first','a_last']
STEPS=['Rel','Blk','Enter','Exit']
HISTORIC=((12,538876946,40,((0,420,40),)),
          (13,7005398408,141,((0,420,141),(0,4620,13),(6,4620,13))))
ARCH=ROOT.parent/'5UP_Rail_Renewal_v25'/'cells.csv'
CQ=1<<80


def shape(N,d):
    H=factorial(N)
    V=min(factorial(N-1)//4,H-band_geometry(root(H-1,3))[0])//12*12
    assert V>3*d
    return H,V


def none():
    return np.empty(0,np.uint8)


def field(lo,hi,mode):
    p,a,g,m=local_owner(lo,hi,mode)
    # In audit the mask used by the coset contraction is classical.
    bit=interval_ca(lo,hi,'audit')[1] if mode=='audit' else none()
    return a,g,m,bit


def cos_kernel():
    lib=native('b7_t2_coset').compile_coset
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    lib.argtypes=[i64]*5+[U,U,B,B,i64,I,i64,I,i64,I,I,I,i64]
    lib.restype=i64
    return lib


def legal(e):
    return [(i,a,(e-a)%12) for i,a in enumerate(RAILS) if (e-a)%12 in RAILS]


def geom_extremis(es,H,V,d):
    lower=np.maximum(d,es-H+1)
    upper=np.minimum(V-d-1,es-H+V-3)
    return np.column_stack((es,lower|1,(upper-1)|1))


def geom_fixed(N,d):
    H,V=shape(N,d)
    e=np.arange(H+2,H+d+1,2,dtype=np.int64)
    return H,V,np.column_stack((e,np.full(len(e),2*d+1),np.full(len(e),V-d-1)))


def strides(ES):
    e={v:i for i,v in enumerate(map(int,ES))}
    return np.asarray([(i,e[v+h]) for h in (12,420) for v,i in e.items() if v+h in e],
                      dtype=np.int64).reshape(-1,2)


def eval_frame(frame,m,mode,stress=False):
    e,L,R=frame.T
    a,b=int(L.min()),int(R.max())
    c,d=int((e-R).min()),int((e-L).max())
    assert min(a,c)>11 and np.all(L<=R)
    al,ag,ar,at=field(a,b,mode)
    bl,bg,br,bt=field(c,d,mode)
    O=np.zeros((len(e),12),dtype=np.int64)
    X=np.zeros((0 if stress else len(e),4,7),dtype=np.int64)
    ix=np.empty((0,2),np.int64) if stress else strides(e)
    T=np.zeros((len(ix),4,4),dtype=np.int64)
    status=cos_kernel()(a,b,c,d,7 if m==105 else 11,al,bl,at,bt,int(mode=='audit'),
                         frame,len(frame),ix,len(ix),O,X,T,int(stress))
    assert status==0,status
    owners={'lower':[a,b,digest(al,ag,ar)],'upper':[c,d,digest(bl,bg,br)]}
    return O,X,ix,T,owners


def pq(num,den):
    return str(Fraction(num,den)) if den else None


def median(seq):
    a=sorted(seq)
    k=len(a)//2
    return (a[(len(a)-1)//2]+a[k])/2


def ratio_stats(xs):
    if not xs:
        return {'n':0}
    return {'n':len(xs),'min':str(min(xs)),'median':str(median(xs)),'max':str(max(xs))}


def prefix_monoid(seq):
    s=m=0
    for x in seq:
        s+=int(x)
        m=min(m,s)
    return s,m


def compose(a,b):
    return a[0]+b[0],min(a[1],a[0]+b[1])


def compilation(label,N,H,V,d,frame,m):
    ledger,terms,edges,steps,owners=eval_frame(frame,m,'native')
    rows=[];groups=[];summaries=[]
    for f in (0,2,4,6,8,10):
        mask=ledger[:,0]%12==f
        ids=np.flatnonzero(mask)
        base={'experiment':'B7-T2-coset','frame':label,'N':N,'H':H,'V':V,'delta':d,'m':m,**rail(f)}
        for j,a,b in legal(f):
            v=terms[ids,j]
            record={**base,'lower_rail':a,'upper_rail':b}
            min_w=int(v[:,4].min())
            ratios=ratio_stats([Fraction(int(x),int(y)) for _,_,y,x,*_ in v if y])
            debits=ratio_stats([Fraction(int(y-x),int(c-l)) for c,l,y,x,*_ in v if c>l])
            row={**record,'min_W':min_w,'X_over_LR':ratios,'residual_over_C_minus_LF':debits}
            summaries.append(row)
            rows.append({**record,'min_W':min_w,
                         **{k+'_'+q:y for k,h in row.items() if isinstance(h,dict) for q,y in h.items()}})
            for h in (12,420):
                g=h//12
                for r in range(min(g,len(v))):
                    W=v[r::g,4]
                    inc=np.diff(W)
                    pm=prefix_monoid(inc)
                    k=len(inc)//2
                    assert compose(prefix_monoid(inc[:k]),prefix_monoid(inc[k:]))==pm
                    assert int(W[0])+pm[1]==int(min(W))
                    item={**record,'experiment':'B7-T2-prefix','stride':h,'E0':int(ledger[ids[r],0]),
                          'J':len(W),'W0':int(W[0]),'S':pm[0],'m_prefix':pm[1],'min_W':int(min(W))}
                    groups.append(item);rows.append(item)
            for i,r in zip(ids,v):
                rows.append({**record,'experiment':'B7-T2-lane','E':int(ledger[i,0]),
                             **dict(zip(COS_COLUMNS,map(int,r)))})
    species=[]
    for rails in ((0,6),(4,10),(2,8)):
        group=[]
        for i,e in enumerate(frame[:,0]):
            if e%12 in rails:
                group.extend(terms[i,j] for j,a,b in legal(int(e)%12))
        x_over=ratio_stats([Fraction(int(x),int(lr)) for c,lf,lr,x,*_ in group if lr])
        debt=ratio_stats([Fraction(int(lr-x),int(c-lf)) for c,lf,lr,x,*_ in group if c>lf])
        item={'experiment':'B7-T2-species','frame':label,'N':N,'H':H,'V':V,'delta':d,'m':m,
              'species':f'E{rails[0]:02d}/E{rails[1]:02d}',
              'X_over_LR':x_over,'residual_over_C_minus_LF':debt}
        species.append(item)
        rows.append({k:v for k,v in item.items() if not isinstance(v,dict)}|
                    {k+'_'+q:v for k,h in item.items() if isinstance(h,dict) for q,v in h.items()})
    for s,t in edges:
        h=int(ledger[t,0]-ledger[s,0])
        assert h in (12,420)
        cap=5 if h==12 else 11
        assert not any(h%p==0 for p in range(cap,isqrt(h)+1) if all(p%q for q in range(2,isqrt(p)+1)))
    for (s,t),rr in zip(edges,steps):
        e=int(ledger[s,0]);f=int(ledger[t,0])
        for j,a,b in legal(e%12):
            rows.append({'experiment':'B7-T2-transition','frame':label,'N':N,'m':m,**rail(e%12),
                         'E0':e,'E_next':f,'stride':f-e,'lower_rail':a,'upper_rail':b,
                         'external_LPF_persistent':0,**dict(zip(STEPS,map(int,rr[j])))})
    for row in ledger:
        e=int(row[0]);rows.append({'experiment':'B7-T2-OMC','frame':label,'N':N,'m':m,**rail(e%12),
            **dict(zip(COS_OMC,map(int,row)))})
    return {'label':label,'N':N,'H':H,'V':V,'delta':d,'m':m,'geometry':packed(frame),
            'OMC':packed(ledger),'terms':packed(terms),'edges':packed(edges),'steps':packed(steps),
            'owners':owners,'prefix':groups,'stats':summaries,'species':species},rows


def contract(a,p,primes):
    ll=native('b7_t2_moment').conditional_pair_moment
    I,U,W=[array(x) for x in (np.int64,np.uint32,np.uint64)]
    ll.argtypes=[I,i64,i64,U,i64,W]
    ll.restype=i64
    mem=np.empty((3+2*p,2),np.uint64)
    status=ll(a,len(a),p,primes,len(primes),mem)
    assert status==0,status
    vals=[int(x)|(int(y)<<64) for x,y in mem]
    D=(vals[0],vals[1]);G=list(zip(vals[3::2],vals[4::2]))
    return D,G,vals[2]


def square_interval(a,b):
    return [0 if a<=0<=b else min(a*a,b*b),max(a*a,b*b)]


def phase_energy(F,A,B,e,p,c):
    d=p*CQ
    J=len(e)
    weights=[]
    for x,y in zip(A,B):
        lo=max(0,y[0]-2*c*x[1]+CQ*c*c,square_interval(x[0]-c*CQ,x[1]-c*CQ)[0]//CQ)
        hi=y[1]-2*c*x[0]+CQ*c*c
        assert lo<=hi
        weights.append((lo,hi))
    counts=np.bincount(e%p,minlength=p).tolist()
    main=[J*sum(x[j] for x in weights) for j in (0,1)]
    obs=[p*sum(k*x[j] for k,x in zip(counts,weights)) for j in (0,1)]
    clipped=sum((int(x)-c)**2 for x in F)
    arc=[0,0]
    for i in range(p):
        b=p*counts[i]-J
        for j in (0,1):arc[j]+=b*weights[i][j if b>=0 else 1-j]
    cap=J%p*(p-J%p)*(max(x[1] for x in weights)-min(x[0] for x in weights))
    arc=[max(arc[0],-cap),min(arc[1],cap)]
    assert arc[0]<=arc[1]
    tail=[clipped*d-obs[1],clipped*d-obs[0]]
    absolute=[max(0,tail[0],-tail[1]),max(abs(x) for x in tail)]
    rel=[pq(absolute[0],main[1]),pq(absolute[1],main[0])] if main[0]>0 else None
    return {'center':c,'den':d,'main':main,'arc':arc,'pincer_cap':cap,'signed_tail':tail,
            'abs_tail_over_main':rel,'early_center_energy':clipped}


def per_source(a,p,ps):
    n=len(a)-np.bincount(a%p,minlength=p)
    group=a%p
    rows=[]
    for q0 in ps:
        q=int(q0)
        if q>4096:break
        h=np.bincount(group*q+a%q,minlength=p*q).reshape(p,q).astype(np.int64)
        v=h.sum(axis=0)-h
        cv=((v*v).sum(axis=1)-n).tolist()
        assert all(x>=0 and x%2==0 for x in cv)
        rows.append([q,*cv])
    return rows


def reserve_audit_frame(es,L,R,z,mode):
    lo,hi=int(es[0])-R,int(es[-1])-L
    al,ag,ar,at=field(L,R,mode)
    lp,gp,raw,truth=field(lo,hi,mode)
    bank=np.flatnonzero((at!=0) if mode=='audit' else (al==0)).astype(np.int64)*2+L
    lib=native('b7_t2_kernel').reserve
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    lib.argtypes=[i64]*5+[U,B,B,i64,I,i64,I,i64,I,i64,I,I]
    lib.restype=i64
    O=np.zeros((len(es),12),dtype=np.int64)
    assert lib(L,R,lo,hi,z,lp,raw,truth,int(mode=='audit'),bank,len(bank),es,len(es),
               np.empty((0,2),np.int64),0,O,np.empty((0,7),np.int64))==0
    assert np.all(O[:,8]==O[:,6]+O[:,9])
    return O,bank,{'lower':[L,R,digest(al,ag,ar)],'upper':[lo,hi,digest(lp,gp,raw)]}


def legacy_groups(N,root_E,J,keys,mode):
    E=np.arange(root_E,root_E+420*J,420,dtype=np.int64)
    H,V=shape(N,5040)
    Hr=12*((root_E-2)//12)
    d=max(5040,12*ceiling(int(E[-1])-Hr,12))
    zn=isqrt(int(E[-1])//2)+1
    narrow_hi=(root_E-3)//zn
    for tag,L,R,z in (('wide',2*d+1,V-d-1,root(root_E,3)),
                      ('narrow',zn|1,(narrow_hi-1)|1,zn-1)):
        O,bank,owners=reserve_audit_frame(E,L,R,z,mode)
        meta={'N':N,'tag':tag,'root_E':root_E,'J_root':J,'H':Hr,'factorial_anchor':H,'V':V,
              'delta':d,'lower':[L,R],'z':z,'owners':owners,'bank_count':len(bank),
              'bank_sha256':digest(bank),'OMC':packed(O)}
        if mode=='audit':
            yield meta,[]
            continue
        targets=[];rows=[]
        alphabet=conductors(z,'native')
        for offset,h,j in keys:
            seq=O[offset::h//420][:j]
            e=seq[:,0];F=seq[:,8];W=seq[:,6];U=seq[:,9]
            assert len(seq)==j
            p=11 if h==420 else 13
            small=[int(q) for q in alphabet if h%int(q)==0]
            a=bank.copy()
            for q in small:
                a=a[(int(e[0])-a)%q!=0]
            ps=np.array([int(q) for q in alphabet if int(q)!=p and h%int(q)],np.uint32)
            t=perf_counter()
            den,B,err=contract(a,p,ps)
            hist=np.bincount(a%p,minlength=p)
            n=[len(a)-int(x) for x in hist]
            A=[tuple(m*v for v in den) for m in n]
            cc=[(2*sum(x[jj] for x in A)+p*CQ)//(2*p*CQ) for jj in (0,1)]
            assert cc[0]==cc[1]
            cW,cU=centers(F)
            pp={k:phase_energy(F,A,B,e,p,center)
                for k,center in (('prospective_W',cW),('prospective_U',cU),('legacy',cc[0]))}
            ccnt=per_source(a,p,ps) if tag=='wide' else []
            deeper=[int(q) for q in ps if q>4096]
            # The wide banks end their full early alphabet below 4096.
            if tag=='wide':
                assert not deeper
            record={'E0':int(e[0]),'J':j,'stride':h,'p':p,'cutoff':z,**rail(int(e[0])%12),
                    'locked_primes':small,'bank_after_locked':len(a),'tail_above_4096_count':len(deeper),
                    'per_weight_error':err,'pair_scale':CQ,'first_moment':A,'pair_moment':B,
                    'per_q_ordered_offdiag_collisions':ccnt,'states':pp}
            targets.append(record)
            for chan,v in pp.items():
                rows.append({'experiment':'B7-T2-legacy','N':N,'tag':tag,'center_kind':chan,
                             **{x:record[x] for x in ('E0','J','stride','p','cutoff','family','coupling')},
                             'center':v['center'],'tail_ratio_lo':v['abs_tail_over_main'][0] if v['abs_tail_over_main'] else None,
                             'tail_ratio_hi':v['abs_tail_over_main'][1] if v['abs_tail_over_main'] else None,
                             'q_collision_rows':len(ccnt),'tail_above_4096_count':len(deeper)})
            print('CRT',tag,N,int(e[0]),h,round(perf_counter()-t,3),flush=True)
        yield {**meta,'cells':targets},rows


def stress_meta(N,delta,count):
    A=factorial(N)
    H0=A*A-2*count
    es=np.arange(H0+2,A*A+1,2,dtype=np.int64)
    original=H0+delta*((es-H0-2)//delta)
    half=delta//2
    assert half%2==0
    Hchild=original+half*(es>original+half)
    V=factorial(N-1)
    return [(label,np.ascontiguousarray(geom_extremis(es,H,W,d)),int(W),int(d)) for label,H,W,d in
            (('plain',original,V,delta),('bisection',Hchild,V,half),('promotion',original,A,delta))]


def stress_run(N,delta,count,mode):
    results=[];rows=[]
    initial=None
    for label,geo,V,d in stress_meta(N,delta,count):
        O,_,_,_,owners=eval_frame(geo,105,mode,True)
        if initial is None:
            initial=O[:,[6,8,9]].copy()
        else:
            assert np.all(O[:,[6,8,9]]>=initial)
        flags=np.flatnonzero((O[:,[6,8,9]]==0).any(axis=1)).tolist()
        simple=[]
        for f in (0,2,4,6,8,10):
            v=O[O[:,0]%12==f][:,[6,8,9]]
            for j,channel in enumerate(('full','no_R1','preferred')):
                simple.append({'experiment':'B7-T2-stress','N':N,'delta':delta,'child_delta':d,
                               'mode':label,'V':V,**rail(f),'rail_mode':channel,'targets':len(v),
                               'minimum':int(v[:,j].min()),'zero_count':int((v[:,j]==0).sum())})
        for ix in flags:
            r=O[ix]
            simple.append({'experiment':'B7-T2-stress-zero','N':N,'delta':delta,'child_delta':d,'mode':label,
                           'V':V,**rail(int(r[0])%12),**dict(zip(COS_OMC,map(int,r))),
                           'a_first':int(geo[ix,1]),'a_last':int(geo[ix,2])})
        record={'N':N,'delta':delta,'mode':label,'V':V,'child_delta':d,'first_E':int(geo[0,0]),
                'last_E':int(geo[-1,0]),'OMC':packed(O),'owners':owners,'flags':flags}
        rows.extend(simple)
        results.append(record)
    return results,rows


def configuration(cfg):
    D=cfg['delta']
    if cfg['archive']:
        with ARCH.open(newline='') as stream:
            for c in csv.DictReader(stream):
                if c['mode']!='extremis':continue
                N,H,d=[int(c[k]) for k in ('N','H','delta')]
                V=factorial(N-1)
                frame=np.ascontiguousarray(geom_extremis(np.arange(H+2,H+d+1,2,dtype=np.int64),H,V,d))
                for m in (105,1155) if N in (8,9) else (105,):
                    yield f'v25_{c["case"]}_{H}',N,H,V,d,frame,m
    for N in cfg['factorials']:
        H,V,frame=geom_fixed(N,D)
        yield f'factorial_{N}',N,H,V,D,frame,105


def build(cfg,cust):
    comp=[];legacy=[];stress=[];rows=[];ticks={}
    t=perf_counter()
    for c in HISTORIC[:cfg['legacy']]:
        for x,tab in legacy_groups(*c,'native'):
            legacy.append(x);rows.extend(tab)
    ticks['legacy']=perf_counter()-t;t=perf_counter()
    for entry in configuration(cfg):
        x,tab=compilation(*entry);comp.append(x);rows.extend(tab)
    ticks['compilation']=perf_counter()-t;t=perf_counter()
    for d in cfg['stress_deltas']:
        x,tab=stress_run(8,d,cfg['stress_count'],'native')
        stress.extend(x);rows.extend(tab)
    ticks['stress']=perf_counter()-t
    return {'legacy':legacy,'compilation':comp,'stress':stress,'OMC_columns':COS_OMC,
            'legacy_OMC_columns':OMC+['F','U','P2','P3'],'four_term_columns':COS_COLUMNS,
            'transition_columns':STEPS},rows,{k:round(v,3) for k,v in ticks.items()}


def trial_flags(records,delta,count):
    errs=0;tests=0
    arrays=stress_meta(8,delta,count)
    p=conductors(isqrt(factorial(8)**2),'audit').tolist()
    def isprime(x):
        for q in p:
            if q*q>x:
                return True
            if x%q==0:
                return False
        return x>1
    for r,(_,geo,V,d) in zip(records,arrays):
        for ix in r['flags']:
            E,L,U=map(int,geo[ix])
            out=[0,0,0]
            for a in range(L,U+1,2):
                b=E-a
                if isprime(a) and isprime(b):
                    out[0]+=1;out[1]+=b%12!=1;out[2]+=a%12==PREFERRED[E%12]
            o=unpack(r['OMC'])[ix]
            errs+=int(out!=o[[6,8,9]].tolist())
            tests+=1
    return errs,tests


def audit(cfg,res,state):
    errs=0;cases=0;lanes=0;flags=0
    expected=iter(res['legacy'])
    for c in HISTORIC[:cfg['legacy']]:
        for x,_ in legacy_groups(*c,'audit'):
            ref=next(expected)
            errs+=int(x!={k:v for k,v in ref.items() if k!='cells'})
    for rec in res['compilation']:
        frame=unpack(rec['geometry'])
        O,A,ix,T,owner=eval_frame(frame,rec['m'],'audit')
        errs+=sum(int(not np.array_equal(a,unpack(rec[k]))) for a,k in
                  ((O,'OMC'),(A,'terms'),(ix,'edges'),(T,'steps')))
        errs+=int(owner!=rec['owners'])
        cases+=len(O)
        lanes+=sum(len(legal(int(x)%12)) for x in O[:,0])
    for d in cfg['stress_deltas']:
        a,_=stress_run(8,d,cfg['stress_count'],'audit')
        expected=[r for r in res['stress'] if r['delta']==d]
        errs+=int(a!=expected)
        ec,tc=trial_flags(a,d,cfg['stress_count'])
        errs+=ec;flags+=tc
    # Independent small CRT fixture uses direct exact rational ordered pairs.
    a=np.asarray([17,19,23,29,31,37,41,43],np.int64)
    pp=np.asarray([5,7,11,17],np.uint32)
    _,G,_=contract(a,13,pp)
    for u,g in enumerate(G):
        aa=[int(x) for x in a if x%13!=u]
        ref=Fraction(0)
        for x in aa:
            for y in aa:
                w=Fraction(1)
                for qq in pp:
                    q=int(qq);w*=Fraction(q-2+int((x-y)%q==0),q)
                ref+=w
        errs+=int(not (g[0]<=ref*CQ<=g[1]))
    return {'rebuild_parts_seconds':state,'audited_coset_targets':cases,'audited_ordered_lanes':lanes,
            'audited_8factorial_target_incidences':cfg['stress_count']*len(res['stress']),
            'audited_trial_division_flags':flags,'audited_legacy_cells':sum(len(x['cells']) for x in res['legacy']),
            'soundness_violations':errs}


if __name__=='__main__':
    run('b7_t2',build,audit,{'legacy':2,'archive':True,'factorials':[11,12,13,14],'delta':5040,
                            'stress_deltas':[120,840],'stress_count':60000},
        {'legacy':1,'archive':False,'factorials':[11],'delta':504,'stress_deltas':[120,840],'stress_count':300})
