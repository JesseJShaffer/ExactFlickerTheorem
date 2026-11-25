"""Full factorial phase energy, cubic species, and the 9! extremis sweep."""
from fractions import Fraction
from math import factorial, isqrt, gcd
from time import perf_counter

import numpy as np

from b8_common import array, band_geometry, i64, native, packed, rail, root, run, unpack
from b8_fields import owners
from b8_goldbach import OMC, conductors, digest
from b8_species import SCALES, SC, COL, PS, singles, anchored
from b8_exact_log import ceiling
from b8_crt import CQ, centers, phases, bounded, exact, phase_energy, legacy_center, contract

COLUMNS=OMC+['F','U','P2','P3']
STRESS=OMC+['W_no_R1','W_preferred','chi4_no_R1','chi4_preferred']
TERMS=['C','LF','LR','X','W','a_first','a_last']
STEPS=['Rel','Blk','Enter','Exit']
RAILS=(1,5,7,11)


def shape(N,d):
    H=factorial(N)
    V=min(factorial(N-1)//4,H-band_geometry(root(H-1,3))[0])//12*12
    assert V>3*d
    return H,V,2*d+1,V-d-1


def field(lo,hi,mode):
    lp,gp,raw,truth=owners(lo,hi,mode)
    return lp,raw,truth,digest(lp,gp,raw)


def factory(N,d,mode):
    H,V,L,R=shape(N,d)
    E=np.arange(H+2,H+d+1,2,dtype=np.int64)
    lo,hi=int(E[0])-R,int(E[-1])-L
    z=root(int(E[-1]),3)
    assert z*z<lo and hi<(z+1)**3
    A,_,at,s1=field(L,R,mode)
    lp,raw,truth,s2=field(lo,hi,mode)
    donor=np.flatnonzero((at!=0) if mode=='audit' else (A==0))*2+L
    I,U,B=[array(x) for x in (np.int64,np.uint32,np.uint8)]
    fn=native('b8_t2_kernel').reserve
    fn.argtypes=[i64]*5+[U,B,B,i64,I,i64,I,i64,I,i64,I,I]
    fn.restype=i64
    O=np.zeros((len(E),12),np.int64)
    assert fn(L,R,lo,hi,z,lp,raw,truth,int(mode=='audit'),donor,len(donor),E,len(E),
              np.empty((0,2),np.int64),0,O,np.empty((0,7),np.int64))==0
    assert np.array_equal(O[:,6]+O[:,9],O[:,8])
    return {'N':N,'H':H,'V':V,'delta':d,'z':z,'lower':[L,R],'upper':[lo,hi],
            'bank':len(donor),'owner_sha256':[s1,s2],'bank_sha256':digest(donor),'OMC':packed(O)},E,lp,donor


def anchors(N,h):
    if N==11:return (2,4,6,8,10,12)
    if N==12:return (2,4,6)
    return (2,)


def guard_phase(R):
    a,b=R['signed_tail']
    return 'nonpositive' if b<=0 else 'positive' if a>0 else 'interval_crosses_zero'


def ratio_top(a):
    return str(max(Fraction(x['tail_ratio_hi']) for x in a if x['tail_ratio_hi'])) if any(
        x['tail_ratio_hi'] for x in a) and all(x['tail_ratio_hi'] for x in a) else None


def certificate(meta,E,donor,active,strides=(420,4620),start_offsets=None):
    O=unpack(meta['OMC'])
    records=[];rows=[];summary=[]
    H,N,z=meta['H'],meta['N'],meta['z']
    source=conductors(z,'native')
    for h in strides:
        t=perf_counter()
        data=phases(donor,z,source,h)
        p=data[0]
        s=h//2
        starts=(anchors(N,h) if start_offsets is None else start_offsets) if active else ()
        starts=set(starts)
        grouped=[]
        for i in range(min(s,len(E))):
            seq=O[i::s]
            e=seq[:,0]
            F=seq[:,8]; W=seq[:,6];U=seq[:,9]
            E0=int(e[0])
            method='integer_convolution' if E0-H in starts else 'source_collision_enclosure'
            if method=='integer_convolution':
                A,B,error=exact(data,E0,donor)
                print('CRT exact',N,h,E0,flush=True)
            else:
                A,B=bounded(data,E0)
                error=None
            cB=centers(F)
            cL=legacy_center(A,p)
            all_info={}
            for label,c in (('Buchstab',cB),('legacy',cL)):
                rx=phase_energy(F,A,B,e,p,c)
                late=int((U*U).sum())-2*sum(int(f)*int(u) for f,u in zip(F,U))+2*c*int(U.sum())
                count_energy=rx['early_center_energy']+late
                assert count_energy==sum((int(x)-c)**2 for x in W)
                separate_upper=ceiling(rx['main'][1]+rx['arc'][1]+rx['signed_tail'][1],rx['den'])+late
                assert count_energy<=separate_upper
                margin=c-isqrt(count_energy)
                assert margin<=int(W.min())
                tail_ratio=rx['abs_tail_over_main']
                state=guard_phase(rx)
                item={'experiment':'B8-T2-energy','N':N,'H':H,'E0':E0,'stride':h,'J':len(e),
                      'center_kind':label,'p':p,**rail(E0%12),'method':method,'c':c,'tail_sign':state,
                      'verified_Ec':count_energy,'verified_signed_late_energy':late,'c_squared':c*c,
                      'positive':int(count_energy<c*c),'interval_uncoupled_upper':separate_upper,
                      'positive_uncoupled':int(separate_upper<c*c),'certified_margin':margin,'W_min':int(W.min()),
                      'tail_ratio_lo':tail_ratio[0] if tail_ratio else None,
                      'tail_ratio_hi':tail_ratio[1] if tail_ratio else None}
                rows.append(item)
                all_info[label]={**item,'periodic':rx}
            rec={'E0':E0,'stride':h,'J':len(seq),'method':method,'p':p,'pair_roundoff':error,'channels':all_info}
            records.append(rec)
            grouped.append(rec)
        for mode in ('all','integer_convolution'):
            gg=[v for v in grouped if mode=='all' or v['method']==mode]
            if not gg:continue
            for cc in ('Buchstab','legacy'):
                arr=[q['channels'][cc] for q in gg]
                pos=sum(a['positive'] for a in arr)
                item={'experiment':'B8-T2-energy-summary','N':N,'H':H,'stride':h,
                      'center_kind':cc,'method':mode,'cells':len(gg),
                      'nonpositive_tail':sum(q['tail_sign']=='nonpositive' for q in arr),
                      'positive_tail':sum(q['tail_sign']=='positive' for q in arr),
                      'tail_sign_undecided':sum(q['tail_sign']=='interval_crosses_zero' for q in arr),
                      'positive_certificates':pos,
                      'positive_uncoupled_certificates':sum(r['positive_uncoupled'] for r in arr),
                      'minimum_positive_margin':min((r['certified_margin'] for r in arr if r['positive']),default=None),
                      'max_tail_ratio_upper':ratio_top(arr)}
                rows.append(item);summary.append(item)
        print('CRT grid',N,h,len(grouped),round(perf_counter()-t,2),flush=True)
    return records,summary,rows


def F37(H,E,z):
    proofs=[]
    for q0 in conductors(min(5000,max(z+100,100)),'native'):
        q=int(q0)
        if gcd(H,q)!=1:continue
        r=H//7+q
        for depth in (1,2):
            modulus=q**depth
            inv=pow(H,-1,modulus)
            lower=(-r*inv)%modulus
            shift=(E*inv)%modulus
            upper=(lower+shift)%modulus
            assert (H*lower+r)%modulus==0 and (E-H*upper-r)%modulus==0
            proofs.append([q,depth,r,lower,shift,upper])
        if len(proofs)>=32:break
    return proofs


def clip(E,reset,V,d):
    l=np.maximum(d,E-reset+1)|1
    a=np.minimum(V-d-1,E-reset+V-3)
    r=(a-1)|1
    return np.ascontiguousarray(np.column_stack((E,l,r)),dtype=np.int64)


def compose(a,b):
    return a[0]+b[0],min(a[1],a[0]+b[1])


def pmin(a):
    out=(0,0)
    for v in a:
        x=int(v)
        out=compose(out,(x,min(0,x)))
    return out


def quotient_lanes(E):
    return [(i,r,(E-r)%12) for i,r in enumerate(RAILS) if (E-r)%12 in RAILS]


def coset(g,mode):
    e,l,r=g.T
    lo,hi=int(l.min()),int(r.max())
    a,b=int((e-r).min()),int((e-l).max())
    L,_,lt,s1=field(lo,hi,mode)
    R,_,rt,s2=field(a,b,mode)
    f=native('b8_t2_coset').compile_coset
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    f.argtypes=[i64]*5+[U,U,B,B,i64,I,i64,I,i64,I,I,I,i64]
    f.restype=i64
    idx={int(x):i for i,x in enumerate(e)}
    x=np.asarray([(i,idx[v+h]) for h in (12,420) for v,i in idx.items() if v+h in idx],np.int64).reshape(-1,2)
    O=np.zeros((len(e),12),np.int64)
    lane=np.zeros((len(e),4,7),np.int64)
    step=np.zeros((len(x),4,4),np.int64)
    assert f(lo,hi,a,b,7,L,R,lt,rt,int(mode=='audit'),g,len(g),x,len(x),O,lane,step,0)==0
    return O,lane,x,step,[s1,s2]


def stress_geometry(count):
    A=factorial(9)
    d=5040
    H=A*A-2*count
    E=np.arange(H+2,A*A+1,2,dtype=np.int64)
    reset=H+d*((E-H-2)//d)
    half=d//2
    V=factorial(8)
    return A,V,E,reset,clip(E,reset,V,d),clip(E,reset+half*(E>reset+half),V,half)


def stress_case(name,g,mode,d,V,phase=True):
    O,L,x,S,owner=coset(g,mode)
    rows=[];pre=[];rr=[]
    E=O[:,0]
    ge={int(t):i for i,t in enumerate(E)}
    for family in (0,2,4,6,8,10):
        ind=np.flatnonzero(E%12==family)
        w=O[ind,6][:,None]
        modes=[g for g in O[ind,6:10].T[[0,2,3]]]
        for metric,data in zip(('full','no_R1','preferred'),modes):
            b={'experiment':'B8-T2-stress','variant':name,'delta':d,'V':V,'rail_mode':metric,'targets':len(data),
               'W_min':int(data.min()) if len(data) else None,'zero_count':int((data==0).sum()),**rail(family)}
            rows.append(b);rr.append(b)
        for j,a,b in quotient_lanes(family):
            vals=L[ind,j]
            c,h,y,k=vals[:,:4].T
            out={'X_over_LR':[Fraction(int(r),int(t)) for r,t in zip(k,y) if t],
                 'net_debit':[Fraction(int(r-t),int(v-u)) for r,t,v,u in zip(y,k,c,h) if v>u]}
            run={'experiment':'B8-T2-stress-ledger','variant':name,'delta':d,'V':V,**rail(family),
                 'lower_rail':a,'upper_rail':b}
            for key,items in out.items():
                if len(items):
                    items.sort()
                    run[key+'_min']=str(items[0])
                    run[key+'_median']=str((items[(len(items)-1)//2]+items[len(items)//2])/2)
                    run[key+'_max']=str(items[-1])
            rows.append(run);rr.append(run)
            for H in (12,420):
                for t in E[ind]:
                    t=int(t)
                    if t-H in ge:continue
                    ids=[ge[t]]
                    while t+H in ge:
                        t+=H
                        ids.append(ge[t])
                    ray=L[ids,j,4]
                    p=pmin(np.diff(ray))
                    assert int(ray[0])+p[1]==int(ray.min())
                    item=[family,a,b,H,int(E[ids[0]]),len(ids),int(ray[0]),*p,int(ray.min())]
                    pre.append(item)
    rec={'variant':name,'delta':d,'V':V,'geometry':packed(g),'OMC':packed(O),'four_term':packed(L),
         'edges':packed(x),'steps':packed(S),'owner_sha256':owner,'summaries':rr,
         'prefix':packed(np.asarray(pre,np.int64).reshape(-1,10))}
    return rec,rows


def stress(count,mode):
    A,V,E,reset,g1,g2=stress_geometry(count)
    first,rows=stress_case('original',g1,mode,5040,V)
    second,tb=stress_case('physical_half',g2,mode,2520,V);rows.extend(tb)
    O=unpack(first['OMC']);B=unpack(second['OMC'])
    assert np.all(B[:,[6,8,9]]>=O[:,[6,8,9]])
    k=np.lexsort((E,O[:,9],O[:,8],O[:,6]))[:min(500,count)]
    chosen=np.sort(k)
    g3=clip(E[chosen],reset[chosen],A,5040)
    third,tb=stress_case('promotion_on_worst500',g3,mode,5040,A);rows.extend(tb)
    C=unpack(third['OMC'])
    assert np.all(C[:,[6,8,9]]>=O[chosen][:,[6,8,9]])
    for name,v in (('original',O[chosen]),('physical_half',B[chosen]),('promotion',C)):
        for i,j in enumerate((6,8,9)):
            rows.append({'experiment':'B8-T2-stress-matched-worst','variant':name,'targets':len(v),
                         'rail_mode':('full','no_R1','preferred')[i],'W_min':int(v[:,j].min())})
    return {'first_target':int(E[0]),'last_target':int(E[-1]),'count':count,
            'worst_selection':E[k].tolist(),'variants':[first,second,third]},rows


def build(cfg,cust):
    rows=[];records=[];ticks={}
    t=perf_counter()
    single,rr=singles(cfg['scales'],'native');rows.extend(rr)
    ticks['singles']=round(perf_counter()-t,3)
    print('cubic half',len(single['targets']),ticks['singles'],flush=True)
    for N in cfg['factorials']:
        t=perf_counter()
        case,E,lp,donor=factory(N,cfg['delta'],'native')
        case['F37_columns']=['p','depth','physical_residue','beta_lower','target_shift','beta_upper']
        case['F37']=F37(case['H'],int(E[0]),case['z'])
        if N<=13:
            species,rr=anchored(E,case['z'],lp,case['upper'][0],donor,'native');rows.extend(rr)
            case['fixed_species']=species
        del lp
        records.append(case)
        rr,ss,tb=certificate(case,E,donor,cfg['exact'])
        case['energy_cells']=rr;case['energy_summary']=ss;rows.extend(tb)
        for r in unpack(case['OMC']):
            e=int(r[0])
            rows.append({'experiment':'B8-T2-OMC','N':N,**rail(e%12),**dict(zip(COLUMNS,map(int,r)))})
        ticks[str(N)]=round(perf_counter()-t,3)
        print('factorial',N,ticks[str(N)],flush=True)
    t=perf_counter()
    near,tb=stress(cfg['stress_count'],'native');rows.extend(tb)
    ticks['stress']=round(perf_counter()-t,3)
    print('9! stress',cfg['stress_count'],ticks['stress'],flush=True)
    return {'fixed_count_scale':SC,'energy_pair_scale':CQ,'single_species':single,
        'single_profile_columns':PS,'species_ledger_columns':COL,'factorial_frames':records,
        'stress':near,'OMC_columns':COLUMNS,'stress_columns':STRESS,'coset_columns':TERMS,
        'step_columns':STEPS,'prefix_columns':['family','low_rail','upper_rail','stride','E0','J','W0','S','m','minimum']},rows,ticks


def audit(cfg,res,state):
    expected=res['single_species']
    sig,O,counts,squares=singles(cfg['scales'],'audit',truth_only=True)
    errors=int(sig!=expected['owner_sha256'] or not np.array_equal(O,unpack(expected['OMC'])))
    for r,c,s in zip(expected['targets'],counts,squares):
        h=unpack(r['profile'])
        ps=h[:,0]
        resonant=r['target']%ps==0
        errors+=int(not np.array_equal(h[:,4][~resonant],c[~resonant]))
        errors+=int(int(c[resonant].sum())!=r['resonant_U'])
        errors+=int(not np.array_equal(h[:,6][~resonant],s[~resonant]))
        errors+=int(int(s[resonant].sum())!=r['resonant_square'])
    phys=0
    for r in res['factorial_frames']:
        meta,e,lp,bank=factory(r['N'],cfg['delta'],'audit')
        errors+=int(meta!={k:r[k] for k in meta})
        phys+=len(e)
    ss,_=stress(cfg['stress_count'],'audit')
    errors+=int(ss!=res['stress'])
    # Verify the conditional diagonal/off-diagonal contraction on a separate rational fixture.
    A=np.asarray([17,19,23,29,31,37,41,43],np.int64)
    qq=np.asarray([5,7,11,17],np.uint32)
    _,G,_=contract(A,13,qq)
    for u,(l,h) in enumerate(G):
        a=[int(x) for x in A if x%13!=u]
        s=Fraction()
        for v in a:
            for w in a:
                f=Fraction(1)
                for p0 in qq:
                    p=int(p0);f*=Fraction(p-2+int((v-w)%p==0),p)
                s+=f
        errors+=int(not l<=s*CQ<=h)
    return {'rebuild_parts_seconds':state,'audited_full_half':len(O),
            'audited_factorial_target_incidences':phys,'audited_stress_variants':3,
            'audited_stress_incidences':2*cfg['stress_count']+min(500,cfg['stress_count']),
            'soundness_violations':errors}


if __name__=='__main__':
    run('b8_t2',build,audit,{'scales':SCALES,'factorials':[11,12,13,14],'delta':5040,
                            'exact':True,'stress_count':60000},
         {'scales':[10**6],'factorials':[11],'delta':120,'exact':True,'stress_count':500})
